import Choreff.Choreo.Subst

-- Choreography language operational semantics.
--
-- Frames           ℱ_p̄ ::= • M | V • | if • then M else M
--                         | let T = • in M | handle_p̄ • with H
-- Answering ctxs    𝒜   ::= let T = M in • | select_{p,q} l •
-- Eval contexts      ℰ  ::= • | ℱ[ℰ] | 𝒜[ℰ]
-- Steppable:  step_p(ℰ)  — process p can step inside ℰ

namespace Choreff.Choreo

-- ─── Process names mentioned in terms ────────────────────────────────────────

def pnEff : Effect → List PName
  | e => e.params

def pnTy : Ty → List PName
  | .arrow t1 ps ē t2 => ps ++ pnTy t1 ++ pnTy t2 ++ ē.foldl (fun acc e => acc ++ pnEff e) []
  | .at _ p           => [p]

mutual
  def pnVal : Val → List PName
    | .var _       => []
    | .lam t body  => pnTy t ++ pnChoreo body
    | .com p q     => [p, q]
    | .const _ p   => [p]
    | .raise eff   => pnEff eff

  def pnCHandler : CHandler → List PName
    | .mk eff tx tk body_eff tr body_ret =>
        pnEff eff ++ pnTy tx ++ pnTy tk ++ pnChoreo body_eff ++ pnTy tr ++ pnChoreo body_ret

  def pnChoreo : Choreo → List PName
    | .val v           => pnVal v
    | .app m1 m2       => pnChoreo m1 ++ pnChoreo m2
    | .letIn t m1 m2   => pnTy t ++ pnChoreo m1 ++ pnChoreo m2
    | .ite m1 m2 m3    => pnChoreo m1 ++ pnChoreo m2 ++ pnChoreo m3
    | .select p q _ m  => [p, q] ++ pnChoreo m
    | .handle ps m h   => ps ++ pnChoreo m ++ pnCHandler h
    | .call _ ps       => ps
end

-- ─── Evaluation context components ───────────────────────────────────────────

-- Frames ℱ_p̄: each frame carries the set p̄ of participant processes.
inductive Frame : Type where
  | appL   : Choreo → List PName → Frame           -- (•) M,  participants p̄
  | appR   : Val    → List PName → Frame           -- V (•),  participants p̄
  | ite    : Choreo → Choreo → List PName → Frame  -- if (•) then M else M
  | letL   : Ty → Choreo → List PName → Frame      -- let T = (•) in M
  | handle : List PName → CHandler → Frame         -- handle_p̄ (•) with H

def Frame.participants : Frame → List PName
  | .appL   _ ps     => ps
  | .appR   _ ps     => ps
  | .ite    _ _ ps   => ps
  | .letL   _ _ ps   => ps
  | .handle ps _     => ps

def Frame.fill : Frame → Choreo → Choreo
  | .appL m2 _,     hole => .app hole m2
  | .appR v _,      hole => .app (.val v) hole
  | .ite mt me _,   hole => .ite hole mt me
  | .letL ty m2 _,  hole => .letIn ty hole m2
  | .handle ps h,   hole => .handle ps hole h

-- Answering contexts 𝒜: the hole is at the "tail" / continuation position.
inductive AnsCtx : Type where
  | letA : Ty → Choreo → AnsCtx              -- let T = M in (•)
  | selA : PName → PName → BrLabel → AnsCtx  -- select_{p,q} l (•)

def AnsCtx.fill : AnsCtx → Choreo → Choreo
  | .letA t m, hole => .letIn t m hole
  | .selA p q l, hole => .select p q l hole

def AnsCtx.pn : AnsCtx → List PName
  | .letA t m   => pnTy t ++ pnChoreo m
  | .selA p q _ => [p, q]

-- Number of term binders introduced between the frame and the hole.
-- AnsCtx.letA puts the hole in the body of a let (1 binder); selA does not bind.
def AnsCtx.binderCount : AnsCtx → Nat
  | .letA _ _   => 1
  | .selA _ _ _ => 0

-- ─── Evaluation contexts ─────────────────────────────────────────────────────

inductive EvalStep : Type where
  | frame : Frame  → EvalStep
  | ans   : AnsCtx → EvalStep

abbrev EvalCtx := List EvalStep

def EvalCtx.fill (ctx : EvalCtx) (m : Choreo) : Choreo :=
  ctx.foldl (fun inner step =>
    match step with
    | .frame f => f.fill inner
    | .ans   a => a.fill inner) m

def EvalCtx.boundHandlers : EvalCtx → List Effect
  | []                                  => []
  | .frame (.handle _ h) :: rest        => h.eff :: EvalCtx.boundHandlers rest
  | _ :: rest                           => EvalCtx.boundHandlers rest

-- Number of let-binders between the hole and the outside of ctx.
-- Only AnsCtx.letA puts the hole under a binder.
def EvalCtx.depth : EvalCtx → Nat
  | []                        => 0
  | .frame _ :: rest          => EvalCtx.depth rest
  | .ans (.letA _ _) :: rest  => EvalCtx.depth rest + 1
  | .ans (.selA _ _ _) :: rest => EvalCtx.depth rest

-- ─── Shifting for evaluation contexts ────────────────────────────────────────
-- Used when building the delimited continuation in (handle):
-- the frame/AnsCtx contents must be lifted by 1 to account for the cont λ.

def shiftFrame (c d : Nat) : Frame → Frame
  | .appL m2 ps     => .appL (shiftChoreo c d m2) ps
  | .appR v ps      => .appR (shiftVal c d v) ps
  | .ite mt me ps   => .ite (shiftChoreo c d mt) (shiftChoreo c d me) ps
  -- letL: m2 is the body (under the let binder), so use cutoff c+1
  | .letL ty m2 ps  => .letL ty (shiftChoreo (c + 1) d m2) ps
  | .handle ps h    => .handle ps (shiftCHandler c d h)

-- letA: m is the expression (NOT under the binder), so use cutoff c
def shiftAnsCtx (c d : Nat) : AnsCtx → AnsCtx
  | .letA ty m  => .letA ty (shiftChoreo c d m)
  | .selA p q l => .selA p q l

def shiftEvalCtx (c d : Nat) (ctx : EvalCtx) : EvalCtx :=
  ctx.map fun step => match step with
    | .frame f => .frame (shiftFrame c d f)
    | .ans   a => .ans   (shiftAnsCtx c d a)

-- ─── Steppable predicate: step_p(ℰ) ─────────────────────────────────────────

inductive Steppable : PName → EvalCtx → Prop where
  | hole  : ∀ p, Steppable p []
  | frame : ∀ p ps f rest,
      p ∈ ps →
      f.participants = ps →
      Steppable p rest →
      Steppable p (.frame f :: rest)
  | ans   : ∀ p a rest,
      p ∉ a.pn →
      Steppable p rest →
      Steppable p (.ans a :: rest)

def SteppableAll (ps : List PName) (ctx : EvalCtx) : Prop :=
  ∀ p, p ∈ ps → Steppable p ctx

-- ─── Labels ──────────────────────────────────────────────────────────────────

inductive CLabel : Type where
  | parts : List PName → CLabel
  | com   : PName → PName → CLabel
  | sel   : PName → PName → BrLabel → CLabel

-- ─── Notions of reduction ─────────────────────────────────────────────────────

inductive ChoreoRed (D : List CProcDef) : Choreo → CLabel → Choreo → Prop where

  -- (com)   com_{p,q} (c@p)  ↦^{com_{p,q}}  c@q
  | com (p q : PName) (c : Const) :
      ChoreoRed D
        (.app (.val (.com p q)) (.val (.const c p)))
        (.com p q)
        (.val (.const c q))

  -- (select)   select_{p,q} l M  ↦^{select_{p,q} l}  M
  | select (p q : PName) (l : BrLabel) (m : Choreo) :
      ChoreoRed D (.select p q l m) (.sel p q l) m

  -- (app)   (λ T. M) M'  ↦^{p̄}  let T = M' in M
  | app (ty : Ty) (body m' : Choreo) (ps : List PName) :
      ChoreoRed D
        (.app (.val (.lam ty body)) m')
        (.parts ps)
        (.letIn ty m' body)

  -- (let)   let T = V in M  ↦^{pn(V)}  M[0 := V]
  | letVal (ty : Ty) (v : Val) (m : Choreo) :
      ChoreoRed D
        (.letIn ty (.val v) m)
        (.parts (pnVal v))
        (substChoreo 0 v m)

  -- (if)
  | ifTrue (p : PName) (mt me : Choreo) :
      ChoreoRed D
        (.ite (.val (.const (.bool true) p)) mt me)
        (.parts [p]) mt

  | ifFalse (p : PName) (mt me : Choreo) :
      ChoreoRed D
        (.ite (.val (.const (.bool false) p)) mt me)
        (.parts [p]) me

  -- (def)   f(p̄)  ↦^{p̄}  M[q̄ := p̄]   where (f(q̄):T|ē=M) ∈ D
  | def_ (f : ProcName) (ps qs : List PName) (t : Ty) (ē : List Effect) (body : Choreo) :
      ⟨f, qs, t, ē, body⟩ ∈ D →
      ps.length = qs.length →
      ChoreoRed D (.call f ps) (.parts ps) (substPNamesChoreo qs ps body)

  -- (commute)   ℱ_p̄[𝒜[M]]  ↦^{p̄}  𝒜[shift(ℱ_p̄)[M]]   if p̄ ⊄ pn(𝒜)
  --
  -- When 𝒜 = letA ty m1, the hole moves under a let binder, so free indices
  -- in the frame's contents must be lifted by a.binderCount to remain valid.
  -- For 𝒜 = selA, binderCount = 0 and shiftFrame is a no-op.
  | commute (f : Frame) (a : AnsCtx) (m : Choreo) :
      ¬ (∀ p, p ∈ f.participants → p ∈ a.pn) →
      ChoreoRed D
        (f.fill (a.fill m))
        (.parts f.participants)
        (a.fill ((shiftFrame 0 a.binderCount f).fill m))

  -- (handle)
  --   handle_p̄ ℰ_p̄[raise_{F(p̄)} V] with H
  --     ↦^{p̄}  H.effBody[0 := cont][1 := V]
  --   where cont = λ H.contVarTy. handle_p̄ (shiftEvalCtx(ℰ))[#d] with H
  --   and d = ℰ.depth  (accounts for let-binders in ℰ around the hole)
  --   In H.effBody: index 0 = k, index 1 = x.
  --   After subst 0 cont: index 0 = x.  Then subst 0 v.
  | handle (ps : List PName) (ctx : EvalCtx) (h : CHandler) (v : Val) :
      SteppableAll ps ctx →
      h.eff ∉ ctx.boundHandlers →
      ChoreoRed D
        (.handle ps (ctx.fill (.app (.val (.raise h.eff)) (.val v))) h)
        (.parts ps)
        (substChoreo 0 v
          (substChoreo 0
            (Val.lam h.contVarTy
              (.handle ps ((shiftEvalCtx 0 1 ctx).fill (.val (.var ctx.depth))) h))
            h.effBody))

  -- (return)   handle_p̄ V with H  ↦^{p̄}  H.retBody[0 := V]
  | return_ (ps : List PName) (h : CHandler) (v : Val) :
      ChoreoRed D (.handle ps (.val v) h) (.parts ps) (substChoreo 0 v h.retBody)

-- ─── Evaluation strategy ─────────────────────────────────────────────────────

inductive ChoreoStep (D : List CProcDef) : Choreo → CLabel → Choreo → Prop where

  -- [c-tau]
  | tau (p : PName) (ps : List PName) (ctx : EvalCtx) (m m' : Choreo) :
      ChoreoRed D m (.parts ps) m' →
      p ∈ ps →
      Steppable p ctx →
      ChoreoStep D (ctx.fill m) (.parts [p]) (ctx.fill m')

  -- [c-com]
  | com (p q : PName) (ctx : EvalCtx) (m m' : Choreo) :
      ChoreoRed D m (.com p q) m' →
      Steppable p ctx →
      Steppable q ctx →
      ChoreoStep D (ctx.fill m) (.com p q) (ctx.fill m')

  -- [c-select]
  | sel (p q : PName) (l : BrLabel) (ctx : EvalCtx) (m m' : Choreo) :
      ChoreoRed D m (.sel p q l) m' →
      Steppable p ctx →
      Steppable q ctx →
      ChoreoStep D (ctx.fill m) (.sel p q l) (ctx.fill m')

end Choreff.Choreo
