import Choreff.Choreo.Typing

-- Choreography language operational semantics.
--
-- Frames           ℱ ::= • M | V • | if • then M else M
--                         | let T = • in M | handle • with H
-- Answering ctxs    𝒜   ::= let T = M in • | select_{p,q} l •
-- Eval contexts      ℰ  ::= • | ℱ[ℰ] | 𝒜[ℰ]
-- Steppable:  step_p(ℰ)  — process p can step inside ℰ

namespace Choreff.Choreo

-- ─── Evaluation context components ───────────────────────────────────────────

-- Frames ℱ: each frame carries the set of participant processes.
inductive Frame : Type where
  -- | appL   : Choreo          → Frame          -- (•) M
  | appR   : Val             → Frame          -- V (•)
  | ite    : PName → Choreo → Choreo → Frame  -- if p.(•) then M else M
  | letL   : Ty → Choreo     → Frame          -- let T = (•) in M
  | handle : CHandler        → Frame          -- handle (•) with H

@[reducible] def Frame.fill : Frame → Choreo → Choreo
  -- | .appL m2,     hole => .app hole m2
  | .appR v,      hole => .app v hole
  | .ite p mt me, hole => .ite p hole mt me
  | .letL ty m2,  hole => .letIn ty hole m2
  | .handle h,    hole => .handle hole h

def Frame.pn (Γ : TyCtx) : Frame → Finset PName
  -- | .appL m2     => pnChoreo Γ m2
  | .appR v      => pnVal Γ v
  | .ite p mt me => {p} ∪ pnChoreo Γ mt ∪ pnChoreo Γ me
  | .letL ty m2  => pnTy ty ∪ pnChoreo (ty :: Γ) m2
  | .handle h    => pnCHandler Γ h

-- Answering contexts 𝒜: the hole is at the "tail" / continuation position.
inductive AnsCtx : Type where
  | letA : Ty → Choreo → AnsCtx              -- let T = M in (•)
  | selA : PName → PName → BrLabel → AnsCtx  -- select_{p,q} l (•)

@[reducible] def AnsCtx.fill : AnsCtx → Choreo → Choreo
  | .letA t m, hole => .letIn t m hole
  | .selA p q l, hole => .select p q l hole

def AnsCtx.pn (Γ : TyCtx): AnsCtx → Finset PName
  | .letA t m   => pnTy t ∪ pnChoreo Γ m
  | .selA p q _ => {p, q}

-- Who is *blocked* by an answering context: the participants of `M₁` only.  The
-- `let` annotation is not consulted (it may carry slack; see `SlackSoundness`).
-- `AnsCtx.pn` (with the annotation) is still what the `commute` side condition uses.
def AnsCtx.blk (Γ : TyCtx) : AnsCtx → Finset PName
  | .letA _ m   => pnChoreo Γ m
  | .selA p q _ => {p, q}

-- Number of term binders introduced between the frame and the hole.
-- AnsCtx.letA puts the hole in the body of a let (1 binder); selA does not bind.
def AnsCtx.binderCount : AnsCtx → Nat
  | .letA _ _   => 1
  | .selA _ _ _ => 0

def AnsCtx.binders : AnsCtx → TyCtx
  | .letA t _   => [t]
  | .selA _ _ _ => []

-- ─── Evaluation contexts ─────────────────────────────────────────────────────

-- inductive EvalStep : Type where
--   | frame : Frame  → EvalStep
--   | ans   : AnsCtx → EvalStep

inductive EvalCtx : Type where
  | nil : EvalCtx
  | frame : Frame → EvalCtx → EvalCtx
  | ans   : AnsCtx → EvalCtx → EvalCtx

def EvalCtx.fill (ctx : EvalCtx) (m : Choreo) : Choreo :=
  match ctx with
  | nil => m
  | .frame f rest => f.fill (EvalCtx.fill rest m)
  | .ans a rest   => a.fill (EvalCtx.fill rest m)

-- Context composition: `comp c1 c2` nests `c2` inside `c1`'s hole.
def EvalCtx.comp : EvalCtx → EvalCtx → EvalCtx
  | nil,          c2 => c2
  | .frame f rest, c2 => .frame f (EvalCtx.comp rest c2)
  | .ans a rest,   c2 => .ans a (EvalCtx.comp rest c2)

def EvalCtx.pn (Γ : TyCtx) : EvalCtx → Finset PName
  | nil => ∅
  | .frame f rest => Frame.pn Γ f ∪ EvalCtx.pn Γ rest
  | .ans a rest => AnsCtx.pn Γ a ∪ EvalCtx.pn (a.binders ++ Γ) rest

def EvalCtx.boundVariables : EvalCtx →  TyCtx
  | nil => []
  | .frame _ rest =>          EvalCtx.boundVariables rest
  | .ans (.letA ty _) rest => EvalCtx.boundVariables rest ++ [ty]
  | .ans _ rest => EvalCtx.boundVariables rest

def EvalCtx.boundHandlers : EvalCtx → List Effect
  | nil                     => []
  | .frame (.handle h) rest => EvalCtx.boundHandlers rest ++ [h.eff]
  | .frame _ rest           => EvalCtx.boundHandlers rest
  | .ans _ rest             => EvalCtx.boundHandlers rest

-- Number of let-binders between the hole and the outside of ctx.
-- Only AnsCtx.letA puts the hole under a binder.
def EvalCtx.depth : EvalCtx → Nat
  | nil                        => 0
  | .frame _ rest          => EvalCtx.depth rest
  | .ans (.letA _ _) rest  => EvalCtx.depth rest + 1
  | .ans (.selA _ _ _) rest => EvalCtx.depth rest

def EvalCtx.depth_eq_boundVariables_length : ∀ (ctx : EvalCtx), EvalCtx.depth ctx = (EvalCtx.boundVariables ctx).length
  | nil => rfl
  | .frame _ rest => EvalCtx.depth_eq_boundVariables_length rest
  | .ans (.letA _ _) rest =>
    by simp [EvalCtx.depth, EvalCtx.boundVariables]; rw [EvalCtx.depth_eq_boundVariables_length rest]
  | .ans (.selA _ _ _) rest =>
    by simp [EvalCtx.depth, EvalCtx.boundVariables]; rw [EvalCtx.depth_eq_boundVariables_length rest]

theorem EvalCtx.fill_comp (c1 c2 : EvalCtx) (m : Choreo) :
    (c1.comp c2).fill m = c1.fill (c2.fill m) := by
  induction c1 with
  | nil => rfl
  | frame f rest ih => simp only [EvalCtx.comp, EvalCtx.fill, ih]
  | ans a rest ih => simp only [EvalCtx.comp, EvalCtx.fill, ih]

-- The inner context's binders are the ones closest to the hole, so they come
-- first (index 0 = innermost).
theorem EvalCtx.boundVariables_comp (c1 c2 : EvalCtx) :
    (c1.comp c2).boundVariables = c2.boundVariables ++ c1.boundVariables := by
  induction c1 with
  | nil => simp [EvalCtx.comp, EvalCtx.boundVariables]
  | frame f rest ih => simp only [EvalCtx.comp, EvalCtx.boundVariables, ih]
  | ans a rest ih =>
    cases a <;>
      simp [EvalCtx.comp, EvalCtx.boundVariables, ih]

-- ─── Shifting for evaluation contexts ────────────────────────────────────────
-- Used when building the delimited continuation in (handle):
-- the frame/AnsCtx contents must be lifted by 1 to account for the cont λ.

def shiftFrame (c d : Nat) : Frame → Frame
  -- | .appL m2     => .appL (shiftChoreo c d m2)
  | .appR v      => .appR (shiftVal c d v)
  | .ite p mt me   => .ite p (shiftChoreo c d mt) (shiftChoreo c d me)
  -- letL: m2 is the body (under the let binder), so use cutoff c+1
  | .letL ty m2  => .letL ty (shiftChoreo (c + 1) d m2)
  | .handle h    => .handle (shiftCHandler c d h)

-- letA: m is the expression (NOT under the binder), so use cutoff c
def shiftAnsCtx (c d : Nat) : AnsCtx → AnsCtx
  | .letA ty m  => .letA ty (shiftChoreo c d m)
  | .selA p q l => .selA p q l

def shiftEvalCtx (c d : Nat) : EvalCtx → EvalCtx
  | .nil          => .nil
  | .frame f rest => .frame (shiftFrame c d f) (shiftEvalCtx c d rest)
  | .ans   a rest => .ans   (shiftAnsCtx c d a) (shiftEvalCtx (c + a.binderCount) d rest)

-- ─── Steppable predicate: step_p(ℰ) ─────────────────────────────────────────

inductive Steppable : PName → TyCtx → EvalCtx → Prop where
  | hole  : ∀ p Γ, Steppable p Γ .nil
  | frame : ∀ p Γ f rest,
      Steppable p Γ rest →
      Steppable p Γ (.frame f rest)
  | ans   : ∀ p Γ a rest,
      p ∉ a.blk Γ →
      Steppable p (a.binders ++ Γ) rest →
      Steppable p Γ (.ans a rest)

/-- The annotation-*sensitive* steppability of the original semantics: a `let` also
blocks the processes of its annotation.  No longer the semantics; it is what the
projection-structure lemmas need (for a process whose view is tight, the two agree,
`Steppable.toA`). -/
inductive SteppableA : PName → TyCtx → EvalCtx → Prop where
  | hole  : ∀ p Γ, SteppableA p Γ .nil
  | frame : ∀ p Γ f rest,
      SteppableA p Γ rest →
      SteppableA p Γ (.frame f rest)
  | ans   : ∀ p Γ a rest,
      p ∉ a.pn Γ →
      SteppableA p (a.binders ++ Γ) rest →
      SteppableA p Γ (.ans a rest)

theorem AnsCtx.blk_sub_pn (Γ : TyCtx) (a : AnsCtx) : a.blk Γ ⊆ a.pn Γ := by
  cases a <;> simp [AnsCtx.blk, AnsCtx.pn]

theorem SteppableA.toSteppable {p : PName} {Γ : TyCtx} {ctx : EvalCtx}
    (h : SteppableA p Γ ctx) : Steppable p Γ ctx := by
  induction h with
  | hole => exact .hole _ _
  | frame _ _ _ _ ih => exact .frame _ _ _ _ ih
  | ans Γ' a _ hp _ ih => exact .ans _ _ _ _ (fun h => hp (AnsCtx.blk_sub_pn Γ' a h)) ih

def SteppableAll (ps : List PName) (Γ : TyCtx) (ctx : EvalCtx) : Prop :=
  ∀ p, p ∈ ps → Steppable p Γ ctx

-- ─── Tight views ────────────────────────────────────────────────────────────
--
-- A `let` annotation is *tight at r* if it mentions `r` only when `M₁` does.  The
-- derivation-directed EPP of an unannotated choreography at `r` is `ProjChoreo` of a
-- re-annotation tight at `r` (the annotation plays the role of the derivation's
-- type for the bound variable; see `DERIVATION_BISIM.md`).

mutual
  def TightV (r : PName) (Γ : TyCtx) : Val → Prop
    | .lam t b => TightC r (t :: Γ) b
    | _        => True

  def TightC (r : PName) (Γ : TyCtx) : Choreo → Prop
    | .val v           => TightV r Γ v
    | .app v m         => TightV r Γ v ∧ TightC r Γ m
    | .letIn t m1 m2   => (r ∉ pnChoreo Γ m1 → r ∉ pnTy t) ∧ TightC r Γ m1 ∧ TightC r (t :: Γ) m2
    | .ite _ m m1 m2   => TightC r Γ m ∧ TightC r Γ m1 ∧ TightC r Γ m2
    | .select _ _ _ m  => TightC r Γ m
    | .handle m h      => TightC r Γ m ∧ TightH r Γ h
    | .raise _ v       => TightV r Γ v
    | .call _ _        => True

  def TightH (r : PName) (Γ : TyCtx) : CHandler → Prop
    | .mk _ tx tk be tr br => TightC r (tk :: tx :: Γ) be ∧ TightC r (tr :: Γ) br
end

/-- Tightness of the `let` layers on an evaluation path. -/
def TightCtx (r : PName) : TyCtx → EvalCtx → Prop
  | _, .nil                     => True
  | Γ, .frame _ rest            => TightCtx r Γ rest
  | Γ, .ans (.letA t m) rest    => (r ∉ pnChoreo Γ m → r ∉ pnTy t) ∧ TightCtx r (t :: Γ) rest
  | Γ, .ans (.selA _ _ _) rest  => TightCtx r Γ rest

/-- `r` has no part in the handler: not a parameter, and in neither clause except
through the continuation `k` (the effect clause is measured with `k` at `tx`, whose
names are the parameters').  Then `r` may occur in the continuation annotation only as
slack (branch `handler-tight`). -/
def HSlack (Γ : TyCtx) (r : PName) (h : CHandler) : Prop :=
  r ∉ h.eff.params ∧ r ∉ pnChoreo (h.effVarTy :: h.effVarTy :: Γ) h.effBody ∧
    r ∉ pnChoreo (h.retVarTy :: Γ) h.retBody

instance (Γ : TyCtx) (r : PName) (h : CHandler) : Decidable (HSlack Γ r h) := by
  unfold HSlack; infer_instance

/-- Every `let` and every handler's continuation annotation on the evaluation spine is
tight at `r`. -/
def SpineTight (r : PName) : TyCtx → Choreo → Prop
  | _, .val _            => True
  | Γ, .app _ m          => SpineTight r Γ m
  | Γ, .letIn t m1 m2    =>
      (r ∉ pnChoreo Γ m1 → r ∉ pnTy t) ∧ SpineTight r Γ m1 ∧ SpineTight r (t :: Γ) m2
  | Γ, .ite _ m _ _      => SpineTight r Γ m
  | Γ, .select _ _ _ m   => SpineTight r Γ m
  | Γ, .handle m h       => SpineTight r Γ m ∧ (HSlack Γ r h → r ∉ pnTy h.contVarTy)
  | _, .raise _ _        => True
  | _, .call _ _         => True

theorem SpineTight.fill (r : PName) : ∀ (ctx : EvalCtx) (Γ : TyCtx) (m : Choreo),
    SpineTight r Γ (ctx.fill m) → TightCtx r Γ ctx ∧ SpineTight r (ctx.boundVariables ++ Γ) m
  | .nil, Γ, m, h => ⟨trivial, by simpa [EvalCtx.boundVariables, EvalCtx.fill] using h⟩
  | .frame f rest, Γ, m, h => by
      have h' : SpineTight r Γ (rest.fill m) := by
        cases f <;> simp only [EvalCtx.fill, Frame.fill, SpineTight] at h
        · exact h
        · exact h
        · exact h.2.1
        · exact h.1
      obtain ⟨h1, h2⟩ := SpineTight.fill r rest Γ m h'
      exact ⟨h1, by simpa [EvalCtx.boundVariables] using h2⟩
  | .ans (.letA t m1) rest, Γ, m, h => by
      simp only [EvalCtx.fill, AnsCtx.fill, SpineTight] at h
      obtain ⟨h1, h2⟩ := SpineTight.fill r rest (t :: Γ) m h.2.2
      refine ⟨⟨h.1, h1⟩, ?_⟩
      simpa [EvalCtx.boundVariables, AnsCtx.binders] using h2
  | .ans (.selA _ _ _) rest, Γ, m, h => by
      simp only [EvalCtx.fill, AnsCtx.fill, SpineTight] at h
      obtain ⟨h1, h2⟩ := SpineTight.fill r rest Γ m h
      exact ⟨h1, by simpa [EvalCtx.boundVariables, AnsCtx.binders] using h2⟩

/-- A process not mentioned in `M` has no slack in it. -/
theorem SpineTight.of_not_pn {r : PName} : ∀ {Γ : TyCtx} (M : Choreo),
    r ∉ pnChoreo Γ M → SpineTight r Γ M
  | _, .val _, _ => trivial
  | _, .app v m, h => SpineTight.of_not_pn m (fun h' => h (by
      simp only [pnChoreo, Finset.mem_union]; exact Or.inr h'))
  | _, .letIn t m1 m2, h => by
      simp only [pnChoreo, Finset.mem_union, not_or] at h
      exact ⟨fun _ => h.1.1, SpineTight.of_not_pn m1 h.1.2, SpineTight.of_not_pn m2 h.2⟩
  | _, .ite _ m _ _, h => SpineTight.of_not_pn m (fun h' => h (by
      simp only [pnChoreo, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr h'))))
  | _, .select _ _ _ m, h => SpineTight.of_not_pn m (fun h' => h (by
      simp only [pnChoreo, Finset.mem_union]; exact Or.inr h'))
  | _, .handle m hd, h => by
      refine ⟨SpineTight.of_not_pn m (fun h' => h (by
        simp only [pnChoreo, Finset.mem_union]; exact Or.inl h')), fun _ hk => h ?_⟩
      cases hd
      simp only [pnChoreo, pnCHandler, CHandler.contVarTy, Finset.mem_union] at hk ⊢
      tauto
  | _, .raise _ _, _ => trivial
  | _, .call _ _, _ => trivial

theorem TightC.fill (r : PName) : ∀ (ctx : EvalCtx) (Γ : TyCtx) (m : Choreo),
    TightC r Γ (ctx.fill m) → TightCtx r Γ ctx ∧ TightC r (ctx.boundVariables ++ Γ) m
  | .nil, Γ, m, h => ⟨trivial, by simpa [EvalCtx.boundVariables, EvalCtx.fill] using h⟩
  | .frame f rest, Γ, m, h => by
      have h' : TightC r Γ (rest.fill m) := by
        cases f <;> simp only [EvalCtx.fill, Frame.fill, TightC] at h
        · exact h.2
        · exact h.1
        · exact h.2.1
        · exact h.1
      obtain ⟨h1, h2⟩ := TightC.fill r rest Γ m h'
      exact ⟨h1, by simpa [EvalCtx.boundVariables] using h2⟩
  | .ans (.letA t m1) rest, Γ, m, h => by
      simp only [EvalCtx.fill, AnsCtx.fill, TightC] at h
      obtain ⟨h1, h2⟩ := TightC.fill r rest (t :: Γ) m h.2.2
      exact ⟨⟨h.1, h1⟩, by simpa [EvalCtx.boundVariables] using h2⟩
  | .ans (.selA p q l) rest, Γ, m, h => by
      simp only [EvalCtx.fill, AnsCtx.fill, TightC] at h
      obtain ⟨h1, h2⟩ := TightC.fill r rest Γ m h
      exact ⟨h1, by simpa [EvalCtx.boundVariables] using h2⟩

/-- On a view tight at `r`, the new (annotation-free) steppability of `r` is the
old one. -/
theorem Steppable.toA {r : PName} : ∀ {Γ : TyCtx} {ctx : EvalCtx},
    Steppable r Γ ctx → TightCtx r Γ ctx → SteppableA r Γ ctx
  | _, .nil, _, _ => .hole _ _
  | _, .frame f rest, .frame _ _ _ _ h, ht => .frame _ _ _ _ (Steppable.toA h ht)
  | Γ, .ans (.letA t m) rest, .ans _ _ _ _ hb h, ht =>
      .ans _ _ _ _ (by
          simp only [AnsCtx.pn, Finset.mem_union, not_or]
          exact ⟨ht.1 hb, hb⟩)
        (Steppable.toA h ht.2)
  | Γ, .ans (.selA p q l) rest, .ans _ _ _ _ hb h, ht =>
      .ans _ _ _ _ (by simpa [AnsCtx.pn, AnsCtx.blk] using hb) (Steppable.toA h ht)

/-- Without `let` layers (no bound variables) the two steppabilities agree. -/
theorem Steppable.toA_of_bv_nil {r : PName} : ∀ {Γ : TyCtx} {ctx : EvalCtx},
    ctx.boundVariables = [] → Steppable r Γ ctx → SteppableA r Γ ctx
  | _, .nil, _, _ => .hole _ _
  | _, .frame f rest, hbv, .frame _ _ _ _ h =>
      .frame _ _ _ _ (Steppable.toA_of_bv_nil (by simpa [EvalCtx.boundVariables] using hbv) h)
  | _, .ans (.letA t m) rest, hbv, _ => by simp [EvalCtx.boundVariables] at hbv
  | _, .ans (.selA p q l) rest, hbv, .ans _ _ _ _ hb h =>
      .ans _ _ _ _ (by simpa [AnsCtx.pn, AnsCtx.blk] using hb)
        (Steppable.toA_of_bv_nil (by simpa [EvalCtx.boundVariables] using hbv) h)

-- ─── Labels ──────────────────────────────────────────────────────────────────

inductive CLabel : Type where
  | norm  : CLabel
  | parts : Finset PName → CLabel
  | com   : PName → PName → CLabel
  | sel   : PName → PName → BrLabel → CLabel

inductive EvalLabel : Type where
  | tau   : EvalLabel
  | com   : PName → PName → EvalLabel
  | sel   : PName → PName → BrLabel → EvalLabel

-- ─── Notions of reduction ─────────────────────────────────────────────────────

inductive ChoreoRed (F : List CEffSig) (D : List CProcDef) (Γ : TyCtx): Choreo → CLabel → Choreo → Prop where

  -- (com)   com_{p,q} (c@p)  ↦^{com_{p,q}}  c@q
  | com (p q : PName) (c : Const) :
      ChoreoRed F D Γ
        (.app (.com p q) (.val (.const c p)))
        (.com p q)
        (.val (.const c q))

  -- (select)   select_{p,q} l M  ↦^{select_{p,q} l}  M
  | select (p q : PName) (l : BrLabel) (m : Choreo) :
      ChoreoRed F D Γ
        (.select p q l m)
        (.sel p q l)
        m

  -- (app)   (λ T. M) M'  ↦  let T = M' in M
  | app (ty : Ty) (body m' : Choreo) :
      ChoreoRed F D Γ
        (.app (.lam ty body) m')
        .norm
        (.letIn ty m' body)

  -- (let)   let T = V in M  ↦^{pn(V)}  M[0 := V]
  | letVal (ty : Ty) (v : Val) (m : Choreo) :
      ChoreoRed F D Γ
        (.letIn ty (.val v) m)
        (.parts (pnVal Γ v))
        (substChoreo 0 v m)

  -- (if)
  | ifTrue (p : PName) (mt me : Choreo) :
      ChoreoRed F D Γ
        (.ite p (.val (.const (.bool true) p)) mt me)
        (.parts {p}) mt

  | ifFalse (p : PName) (mt me : Choreo) :
      ChoreoRed F D Γ
        (.ite p (.val (.const (.bool false) p)) mt me)
        (.parts {p}) me

  -- (def)   f(p̄)  ↦^{p̄}  M[q̄ := p̄]   where (f(q̄):T|ē=M) ∈ D
  | def_ (f : ProcName) (ps qs : List PName) (t : Ty) (ē : List Effect) (body : Choreo) :
      ⟨f, qs, t, ē, body⟩ ∈ D →
      ps.length = qs.length →
      ps.Nodup →
      ChoreoRed F D Γ (.call f ps) (.parts ps.toFinset) (substPNamesChoreo qs ps body)

  -- (commute)   ℱ[𝒜[M]]  ↦  𝒜[shift(ℱ)[M]]   if pn(M) ⊄ pn(𝒜)
  --
  -- When 𝒜 = letA ty m1, the hole moves under a let binder, so free indices
  -- in the frame's contents must be lifted by a.binderCount to remain valid.
  -- For 𝒜 = selA, binderCount = 0 and shiftFrame is a no-op.
  | commute (f : Frame) (a : AnsCtx) (m : Choreo) :
      ¬(∃ H, f = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.blk Γ) →
      ChoreoRed F D Γ
        (f.fill (a.fill m))
        .norm
        (a.fill ((shiftFrame 0 a.binderCount f).fill m))

  -- (handle)
  --   handle_p̄ ℰ_p̄[raise_{F(p̄)} V] with H
  --     ↦^{p̄}  H.effBody[0 := cont][1 := V]
  --   where cont = λ H.T₂[q̄ := p̄]. handle_p̄ (shiftEvalCtx(ℰ))[#d] with H
  --   and d = ℰ.depth  (accounts for let-binders in ℰ around the hole)
  --   In H.effBody: index 0 = k, index 1 = x.
  --   After subst 0 cont: index 0 = x.  Then subst 0 v.
  | handle (sig : CEffSig) (ctx : EvalCtx) (h : CHandler) (v : Val) :
      SteppableAll h.eff.params Γ ctx →
      sig ∈ F →
      sig.name = h.eff.name →
      h.eff ∉ ctx.boundHandlers →
      ChoreoRed F D Γ
        (.handle (ctx.fill (.raise h.eff v)) h)
        (.parts h.eff.params.toFinset)
        (substChoreo 0
          (Val.lam (substPNamesTy sig.params h.eff.params sig.retType)
              (.handle ((shiftEvalCtx 0 1 ctx).fill (.val (.var (ctx.boundVariables.length)))) (shiftCHandler 0 1 h)))
          (substChoreo 1 v h.effBody))

  -- (return)   handle_p̄ V with H  ↦^{p̄}  H.retBody[0 := V]
  | return_ (h : CHandler) (v : Val) :
      ChoreoRed F D Γ (.handle (.val v) h) (.parts h.eff.params.toFinset) (substChoreo 0 v h.retBody)

  -- (return-early)   handle_p̄ M with H  ↦^{p̄ \ pn(M)}  let x : H.T_ret = M in H.retBody
  --
  -- Enabled when some handler participant has no part in the body.  Then `M` cannot
  -- raise `H.eff`: a raise mentions *all* of `p̄` (`pn(raise_{F(p̄)} V) ⊇ p̄`), directly
  -- or through the type of whatever produces it.  So the handler is inert, and the
  -- participants with no part in the body may run the return clause at once — which is
  -- exactly what their projection `handle ⊥ with ⟦H⟧` does (`ProcRed.pReturn`).
  -- There is no condition on the return annotation `T_ret` (branch `global-tight`):
  -- as for any `let`, the annotation stands for a choice of typing derivation, and
  -- the choreography after a step is re-tightened (`Bisim/Global.lean`).  If `T_ret`
  -- mentions a participant absent from the body, the `let` this step produces is
  -- slack there until re-tightening erases it.
  | retEarly (h : CHandler) (m : Choreo) :
      ¬ (h.eff.params.toFinset ⊆ pnChoreo Γ m) →
      ChoreoRed F D Γ
        (.handle m h)
        (.parts (h.eff.params.toFinset \ pnChoreo Γ m))
        (.letIn h.retVarTy m h.retBody)

-- "M can be stepped to M' by zero or more `.norm` steps."
--
-- The evaluation context is folded into the step itself, exactly as
-- `ChoreoStep.tau_norm` does, so this is a plain cons-list of steps.
-- Congruence (`lift`) and transitivity (`trans`) are then derivable — see the
-- lemmas right below.
inductive ChoreoNormRed (F : List CEffSig) (D : List CProcDef) : TyCtx → Choreo → Choreo → Prop where
  | base (Γ : TyCtx) (m : Choreo) :
      ChoreoNormRed F D Γ m m
  | step (Γ : TyCtx) (ctx : EvalCtx) (m m' m'' : Choreo) :
      ChoreoRed F D (ctx.boundVariables ++ Γ) m .norm m' →
      ChoreoNormRed F D Γ (ctx.fill m') m'' →
      ChoreoNormRed F D Γ (ctx.fill m) m''

-- A single top-level (`ctx = •`) notion of reduction, then the rest.
theorem ChoreoNormRed.normRed {F : List CEffSig} {D : List CProcDef}
    (Γ : TyCtx) (m m'' m' : Choreo)
    (h : ChoreoRed F D Γ m .norm m'') (hrest : ChoreoNormRed F D Γ m'' m') :
    ChoreoNormRed F D Γ m m' :=
  ChoreoNormRed.step Γ .nil m m'' m' h hrest

theorem ChoreoNormRed.trans {F : List CEffSig} {D : List CProcDef}
    (Γ : TyCtx) (m m'' m' : Choreo)
    (h1 : ChoreoNormRed F D Γ m m'') :
    ChoreoNormRed F D Γ m'' m' → ChoreoNormRed F D Γ m m' := by
  induction h1 with
  | base _ => exact id
  | step ctx₀ a b _ hRed _ ih => exact fun h2 => .step _ ctx₀ a b _ hRed (ih h2)

private theorem ChoreoNormRed.lift_aux {F : List CEffSig} {D : List CProcDef}
    {Γ' : TyCtx} {m m' : Choreo} (h : ChoreoNormRed F D Γ' m m') :
    ∀ (Γ : TyCtx) (ctx : EvalCtx), Γ' = ctx.boundVariables ++ Γ →
      ChoreoNormRed F D Γ (ctx.fill m) (ctx.fill m') := by
  induction h with
  | base _ => intro Γ ctx _; exact .base _ _
  | step ctx₀ a b c hRed _ ih =>
    intro Γ ctx hEq
    subst hEq
    have hRed' : ChoreoRed F D ((ctx.comp ctx₀).boundVariables ++ Γ) a .norm b := by
      rw [EvalCtx.boundVariables_comp, List.append_assoc]; exact hRed
    have hRest : ChoreoNormRed F D Γ ((ctx.comp ctx₀).fill b) (ctx.fill c) := by
      rw [EvalCtx.fill_comp]; exact ih Γ ctx rfl
    have hres := ChoreoNormRed.step Γ (ctx.comp ctx₀) a b (ctx.fill c) hRed' hRest
    rwa [EvalCtx.fill_comp] at hres

-- Congruence: reduce a subterm inside an evaluation context.
theorem ChoreoNormRed.lift {F : List CEffSig} {D : List CProcDef}
    (Γ : TyCtx) (ctx : EvalCtx) (m m' : Choreo)
    (h : ChoreoNormRed F D (ctx.boundVariables ++ Γ) m m') :
    ChoreoNormRed F D Γ (ctx.fill m) (ctx.fill m') :=
  ChoreoNormRed.lift_aux h Γ ctx rfl

-- ─── Evaluation strategy ─────────────────────────────────────────────────────

inductive ChoreoStep (F : List CEffSig) (D : List CProcDef) (Γ : TyCtx): Choreo → EvalLabel → Choreo → Prop where

  -- [c-tau]
  | tau (p : PName) (ps : Finset PName) (ctx : EvalCtx) (m m' : Choreo) :
      ChoreoRed F D (ctx.boundVariables ++ Γ) m (.parts ps) m' →
      p ∈ ps →
      Steppable p Γ ctx →
      ChoreoStep F D Γ (ctx.fill m) .tau (ctx.fill m')

  -- [c-norm]
  | tau_norm (p : PName) (ctx : EvalCtx) (m m' : Choreo) :
      ChoreoRed F D (ctx.boundVariables ++ Γ) m .norm m' →
      -- Steppable p Γ ctx →
      -- p ∈ pnChoreo (ctx.boundVariables ++ Γ) m →
      ChoreoStep F D Γ (ctx.fill m) .tau (ctx.fill m')

  -- [c-com]
  | com (p q : PName) (ctx : EvalCtx) (m m' : Choreo) :
      ChoreoRed F D (ctx.boundVariables ++ Γ) m (.com p q) m' →
      Steppable p Γ ctx →
      Steppable q Γ ctx →
      ChoreoStep F D Γ (ctx.fill m) (.com p q) (ctx.fill m')

  -- [c-select]
  | sel (p q : PName) (l : BrLabel) (ctx : EvalCtx) (m m' : Choreo) :
      ChoreoRed F D (ctx.boundVariables ++ Γ) m (.sel p q l) m' →
      Steppable p Γ ctx →
      Steppable q Γ ctx →
      ChoreoStep F D Γ (ctx.fill m) (.sel p q l) (ctx.fill m')

-- ─── Lemmas ─────────────────────────────────────────────────────-────────────

theorem evalCtx_fill_pn (Γ : TyCtx) (ctx : EvalCtx) (m : Choreo) :
  pnChoreo Γ (ctx.fill m) ⊆ EvalCtx.pn Γ ctx ∪ pnChoreo (ctx.boundVariables ++ Γ) m
  ∧ EvalCtx.pn Γ ctx ⊆ pnChoreo Γ (ctx.fill m)
  ∧ pnChoreo (ctx.boundVariables ++ Γ) m ⊆ pnChoreo Γ (ctx.fill m) := by
  induction ctx generalizing Γ with
  | nil => simp [EvalCtx.boundVariables, EvalCtx.fill, EvalCtx.pn]
  | frame f rest ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih Γ
    simp only [Finset.subset_iff, Finset.mem_union] at ih1 ih2 ih3
    cases f <;>
    simp only [EvalCtx.fill, Frame.fill, EvalCtx.pn, Frame.pn, EvalCtx.boundVariables, pnChoreo,
               Finset.subset_iff, Finset.mem_union] <;>
    exact ⟨fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
           fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
           fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto⟩
  | ans a rest ih =>
    cases a with
    | letA ty m1 =>
      obtain ⟨ih1, ih2, ih3⟩ := ih (ty :: Γ)
      simp only [Finset.subset_iff, Finset.mem_union] at ih1 ih2 ih3
      simp only [EvalCtx.fill, AnsCtx.fill, EvalCtx.pn, AnsCtx.pn, AnsCtx.binders,
                 EvalCtx.boundVariables, pnChoreo, Finset.subset_iff, Finset.mem_union,
                 List.singleton_append, List.append_assoc]
      exact ⟨fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
             fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
             fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto⟩
    | selA p q l =>
      obtain ⟨ih1, ih2, ih3⟩ := ih Γ
      simp only [Finset.subset_iff, Finset.mem_union] at ih1 ih2 ih3
      simp only [EvalCtx.fill, AnsCtx.fill, EvalCtx.pn, AnsCtx.pn, AnsCtx.binders,
                 EvalCtx.boundVariables, pnChoreo, Finset.subset_iff, Finset.mem_union,
                 Finset.mem_insert, Finset.mem_singleton, List.nil_append]
      exact ⟨fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
             fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
             fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto⟩


-- ─── Which contexts a notion of reduction may fire under ────────────────────
--
-- `StepOK Γ lbl ctx`: every process that `ChoreoStep` needs to be steppable for
-- a redex with label `lbl` is steppable in `ctx` (for `.parts ps` it picks one
-- member).  It survives descending into the context, so a step at the hole of
-- `ctx` stays a `ChoreoStep` at the hole of every sub-context.

def StepOK (Γ : TyCtx) : CLabel → EvalCtx → Prop
  | .norm,      _   => True
  | .parts ps,  ctx => ∃ p ∈ ps, Steppable p Γ ctx
  | .com p q,   ctx => Steppable p Γ ctx ∧ Steppable q Γ ctx
  | .sel p q _, ctx => Steppable p Γ ctx ∧ Steppable q Γ ctx

theorem StepOK.frame {Γ : TyCtx} {lbl : CLabel} {f : Frame} {rest : EvalCtx}
    (h : StepOK Γ lbl (.frame f rest)) : StepOK Γ lbl rest := by
  have hs : ∀ {p}, Steppable p Γ (.frame f rest) → Steppable p Γ rest := by
    intro p hp; cases hp with | frame _ _ _ h => exact h
  cases lbl with
  | norm => trivial
  | parts ps => obtain ⟨p, hp, h⟩ := h; exact ⟨p, hp, hs h⟩
  | com p q => exact ⟨hs h.1, hs h.2⟩
  | sel p q l => exact ⟨hs h.1, hs h.2⟩

theorem StepOK.ans {Γ : TyCtx} {lbl : CLabel} {a : AnsCtx} {rest : EvalCtx}
    (h : StepOK Γ lbl (.ans a rest)) : StepOK (a.binders ++ Γ) lbl rest := by
  have hs : ∀ {p}, Steppable p Γ (.ans a rest) → Steppable p (a.binders ++ Γ) rest := by
    intro p hp; cases hp with | ans _ _ _ _ h => exact h
  cases lbl with
  | norm => trivial
  | parts ps => obtain ⟨p, hp, h⟩ := h; exact ⟨p, hp, hs h⟩
  | com p q => exact ⟨hs h.1, hs h.2⟩
  | sel p q l => exact ⟨hs h.1, hs h.2⟩

/-- A notion of reduction at a `StepOK` hole is an evaluation step. -/
theorem ChoreoStep.of_stepOK {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {ctx : EvalCtx} {m m' : Choreo} {lbl : CLabel}
    (hRed : ChoreoRed F D (ctx.boundVariables ++ Γ) m lbl m') (hOK : StepOK Γ lbl ctx) :
    ∃ elbl, ChoreoStep F D Γ (ctx.fill m) elbl (ctx.fill m') := by
  cases lbl with
  | norm => exact ⟨_, .tau_norm "" ctx m m' hRed⟩
  | parts ps => obtain ⟨p, hp, h⟩ := hOK; exact ⟨_, .tau p ps ctx m m' hRed hp h⟩
  | com p q => exact ⟨_, .com p q ctx m m' hRed hOK.1 hOK.2⟩
  | sel p q l => exact ⟨_, .sel p q l ctx m m' hRed hOK.1 hOK.2⟩

end Choreff.Choreo

namespace Choreff.Choreo

/-- `StepOK` for the annotation-sensitive steppability. -/
def StepOKA (Γ : TyCtx) : CLabel → EvalCtx → Prop
  | .norm,      _   => True
  | .parts ps,  ctx => ∃ p ∈ ps, SteppableA p Γ ctx
  | .com p q,   ctx => SteppableA p Γ ctx ∧ SteppableA q Γ ctx
  | .sel p q _, ctx => SteppableA p Γ ctx ∧ SteppableA q Γ ctx

theorem StepOKA.toStepOK {Γ : TyCtx} {lbl : CLabel} {ctx : EvalCtx} (h : StepOKA Γ lbl ctx) :
    StepOK Γ lbl ctx := by
  cases lbl with
  | norm => trivial
  | parts ps => obtain ⟨p, hp, h⟩ := h; exact ⟨p, hp, h.toSteppable⟩
  | com p q => exact ⟨h.1.toSteppable, h.2.toSteppable⟩
  | sel p q l => exact ⟨h.1.toSteppable, h.2.toSteppable⟩

end Choreff.Choreo
