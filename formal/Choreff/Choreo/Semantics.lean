import Choreff.Choreo.Typing

-- Choreography language operational semantics (Figure 5).
--
--   Frame               ℱ ::= V • | if • then M else M | let τ = • in M | handle • with H
--   Answering context   𝒜 ::= let τ = M in • | select_{p,q} l •
--   Evaluation context  ℰ ::= • | ℱ[ℰ] | 𝒜[ℰ]
--   Action              a ::= ε | p̄ | com_{p,q} | select_{p,q} l
--   Observable          μ ::= τ | com_{p,q} | select_{p,q} l
--
-- Notion of reduction  M →^a M'  (`ChoreoRed`), evaluation strategy  M →^μ M'
-- (`ChoreoStep`), and step_p(ℰ), "p can step inside ℰ" (`Steppable`).

namespace Choreff.Choreo

-- ─── Evaluation context components ───────────────────────────────────────────

-- Frames ℱ.
inductive Frame : Type where
  | appR   : Val             → Frame          -- V (•)
  | ite    : PName → CExp → CExp → Frame      -- if p.(•) then M else M
  | letL   : Ty → CExp     → Frame            -- let τ = (•) in M
  | handle : CHandler        → Frame          -- handle (•) with H

@[reducible] def Frame.fill : Frame → CExp → CExp
  | .appR V,      hole => .app V hole
  | .ite p mt me, hole => .ite p hole mt me
  | .letL τ M₂,  hole => .letIn τ hole M₂
  | .handle H,    hole => .handle hole H

def Frame.pn (Γ : TyCtx) : Frame → Finset PName
  | .appR V      => pnVal Γ V
  | .ite p mt me => {p} ∪ pnCExp Γ mt ∪ pnCExp Γ me
  | .letL τ M₂  => pnTy τ ∪ pnCExp (τ :: Γ) M₂
  | .handle H    => pnCHandler Γ H

-- Answering contexts 𝒜: the hole is at the "tail" / continuation position.
inductive AnsCtx : Type where
  | letA : Ty → CExp → AnsCtx                -- let τ = M in (•)
  | selA : PName → PName → BrLabel → AnsCtx  -- select_{p,q} l (•)

@[reducible] def AnsCtx.fill : AnsCtx → CExp → CExp
  | .letA τ M, hole => .letIn τ M hole
  | .selA p q l, hole => .select p q l hole

-- The processes an answering context mentions, `pn(𝒜)`;
-- they are also the ones it blocks (`Steppable`)
def AnsCtx.pn (Γ : TyCtx): AnsCtx → Finset PName
  | .letA τ M   => pnTy τ ∪ pnCExp Γ M
  | .selA p q _ => {p, q}

-- Number of term binders introduced between the frame and the hole.
-- AnsCtx.letA puts the hole in the body of a let (1 binder); selA does not bind.
def AnsCtx.binderCount : AnsCtx → Nat
  | .letA _ _   => 1
  | .selA _ _ _ => 0

def AnsCtx.binders : AnsCtx → TyCtx
  | .letA τ _   => [τ]
  | .selA _ _ _ => []

-- ─── Evaluation contexts ─────────────────────────────────────────────────────

inductive EvalCtx : Type where
  | nil : EvalCtx
  | frame : Frame → EvalCtx → EvalCtx
  | ans   : AnsCtx → EvalCtx → EvalCtx

def EvalCtx.fill (ℰ : EvalCtx) (M : CExp) : CExp :=
  match ℰ with
  | nil => M
  | .frame ℱ rest => ℱ.fill (EvalCtx.fill rest M)
  | .ans 𝒜 rest   => 𝒜.fill (EvalCtx.fill rest M)

-- Context composition: `comp c1 c2` nests `c2` inside `c1`'s hole.
def EvalCtx.comp : EvalCtx → EvalCtx → EvalCtx
  | nil,          c2 => c2
  | .frame ℱ rest, c2 => .frame ℱ (EvalCtx.comp rest c2)
  | .ans 𝒜 rest,   c2 => .ans 𝒜 (EvalCtx.comp rest c2)

def EvalCtx.pn (Γ : TyCtx) : EvalCtx → Finset PName
  | nil => ∅
  | .frame ℱ rest => Frame.pn Γ ℱ ∪ EvalCtx.pn Γ rest
  | .ans 𝒜 rest => AnsCtx.pn Γ 𝒜 ∪ EvalCtx.pn (𝒜.binders ++ Γ) rest

def EvalCtx.boundVariables : EvalCtx →  TyCtx
  | nil => []
  | .frame _ rest =>          EvalCtx.boundVariables rest
  | .ans (.letA τ _) rest => EvalCtx.boundVariables rest ++ [τ]
  | .ans _ rest => EvalCtx.boundVariables rest

def EvalCtx.boundHandlers : EvalCtx → EffSet
  | nil                     => ∅
  | .frame (.handle H) rest => EvalCtx.boundHandlers rest ∪ {H.eff}
  | .frame _ rest           => EvalCtx.boundHandlers rest
  | .ans _ rest             => EvalCtx.boundHandlers rest

-- Number of let-binders between the hole and the outside of ℰ.
-- Only AnsCtx.letA puts the hole under a binder.
def EvalCtx.depth : EvalCtx → Nat
  | nil                        => 0
  | .frame _ rest          => EvalCtx.depth rest
  | .ans (.letA _ _) rest  => EvalCtx.depth rest + 1
  | .ans (.selA _ _ _) rest => EvalCtx.depth rest

theorem EvalCtx.depth_eq_boundVariables_length : ∀ (ℰ : EvalCtx), EvalCtx.depth ℰ = (EvalCtx.boundVariables ℰ).length
  | nil => rfl
  | .frame _ rest => EvalCtx.depth_eq_boundVariables_length rest
  | .ans (.letA _ _) rest =>
    by simp [EvalCtx.depth, EvalCtx.boundVariables]; rw [EvalCtx.depth_eq_boundVariables_length rest]
  | .ans (.selA _ _ _) rest =>
    by simp [EvalCtx.depth, EvalCtx.boundVariables]; rw [EvalCtx.depth_eq_boundVariables_length rest]

theorem EvalCtx.fill_comp (c1 c2 : EvalCtx) (M : CExp) :
    (c1.comp c2).fill M = c1.fill (c2.fill M) := by
  induction c1 with
  | nil => rfl
  | frame ℱ rest ih => simp only [EvalCtx.comp, EvalCtx.fill, ih]
  | ans 𝒜 rest ih => simp only [EvalCtx.comp, EvalCtx.fill, ih]

-- The inner context's binders are the ones closest to the hole, so they come
-- first (index 0 = innermost).
theorem EvalCtx.boundVariables_comp (c1 c2 : EvalCtx) :
    (c1.comp c2).boundVariables = c2.boundVariables ++ c1.boundVariables := by
  induction c1 with
  | nil => simp [EvalCtx.comp, EvalCtx.boundVariables]
  | frame ℱ rest ih => simp only [EvalCtx.comp, EvalCtx.boundVariables, ih]
  | ans 𝒜 rest ih =>
    cases 𝒜 <;>
      simp [EvalCtx.comp, EvalCtx.boundVariables, ih]

-- ─── Shifting for evaluation contexts ────────────────────────────────────────
-- Used when building the delimited continuation in (handle):
-- the frame/AnsCtx contents must be lifted by 1 to account for the cont λ.

def shiftFrame (c d : Nat) : Frame → Frame
  | .appR V      => .appR (shiftVal c d V)
  | .ite p mt me   => .ite p (shiftCExp c d mt) (shiftCExp c d me)
  | .letL τ M₂  => .letL τ (shiftCExp (c + 1) d M₂)
  | .handle H    => .handle (shiftCHandler c d H)

def shiftAnsCtx (c d : Nat) : AnsCtx → AnsCtx
  | .letA τ M  => .letA τ (shiftCExp c d M)
  | .selA p q l => .selA p q l

def shiftEvalCtx (c d : Nat) : EvalCtx → EvalCtx
  | .nil          => .nil
  | .frame ℱ rest => .frame (shiftFrame c d ℱ) (shiftEvalCtx c d rest)
  | .ans   𝒜 rest => .ans   (shiftAnsCtx c d 𝒜) (shiftEvalCtx (c + 𝒜.binderCount) d rest)

-- ─── Steppable predicate: step_p(ℰ) ─────────────────────────────────────────
--
--                  step_p(ℰ)            step_p(ℰ)   p ∉ pn(𝒜)
--   step_p(•)     ─────────────         ──────────────────────
--                 step_p(ℱ[ℰ])              step_p(𝒜[ℰ])
--
-- ℰ_p is an ℰ with step_p(ℰ), and ℰ_p̄ one with step_p(ℰ) for every p ∈ p̄ (`SteppableAll`).

inductive Steppable : PName → TyCtx → EvalCtx → Prop where
  | hole  : ∀ p Γ, Steppable p Γ .nil
  | frame : ∀ p Γ ℱ rest,
      Steppable p Γ rest →
      Steppable p Γ (.frame ℱ rest)
  | ans   : ∀ p Γ 𝒜 rest,
      p ∉ 𝒜.pn Γ →
      Steppable p (𝒜.binders ++ Γ) rest →
      Steppable p Γ (.ans 𝒜 rest)

def SteppableAll (ps : List PName) (Γ : TyCtx) (ℰ : EvalCtx) : Prop :=
  ∀ p, p ∈ ps → Steppable p Γ ℰ

-- ─── Tightness ──────────────────────────────────────────────────────────────
--
-- A `let` annotation is *tight at r* if it mentions `r` only when `M₁` does.

/-- `r` has no part in the handler: not a parameter, and in neither clause except
through the continuation `k` (the effect clause is measured with `k` at `tx`, whose
names are the parameters').  Then `r` may occur in the continuation annotation only as
slack. -/
def HandlerAbsent (Γ : TyCtx) (r : PName) (H : CHandler) : Prop :=
  r ∉ H.eff.params ∧ r ∉ pnCExp (H.effVarTy :: H.effVarTy :: Γ) H.effBody ∧
    r ∉ pnCExp (H.retVarTy :: Γ) H.retBody

instance (Γ : TyCtx) (r : PName) (H : CHandler) : Decidable (HandlerAbsent Γ r H) := by
  unfold HandlerAbsent; infer_instance

/-- Every `let` and every handler's continuation annotation on the evaluation spine is
tight at `r`. -/
def SpineTight (r : PName) : TyCtx → CExp → Prop
  | _, .val _            => True
  | Γ, .app _ M          => SpineTight r Γ M
  | Γ, .letIn τ M₁ M₂    =>
      (r ∉ pnCExp Γ M₁ → r ∉ pnTy τ) ∧ SpineTight r Γ M₁ ∧ SpineTight r (τ :: Γ) M₂
  | Γ, .ite _ M _ _      => SpineTight r Γ M
  | Γ, .select _ _ _ M   => SpineTight r Γ M
  | Γ, .handle M H       => SpineTight r Γ M ∧ (HandlerAbsent Γ r H → r ∉ pnTy H.contVarTy)
  | _, .raise _ _        => True
  | _, .call _ _         => True

-- ─── Labels ──────────────────────────────────────────────────────────────────

/-- A choreographic action `a` (the paper's §3.1.1): which processes take part in a
reduction.  `ε` for a restructuring step (`app`, `commute`), `p̄` for a local step at `p̄`,
or a communication / selection.  `CAction.toObservable` maps it to what an outside
observer sees (`Observable`, in `Common.lean`). -/
inductive CAction : Type where
  | ε    : CAction
  | parts  : Finset PName → CAction
  | com    : PName → PName → CAction
  | select : PName → PName → BrLabel → CAction

/-- What an outside observer sees of an action: restructuring and local steps are silent. -/
def CAction.toObservable : CAction → Observable
  | .ε          => .tau
  | .parts _      => .tau
  | .com p q      => .com p q
  | .select p q l => .select p q l

-- ─── Notions of reduction ─────────────────────────────────────────────────────

inductive ChoreoRed (𝔽 : List CEffSig) (𝔻 : List CProcDef) (Γ : TyCtx): CExp → CAction → CExp → Prop where

  -- (com)   com_{p,q} c@p  →^{com_{p,q}}  c@q
  | com (p q : PName) (c : Bool) :
      ChoreoRed 𝔽 𝔻 Γ
        (.app (.com p q) (.val (.const c p)))
        (.com p q)
        (.val (.const c q))

  -- (select)   select_{p,q} l M  →^{select_{p,q} l}  M
  | select (p q : PName) (l : BrLabel) (M : CExp) :
      ChoreoRed 𝔽 𝔻 Γ
        (.select p q l M)
        (.select p q l)
        M

  -- (app)   (λ τ. M) M'  →^ε  let τ = M' in M
  | app (ty : Ty) (body M' : CExp) :
      ChoreoRed 𝔽 𝔻 Γ
        (.app (.lam ty body) M')
        .ε
        (.letIn ty M' body)

  -- (let)   let τ = V in M  →^{pn(V)}  M[0 := V]
  | letVal (ty : Ty) (V : Val) (M : CExp) :
      ChoreoRed 𝔽 𝔻 Γ
        (.letIn ty (.val V) M)
        (.parts (pnVal Γ V))
        (substCExp 0 V M)

  -- (if)   if c@p then M_true else M_false  →^{p}  M_c
  | ifTrue (p : PName) (mt me : CExp) :
      ChoreoRed 𝔽 𝔻 Γ
        (.ite p (.val (.const true p)) mt me)
        (.parts {p}) mt

  | ifFalse (p : PName) (mt me : CExp) :
      ChoreoRed 𝔽 𝔻 Γ
        (.ite p (.val (.const false p)) mt me)
        (.parts {p}) me

  -- (def)   (f(q̄) : τ | ē = M) ∈ 𝔻  ⟹  f(p̄)  →^{p̄}  M[q̄ := p̄]
  | def_ (f : ProcName) (ps qs : List PName) (t : Ty) (ē : EffSet) (body : CExp) :
      ⟨f, qs, t, ē, body⟩ ∈ 𝔻 →
      ps.length = qs.length →
      ps.Nodup →
      ChoreoRed 𝔽 𝔻 Γ (.call f ps) (.parts ps.toFinset) (substPNamesCExp qs ps body)

  -- (commute)   ℱ = handle • with H_{F(p̄)} ⟹ p̄ ⊈ pn(𝒜)  ⟹  ℱ[𝒜[M]]  →^ε  𝒜[ℱ[M]]
  --
  -- When 𝒜 = letA ty M₁, the hole moves under a let binder, so free indices
  -- in the frame's contents must be lifted by a.binderCount to remain valid.
  -- For 𝒜 = selA, binderCount = 0 and shiftFrame is a no-op.
  | commute (ℱ : Frame) (𝒜 : AnsCtx) (M : CExp) :
      ¬(∃ H, ℱ = Frame.handle H ∧ H.eff.params.toFinset ⊆ 𝒜.pn Γ) →
      ChoreoRed 𝔽 𝔻 Γ
        (ℱ.fill (𝒜.fill M))
        .ε
        (𝒜.fill ((shiftFrame 0 𝒜.binderCount ℱ).fill M))

  -- (handle)   (F(q̄) : τ₁ → τ₂) ∈ 𝔽   F(p̄) ∉ bh(ℰ_p̄)   (F(p̄) ↦ λ(x:τ, k:τ_k). M₁) ∈ H_{F(p̄)}
  --            ⟹  handle ℰ_p̄[raise_{F(p̄)} V] with H_{F(p̄)}
  --                 →^{p̄}  M₁[x := V, k := λz:τ₂[q̄ := p̄]. handle ℰ_p̄[z] with H_{F(p̄)}]
  --
  --   In M₁ index 0 is k and 1 is x; x is substituted first.  The variable z is the
  --   index |bv(ℰ)| under the shifted context, past the let-binders of ℰ around the hole.
  | handle (sig : CEffSig) (ℰ : EvalCtx) (H : CHandler) (V : Val) :
      SteppableAll H.eff.params Γ ℰ →
      sig ∈ 𝔽 →
      sig.name = H.eff.name →
      H.eff ∉ ℰ.boundHandlers →
      ChoreoRed 𝔽 𝔻 Γ
        (.handle (ℰ.fill (.raise H.eff V)) H)
        (.parts H.eff.params.toFinset)
        (substCExp 0
          (Val.lam (substPNamesTy sig.params H.eff.params sig.retType)
              (.handle ((shiftEvalCtx 0 1 ℰ).fill (.val (.var (ℰ.boundVariables.length)))) (shiftCHandler 0 1 H)))
          (substCExp 1 V H.effBody))

  -- (return)   (return ↦ λy:τ'. M₂) ∈ H_{F(p̄)}  ⟹  handle V with H_{F(p̄)}  →^{p̄}  M₂[y := V]
  | return_ (H : CHandler) (V : Val) :
      ChoreoRed 𝔽 𝔻 Γ (.handle (.val V) H) (.parts H.eff.params.toFinset) (substCExp 0 V H.retBody)

  -- (return-early)   (return ↦ λy:τ'. M₂) ∈ H_{F(p̄)}   p̄ ⊈ pn(M)
  --                  ⟹  handle M with H_{F(p̄)}  →^{p̄ ∖ pn(M)}  let y:τ' = M in M₂
  --
  -- Enabled when some handler participant has no part in the body.  Then `M` cannot
  -- raise `H.eff`: a raise mentions *all* of `p̄` (`pn(raise_{F(p̄)} V) ⊇ p̄`), directly
  -- or through the type of whatever produces it.  So the handler is inert, and the
  -- participants with no part in the body may run the return clause at once — which is
  -- exactly what their projection `handle ⊥ with ⟦H⟧` does (`ProcRed.pReturn`).
  | retEarly (H : CHandler) (M : CExp) :
      ¬ (H.eff.params.toFinset ⊆ pnCExp Γ M) →
      ChoreoRed 𝔽 𝔻 Γ
        (.handle M H)
        (.parts (H.eff.params.toFinset \ pnCExp Γ M))
        (.letIn H.retVarTy M H.retBody)

/-- A normalizing step: an `.ε` notion of reduction under an evaluation context. -/
inductive ChoreoNormStep (𝔽 : List CEffSig) (𝔻 : List CProcDef) (Γ : TyCtx) : CExp → CExp → Prop where
  | mk (ℰ : EvalCtx) (M M' : CExp) :
      ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M .ε M' →
      ChoreoNormStep 𝔽 𝔻 Γ (ℰ.fill M) (ℰ.fill M')

/-- Zero or more normalizing steps. -/
abbrev ChoreoNormStar (𝔽 : List CEffSig) (𝔻 : List CProcDef) (Γ : TyCtx) : CExp → CExp → Prop :=
  Relation.ReflTransGen (ChoreoNormStep 𝔽 𝔻 Γ)

/-- A top-level (`ℰ = •`) notion of reduction, then the rest. -/
theorem ChoreoNormStar.normRed {𝔽 : List CEffSig} {𝔻 : List CProcDef}
    (Γ : TyCtx) (M M'' M' : CExp)
    (h : ChoreoRed 𝔽 𝔻 Γ M .ε M'') (hrest : ChoreoNormStar 𝔽 𝔻 Γ M'' M') :
    ChoreoNormStar 𝔽 𝔻 Γ M M' :=
  .head (.mk .nil M M'' h) hrest

/-- Congruence: normalizing steps inside an evaluation context. -/
theorem ChoreoNormStar.lift {𝔽 : List CEffSig} {𝔻 : List CProcDef}
    (Γ : TyCtx) (ℰ : EvalCtx) (M M' : CExp)
    (h : ChoreoNormStar 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M M') :
    ChoreoNormStar 𝔽 𝔻 Γ (ℰ.fill M) (ℰ.fill M') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨ℰ₀, a, b, hRed⟩ := hstep
    have hRed' : ChoreoRed 𝔽 𝔻 ((ℰ.comp ℰ₀).boundVariables ++ Γ) a .ε b := by
      rw [EvalCtx.boundVariables_comp, List.append_assoc]; exact hRed
    have hs := ChoreoNormStep.mk (Γ := Γ) (ℰ.comp ℰ₀) a b hRed'
    rw [EvalCtx.fill_comp, EvalCtx.fill_comp] at hs
    exact ih.tail hs

-- ─── Evaluation strategy ─────────────────────────────────────────────────────

inductive ChoreoStep (𝔽 : List CEffSig) (𝔻 : List CProcDef) (Γ : TyCtx): CExp → Observable → CExp → Prop where

  -- [c-tau]   M →^{p̄} M'   p ∈ p̄  ⟹  ℰ_p[M]  →^τ  ℰ_p[M']
  | tau (p : PName) (ps : Finset PName) (ℰ : EvalCtx) (M M' : CExp) :
      ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M (.parts ps) M' →
      p ∈ ps →
      Steppable p Γ ℰ →
      ChoreoStep 𝔽 𝔻 Γ (ℰ.fill M) .tau (ℰ.fill M')

  -- [c-norm]   M →^ε M'  ⟹  ℰ[M]  →^τ  ℰ[M']
  | tau_norm (ℰ : EvalCtx) (M M' : CExp) :
      ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M .ε M' →
      ChoreoStep 𝔽 𝔻 Γ (ℰ.fill M) .tau (ℰ.fill M')

  -- [c-com]   M →^{com_{p,q}} M'  ⟹  ℰ_{p,q}[M]  →^{com_{p,q}}  ℰ_{p,q}[M']
  | com (p q : PName) (ℰ : EvalCtx) (M M' : CExp) :
      ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M (.com p q) M' →
      Steppable p Γ ℰ →
      Steppable q Γ ℰ →
      ChoreoStep 𝔽 𝔻 Γ (ℰ.fill M) (.com p q) (ℰ.fill M')

  -- [c-select]   M →^{select_{p,q} l} M'  ⟹  ℰ_{p,q}[M]  →^{select_{p,q} l}  ℰ_{p,q}[M']
  | sel (p q : PName) (l : BrLabel) (ℰ : EvalCtx) (M M' : CExp) :
      ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M (.select p q l) M' →
      Steppable p Γ ℰ →
      Steppable q Γ ℰ →
      ChoreoStep 𝔽 𝔻 Γ (ℰ.fill M) (.select p q l) (ℰ.fill M')

-- ─── Lemmas ─────────────────────────────────────────────────────-────────────

theorem evalCtx_fill_pn (Γ : TyCtx) (ℰ : EvalCtx) (M : CExp) :
  pnCExp Γ (ℰ.fill M) ⊆ EvalCtx.pn Γ ℰ ∪ pnCExp (ℰ.boundVariables ++ Γ) M
  ∧ EvalCtx.pn Γ ℰ ⊆ pnCExp Γ (ℰ.fill M)
  ∧ pnCExp (ℰ.boundVariables ++ Γ) M ⊆ pnCExp Γ (ℰ.fill M) := by
  induction ℰ generalizing Γ with
  | nil => simp [EvalCtx.boundVariables, EvalCtx.fill, EvalCtx.pn]
  | frame ℱ rest ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih Γ
    simp only [Finset.subset_iff, Finset.mem_union] at ih1 ih2 ih3
    cases ℱ <;>
    simp only [EvalCtx.fill, Frame.fill, EvalCtx.pn, Frame.pn, EvalCtx.boundVariables, pnCExp,
               Finset.subset_iff, Finset.mem_union] <;>
    exact ⟨fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
           fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
           fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto⟩
  | ans 𝒜 rest ih =>
    cases 𝒜 with
    | letA τ M₁ =>
      obtain ⟨ih1, ih2, ih3⟩ := ih (τ :: Γ)
      simp only [Finset.subset_iff, Finset.mem_union] at ih1 ih2 ih3
      simp only [EvalCtx.fill, AnsCtx.fill, EvalCtx.pn, AnsCtx.pn, AnsCtx.binders,
                 EvalCtx.boundVariables, pnCExp, Finset.subset_iff, Finset.mem_union,
                 List.singleton_append, List.append_assoc]
      exact ⟨fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
             fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
             fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto⟩
    | selA p q l =>
      obtain ⟨ih1, ih2, ih3⟩ := ih Γ
      simp only [Finset.subset_iff, Finset.mem_union] at ih1 ih2 ih3
      simp only [EvalCtx.fill, AnsCtx.fill, EvalCtx.pn, AnsCtx.pn, AnsCtx.binders,
                 EvalCtx.boundVariables, pnCExp, Finset.subset_iff, Finset.mem_union,
                 Finset.mem_insert, Finset.mem_singleton, List.nil_append]
      exact ⟨fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
             fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto,
             fun x hx => by have h1 := @ih1 x; have h2 := @ih2 x; have h3 := @ih3 x; tauto⟩

end Choreff.Choreo

namespace Choreff.Choreo

/-- Which contexts a notion of reduction may fire under: every process that a redex with
action `a` needs to be steppable (`Steppable`) is steppable in `ℰ` (for `.parts ps`,
one member). -/
def ActionSteppable (Γ : TyCtx) : CAction → EvalCtx → Prop
  | .ε,      _   => True
  | .parts ps,  ℰ => ∃ p ∈ ps, Steppable p Γ ℰ
  | .com p q,   ℰ => Steppable p Γ ℰ ∧ Steppable q Γ ℰ
  | .select p q _, ℰ => Steppable p Γ ℰ ∧ Steppable q Γ ℰ

end Choreff.Choreo
