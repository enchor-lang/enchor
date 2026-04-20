import Choreff.Choreo.Typing

-- Properties of Choreography (Section 5.1)
--
-- Evaluation context typing judgment:
--   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
--
-- Convention: EvalCtx list head = OUTERMOST frame/ctx.
-- Lemmas that connect to EvalCtx.fill use ctx.reverse.fill.
--
-- Parameters:
--   Θ, Γ  — outer process/term context (whole expression)
--   Θ'    — inner process context (hole)
--   τ₁    — hole type
--   τ₂    — result type
--
-- Note on term context: the inner term context for the hole may extend Γ
-- due to letA binders. The number of extra binders equals ctx.depth
-- (computed from the EvalCtx, see EvalCtx.depth in Semantics.lean).
-- This is tracked implicitly: letR uses (t :: Γ) as the outer context for
-- the recursive premise, so the inner Γ is built up by the letR steps.

namespace Choreff.Choreo

-- ─── Effect erasure ──────────────────────────────────────────────────────────

-- erase_{F(p̄)}(T): remove effect F(p̄) from all effect rows in T.
def eraseEffTy (eff : Effect) : Ty → Ty
  | .at α p          => .at α p
  | .arrow t1 ps ē t2 =>
      .arrow (eraseEffTy eff t1) ps (ē.filter (· ≠ eff)) (eraseEffTy eff t2)

def eraseEffRow (eff : Effect) (ē : List Effect) : List Effect :=
  ē.filter (· ≠ eff)

-- ─── Evaluation context typing ────────────────────────────────────────────────
--
-- TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē
-- means: in outer context Θ; Γ, the evaluation context ctx maps a hole of
-- type τ₁ (in inner process context Θ') to result type τ₂, under effects ē.
--
-- Rules [EEmpty], [EAppL], [EAppR], [EIf], [ELetL], [ELetR], [ESelect], [EHandle].

inductive TypedEC (F : List CEffSig) (D : List CProcDef)
    : PCtx → TyCtx → EvalCtx → PCtx → Ty → Ty → List Effect → Prop where

  -- [EEmpty]   Θ ; Γ ⊢ • : Θ | τ → τ | ē
  | empty (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect) :
      TypedEC F D Θ Γ [] Θ τ τ ē

  -- [EAppL]   Θ ; Γ ⊢ M : τ₂ | ē   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → (τ₂ →_p̄^ē τ₃) | ē
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ ℰ M : Θ' | τ₁ → τ₃ | ē
  | appL (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m₂ : Choreo) (ps : List PName) (τ₁ τ₂ τ₃ : Ty) (ē : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ (.arrow τ₂ ps ē τ₃) ē →
      TypedC F D Θ Γ m₂ τ₂ ē →
      TypedEC F D Θ Γ (.frame (.appL m₂) :: rest) Θ' τ₁ τ₃ ē

  -- [EAppR]   Θ ; Γ ⊢ V : τ₂ →_p̄^ē τ₃ | ē   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ V ℰ : Θ' | τ₁ → τ₃ | ē
  | appR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (v : Val) (ps : List PName) (τ₁ τ₂ τ₃ : Ty) (ē : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ τ₂ ē →
      TypedC F D Θ Γ (.val v) (.arrow τ₂ ps ē τ₃) ē →
      TypedEC F D Θ Γ (.frame (.appR v) :: rest) Θ' τ₁ τ₃ ē

  -- [EIf]   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → Bool@p | ē   Θ ; Γ ⊢ Mₜ : τ₂ | ē   Θ ; Γ ⊢ Mₑ : τ₂ | ē
  --         ──────────────────────────────────────────────────────────────────────────────────
  --         Θ ; Γ ⊢ if ℰ then Mₜ else Mₑ : Θ' | τ₁ → τ₂ | ē
  | ite (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
        (p : PName) (ps : List PName) (mt me : Choreo) (τ₁ τ₂ : Ty) (ē : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ (.at "Bool" p) ē →
      TypedC F D Θ Γ mt τ₂ ē →
      TypedC F D Θ Γ me τ₂ ē →
      TypedEC F D Θ Γ (.frame (.ite mt me) :: rest) Θ' τ₁ τ₂ ē

  -- [ELetL]   Θ ; Γ, t ⊢ M₂ : τ₂ | ē   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → t | ē
  --           ──────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ let t = ℰ in M₂ : Θ' | τ₁ → τ₂ | ē
  | letL (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m₂ : Choreo) (ps : List PName) (t τ₁ τ₂ : Ty) (ē : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ t ē →
      TypedC F D Θ (t :: Γ) m₂ τ₂ ē →
      TypedEC F D Θ Γ (.frame (.letL t m₂) :: rest) Θ' τ₁ τ₂ ē

  -- [ELetR]   Θ ; Γ ⊢ M : t | ē   Θ ; Γ, t ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
  --           ──────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ let t = M in ℰ : Θ' | τ₁ → τ₂ | ē
  --
  -- The hole lives under the let binder, so the recursive premise extends Γ by t.
  | letR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m : Choreo) (t τ₁ τ₂ : Ty) (ē : List Effect) :
      TypedEC F D Θ (t :: Γ) rest Θ' τ₁ τ₂ ē →
      TypedC F D Θ Γ m t ē →
      TypedEC F D Θ Γ (.ans (.letA t m) :: rest) Θ' τ₁ τ₂ ē

  -- [ESelect]   p, q ∈ Θ   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
  --             ────────────────────────────────────────────
  --             Θ ; Γ ⊢ select_{p,q} l ℰ : Θ' | τ₁ → τ₂ | ē
  | selA (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (p q : PName) (l : BrLabel) (τ₁ τ₂ : Ty) (ē : List Effect) :
      p ∈ Θ → q ∈ Θ →
      TypedEC F D Θ Γ rest Θ' τ₁ τ₂ ē →
      TypedEC F D Θ Γ (.ans (.selA p q l) :: rest) Θ' τ₁ τ₂ ē

  -- [EHandle]   Θ ; Γ ⊢ H : F(p̄) | τ' → τ | ē   p̄ ; Γ ⊢ ℰ : Θ' | τ₁ → τ' | (F(p̄) :: ē)
  --             ────────────────────────────────────────────────────────────────────────────
  --             Θ ; Γ ⊢ handle_p̄ ℰ with H : Θ' | τ₁ → τ | ē
  | hdl (Θ ps : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
        (h : CHandler) (τ τ' τ₁ : Ty) (ē : List Effect) :
      TypedH F D Θ Γ h τ' τ ē →
      TypedEC F D ps Γ rest Θ' τ₁ τ' (h.eff :: ē) →
      TypedEC F D Θ Γ (.frame (.handle h) :: rest) Θ' τ₁ τ ē

-- ─── Section 5.1: Properties of Choreography ─────────────────────────────────

-- ─── Definitions ─────────────────────────────────────────────────────────────

def normalForm (D : List CProcDef) (M : Choreo) : Prop :=
  ∀ (ctx: EvalCtx) (Δ: Choreo),
    M = ctx.fill Δ →
    -- Δ is not a (commute) or (app) redex
    ¬ (∃ M', ChoreoRed D Δ .norm M')

def maximalCtx (M : Choreo) (ctx : EvalCtx) (p : PName) (M' : Choreo) : Prop :=
  M = ctx.fill M' ∧
  Steppable p ctx ∧
  ¬ (∃ (f: Frame) (M'': Choreo), M' = f.fill M'')
  ∧ ¬ (∃ (a: AnsCtx) (M'': Choreo), M' = a.fill M'' ∧ p ∉ a.pn)

def commuteNormalForm (M : Choreo) (p : PName) : Prop :=
  ∀ (ctx: EvalCtx) (M': Choreo),
    maximalCtx M ctx p M' →
    ∃ (as: List AnsCtx) (fs: List Frame),
    -- ctx = as[fs]
    ctx = fs.foldr (fun f acc => .frame f :: acc) (as.foldr (fun a acc => .ans a :: acc) [])

def redexAt (D: List CProcDef) (Δ : Choreo) (p : PName) : Prop :=
  ∃ (Δ' : Choreo), ChoreoNormRed D Δ Δ'
  ∨ ∃ (Δ' : Choreo) (ps: List PName), ChoreoRed D Δ (.parts ps) Δ' ∧ p ∈ ps
  ∨ ∃ (q: PName) (M: Choreo), Δ = .app (.val (.com q p)) M
  ∨ ∃ (M M1 M2: Choreo), Δ = .ite M M1 M2 ∧ p ∈ List.filter (fun p => p ∉ pnChoreo M) (pnChoreo M1 ++ pnChoreo M2)


-- ─── Lemmas and Theorems ─────────────────────────────────────────────────────

theorem lem_varSub_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (V : Val) (τ τ₂ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ (τ₂ :: Γ) M τ ē)
    (hV : TypedC F D Θ Γ (.val V) τ₂ []) :
    TypedC F D Θ Γ (substChoreo 0 V M) τ ē := by
  sorry

-- lem_varEffectFree (Values have empty effects)
-- If Θ ; Γ ⊢ V : τ | ē  (V a choreographic value),  then  ē = [].
theorem lem_varEffectFree
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val V) τ ē) :
    ē = [] := by
  sorry

-- lem_existenceRedex (Existence of Redex)
-- For any closed choreography M (Θ = Γ = []), there exists M_r in normal form
-- such that M reduces to M_r using only (commute) and (app) reductions.
-- (Stated informally; the formal version needs a notion of "normal form".)
theorem lem_existenceRedex
    (F : List CEffSig) (D : List CProcDef)
    (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D [] [] M τ ē) :
    ∃ (M_r : Choreo),
      normalForm D M_r ∧
      ChoreoNormRed D M M_r := by
  sorry

-- lem_chorNextStepEff (Next Step with Effects)
-- Let M be a closed choreography with Θ ; [] ⊢ M : τ | ē and ē ≠ [].
-- Then one of the following holds:
--   (1) M = ℰ[raise_{F(p̄)} V] for some ℰ, V where raise is a redex at p̄, or
--   (2) M = 𝒜₁[𝒜₂[…[V]…]] for a stack of answering contexts where V is a value, or
--   (3) M = ℰ[Δ] for some ℰ, Δ where Δ is a redex at p
theorem lem_chorNextStepEff
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (ē : List Effect) (p: PName)
    (hM : TypedC F D Θ [] M τ ē) :
    -- Case 1: M decomposes as ℰ[raise V]
    (∃ (ctx : EvalCtx) (eff : Effect) (v : Val),
        p ∈ eff.params ∧
        SteppableAll eff.params ctx ∧
        eff ∈ ē ∧
        eff ∉ ctx.boundHandlers ∧
        ctx.fill (.app (.val (.raise eff)) (.val v)) = M) ∨
    -- Case 2: M is a handled value (stack of answering contexts around a value)
    (∃ (ansCtxs : List AnsCtx) (v : Val),
        List.all ansCtxs (fun a => p ∉ a.pn) ∧
        ansCtxs.foldr (fun a acc => a.fill acc) (.val v) = M) ∨
    -- Case 3: M decomposes as ℰ[Δ] where Δ is a redex at p
    (∃ (ctx : EvalCtx) (Δ : Choreo),
        redexAt D Δ p ∧
        ctx.fill Δ = M) := by
  sorry
  -- cases M with
  -- | handle ps h =>


-- lem_chorNextStep (Next Step, effect-free)
-- Let M be a closed choreography with [] ; [] ⊢ M : τ | [].
-- Then one of the following holds:
--   (1) M = ℰ[Δ] for some ℰ, Δ where Δ is a redex at p
--   (2) M = 𝒜₁[𝒜₂[…[V]…]] for a stack of answering contexts where V is a value.
theorem lem_chorNextStep
    (F : List CEffSig) (D : List CProcDef)
    (M : Choreo) (τ : Ty) (p: PName)
    (hM : TypedC F D Θ [] M τ []) :
    -- Case 1: M decomposes as ℰ[Δ] where Δ is a redex at p
     (∃ (ctx : EvalCtx) (Δ : Choreo),
        redexAt D Δ p ∧
        ctx.fill Δ = M) ∨
    -- Case 2: M is a stack of answering contexts around a value
    (∃ (ansCtxs : List AnsCtx) (v : Val),
        List.all ansCtxs (fun a => p ∉ a.pn) ∧
        ansCtxs.foldr (fun a acc => a.fill acc) (.val v) = M) := by
    -- Apply lem_chorNextStepEff and rule out the first case since ē = [].
  sorry

-- lem_contextSub (Context Substitution)
-- If  Θ ; Γ ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
-- and Θ' ; Γ' ⊢ M : τ₁ | ē  (where Γ' is the inner context determined by ℰ),
-- then Θ ; Γ ⊢ ℰ.reverse.fill M : τ₂ | ē.
--
-- Note: Γ' = ctx.depth extra binders prepended to Γ, tracked by the letR steps.
-- Here we state the (Γ = Γ') case (no letR in ctx) for simplicity;
-- the general case follows by induction on ctx.
theorem lem_contextSub
    (F : List CEffSig) (D : List CProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (M : Choreo) (τ₁ τ₂ : Ty) (ē : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē)
    (hM   : TypedC F D Θ' Γ M τ₁ ē) :
    TypedC F D Θ Γ (EvalCtx.fill ctx.reverse M) τ₂ ē := by
  sorry

-- lem_effectsToContexts (Effects to Contexts)
-- If Θ ; Γ ⊢ M : τ | ē, then there exists ℰ such that
--   Θ ; Γ ⊢ ℰ : Θ' | τ' → τ | ē   and   Θ' ; Γ' ⊢ M_r : τ' | ē'
-- for some M_r, τ', ē', where M = ℰ.reverse.fill M_r.
theorem lem_effectsToContexts
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ M τ ē) :
    ∃ (ctx : EvalCtx) (Θ' : PCtx) (M_r : Choreo) (τ' : Ty) (ē' : List Effect),
      TypedEC F D Θ Γ ctx Θ' τ' τ ē ∧
      TypedC F D Θ' Γ M_r τ' ē' ∧
      EvalCtx.fill ctx.reverse M_r = M := by
  sorry

-- ─── Effect erasure lemmas ───────────────────────────────────────────────────

-- lem_typeEffectErase
-- If T = eraseEffTy F(p̄) T, then T does not mention F(p̄) in its effect rows.
theorem lem_typeEffectErase
    (eff : Effect) (τ : Ty) :
    eraseEffTy eff (eraseEffTy eff τ) = eraseEffTy eff τ := by
  sorry

-- lem_effectErase (Effect Erasure)
-- If Θ ; Γ ⊢ M : τ | ē  and  eff ∈ ē,  then
--   Θ ; Γ ⊢ M : eraseEffTy eff τ | eraseEffRow eff ē.
theorem lem_effectErase
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect) (eff : Effect)
    (hM  : TypedC F D Θ Γ M τ ē) :
    TypedC F D Θ Γ M (eraseEffTy eff τ) (eraseEffRow eff ē) := by
  sorry

-- ─── Preservation ────────────────────────────────────────────────────────────

-- lem_preservationSmall (Small Step Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  D ⊢ M ↦^lbl M',
-- then for any p ∈ ps (where lbl = .parts ps), Θ ; Γ ⊢ M' : τ | ē.
theorem lem_preservationSmall
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M M' : Choreo) (τ : Ty) (ē : List Effect) (lbl : CLabel)
    (hM  : TypedC F D Θ Γ M τ ē)
    (hRed : ChoreoRed D M lbl M') :
    TypedC F D Θ Γ M' τ ē := by
  sorry

-- thm_preservation (Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  D ⊢ M --lbl--> M',
-- then for any p (where lbl = .parts [p]), Θ ; Γ ⊢ M' : τ | ē.
theorem thm_preservation
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M M' : Choreo) (τ : Ty) (ē : List Effect) (lbl : CLabel)
    (hM   : TypedC F D Θ Γ M τ ē)
    (hStep : ChoreoStep D M lbl M') :
    TypedC F D Θ Γ M' τ ē := by
  sorry

-- ─── Progress ────────────────────────────────────────────────────────────────

-- lem_progressEff (Progress with Effects)
-- If Θ ; [] ⊢ M : τ | ē, then one of the following holds:
--   (1) M is a value,
--   (2) ∃ M' lbl, ChoreoStep D M lbl M',
--   (3) M = ℰ[𝒜[V]] where eff ∈ ē, eff ∉ bh(ℰ), 𝒜 is a letA stack.
theorem lem_progressEff
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ [] M τ ē) :
    -- Case 1: M is a value
    (∃ v : Val, M = .val v) ∨
    -- Case 2: M steps
    (∃ (M' : Choreo) (lbl : CLabel), ChoreoStep D M lbl M') ∨
    -- Case 3: M decomposes as ℰ[raise V] with unhandled effect
    (∃ (ctx : EvalCtx) (eff : Effect) (v : Val),
        eff ∈ ē ∧
        SteppableAll eff.params ctx ∧
        eff ∉ ctx.boundHandlers ∧
        ctx.fill (.app (.val (.raise eff)) (.val v)) = M) := by
  sorry

-- thm_progress (Progress)
-- If [] ; [] ⊢ M : τ | [], then either M is a value or M steps.
theorem thm_progress
    (F : List CEffSig) (D : List CProcDef)
    (M : Choreo) (τ : Ty)
    (hM : TypedC F D [] [] M τ []) :
    (∃ v : Val, M = .val v) ∨
    (∃ (M' : Choreo) (lbl : CLabel), ChoreoStep D M lbl M') := by
  sorry

end Choreff.Choreo
