import Choreff.Choreo.Semantics

/-!
# Commute reduction and evaluation-context typing

`ChoreoCommuteRed` (commute-only reduction) and `TypedEC`, typing an evaluation context as a function from its hole type to the whole term's type.
-/

namespace Choreff.Choreo

-- ─── Commute-only reduction ───────────────────────────────────────────────────
--
-- A single commute step: ℱ[𝒜[M]] → 𝒜[shift(ℱ)[M]] when the condition holds.
-- Condition mirrors ChoreoRed.commute: non-handle frame, OR pn(inner) ⊄ pn(𝒜).
def IsChoreoCommuteStep (Γ : TyCtx) (m m' : Choreo) : Prop :=
  ∃ (f : Frame) (a : AnsCtx) (inner : Choreo),
    m  = f.fill (a.fill inner) ∧
    m' = a.fill ((shiftFrame 0 a.binderCount f).fill inner) ∧
    (¬(∃ H, f = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.blk Γ))

-- Reflexive-transitive closure of commute steps, closed under evaluation contexts.
inductive ChoreoCommuteRed (D : List CProcDef) : TyCtx → Choreo → Choreo → Prop where
  | base (Γ : TyCtx) (m : Choreo) :
      ChoreoCommuteRed D Γ m m
  | step (Γ : TyCtx) (m m'' m' : Choreo) :
      IsChoreoCommuteStep Γ m m'' →
      ChoreoCommuteRed D Γ m'' m' →
      ChoreoCommuteRed D Γ m m'
  | lift (Γ : TyCtx) (ctx : EvalCtx) (m m' : Choreo) :
      ChoreoCommuteRed D (ctx.boundVariables ++ Γ) m m' →
      ChoreoCommuteRed D Γ (ctx.fill m) (ctx.fill m')
  | trans (Γ : TyCtx) (m1 m2 m3 : Choreo) :
      ChoreoCommuteRed D Γ m1 m2 →
      ChoreoCommuteRed D Γ m2 m3 →
      ChoreoCommuteRed D Γ m1 m3

-- ─── Evaluation context typing ────────────────────────────────────────────────
--
-- TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂
-- means: in outer context Θ; Γ, the evaluation context ctx maps a hole of
-- type τ₁ (in inner process context Θ') to result type τ₂, under effects ē.
--
-- Rules [EEmpty], [EAppL], [EAppR], [EIf], [ELetL], [ELetR], [ESelect], [EHandle].

inductive TypedEC (F : List CEffSig) (D : List CProcDef)
    : PCtx → TyCtx → EvalCtx → PCtx → Ty → Ty → List Effect → List Effect → Prop where

  -- [EEmpty]  pnTy τ ⊆ Θ     pnEffSet ē ⊆ Θ
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ • : Θ ; τ ∣ ē → τ | ē
  | empty (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect) :
      pnTy τ ⊆ Θ →
      pnEffSet ē ⊆ Θ →
      TypedEC F D Θ Γ .nil Θ τ τ ē ē

  -- [EAppL]   Θ ; Γ ⊢ M : τ₂ | ē   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → (τ₂ →_p̄^ē τ₃) | ē
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ ℰ M : Θ' ; τ₁ ∣ ē' → τ₃ | ē
  -- | appL (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
  --        (m₂ : Choreo) (ps : List PName) (τ₁ τ₂ τ₃ : Ty) (ē ē' : List Effect) :
  --     TypedEC F D Θ Γ rest Θ' τ₁ (.arrow τ₂ ps ē τ₃) ē' ē →
  --     TypedC F D Θ Γ m₂ τ₂ ē →
  --     TypedEC F D Θ Γ (.frame (.appL m₂) rest) Θ' τ₁ τ₃ ē' ē

  -- [EAppR]   Θ ; Γ ⊢ V : τ₂ →_p̄^ē τ₃   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ V ℰ : Θ' ; τ₁ ∣ ē' → τ₃ | ē
  | appR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (v : Val) (ps : List PName) (τ₁ τ₂ τ₃ : Ty) (ē₁ ē ē' : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ τ₂ ē' ē →
      TypedC F D Θ Γ (.val v) (.arrow τ₂ ps ē₁ τ₃) [] →
      ē₁ ⊆ ē →   -- pn-tight: algorithmic application (see TypedC.app)
      TypedEC F D Θ Γ (.frame (.appR v) rest) Θ' τ₁ τ₃ ē' ē

  -- [EIf]   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → Bool@p | ē   Θ ; Γ ⊢ Mₜ : τ₂ | ē   Θ ; Γ ⊢ Mₑ : τ₂ | ē
  --         ──────────────────────────────────────────────────────────────────────────────────
  --         Θ ; Γ ⊢ if ℰ then Mₜ else Mₑ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  | ite (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
        (p : PName) (ps : List PName) (mt me : Choreo) (τ₁ τ₂ : Ty) (ē ē' : List Effect) :
      p ∈ Θ →
      TypedEC F D Θ Γ rest Θ' τ₁ (.baseat "Bool" p) ē' ē →
      TypedC F D Θ Γ mt τ₂ ē →
      TypedC F D Θ Γ me τ₂ ē →
      TypedEC F D Θ Γ (.frame (.ite p mt me) rest) Θ' τ₁ τ₂ ē' ē

  -- [ELetL]   Θ ; Γ, t ⊢ M₂ : τ₂ | ē   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → t | ē
  --           ──────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ let t = ℰ in M₂ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  | letL (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m₂ : Choreo) (ps : List PName) (t τ₁ τ₂ : Ty) (ē ē' : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ t ē' ē →
      TypedC F D Θ (t :: Γ) m₂ τ₂ ē →
      TypedEC F D Θ Γ (.frame (.letL t m₂) rest) Θ' τ₁ τ₂ ē' ē

  -- [ELetR]   Θ ; Γ ⊢ M : t | ē   Θ ; Γ, t ⊢ ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  --           ──────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ let t = M in ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  --
  -- The hole lives under the let binder, so the recursive premise extends Γ by t.
  | letR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m : Choreo) (t τ₁ τ₂ : Ty) (ē ē' : List Effect) :
      TypedEC F D Θ (t :: Γ) rest Θ' τ₁ τ₂ ē' ē →
      TypedC F D Θ Γ m t ē →
      TypedEC F D Θ Γ (.ans (.letA t m) rest) Θ' τ₁ τ₂ ē' ē

  -- [ESelect]   p, q ∈ Θ   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  --             ────────────────────────────────────────────
  --             Θ ; Γ ⊢ select_{p,q} l ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  | selA (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (p q : PName) (l : BrLabel) (τ₁ τ₂ : Ty) (ē ē' : List Effect) :
      p ∈ Θ → q ∈ Θ →
      TypedEC F D Θ Γ rest Θ' τ₁ τ₂ ē' ē →
      TypedEC F D Θ Γ (.ans (.selA p q l) rest) Θ' τ₁ τ₂ ē' ē

  -- [EHandle]   Θ ; Γ ⊢ H : F(p̄) | t → τ₂ | ē   p̄ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → t | (F(p̄) :: ē)
  --             ────────────────────────────────────────────────────────────────────────────
  --             Θ ; Γ ⊢ handle_p̄ ℰ with H : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  | hdl (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
        (h : CHandler) (τ₁ τ₂ : Ty) (ē ē': List Effect) (rs : List PName) (sig : CEffSig) :
      sig ∈ F →
      sig.name = h.eff.name →
      h.eff.params.length = sig.params.length →
      h.eff.params.Nodup →
      h.effVarTy = substPNamesTy sig.params h.eff.params sig.argType →
      h.contVarTy = .arrow (substPNamesTy sig.params h.eff.params sig.retType) rs ē τ₂ →
      h.eff.params.toFinset ⊆ pnTy h.contVarTy ∧ pnTy h.contVarTy ⊆ Θ →
      EvalCtx.pn Γ rest ⊆ h.eff.params.toFinset →
      TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ₂ ē →
      TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody τ₂ ē →
      TypedEC F D h.eff.params.toFinset Γ rest Θ' τ₁ h.retVarTy ē' (h.eff :: ē) →
      TkTight Γ h →   -- pn-tight (as in TypedC.handle)
      TypedEC F D Θ Γ (.frame (.handle h) rest) Θ' τ₁ τ₂ ē' ē

  -- [ESub]   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē₁' → τ₂ | ē₁
  --          pnTy τ₁', pnTy τ₂', pnEffSet ē₁', pnEffSet ē₂' ⊆ Θ'
  --          τ₁' <: τ₁   τ₂ <: τ₂'  ē₁' ⊆ ē₁   ē₂ ⊆ ē₂'
  --          ───────────────────────────────────────────────────────────────────────────────
  --          Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē₁' → τ₃ | ē₂
  | sub (Θ : PCtx) (Γ : TyCtx) (ℰ : EvalCtx) (Θ' : PCtx)
        (τ₁ τ₂ τ₁' τ₂' : Ty) (ē₁ ē₂ ē₁' ē₂' : List Effect) :
      pnTy τ₁' ⊆ Θ' →
      pnEffSet ē₁' ⊆ Θ' →
      TySub Θ τ₁' τ₁ →
      TySub Θ τ₂ τ₂' →
      EffSet.Sub Θ ē₁' ē₁ →
      EffSet.Sub Θ ē₂ ē₂' →
      TypedEC F D Θ Γ ℰ Θ' τ₁ τ₂ ē₁ ē₂ →
      TypedEC F D Θ Γ ℰ Θ' τ₁' τ₂' ē₁' ē₂'

/-- [EHandle] with the signature's parameters named `qs` and the two scope premises
separate (as `TypedC.handle_qs`). -/
theorem TypedEC.hdl_qs {F : List CEffSig} {D : List CProcDef} (Θ : PCtx) (Γ : TyCtx)
    (rest : EvalCtx) (Θ' : PCtx) (h : CHandler) (τ₁ τ₂ : Ty) (ē ē' : List Effect)
    (qs rs : List PName) (sig : CEffSig) (hSig : sig ∈ F) (hName : sig.name = h.eff.name)
    (hSigPs : sig.params = qs) (hLen : h.eff.params.length = qs.length)
    (hNodup : h.eff.params.Nodup)
    (hT1 : h.effVarTy = substPNamesTy qs h.eff.params sig.argType)
    (hTk : h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē τ₂)
    (hIn : h.eff.params.toFinset ⊆ pnTy h.contVarTy) (hTkPn : pnTy h.contVarTy ⊆ Θ)
    (hRestPn : EvalCtx.pn Γ rest ⊆ h.eff.params.toFinset)
    (hEff : TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ₂ ē)
    (hRet : TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody τ₂ ē)
    (hRest : TypedEC F D h.eff.params.toFinset Γ rest Θ' τ₁ h.retVarTy ē' (h.eff :: ē))
    (hTT : TkTight Γ h) : TypedEC F D Θ Γ (.frame (.handle h) rest) Θ' τ₁ τ₂ ē' ē := by
  subst hSigPs
  exact .hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk ⟨hIn, hTkPn⟩
    hRestPn hEff hRet hRest hTT

-- ─── Section 5.1: Properties of Choreography ─────────────────────────────────

-- ─── Lemmas and Theorems ─────────────────────────────────────────────────────

-- ─── Process-name substitution monotonicity ──────────────────────────────────
-- These lemmas are needed in TypedC.pn_subset_pctx and placed here to be in scope.

end Choreff.Choreo
