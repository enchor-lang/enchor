import Choreff.Choreo.Semantics

/-!
# Commute reduction and evaluation-context typing

`ChoreoCommuteStar` (commute-only reduction) and `TypedEC`, typing an evaluation context as a function from its hole type to the whole term's type.
-/

namespace Choreff.Choreo

-- ─── Commute-only reduction ───────────────────────────────────────────────────
--
-- A single commute step: ℱ[𝒜[M]] → 𝒜[shift(ℱ)[M]] when the condition holds.
-- Condition mirrors ChoreoRed.commute: non-handle frame, OR pn(inner) ⊄ pn(𝒜).
def IsChoreoCommuteStep (Γ : TyCtx) (M M' : CExp) : Prop :=
  ∃ (ℱ : Frame) (𝒜 : AnsCtx) (inner : CExp),
    M  = ℱ.fill (𝒜.fill inner) ∧
    M' = 𝒜.fill ((shiftFrame 0 𝒜.binderCount ℱ).fill inner) ∧
    (¬(∃ H, ℱ = Frame.handle H ∧ H.eff.params.toFinset ⊆ 𝒜.pn Γ))

/-- A commute step under an evaluation context. -/
inductive ChoreoCommuteStep (Γ : TyCtx) : CExp → CExp → Prop where
  | mk (ℰ : EvalCtx) (M M' : CExp) :
      IsChoreoCommuteStep (ℰ.boundVariables ++ Γ) M M' →
      ChoreoCommuteStep Γ (ℰ.fill M) (ℰ.fill M')

/-- Zero or more commute steps. -/
abbrev ChoreoCommuteStar (Γ : TyCtx) : CExp → CExp → Prop :=
  Relation.ReflTransGen (ChoreoCommuteStep Γ)

-- ─── Evaluation context typing ────────────────────────────────────────────────
--
-- Γ ⊢ ℰ : Θ' | τ₁ | ē' → Θ | τ₂ | ē    (`TypedEC 𝔽 𝔻 Θ Γ ℰ Θ' τ₁ τ₂ ē' ē`, Figure 10)
--
-- ℰ takes a hole typed Θ' ; Γ, bv(ℰ) ⊢ • : τ₁ | ē' to a term typed Θ ; Γ ⊢ ℰ[•] : τ₂ | ē.

inductive TypedEC (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    : PCtx → TyCtx → EvalCtx → PCtx → Ty → Ty → EffSet → EffSet → Prop where

  -- [EEmpty]   pn(τ) ⊆ Θ   pn(ē) ⊆ Θ  ⟹  Γ ⊢ • : Θ | τ | ē → Θ | τ | ē
  | empty (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : EffSet) :
      pnTy τ ⊆ Θ →
      pnEffSet ē ⊆ Θ →
      TypedEC 𝔽 𝔻 Θ Γ .nil Θ τ τ ē ē

  -- [EAppR]   Θ ; Γ ⊢ V : τ₂ →_p̄^ē₁ τ₃ | ∅   ē₁ ⊆ ē   Γ ⊢ ℰ : Θ' | τ₁ | ē' → Θ | τ₂ | ē
  --           ⟹  Γ ⊢ V ℰ : Θ' | τ₁ | ē' → Θ | τ₃ | ē
  | appR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (V : Val) (ps : Finset PName) (τ₁ τ₂ τ₃ : Ty) (ē₁ ē ē' : EffSet) :
      TypedEC 𝔽 𝔻 Θ Γ rest Θ' τ₁ τ₂ ē' ē →
      TypedC 𝔽 𝔻 Θ Γ (.val V) (.arrow τ₂ ps ē₁ τ₃) ∅ →
      ē₁ ⊆ ē →   -- algorithmic application (see TypedC.app)
      TypedEC 𝔽 𝔻 Θ Γ (.frame (.appR V) rest) Θ' τ₁ τ₃ ē' ē

  -- [EIf]   Γ ⊢ ℰ : Θ' | τ₁ | ē' → Θ | Bool@p | ē   Θ ; Γ ⊢ M₁ : τ₂ | ē   Θ ; Γ ⊢ M₂ : τ₂ | ē
  --         ⟹  Γ ⊢ if ℰ then M₁ else M₂ : Θ' | τ₁ | ē' → Θ | τ₂ | ē
  --   (Lean asks p ∈ Θ where the paper writes ℰ_p.)
  | ite (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
        (p : PName) (mt me : CExp) (τ₁ τ₂ : Ty) (ē ē' : EffSet) :
      p ∈ Θ →
      TypedEC 𝔽 𝔻 Θ Γ rest Θ' τ₁ (.boolAt p) ē' ē →
      TypedC 𝔽 𝔻 Θ Γ mt τ₂ ē →
      TypedC 𝔽 𝔻 Θ Γ me τ₂ ē →
      TypedEC 𝔽 𝔻 Θ Γ (.frame (.ite p mt me) rest) Θ' τ₁ τ₂ ē' ē

  -- [ELetL]   Θ ; Γ, x:τ ⊢ M : τ₂ | ē   Γ ⊢ ℰ : Θ' | τ₁ | ē' → Θ | τ | ē
  --           ⟹  Γ ⊢ let x:τ = ℰ in M : Θ' | τ₁ | ē' → Θ | τ₂ | ē
  | letL (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (M₂ : CExp) (t τ₁ τ₂ : Ty) (ē ē' : EffSet) :
      TypedEC 𝔽 𝔻 Θ Γ rest Θ' τ₁ t ē' ē →
      TypedC 𝔽 𝔻 Θ (t :: Γ) M₂ τ₂ ē →
      TypedEC 𝔽 𝔻 Θ Γ (.frame (.letL t M₂) rest) Θ' τ₁ τ₂ ē' ē

  -- [ELetR]   Θ ; Γ ⊢ M : τ | ē   Γ, x:τ ⊢ ℰ : Θ' | τ₁ | ē' → Θ | τ₂ | ē
  --           ⟹  Γ ⊢ let x:τ = M in ℰ : Θ' | τ₁ | ē' → Θ | τ₂ | ē
  --
  -- The hole lives under the let binder, so the recursive premise extends Γ by τ.
  | letR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (M : CExp) (t τ₁ τ₂ : Ty) (ē ē' : EffSet) :
      TypedEC 𝔽 𝔻 Θ (t :: Γ) rest Θ' τ₁ τ₂ ē' ē →
      TypedC 𝔽 𝔻 Θ Γ M t ē →
      TypedEC 𝔽 𝔻 Θ Γ (.ans (.letA t M) rest) Θ' τ₁ τ₂ ē' ē

  -- [ESel]   Γ ⊢ ℰ : Θ' | τ₁ | ē' → Θ | τ₂ | ē  ⟹  Γ ⊢ select_{p,q} l ℰ : Θ' | τ₁ | ē' → Θ | τ₂ | ē
  --   (Lean also asks p, q ∈ Θ.)
  | selA (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (p q : PName) (l : BrLabel) (τ₁ τ₂ : Ty) (ē ē' : EffSet) :
      p ∈ Θ → q ∈ Θ →
      TypedEC 𝔽 𝔻 Θ Γ rest Θ' τ₁ τ₂ ē' ē →
      TypedEC 𝔽 𝔻 Θ Γ (.ans (.selA p q l) rest) Θ' τ₁ τ₂ ē' ē

  -- [EHandle]   Θ ; Γ ⊢ H : F(p̄) | τ_r → τ₂ | ē   Γ ⊢ ℰ : Θ' | τ₁ | ē' → p̄ | τ_r | ē ∪ {F(p̄)}
  --             ⟹  Γ ⊢ handle ℰ with H : Θ' | τ₁ | ē' → Θ | τ₂ | ē
  --   The handler judgment is inlined as in [THandle]; Lean also asks pn(ℰ) ⊆ p̄.
  | hdl (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
        (H : CHandler) (τ₁ τ₂ : Ty) (ē ē': EffSet) (rs : Finset PName) (sig : CEffSig) :
      sig ∈ 𝔽 →
      sig.name = H.eff.name →
      H.eff.params.length = sig.params.length →
      H.eff.params.Nodup →
      H.effVarTy = substPNamesTy sig.params H.eff.params sig.argType →
      H.contVarTy = .arrow (substPNamesTy sig.params H.eff.params sig.retType) rs ē τ₂ →
      H.eff.params.toFinset ⊆ pnTy H.contVarTy ∧ pnTy H.contVarTy ⊆ Θ →
      EvalCtx.pn Γ rest ⊆ H.eff.params.toFinset →
      TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.contVarTy :: H.effVarTy :: Γ) H.effBody τ₂ ē →
      TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.retVarTy :: Γ) H.retBody τ₂ ē →
      TypedEC 𝔽 𝔻 H.eff.params.toFinset Γ rest Θ' τ₁ H.retVarTy ē' (insert H.eff ē) →
      TkTight Γ H →   -- tightness (as in TypedC.handle)
      TypedEC 𝔽 𝔻 Θ Γ (.frame (.handle H) rest) Θ' τ₁ τ₂ ē' ē

  -- [ESub]   Γ ⊢ ℰ : Θ' | τ₁ | ē₁ → Θ | τ₂ | ē₂   pn(τ₁') ⊆ Θ'   pn(ē₁') ⊆ Θ'
  --          Θ ⊢ τ₁' ≤ τ₁   Θ ⊢ τ₂ ≤ τ₂'   Θ ⊢ ē₁' ≤ ē₁   Θ ⊢ ē₂ ≤ ē₂'
  --          ⟹  Γ ⊢ ℰ : Θ' | τ₁' | ē₁' → Θ | τ₂' | ē₂
  | sub (Θ : PCtx) (Γ : TyCtx) (ℰ : EvalCtx) (Θ' : PCtx)
        (τ₁ τ₂ τ₁' τ₂' : Ty) (ē₁ ē₂ ē₁' ē₂' : EffSet) :
      pnTy τ₁' ⊆ Θ' →
      pnEffSet ē₁' ⊆ Θ' →
      TySub Θ τ₁' τ₁ →
      TySub Θ τ₂ τ₂' →
      EffSet.Sub Θ ē₁' ē₁ →
      EffSet.Sub Θ ē₂ ē₂' →
      TypedEC 𝔽 𝔻 Θ Γ ℰ Θ' τ₁ τ₂ ē₁ ē₂ →
      TypedEC 𝔽 𝔻 Θ Γ ℰ Θ' τ₁' τ₂' ē₁' ē₂'

/-- [EHandle] with the signature's parameters named `qs` and the two scope premises
separate (as `TypedC.handle_qs`). -/
theorem TypedEC.hdl_qs {𝔽 : List CEffSig} {𝔻 : List CProcDef} (Θ : PCtx) (Γ : TyCtx)
    (rest : EvalCtx) (Θ' : PCtx) (H : CHandler) (τ₁ τ₂ : Ty) (ē ē' : EffSet)
    (qs : List PName) (rs : Finset PName) (sig : CEffSig) (hSig : sig ∈ 𝔽) (hName : sig.name = H.eff.name)
    (hSigPs : sig.params = qs) (hLen : H.eff.params.length = qs.length)
    (hNodup : H.eff.params.Nodup)
    (hT1 : H.effVarTy = substPNamesTy qs H.eff.params sig.argType)
    (hTk : H.contVarTy = .arrow (substPNamesTy qs H.eff.params sig.retType) rs ē τ₂)
    (hIn : H.eff.params.toFinset ⊆ pnTy H.contVarTy) (hTkPn : pnTy H.contVarTy ⊆ Θ)
    (hRestPn : EvalCtx.pn Γ rest ⊆ H.eff.params.toFinset)
    (hEff : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.contVarTy :: H.effVarTy :: Γ) H.effBody τ₂ ē)
    (hRet : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.retVarTy :: Γ) H.retBody τ₂ ē)
    (hRest : TypedEC 𝔽 𝔻 H.eff.params.toFinset Γ rest Θ' τ₁ H.retVarTy ē' (insert H.eff ē))
    (hTT : TkTight Γ H) : TypedEC 𝔽 𝔻 Θ Γ (.frame (.handle H) rest) Θ' τ₁ τ₂ ē' ē := by
  subst hSigPs
  exact .hdl Θ Γ rest Θ' H τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk ⟨hIn, hTkPn⟩
    hRestPn hEff hRet hRest hTT

end Choreff.Choreo
