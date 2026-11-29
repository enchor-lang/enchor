import Choreff.Choreo.Typing.Weakening

/-!
# Inversion

Inversion lemmas for `TypedC`, chasing through `TypedC.sub` wrappers.
-/

namespace Choreff.Choreo

-- TypedC.inv_app: invert TypedC for an application.
-- Returns: ∃ t ps, m1 : (t →_ps^ē τ) | ē  ∧  m2 : t | ē
lemma TypedC.inv_app
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    (hM : TypedC 𝔽 𝔻 Θ Γ (.app V m) τ ē) :
    ∃ t ps ē₁, TypedC 𝔽 𝔻 Θ Γ (.val V) (.arrow t ps ē₁ τ) ē ∧ ē₁ ⊆ ē ∧
      TypedC 𝔽 𝔻 Θ Γ m t ē := by
  generalize h : (CExp.app V m) = M at hM
  induction hM generalizing V m with
  | app _ _ _ _ t _ ps ē₁ _ hv hē₁ hm =>
    simp only [CExp.app.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨t, ps, ē₁, hv, hē₁, hm⟩
  | sub Θ Γ _ τ₁ τ₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨τ', ps', ēl, hm1', hēl, hm2'⟩ := ihInner hΓ h
    have hm1Pn := TypedC.pn_subset_pctx hWFF hWFD hm1'
    simp only [pnTy] at hm1Pn
    have hTyPn := TySub.pnTy_right_subset hTySub
    have hArrowPn : pnTy (.arrow τ' ps' ēl τ₂) ⊆ Θ := by
      have h := hm1Pn.2.1
      simp only [pnTy, Finset.union_subset_iff] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, hTyPn⟩, h.2⟩
    have hPnEq : pnTy (τ'.arrow ps' ēl τ₁) = pnTy (τ'.arrow ps' ēl τ₂) := by
      simp only [pnTy]; rw [hTySub.pnTy_eq]
    have hWFm1' := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm1' hΓ
    have hWFm2' := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm2' hΓ
    have hT'Θ : pnTy τ' ⊆ Θ := (TypedC.pn_subset_pctx hWFF hWFD hm2').2.1
    simp only [TyEffNodup] at hWFm1'
    have hElSub : EffSet.Sub Θ ēl ēl := by
      refine ⟨?_, EffSet.subset_refl _, hWFm1'.1.1⟩
      have h := hm1Pn.2.1
      simp only [Finset.union_subset_iff] at h
      exact h.2
    exact ⟨τ', ps', ēl,
      TypedC.sub _ _ _ _ _ _ _ hm1'
        (TySub.arrow τ' τ₁ τ' τ₂ ps' ps' ēl ēl (TySub.refl τ' hT'Θ hWFm2'.1) hTySub
          hPnEq.subset hArrowPn hElSub hPnEq.symm.subset)
        hEffSub,
      EffSet.subset_trans hēl hEffSub.2.1,
      TypedC.sub _ _ _ _ _ _ _ hm2' (TySub.refl τ' hT'Θ hWFm2'.1) hEffSub⟩
  | _ => simp at h

-- TypedC.inv_ite: invert TypedC for a conditional.
-- Returns: p_owner ∈ Θ  ∧  cond : Bool@p_owner | ē  ∧  branches : τ | ē
lemma TypedC.inv_ite
    (hM : TypedC 𝔽 𝔻 Θ Γ (.ite p_owner m M₁ M₂) τ ē) :
    p_owner ∈ Θ ∧ TypedC 𝔽 𝔻 Θ Γ m (.boolAt p_owner) ē ∧
    TypedC 𝔽 𝔻 Θ Γ M₁ τ ē ∧ TypedC 𝔽 𝔻 Θ Γ M₂ τ ē := by
  generalize h : (CExp.ite p_owner m M₁ M₂) = M at hM
  induction hM generalizing p_owner m M₁ M₂ with
  | ite _ _ _ _ _ p _ _ hp hm hmt hme =>
    simp only [CExp.ite.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hp, hm, hmt, hme⟩
  | sub _ _ _ τ₁ τ₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨hpΘ, hm', hmt', hme'⟩ := ihInner h
    exact ⟨hpΘ,
      TypedC.sub _ _ _ _ _ _ _ hm' (TySub.boolAt p_owner hpΘ) hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hmt' hTySub hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hme' hTySub hEffSub⟩
  | _ => simp at h

-- TypedC.inv_letIn: invert TypedC for a let expression.
-- Returns: M₁ : τ | ē  ∧  M₂ (under τ) : τ₂ | ē
-- Note: the type annotation τ in .letIn τ M₁ M₂ pins the type of M₁ exactly.
lemma TypedC.inv_letIn
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    (hM : TypedC 𝔽 𝔻 Θ Γ (.letIn τ M₁ M₂) τ₂ ē) :
    pnTy τ ⊆ Θ ∧ TyEffNodup τ ∧ TypedC 𝔽 𝔻 Θ Γ M₁ τ ē ∧ TypedC 𝔽 𝔻 Θ (τ :: Γ) M₂ τ₂ ē := by
  generalize h : (CExp.letIn τ M₁ M₂) = M at hM
  induction hM generalizing τ M₁ M₂ with
  | letIn _ _ _ _ _ _ _ hm1 hm2 =>
    simp only [CExp.letIn.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hWFt := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm1 hΓ
    exact ⟨(hm1.pn_subset_pctx hWFF hWFD).2.1, hWFt.1, hm1, hm2⟩
  | sub _ _ _ τ₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨ht, hWFt, hm1', hm2'⟩ := ihInner hΓ h
    have hWFm1' := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm1' hΓ
    exact ⟨ht, hWFt,
      TypedC.sub _ _ _ _ _ _ _ hm1' (TySub.refl τ ht hWFm1'.1) hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hm2' hTySub hEffSub⟩
  | _ => simp at h

-- letIn_annotation_tight: a `let` annotation mentions only participants of the
-- bound term (no annotation mentions `p` while `p ∉ pn(M₁)`).
lemma letIn_annotation_tight
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    (hM : TypedC 𝔽 𝔻 Θ Γ (.letIn t M₁ M₂) τ ē) :
    pnTy t ⊆ pnCExp Γ M₁ :=
  pnTy_sub_pnCExp hWFF hWFD (TypedC.inv_letIn hWFF hWFD hΓ hM).2.2.1

-- TypedC.inv_sel: invert TypedC for a select expression.
-- Returns: p ∈ Θ  ∧  q ∈ Θ  ∧  body : τ | ē
lemma TypedC.inv_sel
    (hM : TypedC 𝔽 𝔻 Θ Γ (.select p q l m) τ ē) :
    p ∈ Θ ∧ q ∈ Θ ∧ TypedC 𝔽 𝔻 Θ Γ m τ ē := by
  generalize h : (CExp.select p q l m) = M at hM
  induction hM generalizing p q l m with
  | sel _ _ _ _ _ _ _ _ hp hq hm =>
    simp only [CExp.select.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hp, hq, hm⟩
  | sub _ _ _ _ τ₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨hp, hq, hm'⟩ := ihInner h
    exact ⟨hp, hq, TypedC.sub _ _ _ _ _ _ _ hm' hTySub hEffSub⟩
  | _ => simp at h

-- TypedC.inv_handle: invert TypedC for a handle expression.
-- Returns the inner (pre-sub) structural decomposition with a TySub/EffSet.sub witness.
-- The result carries the inner result type t and effects ē₀ (with t ≤ τ, ē₀ ⊆ ē) so
-- that the caller can use them with TypedEC.hdl and then wrap via TypedC.sub.
--
-- NOTE: the handle case of TypedC.decompose_fill cannot use this lemma directly to
-- build a TypedEC.hdl, because TypedEC.hdl requires tk = .arrow τ₂ rs ē τ (embedding
-- the *outer* ē and τ), but effBody is only typed under tk₀ = .arrow t2 rs ē₀ t
-- (the inner ones). Upgrading from tk₀ to tk requires a context-narrowing lemma
-- (TySub tk₀ tk holds, but we need a narrowing lemma to re-type effBody under tk).
-- Therefore TypedC.decompose_fill leaves the handle case as sorry pending that lemma.
lemma TypedC.inv_handle
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    (hM : TypedC 𝔽 𝔻 Θ Γ (.handle m H) τ ē) :
    ∃ (t : Ty) (ē₀ : EffSet) (qs : List PName) (rs : Finset PName) (sig : CEffSig),
      TySub Θ t τ ∧ EffSet.Sub Θ ē₀ ē ∧
      TyEffNodup H.effVarTy ∧ TyEffNodup H.retVarTy ∧ TyEffNodup H.contVarTy ∧
      sig ∈ 𝔽 ∧ sig.name = H.eff.name ∧ sig.params = qs ∧
      H.eff.params.length = qs.length ∧ H.eff.params.Nodup ∧
      H.effVarTy = substPNamesTy qs H.eff.params sig.argType ∧
      H.contVarTy = .arrow (substPNamesTy qs H.eff.params sig.retType) rs ē₀ t ∧ H.eff.params.toFinset ⊆ pnTy H.contVarTy ∧ pnTy H.contVarTy ⊆ Θ ∧
      TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.contVarTy :: H.effVarTy :: Γ) H.effBody t ē₀ ∧
      TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.retVarTy :: Γ) H.retBody t ē₀ ∧
      TypedC 𝔽 𝔻 H.eff.params.toFinset Γ m H.retVarTy (insert H.eff ē₀) ∧
      pnCHandler Γ H ⊆ pnTy H.contVarTy ∧ TkTight Γ H := by
  generalize heq : (CExp.handle m H) = M at hM
  induction hM generalizing m H with
  | handle Θ _ _ _ t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm hTT =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    have hTH := handler_pn_tight hWFF hWFD hSig hSigPs hLen hT1 hIn hEff hRet hm
    simp only [CExp.handle.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    -- Extract pnTy t ⊆ Θ and pnEffSet ē ⊆ Θ from hTkPn and hTk
    have hTPn : pnTy t ⊆ Θ := by
      rw [hTk] at hTkPn; simp only [pnTy] at hTkPn
      exact Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hTkPn
    have hEffPn : pnEffSet ē ⊆ Θ := by
      rw [hTk] at hTkPn; simp only [pnTy] at hTkPn
      exact Finset.Subset.trans Finset.subset_union_right hTkPn
    have hWFm := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm hΓ
    have hWFret := well_typed_tyEffNodup_effSetNodup hWFF hWFD hRet (by simp; exact ⟨hWFm.1, hΓ⟩)
    have hWFSig := hWFF.2 _ hSig
    have hWFtx : TyEffNodup (substPNamesTy qs H.eff.params sig.argType) := by
      have hWFarg := hWFSig.2.1
      rw [WFEffSig, hSigPs] at hWFSig
      exact TyEffNodup.substPNames _ _ _ hNodup hLen hWFSig.2.1 hWFSig.2.2.2.1
    have hWFtk : TyEffNodup ((substPNamesTy qs H.eff.params sig.retType).arrow rs ē t) := by
      simp [TyEffNodup]
      rw [WFEffSig, hSigPs] at hWFSig
      exact ⟨hWFret.2, TyEffNodup.substPNames _ _ _ hNodup hLen hWFSig.2.2.1 hWFSig.2.2.2.2, hWFret.1⟩
    exact ⟨t, _, qs, rs, sig,
      TySub.refl t hTPn hWFret.1, ⟨hEffPn, EffSet.subset_refl _, hWFret.2⟩,
      (by rw [hT1]; exact hWFtx), hWFm.1, (by rw [hTk]; exact hWFtk),
      hSig, hName, hSigPs, hLen, hNodup, hT1, hTk, hIn, hTkPn, hEff, hRet, hm, hTH, hTT⟩
  | sub Θ _ _ τ₁ τ₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨t, ē₀, qs, rs, sig,
      hSub, hESub, hWFtx, hWFtr, hWFtk, hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hPn,
      hEff, hRet, hm, hTH⟩ := ihInner hΓ heq
    exact ⟨t, ē₀, qs, rs, sig,
      TySub.trans _ _ _ hSub hTySub,
      ⟨hEffSub.1, EffSet.subset_trans hESub.2.1 hEffSub.2.1, hEffSub.2.2⟩,
      hWFtx, hWFtr, hWFtk,
      hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hPn, hEff, hRet, hm, hTH⟩
  | _ => simp at heq

lemma TypedC.inv_call
    (hWFD : WFProcDefs 𝔽 𝔻)
    (hM: TypedC 𝔽 𝔻 Θ Γ (.call f ps) τ ē) :
    ∃ qs M τ' ē',
      { name := f, params := qs, body := M, ty := τ', effs := ē' } ∈ 𝔻
      ∧ ps.length = qs.length ∧ ps.Nodup
      ∧ TySub Θ (substPNamesTy qs ps τ') τ ∧ EffSet.Sub Θ (substPNamesEffSet qs ps ē') ē := by
  generalize heq : (CExp.call f ps) = M at hM
  induction hM with
  | call _ _ _ _ qs _ _ _ hDef hLen hNodup hPs =>
    obtain ⟨rfl⟩ := heq
    have hWFDef := hWFD.2 _ hDef
    simp [WFProcDef] at hWFDef
    exact ⟨_, _, _, _, hDef, hLen, hNodup, TySub.refl _
      (Finset.Subset.trans (procsub_in_ty _ _ _ hLen hWFDef.2.2.2.1) hPs)
      (TyEffNodup.substPNames _ _ _ hNodup hLen hWFDef.2.2.2.1 hWFDef.2.2.2.2.2.1),
      ⟨Finset.Subset.trans (procsub_in_effrow _ _ _ hLen hWFDef.2.2.2.2.1) hPs, by simp,
      effSetNodup_substPNames _ _ _ hNodup hLen hWFDef.2.2.2.2.1 hWFDef.2.2.2.2.2.2⟩⟩
  | sub _ _ _ τ₁ τ₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨qs, M, τ', ē', hDef, hLen, hNodup, hTySub', hEffSub'⟩ := ihInner heq
    exact ⟨qs, M, τ', ē', hDef, hLen, hNodup, TySub.trans _ _ _ hTySub' hTySub, ⟨hEffSub.1, EffSet.subset_trans hEffSub'.2.1 hEffSub.2.1, hEffSub.2.2⟩⟩
  | _ => simp at heq

lemma TypedC.inv_var
    (hM: TypedC 𝔽 𝔻 Θ Γ (.val (.var x)) τ ē) (hΓ : WFTyCtx Γ):
    ∃ t, Γ[x]? = some t ∧ TyEffNodup t ∧ TySub Θ t τ := by
  generalize heq : (CExp.val (Val.var x)) = M at hM
  induction hM with
  | var _ Γ _ t hLookup hPn =>
    obtain ⟨rfl⟩ := heq
    have htInΓ : t ∈ Γ := List.mem_of_getElem? hLookup
    exact ⟨_, hLookup, hΓ _ htInΓ, TySub.refl _ (Finset.Subset.trans hPn (Finset.Subset.refl _)) (hΓ _ htInΓ)⟩
  | sub Θ _ _ τ₁ τ₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨t, hLookup, hNodup, hTySub'⟩ := ihInner hΓ heq
    exact ⟨t, hLookup, hNodup, TySub.trans _ _ _ hTySub' hTySub⟩
  | _ => simp at heq

lemma TypedC.inv_const
    (hM: TypedC 𝔽 𝔻 Θ Γ (.val (.const c p)) τ ē) :
    τ = .boolAt p ∧  p ∈ Θ := by
  generalize heq : (CExp.val (Val.const c p)) = M at hM
  induction hM with
  | const _ _ _ α hp =>
    obtain ⟨rfl⟩ := heq
    exact ⟨rfl, hp⟩
  | sub Θ _ _ τ₁ τ₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨hConstTy, hp⟩ := ihInner heq
    cases hTySub with
    | boolAt => exact ⟨hConstTy, hp⟩
    | arrow => contradiction
  | _ => simp at heq

-- ─── Helpers: TySub on boolAt is reflexive-only ──────────────────────────────

private theorem tySub_boolAt_right {Θ : PCtx} {p : PName} {τ : Ty}
    (h : TySub Θ τ (.boolAt p)) : τ = .boolAt p := by
  cases h; rfl

private theorem tySub_boolAt_left {Θ : PCtx} {p : PName} {τ : Ty}
    (h : TySub Θ (.boolAt p) τ) : τ = .boolAt p := by
  cases h; rfl

-- ─── TypedC.inv_lam ─────────────────────────────────────────────────────────────
-- Inversion for a lambda value typed at an arrow type.
-- Uses existential return (instead of fixing arrow components) to allow induction.
lemma TypedC.inv_lam
    (hM : TypedC 𝔽 𝔻 Θ Γ (.val (.lam ty body)) τ ē_outer) :
    ∃ t τ' ps ē, τ = .arrow t ps ē τ' ∧ TyEffNodup ty ∧
    pnTy (.arrow t ps ē τ') ⊆ Θ ∧ TySub Θ t ty ∧ TypedC 𝔽 𝔻 (pnTy τ) (ty :: Γ) body τ' ē := by
  generalize h : (CExp.val (Val.lam ty body)) = M at hM
  -- No generalizing: ihInner is already the existential (not a function).
  induction hM with
  | abs Θ _ ty_abs t'_abs ps_abs ē_abs body_abs hBody_abs hNodup hPn_abs =>
    simp only [CExp.val.injEq, Val.lam.injEq] at h
    obtain ⟨rfl, rfl⟩ := h  -- ty_abs := ty, body_abs := body
    have hTyPn : pnTy ty ⊆ Θ := by
      simp only [pnTy, Finset.union_subset_iff] at hPn_abs
      exact hPn_abs.1.1.2
    exact ⟨ty, t'_abs, ps_abs, ē_abs, rfl, hNodup, hPn_abs, TySub.refl ty hTyPn hNodup, hBody_abs⟩
  | sub Θ _ _ t_mid _ ē_mid _ _ hTySub hEffSub ihInner =>
    -- ihInner : h_premise → ∃ ...; apply it to h which is still in scope
    obtain ⟨t_a, t'_a, ps_a, ē_a, hτ, hNodup, hPn, hSub, hBody⟩ := ihInner h
    subst hτ
    cases hTySub with
    | arrow _ _ τ₂ τ₂' _ ps0' _ e2 hCont hCo hPnSub hTheta0 hEff =>
      have hCo' : TySub (pnTy (τ₂.arrow ps0' e2 τ₂')) t'_a τ₂' := by
        apply TySub.mono _ (TySub.self_ctx hCo)
        simp only [pnTy]
        exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
      have hEff' : EffSet.Sub (pnTy (τ₂.arrow ps0' e2 τ₂')) ē_a e2 := by
        exact ⟨Finset.subset_union_right, hEff.2⟩
      exact ⟨τ₂, τ₂', ps0', e2, rfl, hNodup, hTheta0,
             TySub.trans _ _ _ hCont hSub,
             TypedC.sub _ _ _ _ _ _ _ (TypedC.mono_pctx 𝔽 𝔻 _ _ _ _ _ _ hBody hPnSub) hCo' hEff'⟩
  | _ => simp at h

-- ─── TypedC.inv_com ─────────────────────────────────────────────────────────────
-- Inversion for a communication value typed at an arrow type.
-- Uses existential return to avoid fixing arrow index components.
lemma TypedC.inv_com
    (hM : TypedC 𝔽 𝔻 Θ Γ (.val (.com p q)) τ ē_outer) :
    ∃ (ps_c : Finset PName) (ē_c : EffSet),
    p ∈ Θ ∧ q ∈ Θ ∧ τ = .arrow (.boolAt p) ps_c ē_c (.boolAt q) := by
  generalize h : (CExp.val (Val.com p q)) = M at hM
  -- No generalizing: ihInner takes the premise h.
  induction hM with
  | com _ _ p0 q0 hp0 hq0 =>
    simp only [CExp.val.injEq, Val.com.injEq] at h
    obtain ⟨rfl, rfl⟩ := h  -- p0 := p, q0 := q
    exact ⟨∅, ∅, hp0, hq0, rfl⟩
  | sub _ _ _ t_mid _ ē_mid _ _ hTySub _ ihInner =>
    obtain ⟨ps_c, ē_c, hp, hq, hτ⟩ := ihInner h
    subst hτ
    cases hTySub with
    | arrow τ₁ τ₁' τ₂ τ₂' ps0 ps0' e1 e2 hCont hCo _ _ hEff =>
      have ht2  : τ₂  = .boolAt p := tySub_boolAt_right hCont
      have ht2' : τ₂' = .boolAt q := tySub_boolAt_left hCo
      subst ht2; subst ht2'
      exact ⟨ps0', e2, hp, hq, rfl⟩
  | _ => simp at h

-- ─── TypedC.inv_raise ───────────────────────────────────────────────────────────
-- Inversion for a raise term.  `raise_{eff} V` has type
-- sig.retType[sig.params := eff.params] and effect set [eff]; subtyping
-- can only widen the type upwards and keep eff in the effect set.
lemma TypedC.inv_raise
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽)
    (Θ : PCtx) (Γ : TyCtx) (eff : Effect) (V : Val)
    (τ : Ty) (ē_outer : EffSet)
    (hM : TypedC 𝔽 𝔻 Θ Γ (.raise eff V) τ ē_outer) :
    ∃ sig : CEffSig,
      sig ∈ 𝔽 ∧
      sig.name = eff.name ∧
      sig.params.length = eff.params.length ∧
      eff.params.Nodup ∧
      eff.params.toFinset ⊆ Θ ∧
      eff ∈ ē_outer ∧
      TypedC 𝔽 𝔻 Θ Γ (.val V) (substPNamesTy sig.params eff.params sig.argType) ∅ ∧
      TySub Θ (substPNamesTy sig.params eff.params sig.retType) τ := by
  generalize h : (CExp.raise eff V) = M at hM
  induction hM with
  | raise Θ _ sig eff0 V₀ hSig hName hLen hNodup hPs hV ihV =>
    simp only [CExp.raise.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have hWFsig := hWFF.2 sig hSig
    have hRetPn : pnTy (substPNamesTy sig.params eff.params sig.retType) ⊆ Θ :=
      Finset.Subset.trans
        (procsub_in_ty sig.params eff.params sig.retType hLen.symm hWFsig.2.2.1) hPs
    exact ⟨sig, hSig, hName, hLen, hNodup, hPs, by simp, hV,
      TySub.refl _ hRetPn
        (TyEffNodup.substPNames _ _ _ hNodup hLen.symm hWFsig.2.2.1 hWFsig.2.2.2.2)⟩
  | sub _ _ _ _ _ _ _ _ hTySub hEffSub ihInner =>
    obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffMem, hV, hT2Sub⟩ := ihInner h
    exact ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffSub.2.1 hEffMem, hV,
      TySub.trans _ _ _ hT2Sub hTySub⟩
  | _ => simp at h

-- TypedC.val_effectFree (Values are Effect-Free)
-- If Θ ; Γ ⊢ V : τ | ē  (V a choreographic value),  then Θ ; Γ ⊢ V : τ | [].
lemma TypedC.val_effectFree
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : EffSet)
    (h : TypedC 𝔽 𝔻 Θ Γ (.val V) τ ē) :
    TypedC 𝔽 𝔻 Θ Γ (.val V) τ ∅ := by
  generalize h' : (CExp.val V) = v at h
  induction h generalizing V with
  | com Θ Γ p q hp hq =>
    simpa [h'] using TypedC.com (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ p q hp hq
  | sel Θ Γ p q l M t ē hp hq hm ihm => cases h'
  | var Θ Γ x t hLookup hPn =>
    simpa [h'] using (TypedC.var (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ x t hLookup hPn)
  | const Θ Γ c p hp =>
    simpa [h'] using (TypedC.const (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ c p hp)
  | abs Θ Γ t τ' ps ē body hBody hPn hNodup hTP ihBody =>
    simpa [h'] using (TypedC.abs (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ t τ' ps ē body hBody hPn hNodup hTP)
  | app => cases h'
  | ite => cases h'
  | letIn => cases h'
  | call => cases h'
  | handle => cases h'
  | raise => cases h'
  | sub Θ Γ M τ₁ τ₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
    exact TypedC.sub _ _ _ _ _ _ _ (ihInner V h') hTySub
      ⟨by simp [pnEffSet], ⟨List.Subset.refl _, by simp [EffSetNodup]⟩⟩

end Choreff.Choreo
