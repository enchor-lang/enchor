import Choreff.Choreo.Typing.Weakening

/-!
# Inversion

Inversion lemmas for `TypedC`, chasing through `TypedC.sub` wrappers.
-/

namespace Choreff.Choreo

-- TypedC.inv_app: invert TypedC for an application.
-- Returns: ∃ t ps, m1 : (t →_ps^ē τ) | ē  ∧  m2 : t | ē
lemma TypedC.inv_app
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : WFTyCtx Γ)
    (hM : TypedC F D Θ Γ (.app v m) τ ē) :
    ∃ t ps ē₁, TypedC F D Θ Γ (.val v) (.arrow t ps ē₁ τ) ē ∧ ē₁ ⊆ ē ∧
      TypedC F D Θ Γ m t ē := by
  generalize h : (Choreo.app v m) = M at hM
  induction hM generalizing v m with
  | app _ _ _ _ t _ ps ē₁ _ hv hē₁ hm =>
    simp only [Choreo.app.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨t, ps, ē₁, hv, hē₁, hm⟩
  | sub Θ Γ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨t', ps', ēl, hm1', hēl, hm2'⟩ := ihInner hΓ h
    have hm1Pn := TypedC.pn_subset_pctx hWFF hWFD hm1'
    simp only [pnTy] at hm1Pn
    have hTyPn := TySub.pnTy_right_subset hTySub
    have hArrowPn : pnTy (.arrow t' ps' ēl t₂) ⊆ Θ := by
      have h := hm1Pn.2.1
      simp only [pnTy, Finset.union_subset_iff] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, hTyPn⟩, h.2⟩
    have hPnEq : pnTy (t'.arrow ps' ēl t₁) = pnTy (t'.arrow ps' ēl t₂) := by
      simp only [pnTy]; rw [hTySub.pnTy_eq]
    have hWFm1' := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm1' hΓ
    have hWFm2' := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm2' hΓ
    have hT'Θ : pnTy t' ⊆ Θ := (TypedC.pn_subset_pctx hWFF hWFD hm2').2.1
    simp only [TyEffNodup] at hWFm1'
    have hElSub : EffSet.Sub Θ ēl ēl := by
      refine ⟨?_, List.Subset.refl _, hWFm1'.1.1⟩
      have h := hm1Pn.2.1
      simp only [Finset.union_subset_iff] at h
      exact h.2
    exact ⟨t', ps', ēl,
      TypedC.sub _ _ _ _ _ _ _ hm1'
        (TySub.arrow t' t₁ t' t₂ ps' ps' ēl ēl (TySub.refl t' hT'Θ hWFm2'.1) hTySub
          hPnEq.subset hArrowPn hElSub hPnEq.symm.subset)
        hEffSub,
      List.Subset.trans hēl hEffSub.2.1,
      TypedC.sub _ _ _ _ _ _ _ hm2' (TySub.refl t' hT'Θ hWFm2'.1) hEffSub⟩
  | _ => simp at h

-- TypedC.inv_ite: invert TypedC for a conditional.
-- Returns: p_owner ∈ Θ  ∧  cond : Bool@p_owner | ē  ∧  branches : τ | ē
lemma TypedC.inv_ite
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (p_owner : PName) (m mt me : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.ite p_owner m m1 m2) τ ē) :
    p_owner ∈ Θ ∧ TypedC F D Θ Γ m (.baseat "Bool" p_owner) ē ∧
    TypedC F D Θ Γ m1 τ ē ∧ TypedC F D Θ Γ m2 τ ē := by
  generalize h : (Choreo.ite p_owner m m1 m2) = M at hM
  induction hM generalizing p_owner m m1 m2 with
  | ite _ _ _ _ _ p _ _ hp hm hmt hme =>
    simp only [Choreo.ite.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hp, hm, hmt, hme⟩
  | sub _ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨hpΘ, hm', hmt', hme'⟩ := ihInner h
    exact ⟨hpΘ,
      TypedC.sub _ _ _ _ _ _ _ hm' (TySub.baseat "Bool" p_owner hpΘ) hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hmt' hTySub hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hme' hTySub hEffSub⟩
  | _ => simp at h

-- TypedC.inv_letIn: invert TypedC for a let expression.
-- Returns: m1 : t | ē  ∧  m2 (under t) : τ₂ | ē
-- Note: the type annotation t in .letIn t m1 m2 pins the type of m1 exactly.
lemma TypedC.inv_letIn
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (t : Ty) (m1 m2 : Choreo) (τ₂ : Ty) (ē : List Effect)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : WFTyCtx Γ)
    (hM : TypedC F D Θ Γ (.letIn t m1 m2) τ₂ ē) :
    pnTy t ⊆ Θ ∧ TyEffNodup t ∧ TypedC F D Θ Γ m1 t ē ∧ TypedC F D Θ (t :: Γ) m2 τ₂ ē := by
  generalize h : (Choreo.letIn t m1 m2) = M at hM
  induction hM generalizing t m1 m2 with
  | letIn _ _ _ _ _ _ _ hm1 hm2 =>
    simp only [Choreo.letIn.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hWFt := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm1 hΓ
    exact ⟨(hm1.pn_subset_pctx hWFF hWFD).2.1, hWFt.1, hm1, hm2⟩
  | sub _ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨ht, hWFt, hm1', hm2'⟩ := ihInner hΓ h
    have hWFm1' := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm1' hΓ
    exact ⟨ht, hWFt,
      TypedC.sub _ _ _ _ _ _ _ hm1' (TySub.refl t ht hWFm1'.1) hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hm2' hTySub hEffSub⟩
  | _ => simp at h

-- letIn_annotation_tight: a `let` annotation mentions only participants of the
-- bound term.  This is what rules out the "let slack" of `PnTight.SlackSoundness`
-- (an annotation mentioning `p` while `p ∉ pn(M₁)`).
lemma letIn_annotation_tight
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : WFTyCtx Γ)
    (hM : TypedC F D Θ Γ (.letIn t m1 m2) τ ē) :
    pnTy t ⊆ pnChoreo Γ m1 :=
  pnTy_sub_pnChoreo hWFF hWFD (TypedC.inv_letIn hWFF hWFD hΓ hM).2.2.1

-- TypedC.inv_sel: invert TypedC for a select expression.
-- Returns: p ∈ Θ  ∧  q ∈ Θ  ∧  body : τ | ē
lemma TypedC.inv_sel
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (p q : PName) (l : BrLabel) (m : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.select p q l m) τ ē) :
    p ∈ Θ ∧ q ∈ Θ ∧ TypedC F D Θ Γ m τ ē := by
  generalize h : (Choreo.select p q l m) = M at hM
  induction hM generalizing p q l m with
  | sel _ _ _ _ _ _ _ _ hp hq hm =>
    simp only [Choreo.select.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hp, hq, hm⟩
  | sub _ _ _ _ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨hp, hq, hm'⟩ := ihInner h
    exact ⟨hp, hq, TypedC.sub _ _ _ _ _ _ _ hm' hTySub hEffSub⟩
  | _ => simp at h

-- TypedC.inv_handle: invert TypedC for a handle expression.
-- Returns the inner (pre-sub) structural decomposition with a TySub/EffSet.sub witness.
-- The result carries the inner result type t and effects ē₀ (with t ≤ τ, ē₀ ⊆ ē) so
-- that the caller can use them with TypedEC.hdl and then wrap via TypedC.sub.
--
-- NOTE: the handle case of TypedC.decompose_fill cannot use this lemma directly to
-- build a TypedEC.hdl, because TypedEC.hdl requires tk = .arrow t2 rs ē τ (embedding
-- the *outer* ē and τ), but effBody is only typed under tk₀ = .arrow t2 rs ē₀ t
-- (the inner ones). Upgrading from tk₀ to tk requires a context-narrowing lemma
-- (TySub tk₀ tk holds, but we need a narrowing lemma to re-type effBody under tk).
-- Therefore TypedC.decompose_fill leaves the handle case as sorry pending that lemma.
lemma TypedC.inv_handle
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (m : Choreo) (h : CHandler) (τ : Ty) (ē : List Effect)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : WFTyCtx Γ)
    (hM : TypedC F D Θ Γ (.handle m h) τ ē) :
    ∃ (t : Ty) (ē₀ : List Effect) (qs rs : List PName) (sig : CEffSig),
      TySub Θ t τ ∧ EffSet.Sub Θ ē₀ ē ∧
      TyEffNodup h.effVarTy ∧ TyEffNodup h.retVarTy ∧ TyEffNodup h.contVarTy ∧
      sig ∈ F ∧ sig.name = h.eff.name ∧ sig.params = qs ∧
      h.eff.params.length = qs.length ∧ h.eff.params.Nodup ∧
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType ∧
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē₀ t ∧ h.eff.params.toFinset ⊆ pnTy h.contVarTy ∧ pnTy h.contVarTy ⊆ Θ ∧
      TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody t ē₀ ∧
      TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody t ē₀ ∧
      TypedC F D h.eff.params.toFinset Γ m h.retVarTy (h.eff :: ē₀) ∧
      pnCHandler Γ h ⊆ pnTy h.contVarTy ∧ TkTight Γ h := by
  generalize heq : (Choreo.handle m h) = M at hM
  induction hM generalizing m h with
  | handle Θ _ _ _ t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm hTT =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    have hTH := handler_pn_tight hWFF hWFD hSig hSigPs hLen hT1 hIn hEff hRet hm
    simp only [Choreo.handle.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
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
    have hWFtx : TyEffNodup (substPNamesTy qs h.eff.params sig.argType) := by
      have hWFarg := hWFSig.2.1
      rw [WFEffSig, hSigPs] at hWFSig
      exact TyEffNodup.substPNames _ _ _ hNodup hLen hWFSig.2.1 hWFSig.2.2.2.1
    have hWFtk : TyEffNodup ((substPNamesTy qs h.eff.params sig.retType).arrow rs ē t) := by
      simp [TyEffNodup]
      rw [WFEffSig, hSigPs] at hWFSig
      exact ⟨hWFret.2, TyEffNodup.substPNames _ _ _ hNodup hLen hWFSig.2.2.1 hWFSig.2.2.2.2, hWFret.1⟩
    exact ⟨t, _, qs, rs, sig,
      TySub.refl t hTPn hWFret.1, ⟨hEffPn, List.Subset.refl _, hWFret.2⟩,
      (by rw [hT1]; exact hWFtx), hWFm.1, (by rw [hTk]; exact hWFtk),
      hSig, hName, hSigPs, hLen, hNodup, hT1, hTk, hIn, hTkPn, hEff, hRet, hm, hTH, hTT⟩
  | sub Θ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨t, ē₀, qs, rs, sig,
      hSub, hESub, hWFtx, hWFtr, hWFtk, hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hPn,
      hEff, hRet, hm, hTH⟩ := ihInner hΓ heq
    exact ⟨t, ē₀, qs, rs, sig,
      TySub.trans _ _ _ hSub hTySub,
      ⟨hEffSub.1, List.Subset.trans hESub.2.1 hEffSub.2.1, hEffSub.2.2⟩,
      hWFtx, hWFtr, hWFtk,
      hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hPn, hEff, hRet, hm, hTH⟩
  | _ => simp at heq

lemma TypedC.inv_call
    (hWFD : WFProcDefs F D)
    (hM: TypedC F D Θ Γ (.call f ps) τ ē) :
    ∃ qs M τ' ē',
      { name := f, params := qs, body := M, ty := τ', effs := ē' } ∈ D
      ∧ ps.length = qs.length ∧ ps.Nodup
      ∧ TySub Θ (substPNamesTy qs ps τ') τ ∧ EffSet.Sub Θ (substPNamesEffSet qs ps ē') ē := by
  generalize heq : (Choreo.call f ps) = M at hM
  induction hM with
  | call _ _ _ _ qs _ _ _ hDef hLen hNodup hPs =>
    obtain ⟨rfl⟩ := heq
    have hWFDef := hWFD.2 _ hDef
    simp [WFProcDef] at hWFDef
    -- have hpn := TypedC.pn_subset_pctx F D Θ Γ (.call f ps) τ ē hM
    exact ⟨_, _, _, _, hDef, hLen, hNodup, TySub.refl _
      (Finset.Subset.trans (procsub_in_ty _ _ _ hLen hWFDef.2.2.2.1) hPs)
      (TyEffNodup.substPNames _ _ _ hNodup hLen hWFDef.2.2.2.1 hWFDef.2.2.2.2.2.1),
      ⟨Finset.Subset.trans (procsub_in_effrow _ _ _ hLen hWFDef.2.2.2.2.1) hPs, by simp,
      effSetNodup_substPNames _ _ _ hNodup hLen hWFDef.2.2.2.2.1 hWFDef.2.2.2.2.2.2⟩⟩
  | sub _ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨qs, M, τ', ē', hDef, hLen, hNodup, hTySub', hEffSub'⟩ := ihInner heq
    exact ⟨qs, M, τ', ē', hDef, hLen, hNodup, TySub.trans _ _ _ hTySub' hTySub, ⟨hEffSub.1, List.Subset.trans hEffSub'.2.1 hEffSub.2.1, hEffSub.2.2⟩⟩
  | _ => simp at heq

lemma TypedC.inv_var
    (hM: TypedC F D Θ Γ (.val (.var x)) τ ē) (hΓ : WFTyCtx Γ):
    ∃ t, Γ[x]? = some t ∧ TyEffNodup t ∧ TySub Θ t τ := by
  generalize heq : (Choreo.val (Val.var x)) = M at hM
  induction hM with
  | var _ Γ _ t hLookup hPn =>
    obtain ⟨rfl⟩ := heq
    have htInΓ : t ∈ Γ := List.mem_of_getElem? hLookup
    exact ⟨_, hLookup, hΓ _ htInΓ, TySub.refl _ (Finset.Subset.trans hPn (Finset.Subset.refl _)) (hΓ _ htInΓ)⟩
  | sub Θ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨t, hLookup, hNodup, hTySub'⟩ := ihInner hΓ heq
    exact ⟨t, hLookup, hNodup, TySub.trans _ _ _ hTySub' hTySub⟩
  | _ => simp at heq

lemma TypedC.inv_const
    (hM: TypedC F D Θ Γ (.val (.const c p)) τ ē) :
    τ = .baseat (constTy c) p ∧  p ∈ Θ := by
  generalize heq : (Choreo.val (Val.const c p)) = M at hM
  induction hM with
  | const _ _ _ α hp =>
    obtain ⟨rfl⟩ := heq
    exact ⟨rfl, hp⟩
  | sub Θ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨hConstTy, hp⟩ := ihInner heq
    cases hTySub with
    | baseat => exact ⟨hConstTy, hp⟩
    | arrow => contradiction
  | _ => simp at heq

-- ─── Helpers: TySub on baseat is reflexive-only ──────────────────────────────

private theorem tySub_baseat_right {Θ : PCtx} {α : BaseTy} {p : PName} {t : Ty}
    (h : TySub Θ t (.baseat α p)) : t = .baseat α p := by
  cases h; rfl

private theorem tySub_baseat_left {Θ : PCtx} {α : BaseTy} {p : PName} {t : Ty}
    (h : TySub Θ (.baseat α p) t) : t = .baseat α p := by
  cases h; rfl

-- ─── TypedC.inv_lam ─────────────────────────────────────────────────────────────
-- Inversion for a lambda value typed at an arrow type.
-- Uses existential return (instead of fixing arrow components) to allow induction.
lemma TypedC.inv_lam
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (ty : Ty) (body : Choreo)
    -- (τ : Ty) (ē_outer : List Effect)
    (hM : TypedC F D Θ Γ (.val (.lam ty body)) τ ē_outer) :
    ∃ t t' ps ē, τ = .arrow t ps ē t' ∧ TyEffNodup ty ∧
    pnTy (.arrow t ps ē t') ⊆ Θ ∧ TySub Θ t ty ∧ TypedC F D (pnTy τ) (ty :: Γ) body t' ē := by
  generalize h : (Choreo.val (Val.lam ty body)) = M at hM
  -- No generalizing: ihInner is already the existential (not a function).
  induction hM with
  | abs Θ _ ty_abs t'_abs ps_abs ē_abs body_abs hBody_abs hNodup hPn_abs =>
    simp only [Choreo.val.injEq, Val.lam.injEq] at h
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
    | arrow _ _ t2 t2' _ ps0' _ e2 hCont hCo hPnSub hTheta0 hEff =>
      have hCo' : TySub (pnTy (t2.arrow ps0' e2 t2')) t'_a t2' := by
        apply TySub.mono _ (TySub.self_ctx hCo)
        simp only [pnTy]
        exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
      have hEff' : EffSet.Sub (pnTy (t2.arrow ps0' e2 t2')) ē_a e2 := by
        exact ⟨Finset.subset_union_right, hEff.2⟩
      exact ⟨t2, t2', ps0', e2, rfl, hNodup, hTheta0,
             TySub.trans _ _ _ hCont hSub,
             TypedC.sub _ _ _ _ _ _ _ (TypedC.mono_pctx F D _ _ _ _ _ _ hBody hPnSub) hCo' hEff'⟩
  | _ => simp at h

-- ─── TypedC.inv_com ─────────────────────────────────────────────────────────────
-- Inversion for a communication value typed at an arrow type.
-- Uses existential return to avoid fixing arrow index components.
lemma TypedC.inv_com
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (p q : PName)
    -- (τ : Ty) (ē_outer : List Effect)
    (hM : TypedC F D Θ Γ (.val (.com p q)) τ ē_outer) :
    ∃ (α : BaseTy) (ps_c : List PName) (ē_c : List Effect),
    p ∈ Θ ∧ q ∈ Θ ∧ τ = .arrow (.baseat α p) ps_c ē_c (.baseat α q) := by
  generalize h : (Choreo.val (Val.com p q)) = M at hM
  -- No generalizing: ihInner takes the premise h.
  induction hM with
  | com _ _ p0 q0 α hp0 hq0 =>
    simp only [Choreo.val.injEq, Val.com.injEq] at h
    obtain ⟨rfl, rfl⟩ := h  -- p0 := p, q0 := q
    exact ⟨α, [], [], hp0, hq0, rfl⟩
  | sub _ _ _ t_mid _ ē_mid _ _ hTySub _ ihInner =>
    obtain ⟨α, ps_c, ē_c, hp, hq, hτ⟩ := ihInner h
    subst hτ
    cases hTySub with
    | arrow t1 t1' t2 t2' ps0 ps0' e1 e2 hCont hCo _ _ hEff =>
      have ht2  : t2  = .baseat α p := tySub_baseat_right hCont
      have ht2' : t2' = .baseat α q := tySub_baseat_left hCo
      subst ht2; subst ht2'
      exact ⟨α, ps0', e2, hp, hq, rfl⟩
  | _ => simp at h

-- ─── TypedC.inv_raise ───────────────────────────────────────────────────────────
-- Inversion for a raise term.  `raise_{eff} V` has base type
-- sig.retType[sig.params := eff.params] and base effect set [eff]; subtyping
-- can only widen the type upwards and keep eff in the effect set.
lemma TypedC.inv_raise
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F)
    (Θ : PCtx) (Γ : TyCtx) (eff : Effect) (v : Val)
    (τ : Ty) (ē_outer : List Effect)
    (hM : TypedC F D Θ Γ (.raise eff v) τ ē_outer) :
    ∃ sig : CEffSig,
      sig ∈ F ∧
      sig.name = eff.name ∧
      sig.params.length = eff.params.length ∧
      eff.params.Nodup ∧
      eff.params.toFinset ⊆ Θ ∧
      eff ∈ ē_outer ∧
      TypedC F D Θ Γ (.val v) (substPNamesTy sig.params eff.params sig.argType) [] ∧
      TySub Θ (substPNamesTy sig.params eff.params sig.retType) τ := by
  generalize h : (Choreo.raise eff v) = M at hM
  induction hM with
  | raise Θ _ sig eff0 v0 hSig hName hLen hNodup hPs hV ihV =>
    simp only [Choreo.raise.injEq] at h; obtain ⟨rfl, rfl⟩ := h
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
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val V) τ ē) :
    TypedC F D Θ Γ (.val V) τ [] := by
  generalize h' : (Choreo.val V) = v at h
  induction h generalizing V with
  | com Θ Γ p q α hp hq =>
    simpa [h'] using TypedC.com (F := F) (D := D) Θ Γ p q α hp hq
  | sel Θ Γ p q l m t ē hp hq hm ihm => cases h'
  | var Θ Γ x t hLookup hPn =>
    simpa [h'] using (TypedC.var (F := F) (D := D) Θ Γ x t hLookup hPn)
  | const Θ Γ c p hp =>
    simpa [h'] using (TypedC.const (F := F) (D := D) Θ Γ c p hp)
  | abs Θ Γ t t' ps ē body hBody hPn hNodup hTP ihBody =>
    simpa [h'] using (TypedC.abs (F := F) (D := D) Θ Γ t t' ps ē body hBody hPn hNodup hTP)
  | app => cases h'
  | ite => cases h'
  | letIn => cases h'
  | call => cases h'
  | handle => cases h'
  | raise => cases h'
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
    exact TypedC.sub _ _ _ _ _ _ _ (ihInner V h') hTySub
      ⟨by simp [pnEffSet], ⟨List.Subset.refl _, by simp [EffSetNodup]⟩⟩

end Choreff.Choreo
