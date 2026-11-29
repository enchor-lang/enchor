import Choreff.Choreo.Typing.EvalCtxBasic
import Choreff.Choreo.Typing.Inversion

/-!
# Typing through evaluation contexts

Decomposing and recomposing the typing of `ℰ[M]` (`TypedEC.fill_typed`, `TypedC.decompose_fill`).
-/

namespace Choreff.Choreo

lemma context_pctx_monotone
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (ℰ : EvalCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : EffSet)
    (hCtx : TypedEC 𝔽 𝔻 Θ Γ ℰ Θ' τ₁ τ₂ ē₁ ē₂) :
    Θ' ⊆ Θ := by
  induction hCtx with
  | empty Θ Γ τ ē => simp
  | appR Θ Γ rest Θ' V ps τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv hē₁ ih => exact ih
  | ite Θ Γ rest Θ' p mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih => exact ih
  | letL Θ Γ rest Θ' M₂ t τ₁ τ₂ ē ē' hRest hm₂ ih => exact ih
  | letR Θ Γ rest Θ' M t τ₁ τ₂ ē ē' hRest hm ih => exact ih
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih => exact ih
  | hdl Θ Γ rest Θ' H τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hRestPn hEffBody hRetBody hRest hTT ih =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    exact Finset.Subset.trans ih (Finset.Subset.trans hIn hTkPn)
  | sub Θ Γ ℰ Θ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInner ih => exact ih

lemma pn_in_pctx_context
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ Θ' : PCtx) (Γ : TyCtx) (ℰ : EvalCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : EffSet)
    (hCtx : TypedEC 𝔽 𝔻 Θ Γ ℰ Θ' τ₁ τ₂ ē₁ ē₂) :
    pnTy τ₁ ⊆ Θ' ∧ pnEffSet ē₁ ⊆ Θ' ∧ pnTy τ₂ ⊆ Θ ∧ pnEffSet ē₂ ⊆ Θ := by
  induction hCtx with
  | empty Θ Γ τ ē hPnτ hPnē => exact ⟨hPnτ, hPnē, hPnτ, hPnē⟩
  | appR Θ Γ rest Θ' V ps τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv hē₁ ih =>
    have hPnV := TypedC.pn_subset_pctx hWFF hWFD hv
    have hPnτ₃ : pnTy τ₃ ⊆ Θ := by
      have h' := hPnV.2.1
      simp [pnTy] at h'
      exact Finset.Subset.trans (Finset.Subset.trans (Finset.Subset.trans
        Finset.subset_union_left Finset.subset_union_right) Finset.subset_union_right) h'
    exact ⟨ih.1, ih.2.1, hPnτ₃, ih.2.2.2⟩
  | ite Θ Γ rest Θ' p mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
    have hPnMt := TypedC.pn_subset_pctx hWFF hWFD hmt
    exact ⟨ih.1, ih.2.1, hPnMt.2.1, ih.2.2.2⟩
  | letL Θ Γ rest Θ' M₂ t τ₁ τ₂ ē ē' hRest hm₂ ih =>
    have hPnm₂ := TypedC.pn_subset_pctx hWFF hWFD hm₂
    exact ⟨ih.1, ih.2.1, hPnm₂.2.1, ih.2.2.2⟩
  | letR Θ Γ rest Θ' M t τ₁ τ₂ ē ē' hRest hm ih => exact ih
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih => exact ih
  | hdl Θ Γ rest Θ' H τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hRestPn hEffBody hRetBody hRest hTT ih =>
      obtain ⟨hIn, hTkPn⟩ := hScope
      generalize hSigPs : sig.params = qs at hLen hT1 hTk
      have hPnEffBody := TypedC.pn_subset_pctx hWFF hWFD hEffBody
      exact ⟨ih.1, ih.2.1, Finset.Subset.trans hPnEffBody.2.1 hTkPn, Finset.Subset.trans hPnEffBody.2.2 hTkPn⟩
  | sub Θ Γ ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ₁' hPnē₁' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
    -- NOTE: pnEffSet ē₁' ⊆ Θ' requires a pnEffSet monotonicity lemma (ē₁' ⊆ ē₁ → pnEffSet ē₁' ⊆ pnEffSet ē₁).
    -- Until that lemma is added, sorry this case.
    exact ⟨Finset.Subset.trans (pn_subset_ty_sub _ _ hτ₁Sub) ih.1,
           hPnē₁',
           TySub.pnTy_right_subset hτ₂Sub,
           hē₂Sub.1⟩

lemma TypedEC.fill_typed
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx (ℰ.boundVariables ++ Γ))
    (hCtx : TypedEC 𝔽 𝔻 Θ Γ ℰ Θ' τ₁ τ₂ ē₁ ē₂)
    (hM   : TypedC 𝔽 𝔻 Θ' (ℰ.boundVariables ++ Γ) M τ₁ ē₁) :
    TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M) τ₂ ē₂ := by
  induction hCtx generalizing M with
  | empty Θ Γ τ ē =>
      simp [EvalCtx.fill, EvalCtx.boundVariables] at hM ⊢
      exact hM
  | appR Θ Γ rest Θ' V ps τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv hē₁ ih =>
      -- ℰ.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      have hPn := TypedC.pn_subset_pctx hWFF hWFD hv
      have ihPn := TypedC.pn_subset_pctx hWFF hWFD (ih hΓ hM)
      have hWFv := well_typed_tyEffNodup_effSetNodup hWFF hWFD hv hΓ.of_append_right
      have hWFih := well_typed_tyEffNodup_effSetNodup hWFF hWFD (ih hΓ hM) hΓ.of_append_right
      exact TypedC.app (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ V (rest.fill M) τ₂ τ₃ ps ē₁ ē
        (TypedC.sub Θ Γ (CExp.val V) _ _ ∅ ē hv
          (TySub.refl _ hPn.2.1 hWFv.1)
          ⟨ihPn.2.2, EffSet.empty_subset _, hWFih.2⟩) hē₁ (ih hΓ hM)
  | ite Θ Γ rest Θ' p mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
      -- ℰ.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.ite (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ (rest.fill M) mt me p τ₂ ē hp (ih hΓ hM) hmt hme
  | letL Θ Γ rest Θ' M₂ τ τ₁ τ₂ ē ē' hRest hm₂ ih =>
      -- ℰ.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.letIn (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ τ τ₂ (rest.fill M) M₂ ē (ih hΓ hM) hm₂
  | letR Θ Γ rest Θ' M₁ τ τ₁ τ₂ ē ē' hRest hm ih =>
      -- ℰ = .ans (.letA τ M) rest
      -- ℰ.bv = rest.bv ++ [τ]
      -- After simp: hM : TypedC 𝔽 𝔻 Θ' (rest.bv ++ τ :: Γ) M τ₁ (rest.bh ++ ē')
      simp [EvalCtx.boundVariables] at hM hΓ
      have hWm := well_typed_tyEffNodup_effSetNodup hWFF hWFD hM (by simp; exact hΓ)
      exact TypedC.letIn (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ τ τ₂ M₁ (rest.fill M) ē hm (ih (by simp; exact hΓ) hM)
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih =>
      -- ℰ = .ans (.selA p q l) rest
      -- ℰ.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.sel (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ p q l (rest.fill M) τ₂ ē hp hq (ih hΓ hM)
  | hdl Θ Γ rest Θ' H τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hRestPn hEffBody hRetBody hRest hTT ih =>
      obtain ⟨hIn, hTkPn⟩ := hScope
      generalize hSigPs : sig.params = qs at hLen hT1 hTk
      -- ℰ = .frame (.handle H) rest
      -- ℰ.bv = rest.bv
      -- After simp: hM : TypedC 𝔽 𝔻 Θ' (rest.bv ++ Γ) M τ₁ ē'
      simp [EvalCtx.boundVariables] at hM
      have hΘ' : Θ' ⊆ H.eff.params.toFinset := context_pctx_monotone 𝔽 𝔻 _ _ _ _ _ _ _ _ hRest
      have hPn : pnCExp Γ (rest.fill M) ⊆ H.eff.params.toFinset := by
        have hPn' := (evalCtx_fill_pn Γ rest M).1
        have hPnM := TypedC.pn_subset_pctx hWFF hWFD hM
        exact Finset.Subset.trans hPn'
          (Finset.union_subset hRestPn (Finset.Subset.trans hPnM.1 hΘ'))

      exact TypedC.handle_qs (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ (rest.fill M) H τ₂ ē qs rs sig
        hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEffBody hRetBody
        (ih hΓ hM) hTT
  | sub Θ Γ ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ₁' hPnē₁' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
      -- NOTE: To apply TypedC.sub to hM (typed at Θ'), we need TySub Θ' τ₁' τ₁,
      -- but hτ₁Sub : TySub Θ τ₁' τ₁.  TypedEC.sub uses the outer Θ for subtyping,
      -- while the hole term hM uses the inner Θ'.  Requires TySub.mono with Θ ⊆ Θ',
      -- but context_pctx_monotone gives Θ' ⊆ Θ (wrong direction).
      -- This case needs a redesign of TypedEC.sub or a new lemma.
      have hΘ := context_pctx_monotone 𝔽 𝔻 _ _ _ _ _ _ _ _ hInner
      have hPn := pn_in_pctx_context 𝔽 𝔻 hWFF hWFD _ _ _ _ _ _ _ _ hInner
      have hτ₁SubΘ' : TySub Θ' τ₁' τ₁ := TySub.mono hPn.1 (TySub.self_ctx hτ₁Sub)
      have hē₁SubΘ' : EffSet.Sub Θ' ē₁' ē₁ := ⟨hPn.2.1, hē₁Sub.2⟩
      have hM' := TypedC.sub _ _ _ _ _ _ ē₁ hM hτ₁SubΘ' hē₁SubΘ'
      have hM'' := ih hΓ hM'
      exact TypedC.sub _ _ _ _ _ _  ē₂' hM'' hτ₂Sub hē₂Sub

-- TypedC.decompose_fill (Effects to Contexts)
-- If Θ ; Γ ⊢ ℰ[M] : τ | ē, then there exists θ',τ',ē' such that
--   Θ ; Γ ⊢ ℰ : Θ' ; τ' | ē' → τ | ē   and   Θ' ; bv(ℰ) ++ Γ ⊢ M : τ' | ē'.
lemma TypedC.decompose_fill
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    (hM : TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M) τ ē) :
    ∃ (Θ' : PCtx) (τ' : Ty) (ē' : EffSet),
      TypedEC 𝔽 𝔻 Θ Γ ℰ Θ' τ' τ ē' ē ∧
      TypedC 𝔽 𝔻 Θ' (ℰ.boundVariables ++ Γ) M τ' ē'
      ∧ WFTyCtx ℰ.boundVariables := by
  -- Generalise Θ, Γ, ē so the letA ans case can extend Γ to t :: Γ via the IH.
  induction ℰ generalizing Θ Γ τ ē with
  | nil =>
      simp [EvalCtx.fill, EvalCtx.boundVariables] at hM ⊢
      have hPn := TypedC.pn_subset_pctx hWFF hWFD hM
      exact ⟨Θ, τ, ē, TypedEC.empty Θ Γ τ ē hPn.2.1 hPn.2.2, hM⟩
  | frame ℱ rest ih =>
      match ℱ with
      | .appR V =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ps, ē₁, hv, hē₁, hm⟩ := TypedC.inv_app hWFF hWFD hΓ hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm
        exact ⟨Θ', τ', ē', TypedEC.appR Θ Γ rest Θ' V ps τ' t τ ē₁ ē ē' hRest (TypedC.val_effectFree 𝔽 𝔻 Θ Γ V _ ē hv) hē₁, hHole⟩
      | .ite p mt me =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨hpΘ, hm, hmt, hme⟩ := TypedC.inv_ite hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm
        exact ⟨Θ', τ', ē', TypedEC.ite Θ Γ rest Θ' p mt me τ' τ ē ē' hpΘ hRest hmt hme, hHole⟩
      | .letL t M₂ =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨ht, _, hm1, hm2⟩ := TypedC.inv_letIn hWFF hWFD hΓ hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm1
        exact ⟨Θ', τ', ē', TypedEC.letL Θ Γ rest Θ' M₂ t τ' τ ē ē' hRest hm2, hHole⟩
      | .handle H =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ē₀, qs, rs, sig, hSub, hESub,
          hWFtx, hWFtr, hWFtk, hSig, hName, hSigPs, hLen, hNodup, hT1, hTk, hIn, hTkPn,
          hEffBody, hRetBody, hRest', -, hTT⟩ := TypedC.inv_handle hWFF hWFD hΓ hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole, hBv⟩ := ih hΓ hRest'
        have hPn' : EvalCtx.pn Γ rest ⊆ H.eff.params.toFinset := by
          have hPnRest := TypedC.pn_subset_pctx hWFF hWFD hRest'
          exact Finset.Subset.trans (evalCtx_fill_pn Γ rest M).2.1 hPnRest.1
        have hΘ : Θ' ⊆ H.eff.params.toFinset := context_pctx_monotone 𝔽 𝔻 _ _ _ _ _ _ _ _ hRest
        have hHdl := TypedEC.hdl_qs Θ Γ rest Θ' H τ' t ē₀ ē' qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hPn' hEffBody hRetBody hRest hTT
        have hPnHole := TypedC.pn_subset_pctx hWFF hWFD hHole
        have hPnM := TypedC.pn_subset_pctx hWFF hWFD hM
        have hΘ'Θ : Θ' ⊆ Θ :=
          Finset.Subset.trans hΘ (Finset.Subset.trans hIn hTkPn)
        have hPnτ'Θ : pnTy τ' ⊆ Θ := Finset.Subset.trans hPnHole.2.1 hΘ'Θ
        have hPnē'Θ : pnEffSet ē' ⊆ Θ := Finset.Subset.trans hPnHole.2.2 hΘ'Θ
        have hWFTys : WFTyCtx (rest.boundVariables ++ Γ) := by
          intro t ht
          simp at ht
          by_cases ht' : t ∈ rest.boundVariables
          · exact hBv t ht'
          · simp [ht'] at ht; exact hΓ t ht
        have hWFhole := well_typed_tyEffNodup_effSetNodup hWFF hWFD hHole hWFTys
        have hHdlSub := TypedEC.sub _ _ (EvalCtx.frame (Frame.handle H) rest) Θ' τ' t τ' τ ē' ē₀ ē' ē
          hPnHole.2.1 hPnHole.2.2 (TySub.refl τ' hPnτ'Θ hWFhole.1) hSub ⟨hPnē'Θ, EffSet.subset_refl _, hWFhole.2⟩ hESub hHdl
        exact ⟨Θ', τ', ē',
          hHdlSub,
          hHole, hBv⟩
  | ans 𝒜 rest ih =>
      match 𝒜 with
      | .letA t m =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hM
        obtain ⟨ht, hWFt, hm, hbody⟩ := TypedC.inv_letIn hWFF hWFD hΓ hM
        obtain ⟨Θ', τ', ē', hRest, hHole, hBv⟩ := ih (by simp; exact ⟨hWFt, hΓ⟩) hbody
        rw [show rest.boundVariables ++ (t :: Γ) = (rest.boundVariables ++ [t]) ++ Γ by
              simp [List.append_assoc]] at hHole
        simp only [EvalCtx.boundVariables]
        have hWFrest : WFTyCtx (rest.boundVariables ++ [t]) := by
          intro τ₁ ht1
          simp at ht1
          by_cases ht : τ₁ = t
          · subst ht; exact hWFt
          · simp [ht] at ht1; exact hBv τ₁ ht1
        exact ⟨Θ', τ', ē', TypedEC.letR Θ Γ rest Θ' m t τ' τ ē ē' hRest hm, hHole, hWFrest⟩
      | .selA p q l =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hM
        obtain ⟨hp, hq, hm⟩ := TypedC.inv_sel hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm
        exact ⟨Θ', τ', ē', TypedEC.selA Θ Γ rest Θ' p q l τ' τ ē ē' hp hq hRest, hHole⟩

lemma weakening_ctx_pn
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (ℰ : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : EffSet)
    (h : TypedEC 𝔽 𝔻 Θ (Γ' ++ Γ) ℰ Θ' τ₁ τ₂ ē₁ ē₂) :
    EvalCtx.pn (Γ' ++ Γ) ℰ = EvalCtx.pn (Γ' ++ Δ ++ Γ) (shiftEvalCtx Γ'.length Δ.length ℰ) := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | empty Θ Γ'' τ ē => simp [shiftEvalCtx, EvalCtx.pn]
  | appR Θ Γ'' rest Θ' V ps τ₁ τ₂ τ₃ ē₁ ē ē' hEC hC hē₁ ihRest =>
    rw [←hΓ] at hC
    simp [shiftEvalCtx, EvalCtx.pn, ihRest Γ' hΓ, shiftFrame, Frame.pn]
    rw [←hΓ]
    have hPnVal := weakening_pn_val 𝔽 𝔻 Θ Γ Δ Γ' V
    simp [hPnVal]
  | ite Θ Γ'' rest Θ' p mt me τ₁ τ₂ ē ē' hp hEC hmt hme ihRest =>
    rw [←hΓ] at hmt hme
    have hPnMt := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ Γ' mt
    have hPnMe := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ Γ' me
    simp at hPnMt hPnMe
    rw [hΓ] at hPnMt hPnMe
    simp [Frame.pn, EvalCtx.pn, shiftEvalCtx, shiftFrame, hPnMt, hPnMe, ihRest Γ' hΓ]
  | letL Θ Γ'' rest Θ' M₂ t τ₁ τ₂ ē ē' hEC hm₂ ihRest =>
    rw [←hΓ] at hm₂
    have hPnChoreo := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ (t :: Γ') M₂
    simp at hPnChoreo
    rw [hΓ] at hPnChoreo
    simp [Frame.pn, EvalCtx.pn, shiftEvalCtx, shiftFrame, hPnChoreo, ihRest Γ' hΓ]
  | letR Θ Γ'' rest Θ' M t τ₁ τ₂ ē ē' hEC hm ihRest =>
    rw [←hΓ] at hm
    have hPnChoreo := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ Γ' M
    simp at hPnChoreo
    rw [hΓ] at hPnChoreo
    simp [AnsCtx.pn, EvalCtx.pn, shiftEvalCtx, shiftAnsCtx, hPnChoreo, AnsCtx.binders, AnsCtx.binderCount, ihRest (t :: Γ') (by simp [hΓ])]
  | selA Θ Γ'' rest Θ' p q l τ₁ τ₂ ē ē' hp hq hEC ihRest =>
    simp [AnsCtx.pn, EvalCtx.pn, shiftEvalCtx, shiftAnsCtx, AnsCtx.binders, AnsCtx.binderCount, ihRest Γ' hΓ]
  | hdl Θ Γ'' rest Θ' H τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hPn hEff hRet hEC hTT ihRest =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    rw [←hΓ] at hEff hRet
    cases H with
    | mk eff tx tk body_eff tr body_ret =>
      have hPnBodyEff := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ (tk :: tx :: Γ') body_eff
      have hPnBodyRet := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ (tr :: Γ') body_ret
      simp at hPnBodyEff hPnBodyRet
      rw [hΓ] at hPnBodyEff hPnBodyRet
      simp [Frame.pn, EvalCtx.pn, shiftEvalCtx, shiftFrame,
        shiftCHandler, pnCHandler, hPnBodyEff, hPnBodyRet, ihRest Γ' hΓ]
  | sub Θ Γ'' rest Θ' t1 t2 τ₁' τ₂' ē1 ē2 ē1' ē2' _ _ hT1Sub hT2Sub hEff1Sub hEff2Sub hRest ihRest =>
    exact ihRest Γ' hΓ

lemma TypedEC.weaken_general
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (ℰ : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : EffSet)
    (h : TypedEC 𝔽 𝔻 Θ (Γ' ++ Γ) ℰ Θ' τ₁ τ₂ ē₁ ē₂) :
    TypedEC 𝔽 𝔻 Θ (Γ' ++ Δ ++ Γ) (shiftEvalCtx Γ'.length Δ.length ℰ) Θ' τ₁ τ₂ ē₁ ē₂ := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | empty Θ Γ'' τ ē hPnτ hPnē => exact TypedEC.empty Θ (Γ' ++ Δ ++ Γ) τ ē hPnτ hPnē
  | appR Θ Γ'' rest Θ' V ps τ₁ τ₂ τ₃ ē₁ ē ē' hEC hC hē₁ ihRest =>
    rw [←hΓ] at hC
    exact TypedEC.appR Θ (Γ' ++ Δ ++ Γ) _ Θ' _ ps τ₁ τ₂ τ₃ ē₁ ē ē'
      (ihRest Γ' hΓ)
      (TypedC.weaken_general 𝔽 𝔻 Θ Γ Δ Γ' (.val V) _ ∅ hC) hē₁
  | ite Θ Γ'' rest Θ' p mt me τ₁ τ₂ ē ē' hp hEC hmt hme ihRest =>
    rw [←hΓ] at hmt hme
    exact TypedEC.ite Θ (Γ' ++ Δ ++ Γ) _ Θ' p _ _ τ₁ τ₂ ē ē' hp
      (ihRest Γ' hΓ)
      (TypedC.weaken_general 𝔽 𝔻 Θ Γ Δ Γ' mt τ₂ ē hmt)
      (TypedC.weaken_general 𝔽 𝔻 Θ Γ Δ Γ' me τ₂ ē hme)
  | letL Θ Γ'' rest Θ' M₂ τ τ₁ τ₂ ē ē' hEC hm₂ ihRest =>
    rw [←hΓ] at hm₂
    exact TypedEC.letL Θ (Γ' ++ Δ ++ Γ) _ Θ' _ τ τ₁ τ₂ ē ē'
      (ihRest Γ' hΓ)
      (TypedC.weaken_general 𝔽 𝔻 Θ Γ Δ (τ :: Γ') M₂ τ₂ ē hm₂)
  | letR Θ Γ'' rest Θ' M τ τ₁ τ₂ ē ē' hEC hm ihRest =>
    rw [←hΓ] at hm
    exact TypedEC.letR Θ (Γ' ++ Δ ++ Γ) _ Θ' _ τ τ₁ τ₂ ē ē'
      (ihRest (τ :: Γ') (by simp [hΓ]))
      (TypedC.weaken_general 𝔽 𝔻 Θ Γ Δ Γ' M τ ē hm)
  | selA Θ Γ'' rest Θ' p q l τ₁ τ₂ ē ē' hp hq hEC ihRest =>
    exact TypedEC.selA Θ (Γ' ++ Δ ++ Γ) _ Θ' p q l τ₁ τ₂ ē ē' hp hq (ihRest Γ' hΓ)
  | hdl Θ Γ'' rest Θ' H τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hPn hEff hRet hEC hTT ihRest =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    rw [←hΓ] at hEff hRet
    cases H with
    | mk eff tx tk body_eff tr body_ret =>
      refine TypedEC.hdl_qs Θ (Γ' ++ Δ ++ Γ) _ Θ'
        (CHandler.mk eff tx tk (shiftCExp (Γ'.length + 2) Δ.length body_eff)
          tr (shiftCExp (Γ'.length + 1) Δ.length body_ret))
        τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn ?hPn'
        (TypedC.weaken_general 𝔽 𝔻 _ Γ Δ (tk :: tx :: Γ') body_eff τ₂ ē hEff)
        (TypedC.weaken_general 𝔽 𝔻 _ Γ Δ (tr :: Γ') body_ret τ₂ ē hRet)
        (ihRest Γ' hΓ) (by subst hΓ; exact TkTight.shift 𝔽 𝔻 Θ hTT)
      case hPn' =>
        have hlem : EvalCtx.pn (Γ' ++ Γ) rest = EvalCtx.pn (Γ' ++ Δ ++ Γ) (shiftEvalCtx (List.length Γ') (List.length Δ) rest) := by
          rw [←hΓ] at hEC
          simp [CHandler.eff, CHandler.retVarTy] at hEC
          exact weakening_ctx_pn 𝔽 𝔻 _ Γ Δ Γ' rest Θ' _ _ _ _ hEC
        rw [←hlem, hΓ]
        simp [CHandler.eff]
        simp [CHandler.eff] at hPn
        exact hPn
  | sub Θ Γ'' ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ hPnē h1 h2 h3 h4 hEC ihEC =>
    exact TypedEC.sub Θ (Γ' ++ Δ ++ Γ) _ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂'
      hPnτ hPnē h1 h2 h3 h4 (ihEC Γ' hΓ)

lemma TypedEC.weaken
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (ℰ : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : EffSet)
    (h : TypedEC 𝔽 𝔻 Θ Γ ℰ Θ' τ₁ τ₂ ē₁ ē₂) :
    TypedEC 𝔽 𝔻 Θ (Γ' ++ Γ) (shiftEvalCtx 0 Γ'.length ℰ) Θ' τ₁ τ₂ ē₁ ē₂ := by
  exact TypedEC.weaken_general 𝔽 𝔻 Θ Γ Γ' [] ℰ Θ' τ₁ τ₂ ē₁ ē₂ h

end Choreff.Choreo
