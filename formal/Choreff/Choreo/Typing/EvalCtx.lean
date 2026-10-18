import Choreff.Choreo.Typing.EvalCtxBasic
import Choreff.Choreo.Typing.Inversion

/-!
# Typing through evaluation contexts

Decomposing and recomposing the typing of `ctx[M]` (`TypedEC.fill_typed`, `TypedC.decompose_fill`).
-/

namespace Choreff.Choreo

lemma context_pctx_monotone
    (F : List CEffSig) (D : List CProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    Θ' ⊆ Θ := by
  induction hCtx with
  | empty Θ Γ τ ē => simp
  -- | appL Θ Γ rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hRest hm₂ ih => exact ih
  | appR Θ Γ rest Θ' v ps τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv hē₁ ih => exact ih
  | ite Θ Γ rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih => exact ih
  | letL Θ Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hRest hm₂ ih => exact ih
  | letR Θ Γ rest Θ' m t τ₁ τ₂ ē ē' hRest hm ih => exact ih
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih => exact ih
  | hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hRestPn hEffBody hRetBody hRest hTT ih =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    exact Finset.Subset.trans ih (Finset.Subset.trans hIn hTkPn)
  | sub Θ Γ ctx Θ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInner ih => exact ih

lemma pn_in_pctx_context
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    pnTy τ₁ ⊆ Θ' ∧ pnEffSet ē₁ ⊆ Θ' ∧ pnTy τ₂ ⊆ Θ ∧ pnEffSet ē₂ ⊆ Θ := by
  induction hCtx with
  | empty Θ Γ τ ē hPnτ hPnē => exact ⟨hPnτ, hPnē, hPnτ, hPnē⟩
  -- | appL Θ Γ rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hRest hm₂ ih =>
  --   have hPnτ₃ : pnTy τ₃ ⊆ Θ := by
  --     have ih' := ih.2.2.1
  --     simp [pnTy] at ih'
  --     exact Finset.Subset.trans (Finset.Subset.trans (Finset.Subset.trans
  --       Finset.subset_union_left Finset.subset_union_right) Finset.subset_union_right) ih'
  --   exact ⟨ih.1, ih.2.1, hPnτ₃, ih.2.2.2⟩
  | appR Θ Γ rest Θ' v ps τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv hē₁ ih =>
    have hPnV := TypedC.pn_subset_pctx hWFF hWFD hv
    have hPnτ₃ : pnTy τ₃ ⊆ Θ := by
      have h' := hPnV.2.1
      simp [pnTy] at h'
      exact Finset.Subset.trans (Finset.Subset.trans (Finset.Subset.trans
        Finset.subset_union_left Finset.subset_union_right) Finset.subset_union_right) h'
    exact ⟨ih.1, ih.2.1, hPnτ₃, ih.2.2.2⟩
  | ite Θ Γ rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
    have hPnMt := TypedC.pn_subset_pctx hWFF hWFD hmt
    exact ⟨ih.1, ih.2.1, hPnMt.2.1, ih.2.2.2⟩
  | letL Θ Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hRest hm₂ ih =>
    have hPnm₂ := TypedC.pn_subset_pctx hWFF hWFD hm₂
    exact ⟨ih.1, ih.2.1, hPnm₂.2.1, ih.2.2.2⟩
  | letR Θ Γ rest Θ' m t τ₁ τ₂ ē ē' hRest hm ih => exact ih
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih => exact ih
  | hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hRestPn hEffBody hRetBody hRest hTT ih =>
      obtain ⟨hIn, hTkPn⟩ := hScope
      generalize hSigPs : sig.params = qs at hLen hT1 hTk
      have hPnEffBody := TypedC.pn_subset_pctx hWFF hWFD hEffBody
      exact ⟨ih.1, ih.2.1, Finset.Subset.trans hPnEffBody.2.1 hTkPn, Finset.Subset.trans hPnEffBody.2.2 hTkPn⟩
  | sub Θ Γ ctx Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ₁' hPnē₁' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
    -- NOTE: pnEffSet ē₁' ⊆ Θ' requires a pnEffSet monotonicity lemma (ē₁' ⊆ ē₁ → pnEffSet ē₁' ⊆ pnEffSet ē₁).
    -- Until that lemma is added, sorry this case.
    exact ⟨Finset.Subset.trans (pn_subset_ty_sub _ _ hτ₁Sub) ih.1,
           hPnē₁',
           TySub.pnTy_right_subset hτ₂Sub,
           hē₂Sub.1⟩

lemma TypedEC.fill_typed
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : WFTyCtx (ctx.boundVariables ++ Γ))
    (hCtx : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂)
    (hM   : TypedC F D Θ' (ctx.boundVariables ++ Γ) M τ₁ ē₁) :
    TypedC F D Θ Γ (ctx.fill M) τ₂ ē₂ := by
  induction hCtx generalizing M with
  | empty Θ Γ τ ē =>
      simp [EvalCtx.fill, EvalCtx.boundVariables] at hM ⊢
      exact hM
  -- | appL Θ Γ rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hRest hm₂ ih =>
  --     -- ctx.bv = rest.bv
  --     simp [EvalCtx.boundVariables] at hM
  --     exact TypedC.app (F := F) (D := D) Θ Γ (rest.fill M) m₂ τ₂ τ₃ ps ē (ih hΓ hM) hm₂
  | appR Θ Γ rest Θ' v ps τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv hē₁ ih =>
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      have hPn := TypedC.pn_subset_pctx hWFF hWFD hv
      have ihPn := TypedC.pn_subset_pctx hWFF hWFD (ih hΓ hM)
      have hWFv := well_typed_tyEffNodup_effSetNodup hWFF hWFD hv hΓ.of_append_right
      have hWFih := well_typed_tyEffNodup_effSetNodup hWFF hWFD (ih hΓ hM) hΓ.of_append_right
      exact TypedC.app (F := F) (D := D) Θ Γ v (rest.fill M) τ₂ τ₃ ps ē₁ ē
        (TypedC.sub Θ Γ (Choreo.val v) _ _ [] ē hv
          (TySub.refl _ hPn.2.1 hWFv.1)
          ⟨ihPn.2.2, List.nil_subset _, hWFih.2⟩) hē₁ (ih hΓ hM)
  | ite Θ Γ rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.ite (F := F) (D := D) Θ Γ (rest.fill M) mt me p τ₂ ē hp (ih hΓ hM) hmt hme
  | letL Θ Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hRest hm₂ ih =>
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.letIn (F := F) (D := D) Θ Γ t τ₂ (rest.fill M) m₂ ē (ih hΓ hM) hm₂
  | letR Θ Γ rest Θ' m t τ₁ τ₂ ē ē' hRest hm ih =>
      -- ctx = .ans (.letA t m) rest
      -- ctx.bv = rest.bv ++ [t]
      -- After simp: hM : TypedC F D Θ' (rest.bv ++ t :: Γ) M τ₁ (rest.bh ++ ē')
      simp [EvalCtx.boundVariables] at hM hΓ
      have hWm := well_typed_tyEffNodup_effSetNodup hWFF hWFD hM (by simp; exact hΓ)
      exact TypedC.letIn (F := F) (D := D) Θ Γ t τ₂ m (rest.fill M) ē hm (ih (by simp; exact hΓ) hM)
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih =>
      -- ctx = .ans (.selA p q l) rest
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.sel (F := F) (D := D) Θ Γ p q l (rest.fill M) τ₂ ē hp hq (ih hΓ hM)
  | hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hRestPn hEffBody hRetBody hRest hTT ih =>
      obtain ⟨hIn, hTkPn⟩ := hScope
      generalize hSigPs : sig.params = qs at hLen hT1 hTk
      -- ctx = .frame (.handle h) rest
      -- ctx.bv = rest.bv
      -- After simp: hM : TypedC F D Θ' (rest.bv ++ Γ) M τ₁ ē'
      simp [EvalCtx.boundVariables] at hM
      have hΘ' : Θ' ⊆ h.eff.params.toFinset := context_pctx_monotone F D _ _ _ _ _ _ _ _ hRest
      have hPn : pnChoreo Γ (rest.fill M) ⊆ h.eff.params.toFinset := by
        have hPn' := (evalCtx_fill_pn Γ rest M).1
        have hPnM := TypedC.pn_subset_pctx hWFF hWFD hM
        exact Finset.Subset.trans hPn'
          (Finset.union_subset hRestPn (Finset.Subset.trans hPnM.1 hΘ'))

      exact TypedC.handle_qs (F := F) (D := D) Θ Γ (rest.fill M) h τ₂ ē qs rs sig
        hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEffBody hRetBody
        (ih hΓ hM) hTT
  | sub Θ Γ ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ₁' hPnē₁' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
      -- NOTE: To apply TypedC.sub to hM (typed at Θ'), we need TySub Θ' τ₁' τ₁,
      -- but hτ₁Sub : TySub Θ τ₁' τ₁.  TypedEC.sub uses the outer Θ for subtyping,
      -- while the hole term hM uses the inner Θ'.  Requires TySub.mono with Θ ⊆ Θ',
      -- but context_pctx_monotone gives Θ' ⊆ Θ (wrong direction).
      -- This case needs a redesign of TypedEC.sub or a new lemma.
      have hΘ := context_pctx_monotone F D _ _ _ _ _ _ _ _ hInner
      have hPn := pn_in_pctx_context F D hWFF hWFD _ _ _ _ _ _ _ _ hInner
      have hτ₁SubΘ' : TySub Θ' τ₁' τ₁ := TySub.mono hPn.1 (TySub.self_ctx hτ₁Sub)
      have hē₁SubΘ' : EffSet.Sub Θ' ē₁' ē₁ := ⟨hPn.2.1, hē₁Sub.2⟩
      have hM' := TypedC.sub _ _ _ _ _ _ ē₁ hM hτ₁SubΘ' hē₁SubΘ'
      have hM'' := ih hΓ hM'
      -- -- have hΘ' := context_pctx_monotone F D _ _ _ _ _ _ _ _ hInner
      exact TypedC.sub _ _ _ _ _ _  ē₂' hM'' hτ₂Sub hē₂Sub

-- TypedC.decompose_fill (Effects to Contexts)
-- If Θ ; Γ ⊢ ℰ[M] : τ | ē, then there exists θ',τ',ē' such that
--   Θ ; Γ ⊢ ℰ : Θ' ; τ' | ē' → τ | ē   and   Θ' ; bv(ℰ) ++ Γ ⊢ M : τ' | ē'.
lemma TypedC.decompose_fill
    -- (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : WFTyCtx Γ)
    -- (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (ctx.fill M) τ ē) :
    ∃ (Θ' : PCtx) (τ' : Ty) (ē' : List Effect),
      TypedEC F D Θ Γ ctx Θ' τ' τ ē' ē ∧
      TypedC F D Θ' (ctx.boundVariables ++ Γ) M τ' ē'
      ∧ WFTyCtx ctx.boundVariables := by
  -- Generalise Θ, Γ, ē so the letA ans case can extend Γ to t :: Γ via the IH.
  induction ctx generalizing Θ Γ τ ē with
  | nil =>
      simp [EvalCtx.fill, EvalCtx.boundVariables] at hM ⊢
      have hPn := TypedC.pn_subset_pctx hWFF hWFD hM
      exact ⟨Θ, τ, ē, TypedEC.empty Θ Γ τ ē hPn.2.1 hPn.2.2, hM⟩
  | frame f rest ih =>
      match f with
      -- | .appL m₂ =>
      --   simp only [EvalCtx.fill, Frame.fill] at hM
      --   obtain ⟨t, ps, hm1, hm2⟩ := TypedC.inv_app hWFF hWFD hΓ hM
      --   simp only [EvalCtx.boundVariables]
      --   obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm1
      --   exact ⟨Θ', τ', ē', TypedEC.appL Θ Γ rest Θ' m₂ ps τ' t τ ē ē' hRest hm2, hHole⟩
      | .appR v =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ps, ē₁, hv, hē₁, hm⟩ := TypedC.inv_app hWFF hWFD hΓ hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm
        exact ⟨Θ', τ', ē', TypedEC.appR Θ Γ rest Θ' v ps τ' t τ ē₁ ē ē' hRest (TypedC.val_effectFree F D Θ Γ v _ ē hv) hē₁, hHole⟩
      | .ite p mt me =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨hpΘ, hm, hmt, hme⟩ := TypedC.inv_ite hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm
        exact ⟨Θ', τ', ē', TypedEC.ite Θ Γ rest Θ' p [] mt me τ' τ ē ē' hpΘ hRest hmt hme, hHole⟩
      | .letL t m₂ =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨ht, _, hm1, hm2⟩ := TypedC.inv_letIn hWFF hWFD hΓ hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm1
        exact ⟨Θ', τ', ē', TypedEC.letL Θ Γ rest Θ' m₂ [] t τ' τ ē ē' hRest hm2, hHole⟩
      | .handle h =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ē₀, qs, rs, sig, hSub, hESub,
          hWFtx, hWFtr, hWFtk, hSig, hName, hSigPs, hLen, hNodup, hT1, hTk, hIn, hTkPn,
          hEffBody, hRetBody, hRest', -, hTT⟩ := TypedC.inv_handle hWFF hWFD hΓ hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole, hBv⟩ := ih hΓ hRest'
        have hPn' : EvalCtx.pn Γ rest ⊆ h.eff.params.toFinset := by
          have hPnRest := TypedC.pn_subset_pctx hWFF hWFD hRest'
          exact Finset.Subset.trans (evalCtx_fill_pn Γ rest M).2.1 hPnRest.1
        have hΘ : Θ' ⊆ h.eff.params.toFinset := context_pctx_monotone F D _ _ _ _ _ _ _ _ hRest
        have hHdl := TypedEC.hdl_qs Θ Γ rest Θ' h τ' t ē₀ ē' qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hPn' hEffBody hRetBody hRest hTT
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
        have hHdlSub := TypedEC.sub _ _ (EvalCtx.frame (Frame.handle h) rest) Θ' τ' t τ' τ ē' ē₀ ē' ē
          hPnHole.2.1 hPnHole.2.2 (TySub.refl τ' hPnτ'Θ hWFhole.1) hSub ⟨hPnē'Θ, List.Subset.refl _, hWFhole.2⟩ hESub hHdl
        exact ⟨Θ', τ', ē',
          hHdlSub,
          hHole, hBv⟩
  | ans a rest ih =>
      match a with
      | .letA t m =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hM
        obtain ⟨ht, hWFt, hm, hbody⟩ := TypedC.inv_letIn hWFF hWFD hΓ hM
        obtain ⟨Θ', τ', ē', hRest, hHole, hBv⟩ := ih (by simp; exact ⟨hWFt, hΓ⟩) hbody
        rw [show rest.boundVariables ++ (t :: Γ) = (rest.boundVariables ++ [t]) ++ Γ by
              simp [List.append_assoc]] at hHole
        simp only [EvalCtx.boundVariables]
        have hWFrest : WFTyCtx (rest.boundVariables ++ [t]) := by
          intro t1 ht1
          simp at ht1
          by_cases ht : t1 = t
          · subst ht; exact hWFt
          · simp [ht] at ht1; exact hBv t1 ht1
        exact ⟨Θ', τ', ē', TypedEC.letR Θ Γ rest Θ' m t τ' τ ē ē' hRest hm, hHole, hWFrest⟩
      | .selA p q l =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hM
        obtain ⟨hp, hq, hm⟩ := TypedC.inv_sel hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm
        exact ⟨Θ', τ', ē', TypedEC.selA Θ Γ rest Θ' p q l τ' τ ē ē' hp hq hRest, hHole⟩

lemma weakening_ctx_pn
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (ctx : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (h : TypedEC F D Θ (Γ' ++ Γ) ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    EvalCtx.pn (Γ' ++ Γ) ctx = EvalCtx.pn (Γ' ++ Δ ++ Γ) (shiftEvalCtx Γ'.length Δ.length ctx) := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | empty Θ Γ'' τ ē => simp [shiftEvalCtx, EvalCtx.pn]
  -- | appL Θ Γ'' rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hEC hC ihRest =>
  --   rw [←hΓ] at hC
  --   simp [shiftEvalCtx, EvalCtx.pn, ihRest Γ' hΓ, shiftFrame, Frame.pn]
  --   rw [←hΓ]
  --   simp [weakening_pn_choreo F D Θ Γ Δ Γ' m₂]
  | appR Θ Γ'' rest Θ' v ps τ₁ τ₂ τ₃ ē₁ ē ē' hEC hC hē₁ ihRest =>
    rw [←hΓ] at hC
    simp [shiftEvalCtx, EvalCtx.pn, ihRest Γ' hΓ, shiftFrame, Frame.pn]
    rw [←hΓ]
    have hPnVal := weakening_pn_val F D Θ Γ Δ Γ' v
    simp [hPnVal]
  | ite Θ Γ'' rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hEC hmt hme ihRest =>
    rw [←hΓ] at hmt hme
    have hPnMt := weakening_pn_choreo F D Θ Γ Δ Γ' mt
    have hPnMe := weakening_pn_choreo F D Θ Γ Δ Γ' me
    simp at hPnMt hPnMe
    rw [hΓ] at hPnMt hPnMe
    simp [Frame.pn, EvalCtx.pn, shiftEvalCtx, shiftFrame, hPnMt, hPnMe, ihRest Γ' hΓ]
  | letL Θ Γ'' rest Θ' m₂ ps t τ₁ τ₂ ē ē' hEC hm₂ ihRest =>
    rw [←hΓ] at hm₂
    have hPnChoreo := weakening_pn_choreo F D Θ Γ Δ (t :: Γ') m₂
    simp at hPnChoreo
    rw [hΓ] at hPnChoreo
    simp [Frame.pn, EvalCtx.pn, shiftEvalCtx, shiftFrame, hPnChoreo, ihRest Γ' hΓ]
  | letR Θ Γ'' rest Θ' m t τ₁ τ₂ ē ē' hEC hm ihRest =>
    rw [←hΓ] at hm
    have hPnChoreo := weakening_pn_choreo F D Θ Γ Δ Γ' m
    simp at hPnChoreo
    rw [hΓ] at hPnChoreo
    simp [AnsCtx.pn, EvalCtx.pn, shiftEvalCtx, shiftAnsCtx, hPnChoreo, AnsCtx.binders, AnsCtx.binderCount, ihRest (t :: Γ') (by simp [hΓ])]
  | selA Θ Γ'' rest Θ' p q l τ₁ τ₂ ē ē' hp hq hEC ihRest =>
    simp [AnsCtx.pn, EvalCtx.pn, shiftEvalCtx, shiftAnsCtx, AnsCtx.binders, AnsCtx.binderCount, ihRest Γ' hΓ]
  | hdl Θ Γ'' rest Θ' h τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hPn hEff hRet hEC hTT ihRest =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    rw [←hΓ] at hEff hRet
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      have hPnBodyEff := weakening_pn_choreo F D Θ Γ Δ (tk :: tx :: Γ') body_eff
      have hPnBodyRet := weakening_pn_choreo F D Θ Γ Δ (tr :: Γ') body_ret
      simp at hPnBodyEff hPnBodyRet
      rw [hΓ] at hPnBodyEff hPnBodyRet
      simp [Frame.pn, EvalCtx.pn, shiftEvalCtx, shiftFrame,
        shiftCHandler, pnCHandler, hPnBodyEff, hPnBodyRet, ihRest Γ' hΓ]
  | sub Θ Γ'' rest Θ' t1 t2 t1' t2' ē1 ē2 ē1' ē2' _ _ hT1Sub hT2Sub hEff1Sub hEff2Sub hRest ihRest =>
    exact ihRest Γ' hΓ

lemma TypedEC.weaken_general
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (ctx : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (h : TypedEC F D Θ (Γ' ++ Γ) ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    TypedEC F D Θ (Γ' ++ Δ ++ Γ) (shiftEvalCtx Γ'.length Δ.length ctx) Θ' τ₁ τ₂ ē₁ ē₂ := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | empty Θ Γ'' τ ē hPnτ hPnē => exact TypedEC.empty Θ (Γ' ++ Δ ++ Γ) τ ē hPnτ hPnē
  -- | appL Θ Γ'' rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hEC hC ihRest =>
  --   rw [←hΓ] at hC
  --   exact TypedEC.appL Θ (Γ' ++ Δ ++ Γ) _ Θ' _ ps τ₁ τ₂ τ₃ ē ē'
  --     (ihRest Γ' hΓ)
  --     (TypedC.weaken_general F D Θ Γ Δ Γ' m₂ τ₂ ē hC)
  | appR Θ Γ'' rest Θ' v ps τ₁ τ₂ τ₃ ē₁ ē ē' hEC hC hē₁ ihRest =>
    rw [←hΓ] at hC
    exact TypedEC.appR Θ (Γ' ++ Δ ++ Γ) _ Θ' _ ps τ₁ τ₂ τ₃ ē₁ ē ē'
      (ihRest Γ' hΓ)
      (TypedC.weaken_general F D Θ Γ Δ Γ' (.val v) _ [] hC) hē₁
  | ite Θ Γ'' rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hEC hmt hme ihRest =>
    rw [←hΓ] at hmt hme
    exact TypedEC.ite Θ (Γ' ++ Δ ++ Γ) _ Θ' p ps _ _ τ₁ τ₂ ē ē' hp
      (ihRest Γ' hΓ)
      (TypedC.weaken_general F D Θ Γ Δ Γ' mt τ₂ ē hmt)
      (TypedC.weaken_general F D Θ Γ Δ Γ' me τ₂ ē hme)
  | letL Θ Γ'' rest Θ' m₂ ps t τ₁ τ₂ ē ē' hEC hm₂ ihRest =>
    rw [←hΓ] at hm₂
    exact TypedEC.letL Θ (Γ' ++ Δ ++ Γ) _ Θ' _ ps t τ₁ τ₂ ē ē'
      (ihRest Γ' hΓ)
      (TypedC.weaken_general F D Θ Γ Δ (t :: Γ') m₂ τ₂ ē hm₂)
  | letR Θ Γ'' rest Θ' m t τ₁ τ₂ ē ē' hEC hm ihRest =>
    rw [←hΓ] at hm
    exact TypedEC.letR Θ (Γ' ++ Δ ++ Γ) _ Θ' _ t τ₁ τ₂ ē ē'
      (ihRest (t :: Γ') (by simp [hΓ]))
      (TypedC.weaken_general F D Θ Γ Δ Γ' m t ē hm)
  | selA Θ Γ'' rest Θ' p q l τ₁ τ₂ ē ē' hp hq hEC ihRest =>
    exact TypedEC.selA Θ (Γ' ++ Δ ++ Γ) _ Θ' p q l τ₁ τ₂ ē ē' hp hq (ihRest Γ' hΓ)
  | hdl Θ Γ'' rest Θ' h τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hPn hEff hRet hEC hTT ihRest =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    rw [←hΓ] at hEff hRet
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      refine TypedEC.hdl_qs Θ (Γ' ++ Δ ++ Γ) _ Θ'
        (CHandler.mk eff tx tk (shiftChoreo (Γ'.length + 2) Δ.length body_eff)
          tr (shiftChoreo (Γ'.length + 1) Δ.length body_ret))
        τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn ?hPn'
        (TypedC.weaken_general F D _ Γ Δ (tk :: tx :: Γ') body_eff τ₂ ē hEff)
        (TypedC.weaken_general F D _ Γ Δ (tr :: Γ') body_ret τ₂ ē hRet)
        (ihRest Γ' hΓ) (by subst hΓ; exact TkTight.shift F D Θ hTT)
      case hPn' =>
        have hlem : EvalCtx.pn (Γ' ++ Γ) rest = EvalCtx.pn (Γ' ++ Δ ++ Γ) (shiftEvalCtx (List.length Γ') (List.length Δ) rest) := by
          rw [←hΓ] at hEC
          simp [CHandler.eff, CHandler.retVarTy] at hEC
          exact weakening_ctx_pn F D _ Γ Δ Γ' rest Θ' _ _ _ _ hEC
        rw [←hlem, hΓ]
        simp [CHandler.eff]
        simp [CHandler.eff] at hPn
        exact hPn
  | sub Θ Γ'' ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ hPnē h1 h2 h3 h4 hEC ihEC =>
    exact TypedEC.sub Θ (Γ' ++ Δ ++ Γ) _ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂'
      hPnτ hPnē h1 h2 h3 h4 (ihEC Γ' hΓ)

lemma TypedEC.weaken
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (ctx : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (h : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    TypedEC F D Θ (Γ' ++ Γ) (shiftEvalCtx 0 Γ'.length ctx) Θ' τ₁ τ₂ ē₁ ē₂ := by
  exact TypedEC.weaken_general F D Θ Γ Γ' [] ctx Θ' τ₁ τ₂ ē₁ ē₂ h

-- ─── Effect erasure lemmas ───────────────────────────────────────────────────

end Choreff.Choreo
