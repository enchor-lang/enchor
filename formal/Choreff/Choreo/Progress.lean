import Choreff.Choreo.Typing.EvalCtx

/-!
# Progress

Canonical forms, the typing of the `handle` rule's continuation, and progress: `TypedC.progress_eff` (with ambient effects) and `TypedC.progress`.
-/

namespace Choreff.Choreo

lemma steppable_ctx_empty_binders
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (ps : List PName)
    (Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx)
    (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (hEC : TypedEC F D ps.toFinset Γ ctx Θ' τ₁ τ₂ ē₁ ē₂)
    (hSteppable : SteppableAll ps Γ ctx) :
    ctx.boundVariables = [] := by
  generalize hΘ : ps.toFinset = Θ at hEC
  induction hEC generalizing ps with
  | empty Γ τ ē => simp [EvalCtx.boundVariables]
  | appR Θ Γ rest Θ' v ps' τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv _ ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame _ _ _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | ite Θ Γ rest Θ' p ps' mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame _ _ _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | letL Θ Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hRest hm₂ ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame _ _ _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | letR Θ Γ rest Θ' m t τ₁ τ₂ ē ē' hRest hm ih =>
    simp [SteppableAll] at hSteppable
    obtain ⟨p, hp⟩ := pnChoreo_nonempty (hWFF := hWFF) (hWFD := hWFD) hm
    have hpΘ : p ∈ ps.toFinset := hΘ ▸ (TypedC.pn_subset_pctx hWFF hWFD hm).1 hp
    cases hSteppable p (List.mem_toFinset.mp hpΘ) with
    | ans _ _ _ hPn' hRest' => simp [AnsCtx.blk] at hPn'; exact absurd hp hPn'.2
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih =>
    simp [SteppableAll] at hSteppable
    cases hSteppable p (List.mem_toFinset.mp (hΘ.symm ▸ hp)) with
    | ans _ _ _ hPn' hRest' => simp [AnsCtx.blk] at hPn'
  | hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hRestPn hEffBody hRetBody hRest hTT ih =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll h.eff.params Γ rest := by
      intro p hp
      cases hSteppable p (List.mem_toFinset.mp (hΘ.symm ▸ hTkPn (hIn (List.mem_toFinset.mpr hp)))) with
      | frame _ _ _ hRest' => exact hRest'
    exact ih h.eff.params hSteppable' (by simp)
  | sub Θ Γ ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ₁' hPnē₁' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
    exact ih ps hSteppable hΘ

-- If val (const c p) is typed at baseat α p, then α = constTy c.
lemma val_const_basety
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (c : Const) (p : PName) (α : BaseTy) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val (.const c p)) (.baseat α p) ē) :
    α = constTy c := by
  generalize hmv : (Choreo.val (.const c p) : Choreo) = mv at h
  generalize hτ : Ty.baseat α p = τ at h
  induction h generalizing c p α with
  | const _ _ c' p' _ =>
    simp only [Choreo.val.injEq] at hmv
    simp only [Ty.baseat.injEq] at hτ
    obtain ⟨hα, hp'⟩ := hτ
    obtain ⟨rfl, rfl⟩ := hmv
    exact hα
  | sub _ _ _ _ _ ē1 _ hInner hTySub hEffSub ih =>
    subst hτ
    cases hTySub with
    | baseat => exact ih c p α hmv rfl
  | var _ _ x _ hLookup _ =>
    exact absurd hmv (by simp)
  | com | abs =>
    simp only [reduceCtorEq] at hτ
  | sel | app | ite | letIn | call | handle | raise =>
    exact absurd hmv (by simp)

/-- The typing facts the `handle` reduct is assembled from, shared by
`ChoreoRed.preservation` and projection preservation: the continuation
`λ T₂. handle (shift ctx)[#|bv|] with shift h` has exactly the handler's
continuation type, and the raised value has exactly its argument type.  The
premises are those of `TypedC.handle` together with the `ChoreoRed.handle`
side conditions. -/
lemma TypedC.handle_continuation
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : WFTyCtx Γ)
    {Θ : PCtx} {ctx : EvalCtx} {h : CHandler} {v : Val} {t : Ty} {ē : List Effect}
    {qs rs : List PName} {sig sig' : CEffSig}
    (hSigT : sig ∈ F) (hName : sig.name = h.eff.name) (hSigPs : sig.params = qs)
    (hLen : h.eff.params.length = qs.length) (hNodup : h.eff.params.Nodup)
    (hT1 : h.effVarTy = substPNamesTy qs h.eff.params sig.argType)
    (hTk : h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē t)
    (hIn : h.eff.params.toFinset ⊆ pnTy h.contVarTy) (hTkPn : pnTy h.contVarTy ⊆ Θ)
    (hEff : TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody t ē)
    (hRet : TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody t ē)
    (hm : TypedC F D h.eff.params.toFinset Γ (ctx.fill (.raise h.eff v)) h.retVarTy
      (h.eff :: ē))
    (hTT : TkTight Γ h)
    (hSig : sig' ∈ F) (hSigName : sig'.name = h.eff.name)
    (hStep : SteppableAll h.eff.params Γ ctx) :
    sig' = sig ∧
    TypedC F D Θ Γ
      (.val (.lam (substPNamesTy sig'.params h.eff.params sig'.retType)
        (((shiftEvalCtx 0 1 ctx).fill (.val (.var ctx.boundVariables.length))).handle
          (shiftCHandler 0 1 h)))) h.contVarTy [] ∧
    TypedC F D Θ Γ (.val v) h.effVarTy [] := by
  obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hm
  have hWFTys : WFTyCtx (ctx.boundVariables ++ Γ) := by
    intro t ht
    simp at ht
    cases ht with
    | inl hCtxBv => exact hBv t hCtxBv
    | inr hΓBv => exact hΓ t hΓBv
  -- `raise` is now a term former, so the hole is inverted directly.
  have hWFhole := well_typed_tyEffNodup_effSetNodup hWFF hWFD hHole hWFTys
  obtain ⟨sig'', hSig', hName', hLen'', hNodup'', hPs, hEffMem, hv, hT2Sub⟩ :=
    TypedC.inv_raise F D hWFF _ _ _ _ _ _ hHole
  have hSigEq : sig' = sig'' :=
    List.inj_on_of_nodup_map hWFF.1 hSig hSig' (hSigName.trans hName'.symm)
  subst hSigEq
  have hSigEq' : sig = sig' := by
    have hSigInF : sig ∈ F := hSigT
    exact List.inj_on_of_nodup_map hWFF.1 hSigInF hSig (hName.trans hSigName.symm)
  subst hSigEq'
  rw [hSigPs] at hv hT2Sub

  have hCtxEmpty := by exact steppable_ctx_empty_binders F D hWFF hWFD h.eff.params Θ' Γ ctx _ _ _ _ hCtx hStep
  rw [hCtxEmpty] at hv

  obtain ⟨hPnM, hPnτ', hPnē'⟩ := TypedC.pn_subset_pctx hWFF hWFD hHole

  have hPnT1 : pnTy (substPNamesTy qs h.eff.params sig.argType) ⊆ h.eff.params.toFinset := by
    simp [WFEffSigs, WFEffSig] at hWFF
    have hPnArgType := (hWFF.2 sig hSig).2.1
    rw [hSigPs] at hPnArgType
    rw [pnTy_substPNames]
    apply Finset.Subset.trans (Finset.image_subset_image hPnArgType)
    intro x hx
    simp only [Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [List.mem_toFinset]
    exact procsub_in_p qs h.eff.params q hq hLen
  have hPnT2 : pnTy (substPNamesTy qs h.eff.params sig.retType) ⊆ Θ' := by
    simp [WFEffSigs, WFEffSig] at hWFF
    have hPnRetType := (hWFF.2 sig hSig).2.2
    rw [hSigPs] at hPnRetType
    rw [pnTy_substPNames]
    apply Finset.Subset.trans (Finset.image_subset_image hPnRetType.1)
    apply Finset.Subset.trans _ hPs
    intro x hx
    simp only [Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [List.mem_toFinset]
    exact procsub_in_p qs h.eff.params q hq hLen

  have hWFF' := hWFF.2 sig hSig
  simp [WFEffSig] at hWFF'
  rw [hSigPs] at hWFF'
  have hWFm := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm hΓ
  have hWFretBody := hWFhole

  -- Θ ; Γ, T₂[qs/h.eff.params] ⊢ v : T₂[qs/h.eff.params] | ē
  have hy :=
    TypedC.sub _ _ _ (substPNamesTy qs h.eff.params sig.retType) (substPNamesTy qs h.eff.params sig.retType) _ ē'
    (TypedC.var (D := D) (F := F) Θ' (ctx.boundVariables ++ (substPNamesTy qs h.eff.params sig.retType) :: Γ) ctx.boundVariables.length _ (by simp) hPnT2)
    (TySub.refl _ hPnT2 (TyEffNodup.substPNames qs h.eff.params _ hNodup hLen hWFF'.2.2.1 hWFF'.2.2.2.2)) ⟨hPnē', List.nil_subset _, hWFretBody.2⟩

  have hCtxPn := pn_in_pctx_context F D hWFF hWFD _ _ _ _ _ _ _ _ hCtx
  have hCtx' : TypedEC F D h.eff.params.toFinset ((substPNamesTy qs h.eff.params sig.retType) :: Γ) (shiftEvalCtx 0 1 ctx) Θ' (substPNamesTy qs h.eff.params sig.retType) h.retVarTy ē' (h.eff :: ē) := by
    have hΘ'Θ := context_pctx_monotone F D _ _ _ _ _ _ _ _ hCtx
    have hCtxSub := TypedEC.sub _ _ ctx _ _ _ _ _ ē' (h.eff :: ē) ē' (h.eff :: ē)
      hPnT2
      hCtxPn.2.1
      (TySub.mono (Finset.Subset.trans (TySub.pnTy_right_subset hT2Sub) hΘ'Θ)
        (TySub.self_ctx hT2Sub))
      (TySub.refl _ (TypedC.pn_subset_pctx hWFF hWFD hm).2.1 hWFm.1)
      ⟨Finset.Subset.trans hPnē' hΘ'Θ, List.Subset.refl _, hWFretBody.2⟩
      ⟨hCtxPn.2.2.2, List.Subset.refl _, hWFm.2⟩
      hCtx

    exact TypedEC.weaken F D _ _ [substPNamesTy qs h.eff.params sig.retType] ctx _ _ _ _ _ hCtxSub

  have hCtxbv : ∀ctx c d, (shiftEvalCtx c d ctx).boundVariables = ctx.boundVariables := by
    intro ctx
    induction ctx with
    | nil => simp [shiftEvalCtx]
    | frame f rest ihRest => simp [shiftEvalCtx, EvalCtx.boundVariables]; exact ihRest
    | ans a rest ihRest =>
      simp [shiftEvalCtx];
      cases a with
      | letA t_a m_a =>
        intro c d
        simp [AnsCtx.binderCount, shiftAnsCtx, EvalCtx.boundVariables, ihRest (c + 1) d]
      | selA p q l =>
        simp [AnsCtx.binderCount]
        exact ihRest
  have hWFTys : WFTyCtx ((shiftEvalCtx 0 1 ctx).boundVariables ++ substPNamesTy qs h.eff.params sig.retType :: Γ) := by
    intro t ht
    simp [hCtxbv] at ht
    match ht with
    | .inl hIn => exact hBv t hIn
    | .inr (.inl hIn) => subst hIn; exact TyEffNodup.substPNames qs h.eff.params _ hNodup hLen hWFF'.2.2.1 hWFF'.2.2.2.2
    | .inr (.inr hIn) => exact hΓ t hIn
  have hSub := TypedEC.fill_typed hWFF hWFD hWFTys hCtx'
    (by rw [hCtxbv]; exact hy)

  -- Θ ; Γ, T₂[qs/h.eff.params] ⊢ handle (ctx.fill (var ctx.depth)) h : t | ē
  have hPnShiftH : pnCHandler (substPNamesTy qs h.eff.params sig.retType :: Γ) (shiftCHandler 0 1 h)
      = pnCHandler Γ h := by
    have := weakening_pn_handler F D ∅ Γ [substPNamesTy qs h.eff.params sig.retType] [] h
    simpa using this.symm
  have hTkInH : pnTy h.contVarTy ⊆ pnCHandler Γ h := by
    cases h with
    | mk eff tx tk be tr br =>
      simp only [pnCHandler, CHandler.contVarTy]
      intro x hx; simp only [Finset.mem_union]; tauto
  have hHandle : TypedC F D (pnTy h.contVarTy) (substPNamesTy qs h.eff.params sig.retType :: Γ) (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var (ctx.boundVariables.length)))).handle (shiftCHandler 0 1 h)) t ē := by
    have hTH' := hPnShiftH ▸ handler_pn_tight hWFF hWFD hSigT hSigPs hLen hT1 hIn hEff hRet hm
    have hTTs : TkTight (substPNamesTy qs h.eff.params sig.retType :: Γ) (shiftCHandler 0 1 h) := by
      have := TkTight.shift (Γ := Γ) (Δ := [substPNamesTy qs h.eff.params sig.retType]) (Γ' := [])
        F D ∅ hTT
      simpa using this
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      simp [shiftCHandler, CHandler.eff]
      exact TypedC.handle_qs _ _ _ _ _ _ _ _ sig hSig hName hSigPs hLen hNodup
        hT1 hTk hIn (by simp [CHandler.contVarTy])
        (by simp [CHandler.effVarTy, CHandler.effBody, CHandler.contVarTy]; simp [CHandler.effVarTy, CHandler.effBody, CHandler.contVarTy] at hEff; exact TypedC.weaken_general F D _ Γ [substPNamesTy qs eff.params sig.retType] [tk, tx] _ _ _ hEff)
        (by simp [CHandler.retVarTy, CHandler.retBody]; simp [CHandler.retVarTy, CHandler.retBody] at hRet; exact TypedC.weaken_general F D _ Γ [substPNamesTy qs eff.params sig.retType] [tr] _ _ _ hRet)
        (by simp [CHandler.eff, CHandler.retVarTy]; simp [CHandler.eff, CHandler.retVarTy] at hSub; exact hSub)
        (by simpa [TkTight, shiftCHandler, CHandler.eff, CHandler.contVarTy, CHandler.effVarTy,
              CHandler.effBody, CHandler.retVarTy, CHandler.retBody] using hTTs)

  -- Θ ; Γ ⊢ λ T₂[qs/h.eff.params] . handle (ctx.fill (var ctx.depth)) h : T₂[qs/h.eff.params] → t | []
  have hk : TypedC F D Θ Γ
    (Choreo.val (Val.lam (substPNamesTy qs h.eff.params sig.retType) (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var (ctx.boundVariables.length)))).handle (shiftCHandler 0 1 h))))
    h.contVarTy [] := by
    -- pn-tight: the continuation's annotation is part of the handler it re-installs.
    have hTP : rs.toFinset ∪ pnEffSet ē ⊆ pnTy (substPNamesTy qs h.eff.params sig.retType) ∪
        pnChoreo (substPNamesTy qs h.eff.params sig.retType :: Γ)
          (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var (ctx.boundVariables.length)))).handle
            (shiftCHandler 0 1 h)) := by
      refine Finset.Subset.trans ?_ Finset.subset_union_right
      simp only [pnChoreo, hPnShiftH]
      refine Finset.Subset.trans ?_ (hTkInH.trans Finset.subset_union_right)
      rw [hTk]; simp only [pnTy]
      exact Finset.union_subset
        ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
        Finset.subset_union_right
    rw [hTk] at hHandle hTkPn
    rw [hTk]
    exact TypedC.abs Θ _ _ _ _ _ _ hHandle (TyEffNodup.substPNames qs h.eff.params _ hNodup hLen hWFF'.2.2.1 hWFF'.2.2.2.2) hTkPn hTP

  -- Θ ; Γ ⊢ v : T₁[qs/h.eff.params] | ē
  -- `hv` already carries the exact argument type and an empty effect set.
  have hv' : TypedC F D Θ Γ (Choreo.val v) (substPNamesTy qs h.eff.params sig.argType) [] :=
    TypedC.mono_pctx F D Θ' Θ _ _ _ _ hv
      (Finset.Subset.trans (context_pctx_monotone F D _ _ _ _ _ _ _ _ hCtx')
        (Finset.Subset.trans hIn hTkPn))

  rw [← hT1] at hv'
  rw [hSigPs]
  exact ⟨rfl, hk, hv'⟩

-- A value typed at baseat "Bool" p must be a boolean constant at p.
lemma val_bool_const
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (v : Val) (p : PName)
    (h : TypedC F D Θ [] (.val v) (.baseat "Bool" p) []) :
    ∃ b : Bool, v = .const (.bool b) p := by
  generalize hmv : (.val v : Choreo) = mv at h
  generalize hτ : Ty.baseat "Bool" p = τ at h
  generalize hΓ_lem : ([] : TyCtx) = Γ_lem at h
  generalize hē_lem : ([] : List Effect) = ē_lem at h
  induction h generalizing v p with
  | const _ _ c p' _ =>
    simp only [Choreo.val.injEq] at hmv
    simp only [Ty.baseat.injEq] at hτ
    obtain ⟨hα, hp'⟩ := hτ
    cases c with
    | bool b =>
      obtain ⟨rfl⟩ := hmv
      exact ⟨b, by rw [←hp']⟩
    | unit => simp [constTy] at hα
  | var _ _ x _ hLookup _ =>
    simp only [Choreo.val.injEq] at hmv
    rw [←hΓ_lem] at hLookup; simp at hLookup
  | sub _ _ _ _ _ ē1 _ hInner hTySub hEffSub ih =>
    subst hτ
    have he1 : ē1 = [] := List.subset_nil.mp (hē_lem ▸ hEffSub.2.1)
    cases hTySub with
    | baseat =>
      exact ih v p hmv rfl hΓ_lem he1.symm
  | com | abs =>
    simp only [reduceCtorEq] at hτ
  | sel | app | ite | letIn | call | handle | raise =>
    exact absurd hmv (by simp)

lemma val_bool_const_non_var
    (v : Val) (p : PName)
    (hv : ¬∃ i, v = .var i)
    (h : TypedC F D Θ Γ (.val v) (.baseat "Bool" p) []) :
    ∃ b : Bool, v = .const (.bool b) p := by
  generalize hmv : (.val v : Choreo) = mv at h
  generalize hτ : Ty.baseat "Bool" p = τ at h
  generalize hē_lem : ([] : List Effect) = ē_lem at h
  induction h generalizing v p with
  | const _ _ c p' _ =>
    simp only [Choreo.val.injEq] at hmv
    simp only [Ty.baseat.injEq] at hτ
    obtain ⟨hα, hp'⟩ := hτ
    cases c with
    | bool b =>
      obtain ⟨rfl⟩ := hmv
      exact ⟨b, by rw [←hp']⟩
    | unit => simp [constTy] at hα
  | var _ _ x _ hLookup _ =>
    obtain ⟨rfl⟩ := hmv
    absurd hv; exists x
  | sub _ _ _ _ _ ē1 _ hInner hTySub hEffSub ih =>
    subst hτ
    have he1 : ē1 = [] := List.subset_nil.mp (hē_lem ▸ hEffSub.2.1)
    cases hTySub with
    | baseat =>
      exact ih v p hv hmv rfl he1.symm
  | com | abs =>
    simp only [reduceCtorEq] at hτ
  | sel | app | ite | letIn | call | handle | raise =>
    exact absurd hmv (by simp)

-- A value typed at an arrow type must be com, lam, var, or raise.
-- Proved by generalising term + type + effects before induction so the sub IH fires.
private lemma val_arrow_inv
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (v : Val) (t t' : Ty) (ps : List PName) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val v) (.arrow t ps ē t') []) :
    (∃ p q α, v = .com p q ∧ t = Ty.baseat α p ∧ t' = Ty.baseat α q) ∨
    (∃ t1 body, v = .lam t1 body) ∨
    (∃ x, v = .var x) := by
  generalize hmv : (.val v : Choreo)          = mv    at h
  generalize hτ  : (Ty.arrow t ps ē t')       = τ_val at h
  generalize hε  : ([] : List Effect)          = ε_val at h
  induction h generalizing v t ps ē t' with
  | com _ _ p q α _ _ =>
    simp [Ty.arrow.injEq] at hτ; obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
    simp only [Choreo.val.injEq] at hmv; exact Or.inl ⟨p, q, α, hmv, rfl, rfl⟩
  | abs _ _ t1 _ _ _ body _ _ =>
    simp only [Choreo.val.injEq] at hmv; exact Or.inr (Or.inl ⟨t1, body, hmv⟩)
  | var _ _ x _ _ _ =>
    simp only [Choreo.val.injEq] at hmv; exact Or.inr (Or.inr ⟨x, hmv⟩)
  | const _ _ _ _ _ => simp at hτ
  | sub _ _ _ _ _ ε1 _ hInner hTySub hEffSub ih =>
    rw [←hε] at hEffSub
    have hε1 : ε1 = [] := List.subset_nil.mp hEffSub.2.1
    subst hε1
    cases hTySub with
    | baseat => simp at hτ
    | arrow t1 t1' t2 t2' ps1 ps2 e1 e2 hSub_t hSub_t' _ _ hEff_inner =>
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨ht_eq, _, hē_eq, ht'_eq⟩ := hτ
      subst ht_eq; subst ht'_eq
      rcases ih v t1 t1' ps1 e1 hmv rfl rfl with ⟨p, q, α, hv, ht1, ht1'⟩ | h | h
      · rw [ht1] at hSub_t; rw [ht1'] at hSub_t'
        cases hSub_t; cases hSub_t'
        exact Or.inl ⟨p, q, α, hv, rfl, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  | sel _ _ _ _ _ _ _ _ _ _ _ _ | app _ _ _ _ _ _ _ _ _ _ _ _
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | letIn _ _ _ _ _ _ _ _ _ _ _
  | call _ _ _ _ _ _ _ _ _ _ _ _ | handle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | raise _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv

-- A value typed at a base type in an empty context must be exactly .const c p.
lemma val_baseat_inv
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (v : Val) (α : BaseTy) (p : PName)
    (h : TypedC F D Θ [] (.val v) (.baseat α p) []) :
    ∃ c, v = .const c p := by
  generalize hmv : (.val v : Choreo) = mv    at h
  generalize hΓ  : ([] : TyCtx)     = Γ_lem at h
  generalize hτ  : (Ty.baseat α p)  = τ     at h
  generalize hε  : ([] : List Effect) = ε   at h
  induction h with
  | const _ _ c p' _ =>
    simp only [Choreo.val.injEq] at hmv
    simp only [Ty.baseat.injEq] at hτ
    exact ⟨c, hmv ▸ hτ.2 ▸ rfl⟩
  | var _ _ _ _ hLookup _ =>
    rw [←hΓ] at hLookup; simp at hLookup
  | com _ _ _ _ _ _ _ | abs _ _ _ _ _ _ _ _ _ =>
    simp at hτ
  | raise _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv
  | sub _ _ _ _ _ ε1 _ hInner hTySub hEffSub ih =>
    rw [←hε] at hEffSub
    have hε1 := List.subset_nil.mp hEffSub.2.1
    subst hε1
    cases hTySub with
    | baseat => exact ih hmv hΓ hτ rfl
    | arrow => simp at hτ
  | sel _ _ _ _ _ _ _ _ _ _ _ _ | app _ _ _ _ _ _ _ _ _ _ _ _
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | letIn _ _ _ _ _ _ _ _ _ _ _
  | call _ _ _ _ _ _ _ _ _ _ _ _ | handle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv

-- A variable value cannot be typed in an empty context.
private lemma val_var_empty
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (x : Nat) (τ : Ty)
    (h : TypedC F D Θ [] (.val (.var x)) τ []) : False := by
  generalize hmv  : (.val (.var x) : Choreo) = mv    at h
  generalize hΓ   : ([] : TyCtx)             = Γ_lem at h
  generalize hε   : ([] : List Effect)        = ε_val at h
  induction h with
  | var _ _ x' _ hLookup _ =>
    simp only [Choreo.val.injEq] at hmv
    rw [←hΓ] at hLookup; simp at hLookup
  | sub _ _ _ _ _ ε1 _ hInner _ hEffSub ih =>
    rw [←hε] at hEffSub
    exact ih hmv hΓ (List.subset_nil.mp hEffSub.2.1).symm
  | _ => cases hmv

-- TypedC.progress_eff (Progress with Effects)
-- If Θ ; [] ⊢ M : τ | ē, then one of the following holds:
--   (1) M is a value,
--   (2) ∃ M' lbl, ChoreoStep D [] M lbl M',
--   (3) M = ℰ[raise eff V] where eff ∈ ē, eff ∉ bh(ℰ), and the parameters of eff are steppable in ℰ.
/-- Progress with ambient effects: a well-typed closed choreography is
either a value, can take a `ChoreoStep`, or is stuck decomposed as
`ℰ[raise eff V]` for an effect `eff` declared in `ē` but not handled by `ℰ`. -/
lemma TypedC.progress_eff
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ [] M τ ē) :
    -- Case 1: M is a value
    (∃ v : Val, M = .val v) ∨
    -- Case 2: M steps
    (∃ (M' : Choreo) (lbl : EvalLabel), ChoreoStep F D [] M lbl M') ∨
    -- Case 3: M decomposes as ℰ[raise eff V] with unhandled effect
    (∃ (ctx : EvalCtx) (eff : Effect) (v : Val),
        eff ∈ ē ∧
        SteppableAll eff.params [] ctx ∧
        eff ∉ ctx.boundHandlers ∧
        ctx.fill (.raise eff v) = M) := by
  generalize hΓ : [] = Γ at hM
  induction hM with
  | com Θ Γ p q α hpΘ hqΘ => exact Or.inl ⟨Val.com p q, by simp⟩
  | var Θ Γ x t hLookup hPn => exact Or.inl ⟨Val.var x, by simp⟩
  | const Θ Γ c p hpΘ => exact Or.inl ⟨Val.const c p, by simp⟩
  | abs Θ Γ t t' ps ē body hBody hPn hPnEq _ => exact Or.inl ⟨Val.lam t body, by simp⟩
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    -- `raise eff v` is itself the (uncaught) raise decomposition, with an empty context.
    exact Or.inr (Or.inr ⟨EvalCtx.nil, eff, v, by simp,
      by simp [SteppableAll]; intro p' _; exact Steppable.hole p' Γ,
      by simp [EvalCtx.boundHandlers],
      by simp [EvalCtx.fill]⟩)
  | sel Θ Γ p q l m τ ē hp hq hm ih =>
      exact Or.inr (Or.inl ⟨m, .sel p q l,
        ChoreoStep.sel p q l EvalCtx.nil _ _ (ChoreoRed.select p q l m) (Steppable.hole p Γ) (Steppable.hole q Γ)⟩)
  | app Θ Γ v m t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    -- match ihm1 hΓ with
    -- | Or.inl ⟨v, hVal⟩ =>
      --  cases m1 with
      -- | val v =>
        -- simp [Choreo.val.injEq] at hVal
        -- subst hVal
        have hFree := TypedC.val_effectFree F D _ _ _ _ _ hm1
        match val_arrow_inv F D Θ Γ v t t' ps ē₁ hFree with
        | Or.inl ⟨p, q, α, hv, ht, ht'⟩ =>
          match ihm2 hΓ with
          | Or.inl ⟨v2, hVal2⟩ =>
            rw [hVal2] at hm2
            have hFree2 := TypedC.val_effectFree F D _ _ _ _ _ hm2
            rw [ht, ← hΓ] at hFree2
            obtain ⟨c, hv2⟩ := val_baseat_inv F D _ v2 α p hFree2
            rw [hv, hVal2, hv2]
            exact Or.inr (Or.inl ⟨.val (.const c q), .com p q,
              ChoreoStep.com p q EvalCtx.nil _ _ (ChoreoRed.com p q c)
                (Steppable.hole p Γ) (Steppable.hole q Γ)⟩)
          | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
            have hStep' : ChoreoStep F D Γ (.app (.com p q) m) lbl (.app (Val.com p q) M') := by
              cases hStep with
              | com p' q' ctx M1 M2 hRed hPStep hQStep =>
                exact ChoreoStep.com p' q' (EvalCtx.frame (Frame.appR (Val.com p q)) ctx) M1 M2 hRed (Steppable.frame p' Γ (Frame.appR (Val.com p q)) ctx hPStep) (Steppable.frame q' Γ (Frame.appR (Val.com p q)) ctx hQStep)
              | sel p' q' l ctx M1 M2 hRed hPStep hQStep =>
                exact ChoreoStep.sel p' q' l (EvalCtx.frame (Frame.appR (Val.com p q)) ctx) M1 M2 hRed (Steppable.frame p' Γ (Frame.appR (Val.com p q)) ctx hPStep) (Steppable.frame q' Γ (Frame.appR (Val.com p q)) ctx hQStep)
              | tau p' ps ctx M1 M2 hRed hP hPStep =>
                exact ChoreoStep.tau p' ps (EvalCtx.frame (Frame.appR (Val.com p q)) ctx) M1 M2 hRed hP (Steppable.frame p' Γ (Frame.appR (Val.com p q)) ctx hPStep)
              | tau_norm p' ctx M1 M2 hRed =>
                exact ChoreoStep.tau_norm p' (EvalCtx.frame (Frame.appR (Val.com p q)) ctx) M1 M2 hRed
            rw [←hv] at hStep'
            exact Or.inr (Or.inl ⟨.app v M', lbl, hStep'⟩)
          | Or.inr (Or.inr ⟨ctx, eff', v', hEffIn', hSteppable', hUnbound', hDecomp'⟩) =>
            exact Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR (Val.com p q)) ctx, eff', v', hEffIn',
              by simp [SteppableAll] at *; intro p'' hp''; exact Steppable.frame p'' Γ (Frame.appR (Val.com p q)) ctx (hSteppable' p'' hp''),
              by simp [EvalCtx.boundHandlers] at *; exact hUnbound',
              by simp only [EvalCtx.fill, Frame.fill]; rw [← hv, hDecomp']⟩)
        | Or.inr (Or.inl ⟨t1, body, hv_lam⟩) =>
          rw [hv_lam] at hFree
          obtain ⟨p, hPnVal⟩ := pnVal_nonempty (hWFF := hWFF) (hWFD := hWFD) hFree
          rw [hv_lam]
          exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau_norm p EvalCtx.nil _ _
            (ChoreoRed.app t1 body m) -- (Steppable.hole p Γ) (by simp [pnChoreo, EvalCtx.boundVariables]; exact Or.inl hPnVal)
            ⟩)
        | Or.inr (Or.inr ⟨x, hv_var⟩) =>
          rw [hv_var, ← hΓ] at hFree
          exact (val_var_empty F D Θ x (t.arrow ps ē₁ t') hFree).elim
      -- | _ => cases hVal
    -- | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
    --   have hStep' : ChoreoStep F D Γ (.app v m) lbl (M'.app m2) := by
    --     cases hStep with
    --     | com p q ctx M1 M2 hRed hPStep hQStep =>
    --       exact ChoreoStep.com p q (EvalCtx.frame (Frame.appL m2) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.appL m2) ctx hPStep) (Steppable.frame q Γ (Frame.appL m2) ctx hQStep)
    --     | sel p q l ctx M1 M2 hRed hPStep hQStep =>
    --       exact ChoreoStep.sel p q l (EvalCtx.frame (Frame.appL m2) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.appL m2) ctx hPStep) (Steppable.frame q Γ (Frame.appL m2) ctx hQStep)
    --     | tau p ps ctx M1 M2 hRed hP hPStep =>
    --       exact ChoreoStep.tau p ps (EvalCtx.frame (Frame.appL m2) ctx) M1 M2 hRed hP (Steppable.frame p Γ (Frame.appL m2) ctx hPStep)
    --     | tau_norm p ctx M1 M2 hRed =>
    --       exact ChoreoStep.tau_norm p (EvalCtx.frame (Frame.appL m2) ctx) M1 M2 hRed
    --   exact Or.inr (Or.inl ⟨M'.app m2, lbl, hStep'⟩)
    -- | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
    --   have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.appL m2) ctx) := by
    --     simp [SteppableAll]
    --     intro p hp
    --     exact Steppable.frame p Γ (Frame.appL m2) ctx (hSteppable p hp)
    --   have hDecomp' : (EvalCtx.frame (Frame.appL m2) ctx).fill ((Choreo.val (Val.raise eff)).app (Choreo.val v)) = m1.app m2 := by
    --     simp [EvalCtx.fill, Frame.fill]
    --     rw [hDecomp]
    --   exact Or.inr (Or.inr ⟨_, eff, v, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | ite Θ Γ m mt me p τ ē hp hm hmt hme ihm ihmt ihme =>
    match ihm hΓ with
    | Or.inl ⟨v, hVal⟩ =>
      -- v is a value of type Bool, so it must be either true or false
      have hBool : ∃ b, v = Val.const (.bool b) p :=
        val_bool_const F D Θ v p
          (hΓ ▸ (TypedC.val_effectFree F D _ _ _ _ _ (hVal ▸ hm)))
      rcases hBool with ⟨b, hb⟩
      rw [hb] at hVal
      cases b with
      | true => rw [hVal]; exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau p {p} EvalCtx.nil _ _ (ChoreoRed.ifTrue p mt me) (Finset.mem_singleton_self p) (Steppable.hole p Γ)⟩)
      | false => rw [hVal]; exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau p {p} EvalCtx.nil _ _ (ChoreoRed.ifFalse p mt me) (Finset.mem_singleton_self p) (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
      have hStep' : ChoreoStep F D Γ (.ite p m mt me) lbl (.ite p M' mt me) := by
        cases hStep with
        | com p' q ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.com p' q (EvalCtx.frame (Frame.ite p mt me) ctx) M1 M2 hRed (Steppable.frame p' Γ (Frame.ite p mt me) ctx hPStep) (Steppable.frame q Γ (Frame.ite p mt me) ctx hQStep)
        | sel p' q l ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.sel p' q l (EvalCtx.frame (Frame.ite p mt me) ctx) M1 M2 hRed (Steppable.frame p' Γ (Frame.ite p mt me) ctx hPStep) (Steppable.frame q Γ (Frame.ite p mt me) ctx hQStep)
        | tau p' ps ctx M1 M2 hRed hP hPStep =>
          exact ChoreoStep.tau p' ps (EvalCtx.frame (Frame.ite p mt me) ctx) M1 M2 hRed hP (Steppable.frame p' Γ (Frame.ite p mt me) ctx hPStep)
        | tau_norm p' ctx M1 M2 hRed =>
          exact ChoreoStep.tau_norm p' (EvalCtx.frame (Frame.ite p mt me) ctx) M1 M2 hRed -- (Steppable.frame p' Γ (Frame.ite p mt me) ctx hPStep) hPn
      exact Or.inr (Or.inl ⟨.ite p M' mt me, lbl, hStep'⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.ite p mt me) ctx) := by
        simp [SteppableAll]
        intro p' hp'
        exact Steppable.frame p' Γ (Frame.ite p mt me) ctx (hSteppable p' hp')
      have hDecomp' : (EvalCtx.frame (Frame.ite p mt me) ctx).fill (.raise eff v) = .ite p m mt me := by
        simp [EvalCtx.fill, Frame.fill]
        rw [hDecomp]
      exact Or.inr (Or.inr ⟨_, eff, v, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
    match ihm1 hΓ with
    | Or.inl ⟨v, hVal⟩ =>
      rw [hVal] at hm1
      have hP : ∃p, p ∈ pnVal Γ v := pnVal_nonempty (hWFF := hWFF) (hWFD := hWFD) (TypedC.val_effectFree F D _ _ _ _ _ hm1)
      rcases hP with ⟨p, hp⟩
      rw [hVal]
      exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p _ EvalCtx.nil _ _ (ChoreoRed.letVal t1 v m2) hp (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
      have hStep' : ChoreoStep F D Γ (Choreo.letIn t1 m1 m2) lbl (Choreo.letIn t1 M' m2) := by
        cases hStep with
        | com p q ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.com p q (EvalCtx.frame (Frame.letL t1 m2) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.letL t1 m2) ctx hPStep) (Steppable.frame q Γ (Frame.letL t1 m2) ctx hQStep)
        | sel p q l ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.sel p q l (EvalCtx.frame (Frame.letL t1 m2) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.letL t1 m2) ctx hPStep) (Steppable.frame q Γ (Frame.letL t1 m2) ctx hQStep)
        | tau p ps ctx M1 M2 hRed hP hPStep =>
          exact ChoreoStep.tau p ps (EvalCtx.frame (Frame.letL t1 m2) ctx) M1 M2 hRed hP (Steppable.frame p Γ (Frame.letL t1 m2) ctx hPStep)
        | tau_norm p ctx M1 M2 hRed =>
          exact ChoreoStep.tau_norm p (EvalCtx.frame (Frame.letL t1 m2) ctx) M1 M2 hRed -- (Steppable.frame p Γ (Frame.letL t1 m2) ctx hPStep) hPn
      exact Or.inr (Or.inl ⟨.letIn t1 M' m2, lbl, hStep'⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.letL t1 m2) ctx) := by
        simp [SteppableAll]
        intro p hp
        exact Steppable.frame p Γ (Frame.letL t1 m2) ctx (hSteppable p hp)
      have hDecomp' : (EvalCtx.frame (Frame.letL t1 m2) ctx).fill (.raise eff v) = Choreo.letIn t1 m1 m2 := by
        simp [EvalCtx.fill, Frame.fill]
        rw [hDecomp]
      exact Or.inr (Or.inr ⟨_, eff, v, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPs =>
    -- TODO: show ps is non-empty, and replace f with p ∈ ps
    have hP : ∃p, p ∈ ps := by
      simp [WFProcDefs] at hWFD
      rcases hWFD.2 _ hDef with ⟨hNotEmpty, _⟩
      have hQsNE : qs ≠ [] := by intro h; simp [h] at hNotEmpty
      have hPsNE : ps ≠ [] := by intro h; simp [h] at hLen; exact hQsNE (List.eq_nil_of_length_eq_zero hLen.symm)
      exact ⟨ps.head hPsNE, List.head_mem hPsNE⟩
    rcases hP with ⟨p, hp⟩
    exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p ps.toFinset EvalCtx.nil _ _ (ChoreoRed.def_ f ps qs t ē body hDef hLen hNodup) (List.mem_toFinset.mpr hp) (Steppable.hole p Γ)⟩)
  | handle Θ Γ m h t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm _ _ _ ihm =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    match ihm hΓ with
    | Or.inl ⟨v, hVal⟩ =>
      rw [hVal] at hm
      have hP : ∃p, p ∈ h.eff.params := by
        rw [←hSigPs] at hLen
        simp [WFEffSigs] at hWFF
        rcases hWFF.2 _ hSig with ⟨_, hArgType, _⟩
        have hSigPsNE : sig.params ≠ [] := by
          rcases pnTy_nonempty sig.argType with ⟨p, hp⟩
          have h' := hArgType hp
          intro h
          simp [h] at h'
        have hEffPsNE : h.eff.params ≠ [] := by
          intro h
          simp [h] at hLen
          exact hSigPsNE (List.eq_nil_of_length_eq_zero hLen.symm)
        exact ⟨h.eff.params.head hEffPsNE, List.head_mem hEffPsNE⟩
      rcases hP with ⟨p, hp⟩
      rw [hVal]
      exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p _ EvalCtx.nil _ _ (ChoreoRed.return_ h v) (List.mem_toFinset.mpr hp) (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
      have hStep' : ChoreoStep F D Γ (m.handle h) lbl (M'.handle h) := by
        cases hStep with
        | com p q ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.com p q (EvalCtx.frame (Frame.handle h) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.handle h) ctx hPStep) (Steppable.frame q Γ (Frame.handle h) ctx hQStep)
        | sel p q l ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.sel p q l (EvalCtx.frame (Frame.handle h) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.handle h) ctx hPStep) (Steppable.frame q Γ (Frame.handle h) ctx hQStep)
        | tau p ps ctx M1 M2 hRed hP hPStep =>
          exact ChoreoStep.tau p ps (EvalCtx.frame (Frame.handle h) ctx) M1 M2 hRed hP (Steppable.frame p Γ (Frame.handle h) ctx hPStep)
        | tau_norm p ctx M1 M2 hRed =>
          exact ChoreoStep.tau_norm p (EvalCtx.frame (Frame.handle h) ctx) M1 M2 hRed
      exact Or.inr (Or.inl ⟨M'.handle h, lbl, hStep'⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      by_cases hEffInHandler : eff = h.eff
      · -- The effect is handled by this handler, so it can take a step by the return_ rule.
        have hP : ∃p, p ∈ eff.params := by
          rcases pnChoreo_nonempty (hWFF := hWFF) (hWFD := hWFD) hm with ⟨p, hp⟩
          have hPn := TypedC.pn_subset_pctx hWFF hWFD hm
          simp [hEffInHandler]
          exact ⟨p, List.mem_toFinset.mp (hPn.1 hp)⟩
        rcases hP with ⟨p, hp⟩
        rw [hEffInHandler] at hUnbound hSteppable hp
        rw [←hDecomp, hEffInHandler]
        exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p h.eff.params.toFinset EvalCtx.nil _ _ (ChoreoRed.handle sig ctx h v hSteppable hSig hName hUnbound) (List.mem_toFinset.mpr hp) (Steppable.hole p Γ)⟩)
      · have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.handle h) ctx) := by
          simp [SteppableAll]
          intro p hp
          exact Steppable.frame p Γ (Frame.handle h) ctx (hSteppable p hp)
        have hDecomp' : (EvalCtx.frame (Frame.handle h) ctx).fill (.raise eff v) = Choreo.handle m h := by
          simp [EvalCtx.fill, Frame.fill]
          rw [hDecomp]
        exact Or.inr (Or.inr ⟨_, eff, v, (by simp [hEffInHandler] at hEffIn; exact hEffIn), hSteppable', (by simp [EvalCtx.boundHandlers, hUnbound, hEffInHandler]), hDecomp'⟩)
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ih =>
    match ih hΓ with
    | Or.inl ⟨v, hVal⟩ => exact Or.inl ⟨v, hVal⟩
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) => exact Or.inr (Or.inl ⟨M', lbl, hStep⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      exact Or.inr (Or.inr ⟨ctx, eff, v, hEffSub.2.1 hEffIn, hSteppable, hUnbound, hDecomp⟩)

-- TypedC.progress (Progress)
-- If θ ; [] ⊢ M : τ | [], then either M is a value or M steps.
/-- Main Choreo-level progress theorem, no ambient effects (`ē = []`):
a well-typed closed choreography is either a value or can take a
`ChoreoStep`. Specializes `TypedC.progress_eff` by ruling out the stuck-raise
case, which is impossible when `ē = []`. -/
theorem TypedC.progress
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (M : Choreo) (τ : Ty)
    (Θ : PCtx) (hM : TypedC F D Θ [] M τ []) :
    (∃ v : Val, M = .val v) ∨
    (∃ (M' : Choreo) (lbl : EvalLabel), ChoreoStep F D [] M lbl M') := by
    -- Proof: Apply TypedC.progress_eff and rule out the third case since ē = [].
  have h := TypedC.progress_eff F D hWFF hWFD Θ M τ [] hM
  rcases h with h1 | h2 | ⟨_, eff, _, hEffMem, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · simp at hEffMem

-- Helpers for other proofs --

-- ─── pnTyInner: inner return-type process names ─────────────────────────────
--
-- A3': TySub preserves pnTyInner exactly (equality, not just inclusion),
-- because TySub on baseat is reflexive and TySub on arrow is covariant in the
-- return type.

end Choreff.Choreo
