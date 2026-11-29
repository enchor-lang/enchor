import Choreff.Choreo.Typing.EvalCtx
import Choreff.Choreo.EvalCtxShift

/-!
# Progress

Canonical forms, the typing of the `handle` rule's continuation, and progress: `TypedC.progress_eff` (with ambient effects) and `TypedC.progress`.
-/

namespace Choreff.Choreo

lemma steppable_ctx_empty_binders
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (ps : List PName)
    (Θ' : PCtx) (Γ : TyCtx) (ℰ : EvalCtx)
    (τ₁ τ₂ : Ty) (ē₁ ē₂ : EffSet)
    (hEC : TypedEC 𝔽 𝔻 ps.toFinset Γ ℰ Θ' τ₁ τ₂ ē₁ ē₂)
    (hSteppable : SteppableAll ps Γ ℰ) :
    ℰ.boundVariables = [] := by
  generalize hΘ : ps.toFinset = Θ at hEC
  induction hEC generalizing ps with
  | empty Γ τ ē => simp [EvalCtx.boundVariables]
  | appR Θ Γ rest Θ' V ps' τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv _ ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame _ _ _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | ite Θ Γ rest Θ' p mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame _ _ _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | letL Θ Γ rest Θ' M₂ τ τ₁ τ₂ ē ē' hRest hm₂ ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame _ _ _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | letR Θ Γ rest Θ' M τ τ₁ τ₂ ē ē' hRest hm ih =>
    simp [SteppableAll] at hSteppable
    obtain ⟨p, hp⟩ := pnCExp_nonempty (hWFF := hWFF) (hWFD := hWFD) hm
    have hpΘ : p ∈ ps.toFinset := hΘ ▸ (TypedC.pn_subset_pctx hWFF hWFD hm).1 hp
    cases hSteppable p (List.mem_toFinset.mp hpΘ) with
    | ans _ _ _ hPn' hRest' => simp [AnsCtx.pn] at hPn'; exact absurd hp hPn'.2
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih =>
    simp [SteppableAll] at hSteppable
    cases hSteppable p (List.mem_toFinset.mp (hΘ.symm ▸ hp)) with
    | ans _ _ _ hPn' hRest' => simp [AnsCtx.pn] at hPn'
  | hdl Θ Γ rest Θ' H τ₁ τ₂ ē ē' rs sig hSig hName hLen hNodup hT1 hTk hScope hRestPn hEffBody hRetBody hRest hTT ih =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll H.eff.params Γ rest := by
      intro p hp
      cases hSteppable p (List.mem_toFinset.mp (hΘ.symm ▸ hTkPn (hIn (List.mem_toFinset.mpr hp)))) with
      | frame _ _ _ hRest' => exact hRest'
    exact ih H.eff.params hSteppable' (by simp)
  | sub Θ Γ ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ₁' hPnē₁' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
    exact ih ps hSteppable hΘ

/-- The typing facts the `handle` reduct is assembled from, shared by
`ChoreoRed.preservation` and projection preservation: the continuation
`λ τ₂. handle (shift ℰ)[#|bv|] with shift H` has exactly the handler's
continuation type, and the raised value has exactly its argument type.  The
premises are those of `TypedC.handle` together with the `ChoreoRed.handle`
side conditions. -/
lemma TypedC.handle_continuation
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    {Θ : PCtx} {ℰ : EvalCtx} {H : CHandler} {V : Val} {τ : Ty} {ē : EffSet}
    {qs : List PName} {rs : Finset PName} {sig sig' : CEffSig}
    (hSigT : sig ∈ 𝔽) (hName : sig.name = H.eff.name) (hSigPs : sig.params = qs)
    (hLen : H.eff.params.length = qs.length) (hNodup : H.eff.params.Nodup)
    (hT1 : H.effVarTy = substPNamesTy qs H.eff.params sig.argType)
    (hTk : H.contVarTy = .arrow (substPNamesTy qs H.eff.params sig.retType) rs ē τ)
    (hIn : H.eff.params.toFinset ⊆ pnTy H.contVarTy) (hTkPn : pnTy H.contVarTy ⊆ Θ)
    (hEff : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.contVarTy :: H.effVarTy :: Γ) H.effBody τ ē)
    (hRet : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.retVarTy :: Γ) H.retBody τ ē)
    (hm : TypedC 𝔽 𝔻 H.eff.params.toFinset Γ (ℰ.fill (.raise H.eff V)) H.retVarTy
      (insert H.eff ē))
    (hTT : TkTight Γ H)
    (hSig : sig' ∈ 𝔽) (hSigName : sig'.name = H.eff.name)
    (hStep : SteppableAll H.eff.params Γ ℰ) :
    sig' = sig ∧
    TypedC 𝔽 𝔻 Θ Γ
      (.val (.lam (substPNamesTy sig'.params H.eff.params sig'.retType)
        (((shiftEvalCtx 0 1 ℰ).fill (.val (.var ℰ.boundVariables.length))).handle
          (shiftCHandler 0 1 H)))) H.contVarTy ∅ ∧
    TypedC 𝔽 𝔻 Θ Γ (.val V) H.effVarTy ∅ := by
  obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hm
  have hWFTys : WFTyCtx (ℰ.boundVariables ++ Γ) := by
    intro τ ht
    simp at ht
    cases ht with
    | inl hCtxBv => exact hBv τ hCtxBv
    | inr hΓBv => exact hΓ τ hΓBv
  -- `raise` is now a term former, so the hole is inverted directly.
  have hWFhole := well_typed_tyEffNodup_effSetNodup hWFF hWFD hHole hWFTys
  obtain ⟨sig'', hSig', hName', hLen'', hNodup'', hPs, hEffMem, hv, hT2Sub⟩ :=
    TypedC.inv_raise 𝔽 𝔻 hWFF _ _ _ _ _ _ hHole
  have hSigEq : sig' = sig'' :=
    List.inj_on_of_nodup_map hWFF.1 hSig hSig' (hSigName.trans hName'.symm)
  subst hSigEq
  have hSigEq' : sig = sig' := by
    have hSigInF : sig ∈ 𝔽 := hSigT
    exact List.inj_on_of_nodup_map hWFF.1 hSigInF hSig (hName.trans hSigName.symm)
  subst hSigEq'
  rw [hSigPs] at hv hT2Sub

  have hCtxEmpty := by exact steppable_ctx_empty_binders 𝔽 𝔻 hWFF hWFD H.eff.params Θ' Γ ℰ _ _ _ _ hCtx hStep
  rw [hCtxEmpty] at hv

  obtain ⟨hPnM, hPnτ', hPnē'⟩ := TypedC.pn_subset_pctx hWFF hWFD hHole

  have hPnT1 : pnTy (substPNamesTy qs H.eff.params sig.argType) ⊆ H.eff.params.toFinset := by
    simp [WFEffSigs, WFEffSig] at hWFF
    have hPnArgType := (hWFF.2 sig hSig).2.1
    rw [hSigPs] at hPnArgType
    rw [pnTy_substPNames]
    apply Finset.Subset.trans (Finset.image_subset_image hPnArgType)
    intro x hx
    simp only [Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [List.mem_toFinset]
    exact procsub_in_p qs H.eff.params q hq hLen
  have hPnT2 : pnTy (substPNamesTy qs H.eff.params sig.retType) ⊆ Θ' := by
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
    exact procsub_in_p qs H.eff.params q hq hLen

  have hWFF' := hWFF.2 sig hSig
  simp [WFEffSig] at hWFF'
  rw [hSigPs] at hWFF'
  have hWFm := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm hΓ
  have hWFretBody := hWFhole

  -- Θ ; Γ, τ₂[qs/H.eff.params] ⊢ V : τ₂[qs/H.eff.params] | ē
  have hy :=
    TypedC.sub _ _ _ (substPNamesTy qs H.eff.params sig.retType) (substPNamesTy qs H.eff.params sig.retType) _ ē'
    (TypedC.var (𝔻 := 𝔻) (𝔽 := 𝔽) Θ' (ℰ.boundVariables ++ (substPNamesTy qs H.eff.params sig.retType) :: Γ) ℰ.boundVariables.length _ (by simp) hPnT2)
    (TySub.refl _ hPnT2 (TyEffNodup.substPNames qs H.eff.params _ hNodup hLen hWFF'.2.2.1 hWFF'.2.2.2.2)) ⟨hPnē', EffSet.empty_subset _, hWFretBody.2⟩

  have hCtxPn := pn_in_pctx_context 𝔽 𝔻 hWFF hWFD _ _ _ _ _ _ _ _ hCtx
  have hCtx' : TypedEC 𝔽 𝔻 H.eff.params.toFinset ((substPNamesTy qs H.eff.params sig.retType) :: Γ) (shiftEvalCtx 0 1 ℰ) Θ' (substPNamesTy qs H.eff.params sig.retType) H.retVarTy ē' (insert H.eff ē) := by
    have hΘ'Θ := context_pctx_monotone 𝔽 𝔻 _ _ _ _ _ _ _ _ hCtx
    have hCtxSub := TypedEC.sub _ _ ℰ _ _ _ _ _ ē' (insert H.eff ē) ē' (insert H.eff ē)
      hPnT2
      hCtxPn.2.1
      (TySub.mono (Finset.Subset.trans (TySub.pnTy_right_subset hT2Sub) hΘ'Θ)
        (TySub.self_ctx hT2Sub))
      (TySub.refl _ (TypedC.pn_subset_pctx hWFF hWFD hm).2.1 hWFm.1)
      ⟨Finset.Subset.trans hPnē' hΘ'Θ, EffSet.subset_refl _, hWFretBody.2⟩
      ⟨hCtxPn.2.2.2, EffSet.subset_refl _, hWFm.2⟩
      hCtx

    exact TypedEC.weaken 𝔽 𝔻 _ _ [substPNamesTy qs H.eff.params sig.retType] ℰ _ _ _ _ _ hCtxSub

  have hWFTys : WFTyCtx ((shiftEvalCtx 0 1 ℰ).boundVariables ++ substPNamesTy qs H.eff.params sig.retType :: Γ) := by
    intro τ ht
    simp [shiftEvalCtx_boundVariables] at ht
    match ht with
    | .inl hIn => exact hBv τ hIn
    | .inr (.inl hIn) => subst hIn; exact TyEffNodup.substPNames qs H.eff.params _ hNodup hLen hWFF'.2.2.1 hWFF'.2.2.2.2
    | .inr (.inr hIn) => exact hΓ τ hIn
  have hSub := TypedEC.fill_typed hWFF hWFD hWFTys hCtx'
    (by rw [shiftEvalCtx_boundVariables]; exact hy)

  -- Θ ; Γ, τ₂[qs/H.eff.params] ⊢ handle (ℰ.fill (var ℰ.depth)) H : τ | ē
  have hPnShiftH : pnCHandler (substPNamesTy qs H.eff.params sig.retType :: Γ) (shiftCHandler 0 1 H)
      = pnCHandler Γ H := by
    have := weakening_pn_handler 𝔽 𝔻 ∅ Γ [substPNamesTy qs H.eff.params sig.retType] [] H
    simpa using this.symm
  have hTkInH : pnTy H.contVarTy ⊆ pnCHandler Γ H := by
    cases H with
    | mk eff tx tk be tr br =>
      simp only [pnCHandler, CHandler.contVarTy]
      intro x hx; simp only [Finset.mem_union]; tauto
  have hHandle : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (substPNamesTy qs H.eff.params sig.retType :: Γ) (((shiftEvalCtx 0 1 ℰ).fill (CExp.val (Val.var (ℰ.boundVariables.length)))).handle (shiftCHandler 0 1 H)) τ ē := by
    have hTH' := hPnShiftH ▸ handler_pn_tight hWFF hWFD hSigT hSigPs hLen hT1 hIn hEff hRet hm
    have hTTs : TkTight (substPNamesTy qs H.eff.params sig.retType :: Γ) (shiftCHandler 0 1 H) := by
      have := TkTight.shift (Γ := Γ) (Δ := [substPNamesTy qs H.eff.params sig.retType]) (Γ' := [])
        𝔽 𝔻 ∅ hTT
      simpa using this
    cases H with
    | mk eff tx tk body_eff tr body_ret =>
      simp [shiftCHandler, CHandler.eff]
      exact TypedC.handle_qs _ _ _ _ _ _ _ _ sig hSig hName hSigPs hLen hNodup
        hT1 hTk hIn (by simp [CHandler.contVarTy])
        (by simp [CHandler.effVarTy, CHandler.effBody, CHandler.contVarTy]; simp [CHandler.effVarTy, CHandler.effBody, CHandler.contVarTy] at hEff; exact TypedC.weaken_general 𝔽 𝔻 _ Γ [substPNamesTy qs eff.params sig.retType] [tk, tx] _ _ _ hEff)
        (by simp [CHandler.retVarTy, CHandler.retBody]; simp [CHandler.retVarTy, CHandler.retBody] at hRet; exact TypedC.weaken_general 𝔽 𝔻 _ Γ [substPNamesTy qs eff.params sig.retType] [tr] _ _ _ hRet)
        (by simp [CHandler.eff, CHandler.retVarTy]; simp [CHandler.eff, CHandler.retVarTy] at hSub; exact hSub)
        (by simpa [TkTight, shiftCHandler, CHandler.eff, CHandler.contVarTy, CHandler.effVarTy,
              CHandler.effBody, CHandler.retVarTy, CHandler.retBody] using hTTs)

  -- Θ ; Γ ⊢ λ τ₂[qs/H.eff.params] . handle (ℰ.fill (var ℰ.depth)) H : τ₂[qs/H.eff.params] → τ | []
  have hk : TypedC 𝔽 𝔻 Θ Γ
    (CExp.val (Val.lam (substPNamesTy qs H.eff.params sig.retType) (((shiftEvalCtx 0 1 ℰ).fill (CExp.val (Val.var (ℰ.boundVariables.length)))).handle (shiftCHandler 0 1 H))))
    H.contVarTy ∅ := by
    have hTP : rs ∪ pnEffSet ē ⊆ pnTy (substPNamesTy qs H.eff.params sig.retType) ∪
        pnCExp (substPNamesTy qs H.eff.params sig.retType :: Γ)
          (((shiftEvalCtx 0 1 ℰ).fill (CExp.val (Val.var (ℰ.boundVariables.length)))).handle
            (shiftCHandler 0 1 H)) := by
      refine Finset.Subset.trans ?_ Finset.subset_union_right
      simp only [pnCExp, hPnShiftH]
      refine Finset.Subset.trans ?_ (hTkInH.trans Finset.subset_union_right)
      rw [hTk]; simp only [pnTy]
      exact Finset.union_subset
        ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
        Finset.subset_union_right
    rw [hTk] at hHandle hTkPn
    rw [hTk]
    exact TypedC.abs Θ _ _ _ _ _ _ hHandle (TyEffNodup.substPNames qs H.eff.params _ hNodup hLen hWFF'.2.2.1 hWFF'.2.2.2.2) hTkPn hTP

  -- Θ ; Γ ⊢ V : τ₁[qs/H.eff.params] | ē
  -- `hv` already carries the exact argument type and an empty effect set.
  have hv' : TypedC 𝔽 𝔻 Θ Γ (CExp.val V) (substPNamesTy qs H.eff.params sig.argType) ∅ :=
    TypedC.mono_pctx 𝔽 𝔻 Θ' Θ _ _ _ _ hv
      (Finset.Subset.trans (context_pctx_monotone 𝔽 𝔻 _ _ _ _ _ _ _ _ hCtx')
        (Finset.Subset.trans hIn hTkPn))

  rw [← hT1] at hv'
  rw [hSigPs]
  exact ⟨rfl, hk, hv'⟩

-- A closed value typed at `Bool@p` is a constant at p.
lemma val_bool_const
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ : PCtx) (V : Val) (p : PName)
    (h : TypedC 𝔽 𝔻 Θ [] (.val V) (.boolAt p) ∅) :
    ∃ b : Bool, V = .const b p := by
  generalize hmv : (.val V : CExp) = mv at h
  generalize hτ : Ty.boolAt p = τ at h
  generalize hΓ_lem : ([] : TyCtx) = Γ_lem at h
  generalize hē_lem : (∅ : EffSet) = ē_lem at h
  induction h generalizing V p with
  | const _ _ c p' _ =>
    simp only [CExp.val.injEq] at hmv
    simp only [Ty.boolAt.injEq] at hτ
    obtain ⟨rfl⟩ := hmv
    exact ⟨c, by rw [hτ]⟩
  | var _ _ x _ hLookup _ =>
    simp only [CExp.val.injEq] at hmv
    rw [←hΓ_lem] at hLookup; simp at hLookup
  | sub _ _ _ _ _ ē1 _ hInner hTySub hEffSub ih =>
    subst hτ
    have he1 : ē1 = ∅ := EffSet.subset_empty_iff.mp (hē_lem ▸ hEffSub.2.1)
    cases hTySub with
    | boolAt =>
      exact ih V p hmv rfl hΓ_lem he1.symm
  | com | abs =>
    simp only [reduceCtorEq] at hτ
  | sel | app | ite | letIn | call | handle | raise =>
    exact absurd hmv (by simp)

lemma val_bool_const_non_var
    (V : Val) (p : PName)
    (hv : ¬∃ i, V = .var i)
    (h : TypedC 𝔽 𝔻 Θ Γ (.val V) (.boolAt p) ∅) :
    ∃ b : Bool, V = .const b p := by
  generalize hmv : (.val V : CExp) = mv at h
  generalize hτ : Ty.boolAt p = τ at h
  generalize hē_lem : (∅ : EffSet) = ē_lem at h
  induction h generalizing V p with
  | const _ _ c p' _ =>
    simp only [CExp.val.injEq] at hmv
    simp only [Ty.boolAt.injEq] at hτ
    obtain ⟨rfl⟩ := hmv
    exact ⟨c, by rw [hτ]⟩
  | var _ _ x _ hLookup _ =>
    obtain ⟨rfl⟩ := hmv
    absurd hv; exists x
  | sub _ _ _ _ _ ē1 _ hInner hTySub hEffSub ih =>
    subst hτ
    have he1 : ē1 = ∅ := EffSet.subset_empty_iff.mp (hē_lem ▸ hEffSub.2.1)
    cases hTySub with
    | boolAt =>
      exact ih V p hv hmv rfl he1.symm
  | com | abs =>
    simp only [reduceCtorEq] at hτ
  | sel | app | ite | letIn | call | handle | raise =>
    exact absurd hmv (by simp)

-- A value typed at an arrow type must be com, lam, var, or raise.
-- Proved by generalising term + type + effects before induction so the sub IH fires.
private lemma val_arrow_inv
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ τ' : Ty) (ps : Finset PName) (ē : EffSet)
    (h : TypedC 𝔽 𝔻 Θ Γ (.val V) (.arrow τ ps ē τ') ∅) :
    (∃ p q, V = .com p q ∧ τ = Ty.boolAt p ∧ τ' = Ty.boolAt q) ∨
    (∃ τ₁ body, V = .lam τ₁ body) ∨
    (∃ x, V = .var x) := by
  generalize hmv : (.val V : CExp)          = mv    at h
  generalize hτ  : (Ty.arrow τ ps ē τ')       = τ_val at h
  generalize hε  : (∅ : EffSet)          = ε_val at h
  induction h generalizing V τ ps ē τ' with
  | com _ _ p q _ _ =>
    simp [Ty.arrow.injEq] at hτ; obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
    simp only [CExp.val.injEq] at hmv; exact Or.inl ⟨p, q, hmv, rfl, rfl⟩
  | abs _ _ τ₁ _ _ _ body _ _ =>
    simp only [CExp.val.injEq] at hmv; exact Or.inr (Or.inl ⟨τ₁, body, hmv⟩)
  | var _ _ x _ _ _ =>
    simp only [CExp.val.injEq] at hmv; exact Or.inr (Or.inr ⟨x, hmv⟩)
  | const _ _ _ _ _ => simp at hτ
  | sub _ _ _ _ _ ε1 _ hInner hTySub hEffSub ih =>
    rw [←hε] at hEffSub
    have hε1 : ε1 = ∅ := EffSet.subset_empty_iff.mp hEffSub.2.1
    subst hε1
    cases hTySub with
    | boolAt => simp at hτ
    | arrow τ₁ τ₁' τ₂ τ₂' ps1 ps2 e1 e2 hSub_t hSub_t' _ _ hEff_inner =>
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨ht_eq, _, hē_eq, ht'_eq⟩ := hτ
      subst ht_eq; subst ht'_eq
      rcases ih V τ₁ τ₁' ps1 e1 hmv rfl rfl with ⟨p, q, hv, ht1, ht1'⟩ | h | h
      · rw [ht1] at hSub_t; rw [ht1'] at hSub_t'
        cases hSub_t; cases hSub_t'
        exact Or.inl ⟨p, q, hv, rfl, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  | sel _ _ _ _ _ _ _ _ _ _ _ _ | app _ _ _ _ _ _ _ _ _ _ _ _
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | letIn _ _ _ _ _ _ _ _ _ _ _
  | call _ _ _ _ _ _ _ _ _ _ _ _ | handle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | raise _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv

-- A variable value cannot be typed in an empty context.
private lemma val_var_empty
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ : PCtx) (x : Nat) (τ : Ty)
    (h : TypedC 𝔽 𝔻 Θ [] (.val (.var x)) τ ∅) : False := by
  generalize hmv  : (.val (.var x) : CExp) = mv    at h
  generalize hΓ   : ([] : TyCtx)             = Γ_lem at h
  generalize hε   : (∅ : EffSet)        = ε_val at h
  induction h with
  | var _ _ x' _ hLookup _ =>
    simp only [CExp.val.injEq] at hmv
    rw [←hΓ] at hLookup; simp at hLookup
  | sub _ _ _ _ _ ε1 _ hInner _ hEffSub ih =>
    rw [←hε] at hEffSub
    exact ih hmv hΓ (EffSet.subset_empty_iff.mp hEffSub.2.1).symm
  | _ => cases hmv

-- TypedC.progress_eff (Progress with Effects)
-- If Θ ; [] ⊢ M : τ | ē, then one of the following holds:
--   (1) M is a value,
--   (2) ∃ M' μ, ChoreoStep 𝔽 𝔻 [] M μ M',
--   (3) M = ℰ[raise eff V] where eff ∈ ē, eff ∉ bh(ℰ), and the parameters of eff are steppable in ℰ.
/-- Progress with ambient effects: a well-typed closed choreography is
either a value, can take a `ChoreoStep`, or is stuck decomposed as
`ℰ[raise eff V]` for an effect `eff` declared in `ē` but not handled by `ℰ`. -/
lemma TypedC.progress_eff
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (M : CExp) (τ : Ty) (ē : EffSet)
    (hM : TypedC 𝔽 𝔻 Θ [] M τ ē) :
    -- Case 1: M is a value
    (∃ V : Val, M = .val V) ∨
    -- Case 2: M steps
    (∃ (M' : CExp) (μ : Observable), ChoreoStep 𝔽 𝔻 [] M μ M') ∨
    -- Case 3: M decomposes as ℰ[raise eff V] with unhandled effect
    (∃ (ℰ : EvalCtx) (eff : Effect) (V : Val),
        eff ∈ ē ∧
        SteppableAll eff.params [] ℰ ∧
        eff ∉ ℰ.boundHandlers ∧
        ℰ.fill (.raise eff V) = M) := by
  generalize hΓ : [] = Γ at hM
  induction hM with
  | com Θ Γ p q hpΘ hqΘ => exact Or.inl ⟨Val.com p q, by simp⟩
  | var Θ Γ x t hLookup hPn => exact Or.inl ⟨Val.var x, by simp⟩
  | const Θ Γ c p hpΘ => exact Or.inl ⟨Val.const c p, by simp⟩
  | abs Θ Γ t τ' ps ē body hBody hPn hPnEq _ => exact Or.inl ⟨Val.lam t body, by simp⟩
  | raise Θ Γ sig eff V hSig hName hLen hNodup hPs hV ihV =>
    -- `raise eff V` is itself the (uncaught) raise decomposition, with an empty context.
    exact Or.inr (Or.inr ⟨EvalCtx.nil, eff, V, by simp,
      by simp [SteppableAll]; intro p' _; exact Steppable.hole p' Γ,
      by simp [EvalCtx.boundHandlers],
      by simp [EvalCtx.fill]⟩)
  | sel Θ Γ p q l m τ ē hp hq hm ih =>
    exact Or.inr (Or.inl ⟨m, .select p q l,
      ChoreoStep.sel p q l EvalCtx.nil _ _ (ChoreoRed.select p q l m) (Steppable.hole p Γ) (Steppable.hole q Γ)⟩)
  | app Θ Γ V m t τ' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    have hFree := TypedC.val_effectFree 𝔽 𝔻 _ _ _ _ _ hm1
    match val_arrow_inv 𝔽 𝔻 Θ Γ V t τ' ps ē₁ hFree with
    | Or.inl ⟨p, q, hv, ht, ht'⟩ =>
      match ihm2 hΓ with
      | Or.inl ⟨V₂, hVal2⟩ =>
        rw [hVal2] at hm2
        have hFree2 := TypedC.val_effectFree 𝔽 𝔻 _ _ _ _ _ hm2
        rw [ht, ← hΓ] at hFree2
        obtain ⟨c, hv2⟩ := val_bool_const 𝔽 𝔻 _ V₂ p hFree2
        rw [hv, hVal2, hv2]
        exact Or.inr (Or.inl ⟨.val (.const c q), .com p q,
          ChoreoStep.com p q EvalCtx.nil _ _ (ChoreoRed.com p q c)
            (Steppable.hole p Γ) (Steppable.hole q Γ)⟩)
      | Or.inr (Or.inl ⟨M', μ, hStep⟩) =>
        have hStep' : ChoreoStep 𝔽 𝔻 Γ (.app (.com p q) m) μ (.app (Val.com p q) M') := by
          cases hStep with
          | com p' q' ℰ M1 M2 hRed hPStep hQStep =>
            exact ChoreoStep.com p' q' (EvalCtx.frame (Frame.appR (Val.com p q)) ℰ) M1 M2 hRed (Steppable.frame p' Γ (Frame.appR (Val.com p q)) ℰ hPStep) (Steppable.frame q' Γ (Frame.appR (Val.com p q)) ℰ hQStep)
          | sel p' q' l ℰ M1 M2 hRed hPStep hQStep =>
            exact ChoreoStep.sel p' q' l (EvalCtx.frame (Frame.appR (Val.com p q)) ℰ) M1 M2 hRed (Steppable.frame p' Γ (Frame.appR (Val.com p q)) ℰ hPStep) (Steppable.frame q' Γ (Frame.appR (Val.com p q)) ℰ hQStep)
          | tau p' ps ℰ M1 M2 hRed hP hPStep =>
            exact ChoreoStep.tau p' ps (EvalCtx.frame (Frame.appR (Val.com p q)) ℰ) M1 M2 hRed hP (Steppable.frame p' Γ (Frame.appR (Val.com p q)) ℰ hPStep)
          | tau_norm ℰ M1 M2 hRed =>
            exact ChoreoStep.tau_norm (EvalCtx.frame (Frame.appR (Val.com p q)) ℰ) M1 M2 hRed
        rw [←hv] at hStep'
        exact Or.inr (Or.inl ⟨.app V M', μ, hStep'⟩)
      | Or.inr (Or.inr ⟨ℰ, eff', V', hEffIn', hSteppable', hUnbound', hDecomp'⟩) =>
        exact Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR (Val.com p q)) ℰ, eff', V', hEffIn',
          by simp [SteppableAll] at *; intro p'' hp''; exact Steppable.frame p'' Γ (Frame.appR (Val.com p q)) ℰ (hSteppable' p'' hp''),
          by simp [EvalCtx.boundHandlers] at *; exact hUnbound',
          by simp only [EvalCtx.fill, Frame.fill]; rw [← hv, hDecomp']⟩)
    | Or.inr (Or.inl ⟨τ₁, body, hv_lam⟩) =>
      rw [hv_lam] at hFree
      obtain ⟨p, hPnVal⟩ := pnVal_nonempty (hWFF := hWFF) (hWFD := hWFD) hFree
      rw [hv_lam]
      exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau_norm EvalCtx.nil _ _
        (ChoreoRed.app τ₁ body m)
        ⟩)
    | Or.inr (Or.inr ⟨x, hv_var⟩) =>
      rw [hv_var, ← hΓ] at hFree
      exact (val_var_empty 𝔽 𝔻 Θ x (t.arrow ps ē₁ τ') hFree).elim
  | ite Θ Γ m mt me p τ ē hp hm hmt hme ihm ihmt ihme =>
    match ihm hΓ with
    | Or.inl ⟨V, hVal⟩ =>
      -- V is a value of type Bool, so it must be either true or false
      have hBool : ∃ b, V = Val.const b p :=
        val_bool_const 𝔽 𝔻 Θ V p
          (hΓ ▸ (TypedC.val_effectFree 𝔽 𝔻 _ _ _ _ _ (hVal ▸ hm)))
      rcases hBool with ⟨b, hb⟩
      rw [hb] at hVal
      cases b with
      | true => rw [hVal]; exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau p {p} EvalCtx.nil _ _ (ChoreoRed.ifTrue p mt me) (Finset.mem_singleton_self p) (Steppable.hole p Γ)⟩)
      | false => rw [hVal]; exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau p {p} EvalCtx.nil _ _ (ChoreoRed.ifFalse p mt me) (Finset.mem_singleton_self p) (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', μ, hStep⟩) =>
      have hStep' : ChoreoStep 𝔽 𝔻 Γ (.ite p m mt me) μ (.ite p M' mt me) := by
        cases hStep with
        | com p' q ℰ M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.com p' q (EvalCtx.frame (Frame.ite p mt me) ℰ) M1 M2 hRed (Steppable.frame p' Γ (Frame.ite p mt me) ℰ hPStep) (Steppable.frame q Γ (Frame.ite p mt me) ℰ hQStep)
        | sel p' q l ℰ M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.sel p' q l (EvalCtx.frame (Frame.ite p mt me) ℰ) M1 M2 hRed (Steppable.frame p' Γ (Frame.ite p mt me) ℰ hPStep) (Steppable.frame q Γ (Frame.ite p mt me) ℰ hQStep)
        | tau p' ps ℰ M1 M2 hRed hP hPStep =>
          exact ChoreoStep.tau p' ps (EvalCtx.frame (Frame.ite p mt me) ℰ) M1 M2 hRed hP (Steppable.frame p' Γ (Frame.ite p mt me) ℰ hPStep)
        | tau_norm ℰ M1 M2 hRed =>
          exact ChoreoStep.tau_norm (EvalCtx.frame (Frame.ite p mt me) ℰ) M1 M2 hRed
      exact Or.inr (Or.inl ⟨.ite p M' mt me, μ, hStep'⟩)
    | Or.inr (Or.inr ⟨ℰ, eff, V, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.ite p mt me) ℰ) := by
        simp [SteppableAll]
        intro p' hp'
        exact Steppable.frame p' Γ (Frame.ite p mt me) ℰ (hSteppable p' hp')
      have hDecomp' : (EvalCtx.frame (Frame.ite p mt me) ℰ).fill (.raise eff V) = .ite p m mt me := by
        simp [EvalCtx.fill, Frame.fill]
        rw [hDecomp]
      exact Or.inr (Or.inr ⟨_, eff, V, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | letIn Θ Γ τ₁ τ₂ M₁ M₂ ē hm1 hm2 ihm1 ihm2 =>
    match ihm1 hΓ with
    | Or.inl ⟨V, hVal⟩ =>
      rw [hVal] at hm1
      have hP : ∃p, p ∈ pnVal Γ V := pnVal_nonempty (hWFF := hWFF) (hWFD := hWFD) (TypedC.val_effectFree 𝔽 𝔻 _ _ _ _ _ hm1)
      rcases hP with ⟨p, hp⟩
      rw [hVal]
      exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p _ EvalCtx.nil _ _ (ChoreoRed.letVal τ₁ V M₂) hp (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', μ, hStep⟩) =>
      have hStep' : ChoreoStep 𝔽 𝔻 Γ (CExp.letIn τ₁ M₁ M₂) μ (CExp.letIn τ₁ M' M₂) := by
        cases hStep with
        | com p q ℰ M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.com p q (EvalCtx.frame (Frame.letL τ₁ M₂) ℰ) M1 M2 hRed (Steppable.frame p Γ (Frame.letL τ₁ M₂) ℰ hPStep) (Steppable.frame q Γ (Frame.letL τ₁ M₂) ℰ hQStep)
        | sel p q l ℰ M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.sel p q l (EvalCtx.frame (Frame.letL τ₁ M₂) ℰ) M1 M2 hRed (Steppable.frame p Γ (Frame.letL τ₁ M₂) ℰ hPStep) (Steppable.frame q Γ (Frame.letL τ₁ M₂) ℰ hQStep)
        | tau p ps ℰ M1 M2 hRed hP hPStep =>
          exact ChoreoStep.tau p ps (EvalCtx.frame (Frame.letL τ₁ M₂) ℰ) M1 M2 hRed hP (Steppable.frame p Γ (Frame.letL τ₁ M₂) ℰ hPStep)
        | tau_norm ℰ M1 M2 hRed =>
          exact ChoreoStep.tau_norm (EvalCtx.frame (Frame.letL τ₁ M₂) ℰ) M1 M2 hRed
      exact Or.inr (Or.inl ⟨.letIn τ₁ M' M₂, μ, hStep'⟩)
    | Or.inr (Or.inr ⟨ℰ, eff, V, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.letL τ₁ M₂) ℰ) := by
        simp [SteppableAll]
        intro p hp
        exact Steppable.frame p Γ (Frame.letL τ₁ M₂) ℰ (hSteppable p hp)
      have hDecomp' : (EvalCtx.frame (Frame.letL τ₁ M₂) ℰ).fill (.raise eff V) = CExp.letIn τ₁ M₁ M₂ := by
        simp [EvalCtx.fill, Frame.fill]
        rw [hDecomp]
      exact Or.inr (Or.inr ⟨_, eff, V, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPs =>
    have hP : ∃p, p ∈ ps := by
      simp [WFProcDefs] at hWFD
      rcases hWFD.2 _ hDef with ⟨hNotEmpty, _⟩
      have hQsNE : qs ≠ [] := by intro h; simp [h] at hNotEmpty
      have hPsNE : ps ≠ [] := by intro h; simp [h] at hLen; exact hQsNE (List.eq_nil_of_length_eq_zero hLen.symm)
      exact ⟨ps.head hPsNE, List.head_mem hPsNE⟩
    rcases hP with ⟨p, hp⟩
    exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p ps.toFinset EvalCtx.nil _ _ (ChoreoRed.def_ f ps qs t ē body hDef hLen hNodup) (List.mem_toFinset.mpr hp) (Steppable.hole p Γ)⟩)
  | handle Θ Γ m H t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm _ _ _ ihm =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    match ihm hΓ with
    | Or.inl ⟨V, hVal⟩ =>
      rw [hVal] at hm
      have hP : ∃p, p ∈ H.eff.params := by
        rw [←hSigPs] at hLen
        simp [WFEffSigs] at hWFF
        rcases hWFF.2 _ hSig with ⟨_, hArgType, _⟩
        have hSigPsNE : sig.params ≠ [] := by
          rcases pnTy_nonempty sig.argType with ⟨p, hp⟩
          have h' := hArgType hp
          intro h
          simp [h] at h'
        have hEffPsNE : H.eff.params ≠ [] := by
          intro h
          simp [h] at hLen
          exact hSigPsNE (List.eq_nil_of_length_eq_zero hLen.symm)
        exact ⟨H.eff.params.head hEffPsNE, List.head_mem hEffPsNE⟩
      rcases hP with ⟨p, hp⟩
      rw [hVal]
      exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p _ EvalCtx.nil _ _ (ChoreoRed.return_ H V) (List.mem_toFinset.mpr hp) (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', μ, hStep⟩) =>
      have hStep' : ChoreoStep 𝔽 𝔻 Γ (m.handle H) μ (M'.handle H) := by
        cases hStep with
        | com p q ℰ M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.com p q (EvalCtx.frame (Frame.handle H) ℰ) M1 M2 hRed (Steppable.frame p Γ (Frame.handle H) ℰ hPStep) (Steppable.frame q Γ (Frame.handle H) ℰ hQStep)
        | sel p q l ℰ M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.sel p q l (EvalCtx.frame (Frame.handle H) ℰ) M1 M2 hRed (Steppable.frame p Γ (Frame.handle H) ℰ hPStep) (Steppable.frame q Γ (Frame.handle H) ℰ hQStep)
        | tau p ps ℰ M1 M2 hRed hP hPStep =>
          exact ChoreoStep.tau p ps (EvalCtx.frame (Frame.handle H) ℰ) M1 M2 hRed hP (Steppable.frame p Γ (Frame.handle H) ℰ hPStep)
        | tau_norm ℰ M1 M2 hRed =>
          exact ChoreoStep.tau_norm (EvalCtx.frame (Frame.handle H) ℰ) M1 M2 hRed
      exact Or.inr (Or.inl ⟨M'.handle H, μ, hStep'⟩)
    | Or.inr (Or.inr ⟨ℰ, eff, V, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      by_cases hEffInHandler : eff = H.eff
      · -- The effect is handled by this handler, so it can take a step by the return_ rule.
        have hP : ∃p, p ∈ eff.params := by
          rcases pnCExp_nonempty (hWFF := hWFF) (hWFD := hWFD) hm with ⟨p, hp⟩
          have hPn := TypedC.pn_subset_pctx hWFF hWFD hm
          simp [hEffInHandler]
          exact ⟨p, List.mem_toFinset.mp (hPn.1 hp)⟩
        rcases hP with ⟨p, hp⟩
        rw [hEffInHandler] at hUnbound hSteppable hp
        rw [←hDecomp, hEffInHandler]
        exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p H.eff.params.toFinset EvalCtx.nil _ _ (ChoreoRed.handle sig ℰ H V hSteppable hSig hName hUnbound) (List.mem_toFinset.mpr hp) (Steppable.hole p Γ)⟩)
      · have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.handle H) ℰ) := by
          simp [SteppableAll]
          intro p hp
          exact Steppable.frame p Γ (Frame.handle H) ℰ (hSteppable p hp)
        have hDecomp' : (EvalCtx.frame (Frame.handle H) ℰ).fill (.raise eff V) = CExp.handle m H := by
          simp [EvalCtx.fill, Frame.fill]
          rw [hDecomp]
        exact Or.inr (Or.inr ⟨_, eff, V, (by simp [hEffInHandler] at hEffIn; exact hEffIn), hSteppable', (by simp [EvalCtx.boundHandlers, hUnbound, hEffInHandler]), hDecomp'⟩)
  | sub Θ Γ m τ₁ τ₂ ē1 ē2 hInner hTySub hEffSub ih =>
    match ih hΓ with
    | Or.inl ⟨V, hVal⟩ => exact Or.inl ⟨V, hVal⟩
    | Or.inr (Or.inl ⟨M', μ, hStep⟩) => exact Or.inr (Or.inl ⟨M', μ, hStep⟩)
    | Or.inr (Or.inr ⟨ℰ, eff, V, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      exact Or.inr (Or.inr ⟨ℰ, eff, V, hEffSub.2.1 hEffIn, hSteppable, hUnbound, hDecomp⟩)

-- TypedC.progress (Progress)
-- If θ ; [] ⊢ M : τ | [], then either M is a value or M steps.
/-- Main Choreo-level progress theorem, no ambient effects (`ē = ∅`):
a well-typed closed choreography is either a value or can take a
`ChoreoStep`. Specializes `TypedC.progress_eff` by ruling out the stuck-raise
case, which is impossible when `ē = ∅`. -/
theorem TypedC.progress
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (M : CExp) (τ : Ty)
    (Θ : PCtx) (hM : TypedC 𝔽 𝔻 Θ [] M τ ∅) :
    (∃ V : Val, M = .val V) ∨
    (∃ (M' : CExp) (μ : Observable), ChoreoStep 𝔽 𝔻 [] M μ M') := by
    -- Proof: Apply TypedC.progress_eff and rule out the third case since ē = ∅.
  have h := TypedC.progress_eff 𝔽 𝔻 hWFF hWFD Θ M τ ∅ hM
  rcases h with h1 | h2 | ⟨_, eff, _, hEffMem, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · simp at hEffMem

end Choreff.Choreo
