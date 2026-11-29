import Choreff.Network.Shift
import Choreff.Network.Typing.RenamePNames
import Choreff.Network.Typing.Substitution

/-!
# Preservation

Subject reduction for silent steps: `ProcRed.preservation`, `ProcStep.preservation`; typing of `fix`-unfolding.
-/

namespace Choreff.Network

-- ─── Small-step preservation (silent steps only) ──────────────────────────────
--
-- Restricted to Action.ε: Network.Action.recv is not preservation-safe standalone (the
-- received constant is unconstrained by typing — real type-correctness for recv
-- only exists once paired with a matching send at the NetStep level), and
-- Network.Action.send/Network.Action.select/Network.Action.offer are properly about matching two processes across a
-- network, not a single-process fact. See project discussion.
/-- The typing facts the (p-handle) contractum is assembled from: the effect
clause with `x := v` substituted, at the handler's own result indices `τ0 | ē0`
(below the redex's), and the continuation `λ. handle ℰ[#0] with H`, at exactly
the handler's continuation type. -/
lemma TypedN.pHandle_continuation
    (𝔽 : List EffSig) (𝔻 : List ProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (Γ : TyCtx) (ℰ : EvalCtx) (H : Handler) (v : Val) (sig : EffSig)
    (τ : Ty) (ē : EffSet)
    (hP : TypedN 𝔽 𝔻 Θ Γ (.handle (ℰ.fill (.raise H.eff (.val v))) H) τ ē)
    (hNotBound : H.eff ∉ ℰ.boundHandlers) (hSigF : sig ∈ 𝔽) (hSigName : sig.name = H.eff.name) :
    ∃ τ0 ē0, TySub Θ τ0 τ ∧ EffSet.Sub Θ ē0 ē ∧
      TypedN 𝔽 𝔻 Θ (H.contVarTy :: Γ) (substExp 1 v H.effBody) τ0 ē0 ∧
      TypedN 𝔽 𝔻 Θ Γ (.val (.lam (substPNamesTy sig.params H.eff.params sig.retType)
          ((shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)) |>.handle (shiftHandler 0 1 H))))
        H.contVarTy ∅ := by
  obtain ⟨τ0, ē0, qs, sig', hSub, hESub, hSig', hName', hSigPs, hLen, hNodup, hEffTy, hContTy,
    hSubΘ, hEffBody, hRetBody, hM0⟩ :=
    TypedN.inv_handle 𝔽 𝔻 hWFF hWFD Θ Γ
      (ℰ.fill (.raise H.eff (.val v))) H τ ē hP
  -- sig (from the reduction) and sig' (from the typing derivation) are both
  -- the signature of H.eff in 𝔽, hence equal by uniqueness of effect names.
  have hSigEq : sig' = sig :=
    List.inj_on_of_nodup_map hWFF.1 hSig' hSigF (hName'.trans hSigName.symm)
  rw [hSigEq] at hEffTy hContTy hSigPs
  have hLen' : H.eff.params.length = sig.params.length := by rw [hSigPs]; exact hLen
  rw [← hSigPs] at hEffTy hContTy
  -- Decompose the redex `raise H.eff v` sitting in the hole of ℰ.
  obtain ⟨τ1, ē1, hCtxTy, hHole⟩ :=
    TypedN.decompose_fill 𝔽 𝔻 hWFF hWFD Θ Γ ℰ H.retVarTy (insert H.eff ē0)
      (.raise H.eff (.val v)) hM0
  obtain ⟨sig_r, hSigR, hNameR, hLenR, hNodupR, hPsΘ, hEffMem, hV, hT2Sub⟩ :=
    TypedN.inv_raise_val 𝔽 𝔻 hWFF Θ Γ H.eff v τ1 ē1 hHole
  have hSigREq : sig_r = sig :=
    List.inj_on_of_nodup_map hWFF.1 hSigR hSigF (hNameR.trans hSigName.symm)
  rw [hSigREq] at hV hT2Sub
  -- v : H.effVarTy | ē1  (the raise rule already types v at exactly that type)
  have hV_eff : TypedN 𝔽 𝔻 Θ Γ (.val v) H.effVarTy ē1 := by
    have hPnV := (TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ _ _ hV).1
    have hPnē1 := (TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ τ1 ē1 hHole).2
    rw [hEffTy]
    exact TypedN.sub Θ Γ (.val v) _ _ ∅ ē1 hV (TySub.refl Θ _ hPnV)
      ⟨EffSet.empty_subset _, hPnē1⟩
  -- Substitute v for x (idx 1) in H.effBody, leaving H.contVarTy :: Γ.
  have hStep1 := TypedN.subst_general 𝔽 𝔻 Θ [H.contVarTy] Γ H.effBody v τ0 H.effVarTy
    ē0 ē1 hEffBody hV_eff
  -- Build the continuation `cont` and type it at exactly H.contVarTy.
  set contParamTy := substPNamesTy sig.params H.eff.params sig.retType with hContParamTy
  have hPnCont : pnTy H.contVarTy ⊆ Θ := by
    have hWFsig := hWFF.2 sig hSigF
    have hPnRet1 : pnTy contParamTy ⊆ Θ :=
      (procsub_in_ty sig.params H.eff.params sig.retType hLen' hWFsig.2.2).trans hSubΘ
    have hPnτ0ē0 := TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ (H.retVarTy :: Γ) H.retBody τ0 ē0 hRetBody
    rw [hContTy]; simp only [pnTy]
    exact Finset.union_subset (Finset.union_subset hPnRet1 hPnτ0ē0.1) hPnτ0ē0.2
  have hVar0 : TypedN 𝔽 𝔻 Θ (contParamTy :: Γ) (.val (.var 0)) contParamTy ∅ :=
    TypedN.var Θ (contParamTy :: Γ) 0 contParamTy rfl
      ((procsub_in_ty sig.params H.eff.params sig.retType hLen'
        (hWFF.2 sig hSigF).2.2).trans hSubΘ)
  have hVar0' : TypedN 𝔽 𝔻 Θ (contParamTy :: Γ) (.val (.var 0)) τ1 ē1 :=
    TypedN.sub Θ (contParamTy :: Γ) (.val (.var 0)) contParamTy τ1 ∅ ē1 hVar0 hT2Sub
      ⟨EffSet.empty_subset _, (TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ τ1 ē1 hHole).2⟩
  have hCtxTy' := TypedEC.weaken 𝔽 𝔻 Θ Γ [contParamTy] ℰ τ1 H.retVarTy ē1
    (insert H.eff ē0) hCtxTy
  have hHole' : TypedN 𝔽 𝔻 Θ (contParamTy :: Γ)
      (((shiftEvalCtx 0 1 ℰ)).fill (.val (.var 0))) H.retVarTy (insert H.eff ē0) :=
    TypedEC.fill_typed 𝔽 𝔻 hWFF hWFD Θ (contParamTy :: Γ) (shiftEvalCtx 0 1 ℰ) τ1 H.retVarTy
      ē1 (insert H.eff ē0) (by simpa using hCtxTy') (.val (.var 0)) hVar0'
  have hBodyCont : TypedN 𝔽 𝔻 Θ (contParamTy :: Γ)
      ((shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)) |>.handle (shiftHandler 0 1 H)) τ0 ē0 := by
    cases H with
    | mk eff tx tk body_eff tr body_ret =>
      simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
        Handler.effBody, Handler.retBody] at hEffTy hContTy hEffBody hRetBody hHole'
      refine TypedN.handle_qs Θ (contParamTy :: Γ) sig.params
        ((shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
        (.mk eff tx tk (shiftExp 2 1 body_eff) tr (shiftExp 1 1 body_ret)) τ0 ē0 sig
        hSigF hSigName rfl hLen' hNodup hEffTy hContTy ?_ ?_ hHole'
      · simpa using TypedN.weaken_general 𝔽 𝔻 Θ Γ [contParamTy] [tk, tx] body_eff τ0 ē0
          (by simpa using hEffBody)
      · simpa using TypedN.weaken_general 𝔽 𝔻 Θ Γ [contParamTy] [tr] body_ret τ0 ē0
          (by simpa using hRetBody)
  have hCont : TypedN 𝔽 𝔻 Θ Γ (.val (.lam contParamTy
      ((shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)) |>.handle (shiftHandler 0 1 H))))
      H.contVarTy ∅ := by
    rw [hContTy] at hPnCont ⊢
    exact TypedN.abs Θ Γ contParamTy τ0 ē0 _ hBodyCont hPnCont
  exact ⟨τ0, ē0, hSub, hESub, by simpa using hStep1, hCont⟩

/-- Subject reduction for `.ε` `ProcRed`: a well-typed single process
that takes a pure (silent) reduction step keeps the same type and effect set. -/
theorem ProcRed.preservation
    (𝔽 : List EffSig) (𝔻 : List ProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (Γ : TyCtx) (P P' : Exp) (τ : Ty) (ē : EffSet)
    (hP : TypedN 𝔽 𝔻 Θ Γ P τ ē)
    (hRed : ProcRed 𝔽 𝔻 P .ε P') :
    TypedN 𝔽 𝔻 Θ Γ P' τ ē := by
  cases hRed with
  | pApp ty body v =>
      obtain ⟨t, hLam, hV⟩ := TypedN.inv_app_val 𝔽 𝔻 hWFF hWFD Θ Γ (.lam ty body) (.val v) τ ē hP
      obtain ⟨ē0, τ0, hArrowSub, hBody⟩ := TypedN.inv_lam 𝔽 𝔻 Θ Γ ty body (.arrow t ē τ) ē hLam
      obtain ⟨t2, e2, t2', hEqArrow, hDomSub, hCoSub, hEffSub⟩ :=
        TySub.inv_arrow_left hArrowSub
      simp only [Ty.arrow.injEq] at hEqArrow
      obtain ⟨rfl, rfl, rfl⟩ := hEqArrow
      have hV_ty : TypedN 𝔽 𝔻 Θ Γ (.val v) ty ē :=
        TypedN.sub Θ Γ (.val v) t ty ē ē hV hDomSub
          ⟨EffSet.subset_refl _, (TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ _ _ hP).2⟩
      have hV_free : TypedN 𝔽 𝔻 Θ Γ (.val v) ty ∅ := TypedN.val_effectFree 𝔽 𝔻 Θ Γ v ty ē hV_ty
      have hSubst := TypedN.subst 𝔽 𝔻 Θ Γ body v τ0 ty ē0 hBody hV_free
      exact TypedN.sub Θ Γ (substExp 0 v body) τ0 τ ē0 ē hSubst hCoSub hEffSub
  | pIfTrue _ =>
      rename_i pElse
      exact (TypedN.inv_ite 𝔽 𝔻 Θ Γ (.val (.const true)) P' pElse τ ē hP).2.1
  | pIfFalse _ =>
      rename_i pThen
      exact (TypedN.inv_ite 𝔽 𝔻 Θ Γ (.val (.const false)) pThen P' τ ē hP).2.2
  | pBot =>
      rcases TypedN.inv_app 𝔽 𝔻 hWFF hWFD Θ Γ (.val .bot) (.val .bot) τ ē hP with
        ⟨t, hFun, -⟩ | ⟨rfl, -, -⟩
      · cases TySub.bot_left (TypedN.inv_bot 𝔽 𝔻 Θ Γ _ ē hFun) rfl
      · have hPnEff := (TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ _ _ hP).2
        exact TypedN.sub Θ Γ (.val .bot) .bot .bot ∅ ē (TypedN.bot Θ Γ) TySub.bot
          ⟨EffSet.empty_subset _, hPnEff⟩
  | pDef f ps qs ty' ē' body hDef hLen =>
      obtain ⟨qs'', τ'', ē'', body'', hDef'', hLen'', hNodup'', hInΘ'', hSub, hESub⟩ :=
        TypedN.inv_call 𝔽 𝔻 hWFD Θ Γ f ps τ ē hP
      have hEqRec : (⟨f, qs, ty', ē', body⟩ : ProcDef) = ⟨f, qs'', τ'', ē'', body''⟩ :=
        List.inj_on_of_nodup_map hWFD.1 hDef hDef'' rfl
      simp only [ProcDef.mk.injEq] at hEqRec
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hEqRec
      have hWF := hWFD.2 _ hDef
      have hWFbody : TypedN 𝔽 𝔻 qs.toFinset [] body ty' ē' := hWF.2.1
      have hQsNodup : qs.Nodup := hWF.1
      have h1 := TypedN.substPNames 𝔽 𝔻 hWFF hWFD qs.toFinset [] body ty' ē' qs ps hLen
        hNodup'' (Finset.Subset.refl _) hWFbody
      simp only [List.map_nil] at h1
      have hSubQsPs : qs.toFinset.image (substPName qs ps) ⊆ ps.toFinset := by
        intro x hx
        simp only [Finset.mem_image, List.mem_toFinset] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        exact List.mem_toFinset.mpr (substPName_mem_of_mem_qs qs ps hLen hq)
      have hPsSubΘ : ps.toFinset ⊆ Θ := fun x hx => hInΘ'' x (List.mem_toFinset.mp hx)
      have h2 := TypedN.mono_pctx 𝔽 𝔻 _ Θ [] _ _ _ h1 (hSubQsPs.trans hPsSubΘ)
      have hShiftFree := TypedN.shift_eq h2 0 Γ.length (by simp)
      have h3 := TypedN.weaken_general 𝔽 𝔻 Θ [] Γ [] (substPNamesExp qs ps body)
        (substPNamesTy qs ps ty') (substPNamesEffSet qs ps ē') h2
      simp only [List.nil_append, List.append_nil, List.length_nil] at h3
      rw [hShiftFree] at h3
      exact TypedN.sub (𝔽 := 𝔽) (𝔻 := 𝔻) _ _ _ _ _ _ _ h3 hSub hESub
  | pHandle ℰ H v sig hNotBound hSigF hSigName =>
      obtain ⟨τ0, ē0, hSub, hESub, hStep1, hCont⟩ :=
        TypedN.pHandle_continuation 𝔽 𝔻 hWFF hWFD Θ Γ ℰ H v sig τ ē hP hNotBound hSigF hSigName
      have hStep2 := TypedN.subst 𝔽 𝔻 Θ Γ (substExp 1 v H.effBody) _ τ0 H.contVarTy ē0
        hStep1 hCont
      exact TypedN.sub Θ Γ _ τ0 τ ē0 ē hStep2 hSub hESub
  | pReturn H v =>
      obtain ⟨τ0, ē0, qs, sig, hSub, hESub, hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy,
        hSubΘ, hEffBody, hRetBody, hV0⟩ := TypedN.inv_handle 𝔽 𝔻 hWFF hWFD Θ Γ (.val v) H τ ē hP
      have hV_free : TypedN 𝔽 𝔻 Θ Γ (.val v) H.retVarTy ∅ :=
        TypedN.val_effectFree 𝔽 𝔻 Θ Γ v H.retVarTy (insert H.eff ē0) hV0
      have hSubst := TypedN.subst 𝔽 𝔻 Θ Γ H.retBody v τ0 H.retVarTy ē0 hRetBody hV_free
      exact TypedN.sub Θ Γ (substExp 0 v H.retBody) τ0 τ ē0 ē hSubst hSub hESub

-- ─── Single-process preservation (silent steps only) ──────────────────────────
/-- Subject reduction for `.ε` `ProcStep` (a `ProcRed.preservation` step
taken inside an evaluation context): follows by typing the context separately
via `TypedN.decompose_fill`/`TypedEC.fill_typed` and reassembling. -/
theorem ProcStep.preservation
    (𝔽 : List EffSig) (𝔻 : List ProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (Γ : TyCtx) (N N' : Exp) (τ : Ty) (ē : EffSet)
    (hN : TypedN 𝔽 𝔻 Θ Γ N τ ē)
    (hStep : ProcStep 𝔽 𝔻 N .ε N') :
    TypedN 𝔽 𝔻 Θ Γ N' τ ē := by
  cases hStep with
  | step P P' ℰ =>
      rename_i hRed
      obtain ⟨τ', ē', hCtx, hP⟩ := TypedN.decompose_fill 𝔽 𝔻 hWFF hWFD Θ Γ ℰ τ ē P hN
      exact TypedEC.fill_typed 𝔽 𝔻 hWFF hWFD Θ Γ ℰ τ' τ ē' ē hCtx P'
        (ProcRed.preservation 𝔽 𝔻 hWFF hWFD Θ Γ P P' τ' ē' hP hRed)

theorem ProcEpsStar.preservation {𝔽 : List EffSig} {𝔻 : List ProcDef}
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Θ : PCtx} {Γ : TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    (hStar : ProcEpsStar 𝔽 𝔻 P P') (hP : TypedN 𝔽 𝔻 Θ Γ P τ ē) :
    TypedN 𝔽 𝔻 Θ Γ P' τ ē := by
  induction hStar with
  | refl => exact hP
  | tail _ hstep ih => exact ProcStep.preservation 𝔽 𝔻 hWFF hWFD Θ Γ _ _ τ ē ih hstep

-- ─── Structural properties of pnVal / pnProc / pnHandler / pnBranches ────────
--
-- Unlike the Choreo-side `pnVal`, whose `.var i` case looks up `Γ[i]?` and
-- collects that type's process names, the network-side `pnVal` maps `.var _` to
-- `∅`: a network term never mentions a participant through a variable, only
-- through `send`/`recv`/`select`/`offer`/`call`/`raise` and its type
-- annotations. The context is therefore never consulted, and `pn*` is invariant
-- under any change of context — and hence under de Bruijn shifting, which only
-- renumbers variables.

/-- Inversion for `fix k:t. &_q{…}`, through `sub` wrappers. -/
lemma TypedN.inv_fix (𝔽 : List EffSig) (𝔻 : List ProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {q : PName} {brs : List (BrLabel × Exp)} {τ : Ty}
    {ē : EffSet}
    (hM : TypedN 𝔽 𝔻 Θ Γ (.fix t q brs) τ ē) :
    ∃ ē0 τ0, t = .arrow .bot ē0 τ0 ∧ pnTy t ⊆ Θ ∧ TySub Θ τ0 τ ∧ EffSet.Sub Θ ē0 ē ∧
      TypedN 𝔽 𝔻 Θ (t :: Γ) (.offer q brs) τ0 ē0 := by
  generalize hS : Exp.fix t q brs = S at hM
  induction hM with
  | fix Γ₀ τk τ₀ ē₀ q₀ brs₀ hk hpn hP _ =>
      simp only [Exp.fix.injEq] at hS
      obtain ⟨rfl, rfl, rfl⟩ := hS
      have hPn := TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD _ _ _ _ _ hP
      exact ⟨ē₀, τ₀, hk, hpn, TySub.refl Θ _ hPn.1, ⟨EffSet.subset_refl _, hPn.2⟩, hP⟩
  | sub _ _ _ _ _ _ _ hT hE ih =>
      obtain ⟨ē0, τ0, hk, hpn, hτ, hē, hP⟩ := ih hS
      exact ⟨ē0, τ0, hk, hpn, TySub.trans _ _ _ hτ hT, ⟨hē.1.trans hE.1, hE.2⟩, hP⟩
  | _ => cases hS

/-- Unrolling a `fix` keeps its type: a term `B` typed like the body, with
`k := λ_:⊥. fix k:t. &_q{…}`.  `B` the offer itself is the `fixUnfold` prophecy rule;
`B` a branch of the offer is the `fixOffer` step. -/
lemma fix_unfold_body_typed (𝔽 : List EffSig) (𝔻 : List ProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {q : PName} {brs : List (BrLabel × Exp)} {B : Exp}
    {τ : Ty} {ē : EffSet}
    (hM : TypedN 𝔽 𝔻 Θ Γ (.fix t q brs) τ ē)
    (hPB : ∀ τ0 ē0, TypedN 𝔽 𝔻 Θ (t :: Γ) (.offer q brs) τ0 ē0 →
      TypedN 𝔽 𝔻 Θ (t :: Γ) B τ0 ē0) :
    TypedN 𝔽 𝔻 Θ Γ
      (substExp 0 (.lam .bot (shiftExp 0 1 (.fix t q brs))) B) τ ē := by
  obtain ⟨ē0, τ0, rfl, hpn, hτ, hē, hP⟩ := TypedN.inv_fix 𝔽 𝔻 hWFF hWFD hM
  have hFix : TypedN 𝔽 𝔻 Θ Γ (.fix (.arrow .bot ē0 τ0) q brs) τ0 ē0 :=
    .fix Θ Γ _ τ0 ē0 q brs rfl hpn hP
  have hW := TypedN.weaken_general 𝔽 𝔻 Θ Γ [.bot] [] _ _ _ (by simpa using hFix)
  simp only [List.nil_append, List.length_nil, List.length_singleton,
    List.singleton_append] at hW
  have hK : TypedN 𝔽 𝔻 Θ Γ (.val (.lam .bot (shiftExp 0 1 (.fix (.arrow .bot ē0 τ0) q brs))))
      (.arrow .bot ē0 τ0) ∅ := .abs Θ Γ .bot τ0 ē0 _ hW hpn
  have h2 := TypedN.subst_general 𝔽 𝔻 Θ [] Γ _ _ τ0 _ ē0 ∅ (by simpa using hPB τ0 ē0 hP) hK
  exact .sub _ _ _ _ _ _ _ (by simpa using h2) hτ hē

lemma fix_unfold_typed (𝔽 : List EffSig) (𝔻 : List ProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {q : PName} {brs : List (BrLabel × Exp)} {τ : Ty}
    {ē : EffSet}
    (hM : TypedN 𝔽 𝔻 Θ Γ (.fix t q brs) τ ē) :
    TypedN 𝔽 𝔻 Θ Γ
      (substExp 0 (.lam .bot (shiftExp 0 1 (.fix t q brs))) (.offer q brs)) τ ē :=
  fix_unfold_body_typed 𝔽 𝔻 hWFF hWFD hM (fun _ _ h => h)

/-- The `fixOffer` step keeps the type (the chosen branch, unrolled). -/
lemma fixOffer_typed (𝔽 : List EffSig) (𝔻 : List ProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {q : PName} {brs : List (BrLabel × Exp)}
    {l : BrLabel} {B : Exp} {τ : Ty} {ē : EffSet}
    (hM : TypedN 𝔽 𝔻 Θ Γ (.fix t q brs) τ ē) (hmem : (l, B) ∈ brs) :
    TypedN 𝔽 𝔻 Θ Γ
      (substExp 0 (.lam .bot (shiftExp 0 1 (.fix t q brs))) B) τ ē :=
  fix_unfold_body_typed 𝔽 𝔻 hWFF hWFD hM
    (fun τ0 ē0 h => (TypedN.inv_offer 𝔽 𝔻 Θ _ q brs τ0 ē0 h).2.2 l B hmem)

end Choreff.Network
