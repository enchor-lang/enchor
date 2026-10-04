import Choreff.Network.Shift
import Choreff.Network.Typing.RenamePNames
import Choreff.Network.Typing.Substitution

/-!
# Preservation

Subject reduction for silent steps: `ProcRed.preservation`, `ProcStep.preservation`; typing of `μ`-unfolding.
-/

namespace Choreff.Network

-- ─── Small-step preservation (silent steps only) ──────────────────────────────
--
-- Restricted to PLabel.silent: recvL is not preservation-safe standalone (the
-- received constant is unconstrained by typing — real type-correctness for recv
-- only exists once paired with a matching send at the NetStep level), and
-- sendL/selectL/offerL are properly about matching two processes across a
-- network, not a single-process fact. See project discussion.
/-- The typing facts the (p-handle) contractum is assembled from: the effect
clause with `x := v` substituted, at the handler's own result indices `τ0 | ē0`
(below the redex's), and the continuation `λ. handle ℰ[#0] with h`, at exactly
the handler's continuation type. -/
lemma TypedN.pHandle_continuation
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (h : Handler) (v : Val) (sig : EffSig)
    (τ : Ty) (ē : List Effect)
    (hP : TypedN F D Θ Γ (.handle (ctx.fill (.raise h.eff (.val v))) h) τ ē)
    (hNotBound : h.eff ∉ ctx.boundHandlers) (hSigF : sig ∈ F) (hSigName : sig.name = h.eff.name) :
    ∃ τ0 ē0, TySub Θ τ0 τ ∧ EffRow.Sub Θ ē0 ē ∧
      TypedN F D Θ (h.contVarTy :: Γ) (substProc 1 v h.effBody) τ0 ē0 ∧
      TypedN F D Θ Γ (.val (.lam (substPNamesTy sig.params h.eff.params sig.retType)
          ((shiftEvalCtx 0 1 ctx).fill (.val (.var 0)) |>.handle (shiftHandler 0 1 h))))
        h.contVarTy [] := by
  obtain ⟨τ0, ē0, qs, sig', hSub, hESub, hSig', hName', hSigPs, hLen, hNodup, hEffTy, hContTy,
    hSubΘ, hEffBody, hRetBody, hM0⟩ :=
    TypedN.inv_handle F D hWFF hWFD Θ Γ
      (ctx.fill (.raise h.eff (.val v))) h τ ē hP
  -- sig (from the reduction) and sig' (from the typing derivation) are both
  -- the signature of h.eff in F, hence equal by uniqueness of effect names.
  have hSigEq : sig' = sig :=
    List.inj_on_of_nodup_map hWFF.1 hSig' hSigF (hName'.trans hSigName.symm)
  rw [hSigEq] at hEffTy hContTy hSigPs
  have hLen' : h.eff.params.length = sig.params.length := by rw [hSigPs]; exact hLen
  rw [← hSigPs] at hEffTy hContTy
  -- Decompose the redex `raise h.eff v` sitting in the hole of ctx.
  obtain ⟨τ1, ē1, hCtxTy, hHole⟩ :=
    TypedN.decompose_fill F D hWFF hWFD Θ Γ ctx h.retVarTy (h.eff :: ē0)
      (.raise h.eff (.val v)) hM0
  obtain ⟨sig_r, hSigR, hNameR, hLenR, hNodupR, hPsΘ, hEffMem, hV, hT2Sub⟩ :=
    TypedN.inv_raise F D hWFF Θ Γ h.eff (.val v) τ1 ē1 hHole
  have hSigREq : sig_r = sig :=
    List.inj_on_of_nodup_map hWFF.1 hSigR hSigF (hNameR.trans hSigName.symm)
  rw [hSigREq] at hV hT2Sub
  -- v : h.effVarTy | ē1  (the raise rule already types v at exactly that type)
  have hV_eff : TypedN F D Θ Γ (.val v) h.effVarTy ē1 := by
    have hPnV := (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ _ _ _ hV).1
    have hPnē1 := (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ _ τ1 ē1 hHole).2
    rw [hEffTy]
    exact TypedN.sub Θ Γ (.val v) _ _ [] ē1 hV (TySub.refl Θ _ hPnV)
      ⟨List.nil_subset _, hPnē1⟩
  -- Substitute v for x (idx 1) in h.effBody, leaving h.contVarTy :: Γ.
  have hStep1 := TypedN.subst_general F D Θ [h.contVarTy] Γ h.effBody v τ0 h.effVarTy
    ē0 ē1 hEffBody hV_eff
  -- Build the continuation `cont` and type it at exactly h.contVarTy.
  set contParamTy := substPNamesTy sig.params h.eff.params sig.retType with hContParamTy
  have hPnCont : pnTy h.contVarTy ⊆ Θ := by
    have hWFsig := hWFF.2 sig hSigF
    have hPnRet1 : pnTy contParamTy ⊆ Θ :=
      (procsub_in_ty sig.params h.eff.params sig.retType hLen' hWFsig.2.2).trans hSubΘ
    have hPnτ0ē0 := TypedN.pn_subset_pctx F D hWFF hWFD Θ (h.retVarTy :: Γ) h.retBody τ0 ē0 hRetBody
    rw [hContTy]; simp only [pnTy]
    exact Finset.union_subset (Finset.union_subset hPnRet1 hPnτ0ē0.1) hPnτ0ē0.2
  have hVar0 : TypedN F D Θ (contParamTy :: Γ) (.val (.var 0)) contParamTy [] :=
    TypedN.var Θ (contParamTy :: Γ) 0 contParamTy rfl
      ((procsub_in_ty sig.params h.eff.params sig.retType hLen'
        (hWFF.2 sig hSigF).2.2).trans hSubΘ)
  have hVar0' : TypedN F D Θ (contParamTy :: Γ) (.val (.var 0)) τ1 ē1 :=
    TypedN.sub Θ (contParamTy :: Γ) (.val (.var 0)) contParamTy τ1 [] ē1 hVar0 hT2Sub
      ⟨List.nil_subset _, (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ _ τ1 ē1 hHole).2⟩
  have hCtxTy' := TypedEC.weaken F D Θ Γ [contParamTy] ctx τ1 h.retVarTy ē1
    (h.eff :: ē0) hCtxTy
  have hHole' : TypedN F D Θ (contParamTy :: Γ)
      (((shiftEvalCtx 0 1 ctx)).fill (.val (.var 0))) h.retVarTy (h.eff :: ē0) :=
    TypedEC.fill_typed F D hWFF hWFD Θ (contParamTy :: Γ) (shiftEvalCtx 0 1 ctx) τ1 h.retVarTy
      ē1 (h.eff :: ē0) (by simpa using hCtxTy') (.val (.var 0)) hVar0'
  have hBodyCont : TypedN F D Θ (contParamTy :: Γ)
      ((shiftEvalCtx 0 1 ctx).fill (.val (.var 0)) |>.handle (shiftHandler 0 1 h)) τ0 ē0 := by
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
        Handler.effBody, Handler.retBody] at hEffTy hContTy hSubΘ hEffBody hRetBody hHole'
      refine TypedN.handle Θ (contParamTy :: Γ) sig.params
        ((shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
        (.mk eff tx tk (shiftProc 2 1 body_eff) tr (shiftProc 1 1 body_ret)) τ0 ē0 sig
        hSigF hSigName rfl hLen' hNodup hEffTy hContTy hSubΘ ?_ ?_ hHole'
      · simpa using TypedN.weaken_general F D Θ Γ [contParamTy] [tk, tx] body_eff τ0 ē0
          (by simpa using hEffBody)
      · simpa using TypedN.weaken_general F D Θ Γ [contParamTy] [tr] body_ret τ0 ē0
          (by simpa using hRetBody)
  have hCont : TypedN F D Θ Γ (.val (.lam contParamTy
      ((shiftEvalCtx 0 1 ctx).fill (.val (.var 0)) |>.handle (shiftHandler 0 1 h))))
      h.contVarTy [] := by
    rw [hContTy] at hPnCont ⊢
    exact TypedN.abs Θ Γ contParamTy τ0 ē0 _ hBodyCont hPnCont
  exact ⟨τ0, ē0, hSub, hESub, by simpa using hStep1, hCont⟩

/-- Subject reduction for `.silent` `ProcRed`: a well-typed single process
that takes a pure (silent) reduction step keeps the same type and effect row. -/
theorem ProcRed.preservation
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (P P' : Proc) (τ : Ty) (ē : List Effect)
    (hP : TypedN F D Θ Γ P τ ē)
    (hRed : ProcRed F D P .silent P') :
    TypedN F D Θ Γ P' τ ē := by
  cases hRed with
  | pApp ty body v =>
      obtain ⟨t, hLam, hV⟩ := TypedN.inv_app_val F D hWFF hWFD Θ Γ (.lam ty body) (.val v) τ ē hP
      obtain ⟨ē0, τ0, hArrowSub, hBody⟩ := TypedN.inv_lam F D Θ Γ ty body (.arrow t ē τ) ē hLam
      obtain ⟨t2, e2, t2', hEqArrow, hDomSub, hCoSub, hEffSub⟩ :=
        TySub.inv_arrow_left hArrowSub
      simp only [Ty.arrow.injEq] at hEqArrow
      obtain ⟨rfl, rfl, rfl⟩ := hEqArrow
      have hV_ty : TypedN F D Θ Γ (.val v) ty ē :=
        TypedN.sub Θ Γ (.val v) t ty ē ē hV hDomSub
          ⟨List.Subset.refl _, (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ _ _ _ hP).2⟩
      have hV_free : TypedN F D Θ Γ (.val v) ty [] := TypedN.val_effectFree F D Θ Γ v ty ē hV_ty
      have hSubst := TypedN.subst F D Θ Γ body v τ0 ty ē0 hBody hV_free
      exact TypedN.sub Θ Γ (substProc 0 v body) τ0 τ ē0 ē hSubst hCoSub hEffSub
  | pIfTrue _ =>
      rename_i pElse
      exact (TypedN.inv_ite F D Θ Γ (.val (.const (.bool true))) P' pElse τ ē hP).2.1
  | pIfFalse _ =>
      rename_i pThen
      exact (TypedN.inv_ite F D Θ Γ (.val (.const (.bool false))) pThen P' τ ē hP).2.2
  | muBot t =>
      have hGen : ∀ {Γ' : TyCtx} {M : Proc} {τ' : Ty} {ē' : List Effect},
          TypedN F D Θ Γ' M τ' ē' → M = .mu t (.val .bot) → TypedN F D Θ Γ' (.val .bot) τ' ē' := by
        intro Γ' M τ' ē' hM
        induction hM with
        | mu Γ₀ _ τ₀ ē₀ _ _ _ _ hB _ =>
            intro hEq; cases hEq
            have hPn := (TypedN.pn_subset_pctx F D hWFF hWFD _ _ _ _ _ hB).2
            exact TypedN.sub Θ Γ₀ (.val .bot) .bot τ₀ [] ē₀ (TypedN.bot Θ Γ₀)
              (TypedN.inv_bot F D _ _ τ₀ ē₀ hB) ⟨List.nil_subset _, hPn⟩
        | sub _ _ _ _ _ _ _ hS hE ih =>
            intro hEq; exact TypedN.sub _ _ _ _ _ _ _ (ih hEq) hS hE
        | _ => intro hEq; cases hEq
      exact hGen hP rfl
  | pBot =>
      rcases TypedN.inv_app F D hWFF hWFD Θ Γ (.val .bot) (.val .bot) τ ē hP with
        ⟨t, hFun, -⟩ | ⟨rfl, -, -⟩
      · cases TySub.bot_left (TypedN.inv_bot F D Θ Γ _ ē hFun) rfl
      · have hPnEff := (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ _ _ _ hP).2
        exact TypedN.sub Θ Γ (.val .bot) .bot .bot [] ē (TypedN.bot Θ Γ) TySub.bot
          ⟨List.nil_subset _, hPnEff⟩
  | pFix tf ty body v =>
      obtain ⟨t, hFix, hV⟩ :=
        TypedN.inv_app_val F D hWFF hWFD Θ Γ (.fix tf ty body) (.val v) τ ē hP
      obtain ⟨ē0, τ0, rfl, hArrowSub, hBody⟩ :=
        TypedN.inv_fix F D Θ Γ tf ty body (.arrow t ē τ) ē hFix
      obtain ⟨t2, e2, t2', hEqArrow, hDomSub, hCoSub, hEffSub⟩ :=
        TySub.inv_arrow_left hArrowSub
      simp only [Ty.arrow.injEq] at hEqArrow
      obtain ⟨rfl, rfl, rfl⟩ := hEqArrow
      have hPnSelf := (TySub.pn_both Θ hArrowSub).1
      have hSelfFix : TypedN F D Θ Γ (.val (.fix (.arrow ty ē0 τ0) ty body)) (.arrow ty ē0 τ0) [] :=
        TypedN.fix Θ Γ ty τ0 ē0 body hBody hPnSelf
      have hStep1 := TypedN.subst_general F D Θ [ty] Γ body (.fix (.arrow ty ē0 τ0) ty body)
        τ0 (.arrow ty ē0 τ0) ē0 [] hBody hSelfFix
      have hV_ty : TypedN F D Θ Γ (.val v) ty ē :=
        TypedN.sub Θ Γ (.val v) t ty ē ē hV hDomSub
          ⟨List.Subset.refl _, (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ _ _ _ hP).2⟩
      have hV_free : TypedN F D Θ Γ (.val v) ty [] := TypedN.val_effectFree F D Θ Γ v ty ē hV_ty
      have hStep2 :=
        TypedN.subst F D Θ Γ (substProc 1 (.fix (.arrow ty ē0 τ0) ty body) body) v τ0 ty ē0
          hStep1 hV_free
      exact TypedN.sub Θ Γ (substProc 0 v (substProc 1 (.fix (.arrow ty ē0 τ0) ty body) body))
        τ0 τ ē0 ē hStep2 hCoSub hEffSub
  | pDef f ps qs ty' ē' body hDef hLen =>
      obtain ⟨qs'', τ'', ē'', body'', hDef'', hLen'', hNodup'', hInΘ'', hSub, hESub⟩ :=
        TypedN.inv_call F D hWFD Θ Γ f ps τ ē hP
      have hEqRec : (⟨f, qs, ty', ē', body⟩ : ProcDef) = ⟨f, qs'', τ'', ē'', body''⟩ :=
        List.inj_on_of_nodup_map hWFD.1 hDef hDef'' rfl
      simp only [ProcDef.mk.injEq] at hEqRec
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hEqRec
      have hWF := hWFD.2 _ hDef
      have hWFbody : TypedN F D qs.toFinset [] body ty' ē' := hWF.2.1
      have hQsNodup : qs.Nodup := hWF.1
      have h1 := TypedN.substPNames F D hWFF hWFD qs.toFinset [] body ty' ē' qs ps hLen
        hNodup'' (Finset.Subset.refl _) hWFbody
      simp only [List.map_nil] at h1
      have hSubQsPs : qs.toFinset.image (substPName qs ps) ⊆ ps.toFinset := by
        intro x hx
        simp only [Finset.mem_image, List.mem_toFinset] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        exact List.mem_toFinset.mpr (substPName_mem_of_mem_qs qs ps hLen hq)
      have hPsSubΘ : ps.toFinset ⊆ Θ := fun x hx => hInΘ'' x (List.mem_toFinset.mp hx)
      have h2 := TypedN.mono_pctx F D _ Θ [] _ _ _ h1 (hSubQsPs.trans hPsSubΘ)
      have hShiftFree := TypedN.shift_eq h2 0 Γ.length (by simp)
      have h3 := TypedN.weaken_general F D Θ [] Γ [] (substPNamesProc qs ps body)
        (substPNamesTy qs ps ty') (substPNamesEffRow qs ps ē') h2
      simp only [List.nil_append, List.append_nil, List.length_nil] at h3
      rw [hShiftFree] at h3
      exact TypedN.sub (F := F) (D := D) _ _ _ _ _ _ _ h3 hSub hESub
  | pHandle ctx h v sig hNotBound hSigF hSigName =>
      obtain ⟨τ0, ē0, hSub, hESub, hStep1, hCont⟩ :=
        TypedN.pHandle_continuation F D hWFF hWFD Θ Γ ctx h v sig τ ē hP hNotBound hSigF hSigName
      have hStep2 := TypedN.subst F D Θ Γ (substProc 1 v h.effBody) _ τ0 h.contVarTy ē0
        hStep1 hCont
      exact TypedN.sub Θ Γ _ τ0 τ ē0 ē hStep2 hSub hESub
  | pReturn h v =>
      obtain ⟨τ0, ē0, qs, sig, hSub, hESub, hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy,
        hSubΘ, hEffBody, hRetBody, hV0⟩ := TypedN.inv_handle F D hWFF hWFD Θ Γ (.val v) h τ ē hP
      have hV_free : TypedN F D Θ Γ (.val v) h.retVarTy [] :=
        TypedN.val_effectFree F D Θ Γ v h.retVarTy (h.eff :: ē0) hV0
      have hSubst := TypedN.subst F D Θ Γ h.retBody v τ0 h.retVarTy ē0 hRetBody hV_free
      exact TypedN.sub Θ Γ (substProc 0 v h.retBody) τ0 τ ē0 ē hSubst hSub hESub

-- ─── Single-process preservation (silent steps only) ──────────────────────────
/-- Subject reduction for `.silent` `ProcStep` (a `ProcRed.preservation` step
taken inside an evaluation context): follows by typing the context separately
via `TypedN.decompose_fill`/`TypedEC.fill_typed` and reassembling. -/
theorem ProcStep.preservation
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (N N' : Proc) (τ : Ty) (ē : List Effect)
    (hN : TypedN F D Θ Γ N τ ē)
    (hStep : ProcStep F D N .silent N') :
    TypedN F D Θ Γ N' τ ē := by
  cases hStep with
  | step P P' ctx =>
      rename_i hRed
      obtain ⟨τ', ē', hCtx, hP⟩ := TypedN.decompose_fill F D hWFF hWFD Θ Γ ctx τ ē P hN
      exact TypedEC.fill_typed F D hWFF hWFD Θ Γ ctx τ' τ ē' ē hCtx P'
        (ProcRed.preservation F D hWFF hWFD Θ Γ P P' τ' ē' hP hRed)

-- ─── Structural properties of pnVal / pnProc / pnHandler / pnBranches ────────
--
-- Unlike the Choreo-side `pnVal`, whose `.var i` case looks up `Γ[i]?` and
-- collects that type's process names, the network-side `pnVal` maps `.var _` to
-- `∅`: a network term never mentions a participant through a variable, only
-- through `send`/`recv`/`select`/`offer`/`call`/`raise` and its type
-- annotations. The context is therefore never consulted, and `pn*` is invariant
-- under any change of context — and hence under de Bruijn shifting, which only
-- renumbers variables.

/-- Inversion for `μk:t. P` (branch `handler-muoffer`), through `sub` wrappers. -/
lemma TypedN.inv_mu (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {P : Proc} {τ : Ty} {ē : List Effect}
    (hM : TypedN F D Θ Γ (.mu t P) τ ē) :
    ∃ ē0 τ0, t = .arrow .bot ē0 τ0 ∧ pnTy t ⊆ Θ ∧ TySub Θ τ0 τ ∧ EffRow.Sub Θ ē0 ē ∧
      MuBody P ∧ TypedN F D Θ (t :: .bot :: Γ) P τ0 ē0 := by
  generalize hS : Proc.mu t P = S at hM
  induction hM with
  | mu Γ₀ τk τ₀ ē₀ P₀ hk hpn hB hP _ =>
      simp only [Proc.mu.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      have hPn := TypedN.pn_subset_pctx F D hWFF hWFD _ _ _ _ _ hP
      exact ⟨ē₀, τ₀, hk, hpn, TySub.refl Θ _ hPn.1, ⟨List.Subset.refl _, hPn.2⟩, hB, hP⟩
  | sub _ _ _ _ _ _ _ hT hE ih =>
      obtain ⟨ē0, τ0, hk, hpn, hτ, hē, hB, hP⟩ := ih hS
      exact ⟨ē0, τ0, hk, hpn, TySub.trans _ _ _ hτ hT, ⟨hē.1.trans hE.1, hE.2⟩, hB, hP⟩
  | _ => cases hS

/-- Unrolling a `μ` keeps its type: a term `B` typed like the body, with `x := ⊥` and
`k := λ_:⊥. μk:t. P`.  `B = P` is the `muUnfold` prophecy rule; `B` a branch of the offer
is the `muOffer` step. -/
lemma mu_unfold_body_typed (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {P B : Proc} {τ : Ty} {ē : List Effect}
    (hM : TypedN F D Θ Γ (.mu t P) τ ē)
    (hPB : ∀ τ0 ē0, TypedN F D Θ (t :: .bot :: Γ) P τ0 ē0 →
      TypedN F D Θ (t :: .bot :: Γ) B τ0 ē0) :
    TypedN F D Θ Γ
      (substProc 0 (.lam .bot (shiftProc 0 1 (.mu t P))) (substProc 1 .bot B)) τ ē := by
  obtain ⟨ē0, τ0, rfl, hpn, hτ, hē, hMB, hP⟩ := TypedN.inv_mu F D hWFF hWFD hM
  have hMu : TypedN F D Θ Γ (.mu (.arrow .bot ē0 τ0) P) τ0 ē0 :=
    .mu Θ Γ _ τ0 ē0 P rfl hpn hMB hP
  have hW := TypedN.weaken_general F D Θ Γ [.bot] [] _ _ _ (by simpa using hMu)
  simp only [List.nil_append, List.length_nil, List.length_singleton,
    List.singleton_append] at hW
  have hK : TypedN F D Θ Γ (.val (.lam .bot (shiftProc 0 1 (.mu (.arrow .bot ē0 τ0) P))))
      (.arrow .bot ē0 τ0) [] := .abs Θ Γ .bot τ0 ē0 _ hW hpn
  have h1 := TypedN.subst_general F D Θ [.arrow .bot ē0 τ0] Γ B .bot τ0 .bot ē0 []
    (by simpa using hPB τ0 ē0 hP) (.bot Θ Γ)
  have h2 := TypedN.subst_general F D Θ [] Γ _ _ τ0 _ ē0 [] (by simpa using h1) hK
  exact .sub _ _ _ _ _ _ _ (by simpa using h2) hτ hē

lemma mu_unfold_typed (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {P : Proc} {τ : Ty} {ē : List Effect}
    (hM : TypedN F D Θ Γ (.mu t P) τ ē) :
    TypedN F D Θ Γ
      (substProc 0 (.lam .bot (shiftProc 0 1 (.mu t P))) (substProc 1 .bot P)) τ ē :=
  mu_unfold_body_typed F D hWFF hWFD hM (fun _ _ h => h)

/-- The `muOffer` step keeps the type (the chosen branch, unrolled). -/
lemma muOffer_typed (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {q : PName} {brs : List (BrLabel × Proc)}
    {l : BrLabel} {B : Proc} {τ : Ty} {ē : List Effect}
    (hM : TypedN F D Θ Γ (.mu t (.offer q brs)) τ ē) (hmem : (l, B) ∈ brs) :
    TypedN F D Θ Γ
      (substProc 0 (.lam .bot (shiftProc 0 1 (.mu t (.offer q brs)))) (substProc 1 .bot B)) τ ē :=
  mu_unfold_body_typed F D hWFF hWFD hM
    (fun τ0 ē0 h => (TypedN.inv_offer F D Θ _ q brs τ0 ē0 h).2.2 l B hmem)

end Choreff.Network
