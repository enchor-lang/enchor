import Choreff.Network.Typing.Inversion

/-!
# Typing through evaluation contexts

`TypedN.decompose_fill`, `TypedEC.fill_typed`, and monotonicity in the process context.
-/

namespace Choreff.Network

-- ─── Effects to contexts ──────────────────────────────────────────────────────
--
-- If Θ ; Γ ⊢ ctx.fill M : τ | ē, then ctx and M can be typed separately, with
-- ctx : τ' ∣ ē' → τ | ē and M : τ' | ē'.
lemma TypedN.decompose_fill
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) :
    ∀ (τ : Ty) (ē : List Effect) (M : Proc),
      TypedN F D Θ Γ (ctx.fill M) τ ē →
      ∃ τ' ē', TypedEC F D Θ Γ ctx τ' τ ē' ē ∧ TypedN F D Θ Γ M τ' ē' := by
  induction ctx with
  | nil =>
      intro τ ē M hM
      simp only [EvalCtx.fill, List.foldl_nil] at hM
      have hPn := TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ M τ ē hM
      exact ⟨τ, ē, TypedEC.empty τ ē hPn.1 hPn.2, hM⟩
  | cons f rest ih =>
      intro τ ē M hM
      simp only [EvalCtx.fill, List.foldl_cons] at hM
      obtain ⟨τ_mid, ē_mid, hRest, hFillM⟩ := ih τ ē (f.fill M) hM
      cases f with
      | raise e =>
          simp only [Frame.fill] at hFillM
          obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffMem, hArg, hRetSub⟩ :=
            TypedN.inv_raise F D hWFF Θ Γ e M τ_mid ē_mid hFillM
          have hPnMid := TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ _ τ_mid ē_mid hFillM
          have hPnτ := TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ _ τ ē hM
          refine ⟨substPNamesTy sig.params e.params sig.argType, [],
            TypedEC.raise rest τ ē sig e hSig hName hLen hNodup hPs ?_, hArg⟩
          exact TypedEC.sub rest τ_mid τ _ τ ē_mid ē [e] ē hRetSub
            (TySub.refl Θ τ hPnτ.1) ⟨fun x hx => by
              simpa using (List.mem_singleton.mp (by simpa using hx)) ▸ hEffMem,
             hPnMid.2⟩
            ⟨List.Subset.refl _, hPnτ.2⟩ hRest
      | appL P2 =>
          simp only [Frame.fill] at hFillM
          rcases TypedN.inv_app F D hWFF hWFD Θ Γ M P2 τ_mid ē_mid hFillM with
            ⟨t, hM', hP2⟩ | ⟨rfl, hM', hP2⟩
          · exact ⟨.arrow t ē_mid τ_mid, ē_mid,
              TypedEC.appL rest P2 t τ_mid τ ē_mid ē hP2 hRest, hM'⟩
          · exact ⟨.bot, ē_mid, TypedEC.appLBot rest P2 τ ē_mid ē hP2 hRest, hM'⟩
      | appR v =>
          simp only [Frame.fill] at hFillM
          rcases TypedN.inv_app F D hWFF hWFD Θ Γ (.val v) M τ_mid ē_mid hFillM with
            ⟨t, hV, hM'⟩ | ⟨rfl, hV, hM'⟩
          · exact ⟨t, ē_mid,
              TypedEC.appR rest v t τ_mid τ ē_mid ē (TypedN.val_effectFree F D Θ Γ v _ _ hV) hRest,
              hM'⟩
          · exact ⟨.bot, ē_mid,
              TypedEC.appRBot rest v τ ē_mid ē (TypedN.val_effectFree F D Θ Γ v _ _ hV) hRest, hM'⟩
      | ite Pt Pe =>
          simp only [Frame.fill] at hFillM
          obtain ⟨hM', hPt, hPe⟩ := TypedN.inv_ite F D Θ Γ M Pt Pe τ_mid ē_mid hFillM
          exact ⟨.base "Bool", ē_mid, TypedEC.ite rest Pt Pe τ_mid τ ē_mid ē hPt hPe hRest, hM'⟩
      | handle h =>
          simp only [Frame.fill] at hFillM
          obtain ⟨τ0, ē0, qs, sig, hSub, hESub, hSig, hName, hSigPs, hLen, hNodup, hEffTy,
            hContTy, hSubΘ, hEffBody, hRetBody, hM'⟩ :=
            TypedN.inv_handle F D hWFF hWFD Θ Γ M h τ_mid ē_mid hFillM
          have hPnOrig := TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ _ τ ē hM
          have hRest' : TypedEC F D Θ Γ rest τ0 τ ē0 ē :=
            TypedEC.sub rest τ_mid τ τ0 τ ē_mid ē ē0 ē hSub (TySub.refl Θ τ hPnOrig.1)
              hESub ⟨List.Subset.refl _, hPnOrig.2⟩ hRest
          have hPnRet := (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ M h.retVarTy (h.eff :: ē0) hM').1
          exact ⟨h.retVarTy, h.eff :: ē0, TypedEC.handle_qs rest h τ0 τ ē0 ē qs sig
            hSig hName hSigPs hLen hNodup hEffTy hContTy hSubΘ hPnRet hEffBody hRetBody hRest',
            hM'⟩

-- ─── Context substitution ─────────────────────────────────────────────────────
--
-- The converse of TypedN.decompose_fill: plugging a well-typed term of the
-- expected hole type/effects into a well-typed context gives a well-typed whole.
lemma TypedEC.fill_typed
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (τ1 τ2 : Ty) (ē1 ē2 : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx τ1 τ2 ē1 ē2) :
    ∀ M : Proc, TypedN F D Θ Γ M τ1 ē1 → TypedN F D Θ Γ (ctx.fill M) τ2 ē2 := by
  induction hCtx with
  | empty τ ē _ _ => intro M hM; simpa [EvalCtx.fill] using hM
  | appL rest P2 τ2' τ3 τresult ē ēresult hP2 hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      exact ihRest (.app M P2) (TypedN.app Θ Γ M P2 τ2' τ3 ē hM hP2)
  | appR rest v τ2' τ3 τresult ē ēresult hV hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      have hPnV := (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ (.val v) _ _ hV).1
      have hPnM := (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ M _ _ hM).2
      exact ihRest (.app (.val v) M) (TypedN.app Θ Γ (.val v) M τ2' τ3 ē
        (TypedN.sub Θ Γ (.val v) _ _ [] ē hV (TySub.refl Θ _ hPnV) ⟨List.nil_subset _, hPnM⟩) hM)
  | appLBot rest P2 τresult ē ēresult hP2 hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      exact ihRest (.app M P2) (TypedN.appBot Θ Γ M P2 ē hM hP2)
  | appRBot rest v τresult ē ēresult hV hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      have hPnM := (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ M _ _ hM).2
      exact ihRest (.app (.val v) M) (TypedN.appBot Θ Γ (.val v) M ē
        (TypedN.sub Θ Γ (.val v) _ _ [] ē hV TySub.bot ⟨List.nil_subset _, hPnM⟩) hM)
  | ite rest Pt Pe τ2' τresult ē ēresult hPt hPe hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      exact ihRest (.ite M Pt Pe) (TypedN.ite Θ Γ M Pt Pe τ2' ē hM hPt hPe)
  | handle rest h τ2' τresult ē ēresult sig hSig hName hLen hNodup hEffTy hContTy hSub _ hEffBody hRetBody hRestT ihRest =>
      generalize hSigPs : sig.params = qs at hLen hEffTy hContTy
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      exact ihRest (.handle M h) (TypedN.handle_qs Θ Γ qs M h τ2' ē sig hSig hName hSigPs hLen
        hNodup hEffTy hContTy hEffBody hRetBody hM)
  | raise rest τresult ēresult sig eff hSig hName hLen hNodup hPs hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      exact ihRest (.raise eff M) (TypedN.raise Θ Γ sig eff M hSig hName hLen hNodup hPs hM)
  | sub ctx' τ1' τ2' τ1'' τ2'' ē1' ē2' ē1'' ē2'' hTySub1 hTySub2 hEffSub1 hEffSub2 hInner ihInner =>
      intro M hM
      exact TypedN.sub Θ Γ (ctx'.fill M) τ2' τ2'' ē2' ē2''
        (ihInner M (TypedN.sub Θ Γ M τ1'' τ1' ē1'' ē1' hM hTySub1 hEffSub1)) hTySub2 hEffSub2

lemma substPNamesBrs_mem (qs ps : List PName) (l : BrLabel) (P : Proc)
    (brs : List (BrLabel × Proc)) :
    (l, P) ∈ substPNamesBrs qs ps brs ↔ ∃ P', (l, P') ∈ brs ∧ P = substPNamesProc qs ps P' := by
  induction brs with
  | nil => simp [substPNamesBrs]
  | cons hd rest ih =>
      obtain ⟨l', P'⟩ := hd
      simp only [substPNamesBrs, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨P'', hmem, rfl⟩)
        · exact ⟨P', Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨P'', Or.inr hmem, rfl⟩
      · rintro ⟨P'', (⟨rfl, rfl⟩ | hmem), rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨P'', hmem, rfl⟩

-- ─── Θ-monotonicity ────────────────────────────────────────────────────────
-- If typed under Θ and Θ ⊆ Θ', also typed under Θ' (Choreo analogue:
-- TypedN.mono_pctx). Needed to widen a procedure body's own declared-parameter
-- context (qs.toFinset) up to an arbitrary call-site's Θ.
theorem EffSet.Sub.mono {Θ Θ' : PCtx} (hSub : Θ ⊆ Θ') {e1 e2 : List Effect}
    (h : EffSet.Sub Θ e1 e2) : EffSet.Sub Θ' e1 e2 :=
  ⟨h.1, h.2.trans hSub⟩

theorem TySub.mono {Θ Θ' : PCtx} (hSub : Θ ⊆ Θ') {t1 t2 : Ty} (h : TySub Θ t1 t2) :
    TySub Θ' t1 t2 := by
  induction h with
  | base α => exact TySub.base α
  | bot => exact TySub.bot
  | arrow t2 t1 t1' t2' e1 e2 hCont hCo hEffSub ihCont ihCo =>
      exact TySub.arrow _ _ _ _ _ _ ihCont ihCo (EffSet.Sub.mono hSub hEffSub)
  | trans t1 t2 t3 h12 h23 ih12 ih23 => exact TySub.trans _ _ _ ih12 ih23

lemma TypedN.mono_pctx
    (F : List EffSig) (D : List ProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (P : Proc) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ Γ P τ ē) (hSub : Θ ⊆ Θ') :
    TypedN F D Θ' Γ P τ ē := by
  induction h generalizing Θ' with
  | bot Γ => exact TypedN.bot _ _
  | var Γ x t hLookup hPn => exact TypedN.var _ _ x t hLookup (hPn.trans hSub)
  | const Γ c => exact TypedN.const _ _ c
  | send Γ p τ hp hPn => exact TypedN.send _ _ p τ (hSub hp) (hPn.trans hSub)
  | recv Γ p τ hp hPn => exact TypedN.recv _ _ p τ (hSub hp) (hPn.trans hSub)
  | abs Γ τ τ' ē body hBody hPn ihBody =>
      exact TypedN.abs _ _ _ _ _ _ (ihBody Θ' hSub) (hPn.trans hSub)
  | app Γ P1 P2 τ τ' ē hP1 hP2 ih1 ih2 =>
      exact TypedN.app _ _ _ _ _ _ _ (ih1 Θ' hSub) (ih2 Θ' hSub)
  | appBot Γ P1 P2 ē hP1 hP2 ih1 ih2 =>
      exact TypedN.appBot _ _ _ _ _ (ih1 Θ' hSub) (ih2 Θ' hSub)
  | ite Γ P0 P1 P2 τ ē hP0 hP1 hP2 ih0 ih1 ih2 =>
      exact TypedN.ite _ _ _ _ _ _ _ (ih0 Θ' hSub) (ih1 Θ' hSub) (ih2 Θ' hSub)
  | choose Γ p l P0 τ ē hp hP0 ih => exact TypedN.choose _ _ p l _ _ _ (hSub hp) (ih Θ' hSub)
  | offer Γ p branches τ ē hp hNe hBrs ihBrs =>
      exact TypedN.offer _ _ p branches _ _ (hSub hp) hNe (fun l P0 hmem => ihBrs l P0 hmem Θ' hSub)
  | mu Γ τk τ ē P hk hPn hB hP ihP =>
      exact TypedN.mu _ _ _ _ _ _ hk (hPn.trans hSub) hB (ihP Θ' hSub)
  | fix Γ τ τ' ē body hBody hPn ihBody =>
      exact TypedN.fix _ _ _ _ _ _ (ihBody Θ' hSub) (hPn.trans hSub)
  | call Γ f ps qs τ ē body hDef hLen hNodup hInΘ =>
      exact TypedN.call _ _ f ps qs τ ē body hDef hLen hNodup (fun p hp => hSub (hInΘ p hp))
  | handle Γ P0 h τ ē sig hSig hName hLen hNodup hEffTy hContTy hEffBody hRetBody hP0 ihEffBody ihRetBody ihP0 =>
      generalize hSigPs : sig.params = qs at hLen hEffTy hContTy
      exact TypedN.handle_qs _ _ qs P0 h τ ē sig hSig hName hSigPs hLen hNodup hEffTy hContTy
        (ihEffBody Θ' hSub) (ihRetBody Θ' hSub) (ihP0 Θ' hSub)
  | raise Γ sig eff v hSig hName hLen hNodup hPsΘ hv ihv =>
      exact TypedN.raise _ _ sig eff v hSig hName hLen hNodup (hPsΘ.trans hSub)
        (ihv Θ' hSub)
  | sub Γ P0 τ1 τ2 ē1 ē2 hInner hTySub hEffSub ih =>
      exact TypedN.sub _ _ _ _ _ _ _ (ih Θ' hSub) (TySub.mono hSub hTySub) (EffSet.Sub.mono hSub hEffSub)

end Choreff.Network
