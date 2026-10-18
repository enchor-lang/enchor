import Choreff.Choreo.Typing.PNames

/-!
# Weakening

Weakening of the term context and of the process context.
-/

namespace Choreff.Choreo

lemma TypedC.weaken_general
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ (Γ' ++ Γ) M τ ē) :
    TypedC F D Θ (Γ' ++ Δ ++ Γ) (shiftChoreo Γ'.length Δ.length M) τ ē := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | com Θ _ p q α hp hq =>
    simp only [shiftChoreo, shiftVal]
    exact TypedC.com Θ (Γ' ++ Δ ++ Γ) p q α hp hq
  | sel Θ _ p q l m τ ē hp hq hm ihm =>
    simp only [shiftChoreo]
    exact TypedC.sel Θ (Γ' ++ Δ ++ Γ) p q l (shiftChoreo Γ'.length Δ.length m) τ ē hp hq (ihm Γ' hΓ)
  | var Θ Γ'' x t' hLookup hPn =>
    simp only [shiftChoreo, shiftVal]
    by_cases hLen : x < List.length Γ'
    · simp only [hLen]
      have hLookup' : (Γ' ++ Δ ++ Γ)[x]? = some t' := by
        rw [← hΓ] at hLookup
        rw [List.getElem?_append_left hLen] at hLookup
        rw [List.getElem?_append_left (show x < (Γ' ++ Δ).length from by simp [List.length_append]; omega)]
        rw [List.getElem?_append_left hLen]
        exact hLookup
      exact TypedC.var Θ (Γ' ++ Δ ++ Γ) x t' hLookup' hPn
    · simp only [hLen]
      have hLookup' : (Γ' ++ Δ ++ Γ)[x + Δ.length]? = some t' := by
        rw [← hΓ] at hLookup
        simp only [List.getElem?_append, if_neg hLen] at hLookup
        simp only [List.getElem?_append, List.length_append,
          show ¬ x + Δ.length < Γ'.length + Δ.length from by omega, ↓reduceIte]
        rw [show x + Δ.length - (Γ'.length + Δ.length) = x - Γ'.length from by omega]
        exact hLookup
      exact TypedC.var Θ (Γ' ++ Δ ++ Γ) (x + Δ.length) t' hLookup' hPn
  | const Θ _ c p hp =>
    simp only [shiftChoreo, shiftVal]
    exact TypedC.const Θ (Γ' ++ Δ ++ Γ) c p hp
  | abs Θ Γ'' t1 t2 ps ē body hBody hNodup hPn hTP ihBody =>
    simp only [shiftChoreo, shiftVal]
    subst hΓ
    have hpn := weakening_pn_choreo F D Θ Γ Δ (t1 :: Γ') body
    simp only [List.cons_append, List.length_cons] at hpn
    exact TypedC.abs Θ (Γ' ++ Δ ++ Γ) t1 t2 ps ē (shiftChoreo (Γ'.length + 1) Δ.length body)
      (ihBody (t1 :: Γ') (by simp)) hNodup hPn (hpn ▸ hTP)
  | app Θ Γ'' v m t1 t2 ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    simp only [shiftChoreo]
    exact TypedC.app Θ (Γ' ++ Δ ++ Γ) (shiftVal Γ'.length Δ.length v) (shiftChoreo Γ'.length Δ.length m) t1 t2 ps ē₁ ē (ihm1 Γ' hΓ) hē₁ (ihm2 Γ' hΓ)
  | ite Θ Γ'' m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    simp only [shiftChoreo]
    exact TypedC.ite Θ (Γ' ++ Δ ++ Γ) (shiftChoreo Γ'.length Δ.length m) (shiftChoreo Γ'.length Δ.length m1) (shiftChoreo Γ'.length Δ.length m2) p t ē hp (ihm Γ' hΓ) (ihm1 Γ' hΓ) (ihm2 Γ' hΓ)
  | letIn Θ Γ'' t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
    simp only [shiftChoreo]
    exact TypedC.letIn Θ (Γ' ++ Δ ++ Γ) t1 t2 (shiftChoreo Γ'.length Δ.length m1) (shiftChoreo (Γ'.length + 1) Δ.length m2) ē (ihm1 Γ' hΓ) (ihm2 (t1 :: Γ') (by simp [hΓ]))
  | call Θ Γ'' f ps qs t ē body hDef hLen hNodup hPn =>
    simp only [shiftChoreo]
    exact TypedC.call Θ (Γ' ++ Δ ++ Γ) f ps qs t ē body hDef hLen hNodup hPn
  | handle Θ Γ'' m h t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm hTT ihEff ihRet ihm =>
    obtain ⟨hTkPn, hPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    simp only [shiftChoreo]
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      exact TypedC.handle_qs Θ (Γ' ++ Δ ++ Γ) (shiftChoreo Γ'.length Δ.length m)
        (shiftCHandler Γ'.length Δ.length (.mk _ _ _ _ _ _))
        t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hTkPn hPn
        (ihEff (tk :: tx :: Γ') (by simp [hΓ, CHandler.contVarTy, CHandler.effVarTy]))
        (ihRet (tr :: Γ') (by simp [hΓ, CHandler.retVarTy])) (ihm Γ' hΓ)
        (by subst hΓ; exact TkTight.shift F D Θ hTT)
  | raise Θ Γ'' sig eff v hSig hName hLenPs hNodup hPs hV ihV =>
    simp only [shiftChoreo]
    exact TypedC.raise Θ (Γ' ++ Δ ++ Γ) sig eff (shiftVal Γ'.length Δ.length v)
      hSig hName hLenPs hNodup hPs (by simpa only [shiftChoreo] using ihV Γ' hΓ)
  | sub Θ Γ'' m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
    exact TypedC.sub Θ (Γ' ++ Δ ++ Γ) _ t1 t2 ē1 ē2 (ihInner Γ' hΓ) hTySub hEffSub

lemma TypedC.weaken
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ M τ ē) :
    TypedC F D Θ (Γ' ++ Γ) (shiftChoreo 0 Γ'.length M) τ ē := by
  exact TypedC.weaken_general F D Θ Γ Γ' [] M τ ē (by simp; exact h)

lemma TypedC.weaken_val
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val V) τ ē) :
    TypedC F D Θ (Γ' ++ Γ) (.val (shiftVal 0 Γ'.length V)) τ ē := by
  have hChoreo := TypedC.weaken F D Θ Γ Γ' (.val V) τ ē h
  simp [shiftChoreo] at hChoreo
  exact hChoreo

-- TypedC.shift_eq
-- A term typed under Γ has all free variable indices below |Γ|,
-- so shifting from |Γ| upwards is a no-op.
lemma TypedC.shift_eq
    {F : List CEffSig} {D : List CProcDef}
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {τ : Ty} {ē : List Effect} (n : Nat)
    (h : TypedC F D Θ Γ M τ ē) :
    shiftChoreo Γ.length n M = M := by
  induction h with
  | com Θ Γ p q α _ _ => rfl
  | sel Θ Γ p q l m t ē _ _ _ ih => simp [shiftChoreo, ih]
  | var Θ Γ x t hLookup _ =>
      simp only [shiftChoreo, shiftVal]
      have hx : x < Γ.length := (List.getElem?_eq_some_iff.mp hLookup).1
      simp only [if_pos hx]
  | const Θ Γ c p _ => rfl
  | abs Θ Γ t t' ps ē body _ _ _ _ ihBody =>
      simp only [List.length_cons] at ihBody
      simp [shiftChoreo, shiftVal, ihBody]
  | app Θ Γ v m t t' ps ē₁ ē _ _ _ ih1 ih2 => simp [shiftChoreo] at ih1; simp [shiftChoreo, ih1, ih2]
  | ite Θ Γ m m1 m2 p t ē _ _ _ _ ihM ih1 ih2 => simp [shiftChoreo, ihM, ih1, ih2]
  | letIn Θ Γ t1 t2 m1 m2 ē _ _ ih1 ih2 =>
      simp only [List.length_cons] at ih2
      simp [shiftChoreo, ih1, ih2]
  | call Θ Γ f ps qs t ē body _ _ _ _ => rfl
  | handle Θ Γ m h t ē rs sig _ _ _ _ _ _ _ _ _ _ _ ihEff ihRet ihm =>
      cases h with | mk eff tx tk body_eff tr body_ret =>
        simp only [shiftChoreo, shiftCHandler, CHandler.contVarTy, CHandler.effVarTy,
                   CHandler.effBody, CHandler.retVarTy, CHandler.retBody, List.length_cons] at *
        rw [show List.length Γ + 1 + 1 = List.length Γ + 2 from by omega] at ihEff
        rw [ihm, ihEff, ihRet]
  | raise Θ Γ sig eff v _ _ _ _ _ _ ihV =>
      simp only [shiftChoreo] at ihV
      injection ihV with hv
      simp [shiftChoreo, hv]
  | sub Θ Γ m t t' ē1 ē2 _ _ _ ih => exact ih

-- TypedC.closed_any_ctx
-- A term typeable under the empty term context is typeable under any term context.
lemma TypedC.closed_any_ctx
    {F : List CEffSig} {D : List CProcDef}
    {Θ : PCtx} (Γ : TyCtx) {M : Choreo} {τ : Ty} {ē : List Effect}
    (h : TypedC F D Θ [] M τ ē) :
    TypedC F D Θ Γ M τ ē := by
  have hW := TypedC.weaken F D Θ [] Γ M τ ē h
  -- hW : TypedC F D Θ (Γ ++ []) (shiftChoreo 0 Γ.length M) τ ē,
  -- with Γ ++ [] reduced; need shiftChoreo 0 Γ.length M = M.
  have hFree : shiftChoreo 0 Γ.length M = M := by
    have := TypedC.shift_eq Γ.length h   -- shiftChoreo [].length Γ.length M = M
    simpa using this
  simpa [hFree] using hW

lemma pnTy_nonempty : ∀ t, ∃ p, p ∈ pnTy t := by
  intro t
  induction t with
  | baseat _ p => simp [pnTy]
  | arrow t1 ps ē t2 iht1 =>
    rcases iht1 with ⟨p, hp⟩
    simp [pnTy];
    exact ⟨p, Or.inr (Or.inl hp)⟩

lemma pnChoreo_nonempty
    {F : List CEffSig} {D : List CProcDef} {ē : List Effect}
    {Θ : PCtx}
    {hWFF : WFEffSigs F} {hWFD : WFProcDefs F D}
    {t : Ty} {Γ : TyCtx} {m : Choreo}
    (hm : TypedC F D Θ Γ m t ē) :
  ∃ p, p ∈ pnChoreo Γ m := by
  induction hm with
  | com Θ Γ p q α hp hq => simp [pnChoreo, pnVal]
  | sel Θ Γ p q l m t ē hp hq hm ih => simp [pnChoreo]
  | var Θ Γ x t hLookup hPn => simp [pnChoreo, pnVal, hLookup]; exact pnTy_nonempty t
  | const Θ Γ c p hp => simp [pnChoreo, pnVal]
  | abs Θ Γ t t' ps ē body hBody _ _ _ _ =>
    simp [pnChoreo, pnVal]
    rcases (pnTy_nonempty t) with ⟨p, hp⟩
    exact ⟨p, Or.inl hp⟩
  | app Θ Γ m1 m2 t t' ps ē₁ ē hM1 _ hM2 ihM1 ihM2 =>
    simp [pnChoreo]
    rcases ihM1 with ⟨p, hp⟩
    exact ⟨p, Or.inl hp⟩
  | ite Θ Γ m m1 m2 p t ē hp hM hM1 hM2 ihM ihM1 ihM2 =>
    exact ⟨p, by simp [pnChoreo]⟩
  | letIn Θ Γ t1 t2 m1 m2 ē hM1 hM2 ihM1 ihM2 =>
    simp [pnChoreo]
    rcases ihM1 with ⟨p, hp⟩
    exact ⟨p, Or.inr (Or.inl hp)⟩
  | call Θ Γ f ps qs t ē body hLookup hLen hNodup hSubset =>
    simp [pnChoreo]
    simp [WFProcDefs] at hWFD
    rcases hWFD.2 _ hLookup with ⟨hNotEmpty, _⟩
    have hQsNE : qs ≠ [] := by intro h; simp [h] at hNotEmpty
    have hPsNE : ps ≠ [] := by intro h; simp [h] at hLen; exact hQsNE (List.eq_nil_of_length_eq_zero hLen.symm)
    exact ⟨ps.head hPsNE, List.head_mem hPsNE⟩
  | handle Θ Γ m h t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm hTT ihEff ihRet ihm =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    simp [pnChoreo]
    rcases ihm with ⟨p, hp⟩
    exact ⟨p, Or.inl hp⟩
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    simp only [pnChoreo, pnEff, Finset.mem_union]
    simp [WFEffSigs] at hWFF
    rcases hWFF.2 _ hSig with ⟨_, hArgType, hRetType⟩
    rcases pnTy_nonempty sig.argType with ⟨p, hp⟩
    have hQsNE : sig.params ≠ [] := List.ne_nil_of_mem (List.mem_toFinset.mp (hArgType hp))
    have hPsNE : eff.params ≠ [] := by
      intro h
      rw [h, List.length_nil, List.length_eq_zero_iff] at hLen
      exact hQsNE hLen
    exact ⟨eff.params.head hPsNE, Or.inl (List.mem_toFinset.mpr (List.head_mem hPsNE))⟩
  | sub Θ Γ m t t' ē₁ ē₂ hM hTSub hESub ih => exact ih

lemma pnVal_nonempty
    {F : List CEffSig} {D : List CProcDef}
    {Θ : PCtx}
    {hWFF : WFEffSigs F} {hWFD : WFProcDefs F D}
    {t : Ty} {Γ : TyCtx} {V : Val}
    (hV : TypedC F D Θ Γ (Choreo.val V) t []) :
  ∃ p, p ∈ pnVal Γ V := by
  exact pnChoreo_nonempty (hWFF := hWFF) (hWFD := hWFD) hV

-- TypedC.mono_pctx (Process Context Extension)
-- If Θ ; Γ ⊢ M : τ | ē and Θ ⊆ Θ', then Θ' ; Γ ⊢ M : τ | ē.
lemma TypedC.mono_pctx
    (F : List CEffSig) (D : List CProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ M τ ē) (hSubset : Θ ⊆ Θ') :
    TypedC F D Θ' Γ M τ ē := by
  induction h generalizing Θ' with
  | com Θ Γ p q α hp hq =>
    exact .com (F := F) (D := D) Θ' Γ p q α (hSubset hp) (hSubset hq)
  | sel Θ Γ p q l m t ē hp hq hm ihm =>
    exact .sel (F := F) (D := D) Θ' Γ p q l m t ē (hSubset hp) (hSubset hq) (ihm Θ' hSubset)
  | var Θ Γ x t hLookup hPn =>
    exact .var (F := F) (D := D) Θ' Γ x t hLookup (Finset.Subset.trans hPn hSubset)
  | const Θ Γ c p hp =>
    exact .const (F := F) (D := D) Θ' Γ c p (hSubset hp)
  | abs Θ Γ t t' ps ē body hBody hNodup hPn hTP ihBody =>
    -- Body is typed in Θ; extend to Θ' via the IH for the body.
    exact .abs (F := F) (D := D) Θ' Γ t t' ps ē body (ihBody _ (Finset.Subset.refl _)) hNodup (Finset.Subset.trans hPn hSubset) hTP
  | app Θ Γ m1 m2 t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    exact .app (F := F) (D := D) Θ' Γ m1 m2 t t' ps ē₁ ē (ihm1 Θ' hSubset) hē₁ (ihm2 Θ' hSubset)
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    exact .ite (F := F) (D := D) Θ' Γ m m1 m2 p t ē (hSubset hp) (ihm Θ' hSubset) (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
    exact .letIn (F := F) (D := D) Θ' Γ t1 t2 m1 m2 ē (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
    exact .call (F := F) (D := D) Θ' Γ f ps qs t ē body hDef hLen hNodup (Finset.Subset.trans hPn hSubset)
  | handle Θ Γ m h t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm hTT ihEff ihRet ihm =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    exact .handle_qs (F := F) (D := D) Θ' Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup
      hT1 hTk hIn (Finset.Subset.trans hTkPn hSubset) (ihEff (pnTy h.contVarTy) (Finset.Subset.refl _)) (ihRet (pnTy h.contVarTy) (Finset.Subset.refl _)) (ihm h.eff.params.toFinset (Finset.Subset.refl _)) hTT
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    exact .raise (F := F) (D := D) Θ' Γ sig eff v hSig hName hLen hNodup
      (Finset.Subset.trans hPs hSubset) (ihV Θ' hSubset)
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
    exact .sub _ _ _ _ _ _ _ (ihInner Θ' hSubset) (TySub.mono hSubset hTySub) (EffSet.Sub.mono hSubset hEffSub)

lemma TypedC.narrow_pctx_val
(F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty)
    (hV : TypedC F D Θ Γ (.val V) τ []) :
    TypedC F D (pnTy τ) Γ (.val V) τ [] := by
  generalize h' : (Choreo.val V) = M at hV
  generalize he : [] = ē at hV
  induction hV with
  | com Θ Γ p q α hp hq => exact .com (F := F) (D := D) _ Γ p q α (by simp [pnTy]) (by simp [pnTy])
  | const Θ Γ c p hp => exact .const (F := F) (D := D) _ Γ c p (by simp [pnTy])
  | abs Θ Γ t t' ps ē body hBody hNodup hPnTy hTP ihBody =>
    exact .abs (F := F) (D := D) _ Γ t t' ps ē body hBody hNodup (Finset.Subset.refl _) hTP
  | var Θ Γ x t hLookup hPn => exact .var (F := F) (D := D) _ Γ x t hLookup (Finset.Subset.refl _)
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
    have he1 : [] = ē1 := by
      have : ē1 ⊆ ē2 := hEffSub.2.1
      rw [← he] at this
      exact (List.subset_nil.mp this).symm
    have hm' : TypedC F D (pnTy t2) Γ m t1 [] := by
      have hInner' := ihInner h' he1
      have hInner'' : TypedC F D (pnTy t1) Γ m t1 [] := by rw [he1]; exact hInner'
      exact TypedC.mono_pctx F D _ (pnTy t2) Γ m t1 [] hInner''
        (pn_subset_ty_sub t1 t2 hTySub)
    have hResult : TypedC F D (pnTy t2) Γ m t2 [] :=
      .sub (F := F) (D := D) _ Γ m t1 t2 [] [] hm'
        (TySub.self_ctx hTySub)
        ⟨by simp [pnEffSet], List.Subset.refl _, by simp [EffSetNodup]⟩
    rw [← he]; exact hResult
  | _ => cases h'

-- ─── Inversion lemmas (chase through TypedC.sub wrappers) ────────────────────
--
-- Each lemma inverts a specific term constructor, threading through any number
-- of TypedC.sub layers by inducting on the derivation rather than using cases.
-- The sub case applies TypedC.sub to upgrade inner types/effects to the outer ones.

end Choreff.Choreo
