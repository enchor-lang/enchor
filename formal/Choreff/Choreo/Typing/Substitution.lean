import Choreff.Choreo.Typing.Inversion

/-!
# Substitution

Substituting a value for a term variable preserves typing (`TypedC.subst`) and process names.
-/

namespace Choreff.Choreo

mutual

lemma varSub_pn_choreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ₁ Γ : TyCtx) (M : Choreo) (V : Val) (τ : Ty)
    (hV : TypedC F D Θ Γ (.val V) τ []) :
    pnChoreo (Γ₁ ++ Γ) (substChoreo Γ₁.length V M) ⊆ pnChoreo (Γ₁ ++ τ :: Γ) M := by
  cases M with
  | val V' =>
    have hPnV' := varSub_pn_choreo_val F D hWFF hWFD Θ Γ₁ Γ V' V τ hV
    simp [pnChoreo, substChoreo, hPnV']
  | app v m =>
    simp [substChoreo, pnChoreo]
    have hPnM1 := varSub_pn_choreo_val F D hWFF hWFD Θ Γ₁ Γ v V τ hV
    have hPnM2 := varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m V τ hV
    exact Finset.union_subset
      (Finset.Subset.trans hPnM1 Finset.subset_union_left)
      (Finset.Subset.trans hPnM2 Finset.subset_union_right)
  | letIn t m1 m2 =>
    simp [substChoreo, pnChoreo]
    have hPnM1 := varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m1 V τ hV
    have hPnM2 := varSub_pn_choreo F D hWFF hWFD Θ (t :: Γ₁) Γ m2 V τ hV
    exact Finset.union_subset Finset.subset_union_left
      (Finset.union_subset
        (Finset.Subset.trans hPnM1 (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right))
        (Finset.Subset.trans hPnM2 (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)))
  | ite p m m1 m2 =>
    simp [substChoreo, pnChoreo]
    have hPnM := varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m V τ hV
    have hPnM1 := varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m1 V τ hV
    have hPnM2 := varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m2 V τ hV
    -- goal after simp: insert p (pn(subst m) ∪ (pn(subst m1) ∪ pn(subst m2)))
    --                ⊆ insert p (pn m ∪ (pn m1 ∪ pn m2))
    exact Finset.insert_subset_insert p
      (Finset.union_subset
        (Finset.Subset.trans hPnM Finset.subset_union_left)
        (Finset.union_subset
          (Finset.Subset.trans hPnM1 (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right))
          (Finset.Subset.trans hPnM2 (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right))))
  | select p q l m =>
    simp [substChoreo, pnChoreo]
    have hPnM := varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m V τ hV
    exact Finset.insert_subset_insert p (Finset.insert_subset_insert q hPnM)
  | handle m h =>
    simp [substChoreo, pnChoreo]
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      simp [pnCHandler, substCHandler]
      have hPnM := varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m V τ hV
      have hPnEff := varSub_pn_choreo F D hWFF hWFD Θ (tk :: tx :: Γ₁) Γ body_eff V τ hV
      have hPnRet := varSub_pn_choreo F D hWFF hWFD Θ (tr :: Γ₁) Γ body_ret V τ hV
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | (hx | (hx | (hx | (hx | (hx | hx))))))
      · exact Or.inl (hPnM hx)
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPnEff hx)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hPnRet hx))))))
  | raise eff v =>
    have hPnV := varSub_pn_choreo_val F D hWFF hWFD Θ Γ₁ Γ v V τ hV
    simp only [substChoreo, pnChoreo]
    exact Finset.union_subset Finset.subset_union_left
      (Finset.Subset.trans hPnV Finset.subset_union_right)
  | call f ps => simp [substChoreo, pnChoreo]

lemma varSub_pn_choreo_val
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ₁ Γ : TyCtx) (V v : Val) (τ : Ty)
    (hv : TypedC F D Θ Γ (.val v) τ []) :
    pnVal (Γ₁ ++ Γ) (substVal Γ₁.length v V) ⊆ pnVal (Γ₁ ++ τ :: Γ) V := by
  cases V with
  | const c p => simp [substVal, pnVal]
  | com p q => simp [substVal, pnVal]
  | lam t m =>
    simp [substVal, pnVal]
    have hPnM := varSub_pn_choreo F D hWFF hWFD Θ (t :: Γ₁) Γ m v τ hv
    exact Finset.union_subset Finset.subset_union_left
      (Finset.Subset.trans hPnM Finset.subset_union_right)
  | var x =>
    simp [substVal, pnVal]
    by_cases hVarSub : x = Γ₁.length
    · simp [hVarSub]
      have hShift := weakening_pn_val F D Θ Γ Γ₁ [] v
      simp at hShift
      rw [←hShift]
      exact (pn_subset_val F D hWFF hWFD _ _ _ _ _ hv)
    · simp [hVarSub]
      by_cases hVar : x < Γ₁.length
      · simp [hVar, pnVal, List.getElem?_append_left]
      · simp [hVar, pnVal]
        have hxLt : Γ₁.length < x := by omega
        have hKey : (Γ₁ ++ Γ)[x - 1]? = (Γ₁ ++ τ :: Γ)[x]? := by
          rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x - 1)]
          rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x)]
          rw [show x - Γ₁.length = (x - Γ₁.length - 1) + 1 from by omega]
          rw [List.getElem?_cons_succ]
          congr 1; omega
        rw [hKey]

end

-- pn-tight: the converse of `varSub_pn_choreo`.  Substituting a value that mentions
-- (at least) the participants of its type does not lose any participant.
mutual

lemma varSub_pn_choreo_sup (Γ : TyCtx) (V : Val) (τ : Ty)
    (hT : pnTy τ ⊆ pnVal Γ V) :
    ∀ (Γ₁ : TyCtx) (M : Choreo),
    pnChoreo (Γ₁ ++ τ :: Γ) M ⊆ pnChoreo (Γ₁ ++ Γ) (substChoreo Γ₁.length V M)
  | Γ₁, .val v => by
      simpa only [pnChoreo, substChoreo] using varSub_pn_val_sup Γ V τ hT Γ₁ v
  | Γ₁, .app v m => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (varSub_pn_val_sup Γ V τ hT Γ₁ v)
        (varSub_pn_choreo_sup Γ V τ hT Γ₁ m)
  | Γ₁, .letIn t m1 m2 => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
        (varSub_pn_choreo_sup Γ V τ hT Γ₁ m1))
        (varSub_pn_choreo_sup Γ V τ hT (t :: Γ₁) m2)
  | Γ₁, .ite p m m1 m2 => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.Subset.refl _) (varSub_pn_choreo_sup Γ V τ hT Γ₁ m))
        (varSub_pn_choreo_sup Γ V τ hT Γ₁ m1)) (varSub_pn_choreo_sup Γ V τ hT Γ₁ m2)
  | Γ₁, .select p q l m => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (Finset.Subset.refl _)
        (varSub_pn_choreo_sup Γ V τ hT Γ₁ m)
  | Γ₁, .handle m h => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (varSub_pn_choreo_sup Γ V τ hT Γ₁ m)
        (varSub_pn_handler_sup Γ V τ hT Γ₁ h)
  | Γ₁, .raise e v => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (Finset.Subset.refl _) (varSub_pn_val_sup Γ V τ hT Γ₁ v)
  | Γ₁, .call f ps => by simp [pnChoreo, substChoreo]

lemma varSub_pn_val_sup (Γ : TyCtx) (V : Val) (τ : Ty)
    (hT : pnTy τ ⊆ pnVal Γ V) :
    ∀ (Γ₁ : TyCtx) (v : Val),
    pnVal (Γ₁ ++ τ :: Γ) v ⊆ pnVal (Γ₁ ++ Γ) (substVal Γ₁.length V v)
  | Γ₁, .const c p => by simp [substVal, pnVal]
  | Γ₁, .com p q => by simp [substVal, pnVal]
  | Γ₁, .lam t m => by
      simp only [pnVal, substVal]
      exact Finset.union_subset_union (Finset.Subset.refl _)
        (varSub_pn_choreo_sup Γ V τ hT (t :: Γ₁) m)
  | Γ₁, .var x => by
      simp only [substVal]
      by_cases hVarSub : x = Γ₁.length
      · subst hVarSub
        have hShift := weakening_pn_val [] [] ∅ Γ Γ₁ [] V
        simp only [List.nil_append, List.length_nil] at hShift
        simp only [beq_self_eq_true, ↓reduceIte, pnVal, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, ← hShift]
        exact hT
      · have hne : (x == Γ₁.length) = false := beq_false_of_ne hVarSub
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hVar : x < Γ₁.length
        · simp [hVar, pnVal, List.getElem?_append_left]
        · simp only [hVar, ↓reduceIte, pnVal]
          have hKey : (Γ₁ ++ Γ)[x - 1]? = (Γ₁ ++ τ :: Γ)[x]? := by
            rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x - 1)]
            rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x)]
            rw [show x - Γ₁.length = (x - Γ₁.length - 1) + 1 from by omega]
            rw [List.getElem?_cons_succ]
            congr 1; omega
          rw [hKey]

lemma varSub_pn_handler_sup (Γ : TyCtx) (V : Val) (τ : Ty)
    (hT : pnTy τ ⊆ pnVal Γ V) :
    ∀ (Γ₁ : TyCtx) (h : CHandler),
    pnCHandler (Γ₁ ++ τ :: Γ) h ⊆ pnCHandler (Γ₁ ++ Γ) (substCHandler Γ₁.length V h)
  | Γ₁, .mk eff tx tk be tr br => by
      have h1 := varSub_pn_choreo_sup Γ V τ hT (tk :: tx :: Γ₁) be
      have h2 := varSub_pn_choreo_sup Γ V τ hT (tr :: Γ₁) br
      simp only [pnCHandler, substCHandler]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inr (h1 hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (h2 hx)

end

theorem TkTight.subst {Γ₁ Γ : TyCtx} {V : Val} {τ : Ty} (hTV : pnTy τ ⊆ pnVal Γ V)
    {h : CHandler} (hT : TkTight (Γ₁ ++ τ :: Γ) h) :
    TkTight (Γ₁ ++ Γ) (substCHandler Γ₁.length V h) := by
  cases h with
  | mk eff tx tk be tr br =>
    have h1 := varSub_pn_choreo_sup Γ V τ hTV
      ((CHandler.mk eff tx tk be tr br).contStub :: tx :: Γ₁) be
    have h2 := varSub_pn_choreo_sup Γ V τ hTV (tr :: Γ₁) br
    simp only [List.cons_append, List.length_cons] at h1 h2
    simp only [TkTight, substCHandler, CHandler.contStub, CHandler.contVarTy, CHandler.eff,
      CHandler.effVarTy, CHandler.effBody, CHandler.retVarTy, CHandler.retBody] at hT h1 ⊢
    exact hT.trans (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) h1) h2)

-- TypedC.subst_general (Generalized Variable Substitution)
-- If Θ ; Γ₁ ++ τ₂ :: Γ ⊢ M : τ | ē  and  Θ ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ₁ ++ Γ ⊢ M[V/x] : τ | ē.
lemma TypedC.subst_general
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ Θ': PCtx) (Γ₁ Γ : TyCtx) (M : Choreo) (V : Val) (τ τ₂ : Ty) (ē ē₂: List Effect)
    (hM : TypedC F D Θ (Γ₁ ++ τ₂ :: Γ) M τ ē)
    (hV : TypedC F D Θ' Γ (.val V) τ₂ ē₂) :
    TypedC F D Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V M) τ ē := by
    -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
    generalize h' : Γ₁ ++ τ₂ :: Γ = Γ' at hM
    induction hM generalizing Γ Γ₁ with
    | com Θ _ p q α hp hq =>
      exact TypedC.com (F := F) (D := D) Θ (Γ₁ ++ Γ) p q α hp hq
    | sel Θ Γ' p q l m t ē hp hq hm ihm =>
      exact TypedC.sel (F := F) (D := D) Θ (Γ₁ ++ Γ) p q l (substChoreo Γ₁.length V m) t ē hp hq (ihm Γ₁ Γ hV h')
    | var Θ Γ' x t hx hpn =>
      by_cases hVarSub : x = Γ₁.length
      · simp [hVarSub, substChoreo, substVal]
        have ht : τ₂ = t := by
          simp [hVarSub] at hx
          rw [<-h'] at hx
          simp at hx
          exact hx
        simp [hVarSub] at hx
        rw [ht] at hV
        have hV' := TypedC.weaken_val F D Θ' Γ Γ₁ V t ē₂ hV
        have hPn := TypedC.pn_subset_pctx hWFF hWFD hV
        have hVNarrow := TypedC.narrow_pctx_val F D _ _ _ _ (TypedC.val_effectFree F D _ Γ V t ē₂ hV)
        have hVExtend := TypedC.mono_pctx F D _ Θ Γ _ _ _ hVNarrow hpn
        exact TypedC.weaken_val F D Θ Γ Γ₁ V t [] hVExtend
      · simp [substChoreo, substVal, hVarSub]
        by_cases hVar : x < Γ₁.length
        · simp only [hVar, ↓reduceIte]
          apply TypedC.var (F := F) (D := D) Θ (Γ₁ ++ Γ) x t _ hpn
          rw [← h'] at hx
          rw [List.getElem?_append_left hVar] at hx
          rwa [List.getElem?_append_left hVar]
        · simp only [hVar, ↓reduceIte]
          apply TypedC.var (F := F) (D := D) Θ (Γ₁ ++ Γ) (x - 1) t _ hpn
          rw [← h'] at hx
          simp only [List.getElem?_append, hVar, ↓reduceIte] at hx
          obtain ⟨m, hm⟩ : ∃ m, x - List.length Γ₁ = m + 1 := ⟨x - List.length Γ₁ - 1, by omega⟩
          rw [hm, List.getElem?_cons_succ] at hx
          simp only [List.getElem?_append, show ¬x - 1 < List.length Γ₁ from by omega, ↓reduceIte]
          rw [show x - 1 - List.length Γ₁ = m from by omega]
          exact hx
    | const Θ Γ' c p hp =>
      exact TypedC.const (F := F) (D := D) Θ (Γ₁ ++ Γ) c p hp
    | abs Θ Γ' t t' ps ē body hBody hPn hNodup hTP ihBody =>
      have hΓ : t :: Γ₁ ++ τ₂ :: Γ = t :: Γ' := by exact congrArg (t :: ·) h'
      have hTight : pnTy τ₂ ⊆ pnVal Γ V := (TypedC.pnVal_eq_pnTy hWFF hWFD hV).symm.subset
      subst h'
      have hTP' := hTP.trans (Finset.union_subset_union (Finset.Subset.refl _)
        (varSub_pn_choreo_sup Γ V τ₂ hTight (t :: Γ₁) body))
      exact TypedC.abs (F := F) (D := D) Θ (Γ₁ ++ Γ) t t' ps ē (substChoreo (t :: Γ₁).length V body)
        (ihBody _ _ hV hΓ) hPn hNodup hTP'
    | app Θ Γ' v m t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
      exact TypedC.app (F := F) (D := D) Θ (Γ₁ ++ Γ) (substVal Γ₁.length V v) (substChoreo Γ₁.length V m) t t' ps ē₁ ē (ihm1 Γ₁ Γ hV h') hē₁ (ihm2 Γ₁ Γ hV h')
    | ite Θ Γ' m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
      exact TypedC.ite (F := F) (D := D) Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V m) (substChoreo Γ₁.length V m1) (substChoreo Γ₁.length V m2) p t ē hp (ihm Γ₁ Γ hV h') (ihm1 Γ₁ Γ hV h') (ihm2 Γ₁ Γ hV h')
    | letIn Θ Γ' t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
      have hΓ : t1 :: Γ₁ ++ τ₂ :: Γ = t1 :: Γ' := by exact congrArg (t1 :: ·) h'
      exact TypedC.letIn (F := F) (D := D) Θ (Γ₁ ++ Γ) t1 t2 (substChoreo Γ₁.length V m1) (substChoreo (Γ₁.length + 1) V m2) ē (ihm1 Γ₁ Γ hV h') (ihm2 (t1 :: Γ₁) Γ hV hΓ)
    | call Θ _ f ps' qs' t ē body hDef hLen hNodup hPn =>
      exact TypedC.call (F := F) (D := D) Θ (Γ₁ ++ Γ) f ps' qs' t ē body hDef hLen hNodup hPn
    | handle Θ Γ' m h t ē rs sig hSig hName hLen hNodup hT1 hT2 hScope hEff hRet hm hTT ihEff ihRet ihm =>
      obtain ⟨hTk, hPn⟩ := hScope
      generalize hSigPs : sig.params = qs at hLen hT1 hT2
      have hTT' := TkTight.subst (TypedC.pnVal_eq_pnTy hWFF hWFD hV).symm.subset (h' ▸ hTT)
      let tk := h.contVarTy
      let t' := h.retVarTy
      let t1 := h.effVarTy
      have h1' : tk :: t1 :: Γ₁ ++ τ₂ :: Γ = tk :: t1 :: Γ' := by exact congrArg (tk :: ·) (congrArg (t1 :: ·) h')
      have h2' : t' :: Γ₁ ++ τ₂ :: Γ = t' :: Γ' := by exact congrArg (t' :: ·) h'
      cases h with
      | mk eff tx tk' body_eff tr body_ret =>
        exact TypedC.handle_qs (F := F) (D := D) Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V m) (substCHandler Γ₁.length V (.mk eff _ _ _ _ _)) t ē qs rs sig hSig
            hName hSigPs hLen hNodup hT1 hT2 hTk hPn
            (ihEff (tk :: t1 :: Γ₁) Γ hV h1') (ihRet (t' :: Γ₁) Γ hV h2')
            (ihm Γ₁ Γ hV h') hTT'
    | raise Θ Γ' sig eff v hSig hName hLen hNodup hPs hv ihv =>
      exact TypedC.raise (F := F) (D := D) Θ (Γ₁ ++ Γ) sig eff (substVal Γ₁.length V v)
        hSig hName hLen hNodup hPs (ihv Γ₁ Γ hV h')
    | sub Θ Γ' m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
      exact TypedC.sub _ _ _ _ _ _ _ (ihInner Γ₁ Γ hV h') hTySub hEffSub

-- TypedC.subst (Variable Substitution)
-- If Θ ; τ₂ :: Γ ⊢ M : τ | ē  and  Θ' ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ ⊢ M[V/x] : τ | ē.
lemma TypedC.subst
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ Θ' : PCtx) (Γ : TyCtx) (M : Choreo) (V : Val) (τ τ₂ : Ty) (ē: List Effect)
    (hM : TypedC F D Θ (τ₂ :: Γ) M τ ē)
    (hV : TypedC F D Θ' Γ (.val V) τ₂ []) :
    TypedC F D Θ Γ (substChoreo 0 V M) τ ē := by
  exact TypedC.subst_general F D hWFF hWFD Θ Θ' [] Γ M V τ τ₂ ē [] hM hV

-- ─── Evaluation Context Lemmas ───────────────────────────────────────────────

end Choreff.Choreo
