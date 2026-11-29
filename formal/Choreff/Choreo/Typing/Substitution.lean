import Choreff.Choreo.Typing.Inversion

/-!
# Substitution

Substituting a value for a term variable preserves typing (`TypedC.subst`) and process names.
-/

namespace Choreff.Choreo

mutual

lemma varSub_pn_cexp
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (Γ₁ Γ : TyCtx) (M : CExp) (V : Val) (τ : Ty)
    (hV : TypedC 𝔽 𝔻 Θ Γ (.val V) τ ∅) :
    pnCExp (Γ₁ ++ Γ) (substCExp Γ₁.length V M) ⊆ pnCExp (Γ₁ ++ τ :: Γ) M := by
  cases M with
  | val V' =>
    have hPnV' := varSub_pn_cexp_val 𝔽 𝔻 hWFF hWFD Θ Γ₁ Γ V' V τ hV
    simp [pnCExp, substCExp, hPnV']
  | app v m =>
    simp [substCExp, pnCExp]
    have hPnM1 := varSub_pn_cexp_val 𝔽 𝔻 hWFF hWFD Θ Γ₁ Γ v V τ hV
    have hPnM2 := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ Γ₁ Γ m V τ hV
    exact Finset.union_subset
      (Finset.Subset.trans hPnM1 Finset.subset_union_left)
      (Finset.Subset.trans hPnM2 Finset.subset_union_right)
  | letIn t M₁ M₂ =>
    simp [substCExp, pnCExp]
    have hPnM1 := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ Γ₁ Γ M₁ V τ hV
    have hPnM2 := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ (t :: Γ₁) Γ M₂ V τ hV
    exact Finset.union_subset Finset.subset_union_left
      (Finset.union_subset
        (Finset.Subset.trans hPnM1 (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right))
        (Finset.Subset.trans hPnM2 (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)))
  | ite p m M₁ M₂ =>
    simp [substCExp, pnCExp]
    have hPnM := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ Γ₁ Γ m V τ hV
    have hPnM1 := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ Γ₁ Γ M₁ V τ hV
    have hPnM2 := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ Γ₁ Γ M₂ V τ hV
    exact Finset.insert_subset_insert p
      (Finset.union_subset
        (Finset.Subset.trans hPnM Finset.subset_union_left)
        (Finset.union_subset
          (Finset.Subset.trans hPnM1 (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right))
          (Finset.Subset.trans hPnM2 (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right))))
  | select p q l m =>
    simp [substCExp, pnCExp]
    have hPnM := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ Γ₁ Γ m V τ hV
    exact Finset.insert_subset_insert p (Finset.insert_subset_insert q hPnM)
  | handle m H =>
    simp [substCExp, pnCExp]
    cases H with
    | mk eff tx tk body_eff tr body_ret =>
      simp [pnCHandler, substCHandler]
      have hPnM := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ Γ₁ Γ m V τ hV
      have hPnEff := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ (tk :: tx :: Γ₁) Γ body_eff V τ hV
      have hPnRet := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ (tr :: Γ₁) Γ body_ret V τ hV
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
    have hPnV := varSub_pn_cexp_val 𝔽 𝔻 hWFF hWFD Θ Γ₁ Γ v V τ hV
    simp only [substCExp, pnCExp]
    exact Finset.union_subset Finset.subset_union_left
      (Finset.Subset.trans hPnV Finset.subset_union_right)
  | call f ps => simp [substCExp, pnCExp]

lemma varSub_pn_cexp_val
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (Γ₁ Γ : TyCtx) (V v : Val) (τ : Ty)
    (hv : TypedC 𝔽 𝔻 Θ Γ (.val v) τ ∅) :
    pnVal (Γ₁ ++ Γ) (substVal Γ₁.length v V) ⊆ pnVal (Γ₁ ++ τ :: Γ) V := by
  cases V with
  | const c p => simp [substVal, pnVal]
  | com p q => simp [substVal, pnVal]
  | lam t M =>
    simp [substVal, pnVal]
    have hPnM := varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ (t :: Γ₁) Γ M v τ hv
    exact Finset.union_subset Finset.subset_union_left
      (Finset.Subset.trans hPnM Finset.subset_union_right)
  | var x =>
    simp [substVal, pnVal]
    by_cases hVarSub : x = Γ₁.length
    · simp [hVarSub]
      have hShift := weakening_pn_val 𝔽 𝔻 Θ Γ Γ₁ [] v
      simp at hShift
      rw [←hShift]
      exact (pn_subset_val 𝔽 𝔻 hWFF hWFD _ _ _ _ _ hv)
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

-- the converse of `varSub_pn_cexp`.  Substituting a value that mentions
-- (at least) the participants of its type does not lose any participant.
mutual

lemma varSub_pn_cexp_sup (Γ : TyCtx) (V : Val) (τ : Ty)
    (hT : pnTy τ ⊆ pnVal Γ V) :
    ∀ (Γ₁ : TyCtx) (M : CExp),
    pnCExp (Γ₁ ++ τ :: Γ) M ⊆ pnCExp (Γ₁ ++ Γ) (substCExp Γ₁.length V M)
  | Γ₁, .val v => by
      simpa only [pnCExp, substCExp] using varSub_pn_val_sup Γ V τ hT Γ₁ v
  | Γ₁, .app v m => by
      simp only [pnCExp, substCExp]
      exact Finset.union_subset_union (varSub_pn_val_sup Γ V τ hT Γ₁ v)
        (varSub_pn_cexp_sup Γ V τ hT Γ₁ m)
  | Γ₁, .letIn t M₁ M₂ => by
      simp only [pnCExp, substCExp]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
        (varSub_pn_cexp_sup Γ V τ hT Γ₁ M₁))
        (varSub_pn_cexp_sup Γ V τ hT (t :: Γ₁) M₂)
  | Γ₁, .ite p m M₁ M₂ => by
      simp only [pnCExp, substCExp]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.Subset.refl _) (varSub_pn_cexp_sup Γ V τ hT Γ₁ m))
        (varSub_pn_cexp_sup Γ V τ hT Γ₁ M₁)) (varSub_pn_cexp_sup Γ V τ hT Γ₁ M₂)
  | Γ₁, .select p q l m => by
      simp only [pnCExp, substCExp]
      exact Finset.union_subset_union (Finset.Subset.refl _)
        (varSub_pn_cexp_sup Γ V τ hT Γ₁ m)
  | Γ₁, .handle m H => by
      simp only [pnCExp, substCExp]
      exact Finset.union_subset_union (varSub_pn_cexp_sup Γ V τ hT Γ₁ m)
        (varSub_pn_handler_sup Γ V τ hT Γ₁ H)
  | Γ₁, .raise e v => by
      simp only [pnCExp, substCExp]
      exact Finset.union_subset_union (Finset.Subset.refl _) (varSub_pn_val_sup Γ V τ hT Γ₁ v)
  | Γ₁, .call f ps => by simp [pnCExp, substCExp]

lemma varSub_pn_val_sup (Γ : TyCtx) (V : Val) (τ : Ty)
    (hT : pnTy τ ⊆ pnVal Γ V) :
    ∀ (Γ₁ : TyCtx) (v : Val),
    pnVal (Γ₁ ++ τ :: Γ) v ⊆ pnVal (Γ₁ ++ Γ) (substVal Γ₁.length V v)
  | Γ₁, .const c p => by simp [substVal, pnVal]
  | Γ₁, .com p q => by simp [substVal, pnVal]
  | Γ₁, .lam t M => by
      simp only [pnVal, substVal]
      exact Finset.union_subset_union (Finset.Subset.refl _)
        (varSub_pn_cexp_sup Γ V τ hT (t :: Γ₁) M)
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
    ∀ (Γ₁ : TyCtx) (H : CHandler),
    pnCHandler (Γ₁ ++ τ :: Γ) H ⊆ pnCHandler (Γ₁ ++ Γ) (substCHandler Γ₁.length V H)
  | Γ₁, .mk eff tx tk be tr br => by
      have h1 := varSub_pn_cexp_sup Γ V τ hT (tk :: tx :: Γ₁) be
      have h2 := varSub_pn_cexp_sup Γ V τ hT (tr :: Γ₁) br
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
    {H : CHandler} (hT : TkTight (Γ₁ ++ τ :: Γ) H) :
    TkTight (Γ₁ ++ Γ) (substCHandler Γ₁.length V H) := by
  cases H with
  | mk eff tx tk be tr br =>
    have h1 := varSub_pn_cexp_sup Γ V τ hTV
      ((CHandler.mk eff tx tk be tr br).contStub :: tx :: Γ₁) be
    have h2 := varSub_pn_cexp_sup Γ V τ hTV (tr :: Γ₁) br
    simp only [List.cons_append, List.length_cons] at h1 h2
    simp only [TkTight, substCHandler, CHandler.contStub, CHandler.contVarTy, CHandler.eff,
      CHandler.effVarTy, CHandler.effBody, CHandler.retVarTy, CHandler.retBody] at hT h1 ⊢
    exact hT.trans (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) h1) h2)

-- TypedC.subst_general (Generalized Variable Substitution)
-- If Θ ; Γ₁ ++ τ₂ :: Γ ⊢ M : τ | ē  and  Θ ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ₁ ++ Γ ⊢ M[V/x] : τ | ē.
lemma TypedC.subst_general
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ Θ': PCtx) (Γ₁ Γ : TyCtx) (M : CExp) (V : Val) (τ τ₂ : Ty) (ē ē₂: EffSet)
    (hM : TypedC 𝔽 𝔻 Θ (Γ₁ ++ τ₂ :: Γ) M τ ē)
    (hV : TypedC 𝔽 𝔻 Θ' Γ (.val V) τ₂ ē₂) :
    TypedC 𝔽 𝔻 Θ (Γ₁ ++ Γ) (substCExp Γ₁.length V M) τ ē := by
    generalize h' : Γ₁ ++ τ₂ :: Γ = Γ' at hM
    induction hM generalizing Γ Γ₁ with
    | com Θ _ p q hp hq =>
      exact TypedC.com (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) p q hp hq
    | sel Θ Γ' p q l m t ē hp hq hm ihm =>
      exact TypedC.sel (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) p q l (substCExp Γ₁.length V m) t ē hp hq (ihm Γ₁ Γ hV h')
    | var Θ Γ' x t hx hpn =>
      by_cases hVarSub : x = Γ₁.length
      · simp [hVarSub, substCExp, substVal]
        have ht : τ₂ = t := by
          simp [hVarSub] at hx
          rw [<-h'] at hx
          simp at hx
          exact hx
        simp [hVarSub] at hx
        rw [ht] at hV
        have hV' := TypedC.weaken_val 𝔽 𝔻 Θ' Γ Γ₁ V t ē₂ hV
        have hPn := TypedC.pn_subset_pctx hWFF hWFD hV
        have hVNarrow := TypedC.narrow_pctx_val 𝔽 𝔻 _ _ _ _ (TypedC.val_effectFree 𝔽 𝔻 _ Γ V t ē₂ hV)
        have hVExtend := TypedC.mono_pctx 𝔽 𝔻 _ Θ Γ _ _ _ hVNarrow hpn
        exact TypedC.weaken_val 𝔽 𝔻 Θ Γ Γ₁ V t ∅ hVExtend
      · simp [substCExp, substVal, hVarSub]
        by_cases hVar : x < Γ₁.length
        · simp only [hVar, ↓reduceIte]
          apply TypedC.var (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) x t _ hpn
          rw [← h'] at hx
          rw [List.getElem?_append_left hVar] at hx
          rwa [List.getElem?_append_left hVar]
        · simp only [hVar, ↓reduceIte]
          apply TypedC.var (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) (x - 1) t _ hpn
          rw [← h'] at hx
          simp only [List.getElem?_append, hVar, ↓reduceIte] at hx
          obtain ⟨m, hm⟩ : ∃ m, x - List.length Γ₁ = m + 1 := ⟨x - List.length Γ₁ - 1, by omega⟩
          rw [hm, List.getElem?_cons_succ] at hx
          simp only [List.getElem?_append, show ¬x - 1 < List.length Γ₁ from by omega, ↓reduceIte]
          rw [show x - 1 - List.length Γ₁ = m from by omega]
          exact hx
    | const Θ Γ' c p hp =>
      exact TypedC.const (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) c p hp
    | abs Θ Γ' t τ' ps ē body hBody hPn hNodup hTP ihBody =>
      have hΓ : t :: Γ₁ ++ τ₂ :: Γ = t :: Γ' := by exact congrArg (t :: ·) h'
      have hTight : pnTy τ₂ ⊆ pnVal Γ V := (TypedC.pnVal_eq_pnTy hWFF hWFD hV).symm.subset
      subst h'
      have hTP' := hTP.trans (Finset.union_subset_union (Finset.Subset.refl _)
        (varSub_pn_cexp_sup Γ V τ₂ hTight (t :: Γ₁) body))
      exact TypedC.abs (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) t τ' ps ē (substCExp (t :: Γ₁).length V body)
        (ihBody _ _ hV hΓ) hPn hNodup hTP'
    | app Θ Γ' v m t τ' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
      exact TypedC.app (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) (substVal Γ₁.length V v) (substCExp Γ₁.length V m) t τ' ps ē₁ ē (ihm1 Γ₁ Γ hV h') hē₁ (ihm2 Γ₁ Γ hV h')
    | ite Θ Γ' m M₁ M₂ p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
      exact TypedC.ite (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) (substCExp Γ₁.length V m) (substCExp Γ₁.length V M₁) (substCExp Γ₁.length V M₂) p t ē hp (ihm Γ₁ Γ hV h') (ihm1 Γ₁ Γ hV h') (ihm2 Γ₁ Γ hV h')
    | letIn Θ Γ' t1 t2 M₁ M₂ ē hm1 hm2 ihm1 ihm2 =>
      have hΓ : t1 :: Γ₁ ++ τ₂ :: Γ = t1 :: Γ' := by exact congrArg (t1 :: ·) h'
      exact TypedC.letIn (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) t1 t2 (substCExp Γ₁.length V M₁) (substCExp (Γ₁.length + 1) V M₂) ē (ihm1 Γ₁ Γ hV h') (ihm2 (t1 :: Γ₁) Γ hV hΓ)
    | call Θ _ f ps' qs' t ē body hDef hLen hNodup hPn =>
      exact TypedC.call (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) f ps' qs' t ē body hDef hLen hNodup hPn
    | handle Θ Γ' m H t ē rs sig hSig hName hLen hNodup hT1 hT2 hScope hEff hRet hm hTT ihEff ihRet ihm =>
      obtain ⟨hTk, hPn⟩ := hScope
      generalize hSigPs : sig.params = qs at hLen hT1 hT2
      have hTT' := TkTight.subst (TypedC.pnVal_eq_pnTy hWFF hWFD hV).symm.subset (h' ▸ hTT)
      let tk := H.contVarTy
      let τ' := H.retVarTy
      let t1 := H.effVarTy
      have h1' : tk :: t1 :: Γ₁ ++ τ₂ :: Γ = tk :: t1 :: Γ' := by exact congrArg (tk :: ·) (congrArg (t1 :: ·) h')
      have h2' : τ' :: Γ₁ ++ τ₂ :: Γ = τ' :: Γ' := by exact congrArg (τ' :: ·) h'
      cases H with
      | mk eff tx tk' body_eff tr body_ret =>
        exact TypedC.handle_qs (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) (substCExp Γ₁.length V m) (substCHandler Γ₁.length V (.mk eff _ _ _ _ _)) t ē qs rs sig hSig
            hName hSigPs hLen hNodup hT1 hT2 hTk hPn
            (ihEff (tk :: t1 :: Γ₁) Γ hV h1') (ihRet (τ' :: Γ₁) Γ hV h2')
            (ihm Γ₁ Γ hV h') hTT'
    | raise Θ Γ' sig eff v hSig hName hLen hNodup hPs hv ihv =>
      exact TypedC.raise (𝔽 := 𝔽) (𝔻 := 𝔻) Θ (Γ₁ ++ Γ) sig eff (substVal Γ₁.length V v)
        hSig hName hLen hNodup hPs (ihv Γ₁ Γ hV h')
    | sub Θ Γ' m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
      exact TypedC.sub _ _ _ _ _ _ _ (ihInner Γ₁ Γ hV h') hTySub hEffSub

-- TypedC.subst (Variable Substitution)
-- If Θ ; τ₂ :: Γ ⊢ M : τ | ē  and  Θ' ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ ⊢ M[V/x] : τ | ē.
lemma TypedC.subst
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ Θ' : PCtx) (Γ : TyCtx) (M : CExp) (V : Val) (τ τ₂ : Ty) (ē: EffSet)
    (hM : TypedC 𝔽 𝔻 Θ (τ₂ :: Γ) M τ ē)
    (hV : TypedC 𝔽 𝔻 Θ' Γ (.val V) τ₂ ∅) :
    TypedC 𝔽 𝔻 Θ Γ (substCExp 0 V M) τ ē := by
  exact TypedC.subst_general 𝔽 𝔻 hWFF hWFD Θ Θ' [] Γ M V τ τ₂ ē ∅ hM hV

end Choreff.Choreo
