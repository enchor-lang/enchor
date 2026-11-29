import Choreff.Choreo.Typing.RenamePNames
import Choreff.Choreo.Typing.Subtyping

/-!
# Process names of typed terms

The process names of a typed term are in scope (`TypedC.pn_subset_pctx`); a value mentions exactly its type's processes (`TypedC.pnVal_eq_pnTy`).
-/

namespace Choreff.Choreo

lemma well_typed_tyEffNodup_effSetNodup
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (hM : TypedC 𝔽 𝔻 Θ Γ M T ē) (hΓ : WFTyCtx Γ):
    TyEffNodup T ∧ EffSetNodup ē := by
  induction hM with
  | com Θ Γ p q hp hq => simp [TyEffNodup, EffSetNodup]
  | sel Θ Γ p q l m t ē hp hq hm ih => exact ih hΓ
  | var Θ Γ x t hLookup hp =>
    have htInΓ : t ∈ Γ := List.mem_of_getElem? hLookup
    exact ⟨hΓ _ htInΓ, by simp [EffSetNodup]⟩
  | const Θ Γ c p hp => simp [TyEffNodup, EffSetNodup]
  | abs Θ Γ t τ' ps ē body hM hNodup hPn _ ih =>
    simp [TyEffNodup, EffSetNodup] at *
    have ih := ih hNodup hΓ
    exact ⟨ih.2, hNodup, ih.1⟩
  | app Θ Γ V₁ M₂ t τ' ps ē₁ ē hm1 _ hm2 ihm1 ihm2 =>
    have ihm1 := ihm1 hΓ
    simp [TyEffNodup] at ihm1
    exact ⟨ihm1.1.2.2, ihm1.2⟩
  | ite Θ Γ m M₁ M₂ p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => exact ihm1 hΓ
  | letIn Θ Γ τ₁ τ₂ M₁ M₂ ē hm1 hm2 ihm1 ihm2 => exact ihm2 (by simp; exact ⟨(ihm1 hΓ).1, hΓ⟩)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
    have hwf := hWFD.2 _ hDef
    simp [WFProcDef] at hwf
    exact ⟨TyEffNodup.substPNames qs ps _ hNodup hLen hwf.2.2.2.1 hwf.2.2.2.2.2.1,
      effSetNodup_substPNames qs ps _ hNodup hLen hwf.2.2.2.2.1 hwf.2.2.2.2.2.2⟩
  | handle Θ Γ m H t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEffBody hRetBody hRest hTT ihEffBody ihRetBody ihm =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    have ihm := ihm hΓ
    exact ihRetBody (by simp; exact ⟨ihm.1, hΓ⟩)
  | raise Θ Γ sig eff V hSig hName hLen hNodup hPs hV ihV =>
    have hwf := hWFF.2 sig hSig
    simp only [WFEffSig] at hwf
    refine ⟨TyEffNodup.substPNames sig.params eff.params _ hNodup hLen.symm
      hwf.2.2.1 hwf.2.2.2.2, ?_⟩
    intro e he
    rw [EffSet.mem_singleton] at he
    exact he ▸ hNodup
  | sub Θ Γ m τ₁ τ₂ ē1 ē2 hInner hTySub hEffSub ihInner =>
    have ihInner := ihInner hΓ
    exact ⟨TyEffNodup.trans _ hTySub ihInner.1, hEffSub.2.2⟩

lemma TypedC.pn_subset_pctx
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (hM : TypedC 𝔽 𝔻 Θ Γ M T ē) :
    pnCExp Γ M ⊆ Θ ∧ pnTy T ⊆ Θ ∧ (pnEffSet ē) ⊆ Θ := by
    induction hM with
    | com Θ Γ p q hp hq =>
      simp only [pnCExp, pnVal, pnTy, pnEffSet_empty]
      refine ⟨?_, ?_, by simp⟩ <;>
      · intro x hx; simp at hx; rcases hx with (rfl | rfl) <;> assumption
    | sel Θ Γ p q l m t ē hp hq hM ih =>
      simp only [pnCExp]
      exact ⟨Finset.union_subset (by simp [Finset.insert_subset_iff, hp, hq]) ih.1,
             ih.2.1, ih.2.2⟩
    | var Θ Γ x t hΓ hp =>
      simp only [pnCExp, pnVal, hΓ, pnEffSet_empty]
      exact ⟨hp, hp, by simp⟩
    | const Θ Γ c p hp =>
      simp only [pnCExp, pnVal, pnTy, pnEffSet_empty]
      exact ⟨by simp [hp], by simp [hp], by simp⟩
    | abs Θ Γ t τ' ps ē body hM hNodup hPn _ ih =>
      simp [pnCExp, pnVal, pnEffSet]
      exact ⟨Finset.union_subset
          (by simp [pnTy] at hPn
              exact Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right) hPn)
          (Finset.Subset.trans ih.1 hPn), hPn⟩
    | app Θ Γ m1 M₂ t τ' ps ē₁ ē hm1 _ hm2 ihm1 ihm2 =>
      have ht' : pnTy τ' ⊆ Θ := by
        have h := ihm1.2.1
        simp only [pnTy] at h
        exact Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) h
      exact ⟨Finset.union_subset ihm1.1 ihm2.1, ht', ihm1.2.2⟩
    | ite Θ Γ m M₁ M₂ p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
      simp only [pnCExp]
      exact ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.singleton_subset_iff.mpr hp) ihm.1) ihm1.1) ihm2.1, ihm1.2.1, ihm.2.2⟩
    | letIn Θ Γ τ₁ τ₂ M₁ M₂ ē hm1 hm2 ihm1 ihm2 =>
      simp only [pnCExp]
      exact ⟨Finset.union_subset (Finset.union_subset ihm1.2.1 ihm1.1) ihm2.1, ihm2.2.1, ihm1.2.2⟩
    | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
      have hwf := hWFD.2 ⟨f, qs, t, ē, body⟩ hDef
      simp only [WFProcDef] at hwf
      obtain ⟨_, _, _, hPnT, hPnE⟩ := hwf
      refine ⟨?_, ?_, ?_⟩
      · simp only [pnCExp]; exact hPn
      · exact Finset.Subset.trans (procsub_in_ty qs ps t hLen hPnT) hPn
      · exact Finset.Subset.trans (procsub_in_effrow qs ps ē hLen hPnE.1) hPn
    | handle Θ Γ m H t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEffBody hRetBody hRest hTT ihEffBody ihRetBody ihm =>
      obtain ⟨hIn, hTkPn⟩ := hScope
      generalize hSigPs : sig.params = qs at hLen hT1 hTk
      cases H with
      | mk eff tx tk body_eff tr body_ret =>
        simp [CHandler.eff] at hIn hT1 ihRetBody ihm
        simp [CHandler.effVarTy] at hT1 ihEffBody
        simp [CHandler.retVarTy, CHandler.retBody] at ihRetBody ihm
        simp [CHandler.contVarTy, CHandler.eff] at hTk ihEffBody hTkPn ihRetBody
        simp [CHandler.effBody] at ihEffBody
        obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
        have hTxSub : pnTy tx ⊆ Θ := hT1 ▸
          Finset.Subset.trans (procsub_in_ty qs eff.params sig.argType hLen (hSigPs ▸ hArgPn)) (Finset.Subset.trans hIn hTkPn)
        simp only [pnCExp, pnCHandler, pnEff]
        refine ⟨Finset.union_subset (Finset.Subset.trans ihm.1 (Finset.Subset.trans hIn hTkPn)) ?_, (Finset.Subset.trans ihEffBody.2.1 hTkPn), (Finset.Subset.trans ihEffBody.2.2 hTkPn)⟩
        exact Finset.union_subset
          (Finset.union_subset
            (Finset.union_subset
              (Finset.union_subset
                (Finset.union_subset (Finset.Subset.trans hIn hTkPn) hTxSub)
                hTkPn)
              (Finset.Subset.trans ihEffBody.1 hTkPn))
            (Finset.Subset.trans ihm.2.1 (Finset.Subset.trans hIn hTkPn)))
          (Finset.Subset.trans ihRetBody.1 hTkPn)
    | raise Θ Γ sig eff V hSig hName hLen hNodup hPs hV ihV =>
      obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
      refine ⟨?_, ?_, ?_⟩
      · simp only [pnCExp, pnEff]
        exact Finset.union_subset hPs (by simpa only [pnCExp] using ihV.1)
      · exact Finset.Subset.trans
          (procsub_in_ty sig.params eff.params sig.retType hLen.symm hRetPn.1) hPs
      · simpa only [pnEffSet_singleton, pnEff] using hPs
    | sub Θ Γ m τ₁ τ₂ ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact ⟨ihInner.1, TySub.pnTy_right_subset hTySub, EffSet.Sub.pnEffSet_right hEffSub⟩

-- handler_pn_tight: a handler's clauses (and annotations) only involve the
-- participants of its continuation type.  This is what makes the continuation
-- `λ y. handle ℰ[y] with H` built by the handle rule satisfy TAbs's tightness side
-- condition; it follows from THandle's premises (the clauses are typed at
-- `Θ = pnTy H.contVarTy`), so THandle itself needs no new premise.
lemma handler_pn_tight
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {H : CHandler} {sig : CEffSig} {qs : List PName} {M : CExp} {τ : Ty} {ē ē' : EffSet}
    (hSig : sig ∈ 𝔽) (hSigPs : sig.params = qs) (hLen : H.eff.params.length = qs.length)
    (hT1 : H.effVarTy = substPNamesTy qs H.eff.params sig.argType)
    (hIn : H.eff.params.toFinset ⊆ pnTy H.contVarTy)
    (hEff : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.contVarTy :: H.effVarTy :: Γ) H.effBody τ ē)
    (hRet : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.retVarTy :: Γ) H.retBody τ ē)
    (hm : TypedC 𝔽 𝔻 H.eff.params.toFinset Γ M H.retVarTy (insert H.eff ē')) :
    pnCHandler Γ H ⊆ pnTy H.contVarTy := by
  cases H with
  | mk eff tx tk be tr br =>
    simp only [CHandler.eff, CHandler.effVarTy, CHandler.contVarTy, CHandler.effBody,
      CHandler.retVarTy, CHandler.retBody] at *
    have hTx : pnTy tx ⊆ pnTy tk := hT1 ▸
      (procsub_in_ty qs eff.params sig.argType hLen (hSigPs ▸ (hWFF.2 sig hSig).2.1)).trans hIn
    have hTr : pnTy tr ⊆ pnTy tk := (TypedC.pn_subset_pctx hWFF hWFD hm).2.1.trans hIn
    simp only [pnCHandler, pnEff]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset hIn hTx) (Finset.Subset.refl _)) (TypedC.pn_subset_pctx hWFF hWFD hEff).1) hTr)
      (TypedC.pn_subset_pctx hWFF hWFD hRet).1

-- pn_subset_ty_sub (Mentioned Processes of a Subtype)
-- If τ' <: τ, then pn(τ') ⊆ pn(τ).
lemma pn_subset_ty_sub
    {Θ : PCtx} (τ₁ τ₂ : Ty) (hSub : TySub Θ τ₁ τ₂) :
    pnTy τ₁ ⊆ pnTy τ₂ := by
  induction hSub with
  | boolAt p hp => simp [pnTy]
  | arrow τ₁ τ₁' τ₂ τ₂' ps ps' e1 e2 h12 h12' hps hTheta he ih12 ih12' => exact hps

-- pn_subset_val (Mentioned Processes of a Value)
-- If V is a value and Θ ; Γ ⊢ V : τ | ē, then pn(V) ⊆ pnTy τ.
lemma pn_subset_val
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : EffSet)
    (hV : TypedC 𝔽 𝔻 Θ Γ (.val V) τ ē) :
          pnVal Γ V ⊆ pnTy τ := by
  generalize h' : (CExp.val V) = M at hV
  induction hV with
  | com Θ Γ p q hp hq => simp [pnTy]; aesop
  | const Θ Γ c p hp => simp [pnTy]; aesop
  | abs Θ Γ t τ' ps ē body hBody hPnTy ihBody =>
    rw [CExp.val.injEq] at h'
    rw [h']
    simp only [pnVal]
    have hPnBody := TypedC.pn_subset_pctx hWFF hWFD hBody
    exact Finset.union_subset
        (by simp [pnTy]
            exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
        hPnBody.1
  | var Θ Γ x t hLookup hPn =>
    rw [CExp.val.injEq] at h'
    rw [h']
    simp [pnVal, hLookup]
  | sub Θ Γ m τ₁ τ₂ ē1 ē2 hInner hTySub hEffSub ihInner =>
    exact Finset.Subset.trans (ihInner h') (pn_subset_ty_sub τ₁ τ₂ hTySub)
  | _ => cases h'

-- pnTy_sub_pnCExp: if Θ ; Γ ⊢ M : τ | ē then pn(τ) ⊆ pn(M).
-- Together with pn_subset_val this gives pn(V) = pn(τ) for values.
lemma pnTy_sub_pnCExp
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (hM : TypedC 𝔽 𝔻 Θ Γ M T ē) :
    pnTy T ⊆ pnCExp Γ M := by
  induction hM with
  | com Θ Γ p q hp hq =>
    intro x hx; simp [pnTy, pnEffSet] at hx; simp [pnCExp, pnVal]; tauto
  | sel Θ Γ p q l m t ē hp hq hm ih =>
    exact ih.trans (by simp only [pnCExp]; exact Finset.subset_union_right)
  | var Θ Γ x t hLookup hp => simp [pnCExp, pnVal, hLookup]
  | const Θ Γ c p hp => simp [pnCExp, pnVal, pnTy]
  | abs Θ Γ t τ' ps ē body hBody hNodup hPn hTP ih =>
    simp only [pnCExp, pnVal]
    intro x hx
    simp only [pnTy, Finset.mem_union] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hTP (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (ih hx)
    · exact hTP (Finset.mem_union_right _ hx)
  | app Θ Γ V m t τ' ps ē₁ ē hv _ hm ihv ihm =>
    simp only [pnCExp] at ihv ⊢
    refine Finset.Subset.trans ?_ (ihv.trans Finset.subset_union_left)
    simp only [pnTy]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  | ite Θ Γ m M₁ M₂ p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    simp only [pnCExp]
    exact ihm1.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  | letIn Θ Γ τ₁ τ₂ M₁ M₂ ē hm1 hm2 ihm1 ihm2 =>
    simp only [pnCExp]; exact ihm2.trans Finset.subset_union_right
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
    have hwf := hWFD.2 ⟨f, qs, t, ē, body⟩ hDef
    simp only [WFProcDef] at hwf
    simp only [pnCExp]
    exact procsub_in_ty qs ps t hLen hwf.2.2.2.1
  | handle Θ Γ m H t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm hTT ihEff ihRet ihm =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    cases H with
    | mk eff tx tk be tr br =>
      simp only [pnCExp, pnCHandler]
      simp only [CHandler.retVarTy, CHandler.retBody] at ihRet
      exact ihRet.trans Finset.subset_union_right |>.trans Finset.subset_union_right
  | raise Θ Γ sig eff V hSig hName hLen hNodup hPs hV ihV =>
    obtain ⟨_, _, hRetPn⟩ := hWFF.2 sig hSig
    simp only [pnCExp, pnEff]
    exact (procsub_in_ty sig.params eff.params sig.retType hLen.symm hRetPn.1).trans
      Finset.subset_union_left
  | sub Θ Γ m τ₁ τ₂ ē1 ē2 hInner hTySub hEffSub ih =>
    rw [← hTySub.pnTy_eq]; exact ih

-- TypedC.pnVal_eq_pnTy: a value mentions exactly the participants of its type.
lemma TypedC.pnVal_eq_pnTy
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (hV : TypedC 𝔽 𝔻 Θ Γ (.val V) τ ē) :
    pnVal Γ V = pnTy τ :=
  Finset.Subset.antisymm (pn_subset_val 𝔽 𝔻 hWFF hWFD _ _ _ _ _ hV)
    (by simpa only [pnCExp] using pnTy_sub_pnCExp hWFF hWFD hV)

mutual

lemma weakening_pn_cexp
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (M : CExp) :
    pnCExp (Γ' ++ Γ) M = pnCExp (Γ' ++ Δ ++ Γ) (shiftCExp Γ'.length Δ.length M) := by
  cases M with
  | val V => exact weakening_pn_val 𝔽 𝔻 Θ Γ Δ Γ' V
  | app v m =>
    have hPnM1 := weakening_pn_val 𝔽 𝔻 Θ Γ Δ Γ' v
    have hPnM2 := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ Γ' m
    simp only [shiftCExp, pnCExp, hPnM1, hPnM2]
  | ite p m M₁ M₂ =>
    have hPnM := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ Γ' m
    have hPnM1 := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ Γ' M₁
    have hPnM2 := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ Γ' M₂
    simp only [shiftCExp, pnCExp, hPnM, hPnM1, hPnM2]
  | letIn τ M₁ M₂ =>
    have hPnM1 := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ Γ' M₁
    have hPnM2 := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ (τ :: Γ') M₂
    simp at hPnM2
    simp [shiftCExp, pnCExp, hPnM1, hPnM2]
  | select p q l m =>
    have hPnM := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ Γ' m
    simp only [shiftCExp, pnCExp, hPnM]
  | handle m H =>
    cases H with
    | mk eff effVarTy contVarTy effBody retVarTy retBody =>
      have hPnM := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ Γ' m
      have hPnEffBody := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ (contVarTy :: effVarTy :: Γ') effBody
      have hPnRetBody := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ (retVarTy :: Γ') retBody
      simp at hPnEffBody hPnRetBody
      simp [pnCExp, pnCHandler, shiftCExp, shiftCHandler, hPnM, hPnEffBody, hPnRetBody]
  | raise eff v =>
    have hPnV := weakening_pn_val 𝔽 𝔻 Θ Γ Δ Γ' v
    simp only [shiftCExp, pnCExp, hPnV]
  | call f ps => simp [shiftCExp, pnCExp]

lemma weakening_pn_val
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (V : Val) :
    pnVal (Γ' ++ Γ) V = pnVal (Γ' ++ Δ ++ Γ) (shiftVal Γ'.length Δ.length V) := by
  cases V with
  | const c p => simp [pnVal, shiftVal]
  | com p q => simp [pnVal, shiftVal]
  | lam τ M =>
    have hPnM := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ (τ :: Γ') M
    simp at hPnM
    simp [pnVal, shiftVal, hPnM]
  | var x =>
    simp [pnVal, shiftVal]
    by_cases hLen : x < Γ'.length
    · simp [hLen]
      rw [List.getElem?_append_left hLen]
      rw [List.getElem?_append_left hLen]
    · simp [hLen]
      rw [List.getElem?_append, if_neg hLen]
      have hKey : (Γ' ++ (Δ ++ Γ))[x + List.length Δ]? = Γ[x - List.length Γ']? := by
        rw [List.getElem?_append, if_neg (by omega), List.getElem?_append, if_neg (by omega)]
        congr 1; omega
      simp only [hKey]

end

lemma weakening_pn_handler
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (H : CHandler) :
    pnCHandler (Γ' ++ Γ) H = pnCHandler (Γ' ++ Δ ++ Γ) (shiftCHandler Γ'.length Δ.length H) := by
  cases H with
  | mk eff effVarTy contVarTy effBody retVarTy retBody =>
    have hPnEffBody := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ (contVarTy :: effVarTy :: Γ') effBody
    have hPnRetBody := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ (retVarTy :: Γ') retBody
    simp at hPnEffBody hPnRetBody
    simp [pnCHandler, shiftCHandler, hPnEffBody, hPnRetBody]

theorem TkTight.shift (𝔽 : List CEffSig) (𝔻 : List CProcDef) (Θ : PCtx)
    {Γ Δ Γ' : TyCtx} {H : CHandler} (hT : TkTight (Γ' ++ Γ) H) :
    TkTight (Γ' ++ Δ ++ Γ) (shiftCHandler Γ'.length Δ.length H) := by
  cases H with
  | mk eff tx tk be tr br =>
    have h1 := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ
      ((CHandler.mk eff tx tk be tr br).contStub :: tx :: Γ') be
    have h2 := weakening_pn_cexp 𝔽 𝔻 Θ Γ Δ (tr :: Γ') br
    simp only [List.cons_append, List.length_cons] at h1 h2
    simp only [TkTight, shiftCHandler, CHandler.contStub, CHandler.contVarTy, CHandler.eff,
      CHandler.effVarTy, CHandler.effBody, CHandler.retVarTy, CHandler.retBody] at hT h1 ⊢
    rw [← h1, ← h2]; exact hT

end Choreff.Choreo
