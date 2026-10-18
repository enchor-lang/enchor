import Choreff.Choreo.Typing.RenamePNames
import Choreff.Choreo.Typing.Subtyping

/-!
# Process names of typed terms

The process names of a typed term are in scope (`TypedC.pn_subset_pctx`); a value mentions exactly its type's processes (`TypedC.pnVal_eq_pnTy`, pn-tight typing).
-/

namespace Choreff.Choreo

lemma well_typed_tyEffNodup_effSetNodup
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hM : TypedC F D Θ Γ M T ē) (hΓ : WFTyCtx Γ):
    TyEffNodup T ∧ EffSetNodup ē := by
  induction hM with
  | com Θ Γ p q α hp hq => simp [TyEffNodup, EffSetNodup]
  | sel Θ Γ p q l m t ē hp hq hm ih => exact ih hΓ
  | var Θ Γ x t hLookup hp =>
    have htInΓ : t ∈ Γ := List.mem_of_getElem? hLookup
    exact ⟨hΓ _ htInΓ, by simp [EffSetNodup]⟩
  | const Θ Γ c p hp => simp [TyEffNodup, EffSetNodup]
  | abs Θ Γ t t' ps ē body hM hNodup hPn _ ih =>
    simp [TyEffNodup, EffSetNodup] at *
    have ih := ih hNodup hΓ
    exact ⟨ih.2, hNodup, ih.1⟩
  | app Θ Γ v1 m2 t t' ps ē₁ ē hm1 _ hm2 ihm1 ihm2 =>
    have ihm1 := ihm1 hΓ
    simp [TyEffNodup] at ihm1
    exact ⟨ihm1.1.2.2, ihm1.2⟩
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => exact ihm1 hΓ
  | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 => exact ihm2 (by simp; exact ⟨(ihm1 hΓ).1, hΓ⟩)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
    have hwf := hWFD.2 _ hDef
    simp [WFProcDef] at hwf
    exact ⟨TyEffNodup.substPNames qs ps _ hNodup hLen hwf.2.2.2.1 hwf.2.2.2.2.2.1,
      effSetNodup_substPNames qs ps _ hNodup hLen hwf.2.2.2.2.1 hwf.2.2.2.2.2.2⟩
  | handle Θ Γ m h t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEffBody hRetBody hRest hTT ihEffBody ihRetBody ihm =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    have ihm := ihm hΓ
    exact ihRetBody (by simp; exact ⟨ihm.1, hΓ⟩)
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    have hwf := hWFF.2 sig hSig
    simp only [WFEffSig] at hwf
    refine ⟨TyEffNodup.substPNames sig.params eff.params _ hNodup hLen.symm
      hwf.2.2.1 hwf.2.2.2.2, ?_⟩
    simp only [EffSetNodup, List.mem_singleton]
    rintro e rfl
    exact hNodup
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
    have ihInner := ihInner hΓ
    exact ⟨TyEffNodup.trans _ hTySub ihInner.1, hEffSub.2.2⟩

lemma TypedC.pn_subset_pctx
    -- (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    -- (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (T : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ M T ē) :
    pnChoreo Γ M ⊆ Θ ∧ pnTy T ⊆ Θ ∧ (pnEffSet ē) ⊆ Θ := by
    induction hM with
    | com Θ Γ p q α hp hq =>
      simp only [pnChoreo, pnVal, pnTy, pnEffSet, List.foldl, List.toFinset_nil]
      refine ⟨?_, ?_, by simp⟩ <;>
      · intro x hx; simp at hx; rcases hx with (rfl | rfl) <;> assumption
    | sel Θ Γ p q l m t ē hp hq hM ih =>
      simp only [pnChoreo]
      exact ⟨Finset.union_subset (by simp [Finset.insert_subset_iff, hp, hq]) ih.1,
             ih.2.1, ih.2.2⟩
    | var Θ Γ x t hΓ hp =>
      simp only [pnChoreo, pnVal, hΓ, pnEffSet, List.foldl]
      exact ⟨hp, hp, by simp⟩
    | const Θ Γ c p hp =>
      simp only [pnChoreo, pnVal, pnTy, pnEffSet, List.foldl]
      exact ⟨by simp [hp], by simp [hp], by simp⟩
    | abs Θ Γ t t' ps ē body hM hNodup hPn _ ih =>
      simp [pnChoreo, pnVal, pnEffSet]
      -- TODO: set reasoning
      exact ⟨Finset.union_subset
          (by simp [pnTy] at hPn
              exact Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right) hPn)
          (Finset.Subset.trans ih.1 hPn), hPn⟩
    | app Θ Γ m1 m2 t t' ps ē₁ ē hm1 _ hm2 ihm1 ihm2 =>
      have ht' : pnTy t' ⊆ Θ := by
        have h := ihm1.2.1
        simp only [pnTy] at h
        exact Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) h
      exact ⟨Finset.union_subset ihm1.1 ihm2.1, ht', ihm1.2.2⟩
    | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
      simp only [pnChoreo]
      exact ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.singleton_subset_iff.mpr hp) ihm.1) ihm1.1) ihm2.1, ihm1.2.1, ihm.2.2⟩
    | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
      simp only [pnChoreo]
      exact ⟨Finset.union_subset (Finset.union_subset ihm1.2.1 ihm1.1) ihm2.1, ihm2.2.1, ihm1.2.2⟩
    | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
      have hwf := hWFD.2 ⟨f, qs, t, ē, body⟩ hDef
      simp only [WFProcDef] at hwf
      obtain ⟨_, _, _, hPnT, hPnE⟩ := hwf
      refine ⟨?_, ?_, ?_⟩
      · simp only [pnChoreo]; exact hPn
      · exact Finset.Subset.trans (procsub_in_ty qs ps t hLen hPnT) hPn
      · exact Finset.Subset.trans (procsub_in_effrow qs ps ē hLen hPnE.1) hPn
    | handle Θ Γ m h t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEffBody hRetBody hRest hTT ihEffBody ihRetBody ihm =>
      obtain ⟨hIn, hTkPn⟩ := hScope
      generalize hSigPs : sig.params = qs at hLen hT1 hTk
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp [CHandler.eff] at hIn hT1 ihRetBody ihm
        simp [CHandler.effVarTy] at hT1 ihEffBody
        simp [CHandler.retVarTy, CHandler.retBody] at ihRetBody ihm
        simp [CHandler.contVarTy, CHandler.eff] at hTk ihEffBody hTkPn ihRetBody
        simp [CHandler.effBody] at ihEffBody
        obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
        have hTxSub : pnTy tx ⊆ Θ := hT1 ▸
          Finset.Subset.trans (procsub_in_ty qs eff.params sig.argType hLen (hSigPs ▸ hArgPn)) (Finset.Subset.trans hIn hTkPn)
        simp only [pnChoreo, pnCHandler, pnEff]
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
    | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
      obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
      refine ⟨?_, ?_, ?_⟩
      · simp only [pnChoreo, pnEff]
        exact Finset.union_subset hPs (by simpa only [pnChoreo] using ihV.1)
      · exact Finset.Subset.trans
          (procsub_in_ty sig.params eff.params sig.retType hLen.symm hRetPn.1) hPs
      · simpa only [pnEffSet, List.foldl, pnEff, Finset.empty_union] using hPs
    | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact ⟨ihInner.1, TySub.pnTy_right_subset hTySub, EffSet.Sub.pnEffSet_right hEffSub⟩

-- handler_pn_tight: a handler's clauses (and annotations) only involve the
-- participants of its continuation type.  This is what makes the continuation
-- `λ y. handle ℰ[y] with H` built by the handle rule satisfy TAbs's tightness side
-- condition; it follows from THandle's premises (the clauses are typed at
-- `Θ = pnTy H.contVarTy`), so THandle itself needs no new premise.
lemma handler_pn_tight
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {h : CHandler} {sig : CEffSig} {qs : List PName} {m : Choreo} {t : Ty} {ē ē' : List Effect}
    (hSig : sig ∈ F) (hSigPs : sig.params = qs) (hLen : h.eff.params.length = qs.length)
    (hT1 : h.effVarTy = substPNamesTy qs h.eff.params sig.argType)
    (hIn : h.eff.params.toFinset ⊆ pnTy h.contVarTy)
    (hEff : TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody t ē)
    (hRet : TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody t ē)
    (hm : TypedC F D h.eff.params.toFinset Γ m h.retVarTy (h.eff :: ē')) :
    pnCHandler Γ h ⊆ pnTy h.contVarTy := by
  cases h with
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
    {Θ : PCtx} (t1 t2 : Ty) (hSub : TySub Θ t1 t2) :
    pnTy t1 ⊆ pnTy t2 := by
  induction hSub with
  | baseat α p hp => simp [pnTy]
  | arrow t1 t1' t2 t2' ps ps' e1 e2 h12 h12' hps hTheta he ih12 ih12' => exact hps

-- pn_subset_val (Mentioned Processes of a Value)
-- If V is a value and Θ ; Γ ⊢ V : τ | ē, then pn(V) ⊆ pnTy τ.
lemma pn_subset_val
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (hV : TypedC F D Θ Γ (.val V) τ ē) :
          pnVal Γ V ⊆ pnTy τ := by
  generalize h' : (Choreo.val V) = M at hV
  induction hV with
  | com Θ Γ p q α hp hq => simp [pnTy]; aesop
  | const Θ Γ c p hp => simp [pnTy]; aesop
  | abs Θ Γ t t' ps ē body hBody hPnTy ihBody =>
    rw [Choreo.val.injEq] at h'
    rw [h']
    simp only [pnVal]
    have hPnBody := TypedC.pn_subset_pctx hWFF hWFD hBody
    -- TODO: set reasoning
    exact Finset.union_subset
        (by simp [pnTy]
            exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
        hPnBody.1
  | var Θ Γ x t hLookup hPn =>
    rw [Choreo.val.injEq] at h'
    rw [h']
    simp [pnVal, hLookup]
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
    exact Finset.Subset.trans (ihInner h') (pn_subset_ty_sub t1 t2 hTySub)
  | _ => cases h'

-- ─── pn-tight: the type of a term never mentions a participant the term lacks ──
--
-- pnTy_sub_pnChoreo: if Θ ; Γ ⊢ M : τ | ē then pn(τ) ⊆ pn(M).
-- Together with pn_subset_val this gives pn(V) = pn(τ) for values.
lemma pnTy_sub_pnChoreo
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hM : TypedC F D Θ Γ M T ē) :
    pnTy T ⊆ pnChoreo Γ M := by
  induction hM with
  | com Θ Γ p q α hp hq =>
    intro x hx; simp [pnTy, pnEffSet] at hx; simp [pnChoreo, pnVal]; tauto
  | sel Θ Γ p q l m t ē hp hq hm ih =>
    exact ih.trans (by simp only [pnChoreo]; exact Finset.subset_union_right)
  | var Θ Γ x t hLookup hp => simp [pnChoreo, pnVal, hLookup]
  | const Θ Γ c p hp => simp [pnChoreo, pnVal, pnTy]
  | abs Θ Γ t t' ps ē body hBody hNodup hPn hTP ih =>
    simp only [pnChoreo, pnVal]
    intro x hx
    simp only [pnTy, Finset.mem_union] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hTP (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (ih hx)
    · exact hTP (Finset.mem_union_right _ hx)
  | app Θ Γ v m t t' ps ē₁ ē hv _ hm ihv ihm =>
    simp only [pnChoreo] at ihv ⊢
    refine Finset.Subset.trans ?_ (ihv.trans Finset.subset_union_left)
    simp only [pnTy]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    simp only [pnChoreo]
    exact ihm1.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
    simp only [pnChoreo]; exact ihm2.trans Finset.subset_union_right
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
    have hwf := hWFD.2 ⟨f, qs, t, ē, body⟩ hDef
    simp only [WFProcDef] at hwf
    simp only [pnChoreo]
    exact procsub_in_ty qs ps t hLen hwf.2.2.2.1
  | handle Θ Γ m h t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm hTT ihEff ihRet ihm =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    cases h with
    | mk eff tx tk be tr br =>
      simp only [pnChoreo, pnCHandler]
      simp only [CHandler.retVarTy, CHandler.retBody] at ihRet
      exact ihRet.trans Finset.subset_union_right |>.trans Finset.subset_union_right
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    obtain ⟨_, _, hRetPn⟩ := hWFF.2 sig hSig
    simp only [pnChoreo, pnEff]
    exact (procsub_in_ty sig.params eff.params sig.retType hLen.symm hRetPn.1).trans
      Finset.subset_union_left
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ih =>
    rw [← hTySub.pnTy_eq]; exact ih

-- TypedC.pnVal_eq_pnTy: a value mentions exactly the participants of its type.
lemma TypedC.pnVal_eq_pnTy
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hV : TypedC F D Θ Γ (.val V) τ ē) :
    pnVal Γ V = pnTy τ :=
  Finset.Subset.antisymm (pn_subset_val F D hWFF hWFD _ _ _ _ _ hV)
    (by simpa only [pnChoreo] using pnTy_sub_pnChoreo hWFF hWFD hV)

mutual

lemma weakening_pn_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (M : Choreo) :
    pnChoreo (Γ' ++ Γ) M = pnChoreo (Γ' ++ Δ ++ Γ) (shiftChoreo Γ'.length Δ.length M) := by
  cases M with
  | val V => exact weakening_pn_val F D Θ Γ Δ Γ' V
  | app v m =>
    have hPnM1 := weakening_pn_val F D Θ Γ Δ Γ' v
    have hPnM2 := weakening_pn_choreo F D Θ Γ Δ Γ' m
    simp only [shiftChoreo, pnChoreo, hPnM1, hPnM2]
  | ite p m m1 m2 =>
    have hPnM := weakening_pn_choreo F D Θ Γ Δ Γ' m
    have hPnM1 := weakening_pn_choreo F D Θ Γ Δ Γ' m1
    have hPnM2 := weakening_pn_choreo F D Θ Γ Δ Γ' m2
    simp only [shiftChoreo, pnChoreo, hPnM, hPnM1, hPnM2]
  | letIn t m1 m2 =>
    have hPnM1 := weakening_pn_choreo F D Θ Γ Δ Γ' m1
    have hPnM2 := weakening_pn_choreo F D Θ Γ Δ (t :: Γ') m2
    simp at hPnM2
    simp [shiftChoreo, pnChoreo, hPnM1, hPnM2]
  | select p q l m =>
    have hPnM := weakening_pn_choreo F D Θ Γ Δ Γ' m
    simp only [shiftChoreo, pnChoreo, hPnM]
  | handle m h =>
    cases h with
    | mk eff effVarTy contVarTy effBody retVarTy retBody =>
      have hPnM := weakening_pn_choreo F D Θ Γ Δ Γ' m
      have hPnEffBody := weakening_pn_choreo F D Θ Γ Δ (contVarTy :: effVarTy :: Γ') effBody
      have hPnRetBody := weakening_pn_choreo F D Θ Γ Δ (retVarTy :: Γ') retBody
      simp at hPnEffBody hPnRetBody
      simp [pnChoreo, pnCHandler, shiftChoreo, shiftCHandler, hPnM, hPnEffBody, hPnRetBody]
  | raise eff v =>
    have hPnV := weakening_pn_val F D Θ Γ Δ Γ' v
    simp only [shiftChoreo, pnChoreo, hPnV]
  | call f ps => simp [shiftChoreo, pnChoreo]

lemma weakening_pn_val
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (V : Val) :
    pnVal (Γ' ++ Γ) V = pnVal (Γ' ++ Δ ++ Γ) (shiftVal Γ'.length Δ.length V) := by
  cases V with
  | const c p => simp [pnVal, shiftVal]
  | com p q => simp [pnVal, shiftVal]
  | lam t m =>
    have hPnM := weakening_pn_choreo F D Θ Γ Δ (t :: Γ') m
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
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (h : CHandler) :
    pnCHandler (Γ' ++ Γ) h = pnCHandler (Γ' ++ Δ ++ Γ) (shiftCHandler Γ'.length Δ.length h) := by
  cases h with
  | mk eff effVarTy contVarTy effBody retVarTy retBody =>
    have hPnEffBody := weakening_pn_choreo F D Θ Γ Δ (contVarTy :: effVarTy :: Γ') effBody
    have hPnRetBody := weakening_pn_choreo F D Θ Γ Δ (retVarTy :: Γ') retBody
    simp at hPnEffBody hPnRetBody
    simp [pnCHandler, shiftCHandler, hPnEffBody, hPnRetBody]

theorem TkTight.shift (F : List CEffSig) (D : List CProcDef) (Θ : PCtx)
    {Γ Δ Γ' : TyCtx} {h : CHandler} (hT : TkTight (Γ' ++ Γ) h) :
    TkTight (Γ' ++ Δ ++ Γ) (shiftCHandler Γ'.length Δ.length h) := by
  cases h with
  | mk eff tx tk be tr br =>
    have h1 := weakening_pn_choreo F D Θ Γ Δ
      ((CHandler.mk eff tx tk be tr br).contStub :: tx :: Γ') be
    have h2 := weakening_pn_choreo F D Θ Γ Δ (tr :: Γ') br
    simp only [List.cons_append, List.length_cons] at h1 h2
    simp only [TkTight, shiftCHandler, CHandler.contStub, CHandler.contVarTy, CHandler.eff,
      CHandler.effVarTy, CHandler.effBody, CHandler.retVarTy, CHandler.retBody] at hT h1 ⊢
    rw [← h1, ← h2]; exact hT

end Choreff.Choreo
