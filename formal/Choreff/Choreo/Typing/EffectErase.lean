import Choreff.Choreo.Typing.PNames

/-!
# Effect erasure

Removing a handled effect from a typing (`typeEffectErase`, `TypedC.effectErase_strong`).
-/

namespace Choreff.Choreo

-- When eff ∈ ē, pnEff eff ∪ pnEffSet(erased ē) = pnEffSet ē.
private lemma pnEffSet_erase_split (eff : Effect) (ē : List Effect) (hIn : eff ∈ ē) :
    pnEff eff ∪ pnEffSet (eraseEffSet eff ē) = pnEffSet ē := by
  ext p; simp only [Finset.mem_union, pnEffSet_mem_iff, eraseEffSet, List.mem_filter,
    decide_eq_true_eq, ne_eq]
  constructor
  · rintro (hp | ⟨e, ⟨he, _⟩, hpe⟩)
    · exact ⟨eff, hIn, hp⟩
    · exact ⟨e, he, hpe⟩
  · rintro ⟨e, he, hpe⟩
    by_cases h : e = eff
    · exact Or.inl (h ▸ hpe)
    · exact Or.inr ⟨e, ⟨he, h⟩, hpe⟩

lemma effSetNodup_eraseEffSet (eff : Effect) :
    EffSetNodup ē → EffSetNodup (eraseEffSet eff ē) := by
  intro hNodup; simp only [eraseEffSet, EffSetNodup]
  intro e he
  exact hNodup e (List.mem_of_mem_filter he)

-- pnEffSet_eraseEffSet_subset: filter shrinks the pnEffSet.
lemma pnEffSet_eraseEffSet_subset (eff : Effect) (ē : List Effect) :
    pnEffSet (eraseEffSet eff ē) ⊆ pnEffSet ē := by
  intro p hp; rw [pnEffSet_mem_iff] at hp ⊢
  obtain ⟨e, he, hpe⟩ := hp; exact ⟨e, (List.mem_filter.mp he).1, hpe⟩

-- pnTy_eraseEffTy_eq: erasing an effect preserves pnTy exactly.
-- This holds because removing eff from ē is compensated by adding eff.params to ps.
lemma pnTy_eraseEffTy_eq (eff : Effect) (τ : Ty) :
    pnTy (eraseEffTy eff τ) = pnTy τ := by
  induction τ with
  | baseat α p => simp [eraseEffTy]
  | arrow t1 ps ē t2 ih1 ih2 =>
    simp only [eraseEffTy, pnTy]
    rw [ih1, ih2]
    split_ifs with hIn
    · -- eff ∈ ē: ps grows by eff.params, ē shrinks by pnEff eff; they cancel.
      rw [List.toFinset_append, ← pnEffSet_erase_split eff ē hIn, pnEff]
      ext p; simp only [Finset.mem_union]; tauto
    · -- eff ∉ ē: ps unchanged, eraseEffSet eff ē = ē.
      have hId : eraseEffSet eff ē = ē := by
        simp only [eraseEffSet]
        exact List.filter_eq_self.mpr (fun e he => by
          simp only [decide_eq_true_eq, ne_eq]; exact fun h => hIn (h ▸ he))
      rw [hId]

-- tySub_eraseEffTy: TySub is monotone with respect to eraseEffTy.
-- NOTE: statement updated for new TySub Θ; proof needs:
--   baseat case: TySub.baseat α p h_mem (h_mem from induction)
--   arrow case: hTheta needs rw [pnTy_eraseEffTy_eq]; EffSet.sub needs triple form using
--     pnEffSet_eraseEffSet_subset for the pn-bounds and list filter for the subset.
private lemma tySub_eraseEffTy {Θ : PCtx} (eff : Effect) (t₁ t₂ : Ty) (h : TySub Θ t₁ t₂) :
    TySub Θ (eraseEffTy eff t₁) (eraseEffTy eff t₂) := by
  induction h with
  | baseat α p hp => exact TySub.baseat α p hp
  | arrow t1 t1' t2 t2' ps ps' e1 e2 hd1 ho1 hPn hPn2 hEff hPt ih1 ih2 =>
    simp only [eraseEffTy]
    refine TySub.arrow _ _ _ _ _ _ _ _ ih1 ih2 ?_ ?_ ?_ ?_
    · -- pnTy preserved: erased source = original source ⊆ original target = erased target.
      calc pnTy (eraseEffTy eff (t1.arrow ps e1 t1'))
          = pnTy (t1.arrow ps e1 t1')   := pnTy_eraseEffTy_eq eff _
        _ ⊆ pnTy (t2.arrow ps' e2 t2') := hPn
        _ = pnTy (eraseEffTy eff (t2.arrow ps' e2 t2')) := (pnTy_eraseEffTy_eq eff _).symm
    · change pnTy (eraseEffTy eff (t2.arrow ps' e2 t2')) ⊆ Θ
      rw [pnTy_eraseEffTy_eq]; exact hPn2
    · exact ⟨Finset.Subset.trans (pnEffSet_eraseEffSet_subset eff e2) hEff.1,
             fun x hx => List.mem_filter.mpr
               ⟨hEff.2.1 (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩, effSetNodup_eraseEffSet eff hEff.2.2⟩
    · calc pnTy (eraseEffTy eff (t2.arrow ps' e2 t2'))
          = pnTy (t2.arrow ps' e2 t2')   := pnTy_eraseEffTy_eq eff _
        _ ⊆ pnTy (t1.arrow ps e1 t1') := hPt
        _ = pnTy (eraseEffTy eff (t1.arrow ps e1 t1')) := (pnTy_eraseEffTy_eq eff _).symm

-- Helper: when pnEffSet ē ⊊ eff.params, eff ∉ ē and eraseEffSet eff ē = ē.
private lemma eraseEffSet_id_of_pn_strict
    (eff : Effect) (ē : List Effect)
    (hSub : pnEffSet ē ⊆ eff.params.toFinset) (hNe : pnEffSet ē ≠ eff.params.toFinset) :
    eff ∉ ē ∧ eraseEffSet eff ē = ē := by
  have hNotIn : eff ∉ ē := fun hIn =>
    hNe (Finset.Subset.antisymm hSub (fun p hp => by
      rw [pnEffSet_mem_iff]; exact ⟨eff, hIn, hp⟩))
  exact ⟨hNotIn, by
    simp only [eraseEffSet]
    exact List.filter_eq_self.mpr (fun e he => by
      simp only [decide_eq_true_eq, ne_eq]
      exact fun h => hNotIn (h ▸ he))⟩

-- typeEffectErase: eraseEffTy is the identity when pnTy τ ⊊ eff.params.
lemma typeEffectErase
    (eff : Effect) (τ : Ty)
    (hPnτ : pnTy τ ⊆ eff.params.toFinset ∧ pnTy τ ≠ eff.params.toFinset) :
    eraseEffTy eff τ = τ := by
  induction τ with
  | baseat α p => simp [eraseEffTy]
  | arrow t1 ps ē t2 ih1 ih2 =>
    simp [pnTy] at hPnτ
    obtain ⟨hAll, hAllNe⟩ := hPnτ
    have hStrict : ∀ S, S ⊆ ps.toFinset ∪ (pnTy t1 ∪ (pnTy t2 ∪ pnEffSet ē)) →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hAll,
        fun heq => hAllNe (Finset.Subset.antisymm hAll (heq ▸ hS))⟩
    have hPnT1 := hStrict (pnTy t1)
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
    have hPnT2 := hStrict (pnTy t2)
      (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
        Finset.subset_union_right)
    have hPnē := hStrict (pnEffSet ē)
      (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)
        Finset.subset_union_right)
    obtain ⟨hEffNotIn, hEraseId⟩ := eraseEffSet_id_of_pn_strict eff ē hPnē.1 hPnē.2
    simp only [eraseEffTy, if_neg hEffNotIn, ih1 hPnT1, ih2 hPnT2, hEraseId]

-- TypedC.effectErase_strong
-- Simultaneously erase an effect from both the type and the effect set.
-- The new pn-preserving eraseEffTy makes the app and sub cases provable without sorry.
lemma TypedC.effectErase_strong
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : WFTyCtx Γ)
    (hM  : TypedC F D Θ Γ M τ ē)
    (hPn : pnChoreo Γ M ⊆ eff.params.toFinset ∧ pnChoreo Γ M ≠ eff.params.toFinset) :
    TypedC F D Θ Γ M (eraseEffTy eff τ) (eraseEffSet eff ē) := by
  revert hPn
  induction hM with
  | com Θ Γ p q c hp hq =>
    intro _; simp [eraseEffSet, eraseEffTy]; exact TypedC.com Θ Γ p q c hp hq
  | const Θ Γ c p hp =>
    intro _; simp [eraseEffSet, eraseEffTy]; exact TypedC.const Θ Γ c p hp
  | var Θ Γ x t hIn hPn' =>
    intro hPn
    simp only [eraseEffSet]
    have hPnT : pnTy t ⊆ eff.params.toFinset ∧ pnTy t ≠ eff.params.toFinset := by
      simp only [pnChoreo, pnVal, hIn] at hPn; exact hPn
    rw [typeEffectErase eff t hPnT]
    exact TypedC.var Θ Γ x t hIn hPn'
  | raise Θ Γ sig eff' v hSig hName hLen hNd hPs hv ihv =>
    intro hPn
    -- eff'.params ⊆ pn(raise eff' v), so both the result type and the effect set
    -- sit strictly inside eff.params and neither erasure does anything.
    have hEffSub : eff'.params.toFinset ⊆ pnChoreo Γ (.raise eff' v) := by
      simp only [pnChoreo, pnEff]; exact Finset.subset_union_left
    have hStrict : ∀ S, S ⊆ pnChoreo Γ (Choreo.raise eff' v) →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hPn.1,
        fun heq => hPn.2 (Finset.Subset.antisymm hPn.1 (heq ▸ hS))⟩
    have hWFsig := hWFF.2 sig hSig
    have hPnRet := hStrict (pnTy (substPNamesTy sig.params eff'.params sig.retType))
      (Finset.Subset.trans
        (procsub_in_ty sig.params eff'.params sig.retType hLen.symm hWFsig.2.2.1) hEffSub)
    have hPnRow := hStrict (pnEffSet [eff'])
      (by simpa only [pnEffSet, List.foldl, Finset.empty_union, pnEff] using hEffSub)
    obtain ⟨-, hRow⟩ := eraseEffSet_id_of_pn_strict eff [eff'] hPnRow.1 hPnRow.2
    rw [hRow, typeEffectErase eff _ hPnRet]
    exact TypedC.raise Θ Γ sig eff' v hSig hName hLen hNd hPs hv
  | abs Θ Γ t t' ps ē body hBody hNodup hPnTy hTP ihBody =>
    intro hPn
    simp [pnChoreo, pnVal] at hPn
    simp [eraseEffSet]
    have hTP' : (if eff ∈ ē then ps ++ eff.params else ps).toFinset ∪ pnEffSet (eraseEffSet eff ē)
        ⊆ pnTy t ∪ pnChoreo (t :: Γ) body := by
      refine Finset.union_subset ?_ ((pnEffSet_eraseEffSet_subset eff ē).trans
        (Finset.subset_union_right.trans hTP))
      split_ifs with hIn
      · rw [List.toFinset_append]
        refine Finset.union_subset (Finset.subset_union_left.trans hTP)
          (Finset.Subset.trans ?_ (Finset.subset_union_right.trans hTP))
        intro x hx; rw [pnEffSet_mem_iff]; exact ⟨eff, hIn, hx⟩
      · exact Finset.subset_union_left.trans hTP
    -- pnTy t ⊊ eff.params (since pnTy t ⊆ union ⊊ eff.params, and if pnTy t = eff.params then union ⊇ eff.params)
    have hPnT : pnTy t ⊆ eff.params.toFinset ∧ pnTy t ≠ eff.params.toFinset :=
      ⟨Finset.Subset.trans Finset.subset_union_left hPn.1,
       fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ Finset.subset_union_left))⟩
    have ht_eq : eraseEffTy eff t = t := typeEffectErase eff t hPnT
    have hPnBody : pnChoreo (t :: Γ) body ⊆ eff.params.toFinset ∧ pnChoreo (t :: Γ) body ≠ eff.params.toFinset :=
      ⟨Finset.Subset.trans Finset.subset_union_right hPn.1,
       fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ Finset.subset_union_right))⟩
    have hPnEq : pnTy (eraseEffTy eff (t.arrow ps ē t')) = pnTy (t.arrow ps ē t') :=
      pnTy_eraseEffTy_eq eff _
    have hEraseEq : eraseEffTy eff (t.arrow ps ē t') =
        t.arrow (if eff ∈ ē then ps ++ eff.params else ps) (eraseEffSet eff ē) (eraseEffTy eff t') := by
      simp only [eraseEffTy, ht_eq]
    have hPnEq' : pnTy (t.arrow (if eff ∈ ē then ps ++ eff.params else ps) (eraseEffSet eff ē) (eraseEffTy eff t')) =
        pnTy (t.arrow ps ē t') := by rw [← hEraseEq]; exact hPnEq
    rw [hEraseEq]
    apply TypedC.abs
    · rw [hPnEq']; exact ihBody (by simp; exact ⟨hNodup, hΓ⟩) hPnBody
    · exact hNodup
    · rw [hPnEq']; exact hPnTy
    · exact hTP'
  | app Θ Γ v m t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    intro hPn
    simp only [pnChoreo] at hPn
    have hS : ∀ S, S ⊆ pnVal Γ v ∪ pnChoreo Γ m →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hPn.1,
        fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hS))⟩
    -- IH gives m1 : eraseEffTy eff (t.arrow ps ē t') | eraseEffSet eff ē.
    -- With the new definition, the inner arrow effect matches the outer, so TypedC.app applies.
    exact TypedC.app Θ Γ v m (eraseEffTy eff t) (eraseEffTy eff t') _ (eraseEffSet eff ē₁) (eraseEffSet eff ē)
      (ihm1 hΓ (hS _ Finset.subset_union_left))
      (fun x hx => List.mem_filter.mpr ⟨hē₁ (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩)
      (ihm2 hΓ (hS _ Finset.subset_union_right))
  | ite Θ Γ m mt me p t ē hp hm hmt hme ihm ihmt ihme =>
    intro hPn
    simp only [pnChoreo] at hPn
    -- pnChoreo Γ (.ite p m mt me) = {p} ∪ pnChoreo Γ m ∪ pnChoreo Γ mt ∪ pnChoreo Γ me
    have hS : ∀ S, S ⊆ {p} ∪ pnChoreo Γ m ∪ pnChoreo Γ mt ∪ pnChoreo Γ me →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hPn.1,
        fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hS))⟩
    exact TypedC.ite Θ Γ m mt me p (eraseEffTy eff t) (eraseEffSet eff ē) hp
      (ihm hΓ (hS _ (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) Finset.subset_union_left)))
      (ihmt hΓ (hS _ (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)))
      (ihme hΓ (hS _ Finset.subset_union_right))
  | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
    intro hPn
    simp only [pnChoreo] at hPn
    have hS : ∀ S, S ⊆ pnTy t1 ∪ pnChoreo Γ m1 ∪ pnChoreo (t1 :: Γ) m2 →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hPn.1,
        fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hS))⟩
    have hPnT1 := hS (pnTy t1)
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
    have hm1' : TypedC F D Θ Γ m1 t1 (eraseEffSet eff ē) := by
      have := ihm1 hΓ (hS _ (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left))
      rwa [typeEffectErase eff t1 hPnT1] at this
    have hWFm1 := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm1 hΓ
    exact TypedC.letIn Θ Γ t1 (eraseEffTy eff t2) m1 m2 (eraseEffSet eff ē)
      hm1' (ihm2 (by simp; exact ⟨hWFm1.1, hΓ⟩) (hS _ Finset.subset_union_right))
  | sel Θ Γ p q l m t ē hp hq hm ihm =>
    intro hPn
    simp only [pnChoreo] at hPn
    have hS : ∀ S, S ⊆ {p, q} ∪ pnChoreo Γ m →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hPn.1,
        fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hS))⟩
    exact TypedC.sel Θ Γ p q l m (eraseEffTy eff t) (eraseEffSet eff ē) hp hq
      (ihm hΓ (hS _ Finset.subset_union_right))
  | sub Θ Γ m t t' ē1 ē2 hInner hTySub hEffSub ih =>
    intro hPn
    -- NOTE: needs tySub_eraseEffTy {Θ} and EffSet.sub triple for eraseEffSet.
    exact TypedC.sub Θ Γ m (eraseEffTy eff t) (eraseEffTy eff t') _ _
      (ih hΓ hPn)
      (tySub_eraseEffTy eff t t' hTySub)
      ⟨Finset.Subset.trans (pnEffSet_eraseEffSet_subset eff ē2) hEffSub.1,
       fun x hx => List.mem_filter.mpr ⟨hEffSub.2.1 (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩, effSetNodup_eraseEffSet eff hEffSub.2.2⟩
  | call Θ Γ f ps qs t ē body hDef hLen hNd hPs =>
    intro hPn
    simp only [pnChoreo] at hPn
    have hWFD' := hWFD.2 _ hDef
    simp [WFProcDef] at hWFD'
    obtain ⟨-, -, -, hPnT, hPnE⟩ := hWFD'
    -- pnTy/pnEffSet of the substituted forms land in ps.toFinset ⊊ eff.params.toFinset
    have hPnSubT : pnTy (substPNamesTy qs ps t) ⊆ ps.toFinset :=
      procsub_in_ty qs ps t hLen hPnT
    have hPnSubE : pnEffSet (substPNamesEffSet qs ps ē) ⊆ ps.toFinset :=
      procsub_in_effrow qs ps ē hLen hPnE.1
    have hNeT : pnTy (substPNamesTy qs ps t) ≠ eff.params.toFinset :=
      fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hPnSubT))
    have hNeE : pnEffSet (substPNamesEffSet qs ps ē) ≠ eff.params.toFinset :=
      fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hPnSubE))
    rw [typeEffectErase eff _ ⟨Finset.Subset.trans hPnSubT hPn.1, hNeT⟩,
        (eraseEffSet_id_of_pn_strict eff _ (Finset.Subset.trans hPnSubE hPn.1) hNeE).2]
    exact TypedC.call Θ Γ f ps qs t ē body hDef hLen hNd hPs
  | handle Θ Γ m h t ē rs sig hSig hName hLen hNd hT1 hTk hScope hEff hRet hm hTT ihm ihEff ihRet =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    intro hPn;
    simp only [pnChoreo] at hPn
    cases h with
    | mk eff' tx tk body_eff tr body_ret =>
      simp only [CHandler.eff, CHandler.effVarTy, CHandler.retVarTy, CHandler.contVarTy, CHandler.effBody, CHandler.retBody] at *
      simp only [pnCHandler] at *
      -- pnTy tk ⊊ eff.params (tk appears directly in pnChoreo Γ (handle ...))
      have hPnTkSub : pnTy tk ⊆
          pnChoreo Γ m ∪ (pnEff eff' ∪ pnTy tx ∪ pnTy tk ∪ pnChoreo (tk :: tx :: Γ) body_eff ∪ pnTy tr ∪ pnChoreo (tr :: Γ) body_ret) := by
        intro p hp; simp only [Finset.mem_union]; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hp))))
      have hPnTk : pnTy tk ⊆ eff.params.toFinset ∧ pnTy tk ≠ eff.params.toFinset :=
        ⟨Finset.Subset.trans hPnTkSub hPn.1,
         fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hPnTkSub))⟩
      -- pnTy t and pnEffSet ē are both subsets of pnTy tk (from hTk)
      have hPnTsub : pnTy t ⊆ pnTy tk := by
        rw [hTk]; simp only [pnTy]
        exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
      have hPnEsub : pnEffSet ē ⊆ pnTy tk := by
        rw [hTk]; simp only [pnTy]; exact Finset.subset_union_right
      -- Both are strict subsets of eff.params.toFinset
      have hPnT : pnTy t ⊆ eff.params.toFinset ∧ pnTy t ≠ eff.params.toFinset :=
        ⟨Finset.Subset.trans hPnTsub hPnTk.1,
         fun h => hPnTk.2 (Finset.Subset.antisymm hPnTk.1 (h ▸ hPnTsub))⟩
      have hPnE : pnEffSet ē ⊆ eff.params.toFinset ∧ pnEffSet ē ≠ eff.params.toFinset :=
        ⟨Finset.Subset.trans hPnEsub hPnTk.1,
         fun h => hPnTk.2 (Finset.Subset.antisymm hPnTk.1 (h ▸ hPnEsub))⟩
      -- Erasure is the identity on t and ē, so the goal reduces to the original typing
      rw [typeEffectErase eff t hPnT,
          (eraseEffSet_id_of_pn_strict eff ē hPnE.1 hPnE.2).2]
      exact TypedC.handle_qs Θ Γ m (.mk eff' tx tk body_eff tr body_ret) t ē qs rs sig
        hSig hName hSigPs hLen hNd hT1 hTk hIn hTkPn hEff hRet hm hTT

-- ─── Preservation ────────────────────────────────────────────────────────────

end Choreff.Choreo
