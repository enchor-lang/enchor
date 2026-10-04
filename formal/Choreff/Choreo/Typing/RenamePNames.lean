import Choreff.Choreo.Typing

/-!
# Process-name substitution

Renaming process names (`substPNames`) preserves typing (`TypedC.substPNames`).
-/

namespace Choreff.Choreo

lemma procsub_in_p
    (qs ps : List PName) (p : PName) :
    p ∈ qs →
    ps.length = qs.length →
    substPName qs ps p ∈ ps := by
  intro hp hLen
  have hGetMem : ps.get ⟨qs.findIdx (· == p), by simp [hLen, hp]⟩ ∈ ps :=
    List.get_mem _ _
  have hEq : substPName qs ps p = ps.get ⟨qs.findIdx (· == p), by simp [hLen, hp]⟩ := by
    have hIdx : qs.findIdx (· == p) < ps.length := by
      simp [hLen, hp]
    simp [substPName, hIdx]
  exact hEq ▸ hGetMem

private lemma foldl_union_mem {α β : Type*} [DecidableEq α]
    (init : Finset α) (l : List β) (f : β → Finset α) (p : α) :
    p ∈ l.foldl (fun acc e => acc ∪ f e) init ↔ p ∈ init ∨ ∃ e ∈ l, p ∈ f e := by
  induction l generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨e', he', hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl rfl, h⟩
      · exact Or.inr ⟨e', Or.inr he', hp⟩
    · rintro (h | ⟨e', (rfl | he'), hp⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨e', he', hp⟩

lemma pnEffRow_mem_iff (ē : List Effect) (p : PName) :
    p ∈ pnEffRow ē ↔ ∃ e ∈ ē, p ∈ pnEff e := by
  unfold pnEffRow
  rw [foldl_union_mem]
  simp

lemma procsub_in_effrow
    (qs ps : List PName) (ē : List Effect) :
    ps.length = qs.length →
    pnEffRow ē ⊆ qs.toFinset →
    pnEffRow (substPNamesEffRow qs ps ē) ⊆ ps.toFinset := by
  intro hLen hPnContain p hp
  rw [pnEffRow_mem_iff] at hp
  obtain ⟨e', he'mem, hp'⟩ := hp
  simp only [substPNamesEffRow, List.mem_map] at he'mem
  obtain ⟨e, hemem, rfl⟩ := he'mem
  simp only [pnEff, substPNamesEffect, List.mem_toFinset, List.mem_map] at hp'
  obtain ⟨q, hqmem, rfl⟩ := hp'
  apply List.mem_toFinset.mpr
  apply procsub_in_p qs ps q _ hLen
  apply List.mem_toFinset.mp
  apply hPnContain
  exact (pnEffRow_mem_iff ē q).mpr ⟨e, hemem, by simp [pnEff, List.mem_toFinset, hqmem]⟩

lemma procsub_in_ty
    (qs ps : List PName) (t: Ty) :
    ps.length = qs.length →
    pnTy t ⊆ qs.toFinset →
    pnTy (substPNamesTy qs ps t) ⊆ ps.toFinset := by
  intro hLen hPnContain
  induction t with
  | baseat α p =>
    simp [pnTy, substPNamesTy]
    simp [pnTy] at hPnContain
    exact procsub_in_p qs ps p hPnContain hLen
  | arrow t1 ps' ē t2 iht1 iht2 =>
    simp only [pnTy, substPNamesTy]
    simp only [pnTy] at hPnContain
    have hPs'Contain : ps'.toFinset ⊆ qs.toFinset :=
      Finset.Subset.trans
        (Finset.Subset.trans
          (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
          Finset.subset_union_left) hPnContain
    have ht1Contain : pnTy t1 ⊆ qs.toFinset :=
      Finset.Subset.trans
        (Finset.Subset.trans
          (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
          Finset.subset_union_left) hPnContain
    have ht2Contain : pnTy t2 ⊆ qs.toFinset :=
      Finset.Subset.trans
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hPnContain
    have hParams : pnEffRow ē ⊆ qs.toFinset :=
      Finset.Subset.trans Finset.subset_union_right hPnContain
    have hPs' : (ps'.map (substPName qs ps)).toFinset ⊆ ps.toFinset := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p', hp'mem, rfl⟩ := hx
      exact List.mem_toFinset.mpr
        (procsub_in_p qs ps p'
          (List.mem_toFinset.mp (hPs'Contain (List.mem_toFinset.mpr hp'mem))) hLen)
    exact Finset.union_subset
      (Finset.union_subset
        (Finset.union_subset hPs' (iht1 ht1Contain))
        (iht2 ht2Contain))
      (procsub_in_effrow qs ps ē hLen hParams)

-- pnEff/pnTy/pnEffRow commute with substPName (image form).

-- substPName qs ps is injective on qs.toFinset (given qs.Nodup and ps.Nodup).
private lemma substPName_injOn (qs ps : List PName)
    (hPsNodup : ps.Nodup) (hLen : ps.length = qs.length) :
    ∀ p ∈ qs, ∀ q ∈ qs, substPName qs ps p = substPName qs ps q → p = q := by
  intro p hp q hq heq
  simp only [substPName] at heq
  set ip := qs.findIdx (· == p)
  set iq := qs.findIdx (· == q)
  have hip : ip < qs.length := List.findIdx_lt_length.mpr ⟨p, hp, by simp⟩
  have hiq : iq < qs.length := List.findIdx_lt_length.mpr ⟨q, hq, by simp⟩
  have hip' : ip < ps.length := hLen ▸ hip
  have hiq' : iq < ps.length := hLen ▸ hiq
  rw [show ps.getD ip p = ps[ip]'hip' from by simp [List.getD, List.getElem?_eq_getElem hip']] at heq
  rw [show ps.getD iq q = ps[iq]'hiq' from by simp [List.getD, List.getElem?_eq_getElem hiq']] at heq
  have hIdx : ip = iq := by
    have h := (hPsNodup.get_inj_iff (i := ⟨ip, hip'⟩) (j := ⟨iq, hiq'⟩)).mp
      (by simp [List.get_eq_getElem]; exact heq)
    exact congrArg Fin.val h
  have hp_eq : qs[ip]'hip = p :=
    beq_iff_eq.mp (@List.findIdx_getElem _ (· == p) qs hip)
  have hq_eq : qs[iq]'hiq = q :=
    beq_iff_eq.mp (@List.findIdx_getElem _ (· == q) qs hiq)
  have hGetEq : qs[ip]'hip = qs[iq]'hiq := by simp only [hIdx]
  exact hp_eq.symm.trans (hGetEq.trans hq_eq)

lemma pnEff_substPName (qs ps : List PName) (eff : Effect) :
    pnEff (substPNamesEffect qs ps eff) = (pnEff eff).image (substPName qs ps) := by
  simp only [pnEff, substPNamesEffect]
  ext p; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

lemma pnEffRow_substPNames (qs ps : List PName) (ē : List Effect) :
    pnEffRow (substPNamesEffRow qs ps ē) = (pnEffRow ē).image (substPName qs ps) := by
  ext p
  simp only [Finset.mem_image, pnEffRow_mem_iff, substPNamesEffRow, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, hmem, rfl⟩, hp⟩
    rw [pnEff_substPName] at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, ⟨e, hmem, hq⟩, rfl⟩
  · rintro ⟨q, ⟨e, hmem, hq⟩, rfl⟩
    exact ⟨substPNamesEffect qs ps e, ⟨e, hmem, rfl⟩,
           pnEff_substPName qs ps e ▸ Finset.mem_image_of_mem _ hq⟩

lemma effRowNodup_substPNames (qs ps : List PName) (ē : List Effect)
    (hpsNodup : ps.Nodup) (hLen : ps.length = qs.length) (hSub : pnEffRow ē ⊆ qs.toFinset) :
    EffRowNodup ē → EffRowNodup (substPNamesEffRow qs ps ē) := by
  intro hNodup
  simp only [EffRowNodup, substPNamesEffRow]
  induction ē with
  | nil => simp
  | cons e es ih =>
    have heSub : pnEff e ⊆ qs.toFinset := fun x hx =>
      hSub ((pnEffRow_mem_iff (e :: es) x).mpr ⟨e, List.mem_cons_self, hx⟩)
    have hesSub : pnEffRow es ⊆ qs.toFinset := fun x hx =>
      hSub ((pnEffRow_mem_iff (e :: es) x).mpr
        (let ⟨e', he'mem, hpe'⟩ := (pnEffRow_mem_iff es x).mp hx
         ⟨e', List.mem_cons_of_mem e he'mem, hpe'⟩))
    have heNodup : e.params.Nodup := hNodup e List.mem_cons_self
    have hesNodup : EffRowNodup es := fun e' he' => hNodup e' (List.mem_cons_of_mem e he')
    rw [List.map_cons]
    intro e_1 he_1
    rw [List.mem_cons] at he_1
    rcases he_1 with rfl | hmem
    · show (substPNamesEffect qs ps e).params.Nodup
      simp only [substPNamesEffect]
      exact heNodup.map_on (fun x hx y hy hxy =>
        substPName_injOn qs ps hpsNodup hLen x
          (List.mem_toFinset.mp (heSub (List.mem_toFinset.mpr hx))) y
          (List.mem_toFinset.mp (heSub (List.mem_toFinset.mpr hy))) hxy)
    · exact ih hesSub hesNodup e_1 hmem

lemma TyEffNodup.substPNames (qs ps : List PName) (t : Ty)
    (hpsNodup : ps.Nodup) (hLen : ps.length = qs.length) (hSub : pnTy t ⊆ qs.toFinset) :
    TyEffNodup t → TyEffNodup (substPNamesTy qs ps t) := by
  intro hNodup
  induction t with
  | baseat α p => simp [TyEffNodup, substPNamesTy]
  | arrow t1 ps' ē t2 iht1 iht2 =>
    simp only [TyEffNodup, substPNamesTy]
    simp [TyEffNodup] at hNodup
    simp [pnTy] at hSub
    exact ⟨effRowNodup_substPNames qs ps ē hpsNodup hLen
      (Finset.Subset.trans (Finset.subset_union_right) (Finset.Subset.trans (Finset.subset_union_right) (Finset.Subset.trans (Finset.subset_union_right) hSub)))
      hNodup.1,
      iht1 (Finset.Subset.trans (Finset.subset_union_left) (Finset.Subset.trans (Finset.subset_union_right) hSub)) hNodup.2.1,
      iht2 (Finset.Subset.trans (Finset.subset_union_left) (Finset.Subset.trans (Finset.subset_union_right) (Finset.Subset.trans (Finset.subset_union_right) hSub))) hNodup.2.2⟩

lemma pnTy_substPNames (qs ps : List PName) (t : Ty)
    -- (hqsNodup : qs.Nodup) (hpsNodup : ps.Nodup) (hLen : ps.length = qs.length)
    :
    pnTy (substPNamesTy qs ps t) = (pnTy t).image (substPName qs ps) := by
  induction t with
  | baseat α p => simp [pnTy, substPNamesTy, Finset.image_singleton]
  | arrow t1 pnames ē t2 ih1 ih2 =>
    simp only [pnTy, substPNamesTy]
    rw [ih1, ih2, pnEffRow_substPNames]
    have hmapFinset : (pnames.map (substPName qs ps)).toFinset = pnames.toFinset.image (substPName qs ps) := by
      ext x; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    rw [hmapFinset, ← Finset.image_union, ← Finset.image_union, ← Finset.image_union]

-- Process-name substitution preserves TySub.
lemma TySub.substPNames (qs ps : List PName) {Θ : PCtx} {t1 t2 : Ty} (h : TySub Θ t1 t2)
    (hpsNodup : ps.Nodup) (hLen : ps.length = qs.length) (hSub : Θ ⊆ qs.toFinset) :
    TySub (Θ.image (substPName qs ps)) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) := by
  induction h with
  | baseat α p hp =>
    exact TySub.baseat α (substPName qs ps p) (Finset.mem_image_of_mem _ hp)
  | arrow a a' b b' pa pa' ea eb _ _ hpn hTheta heff hpt ih_d ih_o =>
    simp only [substPNamesTy]
    apply TySub.arrow
    · exact ih_d
    · exact ih_o
    · show pnTy (substPNamesTy qs ps (a.arrow pa ea a')) ⊆ pnTy (substPNamesTy qs ps (b.arrow pa' eb b'))
      rw [pnTy_substPNames, pnTy_substPNames]
      exact Finset.image_subset_image hpn
    · show pnTy (substPNamesTy qs ps (b.arrow pa' eb b')) ⊆ Θ.image (substPName qs ps)
      rw [pnTy_substPNames]
      exact Finset.image_subset_image hTheta
    · refine ⟨?_, ?_, ?_⟩
      · rw [pnEffRow_substPNames]; exact Finset.image_subset_image heff.1
      · intro e he
        simp only [substPNamesEffRow, List.mem_map] at he ⊢
        obtain ⟨e', he'mem, rfl⟩ := he
        exact ⟨e', heff.2.1 he'mem, rfl⟩
      · exact effRowNodup_substPNames qs ps eb hpsNodup hLen (Finset.Subset.trans heff.1 hSub) heff.2.2
    · show pnTy (substPNamesTy qs ps (b.arrow pa' eb b')) ⊆ pnTy (substPNamesTy qs ps (a.arrow pa ea a'))
      rw [pnTy_substPNames, pnTy_substPNames]
      exact Finset.image_subset_image hpt

-- substPName qs ps commutes with a further substitution when the argument is in qs'.
private lemma substPName_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) {p : PName} (hp : p ∈ qs') :
    substPName qs ps (substPName qs' ps' p) = substPName qs' (ps'.map (substPName qs ps)) p := by
  unfold substPName
  have hi : qs'.findIdx (· == p) < qs'.length := List.findIdx_lt_length.mpr ⟨p, hp, by simp⟩
  have hi' : qs'.findIdx (· == p) < ps'.length := hLen' ▸ hi
  rw [show ps'.getD (qs'.findIdx (· == p)) p = ps'[qs'.findIdx (· == p)]'hi' from
    by simp [List.getD, List.getElem?_eq_getElem hi']]
  simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi']

-- substPNamesEffect commutes: applying outer qs/ps after inner qs'/ps' equals
-- applying qs'/ps'' where ps'' = ps'.map (substPName qs ps), when pnEff e ⊆ qs'.toFinset.
private lemma substPNamesEffect_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (e : Effect)
    (hpnEff : pnEff e ⊆ qs'.toFinset) :
    substPNamesEffect qs ps (substPNamesEffect qs' ps' e) =
    substPNamesEffect qs' (ps'.map (substPName qs ps)) e := by
  simp only [substPNamesEffect, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hpmem
  apply substPName_comm _ _ _ _ hLen'
  exact List.mem_toFinset.mp (hpnEff (by simp [pnEff, List.mem_toFinset, hpmem]))

-- substPNamesEffRow commutes when pnEffRow ē ⊆ qs'.toFinset.
private lemma substPNamesEffRow_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (ē : List Effect)
    (hpnEffRow : pnEffRow ē ⊆ qs'.toFinset) :
    substPNamesEffRow qs ps (substPNamesEffRow qs' ps' ē) =
    substPNamesEffRow qs' (ps'.map (substPName qs ps)) ē := by
  simp only [substPNamesEffRow, List.map_map]
  apply List.map_congr_left
  intro e hemem
  apply substPNamesEffect_comm _ _ _ _ hLen'
  intro p hp
  exact hpnEffRow ((pnEffRow_mem_iff ē p).mpr ⟨e, hemem, hp⟩)

-- substPNamesTy commutes when pnTy t ⊆ qs'.toFinset.
private lemma substPNamesTy_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (t : Ty)
    (hpnTy : pnTy t ⊆ qs'.toFinset) :
    substPNamesTy qs ps (substPNamesTy qs' ps' t) =
    substPNamesTy qs' (ps'.map (substPName qs ps)) t := by
  induction t with
  | baseat α p =>
    simp only [pnTy, Finset.singleton_subset_iff] at hpnTy
    simp only [substPNamesTy]
    congr 1
    exact substPName_comm qs ps qs' ps' hLen' (List.mem_toFinset.mp hpnTy)
  | arrow t1 pnames ē t2 ih1 ih2 =>
    simp only [pnTy, Finset.union_subset_iff] at hpnTy
    obtain ⟨⟨⟨hPnames, ht1⟩, ht2⟩, hEffRow⟩ := hpnTy
    simp only [substPNamesTy]
    rw [Ty.arrow.injEq]
    refine ⟨ih1 ht1, ?_, ?_, ih2 ht2⟩
    · simp only [List.map_map]
      apply List.map_congr_left
      intro p hpmem
      exact substPName_comm qs ps qs' ps' hLen'
        (List.mem_toFinset.mp (hPnames (List.mem_toFinset.mpr hpmem)))
    · exact substPNamesEffRow_comm qs ps qs' ps' hLen' ē hEffRow

-- ─── `pn` commutes with renaming ─────────────────────────────────────────────

mutual

theorem pnVal_substPNames (qs ps : List PName) :
    ∀ (Γ : TyCtx) (v : Val),
      pnVal (Γ.map (substPNamesTy qs ps)) (substPNamesVal qs ps v)
        = (pnVal Γ v).image (substPName qs ps)
  | Γ, .var i => by
      simp only [substPNamesVal, pnVal, List.getElem?_map]
      cases Γ[i]? <;> simp [pnTy_substPNames]
  | Γ, .lam t b => by
      simp only [substPNamesVal, pnVal, Finset.image_union, pnTy_substPNames]
      rw [← List.map_cons, pnChoreo_substPNames qs ps (t :: Γ) b]
  | Γ, .com p q => by simp [substPNamesVal, pnVal, Finset.image_insert]
  | Γ, .const c p => by simp [substPNamesVal, pnVal]

theorem pnChoreo_substPNames (qs ps : List PName) :
    ∀ (Γ : TyCtx) (M : Choreo),
      pnChoreo (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps M)
        = (pnChoreo Γ M).image (substPName qs ps)
  | Γ, .val v => by simp only [substPNamesChoreo, pnChoreo, pnVal_substPNames]
  | Γ, .app v m => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, pnVal_substPNames,
        pnChoreo_substPNames qs ps Γ m]
  | Γ, .letIn t m1 m2 => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, pnTy_substPNames,
        pnChoreo_substPNames qs ps Γ m1]
      rw [← List.map_cons, pnChoreo_substPNames qs ps (t :: Γ) m2]
  | Γ, .ite p m m1 m2 => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, Finset.image_singleton,
        pnChoreo_substPNames qs ps Γ m, pnChoreo_substPNames qs ps Γ m1,
        pnChoreo_substPNames qs ps Γ m2]
  | Γ, .select p q l m => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, Finset.image_insert,
        Finset.image_singleton, pnChoreo_substPNames qs ps Γ m]
  | Γ, .handle m h => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union,
        pnChoreo_substPNames qs ps Γ m, pnCHandler_substPNames qs ps Γ h]
  | Γ, .raise e v => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, pnEff_substPName,
        pnVal_substPNames]
  | Γ, .call f ps' => by
      simp only [substPNamesChoreo, pnChoreo]
      ext x; simp [List.mem_map]

theorem pnCHandler_substPNames (qs ps : List PName) :
    ∀ (Γ : TyCtx) (h : CHandler),
      pnCHandler (Γ.map (substPNamesTy qs ps)) (substPNamesCHandler qs ps h)
        = (pnCHandler Γ h).image (substPName qs ps)
  | Γ, .mk eff tx tk be tr br => by
      simp only [substPNamesCHandler, pnCHandler, Finset.image_union, pnEff_substPName,
        pnTy_substPNames]
      rw [← List.map_cons, ← List.map_cons, pnChoreo_substPNames qs ps (tk :: tx :: Γ) be,
        ← List.map_cons, pnChoreo_substPNames qs ps (tr :: Γ) br]

end

-- ─── pn-tight: the continuation annotation of a handler has no slack ─────────
--
-- `TkTight Γ h` is `THandle`'s pn-tight premise: every process of `tk` is a parameter
-- or occurs in a clause, the effect clause measured with `k` at `tx` (as in `HSlack`).
-- Being a statement about `pn`, it is stable under renaming, weakening and (tight)
-- substitution, because all three leave `pn` alone (up to the renaming's image).

def TkTight (Γ : TyCtx) (h : CHandler) : Prop :=
  pnTy h.contVarTy ⊆ h.eff.params.toFinset ∪
    pnChoreo (h.effVarTy :: h.effVarTy :: Γ) h.effBody ∪ pnChoreo (h.retVarTy :: Γ) h.retBody

theorem TkTight.rename {Γ : TyCtx} {h : CHandler} (qs ps : List PName) (hT : TkTight Γ h) :
    TkTight (Γ.map (substPNamesTy qs ps)) (substPNamesCHandler qs ps h) := by
  cases h with
  | mk eff tx tk be tr br =>
    simp only [TkTight, substPNamesCHandler, CHandler.contVarTy, CHandler.eff, CHandler.effVarTy,
      CHandler.effBody, CHandler.retVarTy, CHandler.retBody] at hT ⊢
    rw [← List.map_cons, ← List.map_cons, pnChoreo_substPNames, ← List.map_cons,
      pnChoreo_substPNames, pnTy_substPNames]
    have hmap : (eff.params.map (substPName qs ps)).toFinset =
        eff.params.toFinset.image (substPName qs ps) := by
      ext x; simp [List.mem_toFinset, Finset.mem_image, List.mem_map]
    simp only [substPNamesEffect]
    rw [hmap, ← Finset.image_union, ← Finset.image_union]
    exact Finset.image_subset_image hT

lemma TypedC.substPNames
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (qs ps : List PName) :
    ps.length = qs.length →
    ps.Nodup →
    qs.Nodup →
    Θ ⊆ qs.toFinset →
    (hM : TypedC F D Θ Γ M τ ē) →
    TypedC F D (Θ.image (substPName qs ps)) (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps M) (substPNamesTy qs ps τ) (ē.map (substPNamesEffect qs ps)) := by
  intros hLen hPsNodup hQsNodup hΘ hM
  -- generalize hΘ : qs.toFinset = Θ at hM
  induction hM with
  | com Θ Γ p q α hp hq =>
    have hp' := Finset.mem_image_of_mem (substPName qs ps) hp
    have hq' := Finset.mem_image_of_mem (substPName qs ps) hq
    exact .com (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPName qs ps p) (substPName qs ps q) α hp' hq'
  | sel Θ Γ p q l m t ē hp hq hm ihm =>
    have hp' := Finset.mem_image_of_mem (substPName qs ps) hp
    have hq' := Finset.mem_image_of_mem (substPName qs ps) hq
    exact .sel (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPName qs ps p) (substPName qs ps q) l (substPNamesChoreo qs ps m)
      (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp' hq'
      (ihm hΘ)
  | var Θ Γ x t hx hPn =>
    have hLookup' : (Γ.map (substPNamesTy qs ps))[x]? = some (substPNamesTy qs ps t) := by
      simp [List.getElem?_map, hx]
    have hPn' : pnTy (substPNamesTy qs ps t) ⊆ (Θ.image (substPName qs ps)) := by
      rw [pnTy_substPNames]
      exact Finset.image_subset_image hPn
    exact .var (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      x (substPNamesTy qs ps t) hLookup' hPn'
  | const Ψ Γ c p hp =>
    have hp' := Finset.mem_image_of_mem (substPName qs ps) hp
    exact .const (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      c (substPName qs ps p) hp'
  | abs Θ Γ t t' ps' ē body hBody htNodup hPn hTP ihBody =>
    have hTP' : (ps'.map (substPName qs ps)).toFinset ∪ pnEffRow (ē.map (substPNamesEffect qs ps))
        ⊆ pnTy (substPNamesTy qs ps t) ∪
          pnChoreo (substPNamesTy qs ps t :: Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps body) := by
      have hmapFinset : (ps'.map (substPName qs ps)).toFinset = ps'.toFinset.image (substPName qs ps) := by
        ext x; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      change _ ∪ pnEffRow (substPNamesEffRow qs ps ē) ⊆ _
      rw [← List.map_cons, pnChoreo_substPNames, pnTy_substPNames, ← Finset.image_union,
        hmapFinset, pnEffRow_substPNames, ← Finset.image_union]
      exact Finset.image_subset_image hTP
    have hBody' : TypedC F D (pnTy (substPNamesTy qs ps (t.arrow ps' ē t')))
      (List.map (substPNamesTy qs ps) (t :: Γ)) (substPNamesChoreo qs ps body) (substPNamesTy qs ps t')
      (List.map (substPNamesEffect qs ps) ē) := by
      have h' := ihBody (Finset.Subset.trans hPn hΘ)
      rw [←pnTy_substPNames] at h'
      exact h'
    have hPn' : pnTy (substPNamesTy qs ps (t.arrow ps' ē t')) ⊆ Finset.image (substPName qs ps) Θ := by
      rw [pnTy_substPNames]
      exact Finset.image_subset_image hPn
    simp [substPNamesChoreo]
    simp [pnTy] at hPn
    have hPnt := Finset.Subset.trans (Finset.subset_union_left) (Finset.Subset.trans (Finset.subset_union_right) hPn)
    exact TypedC.abs (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPNamesTy qs ps t) (substPNamesTy qs ps t') (ps'.map (substPName qs ps))
      (ē.map (substPNamesEffect qs ps)) (substPNamesChoreo qs ps body)
      hBody' (TyEffNodup.substPNames qs ps t hPsNodup hLen
        (Finset.Subset.trans hPnt hΘ) htNodup) hPn' hTP'
  | app Θ Γ v m t t' ps' ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    exact .app (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPNamesVal qs ps v) (substPNamesChoreo qs ps m)
      (substPNamesTy qs ps t) (substPNamesTy qs ps t')
      (ps'.map (substPName qs ps)) (ē₁.map (substPNamesEffect qs ps)) (ē.map (substPNamesEffect qs ps))
      (ihm1 hΘ) (List.map_subset _ hē₁) (ihm2 hΘ)
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    have hp' := Finset.mem_image_of_mem (substPName qs ps) hp
    exact .ite (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPNamesChoreo qs ps m) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2)
      (substPName qs ps p) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp'
      (ihm hΘ) (ihm1 hΘ) (ihm2 hΘ)
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    have hPn' : pnTy (substPNamesTy qs ps t1) ⊆ Finset.image (substPName qs ps) Θ := by
      rw [pnTy_substPNames]; exact Finset.image_subset_image ht
    exact .letIn (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPNamesTy qs ps t1) (substPNamesTy qs ps t2)
      (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2)
      (ē.map (substPNamesEffect qs ps))
      hPn'
      (ihm1 hΘ) (ihm2 hΘ)
  | call Θ Γ f ps' qs' t ē body hDef hLen' hNodup hPn =>
    have hNodup' : (List.map (substPName qs ps) ps').Nodup := by
      rw [List.nodup_map_iff_inj_on hNodup]
      intro x hx y hy heq
      exact substPName_injOn qs ps hPsNodup hLen x
        (List.mem_toFinset.mp (hΘ (hPn (List.mem_toFinset.mpr hx)))) y
        (List.mem_toFinset.mp (hΘ (hPn (List.mem_toFinset.mpr hy))))
        heq
    simp [substPNamesChoreo]
    have hwfD := hWFD.2 ⟨f, qs', t, ē, body⟩ hDef
    simp only [WFProcDef] at hwfD
    obtain ⟨_, _, _, hPnT, hPnE⟩ := hwfD
    have hSubstTy : substPNamesTy qs ps (substPNamesTy qs' ps' t) =
        substPNamesTy qs' (List.map (substPName qs ps) ps') t :=
      substPNamesTy_comm qs ps qs' ps' hLen' t hPnT
    have hSubstEff : List.map (substPNamesEffect qs ps) (substPNamesEffRow qs' ps' ē) =
        substPNamesEffRow qs' (List.map (substPName qs ps) ps') ē :=
      substPNamesEffRow_comm qs ps qs' ps' hLen' ē hPnE.1
    have hPn' : (List.map (substPName qs ps) ps').toFinset ⊆ Finset.image (substPName qs ps) Θ := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p', hp'mem, rfl⟩ := hx
      exact Finset.mem_image_of_mem _ (hPn (List.mem_toFinset.mpr hp'mem))
    rw [hSubstTy, hSubstEff]
    exact .call (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      f (List.map (substPName qs ps) ps') qs' t ē body hDef
      (by simp [List.length_map, hLen']) hNodup' hPn'
  | handle Θ Γ m h t ē qs' rs sig hSig hName hSigPs hLen' hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihEff ihRet ihm =>
    obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
    have hTTr := TkTight.rename qs ps hTT
    obtain ⟨eff, var, cont, body, ret, body_ret⟩ := h
    simp only [CHandler.eff, CHandler.effVarTy, CHandler.contVarTy, CHandler.effBody,
               CHandler.retVarTy, CHandler.retBody] at *
    have hNodup' : (eff.params.map (substPName qs ps)).Nodup := by
      rw [List.nodup_map_iff_inj_on hNodup]
      intro x hx y hy heq
      exact substPName_injOn qs ps hPsNodup hLen x
        (List.mem_toFinset.mp (hΘ ((Finset.Subset.trans hIn hTkPn) (List.mem_toFinset.mpr hx)))) y
        (List.mem_toFinset.mp (hΘ ((Finset.Subset.trans hIn hTkPn) (List.mem_toFinset.mpr hy)))) heq
    have hmap : (eff.params.map (substPName qs ps)).toFinset =
        eff.params.toFinset.image (substPName qs ps) := by
      ext x; simp [List.mem_toFinset, Finset.mem_image, List.mem_map]
    have hIn' : (eff.params.map (substPName qs ps)).toFinset ⊆ pnTy (substPNamesTy qs ps cont) :=
      hmap ▸ (pnTy_substPNames qs ps cont) ▸ Finset.image_subset_image hIn
    have hT1' : substPNamesTy qs ps var =
        substPNamesTy qs' (eff.params.map (substPName qs ps)) sig.argType :=
      hT1 ▸ substPNamesTy_comm qs ps qs' eff.params hLen' sig.argType (hSigPs ▸ hArgPn)
    have hTk' : substPNamesTy qs ps cont =
        (substPNamesTy qs' (eff.params.map (substPName qs ps)) sig.retType).arrow
        (rs.map (substPName qs ps)) (ē.map (substPNamesEffect qs ps)) (substPNamesTy qs ps t) := by
      rw [hTk]; simp only [substPNamesTy, substPNamesEffRow]
      rw [substPNamesTy_comm qs ps qs' eff.params hLen' sig.retType (hSigPs ▸ hRetPn.1)]
    have hTkPn' : pnTy (substPNamesTy qs ps cont) ⊆ Finset.image (substPName qs ps) Θ :=
      pnTy_substPNames qs ps cont ▸ Finset.image_subset_image hTkPn
    have hEff' : TypedC F D (pnTy (substPNamesTy qs ps cont))
        (substPNamesTy qs ps cont :: substPNamesTy qs ps var :: Γ.map (substPNamesTy qs ps))
        (substPNamesChoreo qs ps body) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) :=
      pnTy_substPNames qs ps cont ▸ ihEff (Finset.Subset.trans hTkPn hΘ)
    have hRet' : TypedC F D (pnTy (substPNamesTy qs ps cont))
        (substPNamesTy qs ps ret :: Γ.map (substPNamesTy qs ps))
        (substPNamesChoreo qs ps body_ret) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) :=
      pnTy_substPNames qs ps cont ▸ ihRet (Finset.Subset.trans hTkPn hΘ)
    have hm' : TypedC F D (eff.params.toFinset.image (substPName qs ps))
        (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m)
        (substPNamesTy qs ps ret) (substPNamesEffect qs ps eff :: ē.map (substPNamesEffect qs ps)) :=
      ihm (Finset.Subset.trans hIn (Finset.Subset.trans hTkPn hΘ))
    exact .handle _ _ _ _ _ _ _ _ sig hSig
      (by simp [substPNamesCHandler, substPNamesEffect, CHandler.eff, hName])
      hSigPs
      (by simp [substPNamesCHandler, substPNamesEffect, CHandler.eff, List.length_map, hLen'])
      (by simp [substPNamesCHandler, substPNamesEffect, CHandler.eff, hNodup'])
      (by simp only [substPNamesCHandler, substPNamesEffect, CHandler.effVarTy]; exact hT1')
      (by simp only [substPNamesCHandler, substPNamesEffect, CHandler.contVarTy]; exact hTk')
      (by simp only [substPNamesCHandler, substPNamesEffect, CHandler.eff]; exact hIn')
      (by simp only [substPNamesCHandler, CHandler.contVarTy]; exact hTkPn')
      (by simp only [substPNamesCHandler, CHandler.contVarTy, CHandler.effVarTy, CHandler.effBody]; exact hEff')
      (by simp only [substPNamesCHandler, CHandler.contVarTy, CHandler.retVarTy, CHandler.retBody]; exact hRet')
      (by simp only [substPNamesCHandler, substPNamesEffect, CHandler.eff, CHandler.retVarTy]; rw [hmap]; exact hm')
      hTTr

  | raise Θ Γ sig eff v hSig hName hLen' hNodup hPs hV ihV =>
    have hNodup' : (List.map (substPName qs ps) eff.params).Nodup := by
      rw [List.nodup_map_iff_inj_on hNodup]
      intro x hx y hy heq
      exact substPName_injOn qs ps hPsNodup hLen x
        (List.mem_toFinset.mp (hΘ (hPs (List.mem_toFinset.mpr hx)))) y
        (List.mem_toFinset.mp (hΘ (hPs (List.mem_toFinset.mpr hy))))
        heq
    obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
    have hSubstT1 : substPNamesTy qs ps (substPNamesTy sig.params eff.params sig.argType) =
        substPNamesTy sig.params (List.map (substPName qs ps) eff.params) sig.argType :=
      substPNamesTy_comm qs ps sig.params eff.params hLen'.symm sig.argType hArgPn
    have hSubstT2 : substPNamesTy qs ps (substPNamesTy sig.params eff.params sig.retType) =
        substPNamesTy sig.params (List.map (substPName qs ps) eff.params) sig.retType :=
      substPNamesTy_comm qs ps sig.params eff.params hLen'.symm sig.retType hRetPn.1
    have hPs' : (List.map (substPName qs ps) eff.params).toFinset ⊆ Finset.image (substPName qs ps) Θ := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p', hp'mem, rfl⟩ := hx
      exact Finset.mem_image_of_mem _ (hPs (List.mem_toFinset.mpr hp'mem))
    have hV' := ihV hΘ
    simp only [substPNamesChoreo, List.map_nil, hSubstT1] at hV'
    simp only [substPNamesChoreo, List.map_cons, List.map_nil, hSubstT2]
    exact .raise (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps)) sig
      (substPNamesEffect qs ps eff) (substPNamesVal qs ps v)
      hSig (by simp [substPNamesEffect, hName])
      (by simp [substPNamesEffect, hLen'])
      (by simpa [substPNamesEffect] using hNodup')
      (by simpa [substPNamesEffect] using hPs')
      (by simpa [substPNamesEffect] using hV')
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
    have hTySub' : TySub (Θ.image (substPName qs ps)) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) :=
      TySub.substPNames qs ps hTySub hPsNodup hLen hΘ
    have hEffSub' : EffRow.Sub (Θ.image (substPName qs ps))
        (ē1.map (substPNamesEffect qs ps)) (ē2.map (substPNamesEffect qs ps)) := by
      refine ⟨?_, ?_, ?_⟩
      · change pnEffRow (substPNamesEffRow qs ps ē2) ⊆ _
        rw [pnEffRow_substPNames]; exact Finset.image_subset_image hEffSub.1
      · intros e he
        simp [List.mem_map] at he
        rcases he with ⟨e', he'mem, rfl⟩
        exact List.mem_map_of_mem (hEffSub.2.1 he'mem)
      · exact effRowNodup_substPNames qs ps ē2 hPsNodup hLen (Finset.Subset.trans hEffSub.1 hΘ) hEffSub.2.2
    exact .sub (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPNamesChoreo qs ps m) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2)
      (ē1.map (substPNamesEffect qs ps)) (ē2.map (substPNamesEffect qs ps))
      (ihInner hΘ) hTySub' hEffSub'

end Choreff.Choreo
