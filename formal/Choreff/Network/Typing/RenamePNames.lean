import Choreff.Network.Typing.EvalCtx

/-!
# Process-name substitution

Renaming process names preserves typing (`TypedN.substPNames`).
-/

namespace Choreff.Network

-- substPName qs ps maps qs into ps (given ps.length = qs.length).
theorem substPName_mem_of_mem_qs (qs ps : List PName) (hLen : ps.length = qs.length)
    {q : PName} (hq : q ∈ qs) : substPName qs ps q ∈ ps := by
  unfold substPName
  have hi : qs.findIdx (· == q) < qs.length := List.findIdx_lt_length.mpr ⟨q, hq, by simp⟩
  have hi' : qs.findIdx (· == q) < ps.length := hLen ▸ hi
  rw [show ps.getD (qs.findIdx (· == q)) q = ps[qs.findIdx (· == q)]'hi' from by
    simp [List.getD, List.getElem?_eq_getElem hi']]
  exact List.getElem_mem hi'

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

-- ─── Process-name substitution preserves typing ───────────────────────────────
-- Mirrors Choreo's TypedC.substPNames. Needed for ProcRed.pDef's
-- preservation case.
lemma TypedN.substPNames
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (P : Proc) (τ : Ty) (ē : List Effect)
    (qs ps : List PName) (hLen : ps.length = qs.length) (hPsNodup : ps.Nodup)
    (hΘ : Θ ⊆ qs.toFinset)
    (hP : TypedN F D Θ Γ P τ ē) :
    TypedN F D (Θ.image (substPName qs ps)) (Γ.map (substPNamesTy qs ps))
      (substPNamesProc qs ps P) (substPNamesTy qs ps τ) (substPNamesEffSet qs ps ē) := by
  induction hP with
  | bot Γ => simpa [substPNamesProc, substPNamesVal, substPNamesTy, substPNamesEffSet] using
      TypedN.bot (F := F) (D := D) _ _
  | var Γ x t hLookup hPn =>
      simp only [substPNamesProc, substPNamesVal]
      refine TypedN.var (F := F) (D := D) _ _ x (substPNamesTy qs ps t) ?_ ?_
      · simp [List.getElem?_map, hLookup]
      · rw [pnTy_substPNames]; exact Finset.image_subset_image hPn
  | const Γ c =>
      simpa [substPNamesProc, substPNamesVal, substPNamesTy, substPNamesEffSet] using
        TypedN.const (F := F) (D := D) _ _ c
  | send Γ p τ hp hPn =>
      simp only [substPNamesProc, substPNamesVal, substPNamesTy, substPNamesEffSet]
      refine TypedN.send (F := F) (D := D) _ _ (substPName qs ps p) (substPNamesTy qs ps τ)
        (Finset.mem_image_of_mem _ hp) ?_
      rw [pnTy_substPNames]; exact Finset.image_subset_image hPn
  | recv Γ p τ hp hPn =>
      simp only [substPNamesProc, substPNamesVal, substPNamesTy, substPNamesEffSet]
      refine TypedN.recv (F := F) (D := D) _ _ (substPName qs ps p) (substPNamesTy qs ps τ)
        (Finset.mem_image_of_mem _ hp) ?_
      rw [pnTy_substPNames]; exact Finset.image_subset_image hPn
  | abs Γ τ τ' ē body hBody hPn ihBody =>
      simp only [substPNamesProc, substPNamesVal]
      refine TypedN.abs (F := F) (D := D) _ _ _ _ _ _ ihBody ?_
      rw [show Ty.arrow (substPNamesTy qs ps τ) (substPNamesEffSet qs ps ē)
            (substPNamesTy qs ps τ') = substPNamesTy qs ps (.arrow τ ē τ') from by
        simp [substPNamesTy]]
      rw [pnTy_substPNames]; exact Finset.image_subset_image hPn
  | app Γ P1 P2 τ τ' ē hP1 hP2 ih1 ih2 =>
      simp only [substPNamesProc]
      simp only [substPNamesTy] at ih1
      exact TypedN.app (F := F) (D := D) _ _ _ _ _ _ _ ih1 ih2
  | appBot Γ P1 P2 ē hP1 hP2 ih1 ih2 =>
      simp only [substPNamesProc, substPNamesTy] at ih1 ih2 ⊢
      exact TypedN.appBot (F := F) (D := D) _ _ _ _ _ ih1 ih2
  | ite Γ P0 P1 P2 τ ē hP0 hP1 hP2 ih0 ih1 ih2 =>
      simp only [substPNamesProc]
      exact TypedN.ite (F := F) (D := D) _ _ _ _ _ _ _
        (by simpa [substPNamesTy] using ih0) ih1 ih2
  | choose Γ p l P0 τ ē hp hP0 ih =>
      simp only [substPNamesProc]
      exact TypedN.choose (F := F) (D := D) _ _ (substPName qs ps p) l _ _ _
        (Finset.mem_image_of_mem _ hp) ih
  | offer Γ p branches τ ē hp hNe hBrs ihBrs =>
      simp only [substPNamesProc]
      refine TypedN.offer (F := F) (D := D) _ _ (substPName qs ps p)
        (substPNamesBrs qs ps branches) _ _ (Finset.mem_image_of_mem _ hp) ?_ ?_
      · cases branches with
        | nil => exact absurd rfl hNe
        | cons hd rest => simp [substPNamesBrs]
      · intro l P0 hmem
        obtain ⟨P0', hmem', rfl⟩ := (substPNamesBrs_mem qs ps l P0 branches).mp hmem
        exact ihBrs l P0' hmem'
  | mu Γ τk τ ē P hk hPn hB hP ihP =>
      simp only [substPNamesProc]
      refine TypedN.mu (F := F) (D := D) _ _ _ _ _ _ ?_ ?_ (hB.substPNames _ _) ihP
      · rw [hk]; simp [substPNamesTy]
      · rw [pnTy_substPNames]; exact Finset.image_subset_image hPn
  | fix Γ τ τ' ē body hBody hPn ihBody =>
      simp only [substPNamesProc, substPNamesVal]
      refine TypedN.fix (F := F) (D := D) _ _ _ _ _ _ ihBody ?_
      rw [show Ty.arrow (substPNamesTy qs ps τ) (substPNamesEffSet qs ps ē)
            (substPNamesTy qs ps τ') = substPNamesTy qs ps (.arrow τ ē τ') from by
        simp [substPNamesTy]]
      rw [pnTy_substPNames]; exact Finset.image_subset_image hPn
  | call Γ f ps' qs' τ' ē' body hDef hLen' hNodup' hInΘ =>
      simp only [substPNamesProc]
      have hWF := hWFD.2 _ hDef
      have hpnTy' : pnTy τ' ⊆ qs'.toFinset := hWF.2.2.1
      have hpnEff' : pnEffSet ē' ⊆ qs'.toFinset := hWF.2.2.2
      have hSubQs : ∀ p ∈ ps', p ∈ qs.toFinset := fun p hp => hΘ (hInΘ p hp)
      have hNodupMap : (ps'.map (substPName qs ps)).Nodup := by
        rw [List.nodup_map_iff_inj_on hNodup']
        intro x hx y hy heq
        exact substPName_injOn qs ps hPsNodup hLen x (List.mem_toFinset.mp (hSubQs x hx))
          y (List.mem_toFinset.mp (hSubQs y hy)) heq
      have hLenMap : (ps'.map (substPName qs ps)).length = qs'.length := by
        simp [hLen']
      have hInMap : ∀ p, p ∈ ps'.map (substPName qs ps) → p ∈ Θ.image (substPName qs ps) := by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        exact Finset.mem_image_of_mem _ (hInΘ p' hp')
      have hCall := TypedN.call (F := F) (D := D) (Θ.image (substPName qs ps))
        (Γ.map (substPNamesTy qs ps)) f (ps'.map (substPName qs ps)) qs' τ' ē' body hDef
        hLenMap hNodupMap hInMap
      rw [substPNamesTy_comm qs ps qs' ps' hLen' τ' hpnTy',
          substPNamesEffSet_comm qs ps qs' ps' hLen' ē' hpnEff']
      exact hCall
  | handle Γ qs' P0 h τ ē sig hSig hName hSigPs hLen' hNodup' hEffTy hContTy hSubΘ hEffBody
      hRetBody hP0 ihEffBody ihRetBody ihP0 =>
      obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
      obtain ⟨eff, tx, tk, body_eff, tr, body_ret⟩ := h
      simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.effBody,
                 Handler.retVarTy, Handler.retBody] at *
      have hSubQs' : ∀ p ∈ eff.params, p ∈ qs.toFinset :=
        fun p hp => hΘ (hSubΘ (List.mem_toFinset.mpr hp))
      have hNodup'' : (eff.params.map (substPName qs ps)).Nodup := by
        rw [List.nodup_map_iff_inj_on hNodup']
        intro x hx y hy heq
        exact substPName_injOn qs ps hPsNodup hLen x (List.mem_toFinset.mp (hSubQs' x hx))
          y (List.mem_toFinset.mp (hSubQs' y hy)) heq
      have hmap : (eff.params.map (substPName qs ps)).toFinset =
          eff.params.toFinset.image (substPName qs ps) := by
        ext x; simp [List.mem_toFinset, Finset.mem_image, List.mem_map]
      have hEffTy' : substPNamesTy qs ps tx =
          substPNamesTy qs' (eff.params.map (substPName qs ps)) sig.argType := by
        rw [hEffTy]
        exact substPNamesTy_comm qs ps qs' eff.params hLen' sig.argType (hSigPs ▸ hArgPn)
      have hContTy' : substPNamesTy qs ps tk =
          .arrow (substPNamesTy qs' (eff.params.map (substPName qs ps)) sig.retType)
            (substPNamesEffSet qs ps ē) (substPNamesTy qs ps τ) := by
        rw [hContTy]
        simp only [substPNamesTy]
        rw [substPNamesTy_comm qs ps qs' eff.params hLen' sig.retType (hSigPs ▸ hRetPn)]
      have hSubΘ' : (eff.params.map (substPName qs ps)).toFinset ⊆ Θ.image (substPName qs ps) := by
        rw [hmap]; exact Finset.image_subset_image hSubΘ
      exact TypedN.handle (F := F) (D := D) _ _ qs' (substPNamesProc qs ps P0)
        (Handler.mk (substPNamesEffect qs ps eff) (substPNamesTy qs ps tx)
          (substPNamesTy qs ps tk) (substPNamesProc qs ps body_eff) (substPNamesTy qs ps tr)
          (substPNamesProc qs ps body_ret))
        (substPNamesTy qs ps τ) (substPNamesEffSet qs ps ē) sig
        hSig
        (by simp [substPNamesEffect, Handler.eff, hName])
        hSigPs
        (by simp [Handler.eff, substPNamesEffect, List.length_map, hLen'])
        (by simpa only [Handler.eff, substPNamesEffect] using hNodup'')
        (by simpa only [Handler.effVarTy] using hEffTy')
        (by simpa only [Handler.contVarTy] using hContTy')
        (by simpa only [Handler.eff, substPNamesEffect] using hSubΘ')
        (by simpa only [Handler.contVarTy, Handler.effVarTy, Handler.effBody] using ihEffBody)
        (by simpa only [Handler.retVarTy, Handler.retBody] using ihRetBody)
        (by simpa only [Handler.retVarTy] using ihP0)
  | raise Γ sig eff v hSig hName hLen' hNodup' hPsΘ hv ihv =>
      obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
      have hSubQs : ∀ p ∈ eff.params, p ∈ qs.toFinset :=
        fun p hp => hΘ (hPsΘ (List.mem_toFinset.mpr hp))
      have hNodup'' : (eff.params.map (substPName qs ps)).Nodup := by
        rw [List.nodup_map_iff_inj_on hNodup']
        intro x hx y hy heq
        exact substPName_injOn qs ps hPsNodup hLen x (List.mem_toFinset.mp (hSubQs x hx))
          y (List.mem_toFinset.mp (hSubQs y hy)) heq
      have hPsΘ' : (eff.params.map (substPName qs ps)).toFinset ⊆ Θ.image (substPName qs ps) := by
        intro x hx
        simp only [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨p', hp'mem, rfl⟩ := hx
        exact Finset.mem_image_of_mem _ (hPsΘ (List.mem_toFinset.mpr hp'mem))
      have hT1' : substPNamesTy qs ps (substPNamesTy sig.params eff.params sig.argType) =
          substPNamesTy sig.params (eff.params.map (substPName qs ps)) sig.argType :=
        substPNamesTy_comm qs ps sig.params eff.params hLen'.symm sig.argType hArgPn
      have hT2' : substPNamesTy qs ps (substPNamesTy sig.params eff.params sig.retType) =
          substPNamesTy sig.params (eff.params.map (substPName qs ps)) sig.retType :=
        substPNamesTy_comm qs ps sig.params eff.params hLen'.symm sig.retType hRetPn
      have hv' := ihv
      simp only [substPNamesEffSet, List.map_nil, hT1'] at hv'
      simp only [substPNamesProc, substPNamesEffSet, List.map_cons, List.map_nil, hT2']
      exact TypedN.raise (F := F) (D := D) _ _ sig (substPNamesEffect qs ps eff)
        (substPNamesProc qs ps v) hSig
        (by simp [substPNamesEffect, hName])
        (by simp [substPNamesEffect, hLen'])
        (by simpa [substPNamesEffect] using hNodup'')
        (by simpa [substPNamesEffect] using hPsΘ')
        (by simpa [substPNamesEffect] using hv')
  | sub Γ P0 τ1 τ2 ē1 ē2 hInner hTySub hEffSub ih =>
      exact TypedN.sub (F := F) (D := D) _ _ _ _ _ _ _ ih
        (TySub.substPNames qs ps hTySub) (EffSet.Sub.substPNames qs ps hEffSub)

end Choreff.Network
