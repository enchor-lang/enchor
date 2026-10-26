import Choreff.Choreo.PnTight
import Choreff.Network.Subst.Shift
import Choreff.Network.Shift
import Choreff.Projection.Defs

/-!
# Projections to `⊥`

`ProjChoreo.eq_bot_iff`: `p`'s projection is `⊥` iff `p ∉ pn(M)` (§5.2 Lemma 2).
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal TypedC PCtx)
open Network  (ProcRed PLabel Proc)

lemma ProjVal.eq_bot_iff
    -- (Γ : List Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hP : ProjVal F D p Γ V v)
    -- (hTyped : TypedC F D Θ Γ M T ē)
    :
    v = .bot ↔ p ∉ pnVal Γ V := by
  constructor
  · intro hv
    cases hP with
    | var_bot Γ i hLookup hp => simp [pnVal, hLookup]; exact hp
    | lam_bot Γ t body bodyP hp => simp [pnVal]; rw [not_or] at hp; exact hp
    | com_bot Γ q r hq hr => simp [pnVal]; exact ⟨hq, hr⟩
    | const_bot Γ q c h => simp [pnVal]; exact h
      -- TODO: deduce conclusion from h
    | _ => contradiction
  · intro hp
    cases hP with
    | var_in Γ i hLookup hp' => simp [pnVal, hLookup] at hp; contradiction
    | lam_in Γ t body bodyP hp' hbody => simp [pnVal] at hp; rw [←not_or] at hp; contradiction
    | com_send Γ q => simp [pnVal] at hp
    | com_recv Γ q => simp [pnVal] at hp
    | const_in Γ c => simp [pnVal] at hp
    | _ => rfl

lemma ProjChoreo.eq_bot_iff
    -- (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    -- (Γ : List Choreo.Ty) (M : Choreo.Choreo) (p : PName)
    (hP : ProjChoreo F D p Γ M P)
    -- (hTyped : TypedC F D Θ Γ M T ē)
    :
    P = (.val .bot) ↔ p ∉ pnChoreo Γ M := by
  constructor
  · intro hBot
    cases hP with
    | val Γ v vP hv =>
        simp only [pnChoreo]
        exact (ProjVal.eq_bot_iff hv).mp (by simp at hBot; exact hBot)
    | app_in => simp at hBot
    | app_bot Γ M1 M2 P1 P2 hp' hM1 hM2 =>
        simp only [pnChoreo, Finset.notMem_union]
        exact not_or.mp hp'
    | letIn_in => simp at hBot
    | letIn_obs Γ T M1 M2 P2 hp' hM2 =>
        -- hBot : P2 = .val .bot (new def: result = P2)
        -- hM2 : ProjChoreo p (T::Γ) M2 (shiftProc 0 1 P2)
        subst hBot
        simp only [Network.shiftProc, Network.shiftVal] at hM2
        simp only [pnChoreo, Finset.notMem_union]
        exact ⟨⟨(not_or.mp hp').1, (not_or.mp hp').2⟩, (ProjChoreo.eq_bot_iff hM2).mp rfl⟩
    | ite_owner => simp at hBot
    | ite_obs_in => simp at hBot
    | ite_obs_out Γ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
        rw [hBot] at hMerge
        have hPMs : PM1 = .val .bot ∧ PM2 = .val .bot := by
          cases hMerge with | merge_bot => simp
        simp only [pnChoreo, Finset.notMem_union, Finset.mem_singleton]
        exact ⟨⟨⟨hpq, hpM⟩, (ProjChoreo.eq_bot_iff hM1).mp hPMs.1⟩, (ProjChoreo.eq_bot_iff hM2).mp hPMs.2⟩
    | select_sender => simp at hBot
    | select_receiver => simp at hBot
    | select_obs Γ q r l M PM hpq hpr hM =>
        simp [pnChoreo, hpq, hpr, (ProjChoreo.eq_bot_iff hM).mp hBot]
    | handle_in => simp at hBot
    | handle_handler _ _ _ _ _ _ _ hh => cases hh; simp at hBot
    | handle_bot Γ M h hps hpn =>
        simp only [pnChoreo, Finset.notMem_union] at *
        exact hpn
    | raise_in => simp at hBot
    | raise_bot Γ eff V h hpv =>
        simp only [pnChoreo, Finset.notMem_union]
        refine ⟨?_, hpv⟩
        simp only [Choreo.pnEff, List.mem_toFinset]
        intro hmem
        simp only [projEffect] at h
        split at h
        · rename_i hfind
          exact absurd ((List.findIdx?_eq_none_iff.mp hfind) p hmem) (by simp)
        · simp at h
    | call_in => simp at hBot
    | call_bot Γ f ps hi =>
        simp only [pnChoreo, List.mem_toFinset]
        intro hmem
        exact absurd ((List.findIdx?_eq_none_iff.mp hi) p hmem) (by simp)
  · intro hp
    cases hP with
    | val Γ v vP hv =>
      rw [(ProjVal.eq_bot_iff hv).mpr]
      simp [pnChoreo] at hp
      exact hp
    | app_in Γ M1 M2 PM1 PM2 hp' hM1 hM2 =>
        simp [pnChoreo] at hp
        rw [←not_or] at hp
        contradiction
    | app_bot => rfl
    | letIn_in Γ T M1 M2 P1 P2 hp' hM1 hM2 =>
        exfalso
        simp only [pnChoreo, Finset.notMem_union] at hp
        rcases hp' with h | h
        · exact hp.1.1 h
        · exact hp.1.2 h
    | letIn_obs Γ T M1 M2 P2 hp' hM2 =>
        -- After case split, P (outer result) = P2 (constructor arg); Lean keeps P.
        -- hM2 : ProjChoreo p (T::Γ) M2 (shiftProc 0 1 P); hp : p ∉ pnChoreo Γ (.letIn T M1 M2)
        simp [pnChoreo] at hp
        -- (ProjChoreo.eq_bot_iff hM2).mpr hp.2.2 : shiftProc 0 1 P = .val .bot
        -- Recover P = .val .bot via subst_shift_cancel
        have hShift : Network.shiftProc 0 1 P = .val .bot := (ProjChoreo.eq_bot_iff hM2).mpr hp.2.2
        calc P = Network.substProc 0 .bot (Network.shiftProc 0 1 P) :=
                  (Network.subst_shift_cancel 0 Network.Val.bot P).symm
             _ = Network.substProc 0 .bot (.val .bot) := by rw [hShift]
             _ = .val .bot := by simp [Network.substProc, Network.substVal]
    | ite_owner Γ M M1 M2 PM PM1 PM2 hM hM1 hM2 =>
      simp [pnChoreo] at hp
    | ite_obs_in Γ M M1 M2 PM PM1 PM2 merged hpM q hpq hM hM1 hM2 hMerge =>
      simp only [pnChoreo, Finset.notMem_union, Finset.mem_singleton] at hp
      exact absurd hpM hp.1.1.2
    | ite_obs_out Γ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
      simp only [pnChoreo, Finset.notMem_union, Finset.mem_singleton] at hp
      rw [(ProjChoreo.eq_bot_iff hM1).mpr hp.1.2, (ProjChoreo.eq_bot_iff hM2).mpr hp.2] at hMerge
      cases hMerge with
      | merge_bot => rfl
    | select_sender Γ q l M PM hpq hM =>
        simp [pnChoreo] at hp
    | select_receiver Γ q l M PM hpq hM =>
      simp [pnChoreo] at hp
    | select_obs Γ q r l M PM hpq hpr hM =>
      simp [pnChoreo] at hp
      exact (ProjChoreo.eq_bot_iff hM).mpr hp.2.2
    | handle_in Γ M h PM nh hps hM hh =>
        cases h with
        | mk eff tx tk hEffBody tr hRetBody =>
          simp [pnChoreo, pnCHandler, Choreo.pnEff] at hp
          simp [Choreo.CHandler.eff] at hps
          absurd hps
          exact hp.2.1
    | handle_handler Γ M h PM fixProc hps hM hh =>
      simp [pnChoreo] at hp
      absurd hM
      simp [hp]
    | handle_bot Γ M h hps hpn =>
      simp [pnChoreo] at hp; rfl
    | raise_in Γ eff e V v h hv =>
        exfalso
        simp only [pnChoreo, Finset.notMem_union, Choreo.pnEff, List.mem_toFinset] at hp
        apply hp.1
        simp only [projEffect] at h
        split at h
        · simp at h
        · rename_i hfind
          have hsome : (eff.params.findIdx? (· == p)).isSome = true := by simp [hfind]
          rw [List.findIdx?_isSome, List.any_eq_true] at hsome
          obtain ⟨x, hx, hxp⟩ := hsome
          exact beq_iff_eq.mp hxp ▸ hx
    | raise_bot Γ eff V h hpv => rfl
    | call_in Γ f ps i hi =>
        exfalso
        simp only [pnChoreo, List.mem_toFinset] at hp
        apply hp
        have hsome : (ps.findIdx? (· == p)).isSome = true := by simp [hi]
        rw [List.findIdx?_isSome, List.any_eq_true] at hsome
        obtain ⟨x, hx, hxp⟩ := hsome
        exact beq_iff_eq.mp hxp ▸ hx
    | call_bot Γ f ps hi => rfl

mutual

lemma ProjVal.bot_of_not_mem
    (hTyped : TypedC F D Θ Γ (.val V) T ē)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hΓ : Choreo.WFTyCtx Γ)
    (hp : p ∉ pnVal Γ V):
    ProjVal F D p Γ V .bot := by
  cases V with
  | var i =>
    have hLookup : ∃ T', Γ[i]? = some T' ∧ Choreo.TySub Θ T' T := by
      generalize hv : (Choreo.Choreo.val (.var i)) = M at hTyped
      induction hTyped with
      | var _ Γ _ t' hLookup hPnt =>
        obtain ⟨rfl⟩ := hv
        have hTyIn : t' ∈ Γ := List.mem_of_getElem? hLookup
        exact ⟨_, hLookup, Choreo.TySub.refl _ hPnt (hΓ _ hTyIn)⟩
      | sub _ _ _ t t' _ _ _ hsub _ ih =>
        obtain ⟨rfl⟩ := hv
        rcases ih hΓ hp (rfl) with ⟨T', hLookup, hTSub⟩
        exact ⟨T', hLookup, Choreo.TySub.trans _ _ _ hTSub hsub⟩
      | _ => simp at hv
    rcases hLookup with ⟨T', hLookup, hTSub⟩
    have hPnT : pnTy T' ⊆ pnTy T := by
      cases hTSub with
      | baseat => simp [pnTy]
      | arrow _ _ _ _ _ _ _ _ _ _ hPnT => exact hPnT
    exact ProjVal.var_bot _ _ hLookup (by intro hp'; absurd hp; simp [pnVal, hLookup]; exact hp')
  | lam T body =>
    obtain ⟨_, _, _, _, _, hNodup, _, _, hBody⟩ := Choreo.TypedC.inv_lam hTyped
    simp [pnVal] at hp
    have hBodyProj := ProjChoreo.bot_of_not_mem hBody hWFF hWFD (by simp; exact ⟨hNodup, hΓ⟩) hp.2
    exact ProjVal.lam_bot _ _ _ _ (by rw [not_or]; exact hp) hBodyProj
  | com q r =>
    simp [pnVal] at hp
    exact ProjVal.com_bot _ _ _ hp.1 hp.2
  | const c =>
    simp [pnVal] at hp
    exact ProjVal.const_bot _ _ _ hp

lemma ProjChoreo.bot_of_not_mem
    (hTyped : TypedC F D Θ Γ M T ē)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hΓ : Choreo.WFTyCtx Γ)
    (hp : p ∉ pnChoreo Γ M):
    ProjChoreo F D p Γ M (.val .bot) := by
  cases M with
  | val v => exact ProjChoreo.val _ _ _ (ProjVal.bot_of_not_mem hTyped hWFF hWFD hΓ hp)
  | raise eff V =>
    simp only [pnChoreo, Finset.notMem_union, Choreo.pnEff, List.mem_toFinset] at hp
    refine ProjChoreo.raise_bot _ _ _ ?_ hp.2
    have hnone : eff.params.findIdx? (· == p) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro x hx
      simp only [Bool.eq_false_iff, ne_eq, beq_iff_eq]
      rintro rfl
      exact hp.1 hx
    simp [projEffect, hnone]
  | app V M =>
    obtain ⟨T', ps, _, hV, _, hM⟩ := Choreo.TypedC.inv_app hWFF hWFD hΓ hTyped
    simp [pnChoreo] at hp
    have hV1Proj := ProjVal.bot_of_not_mem hV hWFF hWFD hΓ hp.1
    have hM2Proj := ProjChoreo.bot_of_not_mem hM hWFF hWFD hΓ hp.2
    exact ProjChoreo.app_bot _ _ _ _ _ (by rw [not_or]; exact hp) hV1Proj hM2Proj
  | letIn T M1 M2 =>
    obtain ⟨hpn, hWFT, hM1, hM2⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hTyped
    simp [pnChoreo] at hp
    have hM2Proj := ProjChoreo.bot_of_not_mem hM2 hWFF hWFD (by simp; exact ⟨hWFT, hΓ⟩) hp.2.2
    exact ProjChoreo.letIn_obs _ _ _ _ _ (by rw [not_or]; exact ⟨hp.1, hp.2.1⟩) hM2Proj
  | ite q M M1 M2 =>
    obtain ⟨hq, hM, hM1, hM2⟩ := Choreo.TypedC.inv_ite hTyped
    simp [pnChoreo] at hp
    have hM1Proj := ProjChoreo.bot_of_not_mem hM1 hWFF hWFD hΓ hp.2.2.1
    have hM2Proj := ProjChoreo.bot_of_not_mem hM2 hWFF hWFD hΓ hp.2.2.2
    exact ProjChoreo.ite_obs_out _ _ _ _ _ _ _ hp.2.1 _ hp.1 hM1Proj hM2Proj (MergeProc.merge_bot)
  | select q r l M =>
    obtain ⟨hq, hr, hM⟩ := Choreo.TypedC.inv_sel hTyped
    simp [pnChoreo] at hp
    have hMProj := ProjChoreo.bot_of_not_mem hM hWFF hWFD hΓ hp.2.2
    exact ProjChoreo.select_obs _ _ _ _ _ _ hp.1 hp.2.1 hMProj
  | handle M h =>
    obtain ⟨t, ē₀, qs, rs, sig,
          hSub, hESub, hWFtx, hWFtr, hWFtk, hSig, hName, hSigPs, hLen, hNodup, hT1, hTk, hIn, hTkPn,
          hEffBody, hRetBody, hM, _⟩ := Choreo.TypedC.inv_handle hWFF hWFD hΓ hTyped
    cases h with
    | mk eff tx tk effBody tr retBody =>
      simp [Choreo.CHandler.eff, Choreo.CHandler.contVarTy, Choreo.CHandler.effVarTy, Choreo.CHandler.retVarTy,
        Choreo.CHandler.effBody, Choreo.CHandler.retBody] at *
      simp [pnChoreo] at hp
      have hMProj := ProjChoreo.bot_of_not_mem hM hWFF hWFD hΓ hp.1
      exact ProjChoreo.handle_bot _ _ _ (by simp [pnCHandler, Choreo.pnEff] at hp; exact hp.2.1) (by simp [hp])
  | call f ps =>
    simp [pnChoreo] at hp
    exact ProjChoreo.call_bot _ _ _ (by
      rw [List.findIdx?_eq_none_iff]
      intro x hx
      simp only [Bool.eq_false_iff, ne_eq, beq_iff_eq]
      rintro rfl
      exact hp hx)

end

-- ─── Free-variable predicates (Network) ───────────────────────────────────────
mutual
  def FreeInNVal (j : Nat) : Network.Val → Prop
    | .var i      => i = j
    | .lam _ body => FreeInNProc (j + 1) body
    | .fix _ _ body => FreeInNProc (j + 2) body
    | _           => False
  def FreeInNProc (j : Nat) : Network.Proc → Prop
    | .val v           => FreeInNVal j v
    | .app P1 P2       => FreeInNProc j P1 ∨ FreeInNProc j P2
    | .ite P1 P2 P3    => FreeInNProc j P1 ∨ FreeInNProc j P2 ∨ FreeInNProc j P3
    | .select _ _ body => FreeInNProc j body
    | .offer _ brs     => FreeInNBrs j brs
    | .handle body h   => FreeInNProc j body ∨ FreeInNHandler j h
    | .raise _ P       => FreeInNProc j P
    | .call _ _        => False
    | .mu _ P          => FreeInNProc (j + 2) P
  def FreeInNHandler (j : Nat) : Network.Handler → Prop
    | .mk _ _ _ bodyEff _ bodyRet =>
        FreeInNProc (j + 2) bodyEff ∨ FreeInNProc (j + 1) bodyRet
  def FreeInNBrs (j : Nat) : List (BrLabel × Network.Proc) → Prop
    | []             => False
    | (_, b) :: rest => FreeInNProc j b ∨ FreeInNBrs j rest
end

-- ─── Free-variable predicates (Choreo) ───────────────────────────────────────
mutual
  def FreeInCVal (j : Nat) : Choreo.Val → Prop
    | .var i      => i = j
    | .lam _ body => FreeInCChoreo (j + 1) body
    | _           => False
  def FreeInCChoreo (j : Nat) : Choreo.Choreo → Prop
    | .val v           => FreeInCVal j v
    | .app V M       => FreeInCVal j V ∨ FreeInCChoreo j M
    | .letIn _ M1 M2   => FreeInCChoreo j M1 ∨ FreeInCChoreo (j + 1) M2
    | .ite _ M M1 M2   => FreeInCChoreo j M ∨ FreeInCChoreo j M1 ∨ FreeInCChoreo j M2
    | .select _ _ _ M  => FreeInCChoreo j M
    | .handle M h      => FreeInCChoreo j M ∨ FreeInCCHandler j h
    | .raise _ V       => FreeInCVal j V
    | .call _ _        => False
  def FreeInCCHandler (j : Nat) : Choreo.CHandler → Prop
    | .mk _ _ _ effBody _ retBody =>
        FreeInCChoreo (j + 2) effBody ∨ FreeInCChoreo (j + 1) retBody
end

-- ─── shiftProc c 1 (substProc c w P) = P when ¬ FreeInNProc c P ─────────────
mutual
  private theorem shift_subst_recover_val (c : Nat) (w : Network.Val) :
      ∀ v : Network.Val, ¬ FreeInNVal c v →
      Network.shiftVal c 1 (Network.substVal c w v) = v
    | .var i, hF => by
        simp only [FreeInNVal] at hF
        have hne : (i == c) = false := by simp; omega
        by_cases hilt : i < c
        · simp [Network.substVal, Network.shiftVal, hne, hilt]
        · have hgt : ¬(i - 1 < c) := by omega
          simp [Network.substVal, Network.shiftVal, hne, show ¬(i < c) from hilt, hgt]
          omega
    | .lam ty body, hF => by
        simp only [FreeInNVal] at hF
        simp only [Network.shiftVal, Network.substVal]
        exact congrArg (Network.Val.lam ty) (shift_subst_recover_proc (c + 1) w body hF)
    | .fix tf ty body, hF => by
        simp only [FreeInNVal] at hF
        simp only [Network.shiftVal, Network.substVal]
        exact congrArg (Network.Val.fix tf ty) (shift_subst_recover_proc (c + 2) w body hF)
    | .send _, _ | .recv _, _ | .const _, _ | .bot, _ => by
        simp [Network.shiftVal, Network.substVal]
  theorem shift_subst_recover_proc (c : Nat) (w : Network.Val) :
      ∀ P : Network.Proc, ¬ FreeInNProc c P →
      Network.shiftProc c 1 (Network.substProc c w P) = P
    | .val v, hF => by
        simp only [FreeInNProc] at hF
        simp only [Network.shiftProc, Network.substProc]
        exact congrArg Network.Proc.val (shift_subst_recover_val c w v hF)
    | .raise e P, hF => by
        simp only [FreeInNProc] at hF
        simp only [Network.shiftProc, Network.substProc]
        exact congrArg (Network.Proc.raise e) (shift_subst_recover_proc c w P hF)
    | .app P1 P2, hF => by
        simp only [FreeInNProc, not_or] at hF
        simp only [Network.shiftProc, Network.substProc,
                   shift_subst_recover_proc c w P1 hF.1,
                   shift_subst_recover_proc c w P2 hF.2]
    | .ite P1 P2 P3, hF => by
        simp only [FreeInNProc, not_or] at hF
        obtain ⟨h1, h2, h3⟩ := hF
        simp only [Network.shiftProc, Network.substProc,
                   shift_subst_recover_proc c w P1 h1,
                   shift_subst_recover_proc c w P2 h2,
                   shift_subst_recover_proc c w P3 h3]
    | .select p l body, hF => by
        simp only [FreeInNProc] at hF
        simp only [Network.shiftProc, Network.substProc,
                   shift_subst_recover_proc c w body hF]
    | .offer p brs, hF => by
        simp only [FreeInNProc] at hF
        simp only [Network.shiftProc, Network.substProc,
                   shift_subst_recover_brs c w brs hF]
    | .handle body h, hF => by
        simp only [FreeInNProc, not_or] at hF
        simp only [Network.shiftProc, Network.substProc,
                   shift_subst_recover_proc c w body hF.1,
                   shift_subst_recover_handler c w h hF.2]
    | .call f ps, _ => by simp [Network.shiftProc, Network.substProc]
    | .mu t body, hF => by
        simp only [FreeInNProc] at hF
        simp only [Network.shiftProc, Network.substProc,
                   shift_subst_recover_proc (c + 2) w body hF]
  private theorem shift_subst_recover_handler (c : Nat) (w : Network.Val) :
      ∀ h : Network.Handler, ¬ FreeInNHandler c h →
      Network.shiftHandler c 1 (Network.substHandler c w h) = h
    | .mk eff tx tk bodyEff tr bodyRet, hF => by
        simp only [FreeInNHandler, not_or] at hF
        simp only [Network.shiftHandler, Network.substHandler,
                   shift_subst_recover_proc (c + 2) w bodyEff hF.1,
                   shift_subst_recover_proc (c + 1) w bodyRet hF.2]
  private theorem shift_subst_recover_brs (c : Nat) (w : Network.Val) :
      ∀ brs : List (BrLabel × Network.Proc), ¬ FreeInNBrs c brs →
      Network.shiftBrs c 1 (Network.substBrs c w brs) = brs
    | [], _ => by simp [Network.shiftBrs, Network.substBrs]
    | (l, b) :: rest, hF => by
        simp only [FreeInNBrs, not_or] at hF
        simp only [Network.shiftBrs, Network.substBrs,
                   shift_subst_recover_proc c w b hF.1,
                   shift_subst_recover_brs c w rest hF.2]
end


/-- At an outside observer of a typed handler, the merge of the projected clauses is
never `⊥ ⊔ ⊥` (`TypedC.handle_observer_clause`): it is an offer, a legal `μ` body.  So
requiring `merged ≠ ⊥` in `ProjHandlerOutOfScope` loses no typed choreography. -/
theorem MergeProc.observer_ne_bot (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ) {m : Choreo.Choreo} {h : Choreo.CHandler}
    {τ : Choreo.Ty} {ē : List Effect} {p : PName} {E R merged : Proc}
    (hT : TypedC F D Θ Γ (.handle m h) τ ē) (hps : p ∉ h.eff.params)
    (hpH : p ∈ pnCHandler Γ h)
    (hE : ProjChoreo F D p (h.contVarTy :: h.effVarTy :: Γ) h.effBody E)
    (hR : ProjChoreo F D p (h.retVarTy :: Γ) h.retBody R)
    (hM : MergeProc E (Network.shiftProc 0 1 R) merged) : merged ≠ .val .bot := by
  intro hBot
  generalize hB : Network.shiftProc 0 1 R = B at hM
  cases hM with
  | merge_bot =>
      have hR' : R = .val .bot := Network.shiftProc_eq_bot_iff.mp hB
      rcases TypedC.handle_observer_clause hWFF hWFD hΓ hT hps hpH with hx | hx
      · exact (ProjChoreo.eq_bot_iff hE).mp rfl hx
      · exact (ProjChoreo.eq_bot_iff hR).mp hR' hx
  | merge_offer => cases hBot

end Choreff
