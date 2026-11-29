import Choreff.Choreo.Tightness
import Choreff.Network.Shift
import Choreff.Projection.Defs

/-!
# Projections to `⊥`

`ProjCExp.eq_bot_iff`: `p`'s projection is `⊥` iff `p ∉ pn(M)`.
-/

namespace Choreff
open Choreo (pnTy pnCExp pnCHandler pnVal TypedC PCtx)
open Network  (ProcRed Action Exp)

lemma ProjVal.eq_bot_iff
    (hP : ProjVal 𝔽 𝔻 p Γ V v) :
    v = .bot ↔ p ∉ pnVal Γ V := by
  constructor
  · intro hv
    cases hP with
    | var_bot Γ i hLookup hp => simp [pnVal, hLookup]; exact hp
    | lam_bot Γ t body bodyP hp => simp [pnVal]; rw [not_or] at hp; exact hp
    | com_bot Γ q r hq hr => simp [pnVal]; exact ⟨hq, hr⟩
    | const_bot Γ q c h => simp [pnVal]; exact h
    | _ => contradiction
  · intro hp
    cases hP with
    | var_in Γ i hLookup hp' => simp [pnVal, hLookup] at hp; contradiction
    | lam_in Γ t body bodyP hp' hbody => simp [pnVal] at hp; rw [←not_or] at hp; contradiction
    | com_send Γ q => simp [pnVal] at hp
    | com_recv Γ q => simp [pnVal] at hp
    | const_in Γ c => simp [pnVal] at hp
    | _ => rfl

lemma ProjCExp.eq_bot_iff
    (hP : ProjCExp 𝔽 𝔻 p Γ M P) :
    P = (.val .bot) ↔ p ∉ pnCExp Γ M := by
  constructor
  · intro hBot
    cases hP with
    | val Γ v vP hv =>
        simp only [pnCExp]
        exact (ProjVal.eq_bot_iff hv).mp (by simp at hBot; exact hBot)
    | app_in => simp at hBot
    | app_bot Γ M1 M2 P1 P2 hp' hM1 hM2 =>
        simp only [pnCExp, Finset.notMem_union]
        exact not_or.mp hp'
    | letIn_in => simp at hBot
    | letIn_obs Γ T M1 M2 P2 hp' hM2 =>
        subst hBot
        simp only [Network.shiftExp, Network.shiftVal] at hM2
        simp only [pnCExp, Finset.notMem_union]
        exact ⟨⟨(not_or.mp hp').1, (not_or.mp hp').2⟩, (ProjCExp.eq_bot_iff hM2).mp rfl⟩
    | ite_owner => simp at hBot
    | ite_obs_in => simp at hBot
    | ite_obs_out Γ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
        rw [hBot] at hMerge
        have hPMs : PM1 = .val .bot ∧ PM2 = .val .bot := by
          cases hMerge with | merge_bot => simp
        simp only [pnCExp, Finset.notMem_union, Finset.mem_singleton]
        exact ⟨⟨⟨hpq, hpM⟩, (ProjCExp.eq_bot_iff hM1).mp hPMs.1⟩, (ProjCExp.eq_bot_iff hM2).mp hPMs.2⟩
    | select_sender => simp at hBot
    | select_receiver => simp at hBot
    | select_obs Γ q r l M PM hpq hpr hM =>
        simp [pnCExp, hpq, hpr, (ProjCExp.eq_bot_iff hM).mp hBot]
    | handle_in => simp at hBot
    | handle_handler _ _ _ _ _ _ _ hh => cases hh; simp at hBot
    | handle_bot Γ M H hps hpn =>
        simp only [pnCExp, Finset.notMem_union] at *
        exact hpn
    | raise_in => simp at hBot
    | raise_bot Γ eff V h hpv =>
        simp only [pnCExp, Finset.notMem_union]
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
        simp only [pnCExp, List.mem_toFinset]
        intro hmem
        exact absurd ((List.findIdx?_eq_none_iff.mp hi) p hmem) (by simp)
  · intro hp
    cases hP with
    | val Γ v vP hv =>
      rw [(ProjVal.eq_bot_iff hv).mpr]
      simp [pnCExp] at hp
      exact hp
    | app_in Γ M1 M2 PM1 PM2 hp' hM1 hM2 =>
        simp [pnCExp] at hp
        rw [←not_or] at hp
        contradiction
    | app_bot => rfl
    | letIn_in Γ T M1 M2 P1 P2 hp' hM1 hM2 =>
        exfalso
        simp only [pnCExp, Finset.notMem_union] at hp
        rcases hp' with h | h
        · exact hp.1.1 h
        · exact hp.1.2 h
    | letIn_obs Γ T M1 M2 P2 hp' hM2 =>
        -- After case split, P (outer result) = P2 (constructor arg); Lean keeps P.
        -- hM2 : ProjCExp p (T::Γ) M2 (shiftExp 0 1 P); hp : p ∉ pnCExp Γ (.letIn T M1 M2)
        simp [pnCExp] at hp
        -- (ProjCExp.eq_bot_iff hM2).mpr hp.2.2 : shiftExp 0 1 P = .val .bot
        -- Recover P = .val .bot via subst_shift_cancel
        have hShift : Network.shiftExp 0 1 P = .val .bot := (ProjCExp.eq_bot_iff hM2).mpr hp.2.2
        calc P = Network.substExp 0 .bot (Network.shiftExp 0 1 P) :=
                  (Network.subst_shift_cancel 0 Network.Val.bot P).symm
             _ = Network.substExp 0 .bot (.val .bot) := by rw [hShift]
             _ = .val .bot := by simp [Network.substExp, Network.substVal]
    | ite_owner Γ M M1 M2 PM PM1 PM2 hM hM1 hM2 =>
      simp [pnCExp] at hp
    | ite_obs_in Γ M M1 M2 PM PM1 PM2 merged hpM q hpq hM hM1 hM2 hMerge =>
      simp only [pnCExp, Finset.notMem_union, Finset.mem_singleton] at hp
      exact absurd hpM hp.1.1.2
    | ite_obs_out Γ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
      simp only [pnCExp, Finset.notMem_union, Finset.mem_singleton] at hp
      rw [(ProjCExp.eq_bot_iff hM1).mpr hp.1.2, (ProjCExp.eq_bot_iff hM2).mpr hp.2] at hMerge
      cases hMerge with
      | merge_bot => rfl
    | select_sender Γ q l M PM hpq hM =>
        simp [pnCExp] at hp
    | select_receiver Γ q l M PM hpq hM =>
      simp [pnCExp] at hp
    | select_obs Γ q r l M PM hpq hpr hM =>
      simp [pnCExp] at hp
      exact (ProjCExp.eq_bot_iff hM).mpr hp.2.2
    | handle_in Γ M H PM Hn hps hM hh =>
        cases H with
        | mk eff tx tk hEffBody tr hRetBody =>
          simp [pnCExp, pnCHandler, Choreo.pnEff] at hp
          simp [Choreo.CHandler.eff] at hps
          absurd hps
          exact hp.2.1
    | handle_handler Γ M H PM fixProc hps hM hh =>
      simp [pnCExp] at hp
      absurd hM
      simp [hp]
    | handle_bot Γ M H hps hpn =>
      simp [pnCExp] at hp; rfl
    | raise_in Γ eff e V v h hv =>
        exfalso
        simp only [pnCExp, Finset.notMem_union, Choreo.pnEff, List.mem_toFinset] at hp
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
        simp only [pnCExp, List.mem_toFinset] at hp
        apply hp
        have hsome : (ps.findIdx? (· == p)).isSome = true := by simp [hi]
        rw [List.findIdx?_isSome, List.any_eq_true] at hsome
        obtain ⟨x, hx, hxp⟩ := hsome
        exact beq_iff_eq.mp hxp ▸ hx
    | call_bot Γ f ps hi => rfl

mutual

lemma ProjVal.bot_of_not_mem
    (hTyped : TypedC 𝔽 𝔻 Θ Γ (.val V) T ē)
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hΓ : Choreo.WFTyCtx Γ)
    (hp : p ∉ pnVal Γ V):
    ProjVal 𝔽 𝔻 p Γ V .bot := by
  cases V with
  | var i =>
    have hLookup : ∃ T', Γ[i]? = some T' ∧ Choreo.TySub Θ T' T := by
      generalize hv : (Choreo.CExp.val (.var i)) = M at hTyped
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
      | boolAt => simp [pnTy]
      | arrow _ _ _ _ _ _ _ _ _ _ hPnT => exact hPnT
    exact ProjVal.var_bot _ _ hLookup (by intro hp'; absurd hp; simp [pnVal, hLookup]; exact hp')
  | lam T body =>
    obtain ⟨_, _, _, _, _, hNodup, _, _, hBody⟩ := Choreo.TypedC.inv_lam hTyped
    simp [pnVal] at hp
    have hBodyProj := ProjCExp.bot_of_not_mem hBody hWFF hWFD (by simp; exact ⟨hNodup, hΓ⟩) hp.2
    exact ProjVal.lam_bot _ _ _ _ (by rw [not_or]; exact hp) hBodyProj
  | com q r =>
    simp [pnVal] at hp
    exact ProjVal.com_bot _ _ _ hp.1 hp.2
  | const c =>
    simp [pnVal] at hp
    exact ProjVal.const_bot _ _ _ hp

lemma ProjCExp.bot_of_not_mem
    (hTyped : TypedC 𝔽 𝔻 Θ Γ M T ē)
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hΓ : Choreo.WFTyCtx Γ)
    (hp : p ∉ pnCExp Γ M):
    ProjCExp 𝔽 𝔻 p Γ M (.val .bot) := by
  cases M with
  | val v => exact ProjCExp.val _ _ _ (ProjVal.bot_of_not_mem hTyped hWFF hWFD hΓ hp)
  | raise eff V =>
    simp only [pnCExp, Finset.notMem_union, Choreo.pnEff, List.mem_toFinset] at hp
    refine ProjCExp.raise_bot _ _ _ ?_ hp.2
    have hnone : eff.params.findIdx? (· == p) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro x hx
      simp only [Bool.eq_false_iff, ne_eq, beq_iff_eq]
      rintro rfl
      exact hp.1 hx
    simp [projEffect, hnone]
  | app V M =>
    obtain ⟨T', ps, _, hV, _, hM⟩ := Choreo.TypedC.inv_app hWFF hWFD hΓ hTyped
    simp [pnCExp] at hp
    have hV1Proj := ProjVal.bot_of_not_mem hV hWFF hWFD hΓ hp.1
    have hM2Proj := ProjCExp.bot_of_not_mem hM hWFF hWFD hΓ hp.2
    exact ProjCExp.app_bot _ _ _ _ _ (by rw [not_or]; exact hp) hV1Proj hM2Proj
  | letIn T M1 M2 =>
    obtain ⟨hpn, hWFT, hM1, hM2⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hTyped
    simp [pnCExp] at hp
    have hM2Proj := ProjCExp.bot_of_not_mem hM2 hWFF hWFD (by simp; exact ⟨hWFT, hΓ⟩) hp.2.2
    exact ProjCExp.letIn_obs _ _ _ _ _ (by rw [not_or]; exact ⟨hp.1, hp.2.1⟩) hM2Proj
  | ite q M M1 M2 =>
    obtain ⟨hq, hM, hM1, hM2⟩ := Choreo.TypedC.inv_ite hTyped
    simp [pnCExp] at hp
    have hM1Proj := ProjCExp.bot_of_not_mem hM1 hWFF hWFD hΓ hp.2.2.1
    have hM2Proj := ProjCExp.bot_of_not_mem hM2 hWFF hWFD hΓ hp.2.2.2
    exact ProjCExp.ite_obs_out _ _ _ _ _ _ _ hp.2.1 _ hp.1 hM1Proj hM2Proj (MergeExp.merge_bot)
  | select q r l M =>
    obtain ⟨hq, hr, hM⟩ := Choreo.TypedC.inv_sel hTyped
    simp [pnCExp] at hp
    have hMProj := ProjCExp.bot_of_not_mem hM hWFF hWFD hΓ hp.2.2
    exact ProjCExp.select_obs _ _ _ _ _ _ hp.1 hp.2.1 hMProj
  | handle M H =>
    obtain ⟨t, ē₀, qs, rs, sig,
          hSub, hESub, hWFtx, hWFtr, hWFtk, hSig, hName, hSigPs, hLen, hNodup, hT1, hTk, hIn, hTkPn,
          hEffBody, hRetBody, hM, _⟩ := Choreo.TypedC.inv_handle hWFF hWFD hΓ hTyped
    cases H with
    | mk eff tx tk effBody tr retBody =>
      simp [Choreo.CHandler.eff, Choreo.CHandler.contVarTy, Choreo.CHandler.effVarTy, Choreo.CHandler.retVarTy,
        Choreo.CHandler.effBody, Choreo.CHandler.retBody] at *
      simp [pnCExp] at hp
      have hMProj := ProjCExp.bot_of_not_mem hM hWFF hWFD hΓ hp.1
      exact ProjCExp.handle_bot _ _ _ (by simp [pnCHandler, Choreo.pnEff] at hp; exact hp.2.1) (by simp [hp])
  | call f ps =>
    simp [pnCExp] at hp
    exact ProjCExp.call_bot _ _ _ (by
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
    | .lam _ body => FreeInNExp (j + 1) body
    | _           => False
  def FreeInNExp (j : Nat) : Network.Exp → Prop
    | .val v           => FreeInNVal j v
    | .app P1 P2       => FreeInNExp j P1 ∨ FreeInNExp j P2
    | .ite P1 P2 P3    => FreeInNExp j P1 ∨ FreeInNExp j P2 ∨ FreeInNExp j P3
    | .select _ _ body => FreeInNExp j body
    | .offer _ brs     => FreeInNBrs j brs
    | .handle body H   => FreeInNExp j body ∨ FreeInNHandler j H
    | .raise _ P       => FreeInNExp j P
    | .call _ _        => False
    | .fix _ _ brs      => FreeInNBrs (j + 1) brs
  def FreeInNHandler (j : Nat) : Network.Handler → Prop
    | .mk _ _ _ bodyEff _ bodyRet =>
        FreeInNExp (j + 2) bodyEff ∨ FreeInNExp (j + 1) bodyRet
  def FreeInNBrs (j : Nat) : List (BrLabel × Network.Exp) → Prop
    | []             => False
    | (_, b) :: rest => FreeInNExp j b ∨ FreeInNBrs j rest
end

-- ─── Free-variable predicates (Choreo) ───────────────────────────────────────
mutual
  def FreeInCVal (j : Nat) : Choreo.Val → Prop
    | .var i      => i = j
    | .lam _ body => FreeInCExp (j + 1) body
    | _           => False
  def FreeInCExp (j : Nat) : Choreo.CExp → Prop
    | .val v           => FreeInCVal j v
    | .app V M       => FreeInCVal j V ∨ FreeInCExp j M
    | .letIn _ M1 M2   => FreeInCExp j M1 ∨ FreeInCExp (j + 1) M2
    | .ite _ M M1 M2   => FreeInCExp j M ∨ FreeInCExp j M1 ∨ FreeInCExp j M2
    | .select _ _ _ M  => FreeInCExp j M
    | .handle M H      => FreeInCExp j M ∨ FreeInCCHandler j H
    | .raise _ V       => FreeInCVal j V
    | .call _ _        => False
  def FreeInCCHandler (j : Nat) : Choreo.CHandler → Prop
    | .mk _ _ _ effBody _ retBody =>
        FreeInCExp (j + 2) effBody ∨ FreeInCExp (j + 1) retBody
end

-- ─── shiftExp c 1 (substExp c w P) = P when ¬ FreeInNExp c P ─────────────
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
        exact congrArg (Network.Val.lam ty) (shift_subst_recover_exp (c + 1) w body hF)
    | .send _, _ | .recv _, _ | .const _, _ | .bot, _ => by
        simp [Network.shiftVal, Network.substVal]
  theorem shift_subst_recover_exp (c : Nat) (w : Network.Val) :
      ∀ P : Network.Exp, ¬ FreeInNExp c P →
      Network.shiftExp c 1 (Network.substExp c w P) = P
    | .val v, hF => by
        simp only [FreeInNExp] at hF
        simp only [Network.shiftExp, Network.substExp]
        exact congrArg Network.Exp.val (shift_subst_recover_val c w v hF)
    | .raise e P, hF => by
        simp only [FreeInNExp] at hF
        simp only [Network.shiftExp, Network.substExp]
        exact congrArg (Network.Exp.raise e) (shift_subst_recover_exp c w P hF)
    | .app P1 P2, hF => by
        simp only [FreeInNExp, not_or] at hF
        simp only [Network.shiftExp, Network.substExp,
                   shift_subst_recover_exp c w P1 hF.1,
                   shift_subst_recover_exp c w P2 hF.2]
    | .ite P1 P2 P3, hF => by
        simp only [FreeInNExp, not_or] at hF
        obtain ⟨h1, h2, h3⟩ := hF
        simp only [Network.shiftExp, Network.substExp,
                   shift_subst_recover_exp c w P1 h1,
                   shift_subst_recover_exp c w P2 h2,
                   shift_subst_recover_exp c w P3 h3]
    | .select p l body, hF => by
        simp only [FreeInNExp] at hF
        simp only [Network.shiftExp, Network.substExp,
                   shift_subst_recover_exp c w body hF]
    | .offer p brs, hF => by
        simp only [FreeInNExp] at hF
        simp only [Network.shiftExp, Network.substExp,
                   shift_subst_recover_brs c w brs hF]
    | .handle body H, hF => by
        simp only [FreeInNExp, not_or] at hF
        simp only [Network.shiftExp, Network.substExp,
                   shift_subst_recover_exp c w body hF.1,
                   shift_subst_recover_handler c w H hF.2]
    | .call f ps, _ => by simp [Network.shiftExp, Network.substExp]
    | .fix t _ brs, hF => by
        simp only [FreeInNExp] at hF
        simp only [Network.shiftExp, Network.substExp,
                   shift_subst_recover_brs (c + 1) w brs hF]
  private theorem shift_subst_recover_handler (c : Nat) (w : Network.Val) :
      ∀ H : Network.Handler, ¬ FreeInNHandler c H →
      Network.shiftHandler c 1 (Network.substHandler c w H) = H
    | .mk eff tx tk bodyEff tr bodyRet, hF => by
        simp only [FreeInNHandler, not_or] at hF
        simp only [Network.shiftHandler, Network.substHandler,
                   shift_subst_recover_exp (c + 2) w bodyEff hF.1,
                   shift_subst_recover_exp (c + 1) w bodyRet hF.2]
  private theorem shift_subst_recover_brs (c : Nat) (w : Network.Val) :
      ∀ brs : List (BrLabel × Network.Exp), ¬ FreeInNBrs c brs →
      Network.shiftBrs c 1 (Network.substBrs c w brs) = brs
    | [], _ => by simp [Network.shiftBrs, Network.substBrs]
    | (l, b) :: rest, hF => by
        simp only [FreeInNBrs, not_or] at hF
        simp only [Network.shiftBrs, Network.substBrs,
                   shift_subst_recover_exp c w b hF.1,
                   shift_subst_recover_brs c w rest hF.2]
end


/-- At an outside observer of a typed handler, the merge of the projected clauses is
never `⊥ ⊔ ⊥` (`TypedC.handle_observer_clause`): it is an offer, the body of the observer's
`fix`.  So requiring an offer in `ProjHandlerOutOfScope` loses no typed choreography. -/
theorem MergeExp.observer_ne_bot (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {Θ : PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ) {M : Choreo.CExp} {H : Choreo.CHandler}
    {τ : Choreo.Ty} {ē : EffSet} {p : PName} {E R merged : Exp}
    (hT : TypedC 𝔽 𝔻 Θ Γ (.handle M H) τ ē) (hps : p ∉ H.eff.params)
    (hpH : p ∈ pnCHandler Γ H)
    (hE : ProjCExp 𝔽 𝔻 p (H.contVarTy :: H.effVarTy :: Γ) H.effBody E)
    (hR : ProjCExp 𝔽 𝔻 p (H.retVarTy :: Γ) H.retBody R)
    (hM : MergeExp E (Network.shiftExp 0 1 R) merged) : merged ≠ .val .bot := by
  intro hBot
  generalize hB : Network.shiftExp 0 1 R = B at hM
  cases hM with
  | merge_bot =>
      have hR' : R = .val .bot := Network.shiftExp_eq_bot_iff.mp hB
      rcases TypedC.handle_observer_clause hWFF hWFD hΓ hT hps hpH with hx | hx
      · exact (ProjCExp.eq_bot_iff hE).mp rfl hx
      · exact (ProjCExp.eq_bot_iff hR).mp hR' hx
  | merge_offer => cases hBot

end Choreff
