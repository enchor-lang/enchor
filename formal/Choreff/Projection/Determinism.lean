import Choreff.Network.Subst.Shift
import Choreff.Projection.Defs

/-!
# Projection is deterministic

`ProjCExp.inj_eq` and its `ProjVal` / handler / `MergeExp` companions.
-/

-- Convention: 𝔽 𝔻 are the global effect/process signatures shared throughout.

namespace Choreff

open Choreo (pnTy pnCExp pnCHandler pnVal TypedC PCtx)
open Network  (ProcRed Action Exp)

theorem MergeExp.inj_eq:
  MergeExp P1 P2 merged → MergeExp P1 P2 merged' → merged = merged' := by
  intro h1 h2
  cases h1 with
  | merge_bot => cases h2 with | merge_bot => rfl
  | merge_offer => cases h2 with | merge_offer => rfl

mutual

-- Projection uniqueness: ProjCExp and ProjVal each determine a unique result.
-- Proof uses bidirectional type checking via ‹_› (anonymous constructor search).
-- Remaining sorries:
--   (a) com_send vs com_recv in ProjVal.inj_eq: simp_all leaves ⊢ False with no
--       hypotheses; requires p ≠ q guard on the constructors to be provable.
--   (b) ite_owner vs ite_obs_in/ite_obs_out: needs TypedC uniqueness (for vs
--       ite_obs_in) and ProjCExp.eq_bot_iff (p ∈ pnTy tM → p ∈ pnCExp Γ M, for vs
--       ite_obs_out); both lemmas are TODO.

theorem ProjCExp.inj_eq {Γ M P1 P2}:
    ProjCExp 𝔽 𝔻 p Γ M P1 → ProjCExp 𝔽 𝔻 p Γ M P2 → P1 = P2
  -- val
  | .val _ _ _ hvP1, .val _ _ _ hvP2 =>
      congrArg Network.Exp.val (ProjVal.inj_eq hvP1 hvP2)
  -- app
  | .app_in _ _ _ _ _ _ h1 h2, .app_in _ _ _ _ _ _ h1' h2' =>
      by simp [ProjVal.inj_eq h1 h1', ProjCExp.inj_eq h2 h2']
  | .app_in _ _ _ _ _ hp _ _, .app_bot _ _ _ _ _ hp' _ _ => absurd hp hp'
  | .app_bot _ _ _ _ _ hp _ _, .app_in _ _ _ _ _ hp' _ _ => absurd hp' hp
  | .app_bot _ _ _ _ _ _ _ _, .app_bot _ _ _ _ _ _ _ _ => rfl
  -- raise
  | .raise_in _ _ _ _ _ h hv, .raise_in _ _ _ _ _ h' hv' => by
      simp [Option.some.inj (h.symm.trans h'), ProjVal.inj_eq hv hv']
  | .raise_in _ _ _ _ _ h _, .raise_bot _ _ _ h' _ => by simp_all
  | .raise_bot _ _ _ h _, .raise_in _ _ _ _ _ h' _ => by simp_all
  | .raise_bot _ _ _ _ _, .raise_bot _ _ _ _ _ => rfl
  -- letIn
  | .letIn_in _ _ _ _ _ _ _ h1 h2, .letIn_in _ _ _ _ _ _ _ h1' h2' =>
      by simp [ProjCExp.inj_eq h1 h1', ProjCExp.inj_eq h2 h2']
  | .letIn_in _ _ _ _ _ _ hp _ _, .letIn_obs _ _ _ _ _ hp' _ => absurd hp hp'
  | .letIn_obs _ _ _ _ _ hp' _, .letIn_in _ _ _ _ _ _ hp _ _ => absurd hp hp'
  | .letIn_obs _ _ _ _ _ _ h2, .letIn_obs _ _ _ _ _ _ h2' => by
      have heq := ProjCExp.inj_eq h2 h2'
      -- heq : shiftExp 0 1 P1 = shiftExp 0 1 P2; recover P1 = P2 via subst_shift_cancel
      have hh := Network.subst_shift_cancel 0 Network.Val.bot P1
      rw [heq] at hh
      exact hh.symm.trans (Network.subst_shift_cancel 0 Network.Val.bot P2)
  -- ite
  | .ite_owner _ _ _ _ _ _ _ hM hM1 hM2, .ite_owner _ _ _ _ _ _ _ hM' hM1' hM2' =>
      by simp [ProjCExp.inj_eq hM hM', ProjCExp.inj_eq hM1 hM1', ProjCExp.inj_eq hM2 hM2']
  | .ite_owner _ _ _ _ _ _ _ _ _ _, .ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _ => by
      simp_all [Ne]
  | .ite_owner _ _ _ _ _ _ _ _ _ _, .ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _ => by
      exact absurd rfl hpq
  | .ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _, .ite_owner _ _ _ _ _ _ _ _ _ _ => by
      exact absurd rfl hpq
  | .ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _, .ite_obs_out _ _ _ _ _ _ _ hpM' _ _ _ _ _ =>
      absurd hpM hpM'
  | .ite_obs_in _ _ _ _ PM PM1 PM2 merged _ _ _ hM hM1 hM2 hMerge,
    .ite_obs_in _ _ _ _ PM' PM1' PM2' merged' _ _ _ hM' hM1' hM2' hMerge' => by
      have e1 := ProjCExp.inj_eq hM1 hM1'
      have e2 := ProjCExp.inj_eq hM2 hM2'
      rw [←e1, ←e2] at hMerge'
      simp [ProjCExp.inj_eq hM hM', MergeExp.inj_eq hMerge hMerge']
  | .ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _, .ite_owner _ _ _ _ _ _ _ _ _ _ => by
      contradiction
  | .ite_obs_out _ _ _ _ _ _ _ hpM' _ _ _ _ _, .ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _ =>
      absurd hpM hpM'
  | .ite_obs_out _ _ _ _ PM1 PM2 merged _ _ _ hM1 hM2 hMerge,
    .ite_obs_out _ _ _ _ PM1' PM2' merged' _ _ _ hM1' hM2' hMerge' => by
      have e1 := ProjCExp.inj_eq hM1 hM1'
      have e2 := ProjCExp.inj_eq hM2 hM2'
      rw [←e1, ←e2] at hMerge'
      simp [MergeExp.inj_eq hMerge hMerge']
  -- select
  | .select_sender _ _ _ _ _ _ hM, .select_sender _ _ _ _ _ _ hM' =>
      by simp [ProjCExp.inj_eq hM hM']
  | .select_sender _ _ _ _ _ hpq _, .select_receiver _ _ _ _ _ _ _ => by simp_all
  | .select_sender _ _ _ _ _ hpq _, .select_obs _ _ _ _ _ _ hpq' _ _ => by simp_all
  | .select_receiver _ _ _ _ _ _ _, .select_sender _ _ _ _ _ hpq _ => by simp_all
  | .select_receiver _ _ _ _ _ _ hM, .select_receiver _ _ _ _ _ _ hM' =>
      by simp [ProjCExp.inj_eq hM hM']
  | .select_receiver _ _ _ _ _ _ _, .select_obs _ _ _ _ _ _ _ hpr _ => by simp_all
  | .select_obs _ _ _ _ _ _ hpq _ _, .select_sender _ _ _ _ _ _ _ => by simp_all
  | .select_obs _ _ _ _ _ _ _ hpr _, .select_receiver _ _ _ _ _ _ _ => by simp_all
  | .select_obs _ _ _ _ _ _ _ _ hM, .select_obs _ _ _ _ _ _ _ _ hM' =>
      ProjCExp.inj_eq hM hM'
  -- handle
  | .handle_in _ _ _ _ _ _ hM hh, .handle_in _ _ _ _ _ _ hM' hh' =>
      by simp [ProjCExp.inj_eq hM hM', ProjHandlerInScope.inj_eq hh hh']
  | .handle_in _ _ _ _ _ hps _ _, .handle_handler _ _ _ _ hps' _ _ _ => absurd hps hps'
  | .handle_in _ _ _ _ _ hps _ _, .handle_bot _ _ _ hps' _ => absurd hps hps'
  | .handle_handler _ _ _ _ hps _ _ _, .handle_in _ _ _ _ _ hps' _ _ => absurd hps' hps
  | .handle_handler _ _ _ _ _ _ _ hh, .handle_handler _ _ _ _ _ _ _ hh' =>
      ProjHandlerOutOfScope.inj_eq hh hh'
  | .handle_handler _ _ _ _ _ _ hpn _, .handle_bot _ _ _ _ hpn' => absurd (Finset.mem_union_right _ hpn) hpn'
  | .handle_bot _ _ _ hps _, .handle_in _ _ _ _ _ hps' _ _ => absurd hps' hps
  | .handle_bot _ _ _ _ hpn, .handle_handler _ _ _ _ _ _ hpn' _ => absurd (Finset.mem_union_right _ hpn') hpn
  | .handle_bot _ _ _ _ _, .handle_bot _ _ _ _ _ => rfl
  -- call
  | .call_in _ _ _ _ h, .call_in _ _ _ _ h' =>
      by simp [Option.some.inj (h.symm.trans h')]
  | .call_in _ _ _ _ h, .call_bot _ _ _ h' => by simp_all
  | .call_bot _ _ _ h, .call_in _ _ _ _ h' => by simp_all
  | .call_bot _ _ _ _, .call_bot _ _ _ _ => rfl

theorem ProjVal.inj_eq {Γ V vP1 vP2}:
    ProjVal 𝔽 𝔻 Γ p V vP1 → ProjVal 𝔽 𝔻 Γ p V vP2 → vP1 = vP2
  -- var
  | .var_in _ _ _ _, .var_in _ _ _ _ => rfl
  | .var_in _ _ _ hp, .var_bot _ _ _ hp' => by simp_all
  | .var_bot _ _ _ hp', .var_in _ _ _ hp => by simp_all
  | .var_bot _ _ _ _, .var_bot _ _ _ _ => rfl
  -- lam
  | .lam_in _ _ _ _ _ hb, .lam_in _ _ _ _ _ hb' =>
      congrArg (Network.Val.lam _) (ProjCExp.inj_eq hb hb')
  | .lam_in _ _ _ _ hp _, .lam_bot _ _ _ _ hp' _ => absurd hp hp'
  | .lam_bot _ _ _ _ hp' _, .lam_in _ _ _ _ hp _ => absurd hp hp'
  | .lam_bot _ _ _ _ _ _, .lam_bot _ _ _ _ _ _ => rfl
  -- com
  | .com_send _ _ _, .com_send _ _ _ => rfl
  | .com_send _ _ _, .com_recv _ _ _ => by simp_all
  | .com_recv _ _ _, .com_send _ _ _ => by simp_all
  | .com_recv _ _ _, .com_recv _ _ _ => rfl
  | .com_send _ _ _, .com_bot _ _ _ hq _ => by simp_all
  | .com_bot _ _ _ hq _, .com_send _ _ _ => by simp_all
  | .com_recv _ _ _, .com_bot _ _ _ _ hr => by simp_all
  | .com_bot _ _ _ _ hr, .com_recv _ _ _ => by simp_all
  | .com_bot _ _ _ _ _, .com_bot _ _ _ _ _ => rfl
  -- const
  | .const_in _ _, .const_in _ _ => rfl
  | .const_in _ _, .const_bot _ _ _ h => by simp_all
  | .const_bot _ _ _ h, .const_in _ _ => by simp_all
  | .const_bot _ _ _ _, .const_bot _ _ _ _ => rfl

theorem ProjHandlerInScope.inj_eq {Γ H Hn₁ Hn₂}
    (hd : ProjHandlerInScope 𝔽 𝔻 Γ p H Hn₁) (hd' : ProjHandlerInScope 𝔽 𝔻 Γ p H Hn₂) :
    Hn₁ = Hn₂ :=
  match hd, hd' with
  | .mk _ _ _ _ _ _ _ _ _ _ hEff hEffBody hRetBody,
    .mk _ _ _ _ _ _ _ _ _ _ hEff' hEffBody' hRetBody' => by
      have heff  := Option.some.inj (hEff.symm.trans hEff')
      have hbody := ProjCExp.inj_eq hEffBody hEffBody'
      have hret  := ProjCExp.inj_eq hRetBody hRetBody'
      simp [heff, hbody, hret]

theorem ProjHandlerOutOfScope.inj_eq {Γ H fp1 fp2}
    (hd : ProjHandlerOutOfScope 𝔽 𝔻 Γ p H fp1) (hd' : ProjHandlerOutOfScope 𝔽 𝔻 Γ p H fp2) :
    fp1 = fp2 :=
  match hd, hd' with
  | .mk _ _ _ _ _ _ _ bodyEff bodyRet q brs hEffBody hRetBody hMerge,
    .mk _ _ _ _ _ _ _ bodyEff' bodyRet' q' brs' hEffBody' hRetBody' hMerge' => by
      have hbody := ProjCExp.inj_eq hEffBody hEffBody'
      have hret  := ProjCExp.inj_eq hRetBody hRetBody'
      rw [←hbody, ←hret] at hMerge'
      obtain ⟨rfl, rfl⟩ := Network.Exp.offer.inj (MergeExp.inj_eq hMerge hMerge')
      rfl
end

end Choreff
