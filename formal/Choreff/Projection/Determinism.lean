import Choreff.Network.Subst.Shift
import Choreff.Network.Typing
import Choreff.Projection.Defs

/-!
# Projection is deterministic

`ProjChoreo.inj_eq` and its `ProjVal` / handler / `MergeProc` companions.
-/

-- Properties of Projection (§5.2 of choreo-par.lyx).
--
-- Convention: F D are the global effect/process signatures shared throughout.
-- Every ProjChoreo/ProjVal constructor carries a TypedC hypothesis internally,
-- so theorem statements no longer need a separate TypedC hypothesis — it is
-- extracted by case-analysis on the projection derivation.

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal TypedC PCtx)
open Network  (ProcRed PLabel Proc)

/-- A merge other than `⊥` is an offer, i.e. a legal `μ` body. -/
theorem MergeProc.muBody {P1 P2 P : Network.Proc} (h : MergeProc P1 P2 P)
    (hNe : P ≠ .val .bot) : Network.MuBody P := by
  cases h
  · exact absurd rfl hNe
  · trivial

theorem MergeProc.inj_eq:
  MergeProc P1 P2 merged → MergeProc P1 P2 merged' → merged = merged' := by
  intro h1 h2
  cases h1 with
  | merge_bot => cases h2 with | merge_bot => rfl
  | merge_offer => cases h2 with | merge_offer => rfl

mutual

-- Projection uniqueness: ProjChoreo and ProjVal each determine a unique result.
-- Proof uses bidirectional type checking via ‹_› (anonymous constructor search).
-- Remaining sorries:
--   (a) com_send vs com_recv in ProjVal.inj_eq: simp_all leaves ⊢ False with no
--       hypotheses; requires p ≠ q guard on the constructors to be provable.
--   (b) ite_owner vs ite_obs_in/ite_obs_out: needs TypedC uniqueness (for vs
--       ite_obs_in) and ProjChoreo.eq_bot_iff (p ∈ pnTy tM → p ∈ pnChoreo Γ M, for vs
--       ite_obs_out); both lemmas are TODO.

theorem ProjChoreo.inj_eq {Γ M P1 P2}:
    ProjChoreo F D p Γ M P1 → ProjChoreo F D p Γ M P2 → P1 = P2
  -- val
  | .val _ _ _ hvP1, .val _ _ _ hvP2 =>
      congrArg Network.Proc.val (ProjVal.inj_eq hvP1 hvP2)
  -- app
  | .app_in _ _ _ _ _ _ h1 h2, .app_in _ _ _ _ _ _ h1' h2' =>
      by simp [ProjVal.inj_eq h1 h1', ProjChoreo.inj_eq h2 h2']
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
      by simp [ProjChoreo.inj_eq h1 h1', ProjChoreo.inj_eq h2 h2']
  | .letIn_in _ _ _ _ _ _ hp _ _, .letIn_obs _ _ _ _ _ hp' _ => absurd hp hp'
  | .letIn_obs _ _ _ _ _ hp' _, .letIn_in _ _ _ _ _ _ hp _ _ => absurd hp hp'
  | .letIn_obs _ _ _ _ _ _ h2, .letIn_obs _ _ _ _ _ _ h2' => by
      have heq := ProjChoreo.inj_eq h2 h2'
      -- heq : shiftProc 0 1 P1 = shiftProc 0 1 P2; recover P1 = P2 via subst_shift_cancel
      have hh := Network.subst_shift_cancel 0 Network.Val.bot P1
      rw [heq] at hh
      exact hh.symm.trans (Network.subst_shift_cancel 0 Network.Val.bot P2)
  -- ite
  | .ite_owner _ _ _ _ _ _ _ hM hM1 hM2, .ite_owner _ _ _ _ _ _ _ hM' hM1' hM2' =>
      by simp [ProjChoreo.inj_eq hM hM', ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2']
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
      have e1 := ProjChoreo.inj_eq hM1 hM1'
      have e2 := ProjChoreo.inj_eq hM2 hM2'
      rw [←e1, ←e2] at hMerge'
      simp [ProjChoreo.inj_eq hM hM', MergeProc.inj_eq hMerge hMerge']
  | .ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _, .ite_owner _ _ _ _ _ _ _ _ _ _ => by
      contradiction
  | .ite_obs_out _ _ _ _ _ _ _ hpM' _ _ _ _ _, .ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _ =>
      absurd hpM hpM'
  | .ite_obs_out _ _ _ _ PM1 PM2 merged _ _ _ hM1 hM2 hMerge,
    .ite_obs_out _ _ _ _ PM1' PM2' merged' _ _ _ hM1' hM2' hMerge' => by
      have e1 := ProjChoreo.inj_eq hM1 hM1'
      have e2 := ProjChoreo.inj_eq hM2 hM2'
      rw [←e1, ←e2] at hMerge'
      simp [MergeProc.inj_eq hMerge hMerge']
  -- select
  | .select_sender _ _ _ _ _ _ hM, .select_sender _ _ _ _ _ _ hM' =>
      by simp [ProjChoreo.inj_eq hM hM']
  | .select_sender _ _ _ _ _ hpq _, .select_receiver _ _ _ _ _ _ _ => by simp_all
  | .select_sender _ _ _ _ _ hpq _, .select_obs _ _ _ _ _ _ hpq' _ _ => by simp_all
  | .select_receiver _ _ _ _ _ _ _, .select_sender _ _ _ _ _ hpq _ => by simp_all
  | .select_receiver _ _ _ _ _ _ hM, .select_receiver _ _ _ _ _ _ hM' =>
      by simp [ProjChoreo.inj_eq hM hM']
  | .select_receiver _ _ _ _ _ _ _, .select_obs _ _ _ _ _ _ _ hpr _ => by simp_all
  | .select_obs _ _ _ _ _ _ hpq _ _, .select_sender _ _ _ _ _ _ _ => by simp_all
  | .select_obs _ _ _ _ _ _ _ hpr _, .select_receiver _ _ _ _ _ _ _ => by simp_all
  | .select_obs _ _ _ _ _ _ _ _ hM, .select_obs _ _ _ _ _ _ _ _ hM' =>
      ProjChoreo.inj_eq hM hM'
  -- handle
  | .handle_in _ _ _ _ _ _ hM hh, .handle_in _ _ _ _ _ _ hM' hh' =>
      by simp [ProjChoreo.inj_eq hM hM', ProjHandlerInScope.inj_eq hh hh']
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

theorem ProjVal.inj_eq {Γ v vP1 vP2}:
    ProjVal F D Γ p v vP1 → ProjVal F D Γ p v vP2 → vP1 = vP2
  -- var
  | .var_in _ _ _ _, .var_in _ _ _ _ => rfl
  | .var_in _ _ _ hp, .var_bot _ _ _ hp' => by simp_all
  | .var_bot _ _ _ hp', .var_in _ _ _ hp => by simp_all
  | .var_bot _ _ _ _, .var_bot _ _ _ _ => rfl
  -- lam
  | .lam_in _ _ _ _ _ hb, .lam_in _ _ _ _ _ hb' =>
      congrArg (Network.Val.lam _) (ProjChoreo.inj_eq hb hb')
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

theorem ProjHandlerInScope.inj_eq {Γ h nh1 nh2}
    (hd : ProjHandlerInScope F D Γ p h nh1) (hd' : ProjHandlerInScope F D Γ p h nh2) :
    nh1 = nh2 :=
  match hd, hd' with
  | .mk _ _ _ _ _ _ _ _ _ _ hEff hEffBody hRetBody,
    .mk _ _ _ _ _ _ _ _ _ _ hEff' hEffBody' hRetBody' => by
      have heff  := Option.some.inj (hEff.symm.trans hEff')
      have hbody := ProjChoreo.inj_eq hEffBody hEffBody'
      have hret  := ProjChoreo.inj_eq hRetBody hRetBody'
      simp [heff, hbody, hret]

theorem ProjHandlerOutOfScope.inj_eq {Γ h fp1 fp2}
    (hd : ProjHandlerOutOfScope F D Γ p h fp1) (hd' : ProjHandlerOutOfScope F D Γ p h fp2) :
    fp1 = fp2 :=
  match hd, hd' with
  | .mk _ _ _ _ _ _ _ bodyEff bodyRet merged hEffBody hRetBody hMerge hNe,
    .mk _ _ _ _ _ _ _ bodyEff' bodyRet' merged' hEffBody' hRetBody' hMerge' hNe' => by
      have hbody := ProjChoreo.inj_eq hEffBody hEffBody'
      have hret  := ProjChoreo.inj_eq hRetBody hRetBody'
      rw [←hbody, ←hret] at hMerge'
      simp [MergeProc.inj_eq hMerge hMerge']
end

end Choreff
