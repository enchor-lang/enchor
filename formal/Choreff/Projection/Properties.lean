import Choreff.Projection
import Choreff.Choreo.Properties
import Choreff.Network.Semantics
import Choreff.Projection.Prophecy

-- Properties of Projection (§5.2 of choreo-par.lyx).
--
-- Convention: F D are the global effect/process signatures shared throughout.
-- Every ProjChoreo/ProjVal constructor carries a TypedC hypothesis internally,
-- so theorem statements no longer need a separate TypedC hypothesis — it is
-- extracted by case-analysis on the projection derivation.

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx Steppable)
open Network  (ProcRed PLabel Proc)
open Projection (DegenerateCtx DegenerateFrame DegenerateHdlCtx)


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
--       ite_obs_in) and lem_proj_bot (p ∈ pnTy tM → p ∈ pnChoreo Γ M, for vs
--       ite_obs_out); both lemmas are TODO.

theorem ProjChoreo.inj_eq {Γ M P1 P2}:
    ProjChoreo F D hWFF hWFD p Γ M P1 → ProjChoreo F D hWFF hWFD p Γ M P2 → P1 = P2
  -- val
  | .val _ _ _ hvP1, .val _ _ _ hvP2 =>
      congrArg Network.Proc.val (ProjVal.inj_eq hvP1 hvP2)
  -- app
  | .app_in _ _ _ _ _ _ h1 h2, .app_in _ _ _ _ _ _ h1' h2' =>
      by simp [ProjChoreo.inj_eq h1 h1', ProjChoreo.inj_eq h2 h2']
  | .app_in _ _ _ _ _ hp _ _, .app_bot _ _ _ _ _ hp' _ _ => absurd hp hp'
  | .app_bot _ _ _ _ _ hp _ _, .app_in _ _ _ _ _ hp' _ _ => absurd hp' hp
  | .app_bot _ _ _ _ _ _ _ _, .app_bot _ _ _ _ _ _ _ _ => rfl
  -- letIn
  | .letIn_in _ _ _ _ _ _ _ h1 h2, .letIn_in _ _ _ _ _ _ _ h1' h2' =>
      by simp [ProjChoreo.inj_eq h1 h1', ProjChoreo.inj_eq h2 h2']
  | .letIn_in _ _ _ _ _ _ hp _ _, .letIn_obs _ _ _ _ _ hp' _ => absurd hp hp'
  | .letIn_obs _ _ _ _ _ hp' _, .letIn_in _ _ _ _ _ _ hp _ _ => absurd hp hp'
  | .letIn_obs _ _ _ _ _ _ h2, .letIn_obs _ _ _ _ _ _ h2' =>
      ProjChoreo.inj_eq h2 h2'
  -- ite
  | .ite_owner _ _ _ _ _ _ _ _ hM hM1 hM2, .ite_owner _ _ _ _ _ _ _ _ hM' hM1' hM2' =>
      by simp [ProjChoreo.inj_eq hM hM', ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2']
  | .ite_owner _ _ _ _ _ _ _ hTypedM _ _ _, .ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq hTypedM' _ _ _ _ => by
      absurd hpq
      exact Choreo.lem_baseat_participant_unique F D hWFF hWFD _ _ _ _ _ _ _ _ _ _ hTypedM hTypedM'
  | .ite_owner _ _ _ _ _ _ _ hTypedM _ _ _, .ite_obs_out _ _ _ _ _ _ _ hpM _ _ _ => by
      absurd hpM
      exact Choreo.lem_baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hTypedM
  | .ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq hTypedM' _ _ _ _, .ite_owner _ _ _ _ _ _ _ hTypedM _ _ _ => by
      absurd hpq
      exact Choreo.lem_baseat_participant_unique F D hWFF hWFD _ _ _ _ _ _ _ _ _ _ hTypedM hTypedM'
  | .ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _ _, .ite_obs_out _ _ _ _ _ _ _ hpM' _ _ _ =>
      absurd hpM hpM'
  | .ite_obs_in _ _ _ _ PM PM1 PM2 merged _ _ _ _ hM hM1 hM2 hMerge,
    .ite_obs_in _ _ _ _ PM' PM1' PM2' merged' _ _ _ _ hM' hM1' hM2' hMerge' => by
      have e1 := ProjChoreo.inj_eq hM1 hM1'
      have e2 := ProjChoreo.inj_eq hM2 hM2'
      rw [←e1, ←e2] at hMerge'
      simp [ProjChoreo.inj_eq hM hM', MergeProc.inj_eq hMerge hMerge']
  | .ite_obs_out _ _ _ _ _ _ _ hpM _ _ _, .ite_owner _ _ _ _ _ _ _ hTypedM' _ _ _ => by
      absurd hpM
      exact Choreo.lem_baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hTypedM'
  | .ite_obs_out _ _ _ _ _ _ _ hpM' _ _ _, .ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _ _ =>
      absurd hpM hpM'
  | .ite_obs_out _ _ _ _ PM1 PM2 merged _ hM1 hM2 hMerge,
    .ite_obs_out _ _ _ _ PM1' PM2' merged' _ hM1' hM2' hMerge' => by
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
  | .handle_in _ _ _ _ _ hps _ _, .handle_handler _ _ _ _ _ hps' _ _ _ => absurd hps hps'
  | .handle_in _ _ _ _ _ hps _ _, .handle_obs _ _ _ _ hps' _ _ => absurd hps hps'
  | .handle_handler _ _ _ _ _ hps _ _ _, .handle_in _ _ _ _ _ hps' _ _ => absurd hps' hps
  | .handle_handler _ _ _ _ _ _ _ hM hh, .handle_handler _ _ _ _ _ _ _ hM' hh' =>
      by simp [ProjChoreo.inj_eq hM hM', ProjHandlerOutOfScope.inj_eq hh hh']
  | .handle_handler _ _ _ _ _ _ hpn _ _, .handle_obs _ _ _ _ _ hpn' _ => absurd hpn hpn'
  | .handle_obs _ _ _ _ hps _ _, .handle_in _ _ _ _ _ hps' _ _ => absurd hps' hps
  | .handle_obs _ _ _ _ _ hpn _, .handle_handler _ _ _ _ _ _ hpn' _ _ => absurd hpn' hpn
  | .handle_obs _ _ _ _ _ _ hM, .handle_obs _ _ _ _ _ _ hM' =>
      ProjChoreo.inj_eq hM hM'
  -- call
  | .call_in _ _ _ _ h, .call_in _ _ _ _ h' =>
      by simp [Option.some.inj (h.symm.trans h')]
  | .call_in _ _ _ _ h, .call_bot _ _ _ h' => by simp_all
  | .call_bot _ _ _ h, .call_in _ _ _ _ h' => by simp_all
  | .call_bot _ _ _ _, .call_bot _ _ _ _ => rfl

theorem ProjVal.inj_eq {Γ v vP1 vP2}:
    ProjVal F D hWFF hWFD Γ p v vP1 → ProjVal F D hWFF hWFD Γ p v vP2 → vP1 = vP2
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
  -- raise
  | .raise_in _ _ _ h, .raise_in _ _ _ h' =>
      congrArg Network.Val.raise (Option.some.inj (h.symm.trans h'))
  | .raise_in _ _ _ h, .raise_bot _ _ h' => by simp_all
  | .raise_bot _ _ h, .raise_in _ _ _ h' => by simp_all
  | .raise_bot _ _ _, .raise_bot _ _ _ => rfl

theorem ProjHandlerInScope.inj_eq {Γ h nh1 nh2}
    (hd : ProjHandlerInScope F D hWFF hWFD Γ p h nh1) (hd' : ProjHandlerInScope F D hWFF hWFD Γ p h nh2) :
    nh1 = nh2 :=
  match hd, hd' with
  | .mk _ _ _ _ _ _ _ _ _ _ hEff hEffBody hRetBody,
    .mk _ _ _ _ _ _ _ _ _ _ hEff' hEffBody' hRetBody' => by
      have heff  := Option.some.inj (hEff.symm.trans hEff')
      have hbody := ProjChoreo.inj_eq hEffBody hEffBody'
      have hret  := ProjChoreo.inj_eq hRetBody hRetBody'
      simp [heff, hbody, hret]

theorem ProjHandlerOutOfScope.inj_eq {Γ h fp1 fp2}
    (hd : ProjHandlerOutOfScope F D hWFF hWFD Γ p h fp1) (hd' : ProjHandlerOutOfScope F D hWFF hWFD Γ p h fp2) :
    fp1 = fp2 :=
  match hd, hd' with
  | .mk _ _ _ _ _ _ _ bodyEff bodyRet merged hEffBody hRetBody hMerge,
    .mk _ _ _ _ _ _ _ bodyEff' bodyRet' merged' hEffBody' hRetBody' hMerge' => by
      have hbody := ProjChoreo.inj_eq hEffBody hEffBody'
      have hret  := ProjChoreo.inj_eq hRetBody hRetBody'
      rw [←hbody, ←hret] at hMerge'
      simp [MergeProc.inj_eq hMerge hMerge']
end

-- ─── Silent multi-step reduction on processes ─────────────────────────────────

private inductive ProcSilentSteps (D : List Network.ProcDef) :
    Network.Proc → Network.Proc → Prop where
  | refl (P : Network.Proc) : ProcSilentSteps D P P
  | step {P Q R : Network.Proc} :
      Network.ProcRed D P .silent Q →
      ProcSilentSteps D Q R →
      ProcSilentSteps D P R

-- ─── Bound handlers ───────────────────────────────────────────────────────────

private def Choreo.Frame.boundHandler : Choreo.Frame → Option Effect
  | .handle h => some h.eff
  | _         => none

private def Network.Frame.boundHandler : Network.Frame → Option Effect
  | .handle h => some h.eff
  | _         => none

-- ─── §5.2 Lemma 1 ────────────────────────────────────────────────────────────
-- Encoded in the definition: ProjVal F D returns a Network.Val.

-- ─── §5.2 Lemma 2: Bottom iff not-participant ────────────────────────────────
-- TODO: Replace pnChoreo with pnChoreoCtx (context-aware).

-- theorem lem_proj_bot_val
--     -- (Γ : List Choreo.Ty) (V : Choreo.Val) (p : PName)
--     -- (hP : ProjVal F D hWFF hWFD p Γ V v)
--     -- (hTyped : TypedC F D Θ Γ M T ē)
--     :
--     ProjVal F D hWFF hWFD p Γ V .bot ↔ p ∉ pnVal Γ V := by
--   constructor
--   · intro hv
--     cases hv with
--     | var_bot Γ i hLookup hp => simp [pnVal, hLookup]; exact hp
--     | lam_bot Γ t body bodyP hp => simp [pnVal]; rw [not_or] at hp; exact hp
--     | com_bot Γ q r hq hr => simp [pnVal]; exact ⟨hq, hr⟩
--     | const_bot Γ q c h => simp [pnVal]; exact h
--       -- TODO: deduce conclusion from h
--     | raise_bot Γ eff h =>
--         simp only [pnVal, Choreo.pnEff, List.mem_toFinset]
--         intro hmem
--         simp only [projEffect] at h
--         split at h
--         · rename_i hfind
--           exact absurd ((List.findIdx?_eq_none_iff.mp hfind) p hmem) (by simp)
--         · simp at h
--     | _ => contradiction
--   · intro hp
--     cases V with
--     | var x => simp [pnVal] at hp;
    -- | var_in Γ i hLookup hp' => simp [pnVal, hLookup] at hp; contradiction
    -- | lam_in Γ t body bodyP hp' hbody => simp [pnVal] at hp; rw [←not_or] at hp; contradiction
    -- | com_send Γ q => simp [pnVal] at hp
    -- | com_recv Γ q => simp [pnVal] at hp
    -- | const_in Γ c => simp [pnVal] at hp
    -- | raise_in Γ eff e h =>
    --     exfalso
    --     simp only [pnVal, Choreo.pnEff, List.mem_toFinset] at hp
    --     simp only [projEffect] at h
    --     split at h
    --     · simp at h
    --     · rename_i hfind
    --       apply hp
    --       have hsome : (eff.params.findIdx? (· == p)).isSome = true := by simp [hfind]
    --       rw [List.findIdx?_isSome, List.any_eq_true] at hsome
    --       obtain ⟨x, hx, hxp⟩ := hsome
    --       exact beq_iff_eq.mp hxp ▸ hx
    -- | _ => rfl

-- theorem lem_proj_bot
--     -- (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
--     -- (Γ : List Choreo.Ty) (M : Choreo.Choreo) (p : PName)
--     -- (hP : ProjChoreo F D hWFF hWFD p Γ M P)
--     -- (hTyped : TypedC F D Θ Γ M T ē)
--     :
--     ProjChoreo F D hWFF hWFD p Γ M (.val .bot) ↔ p ∉ pnChoreo Γ M := by
--   constructor
--   · intro hBot
--     cases hBot with
--     | val Γ v vP hv => sorry
--         -- simp only [pnChoreo]
--         -- exact (lem_proj_bot_val hv).mp (by simp at hBot; exact hBot)
--     -- | app_in => simp at hBot
--     | app_bot Γ M1 M2 P1 P2 hp' hM1 hM2 =>
--         simp only [pnChoreo, Finset.notMem_union]
--         exact not_or.mp hp'
--     -- | letIn_in => simp at hBot
--     | letIn_obs Γ T M1 M2 P2 hp' hM2 =>
--         simp only [pnChoreo, Finset.notMem_union]
--         exact ⟨⟨(not_or.mp hp').1, (not_or.mp hp').2⟩, lem_proj_bot.mp hM2⟩
--     -- | ite_owner => simp at hBot
--     -- | ite_obs_in => simp at hBot
--     | ite_obs_out Γ M M1 M2 PM1 PM2 merged hpM hM1 hM2 hMerge =>
--         -- rw [hBot] at hMerge
--         have hPMs : PM1 = .val .bot ∧ PM2 = .val .bot := by
--           cases hMerge with | merge_bot => simp
--         simp only [pnChoreo, Finset.notMem_union]
--         obtain ⟨rfl, rfl⟩ := hPMs
--         exact ⟨⟨hpM, lem_proj_bot.mp hM1⟩, lem_proj_bot.mp hM2⟩
--     -- | select_sender => simp at hBot
--     -- | select_receiver => simp at hBot
--     | select_obs Γ q r l M PM hpq hpr hM =>
--         simp [pnChoreo, hpq, hpr, lem_proj_bot.mp hM]
--     -- | handle_in => simp at hBot
--     -- | handle_handler => simp at hBot
--     | handle_obs Γ M h PM hps hpn hM =>
--         simp only [pnChoreo, Finset.notMem_union]
--         exact ⟨lem_proj_bot.mp hM, hpn⟩
--     -- | call_in => simp at hBot
--     | call_bot Γ f ps hi =>
--         simp only [pnChoreo, List.mem_toFinset]
--         intro hmem
--         exact absurd ((List.findIdx?_eq_none_iff.mp hi) p hmem) (by simp)
--   · intro hp
--     cases M with
--     | val => sorry
--     | app M1 M2 => simp [pnChoreo] at hp; exact ProjChoreo.app_bot _ _ _ _ _ (by rw [←not_or] at hp; exact hp) (lem_proj_bot.mpr hp.1) (lem_proj_bot.mpr hp.2)
--     | letIn T M1 M2 => simp [pnChoreo] at hp; exact ProjChoreo.letIn_obs _ _ _ _ _ (by sorry) (lem_proj_bot.mpr hp.2.2)
--     | ite M M1 M2 => simp [pnChoreo] at hp; exact ProjChoreo.ite_obs_out _ _ _ _ _ _ _ hp.1 (lem_proj_bot.mpr hp.2.1) (lem_proj_bot.mpr hp.2.2) (MergeProc.merge_bot)
--     | select p q l M => simp [pnChoreo] at hp; exact ProjChoreo.select_obs _ _ _ _ _ _ hp.1 hp.2.1 (lem_proj_bot.mpr hp.2.2)
--     | handle M h =>
--       simp [pnChoreo] at hp
--       exact ProjChoreo.handle_obs _ _ _ _
--         (by cases h with | mk eff tx tk hEffBody tr hRetBody => simp [pnCHandler, Choreo.pnEff] at hp; simp [Choreo.CHandler.eff]; exact hp.2.1)
--         hp.2 (lem_proj_bot.mpr hp.1)
--     | call f ps =>
--       simp [pnChoreo] at hp
--       exact ProjChoreo.call_bot _ _ _ (by sorry)

theorem lem_proj_bot_val
    -- (Γ : List Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hP : ProjVal F D hWFF hWFD p Γ V v)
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
    | raise_bot Γ eff h =>
        simp only [pnVal, Choreo.pnEff, List.mem_toFinset]
        intro hmem
        simp only [projEffect] at h
        split at h
        · rename_i hfind
          exact absurd ((List.findIdx?_eq_none_iff.mp hfind) p hmem) (by simp)
        · simp at h
    | _ => contradiction
  · intro hp
    cases hP with
    | var_in Γ i hLookup hp' => simp [pnVal, hLookup] at hp; contradiction
    | lam_in Γ t body bodyP hp' hbody => simp [pnVal] at hp; rw [←not_or] at hp; contradiction
    | com_send Γ q => simp [pnVal] at hp
    | com_recv Γ q => simp [pnVal] at hp
    | const_in Γ c => simp [pnVal] at hp
    | raise_in Γ eff e h =>
        exfalso
        simp only [pnVal, Choreo.pnEff, List.mem_toFinset] at hp
        simp only [projEffect] at h
        split at h
        · simp at h
        · rename_i hfind
          apply hp
          have hsome : (eff.params.findIdx? (· == p)).isSome = true := by simp [hfind]
          rw [List.findIdx?_isSome, List.any_eq_true] at hsome
          obtain ⟨x, hx, hxp⟩ := hsome
          exact beq_iff_eq.mp hxp ▸ hx
    | _ => rfl

theorem lem_proj_bot
    -- (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    -- (Γ : List Choreo.Ty) (M : Choreo.Choreo) (p : PName)
    (hP : ProjChoreo F D hWFF hWFD p Γ M P)
    -- (hTyped : TypedC F D Θ Γ M T ē)
    :
    P = (.val .bot) ↔ p ∉ pnChoreo Γ M := by
  constructor
  · intro hBot
    cases hP with
    | val Γ v vP hv =>
        simp only [pnChoreo]
        exact (lem_proj_bot_val hv).mp (by simp at hBot; exact hBot)
    | app_in => simp at hBot
    | app_bot Γ M1 M2 P1 P2 hp' hM1 hM2 =>
        simp only [pnChoreo, Finset.notMem_union]
        exact not_or.mp hp'
    | letIn_in => simp at hBot
    | letIn_obs Γ T M1 M2 P2 hp' hM2 =>
        simp only [pnChoreo, Finset.notMem_union]
        exact ⟨⟨(not_or.mp hp').1, (not_or.mp hp').2⟩, (lem_proj_bot hM2).mp hBot⟩
    | ite_owner => simp at hBot
    | ite_obs_in => simp at hBot
    | ite_obs_out Γ M M1 M2 PM1 PM2 merged hpM hM1 hM2 hMerge =>
        rw [hBot] at hMerge
        have hPMs : PM1 = .val .bot ∧ PM2 = .val .bot := by
          cases hMerge with | merge_bot => simp
        simp only [pnChoreo, Finset.notMem_union]
        exact ⟨⟨hpM, (lem_proj_bot hM1).mp hPMs.1⟩, (lem_proj_bot hM2).mp hPMs.2⟩
    | select_sender => simp at hBot
    | select_receiver => simp at hBot
    | select_obs Γ q r l M PM hpq hpr hM =>
        simp [pnChoreo, hpq, hpr, (lem_proj_bot hM).mp hBot]
    | handle_in => simp at hBot
    | handle_handler => simp at hBot
    | handle_obs Γ M h PM hps hpn hM =>
        simp only [pnChoreo, Finset.notMem_union]
        exact ⟨(lem_proj_bot hM).mp hBot, hpn⟩
    | call_in => simp at hBot
    | call_bot Γ f ps hi =>
        simp only [pnChoreo, List.mem_toFinset]
        intro hmem
        exact absurd ((List.findIdx?_eq_none_iff.mp hi) p hmem) (by simp)
  · intro hp
    cases hP with
    | val Γ v vP hv =>
      rw [(lem_proj_bot_val hv).mpr]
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
        simp [pnChoreo] at hp
        exact (lem_proj_bot hM2).mpr hp.2.2
    | ite_owner Γ M M1 M2 PM PM1 PM2 hTypedM hM hM1 hM2 =>
      simp [pnChoreo] at hp
      absurd hp.1
      exact Choreo.lem_baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hTypedM
    | ite_obs_in Γ M M1 M2 PM PM1 PM2 merged hpM q hpq hTypedM hM hM1 hM2 hMerge =>
      simp [pnChoreo] at hp
      absurd hp.1
      exact hpM
    | ite_obs_out Γ M M1 M2 PM1 PM2 merged hpM hM1 hM2 hMerge =>
      simp [pnChoreo] at hp
      rw [(lem_proj_bot hM1).mpr hp.2.1, (lem_proj_bot hM2).mpr hp.2.2] at hMerge
      cases hMerge with
      | merge_bot => rfl
    | select_sender Γ q l M PM hpq hM =>
        simp [pnChoreo] at hp
    | select_receiver Γ q l M PM hpq hM =>
      simp [pnChoreo] at hp
    | select_obs Γ q r l M PM hpq hpr hM =>
      simp [pnChoreo] at hp
      exact (lem_proj_bot hM).mpr hp.2.2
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
      exact hp.2
    | handle_obs Γ M h PM hps hpn hM =>
      simp [pnChoreo] at hp
      exact (lem_proj_bot hM).mpr hp.1
    | call_in Γ f ps i hi =>
        exfalso
        simp only [pnChoreo, List.mem_toFinset] at hp
        apply hp
        have hsome : (ps.findIdx? (· == p)).isSome = true := by simp [hi]
        rw [List.findIdx?_isSome, List.any_eq_true] at hsome
        obtain ⟨x, hx, hxp⟩ := hsome
        exact beq_iff_eq.mp hxp ▸ hx
    | call_bot Γ f ps hi => rfl

-- ─── §5.2 Lemma 3: Projection commutes with substitution ─────────────────────

theorem lem_proj_subst
    (F  : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (M : Choreo.Choreo)
    (p : PName)
    (v'  : Network.Val)  (hPV : ProjVal F D hWFF hWFD p Γ V v')
    (PM  : Network.Proc) (hPM : ProjChoreo F D hWFF hWFD p (T :: Γ) M PM) :
    ProjChoreo F D hWFF hWFD p Γ (Choreo.substChoreo 0 V M) (Network.substProc 0 v' PM) := by
  sorry

-- ─── §5.2 Lemma 4: Modularity ────────────────────────────────────────────────

-- Context: a choreography with a single hole in place of some subexpression.

mutual
inductive Context: Type where
  | nil  : Context
  | sel  : PName → PName → BrLabel → Context → Context -- select p, q l (·)
  | appL : Context → Choreo.Choreo → Context -- (·) M
  | appR : Choreo.Choreo → Context → Context -- M (·)
  | ite  : Context → Choreo.Choreo → Choreo.Choreo → Context -- if (·) then M1 else M2
  | iteL : Choreo.Choreo → Context → Choreo.Choreo → Context -- if M then (·) else M2
  | iteR : Choreo.Choreo → Choreo.Choreo → Context → Context -- if M then M1 else (·)
  | letL : Choreo.Ty →  Context → Choreo.Choreo → Context -- let x : t = (·) in M
  | letR : Choreo.Ty → Choreo.Choreo → Context → Context -- let x : t = M in (·)
  | handle : Context → Choreo.CHandler → Context -- handle (·) with h
  | handler : Choreo.Choreo → HdlContext → Context -- handle M with h(·)

inductive HdlContext: Type where
  | eff: Effect → Choreo.Ty → Choreo.Ty → Context → Choreo.Ty → Choreo.Choreo → HdlContext -- (eff -> ·, return -> M1)
  | ret: Effect → Choreo.Ty → Choreo.Ty → Choreo.Choreo → Choreo.Ty → Context → HdlContext -- (eff -> M_eff, return -> ·)
end

mutual

def Context.fill : Context → Choreo.Choreo → Choreo.Choreo
  | .nil, M => M
  | .sel p q l ctx, M => .select p q l (ctx.fill M)
  | .appL ctx M', M => .app (ctx.fill M) M'
  | .appR M' ctx, M => .app M' (ctx.fill M)
  | .ite ctx M1 M2, M => .ite (ctx.fill M) M1 M2
  | .iteL M1 ctx M2, M => .ite M1 (ctx.fill M) M2
  | .iteR M1 M2 ctx, M => .ite M1 M2 (ctx.fill M)
  | .letL t ctx M', M => .letIn t (ctx.fill M) M'
  | .letR t M' ctx, M => .letIn t M' (ctx.fill M)
  | .handle ctx h, M => .handle (ctx.fill M) h
  | .handler m hdlCtx, M => .handle m (hdlCtx.fill M)

def HdlContext.fill : HdlContext → Choreo.Choreo → Choreo.CHandler
  | .eff eff tx tk ctx tr body_ret, M =>
      Choreo.CHandler.mk eff tx tk (ctx.fill M) tr body_ret
  | .ret eff tx tk body_eff tr ctx, M =>
      Choreo.CHandler.mk eff tx tk body_eff tr (ctx.fill M)

end

mutual

def Context.pn (Γ : Choreo.TyCtx) : Context → Finset PName
  | .nil => ∅
  | .sel p q _ ctx => {p, q} ∪ ctx.pn Γ
  | .appL ctx M' => ctx.pn Γ ∪ pnChoreo Γ M'
  | .appR M' ctx => pnChoreo Γ M' ∪ ctx.pn Γ
  | .ite ctx M1 M2 => ctx.pn Γ ∪ pnChoreo Γ M1 ∪ pnChoreo Γ M2
  | .iteL M1 ctx M2 => pnChoreo Γ M1 ∪ ctx.pn Γ ∪ pnChoreo Γ M2
  | .iteR M1 M2 ctx => pnChoreo Γ M1 ∪ pnChoreo Γ M2 ∪ ctx.pn Γ
  | .letL t ctx M' => pnTy t ∪ ctx.pn Γ ∪ pnChoreo (t :: Γ) M'
  | .letR t M' ctx => pnTy t ∪ pnChoreo Γ M' ∪ ctx.pn (t :: Γ)
  | .handle ctx h => ctx.pn Γ ∪ pnCHandler Γ h
  | .handler m hdlCtx => pnChoreo Γ m ∪ hdlCtx.pn Γ

def HdlContext.pn (Γ : Choreo.TyCtx) : HdlContext → Finset PName
  | .eff eff tx tk ctx tr body_ret =>
      Choreo.pnEff eff ∪ pnTy tx ∪ pnTy tk ∪ ctx.pn (tk :: tx :: Γ) ∪ pnTy tr ∪ pnChoreo (tr :: Γ) body_ret
  | .ret eff tx tk body_eff tr ctx =>
      Choreo.pnEff eff ∪ pnTy tx ∪ pnTy tk ∪ pnChoreo (tk :: tx :: Γ) body_eff ∪ pnTy tr ∪ ctx.pn (tr :: Γ)

end

mutual

def Context.binders : Context → List Choreo.Ty
  | .nil => []
  | .sel _ _ _ ctx => ctx.binders
  | .appL ctx _ => ctx.binders
  | .appR _ ctx => ctx.binders
  | .ite ctx _ _ => ctx.binders
  | .iteL _ ctx _ => ctx.binders
  | .iteR _ _ ctx => ctx.binders
  | .letL _ ctx _ => ctx.binders
  | .letR t _ ctx => ctx.binders ++ [t]
  | .handle ctx _ => ctx.binders
  | .handler _ hdlCtx => hdlCtx.binders

def HdlContext.binders : HdlContext → List Choreo.Ty
  | .eff _ tx tk ctx _ _ => ctx.binders ++ [tk, tx]
  | .ret _ _ _ _ tr ctx => ctx.binders ++ [tr]

end

mutual

theorem context_fill_pn (Γ : Choreo.TyCtx) (C : Context) (m : Choreo.Choreo) :
  pnChoreo Γ (C.fill m) = C.pn Γ ∪ pnChoreo (C.binders ++ Γ) m := by
  cases C with
  | nil => simp [Context.binders,Context.fill, Context.pn]
  | sel p q l ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
  | appL ctx M' =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | appR V ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
  | ite ctx M1 M2 =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | iteL M1 ctx M2 =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | iteR M1 M2 ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
  | letL t ctx M' =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | letR t M' ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn (t :: Γ) ctx m]
  | handle ctx h =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | handler M' hdlCtx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [hdlContext_fill_pn Γ hdlCtx m]

theorem hdlContext_fill_pn (Γ : Choreo.TyCtx) (hdlCtx : HdlContext) (m : Choreo.Choreo) :
  pnCHandler Γ (hdlCtx.fill m) = hdlCtx.pn Γ ∪ pnChoreo (hdlCtx.binders ++ Γ) m := by
  cases hdlCtx with
  | eff eff tx tk ctx tr body_ret =>
    simp [HdlContext.binders, HdlContext.fill, HdlContext.pn, pnCHandler]
    rw [context_fill_pn (tk :: tx :: Γ) ctx m]
    ac_rfl
  | ret eff tx tk body_eff tr ctx =>
    simp [HdlContext.binders, HdlContext.fill, HdlContext.pn, pnCHandler]
    rw [context_fill_pn (tr :: Γ) ctx m]

end

mutual

-- If p ∉ pnChoreo (C.binders ++ Γ) M1 and p ∉ pnChoreo (C.binders ++ Γ) M2,
-- and C.fill M1 types at t1 while C.fill M2 types at t2, and p ∈ pnTy_inner t1,
-- then pnTy_inner t1 = pnTy_inner t2.
theorem lem_ctx_pnTy_inner
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : Choreo.TyCtx) (C : Context) (M1 M2 : Choreo.Choreo) (p : PName)
    (hpM1 : p ∉ pnChoreo (C.binders ++ Γ) M1)
    (hpM2 : p ∉ pnChoreo (C.binders ++ Γ) M2)
    (Θ1 Θ2 : PCtx) (t1 t2 : Choreo.Ty) (ē1 ē2 : List Effect)
    (hM1 : TypedC F D Θ1 Γ (C.fill M1) t1 ē1)
    (hM2 : TypedC F D Θ2 Γ (C.fill M2) t2 ē2)
    (hp : p ∈ Choreo.pnTy_inner t1) :
    Choreo.pnTy_inner t1 = Choreo.pnTy_inner t2 := by
  cases C with
  | nil =>
    simp only [Context.fill, Context.binders, List.nil_append] at *
    exact absurd
      ((Choreo.lem_pnTy_inner_sub_pnChoreo F D hWFF hWFD Θ1 Γ M1 t1 ē1 hM1) hp)
      hpM1
  | sel p0 q0 l ctx =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, hM1'⟩ := Choreo.lem_inv_sel F D Θ1 Γ p0 q0 l (ctx.fill M1) t1 ē1 hM1
    obtain ⟨_, _, hM2'⟩ := Choreo.lem_inv_sel F D Θ2 Γ p0 q0 l (ctx.fill M2) t2 ē2 hM2
    exact lem_ctx_pnTy_inner F D hWFF hWFD Γ ctx M1 M2 p
      hpM1 hpM2 Θ1 Θ2 t1 t2 ē1 ē2 hM1' hM2' hp
  | appL ctx M0 =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨s1, ps1, hM1', _⟩ :=
      Choreo.lem_inv_app F D hWFF hWFD Θ1 Γ (ctx.fill M1) M0 t1 ē1 hM1
    obtain ⟨s2, ps2, hM2', _⟩ :=
      Choreo.lem_inv_app F D hWFF hWFD Θ2 Γ (ctx.fill M2) M0 t2 ē2 hM2
    have hp' : p ∈ Choreo.pnTy_inner (.arrow s1 ps1 ē1 t1) := by
      simp [Choreo.pnTy_inner, hp]
    have h := lem_ctx_pnTy_inner F D hWFF hWFD Γ ctx M1 M2 p hpM1 hpM2
                Θ1 Θ2 (.arrow s1 ps1 ē1 t1) (.arrow s2 ps2 ē2 t2) ē1 ē2 hM1' hM2' hp'
    simpa [Choreo.pnTy_inner] using h
  | appR M0 ctx =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, hM0_1, _⟩ :=
      Choreo.lem_inv_app F D hWFF hWFD Θ1 Γ M0 (ctx.fill M1) t1 ē1 hM1
    obtain ⟨_, _, hM0_2, _⟩ :=
      Choreo.lem_inv_app F D hWFF hWFD Θ2 Γ M0 (ctx.fill M2) t2 ē2 hM2
    have h := Choreo.lem_pnTy_inner_unique F D hWFF hWFD Θ1 Θ2 Γ M0 _ _ ē1 ē2 hM0_1 hM0_2
    simpa [Choreo.pnTy_inner] using h
  | ite ctx M1' M2' =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, _, hMt1, _⟩ :=
      Choreo.lem_inv_ite F D Θ1 Γ (ctx.fill M1) M1' M2' t1 ē1 hM1
    obtain ⟨_, _, _, hMt2, _⟩ :=
      Choreo.lem_inv_ite F D Θ2 Γ (ctx.fill M2) M1' M2' t2 ē2 hM2
    exact Choreo.lem_pnTy_inner_unique F D hWFF hWFD Θ1 Θ2 Γ M1' t1 t2 ē1 ē2 hMt1 hMt2
  | iteL M_cond ctx M2' =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, _, hMb1, _⟩ :=
      Choreo.lem_inv_ite F D Θ1 Γ M_cond (ctx.fill M1) M2' t1 ē1 hM1
    obtain ⟨_, _, _, hMb2, _⟩ :=
      Choreo.lem_inv_ite F D Θ2 Γ M_cond (ctx.fill M2) M2' t2 ē2 hM2
    exact lem_ctx_pnTy_inner F D hWFF hWFD Γ ctx M1 M2 p
      hpM1 hpM2 Θ1 Θ2 t1 t2 ē1 ē2 hMb1 hMb2 hp
  | iteR M_cond M1' ctx =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, _, _, hMb1⟩ :=
      Choreo.lem_inv_ite F D Θ1 Γ M_cond M1' (ctx.fill M1) t1 ē1 hM1
    obtain ⟨_, _, _, _, hMb2⟩ :=
      Choreo.lem_inv_ite F D Θ2 Γ M_cond M1' (ctx.fill M2) t2 ē2 hM2
    exact lem_ctx_pnTy_inner F D hWFF hWFD Γ ctx M1 M2 p
      hpM1 hpM2 Θ1 Θ2 t1 t2 ē1 ē2 hMb1 hMb2 hp
  | letL T ctx M0 =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, hM0_1⟩ :=
      Choreo.lem_inv_letIn F D Θ1 Γ T (ctx.fill M1) M0 t1 ē1 hM1
    obtain ⟨_, _, hM0_2⟩ :=
      Choreo.lem_inv_letIn F D Θ2 Γ T (ctx.fill M2) M0 t2 ē2 hM2
    exact Choreo.lem_pnTy_inner_unique F D hWFF hWFD Θ1 Θ2 (T :: Γ) M0 t1 t2 ē1 ē2 hM0_1 hM0_2
  | letR T M0 ctx =>
    simp only [Context.fill, Context.binders, List.append_assoc, List.singleton_append] at *
    obtain ⟨_, _, hMb1⟩ :=
      Choreo.lem_inv_letIn F D Θ1 Γ T M0 (ctx.fill M1) t1 ē1 hM1
    obtain ⟨_, _, hMb2⟩ :=
      Choreo.lem_inv_letIn F D Θ2 Γ T M0 (ctx.fill M2) t2 ē2 hM2
    exact lem_ctx_pnTy_inner F D hWFF hWFD (T :: Γ) ctx M1 M2 p
      hpM1 hpM2 Θ1 Θ2 t1 t2 ē1 ē2 hMb1 hMb2 hp
  | handle ctx h =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨t1₀, _, _, _, _, hSub1, _, _, _, _, _, _, _, _, _, _, _, hRet1, _⟩ :=
      Choreo.lem_inv_handle F D Θ1 Γ (ctx.fill M1) h t1 ē1 hM1
    obtain ⟨t2₀, _, _, _, _, hSub2, _, _, _, _, _, _, _, _, _, _, _, hRet2, _⟩ :=
      Choreo.lem_inv_handle F D Θ2 Γ (ctx.fill M2) h t2 ē2 hM2
    have heq :=
      Choreo.lem_pnTy_inner_unique F D hWFF hWFD _ _ _ h.retBody t1₀ t2₀ _ _ hRet1 hRet2
    rw [← Choreo.TySub_pnTy_inner hSub1, ← Choreo.TySub_pnTy_inner hSub2]
    exact heq
  | handler M0 hdlCtx =>
    simp only [Context.fill, Context.binders] at *
    exact lem_hdlCtx_pnTy_inner F D hWFF hWFD Γ hdlCtx M0 M1 M2 p
      hpM1 hpM2 Θ1 Θ2 t1 t2 ē1 ē2 hM1 hM2 hp

-- Variant for handler contexts: the hole is inside the handler of a `.handle M0 h` expression.
theorem lem_hdlCtx_pnTy_inner
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : Choreo.TyCtx) (HC : HdlContext) (M0 M1 M2 : Choreo.Choreo) (p : PName)
    (hpM1 : p ∉ pnChoreo (HC.binders ++ Γ) M1)
    (hpM2 : p ∉ pnChoreo (HC.binders ++ Γ) M2)
    (Θ1 Θ2 : PCtx) (t1 t2 : Choreo.Ty) (ē1 ē2 : List Effect)
    (hM1 : TypedC F D Θ1 Γ (.handle M0 (HC.fill M1)) t1 ē1)
    (hM2 : TypedC F D Θ2 Γ (.handle M0 (HC.fill M2)) t2 ē2)
    (hp : p ∈ Choreo.pnTy_inner t1) :
    Choreo.pnTy_inner t1 = Choreo.pnTy_inner t2 := by
  cases HC with
  | eff eff0 tx tk ctx tr body_ret =>
    -- Hole is in effBody; retBody = body_ret is fixed for both M1 and M2.
    simp only [HdlContext.fill, HdlContext.binders] at *
    obtain ⟨t1₀, _, _, _, _, hSub1, _, _, _, _, _, _, _, _, _, _, _, hRet1, _⟩ :=
      Choreo.lem_inv_handle F D Θ1 Γ M0
        (Choreo.CHandler.mk eff0 tx tk (ctx.fill M1) tr body_ret) t1 ē1 hM1
    obtain ⟨t2₀, _, _, _, _, hSub2, _, _, _, _, _, _, _, _, _, _, _, hRet2, _⟩ :=
      Choreo.lem_inv_handle F D Θ2 Γ M0
        (Choreo.CHandler.mk eff0 tx tk (ctx.fill M2) tr body_ret) t2 ē2 hM2
    simp only [Choreo.CHandler.retBody, Choreo.CHandler.retVarTy,
               Choreo.CHandler.contVarTy] at hRet1 hRet2
    have heq :=
      Choreo.lem_pnTy_inner_unique F D hWFF hWFD _ _ _ body_ret t1₀ t2₀ _ _ hRet1 hRet2
    rw [← Choreo.TySub_pnTy_inner hSub1, ← Choreo.TySub_pnTy_inner hSub2]
    exact heq
  | ret eff0 tx tk body_eff tr ctx =>
    -- Hole is in retBody = ctx.fill M; recurse via lem_ctx_pnTy_inner on ctx.
    simp only [HdlContext.fill, HdlContext.binders,
               List.append_assoc, List.singleton_append] at *
    obtain ⟨t1₀, _, _, _, _, hSub1, _, _, _, _, _, _, _, _, _, _, _, hRet1, _⟩ :=
      Choreo.lem_inv_handle F D Θ1 Γ M0
        (Choreo.CHandler.mk eff0 tx tk body_eff tr (ctx.fill M1)) t1 ē1 hM1
    obtain ⟨t2₀, _, _, _, _, hSub2, _, _, _, _, _, _, _, _, _, _, _, hRet2, _⟩ :=
      Choreo.lem_inv_handle F D Θ2 Γ M0
        (Choreo.CHandler.mk eff0 tx tk body_eff tr (ctx.fill M2)) t2 ē2 hM2
    simp only [Choreo.CHandler.retBody, Choreo.CHandler.retVarTy,
               Choreo.CHandler.contVarTy] at hRet1 hRet2
    have hp' : p ∈ Choreo.pnTy_inner t1₀ := by rwa [Choreo.TySub_pnTy_inner hSub1]
    have heq := lem_ctx_pnTy_inner F D hWFF hWFD (tr :: Γ) ctx M1 M2 p hpM1 hpM2
                  _ _ t1₀ t2₀ _ _ hRet1 hRet2 hp'
    rw [← Choreo.TySub_pnTy_inner hSub1, ← Choreo.TySub_pnTy_inner hSub2]
    exact heq

end

mutual

theorem lem_proj_modularity
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (C : Context)
    (M1 M2 : Choreo.Choreo) (p : PName)
    (h1 : p ∉ pnChoreo (C.binders ++ Γ) M1) (h2 : p ∉ pnChoreo (C.binders ++ Γ) M2)
    (hP1 : ProjChoreo F D hWFF hWFD p Γ (C.fill M1) P1)
    (hP2 : ProjChoreo F D hWFF hWFD p Γ (C.fill M2) P2) :
    P1 = P2 := by
  cases C with
  | nil =>
    simp [Context.fill] at hP1 hP2
    obtain ⟨rfl⟩ := (lem_proj_bot hP1).mpr h1
    obtain ⟨rfl⟩ := (lem_proj_bot hP2).mpr h2
    rfl
  | sel p' q l ctx' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | select_sender Γ _ l _ PM1 hpq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 _ hM2 =>
        rw [lem_proj_modularity F D hWFF hWFD Γ ctx' M1 M2 p h1 h2 hM1 hM2]
      | select_receiver Γ _ l _ PM2 hpq hM2 => contradiction
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 => contradiction
    | select_receiver Γ _ l _ PM hpq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 hpq hM2 => contradiction
      | select_receiver Γ _ l _ PM2 _ hM2 =>
        rw [lem_proj_modularity F D hWFF hWFD Γ ctx' M1 M2 _ h1 h2 hM1 hM2]
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 => contradiction
    | select_obs Γ _ _ _ _ PM hp hq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 hpq hM2 => contradiction
      | select_receiver Γ _ l _ PM2 hpq hM2 => contradiction
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 =>
        rw [lem_proj_modularity F D hWFF hWFD Γ ctx' M1 M2 _ h1 h2 hM1 hM2]
  | appL C' M' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | app_in Γ M' _ PM1 PM'1 hp hM1 hM'1 =>
      cases hP2 with
      | app_in Γ _ _ PM2 PM'2 hp hM2 hM'2 =>
        simp [context_fill_pn] at hp
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM1 hM2]
        rw [ProjChoreo.inj_eq hM'1 hM'2]
      | app_bot Γ _ _ PM2 PM'2 hp' hM2 hM'2 =>
        simp [context_fill_pn, h1, h2] at hp hp'
        rw [←not_or] at hp'
        contradiction
    | app_bot Γ M' _ PM1 PM'1 hp' hM1 hM'1 =>
      cases hP2 with
      | app_in Γ _ _ PM2 PM'2 hp hM2 hM'2 =>
        simp [context_fill_pn, h1, h2] at hp hp'
        rw [←not_or] at hp'
        contradiction
      | app_bot Γ _ _ PM2 PM'2 hp' hM2 hM'2 => rfl
  | appR M' C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | app_in Γ M' _ PM1 PM'1 hp hM1 hM'1 =>
      cases hP2 with
      | app_in Γ _ _ PM2 PM'2 hp hM2 hM'2 =>
        simp [context_fill_pn] at hp
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM'1 hM'2]
        rw [ProjChoreo.inj_eq hM1 hM2]
      | app_bot Γ _ _ PM2 PM'2 hp' hM2 hM'2 =>
        simp [context_fill_pn, h1, h2] at hp hp'
        rw [←not_or] at hp'
        contradiction
    | app_bot Γ M' _ PM1 PM'1 hp' hM1 hM'1 =>
      cases hP2 with
      | app_in Γ _ _ PM2 PM'2 hp hM2 hM'2 =>
        simp [context_fill_pn, h1, h2] at hp hp'
        rw [←not_or] at hp'
        contradiction
      | app_bot Γ _ _ PM2 PM'2 hp' hM2 hM'2 => rfl
  | ite C' m1 m2 =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
     | ite_owner Γ _ m1 m2 PM PM1 PM2 hTypedM hM hM1 hM2 =>
       cases hP2 with
       | ite_owner Γ _ _ _ PM' PM1' PM2' hTypedM' hM' hM1' hM2' =>
         rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
         rw [ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2']
       | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hTypedM' hM' hM1' hM2' hMerge =>
        have hInner := lem_ctx_pnTy_inner F D hWFF hWFD Γ C' M1 M2 p h1 h2 _ _ _ _ _ _ hTypedM hTypedM' (by simp [Choreo.pnTy_inner])
        simp [Choreo.pnTy_inner] at hInner
        contradiction
       | ite_obs_out Γ _ _ _ PM1' PM2' merged hpM' hM1' hM2' hMerge =>
        have hp' := Choreo.lem_baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hTypedM
        rw [context_fill_pn] at hpM' hp'
        simp [h1] at hp'
        simp [h2] at hpM'
        contradiction
     | ite_obs_in Γ _ m1 m2 PM PM1 PM2 merged hp q hpq hTypedM hM hM1 hM2 hMerge =>
        cases hP2 with
        | ite_owner Γ _ _ _ PM' PM1' PM2' hTypedM' hM' hM1' hM2' =>
          have hInner := lem_ctx_pnTy_inner F D hWFF hWFD Γ C' _ _ p h2 h1 _ _ _ _ _ _ hTypedM' hTypedM (by simp [Choreo.pnTy_inner])
          simp [Choreo.pnTy_inner] at hInner
          contradiction
        | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q hpq hTypedM' hM' hM1' hM2' hMerge' =>
          rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
          rw [ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
          simp [MergeProc.inj_eq hMerge hMerge']
        | ite_obs_out Γ _ M1 M2 PM1 PM2 merged' hpM hM1 hM2 hMerge' =>
          rw [context_fill_pn] at hp hpM
          simp [h1] at hp
          simp [h2] at hpM
          contradiction
      | ite_obs_out Γ _ m1 m2 PM1 PM2 merged hpM hM1 hM2 hMerge =>
        cases hP2 with
        | ite_owner Γ _ _ _ PM' PM1' PM2' hTypedM' hM' hM1' hM2' =>
          have hp' := Choreo.lem_baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hTypedM'
          rw [context_fill_pn] at hpM hp'
          simp [h1] at hpM
          simp [h2] at hp'
          contradiction
        | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hpM' q hpq hTypedM' hM' hM1' hM2' hMerge' =>
          rw [context_fill_pn] at hpM' hpM
          simp [h1] at hpM
          simp [h2] at hpM'
          contradiction
        | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' hM1' hM2' hMerge' =>
          -- rw [lem_proj_modularity F D Γ C' M1 M2 p h1 h2 hM hM']
          rw [ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
          simp [MergeProc.inj_eq hMerge hMerge']
  | iteL M1' C' M2' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | ite_owner Γ _ M1' M2' PM PM1 PM2 hTypedM hM hM1 hM2 =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hTypedM' hM' hM1' hM2' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM1 hM1']
        rw [ProjChoreo.inj_eq hM hM', ProjChoreo.inj_eq hM2 hM2']
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hTypedM' hM' hM1' hM2' hMerge =>
        absurd hpq
        exact Choreo.lem_baseat_participant_unique F D hWFF hWFD _ _ _ _ _ _ _ _ _ _ hTypedM hTypedM'
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged hpM' hM1' hM2' hMerge =>
        have hp' := Choreo.lem_baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hTypedM
        contradiction
    | ite_obs_in Γ _ M1' M2' PM PM1 PM2 merged hp q hpq hTypedM hM hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hTypedM' hM' hM1' hM2' =>
        absurd hpq
        exact Choreo.lem_baseat_participant_unique F D hWFF hWFD _ _ _ _ _ _ _ _ _ _ hTypedM' hTypedM
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q hpq hTypedM' hM' hM1' hM2' hMerge' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
        rw [ProjChoreo.inj_eq hM hM']
        simp [MergeProc.inj_eq hMerge hMerge']
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' hM1' hM2' hMerge' => contradiction
    | ite_obs_out Γ _ M1' M2' PM1 PM2 merged hpM hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hTypedM' hM' hM1' hM2' =>
        have hp' := Choreo.lem_baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hTypedM'
        contradiction
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' hpM' hTypedM' hM' hM1' hM2' hMerge' => contradiction
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' hM1' hM2' hMerge' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
        simp [MergeProc.inj_eq hMerge hMerge']
  | iteR M1' M2' C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | ite_owner Γ _ M1' M2' PM PM1 PM2 hTypedM hM hM1 hM2 =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hTypedM' hM' hM1' hM2' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM2 hM2']
        rw [ProjChoreo.inj_eq hM hM', ProjChoreo.inj_eq hM1 hM1']
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hTypedM' hM' hM1' hM2' hMerge =>
        absurd hpq
        exact Choreo.lem_baseat_participant_unique F D hWFF hWFD _ _ _ _ _ _ _ _ _ _ hTypedM hTypedM'
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged hpM' hM1' hM2' hMerge =>
        have hp' := Choreo.lem_baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hTypedM
        contradiction
    | ite_obs_in Γ _ M1' M2' PM PM1 PM2 merged hp q hpq hTypedM hM hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hTypedM' hM' hM1' hM2' =>
        absurd hpq
        exact Choreo.lem_baseat_participant_unique F D hWFF hWFD _ _ _ _ _ _ _ _ _ _ hTypedM' hTypedM
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q hpq hTypedM' hM' hM1' hM2' hMerge' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM2 hM2', ProjChoreo.inj_eq hM1 hM1'] at hMerge
        rw [MergeProc.inj_eq hMerge hMerge']
        rw [ProjChoreo.inj_eq hM hM']
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' hM1' hM2' hMerge' => contradiction
    | ite_obs_out Γ _ M1' M2' PM1 PM2 merged hpM hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hTypedM' hM' hM1' hM2' =>
        have hp' := Choreo.lem_baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hTypedM'
        contradiction
        -- contradiction
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' hpM' hTypedM' hM' hM1' hM2' hMerge' => contradiction
        -- contradiction
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' hM1' hM2' hMerge' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM2 hM2'] at hMerge
        rw [ProjChoreo.inj_eq hM1 hM1'] at hMerge
        simp [MergeProc.inj_eq hMerge hMerge']
  | letL T C' M' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | letIn_in Γ T M' _ PM1 PM2 hp hM hM2 =>
      cases hP2 with
      | letIn_in Γ T M' _ PM1' PM2' hp' hM' hM2' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
        rw [ProjChoreo.inj_eq hM2 hM2']
      | letIn_obs Γ T _ M' P2' hp' hM2 =>
        simp [context_fill_pn, h2] at hp'
        rw [←not_or] at hp'
        rw [context_fill_pn] at hp
        simp [h1] at hp
        contradiction
    | letIn_obs Γ T M' _ P2 hp hM2 =>
      cases hP2 with
      | letIn_in Γ T _ M' P1' P2' hp' hM' hM2 =>
        simp [context_fill_pn, h2] at hp'
        simp [context_fill_pn, h1] at hp
        rw [←not_or] at hp
        contradiction
      | letIn_obs Γ T _ M' P2' hp' hM2' =>
        exact ProjChoreo.inj_eq hM2 hM2'
  | letR T M' C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | letIn_in Γ T M' _ PM1 PM2 hp hM hM2 =>
      cases hP2 with
      | letIn_in Γ T M' _ PM1' PM2' hp' hM' hM2' =>
        rw [lem_proj_modularity F D hWFF hWFD (T :: Γ) C' M1 M2 p h1 h2 hM2 hM2']
        rw [ProjChoreo.inj_eq hM hM']
      | letIn_obs Γ T M' _ P2' hp' hM2 => contradiction
    | letIn_obs Γ T M' _ P2 hp hM2 =>
      cases hP2 with
      | letIn_in Γ T M' _ P1' P2' hp' hM' hM2 => contradiction
      | letIn_obs Γ T M' _ P2' hp' hM2' =>
        exact lem_proj_modularity F D hWFF hWFD (T :: Γ) C' M1 M2 p h1 h2 hM2 hM2'
  | handle C' h =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | handle_in Γ _ h PM nh hps hM hh =>
      cases hP2 with
      | handle_in Γ _ _ PM' nh' hps' hM' hh' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
        rw [ProjHandlerInScope.inj_eq hh hh']
      | _ => contradiction
    | handle_handler Γ _ h PM' hdlCtx' hps hpn hM hh =>
      cases hP2 with
      | handle_handler Γ _ _ PM' hdlCtx' hps' hpn' hM' hh' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
        rw [ProjHandlerOutOfScope.inj_eq hh hh']
      | _ => contradiction
     | handle_obs Γ _ h PM' hps hpn hM =>
      cases hP2 with
      | handle_obs Γ _ _ PM' hps' hpn' hM' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
      | _ => contradiction
  | handler M' hdlCtx =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | handle_handler Γ M' hdlCtx PM hdlCtx' hps hpn hM hh =>
      cases hP2 with
      | handle_handler Γ _ _ PM' hdlCtx' hps' hpn' hM' hh' =>
        rw [ProjChoreo.inj_eq hM hM']
        rw [lem_proj_modularity_HandlerOutOfScope F D hWFF hWFD Γ hdlCtx M1 M2 p h1 h2 hh hh']
      | handle_in Γ _ h PM' nh' hps' hM' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn] at hpn
          contradiction
      | handle_obs Γ _ _ PM' hps' hpn' hM' =>
        cases hdlCtx with
        | _ =>
          simp [HdlContext.binders] at h1 h2
          simp [HdlContext.fill, pnCHandler, context_fill_pn] at hpn hpn'
          simp [h1] at hpn
          simp [h2] at hpn'
          rw [←not_or, ←not_or, ←not_or, ←not_or, ←not_or] at hpn'
          contradiction
    | handle_in Γ M' h PM nh hps hM hh =>
      cases hP2 with
      | handle_handler Γ _ _ PM' fixProc hps' hpn' hM' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, h2, HdlContext.pn] at hpn'
          contradiction
      | handle_in Γ _ _ PM' nh' hps' hM' hh' =>
        rw [ProjChoreo.inj_eq hM hM']
        rw [lem_proj_modularity_HandlerInScope F D hWFF hWFD Γ hdlCtx M1 M2 p h1 h2 hh hh']
      | handle_obs Γ _ _ PM' hps' hpn' hM' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn] at hpn'
          contradiction
    | handle_obs Γ M' h PM' hps hpn hM =>
      cases hP2 with
      | handle_handler Γ _ _ PM' _ hps' hpn' hM' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn, h1, h2] at hpn hpn'
          rw [←not_or, ←not_or, ←not_or, ←not_or, ←not_or] at hpn
          contradiction
      | handle_in Γ _ _ PM' nh' hps' hM' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn] at hpn
          contradiction
      | handle_obs Γ _ _ PM'' hps' hp'n hM' =>
        rw [ProjChoreo.inj_eq hM hM']

theorem lem_proj_modularity_HandlerInScope
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (HC : HdlContext)
    (M1 M2 : Choreo.Choreo) (p : PName)
    (h1 : p ∉ pnChoreo (HC.binders ++ Γ) M1) (h2 : p ∉ pnChoreo (HC.binders ++ Γ) M2)
    (hP1 : ProjHandlerInScope F D hWFF hWFD p Γ (HC.fill M1) P1)
    (hP2 : ProjHandlerInScope F D hWFF hWFD p Γ (HC.fill M2) P2) :
    P1 = P2 := by
  cases HC with
  | eff eff tx tk ctx tr body_ret =>
    cases hP1 with
    | mk Γ eff tx tk tr effBody retBody eff1 PeffBody PretBody hEff hEffBody hRetBody =>
      cases hP2 with
      | mk Γ' eff' tx' tk' tr' effBody' retBody' eff2 PeffBody' PretBody' hEff' hEffBody' hRetBody' =>
        rw [Option.some.inj (hEff.symm.trans hEff')]
        simp [HdlContext.binders] at h1 h2
        rw [lem_proj_modularity F D hWFF hWFD (tk :: tx :: Γ) ctx M1 M2 p h1 h2 hEffBody hEffBody']
        rw [ProjChoreo.inj_eq hRetBody hRetBody']
  | ret eff tx tk body_eff tr ctx =>
      cases hP1 with
      | mk Γ eff tx tk tr effBody retBody eff1 PeffBody PretBody hEff hEffBody hRetBody =>
        cases hP2 with
        | mk Γ' eff' tx' tk' tr' effBody' retBody' eff2 PeffBody' PretBody' hEff' hEffBody' hRetBody' =>
          rw [Option.some.inj (hEff.symm.trans hEff')]
          simp [HdlContext.binders] at h1 h2
          rw [lem_proj_modularity F D hWFF hWFD (tr :: Γ) ctx M1 M2 p h1 h2 hRetBody hRetBody']
          rw [ProjChoreo.inj_eq hEffBody hEffBody']

theorem lem_proj_modularity_HandlerOutOfScope
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (HC : HdlContext)
    (M1 M2 : Choreo.Choreo) (p : PName)
    (h1 : p ∉ pnChoreo (HC.binders ++ Γ) M1) (h2 : p ∉ pnChoreo (HC.binders ++ Γ) M2)
    (hP1 : ProjHandlerOutOfScope F D hWFF hWFD p Γ (HC.fill M1) P1)
    (hP2 : ProjHandlerOutOfScope F D hWFF hWFD p Γ (HC.fill M2) P2) :
    P1 = P2 := by
  cases HC with
  | eff eff tx tk ctx tr body_ret =>
    cases hP1 with
    | mk Γ eff tx tk tr effBody retBody PeffBody PretBody merged hEffBody hRetBody hMerged =>
      cases hP2 with
      | mk Γ' eff' tx' tk' tr' effBody' retBody' PeffBody' PretBody' merged' hEffBody' hRetBody' hMerged' =>
        simp [HdlContext.binders] at h1 h2
        rw [lem_proj_modularity F D hWFF hWFD (tk :: tx :: Γ) ctx M1 M2 p h1 h2 hEffBody hEffBody'] at hMerged
        rw [ProjChoreo.inj_eq hRetBody hRetBody'] at hMerged
        simp [MergeProc.inj_eq hMerged hMerged']
  | ret eff tx tk body_eff tr ctx =>
      cases hP1 with
      | mk Γ eff tx tk tr effBody retBody PeffBody PretBody merged hEffBody hRetBody hMerged =>
        cases hP2 with
        | mk Γ' eff' tx' tk' tr' effBody' retBody' PeffBody' PretBody' merged' hEffBody' hRetBody' hMerged' =>
          simp [HdlContext.binders] at h1 h2
          rw [lem_proj_modularity F D hWFF hWFD (tr :: Γ) ctx M1 M2 p h1 h2 hRetBody hRetBody'] at hMerged
          rw [ProjChoreo.inj_eq hEffBody hEffBody'] at hMerged
          simp [MergeProc.inj_eq hMerged hMerged']

end

-- ─── §5.2 Lemma 5: Projection of answering contexts ─────────────────────────

theorem lem_proj_ansCtx_out
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx)
    (hpn    : r ∉ a.pn Γ)
    (hProj: ProjChoreo F D hWFF hWFD r Γ (a.fill M) PM) :
    ProjChoreo F D hWFF hWFD r (a.binders ++ Γ) M PM := by
  cases a with
  | letA t M' =>
    simp [AnsCtx.fill] at hProj
    simp [AnsCtx.pn] at hpn
    simp [AnsCtx.binders]
    cases hProj with
    | letIn_in => rw [←not_or] at hpn; contradiction
    | letIn_obs _ _ _ _ _ _ h2 => exact h2
  | selA p q l =>
    simp [AnsCtx.fill] at hProj
    simp [AnsCtx.pn] at hpn
    simp [AnsCtx.binders]
    cases hProj with
    | select_sender => absurd hpn.1; rfl
    | select_receiver => absurd hpn.2; rfl
    | select_obs _ _ _ _ _ _ _ _ hPM => exact hPM

theorem lem_proj_ansCtx_in
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx) (hpn : r ∈ a.pn Γ) :
    ∃ (B : DegenerateFrame),
      ∀ (M : Choreo.Choreo),
        (hProj: ProjChoreo F D hWFF hWFD r Γ (a.fill M) PaM) →
        ∃ (PM : Proc),
        ProjChoreo F D hWFF hWFD r (a.binders ++ Γ) M PM ∧
        ProjChoreo F D hWFF hWFD r Γ (a.fill M) (B.fill PM) := by
  sorry
  -- cases a with
  -- | letA t M' =>
  --   simp [AnsCtx.pn] at hpn
  --   by_cases hM'Proj : ∃ PM', ProjChoreo F D hWFF hWFD r Γ M' PM'
  --   · rcases hM'Proj with ⟨PM', hM'Proj⟩
  --     exists DegenerateFrame.lamapp (projTy t r) PM'
  --     intros M hProj
  --     cases hProj with
  --     | letIn_in _ _ _ _ _ PM _ _ hMProj =>
  --       simp [AnsCtx.fill, DegenerateFrame.fill, AnsCtx.binders]
  --       exact ⟨PM, hMProj, ProjChoreo.letIn_in _ _ _ _ _ _ hpn hM'Proj hMProj⟩
  --     | letIn_obs => contradiction
  --   ·
  -- | selA p q l => sorry

-- ─── §5.2 Lemma 6: Projection of frames ──────────────────────────────────────

-- theorem lem_proj_frame_inner {f: Choreo.Frame}
--     (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
--     (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c)
--     (r : PName)
--     -- (hSteppable: Steppable r Γ (EvalCtx.frame f (EvalCtx.nil)))
--     (hProj: ProjChoreo F D_c hWFF hWFD r Γ (f.fill M) nfM):
--     ∃ nM, ProjChoreo F D_c hWFF hWFD r Γ M nM := by
--   cases f with
--   | appL M' =>
--     simp [Frame.fill] at hProj
--     cases hProj with
--     | app_in _ _ _ P1 P2 hr h1 h2 => exact ⟨P1, h1⟩
--     | app_bot _ _ _ P1 P2 hr h1 h2 => exact ⟨P1, h1⟩
--   | appR V =>
--     simp [Frame.fill] at hProj
--     cases hProj with
--     | app_in _ _ _ PV PM hr hVProj hMProj => exact ⟨PM, hMProj⟩
--     | app_bot _ _ _ PV PM hr hVProj hMProj => exact ⟨PM, hMProj⟩
--   | ite M1 M2 =>
--     simp [Frame.fill] at hProj
--     cases hProj with
--     | ite_owner _ _ _ _ PM PM1 PM2 hTypedM hM hM1 hM2 => exact ⟨PM, hM⟩
--     | ite_obs_in _ _ _ _ PM PM1 PM2 merged hp q hpq hTypedM hM hM1 hM2 hMerge => exact ⟨PM, hM⟩
--     | ite_obs_out _ _ _ _ PM1 PM2 merged hpM hM1 hM2 hMerge =>
--       have hBot := lem_proj_bot hpM

-- theorem lem_inv_ctx_ite
--     (hCtx: TypedEC F D Θ Γ (EvalCtx.frame (Frame.ite M1 M2) ctx') Θ' t t' ē ē') :
--     ∃ p, p ∈ Θ ∧ t' = .baseat "Bool" p := by
--   generalize h : EvalCtx.frame (Frame.ite M1 M2) ctx' = ctx at hCtx
--   induction hCtx with
--   | ite _ _ _ _ p _ _ _ _ _ _ _ hp hctx'  => exact ⟨p, hp, rfl⟩
--   | sub => sorry
--   | _ => simp at h

theorem lem_proj_frame
    (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c)
    (D_n : List Network.ProcDef)
    (Γ : List Choreo.Ty) (f : Choreo.Frame) (r : PName)
    (hTypedf : Choreo.TypedEC F D_c Θ Γ (Choreo.EvalCtx.frame f (Choreo.EvalCtx.nil)) Θ' t t' ē ē')
    (hProj: ProjChoreo F D_c hWFF hWFD r Γ (f.fill M) nfM):
    ∃ (nf : Network.Frame),
      nf.boundHandler = (f.boundHandler >>= fun e => projEffect e r) ∧
      ∀ (N : Choreo.Choreo),
        (hTypedN : Choreo.TypedC F D_c Θ' Γ N t ē) →
        (hNProj : ProjChoreo F D_c hWFF hWFD r Γ N nN) →
        ((r ∈ pnChoreo Γ N) → ProjChoreo F D_c hWFF hWFD r Γ (f.fill N) (nf.fill nN)) ∧
        ((r ∉ pnChoreo Γ N) → ∃ Q, ProjChoreo F D_c hWFF hWFD r Γ (f.fill N) Q ∧ ProcSilentSteps D_n (nf.fill nN) Q)
        := by
  cases f with
  | appL M' =>
    simp [Frame.fill] at hProj
    cases hProj with
    | app_in _ _ _ P1 P2 hr h1 h2 =>
      exists .appL P2
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
      intros N hTypedN hNProj
      constructor
      · intro hIn
        simp [Network.Frame.fill, Choreo.Frame.fill]
        exact ProjChoreo.app_in _ _ _ _ _ (by simp [hIn]) hNProj h2
      · intro hNotIn
        simp [Network.Frame.fill, Choreo.Frame.fill]
        by_cases hPnM' : r ∈ pnChoreo Γ M'
        · exact ⟨_, ProjChoreo.app_in _ _ _ _ _ (by simp [hPnM']) hNProj h2, ProcSilentSteps.refl _⟩
        · obtain ⟨rfl⟩ := (lem_proj_bot hNProj).mpr hNotIn
          obtain ⟨rfl⟩ := (lem_proj_bot h2).mpr hPnM'
          exact ⟨Network.Proc.val Network.Val.bot,
            ProjChoreo.app_bot _ _ _ _ _ (by rw [not_or]; exact ⟨hNotIn, hPnM'⟩) hNProj h2,
            ProcSilentSteps.step (Network.ProcRed.pBot) (ProcSilentSteps.refl _)⟩
    | app_bot _ _ _ P1 P2 hr h1 h2 =>
      exists .appL (Network.Proc.val Network.Val.bot)
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
      intros N hTypedN hNProj
      rw [not_or] at hr
      obtain ⟨rfl⟩ := (lem_proj_bot h1).mpr hr.1
      obtain ⟨rfl⟩ := (lem_proj_bot h2).mpr hr.2
      constructor
      · intro hIn
        simp [Network.Frame.fill, Choreo.Frame.fill]
        exact ProjChoreo.app_in _ _ _ _ _ (by simp [hIn]) hNProj h2
      · intro hNotIn
        simp [Network.Frame.fill, Choreo.Frame.fill]
        obtain ⟨rfl⟩ := (lem_proj_bot hNProj).mpr hNotIn
        exact ⟨Network.Proc.val Network.Val.bot,
          ProjChoreo.app_bot _ _ _ _ _ (by rw [not_or]; exact ⟨hNotIn, hr.2⟩) hNProj h2,
          ProcSilentSteps.step (Network.ProcRed.pBot) (ProcSilentSteps.refl _)⟩
  | appR V =>
    simp [Frame.fill] at hProj
    cases hProj with
    | app_in _ _ _ PV PM hr hVProj hMProj =>
      cases hVProj with
      | val _ _ vP hVProj =>
        exists .appR vP
        simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
        intros N hTypedN hNProj
        constructor
        · intro hIn
          simp [Network.Frame.fill, Choreo.Frame.fill]
          exact ProjChoreo.app_in _ _ _ _ _ (by simp [hIn]) (ProjChoreo.val _ _ _ hVProj) hNProj
        · intro hNotIn
          simp [Network.Frame.fill, Choreo.Frame.fill]
          by_cases hPnV : r ∈ pnVal Γ V
          · exact ⟨_, ProjChoreo.app_in _ _ _ _ _ (by simp [pnChoreo, hPnV]) (ProjChoreo.val _ _ _ hVProj) hNProj, ProcSilentSteps.refl _⟩
          · obtain ⟨rfl⟩ := (lem_proj_bot hNProj).mpr hNotIn
            obtain ⟨rfl⟩ := (lem_proj_bot_val hVProj).mpr hPnV
            exact ⟨Network.Proc.val Network.Val.bot,
              ProjChoreo.app_bot _ _ _ _ _ (by simp [not_or, pnChoreo]; exact ⟨hPnV, hNotIn⟩) (ProjChoreo.val _ _ _ hVProj) hNProj,
              ProcSilentSteps.step (Network.ProcRed.pBot) (ProcSilentSteps.refl _)⟩
    | app_bot _ _ _ PV PM hr hVProj hMProj =>
      cases hVProj with
      | val _ _ vP hVProj =>
        exists .appR vP
        simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
        intros N hTypedN hNProj
        simp [not_or, pnChoreo] at hr
        obtain ⟨rfl⟩ := (lem_proj_bot_val hVProj).mpr hr.1
        obtain ⟨rfl⟩ := (lem_proj_bot hMProj).mpr hr.2
        constructor
        · intro hIn
          simp [Network.Frame.fill, Choreo.Frame.fill]
          exact ProjChoreo.app_in _ _ _ _ _ (by simp [hIn]) (ProjChoreo.val _ _ _ hVProj) hNProj
        · intro hNotIn
          simp [Network.Frame.fill, Choreo.Frame.fill]
          obtain ⟨rfl⟩ := (lem_proj_bot_val hVProj).mpr hr.1
          obtain ⟨rfl⟩ := (lem_proj_bot hNProj).mpr hNotIn
          exact ⟨Network.Proc.val Network.Val.bot,
            ProjChoreo.app_bot _ _ _ _ _ (by simp [not_or, pnChoreo]; exact ⟨hr.1, hNotIn⟩) (ProjChoreo.val _ _ _ hVProj) hNProj,
            ProcSilentSteps.step (Network.ProcRed.pBot) (ProcSilentSteps.refl _)⟩
  | ite M1 M2 =>
    simp [Frame.fill] at hProj
    sorry
    -- cases hProj with
    -- | ite_owner _ _ _ _ PM PM1 PM2 hTypedM hM hM1 hM2 =>
    --   exists .ite PM1 PM2
    --   simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
    --   intros N hTypedN hNProj
    --   constructor
    --   · intro hIn
    --     simp [Network.Frame.fill, Choreo.Frame.fill]
    --     cases hTypedf with
    --     | ite _ _ _ _ p _ _ _ _ _ _ _ hp hctx' =>
    --       cases hctx' with
    --       | empty =>

    --         sorry
    --       | _ => sorry
    --     | _ => sorry
    --   · sorry
  | letL T M' => sorry
  | handle h => sorry

-- ─── §5.2 Lemma 7: Projection of evaluation contexts ────────────────────────

theorem lem_inv_frame
    (hTypedCtx: TypedEC F D Θ Γ (EvalCtx.frame f ctx) Θ' T T' ē ē') :
    ∃ Θ'' T'' ē'', TypedEC F D Θ'' Γ ctx Θ' T T'' ē ē'' := by
  -- generalize hCtx : EvalCtx.frame f ctx = ctx' at hTypedCtx
  -- induction hCtx with
  -- |
  cases f with
  | appL M' => sorry
  | appR V => sorry
  | ite M1 M2 => sorry
  | letL T M' => sorry
  | handle h => sorry

theorem lem_proj_evalCtx
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c) (D_n : List Network.ProcDef)
    (r : PName) (ctx : Choreo.EvalCtx)
    (hSteppable : Steppable r Γ ctx)
    (hCtx : TypedEC F D_c Θ Γ ctx Θ' T T' ē ē')
    (hProj: ProjChoreo F D_c hWFF hWFD r Γ (ctx.fill M) PM) :
    ∃ (netCtx : Network.EvalCtx),
      netCtx.boundHandlers = projEffRow ctx.boundHandlers r ∧
      ∀ (N' : Choreo.Choreo),
        (hTypedN' : Choreo.TypedC F D_c Θ' Γ N' T' ē') →
        (hN'Proj : ProjChoreo F D_c hWFF hWFD r Γ N' PN') →
        (r ∈ pnChoreo Γ N' → ProjChoreo F D_c hWFF hWFD r Γ (ctx.fill N') (netCtx.fill PN')) ∧
        (r ∉ pnChoreo Γ N' →
            ∃ Q, ProjChoreo F D_c hWFF hWFD r Γ (ctx.fill N') Q ∧
                 ProcSilentSteps D_n (netCtx.fill PN') Q) := by
  induction ctx generalizing Θ T' ē' PM with
  | nil =>
    exists []
    simp [Network.EvalCtx.fill, EvalCtx.fill, Network.EvalCtx.boundHandlers, EvalCtx.boundHandlers, projEffRow]
    simp [EvalCtx.fill] at hProj
    intros N' hTypedN' hN'Proj
    constructor
    · intro hIn; exact hN'Proj
    · intro hNotIn; exact ⟨PN', hN'Proj, ProcSilentSteps.refl _⟩
  | frame f ctx' ih =>
    cases hSteppable with
    | frame _ _ hSteppable' =>
      -- have ih' := ih  hSteppable'
      have hCtx' := lem_inv_frame hCtx
      rcases hCtx' with ⟨Θ'', T'', ē'', hCtx'⟩
      -- have ih' := ih hSteppable' hCtx'
      sorry
  | ans => sorry

-- ─── §5.2 Lemma 8: Distinct-process context projection ───────────────────────

theorem lem_proj_distinct
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c) (D_n : List Network.ProcDef)
    (Θ Θ' : PCtx) (Γ : List Choreo.Ty) (T T' : Choreo.Ty) (ē ē' : List Effect)
    (ctx : Choreo.EvalCtx) (p r : PName)
    (hne  : p ≠ r)
    (hCtx : TypedEC F D_c Θ Γ ctx Θ' T T' ē ē') :
    ∃ (netCtx : Network.EvalCtx),
      ∀ (N' : Choreo.Choreo),
        (hTypedN' : Choreo.TypedC F D_c Θ' Γ N' T' ē') →
        (hN'Proj : ProjChoreo F D_c hWFF hWFD r Γ N' PN') →
        (p ∈ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), ProjChoreo F D_c hWFF hWFD r Γ N' PN' →
            ProjChoreo F D_c hWFF hWFD r Γ (ctx.fill N') (netCtx.fill PN')) ∧
        (p ∉ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), ProjChoreo F D_c hWFF hWFD r Γ N' PN' →
            ∃ Q, ProjChoreo F D_c hWFF hWFD r Γ (ctx.fill N') Q ∧
                 ProcSilentSteps D_n (netCtx.fill PN') Q) := by
  sorry

end Choreff
