import Choreff.Projection.Defs
import Choreff.Choreo.Properties
import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Prophecy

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
  | .letIn_obs _ _ _ _ _ _ h2, .letIn_obs _ _ _ _ _ _ h2' => by
      have heq := ProjChoreo.inj_eq h2 h2'
      -- heq : shiftProc 0 1 P1 = shiftProc 0 1 P2; recover P1 = P2 via lem_subst_shift_cancel
      have hh := Network.lem_subst_shift_cancel 0 Network.Val.bot P1
      rw [heq] at hh
      exact hh.symm.trans (Network.lem_subst_shift_cancel 0 Network.Val.bot P2)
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
  | .handle_in _ _ _ _ _ hps _ _, .handle_handler _ _ _ _ _ hps' _ _ _ => absurd hps hps'
  | .handle_in _ _ _ _ _ hps _ _, .handle_bot _ _ _ hps' _ => absurd hps hps'
  | .handle_handler _ _ _ _ _ hps _ _ _, .handle_in _ _ _ _ _ hps' _ _ => absurd hps' hps
  | .handle_handler _ _ _ _ _ _ _ hM hh, .handle_handler _ _ _ _ _ _ _ hM' hh' =>
      by simp [ProjChoreo.inj_eq hM hM', ProjHandlerOutOfScope.inj_eq hh hh']
  | .handle_handler _ _ _ _ _ _ hpn _ _, .handle_bot _ _ _ _ hpn' => absurd hpn hpn'
  | .handle_bot _ _ _ hps _, .handle_in _ _ _ _ _ hps' _ _ => absurd hps' hps
  | .handle_bot _ _ _ _ hpn, .handle_handler _ _ _ _ _ _ hpn' _ _ => absurd hpn' hpn
  | .handle_bot _ _ _ _ _, .handle_bot _ _ _ _ _ => rfl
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

private inductive ProcSilentSteps (F: List Network.EffSig) (D : List Network.ProcDef) :
    Network.Proc → Network.Proc → Prop where
  | refl (P : Network.Proc) : ProcSilentSteps F D P P
  | step {P Q R : Network.Proc} :
      Network.ProcStep F D P .silent Q →
      ProcSilentSteps F D Q R →
      ProcSilentSteps F D P R

-- Silent reduction is preserved under wrapping by an arbitrary Network.Frame,
-- since ProcStep (unlike raw ProcRed) is already closed under EvalCtx = List Frame.
private theorem ProcSilentSteps.frame_cong {F : List Network.EffSig} {D : List Network.ProcDef}
    {P Q : Network.Proc} (nf : Network.Frame) (h : ProcSilentSteps F D P Q) :
    ProcSilentSteps F D (nf.fill P) (nf.fill Q) := by
  induction h with
  | refl P => exact ProcSilentSteps.refl _
  | step hStep _ ih =>
    cases hStep with
    | step P' Q' ctx _ hRed =>
      have hEq : ∀ P'' : Network.Proc, nf.fill (ctx.fill P'') = (ctx ++ [nf]).fill P'' := by
        intro P''
        simp [Network.EvalCtx.fill, List.foldl_append]
      rw [hEq] at ih
      rw [hEq]
      exact ProcSilentSteps.step (Network.ProcStep.step P' Q' (ctx ++ [nf]) .silent hRed) ih

-- Embed a root-level ProcRed step as a ProcStep under the empty context.
private theorem Network.ProcStep.ofRed {F : List Network.EffSig} {D : List Network.ProcDef}
    {P Q : Network.Proc} {l : PLabel} (hRed : Network.ProcRed F D P l Q) :
    Network.ProcStep F D P l Q :=
  Network.ProcStep.step P Q [] l hRed

private theorem ProcSilentSteps.trans {F : List Network.EffSig} {D : List Network.ProcDef}
    {P Q R : Network.Proc} (h1 : ProcSilentSteps F D P Q) (h2 : ProcSilentSteps F D Q R) :
    ProcSilentSteps F D P R := by
  induction h1 with
  | refl => exact h2
  | step hStep _ ih => exact ProcSilentSteps.step hStep (ih h2)

-- ─── Bound handlers ───────────────────────────────────────────────────────────

private def Choreo.Frame.boundHandler : Choreo.Frame → List Effect
  | .handle h => [h.eff]
  | _         => []

private def Network.Frame.boundHandler : Network.Frame → List Effect
  | .handle h => [h.eff]
  | _         => []

-- ─── §5.2 Lemma 1 ────────────────────────────────────────────────────────────
-- Encoded in the definition: ProjVal F D returns a Network.Val.

-- ─── §5.2 Lemma 2: Bottom iff not-participant ────────────────────────────────
-- TODO: Replace pnChoreo with pnChoreoCtx (context-aware).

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
        -- hBot : P2 = .val .bot (new def: result = P2)
        -- hM2 : ProjChoreo p (T::Γ) M2 (shiftProc 0 1 P2)
        subst hBot
        simp only [Network.shiftProc, Network.shiftVal] at hM2
        simp only [pnChoreo, Finset.notMem_union]
        exact ⟨⟨(not_or.mp hp').1, (not_or.mp hp').2⟩, (lem_proj_bot hM2).mp rfl⟩
    | ite_owner => simp at hBot
    | ite_obs_in => simp at hBot
    | ite_obs_out Γ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
        rw [hBot] at hMerge
        have hPMs : PM1 = .val .bot ∧ PM2 = .val .bot := by
          cases hMerge with | merge_bot => simp
        simp only [pnChoreo, Finset.notMem_union, Finset.mem_singleton]
        exact ⟨⟨⟨hpq, hpM⟩, (lem_proj_bot hM1).mp hPMs.1⟩, (lem_proj_bot hM2).mp hPMs.2⟩
    | select_sender => simp at hBot
    | select_receiver => simp at hBot
    | select_obs Γ q r l M PM hpq hpr hM =>
        simp [pnChoreo, hpq, hpr, (lem_proj_bot hM).mp hBot]
    | handle_in => simp at hBot
    | handle_handler => simp at hBot
    | handle_bot Γ M h hps hpn =>
        simp only [pnChoreo, Finset.notMem_union] at *
        exact hpn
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
        -- After case split, P (outer result) = P2 (constructor arg); Lean keeps P.
        -- hM2 : ProjChoreo p (T::Γ) M2 (shiftProc 0 1 P); hp : p ∉ pnChoreo Γ (.letIn T M1 M2)
        simp [pnChoreo] at hp
        -- (lem_proj_bot hM2).mpr hp.2.2 : shiftProc 0 1 P = .val .bot
        -- Recover P = .val .bot via lem_subst_shift_cancel
        have hShift : Network.shiftProc 0 1 P = .val .bot := (lem_proj_bot hM2).mpr hp.2.2
        calc P = Network.substProc 0 .bot (Network.shiftProc 0 1 P) :=
                  (Network.lem_subst_shift_cancel 0 Network.Val.bot P).symm
             _ = Network.substProc 0 .bot (.val .bot) := by rw [hShift]
             _ = .val .bot := by simp [Network.substProc, Network.substVal]
    | ite_owner Γ M M1 M2 PM PM1 PM2 hM hM1 hM2 =>
      simp [pnChoreo] at hp
    | ite_obs_in Γ M M1 M2 PM PM1 PM2 merged hpM q hpq hM hM1 hM2 hMerge =>
      simp only [pnChoreo, Finset.notMem_union, Finset.mem_singleton] at hp
      exact absurd hpM hp.1.1.2
    | ite_obs_out Γ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
      simp only [pnChoreo, Finset.notMem_union, Finset.mem_singleton] at hp
      rw [(lem_proj_bot hM1).mpr hp.1.2, (lem_proj_bot hM2).mpr hp.2] at hMerge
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
      simp [hp]
    | handle_bot Γ M h hps hpn =>
      simp [pnChoreo] at hp; rfl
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

lemma lem_proj_bot_val_typed
    (hTyped : TypedC F D Θ Γ (.val V) T ē)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (hp : p ∉ pnVal Γ V):
    ProjVal F D hWFF hWFD p Γ V .bot := by
  cases V with
  | var i =>
    have hLookup : ∃ T', Γ[i]? = some T' ∧ Choreo.TySub Θ T' T := by
      generalize hv : (Choreo.Choreo.val (.var i)) = M at hTyped
      induction hTyped with
      | var _ _ _ _ hLookup hPnt =>
        obtain ⟨rfl⟩ := hv
        exact ⟨_, hLookup, Choreo.TySub.refl _ hPnt⟩
      | sub _ _ _ t t' _ _ _ hsub _ ih =>
        obtain ⟨rfl⟩ := hv
        rcases ih hp (rfl) with ⟨T', hLookup, hTSub⟩
        exact ⟨T', hLookup, Choreo.TySub.trans _ _ _ hTSub hsub⟩
      | _ => simp at hv
    rcases hLookup with ⟨T', hLookup, hTSub⟩
    have hPnT : pnTy T' ⊆ pnTy T := by
      cases hTSub with
      | baseat => simp [pnTy]
      | arrow _ _ _ _ _ _ _ _ _ _ hPnT => exact hPnT
    exact ProjVal.var_bot _ _ hLookup (by intro hp'; absurd hp; simp [pnVal, hLookup]; exact hp')
  | lam T body =>
    obtain ⟨_, _, _, _, _, _, _, hBody⟩ := Choreo.lem_inv_lam _ _ _ _ _ _ _ _ hTyped
    simp [pnVal] at hp
    have hBodyProj := lem_proj_bot_typed hBody hWFF hWFD hp.2
    exact ProjVal.lam_bot _ _ _ _ (by rw [not_or]; exact hp) hBodyProj
  | com q r =>
    simp [pnVal] at hp
    exact ProjVal.com_bot _ _ _ hp.1 hp.2
  | const c =>
    simp [pnVal] at hp
    exact ProjVal.const_bot _ _ _ hp
  | raise eff =>
    simp [pnVal, Choreo.pnEff] at hp
    exact ProjVal.raise_bot _ _ (by simp [projEffect]; sorry)

lemma lem_proj_bot_typed
    (hTyped : TypedC F D Θ Γ M T ē)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (hp : p ∉ pnChoreo Γ M):
    ProjChoreo F D hWFF hWFD p Γ M (.val .bot) := by
  cases M with
  | val v => exact ProjChoreo.val _ _ _ (lem_proj_bot_val_typed hTyped hWFF hWFD hp)
  | app M1 M2 =>
    obtain ⟨T', ps, hM1, hM2⟩ := Choreo.lem_inv_app _ _ hWFF hWFD _ _ _ _ _ _ hTyped
    simp [pnChoreo] at hp
    have hM1Proj := lem_proj_bot_typed hM1 hWFF hWFD hp.1
    have hM2Proj := lem_proj_bot_typed hM2 hWFF hWFD hp.2
    exact ProjChoreo.app_bot _ _ _ _ _ (by rw [not_or]; exact hp) hM1Proj hM2Proj
  | letIn T M1 M2 =>
    obtain ⟨hpn, hM1, hM2⟩ := Choreo.lem_inv_letIn _ _ _ _ _ _ _ _ _ hTyped
    simp [pnChoreo] at hp
    have hM2Proj := lem_proj_bot_typed hM2 hWFF hWFD hp.2.2
    exact ProjChoreo.letIn_obs _ _ _ _ _ (by rw [not_or]; exact ⟨hp.1, hp.2.1⟩) hM2Proj
  | ite q M M1 M2 =>
    obtain ⟨hq, hM, hM1, hM2⟩ := Choreo.lem_inv_ite _ _ _ _ _ _ _ _ _ _ hTyped
    simp [pnChoreo] at hp
    have hM1Proj := lem_proj_bot_typed hM1 hWFF hWFD hp.2.2.1
    have hM2Proj := lem_proj_bot_typed hM2 hWFF hWFD hp.2.2.2
    exact ProjChoreo.ite_obs_out _ _ _ _ _ _ _ hp.2.1 _ hp.1 hM1Proj hM2Proj (MergeProc.merge_bot)
  | select q r l M =>
    obtain ⟨hq, hr, hM⟩ := Choreo.lem_inv_sel _ _ _ _ _ _ _ _ _ _ hTyped
    simp [pnChoreo] at hp
    have hMProj := lem_proj_bot_typed hM hWFF hWFD hp.2.2
    exact ProjChoreo.select_obs _ _ _ _ _ _ hp.1 hp.2.1 hMProj
  | handle M h =>
    obtain ⟨t, ē₀, qs, rs, sig,
          hSub, hESub, hSig, hName, hSigPs, hLen, hNodup, hT1, hTk, hIn, hTkPn,
          hEffBody, hRetBody, hM⟩ := Choreo.lem_inv_handle _ _ _ _ _ _ _ _ hTyped
    cases h with
    | mk eff tx tk effBody tr retBody =>
      simp [Choreo.CHandler.eff, Choreo.CHandler.contVarTy, Choreo.CHandler.effVarTy, Choreo.CHandler.retVarTy,
        Choreo.CHandler.effBody, Choreo.CHandler.retBody] at *
      simp [pnChoreo] at hp
      have hMProj := lem_proj_bot_typed hM hWFF hWFD hp.1
      exact ProjChoreo.handle_bot _ _ _ (by simp [pnCHandler, Choreo.pnEff] at hp; exact hp.2.1) (by simp [hp])
  | call f ps =>
    simp [pnChoreo] at hp
    exact ProjChoreo.call_bot _ _ _ (by simp; intro x hx; sorry)

end

-- ─── §5.2 Lemma 3: Projection commutes with substitution ─────────────────────
--
-- Generalized to a de Bruijn prefix Δ: substituting at index |Δ| commutes with
-- projection under context Δ ++ T :: Γ → Δ ++ Γ.
--
-- Hard subcases that are sorry'd:
--  • var_in/var_bot: list-append indexing lemmas + a shift-weakening lemma for
--    ProjVal (when i = |Δ|, the substituted value needs lifting by |Δ| steps).
--  • pn-conditions in letIn_obs/ite_obs_out/handle_bot after substitution:
--    require lem_varSub_pn_choreo-style lemmas for the network context.
--
-- The structural commutation for letIn_obs uses Network.lem_subst_shift_comm.

-- ─── Free-variable predicates (Network) ───────────────────────────────────────
mutual
  private def FreeInNVal (j : Nat) : Network.Val → Prop
    | .var i      => i = j
    | .lam _ body => FreeInNProc (j + 1) body
    | .fix _ body => FreeInNProc (j + 2) body
    | _           => False
  private def FreeInNProc (j : Nat) : Network.Proc → Prop
    | .val v           => FreeInNVal j v
    | .app P1 P2       => FreeInNProc j P1 ∨ FreeInNProc j P2
    | .ite P1 P2 P3    => FreeInNProc j P1 ∨ FreeInNProc j P2 ∨ FreeInNProc j P3
    | .select _ _ body => FreeInNProc j body
    | .offer _ brs     => FreeInNBrs j brs
    | .handle body h   => FreeInNProc j body ∨ FreeInNHandler j h
    | .call _ _        => False
  private def FreeInNHandler (j : Nat) : Network.Handler → Prop
    | .mk _ _ _ bodyEff _ bodyRet =>
        FreeInNProc (j + 2) bodyEff ∨ FreeInNProc (j + 1) bodyRet
  private def FreeInNBrs (j : Nat) : List (BrLabel × Network.Proc) → Prop
    | []             => False
    | (_, b) :: rest => FreeInNProc j b ∨ FreeInNBrs j rest
end

-- ─── Free-variable predicates (Choreo) ───────────────────────────────────────
mutual
  private def FreeInCVal (j : Nat) : Choreo.Val → Prop
    | .var i      => i = j
    | .lam _ body => FreeInCChoreo (j + 1) body
    | _           => False
  private def FreeInCChoreo (j : Nat) : Choreo.Choreo → Prop
    | .val v           => FreeInCVal j v
    | .app M1 M2       => FreeInCChoreo j M1 ∨ FreeInCChoreo j M2
    | .letIn _ M1 M2   => FreeInCChoreo j M1 ∨ FreeInCChoreo (j + 1) M2
    | .ite _ M M1 M2   => FreeInCChoreo j M ∨ FreeInCChoreo j M1 ∨ FreeInCChoreo j M2
    | .select _ _ _ M  => FreeInCChoreo j M
    | .handle M h      => FreeInCChoreo j M ∨ FreeInCCHandler j h
    | .call _ _        => False
  private def FreeInCCHandler (j : Nat) : Choreo.CHandler → Prop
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
    | .fix ty body, hF => by
        simp only [FreeInNVal] at hF
        simp only [Network.shiftVal, Network.substVal]
        exact congrArg (Network.Val.fix ty) (shift_subst_recover_proc (c + 2) w body hF)
    | .send _, _ | .recv _, _ | .const _, _ | .bot, _ | .raise _, _ => by
        simp [Network.shiftVal, Network.substVal]
  private theorem shift_subst_recover_proc (c : Nat) (w : Network.Val) :
      ∀ P : Network.Proc, ¬ FreeInNProc c P →
      Network.shiftProc c 1 (Network.substProc c w P) = P
    | .val v, hF => by
        simp only [FreeInNProc] at hF
        simp only [Network.shiftProc, Network.substProc]
        exact congrArg Network.Proc.val (shift_subst_recover_val c w v hF)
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

private theorem lem_shift_subst_recover_proc (c : Nat) (w : Network.Val) (P : Network.Proc)
    (hFree : ¬ FreeInNProc c P) :
    Network.shiftProc c 1 (Network.substProc c w P) = P :=
  shift_subst_recover_proc c w P hFree

-- ─── FreeInNProc (j+1) (shiftProc c 1 P) ↔ FreeInNProc j P  (when c ≤ j) ───
mutual
  private theorem fv_shift_val (c j : Nat) (v : Network.Val) (hjc : c ≤ j) :
      (FreeInNVal (j + 1) (Network.shiftVal c 1 v) ↔ FreeInNVal j v) := by
    cases v with
    | var i =>
        simp only [Network.shiftVal, FreeInNVal]
        split_ifs with hic
        · constructor <;> intro h <;> omega
        · constructor <;> intro h <;> omega
    | lam ty body =>
        simp only [Network.shiftVal, FreeInNVal]
        exact fv_shift_proc (c + 1) (j + 1) body (by omega)
    | fix ty body =>
        simp only [Network.shiftVal, FreeInNVal]
        exact fv_shift_proc (c + 2) (j + 2) body (by omega)
    | send _ | recv _ | const _ | bot | raise _ =>
        simp [Network.shiftVal, FreeInNVal]

  private theorem fv_shift_proc (c j : Nat) (P : Network.Proc) (hjc : c ≤ j) :
      (FreeInNProc (j + 1) (Network.shiftProc c 1 P) ↔ FreeInNProc j P) := by
    cases P with
    | val v =>
        simp only [Network.shiftProc, FreeInNProc]
        exact fv_shift_val c j v hjc
    | app P1 P2 =>
        simp only [Network.shiftProc, FreeInNProc]
        exact or_congr (fv_shift_proc c j P1 hjc) (fv_shift_proc c j P2 hjc)
    | ite P1 P2 P3 =>
        simp only [Network.shiftProc, FreeInNProc]
        exact or_congr (fv_shift_proc c j P1 hjc)
                       (or_congr (fv_shift_proc c j P2 hjc) (fv_shift_proc c j P3 hjc))
    | select p l body =>
        simp only [Network.shiftProc, FreeInNProc]
        exact fv_shift_proc c j body hjc
    | offer p brs =>
        simp only [Network.shiftProc, FreeInNProc]
        exact fv_shift_brs c j brs hjc
    | handle body h =>
        simp only [Network.shiftProc, FreeInNProc]
        exact or_congr (fv_shift_proc c j body hjc) (fv_shift_handler c j h hjc)
    | call _ _ => simp [Network.shiftProc, FreeInNProc]

  private theorem fv_shift_handler (c j : Nat) (h : Network.Handler) (hjc : c ≤ j) :
      (FreeInNHandler (j + 1) (Network.shiftHandler c 1 h) ↔ FreeInNHandler j h) := by
    cases h with
    | mk eff tx tk bodyEff tr bodyRet =>
        simp only [Network.shiftHandler, FreeInNHandler]
        exact or_congr (fv_shift_proc (c + 2) (j + 2) bodyEff (by omega))
                       (fv_shift_proc (c + 1) (j + 1) bodyRet (by omega))

  private theorem fv_shift_brs (c j : Nat) (brs : List (BrLabel × Network.Proc)) (hjc : c ≤ j) :
      (FreeInNBrs (j + 1) (Network.shiftBrs c 1 brs) ↔ FreeInNBrs j brs) := by
    match brs with
    | [] => simp [Network.shiftBrs, FreeInNBrs]
    | (l, b) :: rest =>
        simp only [Network.shiftBrs, FreeInNBrs]
        exact or_congr (fv_shift_proc c j b hjc) (fv_shift_brs c j rest hjc)
end

-- ─── Free variable implies participant membership ─────────────────────────────
mutual
  private theorem fv_pnCVal (j : Nat) (p : PName) (Γ : List Choreo.Ty)
      (T : Choreo.Ty) (hLookup : Γ[j]? = some T) (hp : p ∈ pnTy T) :
      ∀ v : Choreo.Val, FreeInCVal j v → p ∈ pnVal Γ v
    | .var i, hF => by
        simp only [FreeInCVal] at hF; subst hF
        simp only [Choreo.pnVal, hLookup]; exact hp
    | .lam T' body, hF => by
        simp only [FreeInCVal] at hF
        simp only [Choreo.pnVal, Finset.mem_union]
        right
        exact fv_pnCChoreo (j + 1) p (T' :: Γ) T
              (by simp only [List.getElem?_cons_succ, hLookup]) hp body hF
    | .com _ _, hF => by simp [FreeInCVal] at hF
    | .const _ _, hF => by simp [FreeInCVal] at hF
    | .raise _, hF => by simp [FreeInCVal] at hF
  private theorem fv_pnCChoreo (j : Nat) (p : PName) (Γ : List Choreo.Ty)
      (T : Choreo.Ty) (hLookup : Γ[j]? = some T) (hp : p ∈ pnTy T) :
      ∀ M : Choreo.Choreo, FreeInCChoreo j M → p ∈ pnChoreo Γ M
    | .val v, hF => by
        simp only [Choreo.pnChoreo]
        exact fv_pnCVal j p Γ T hLookup hp v hF
    | .app M1 M2, hF => by
        simp only [FreeInCChoreo, Choreo.pnChoreo, Finset.mem_union] at *
        rcases hF with h | h
        · exact Or.inl (fv_pnCChoreo j p Γ T hLookup hp M1 h)
        · exact Or.inr (fv_pnCChoreo j p Γ T hLookup hp M2 h)
    | .letIn T' M1 M2, hF => by
        simp only [FreeInCChoreo, Choreo.pnChoreo, Finset.mem_union] at *
        rcases hF with h | h
        · exact Or.inl (Or.inr (fv_pnCChoreo j p Γ T hLookup hp M1 h))
        · exact Or.inr (fv_pnCChoreo (j + 1) p (T' :: Γ) T
                (by simp only [List.getElem?_cons_succ, hLookup]) hp M2 h)
    | .ite q M M1 M2, hF => by
        simp only [FreeInCChoreo, Choreo.pnChoreo, Finset.mem_union, Finset.mem_singleton] at *
        rcases hF with h | h | h
        · exact Or.inl (Or.inl (Or.inr (fv_pnCChoreo j p Γ T hLookup hp M h)))
        · exact Or.inl (Or.inr (fv_pnCChoreo j p Γ T hLookup hp M1 h))
        · exact Or.inr (fv_pnCChoreo j p Γ T hLookup hp M2 h)
    | .select p' q l M, hF => by
        simp only [FreeInCChoreo, Choreo.pnChoreo, Finset.mem_union] at *
        exact Or.inr (fv_pnCChoreo j p Γ T hLookup hp M hF)
    | .handle M h, hF => by
        simp only [FreeInCChoreo, Choreo.pnChoreo, Finset.mem_union] at *
        rcases hF with h1 | h1
        · exact Or.inl (fv_pnCChoreo j p Γ T hLookup hp M h1)
        · exact Or.inr (fv_pnCCHandler j p Γ T hLookup hp h h1)
    | .call _ _, hF => by simp [FreeInCChoreo] at hF
  private theorem fv_pnCCHandler (j : Nat) (p : PName) (Γ : List Choreo.Ty)
      (T : Choreo.Ty) (hLookup : Γ[j]? = some T) (hp : p ∈ pnTy T) :
      ∀ h : Choreo.CHandler, FreeInCCHandler j h → p ∈ pnCHandler Γ h
    | .mk eff tx tk effBody tr retBody, hF => by
        simp only [FreeInCCHandler, Choreo.pnCHandler, Finset.mem_union] at *
        rcases hF with h | h
        · exact Or.inl (Or.inl (Or.inr
            (fv_pnCChoreo (j + 2) p (tk :: tx :: Γ) T
              (by simp only [List.getElem?_cons_succ, hLookup]) hp effBody h)))
        · exact Or.inr
            (fv_pnCChoreo (j + 1) p (tr :: Γ) T
              (by simp only [List.getElem?_cons_succ, hLookup]) hp retBody h)
end

private theorem lem_fv_pnChoreo (j : Nat) (p : PName) (Γ : List Choreo.Ty)
    (T : Choreo.Ty) (hLookup : Γ[j]? = some T) (hp : p ∈ pnTy T)
    (M : Choreo.Choreo) (hFree : FreeInCChoreo j M) :
    p ∈ pnChoreo Γ M :=
  fv_pnCChoreo j p Γ T hLookup hp M hFree

private theorem lem_fv_merge
    (hMerge : MergeProc M1 M2 merged) (hFree : FreeInNProc j merged) :
    FreeInNProc j M1 ∨ FreeInNProc j M2 := by
  cases hMerge with
  | merge_bot => simp [hFree]
  | merge_offer bs1 bs2 p hbs1 hbs2 hDisjoint =>
    simp [FreeInNProc] at *
    induction bs1 with
    | nil => simp at hFree; exact Or.inr hFree
    | cons head rest ih =>
      rcases head with ⟨l, b1⟩
      by_cases hb : FreeInNProc j b1
      · simp [FreeInNBrs]
        exact Or.inl (Or.inl hb)
      · simp [FreeInNBrs, hb]
        by_cases hrest : rest = []
        · simp [FreeInNBrs, hb, hrest] at hFree
          exact Or.inr hFree
        · simp [labelsDisjoint] at hDisjoint ih
          simp [FreeInNBrs, hb] at hFree
          exact ih hrest hDisjoint.2 hFree

-- ─── Free variable in projected proc implies type membership ──────────────────
mutual

  private theorem fv_proj_val_fwd {Γ V v} (hU : ProjVal F D hWFF hWFD p Γ V v) (j : Nat)
      (hF : FreeInNVal j v) :
      FreeInCVal j V ∧ ∃ T, Γ[j]? = some T ∧ p ∈ pnTy T :=
    match hU with
    | .var_in _ i hLookup hp => by
        simp only [FreeInNVal] at hF; subst hF
        exact ⟨rfl, _, hLookup, hp⟩
    | .var_bot _ i hLookup hp => by simp [FreeInNVal] at hF
    | .lam_in _ T' body bodyP hbp hb => by
        simp only [FreeInNVal] at hF
        have ⟨hCF, T'', hL, hr⟩ := fv_proj_choreo_fwd hb (j + 1) hF
        simp only [List.getElem?_cons_succ] at hL
        exact ⟨hCF, T'', hL, hr⟩
    | .lam_bot _ T' body bodyP hp hb => by simp [FreeInNVal] at hF
    | .com_send _ q _ => by simp [FreeInNVal] at hF
    | .com_recv _ q _ => by simp [FreeInNVal] at hF
    | .com_bot _ q r hq hr => by simp [FreeInNVal] at hF
    | .const_in _ c => by simp [FreeInNVal] at hF
    | .const_bot _ q c h => by simp [FreeInNVal] at hF
    | .raise_in _ eff e h => by simp [FreeInNVal] at hF
    | .raise_bot _ eff h => by simp [FreeInNVal] at hF

  private theorem fv_proj_choreo_fwd {Γ M PM} (hPM : ProjChoreo F D hWFF hWFD p Γ M PM) (j : Nat)
      (hF : FreeInNProc j PM) :
      FreeInCChoreo j M ∧ ∃ T, Γ[j]? = some T ∧ p ∈ pnTy T :=
    match hPM with
    | .val _ v vP hv => by
        simp only [FreeInNProc] at hF
        have ⟨hCV, T, hL, hr⟩ := fv_proj_val_fwd hv j hF
        exact ⟨hCV, T, hL, hr⟩
    | .app_in _ M1 M2 P1 P2 hp h1 h2 => by
        simp only [FreeInNProc] at hF
        rcases hF with hF1 | hF2
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd h1 j hF1
          exact ⟨Or.inl hCF, T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd h2 j hF2
          exact ⟨Or.inr hCF, T, hL, hr⟩
    | .app_bot _ M1 M2 P1 P2 hp h1 h2 => by simp [FreeInNProc, FreeInNVal] at hF
    | .letIn_in _ T' M1 M2 P1 P2 hp h1 h2 => by
        simp only [FreeInNProc, FreeInNVal] at hF
        rcases hF with hF2 | hF1
        · have ⟨hCF, T'', hL, hr⟩ := fv_proj_choreo_fwd h2 (j + 1) hF2
          simp only [List.getElem?_cons_succ] at hL
          exact ⟨Or.inr hCF, T'', hL, hr⟩
        · have ⟨hCF, T'', hL, hr⟩ := fv_proj_choreo_fwd h1 j hF1
          exact ⟨Or.inl hCF, T'', hL, hr⟩
    | .letIn_obs _ T' M1 M2 P2 hp h2 => by
        have hShift := (fv_shift_proc 0 j P2 (Nat.zero_le j)).mpr hF
        have ⟨hCF, T'', hL, hr⟩ := fv_proj_choreo_fwd h2 (j + 1) hShift
        simp only [List.getElem?_cons_succ] at hL
        exact ⟨Or.inr hCF, T'', hL, hr⟩
    | .ite_owner _ M M1 M2 PM PM1 PM2 hM hM1 hM2 => by
        simp only [FreeInNProc] at hF
        rcases hF with (hFM | hFM1 | hFM2)
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM j hFM
          exact ⟨Or.inl hCF, T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM1 j hFM1
          exact ⟨Or.inr (Or.inl hCF), T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM2 j hFM2
          exact ⟨Or.inr (Or.inr hCF), T, hL, hr⟩
    | .ite_obs_in _ M M1 M2 PM PM1 PM2 merged hpM q hpq hM hM1 hM2 hMerge => by
        simp only [FreeInNProc, FreeInNVal] at hF
        rcases hF with hF1 | hF2
        · rw [fv_shift_proc 0 j merged (Nat.zero_le j)] at hF1
          rcases lem_fv_merge hMerge hF1 with hF1' | hF2'
          · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM1 j hF1'
            exact ⟨Or.inr (Or.inl hCF), T, hL, hr⟩
          · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM2 j hF2'
            exact ⟨Or.inr (Or.inr hCF), T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM j hF2
          exact ⟨Or.inl hCF, T, hL, hr⟩
    | .ite_obs_out _ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge => by
        rcases lem_fv_merge hMerge hF with hF1 | hF2
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM1 j hF1
          exact ⟨Or.inr (Or.inl hCF), T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM2 j hF2
          exact ⟨Or.inr (Or.inr hCF), T, hL, hr⟩
    | .select_sender _ q l M PM hpq hM => by
        simp only [FreeInNProc] at hF
        have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM j hF
        exact ⟨hCF, T, hL, hr⟩
    | .select_receiver _ q l M PM hpq hM => by
        simp only [FreeInNProc, FreeInNBrs, or_false] at hF
        have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM j hF
        exact ⟨hCF, T, hL, hr⟩
    | .select_obs _ q r' l M PM hpq hpr hM => by
        have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM j hF
        exact ⟨hCF, T, hL, hr⟩
    | .handle_in _ M h PM nh hps hM hh => by
        simp only [FreeInNProc] at hF
        rcases hF with hF1 | hF2
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM j hF1
          exact ⟨Or.inl hCF, T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_handler_in_fwd hh j hF2
          exact ⟨Or.inr hCF, T, hL, hr⟩
    | .handle_handler _ M h PM fixProc hps hpn hM hh => by
        simp only [FreeInNProc] at hF
        rcases hF with hF1 | hF2
        · cases hh with
          | mk Γ' eff tx tk tr effBody retBody bodyEff bodyRet merged hEffBody hRetBody hMerge =>
            simp [Choreo.CHandler.eff, pnCHandler, Choreo.pnEff] at *
            simp [FreeInNProc, FreeInNVal] at hF1
            simp [FreeInCChoreo, FreeInCCHandler]
            have hMerge' := lem_fv_merge hMerge hF1
            rw [fv_shift_proc 2 (j + 2) bodyEff sorry,
              fv_shift_proc 0 (j + 2) _ (Nat.zero_le (j + 2)),
              fv_shift_proc 1 (j + 1) _ sorry] at hMerge'
            rcases hMerge' with hF1' | hF2'
            · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hEffBody (j + 2) hF1'
              simp only [List.getElem?_cons_succ] at hL
              exact ⟨Or.inr (Or.inl hCF), T, hL, hr⟩
            · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hRetBody (j + 1) hF2'
              simp only [List.getElem?_cons_succ] at hL
              exact ⟨Or.inr (Or.inr hCF), T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM j hF2
          exact ⟨Or.inl hCF, T, hL, hr⟩
    | .handle_bot _ M h hps hpn => by simp [FreeInNProc, FreeInNVal] at hF
    | .call_in _ f ps i h => by simp [FreeInNProc] at hF
    | .call_bot _ f ps h => by simp [FreeInNProc, FreeInNVal] at hF

  private theorem fv_proj_handler_in_fwd {Γ h nh} (hh : ProjHandlerInScope F D hWFF hWFD p Γ h nh) (j : Nat)
      (hF : FreeInNHandler j nh) :
      FreeInCCHandler j h ∧ ∃ T, Γ[j]? = some T ∧ p ∈ pnTy T := by
    cases hh with
    | mk Γ' eff effVarTy contVarTy retVarTy effBody retBody eff' bodyEff bodyRet hEff' hEffBody hRetBody =>
        simp only [FreeInNHandler] at hF
        rcases hF with hF1 | hF2
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hEffBody (j + 2) hF1
          simp only [List.getElem?_cons_succ] at hL
          exact ⟨Or.inl hCF, T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hRetBody (j + 1) hF2
          simp only [List.getElem?_cons_succ] at hL
          exact ⟨Or.inr hCF, T, hL, hr⟩
end

theorem lem_fv_proj_choreo_fwd
    {Γ M PM} (hPM : ProjChoreo F D hWFF hWFD p Γ M PM) (j : Nat)
    (hFree : FreeInNProc j PM) :
    ∃ T, Γ[j]? = some T ∧ p ∈ pnTy T :=
  (fv_proj_choreo_fwd hPM j hFree).2

private lemma MergeProc_substProc
    (P1 P2 merged : Network.Proc) (Δ : Nat) (v : Network.Val)
    (hMerge : MergeProc P1 P2 merged) :
    MergeProc (Network.substProc Δ v P1) (Network.substProc Δ v P2) (Network.substProc Δ v merged) := by
  cases hMerge with
  | merge_bot => simp [Network.substProc, Network.substVal]; exact MergeProc.merge_bot
  | merge_offer bs1 bs2 p hBs1 hBs2 hDisjoint =>
    simp [Network.substProc]
    have hCommute : (Network.substBrs Δ v bs1) ++ (Network.substBrs Δ v bs2) = Network.substBrs Δ v (bs1 ++ bs2) := by
      sorry
    rw [←hCommute]
    exact MergeProc.merge_offer (Network.substBrs Δ v bs1) (Network.substBrs Δ v bs2) p
      (by sorry)
      (by sorry)
      (by sorry)

mutual

private theorem proj_val_subst_gen
    (F  : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (v' : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v')
    (Δ : List Choreo.Ty) (U : Choreo.Val) (u' : Network.Val)
    (hU : ProjVal F D hWFF hWFD p (Δ ++ T :: Γ) U u') :
    ProjVal F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.substVal Δ.length V U) (Network.substVal Δ.length v' u') :=
  match hU with
  | .var_in _ i hLookup hp =>
    -- Three sub-cases on the position of i relative to |Δ|.
    -- • i < |Δ|:  var unchanged; (Δ ++ Γ)[i]? = (Δ ++ T :: Γ)[i]? since prefix Δ unchanged.
    -- • i = |Δ|:  var replaced by V (resp. v'); need a weakening/shift lemma for ProjVal:
    --             ProjVal p Γ V v'  →  ProjVal p (Δ ++ Γ) (shiftVal 0 |Δ| V) (shiftVal 0 |Δ| v').
    -- • i > |Δ|:  var decrements; (Δ ++ Γ)[i-1]? = (Δ ++ T :: Γ)[i]? by list-append indexing.
    by
      sorry -- requires list indexing lemmas + ProjVal shift-weakening
  | .var_bot _ i hLookup hp =>
    by sorry -- same structure as var_in
  | .lam_in _ Tbind body bodyP hp hb =>
      .lam_in _ Tbind _ _
        (by sorry) -- hp: pnTy and pnChoreo conditions preserved after substChoreo
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV (Tbind :: Δ) body bodyP hb)
  | .lam_bot _ Tbind body bodyP hp hb =>
      .lam_bot _ Tbind _ _
        (by sorry) -- hp: negation of pn condition preserved after substChoreo
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV (Tbind :: Δ) body bodyP hb)
  | .com_send _ q hpq => .com_send _ q hpq
  | .com_recv _ q hpq => .com_recv _ q hpq
  | .com_bot  _ q r hq hr => .com_bot _ q r hq hr
  | .const_in _ c => .const_in _ c
  | .const_bot _ q c h => .const_bot _ q c h
  | .raise_in  _ eff e h => .raise_in  _ eff e h
  | .raise_bot _ eff h   => .raise_bot _ eff h

private theorem proj_choreo_subst_gen
    (F  : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (v' : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v')
    (Δ : List Choreo.Ty) (M : Choreo.Choreo) (PM : Network.Proc)
    (hPM : ProjChoreo F D hWFF hWFD p (Δ ++ T :: Γ) M PM) :
    ProjChoreo F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.substChoreo Δ.length V M) (Network.substProc Δ.length v' PM) :=
  match hPM with
  | .val _ v vP hv =>
      .val _ _ _ (proj_val_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ v vP hv)
  | .app_in _ M1 M2 P1 P2 hp h1 h2 =>
      .app_in _ _ _ _ _
        (by sorry) -- hp: pn condition preserved under substChoreo
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M1 P1 h1)
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M2 P2 h2)
  | .app_bot _ M1 M2 P1 P2 hp h1 h2 =>
      .app_bot _ _ _ _ _
        (by sorry) -- hp: negated pn condition preserved
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M1 P1 h1)
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M2 P2 h2)
  | .letIn_in _ Tbind M1 M2 P1 P2 hp h1 h2 =>
      .letIn_in _ Tbind _ _ _ _
        (by sorry) -- hp: pnTy Tbind and pnChoreo Γ M1 conditions preserved
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M1 P1 h1)
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV (Tbind :: Δ) M2 P2 h2)
  | .letIn_obs _ Tbind M1 M2 P2 hp h2 => by
      -- h2 : ProjChoreo p (Tbind :: Δ ++ T :: Γ) M2 (shiftProc 0 1 P2)
      -- IH with Δ' = Tbind :: Δ  (|Δ'| = |Δ| + 1):
      --   ProjChoreo p (Tbind :: Δ ++ Γ) (substChoreo (|Δ|+1) V M2) (substProc (|Δ|+1) v' (shiftProc 0 1 P2))
      -- By lem_subst_shift_comm (n=0, d=|Δ|, 0 ≤ |Δ|):
      --   substProc (|Δ|+1) v' (shiftProc 0 1 P2) = shiftProc 0 1 (substProc |Δ| v' P2)
      -- So the IH gives exactly what letIn_obs needs for the body.
      have ih := proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV (Tbind :: Δ) M2 _ h2
      simp only [List.length_cons] at ih
      rw [Network.lem_subst_shift_comm (n := 0) (d := Δ.length) (Nat.zero_le _) v' P2] at ih
      exact .letIn_obs _ Tbind _ _ _
        (by sorry) -- hp: negated pn condition preserved after substChoreo
        ih
  | .ite_owner _ M M1 M2 PM PM1 PM2 hM hM1 hM2 =>
      .ite_owner _ _ _ _ _ _ _
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M PM hM)
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M1 PM1 hM1)
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M2 PM2 hM2)
  | .ite_obs_in _ M M1 M2 PM PM1 PM2 merged hpM q hpq hM hM1 hM2 hMerge => by
      -- requires: MergeProc_substProc (subst distributes over MergeProc)
      -- + lem_subst_shift_comm for the shiftProc 0 1 merged inside the lam wrapper
      simp [Choreo.substChoreo, Network.substProc, Network.substVal]
      rw [Network.lem_subst_shift_comm 0 Δ.length (Nat.zero_le _) v' merged]
      exact .ite_obs_in _ _ _ _ _ _ _ _
        (by sorry) -- hpM: pn condition preserved after substChoreo
        q hpq
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M PM hM)
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M1 PM1 hM1)
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M2 PM2 hM2)
        (MergeProc_substProc PM1 PM2 merged Δ.length v' hMerge)
  | .ite_obs_out _ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge => by
      -- requires: MergeProc_substProc (subst distributes over MergeProc)
      simp [Choreo.substChoreo]
      exact .ite_obs_out _ _ _ _ _ _ _
        (by sorry) -- hpM: negated pn condition preserved after substChoreo
        q hpq
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M1 PM1 hM1)
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M2 PM2 hM2)
        (MergeProc_substProc PM1 PM2 merged Δ.length v' hMerge)
  | .select_sender _ q l M PM hpq hM =>
      .select_sender _ q l _ _ hpq
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M PM hM)
  | .select_receiver _ q l M PM hpq hM =>
      .select_receiver _ q l _ _ hpq
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M PM hM)
  | .select_obs _ q r l M PM hpq hpr hM =>
      .select_obs _ q r l _ _ hpq hpr
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M PM hM)
  | .handle_in _ M h PM nh hps hM hh => by
      have hps' : p ∈ (Choreo.substCHandler Δ.length V h).eff.params := by cases h; exact hps
      exact .handle_in _ _ _ _ _
        hps'
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M PM hM)
        (proj_handler_in_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ h nh hh)
  | .handle_handler _ M h PM fixProc hps hpn hM hh => by
      have hps' : p ∉ (Choreo.substCHandler Δ.length V h).eff.params := by cases h; exact hps
      exact .handle_handler _ _ _ _ _
        hps'
        (by sorry) -- hpn: p ∈ pnCHandler (Δ ++ Γ) (substCHandler ...) preserved
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ M PM hM)
        (proj_handler_out_subst_gen F D hWFF hWFD Γ T V p v' hPV Δ h fixProc hh)
  | .handle_bot _ M h hps hpn => by
      have hps' : p ∉ (Choreo.substCHandler Δ.length V h).eff.params := by cases h; exact hps
      exact .handle_bot _ _ _
        hps'
        (by sorry) -- hpn: p ∉ pnCHandler (Δ ++ Γ) (substCHandler ...) preserved
  | .call_in _ f ps i h =>
      -- substChoreo does not change call terms
      by simp only [Choreo.substChoreo, Network.substProc]; exact .call_in _ f ps i h
  | .call_bot _ f ps h =>
      by simp only [Choreo.substChoreo, Network.substProc]; exact .call_bot _ f ps h

private theorem proj_handler_in_subst_gen
    (F  : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (v' : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v')
    (Δ : List Choreo.Ty) (h : Choreo.CHandler) (nh : Network.Handler)
    (hh : ProjHandlerInScope F D hWFF hWFD p (Δ ++ T :: Γ) h nh) :
    ProjHandlerInScope F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.substCHandler Δ.length V h) (Network.substHandler Δ.length v' nh) :=
  match hh with
  -- Pattern: _ = Γ, eff, tx = effVarTy, tk = contVarTy, body_eff = retVarTy (Ty!),
  --          tr = effBody (Choreo!), body_ret = retBody (Choreo!)
  | .mk _ eff tx tk body_eff tr body_ret eff' bodyEff bodyRet hEff' hEffBody hRetBody => by
      simp only [Choreo.substCHandler, Network.substHandler]
      exact .mk _ eff tx tk _ _ _ eff' _ _
        hEff'
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV (tk :: tx :: Δ) tr bodyEff hEffBody)
        (proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV (body_eff :: Δ) body_ret bodyRet hRetBody)

private theorem proj_handler_out_subst_gen
    (F  : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (v' : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v')
    (Δ : List Choreo.Ty) (h : Choreo.CHandler) (fixProc : Network.Val)
    (hh : ProjHandlerOutOfScope F D hWFF hWFD p (Δ ++ T :: Γ) h fixProc) :
    ProjHandlerOutOfScope F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.substCHandler Δ.length V h)
      -- The fix/app/lam wrapper is constant (no free vars); only the merged body changes.
      -- After substitution, bodyEff and bodyRet are substituted at depth |Δ|+2 and |Δ|+1;
      -- the shifts shiftProc 2 1 and shiftProc 0 1 (shiftProc 1 1 ·) commute with subst
      -- by lem_subst_shift_comm (with appropriate n and d values).
      (Network.substVal Δ.length v' fixProc) := by
    sorry -- hard: requires shift-subst commutation for the two bodyEff/bodyRet shifts inside MergeProc

end

theorem lem_proj_subst
    (F  : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (M : Choreo.Choreo)
    (p : PName)
    (v'  : Network.Val)  (hPV : ProjVal F D hWFF hWFD p Γ V v')
    (PM  : Network.Proc) (hPM : ProjChoreo F D hWFF hWFD p (T :: Γ) M PM) :
    ProjChoreo F D hWFF hWFD p Γ (Choreo.substChoreo 0 V M) (Network.substProc 0 v' PM) :=
  proj_choreo_subst_gen F D hWFF hWFD Γ T V p v' hPV [] M PM hPM

-- ─── §5.2 Lemma 4: Modularity ────────────────────────────────────────────────

-- Context: a choreography with a single hole in place of some subexpression.

mutual
inductive Context: Type where
  | nil  : Context
  | sel  : PName → PName → BrLabel → Context → Context -- select p, q l (·)
  | appL : Context → Choreo.Choreo → Context -- (·) M
  | appR : Choreo.Choreo → Context → Context -- M (·)
  | ite  : PName → Context → Choreo.Choreo → Choreo.Choreo → Context -- if_q (·) then M1 else M2
  | iteL : PName → Choreo.Choreo → Context → Choreo.Choreo → Context -- if_q M then (·) else M2
  | iteR : PName → Choreo.Choreo → Choreo.Choreo → Context → Context -- if_q M then M1 else (·)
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
  | .ite q ctx M1 M2, M => .ite q (ctx.fill M) M1 M2
  | .iteL q M0 ctx M2, M => .ite q M0 (ctx.fill M) M2
  | .iteR q M0 M1 ctx, M => .ite q M0 M1 (ctx.fill M)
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
  | .ite q ctx M1 M2 => {q} ∪ ctx.pn Γ ∪ pnChoreo Γ M1 ∪ pnChoreo Γ M2
  | .iteL q M0 ctx M2 => {q} ∪ pnChoreo Γ M0 ∪ ctx.pn Γ ∪ pnChoreo Γ M2
  | .iteR q M0 M1 ctx => {q} ∪ pnChoreo Γ M0 ∪ pnChoreo Γ M1 ∪ ctx.pn Γ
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
  | .ite _ ctx _ _ => ctx.binders
  | .iteL _ _ ctx _ => ctx.binders
  | .iteR _ _ _ ctx => ctx.binders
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
  | ite q ctx M1 M2 =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | iteL q M0 ctx M2 =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | iteR q M0 M1 ctx =>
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
  | ite q ctx M1b M2b =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, hMt1, _⟩ :=
      Choreo.lem_inv_ite F D Θ1 Γ q (ctx.fill M1) M1b M2b t1 ē1 hM1
    obtain ⟨_, _, hMt2, _⟩ :=
      Choreo.lem_inv_ite F D Θ2 Γ q (ctx.fill M2) M1b M2b t2 ē2 hM2
    exact Choreo.lem_pnTy_inner_unique F D hWFF hWFD Θ1 Θ2 Γ M1b t1 t2 ē1 ē2 hMt1 hMt2
  | iteL q M_cond ctx M2b =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, hMb1, _⟩ :=
      Choreo.lem_inv_ite F D Θ1 Γ q M_cond (ctx.fill M1) M2b t1 ē1 hM1
    obtain ⟨_, _, hMb2, _⟩ :=
      Choreo.lem_inv_ite F D Θ2 Γ q M_cond (ctx.fill M2) M2b t2 ē2 hM2
    exact lem_ctx_pnTy_inner F D hWFF hWFD Γ ctx M1 M2 p
      hpM1 hpM2 Θ1 Θ2 t1 t2 ē1 ē2 hMb1 hMb2 hp
  | iteR q M_cond M1b ctx =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, _, hMb1⟩ :=
      Choreo.lem_inv_ite F D Θ1 Γ q M_cond M1b (ctx.fill M1) t1 ē1 hM1
    obtain ⟨_, _, _, hMb2⟩ :=
      Choreo.lem_inv_ite F D Θ2 Γ q M_cond M1b (ctx.fill M2) t2 ē2 hM2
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
  | ite q_ite C' m1 m2 =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
     | ite_owner Γ _ m1 m2 PM PM1 PM2 hM hM1 hM2 =>
       cases hP2 with
       | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
         rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
         rw [ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2']
       | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hM' hM1' hM2' hMerge =>
         exact absurd rfl hpq
       | ite_obs_out Γ _ _ _ PM1' PM2' merged hpM' q hpq hM1' hM2' hMerge =>
         exact absurd rfl hpq
     | ite_obs_in Γ _ m1 m2 PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
        cases hP2 with
        | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
          exact absurd rfl hpq
        | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
          rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
          rw [ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
          simp [MergeProc.inj_eq hMerge hMerge']
        | ite_obs_out Γ _ M1 M2 PM1 PM2 merged' hpM q' hpq' hM1 hM2 hMerge' =>
          rw [context_fill_pn] at hp hpM
          simp [h1] at hp
          simp [h2] at hpM
          contradiction
      | ite_obs_out Γ _ m1 m2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
        cases hP2 with
        | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
          exact absurd rfl hpq
        | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hpM' q' hpq' hM' hM1' hM2' hMerge' =>
          rw [context_fill_pn] at hpM' hpM
          simp [h1] at hpM
          simp [h2] at hpM'
          contradiction
        | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' =>
          rw [ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
          simp [MergeProc.inj_eq hMerge hMerge']
  | iteL q_ite M1' C' M2' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | ite_owner Γ _ M1' M2' PM PM1 PM2 hM hM1 hM2 =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM1 hM1']
        rw [ProjChoreo.inj_eq hM hM', ProjChoreo.inj_eq hM2 hM2']
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hM' hM1' hM2' hMerge =>
        exact absurd rfl hpq
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged hpM' q hpq hM1' hM2' hMerge =>
        exact absurd rfl hpq
    | ite_obs_in Γ _ M1' M2' PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
        rw [ProjChoreo.inj_eq hM hM']
        simp [MergeProc.inj_eq hMerge hMerge']
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' => contradiction
    | ite_obs_out Γ _ M1' M2' PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' => contradiction
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
        simp [MergeProc.inj_eq hMerge hMerge']
  | iteR q_ite M1' M2' C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | ite_owner Γ _ M1' M2' PM PM1 PM2 hM hM1 hM2 =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM2 hM2']
        rw [ProjChoreo.inj_eq hM hM', ProjChoreo.inj_eq hM1 hM1']
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hM' hM1' hM2' hMerge =>
        exact absurd rfl hpq
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged hpM' q hpq hM1' hM2' hMerge =>
        exact absurd rfl hpq
    | ite_obs_in Γ _ M1' M2' PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM2 hM2', ProjChoreo.inj_eq hM1 hM1'] at hMerge
        rw [MergeProc.inj_eq hMerge hMerge']
        rw [ProjChoreo.inj_eq hM hM']
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' => contradiction
    | ite_obs_out Γ _ M1' M2' PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' => contradiction
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' =>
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
          -- outer vars P1, P2 survive; hM2 : ... (shiftProc 0 1 P1), hM2' : ... (shiftProc 0 1 P2)
          -- inj_eq gives shiftProc 0 1 P1 = shiftProc 0 1 P2; recover P1 = P2 via subst_shift_cancel
          have heq := ProjChoreo.inj_eq hM2 hM2'
          have hh := Network.lem_subst_shift_cancel 0 Network.Val.bot P1
          rw [heq] at hh
          exact hh.symm.trans (Network.lem_subst_shift_cancel 0 Network.Val.bot P2)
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
          -- outer vars P1, P2 survive; hM2 : ... (shiftProc 0 1 P1), hM2' : ... (shiftProc 0 1 P2)
          -- modularity gives shiftProc 0 1 P1 = shiftProc 0 1 P2; recover P1 = P2
          have heq := lem_proj_modularity F D hWFF hWFD (T :: Γ) C' M1 M2 p h1 h2 hM2 hM2'
          have hh := Network.lem_subst_shift_cancel 0 Network.Val.bot P1
          rw [heq] at hh
          exact hh.symm.trans (Network.lem_subst_shift_cancel 0 Network.Val.bot P2)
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
      | handle_bot Γ _ _ hps' hpn' =>
        simp [context_fill_pn] at hpn hpn'
        simp [hpn', h1] at hpn
      | _ => contradiction
     | handle_bot Γ _ h hps hpn =>
      cases hP2 with
      | handle_bot Γ _ _ hps' hpn' => rfl
      | handle_handler Γ _ _ PM' hdlCtx' hps' hpn' hM' hh' =>
        simp [context_fill_pn] at hpn hpn'
        simp [hpn, h2] at hpn'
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
      | handle_bot Γ _ _ hps' hpn' =>
        cases hdlCtx with
        | _ =>
          simp [HdlContext.binders] at h1 h2
          simp [HdlContext.fill, pnCHandler, context_fill_pn] at hpn hpn'
          simp [h1] at hpn
          simp [h2] at hpn'
          rw [←not_or, ←not_or, ←not_or, ←not_or, ←not_or, ←not_or] at hpn'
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
      | handle_bot Γ _ _ hps' hpn' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn] at hpn'
          contradiction
    | handle_bot Γ M' h hps hpn =>
      cases hP2 with
      | handle_handler Γ _ _ PM' _ hps' hpn' hM' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn, h1, h2] at hpn hpn'
          rw [←not_or, ←not_or, ←not_or, ←not_or, ←not_or, ←not_or] at hpn
          contradiction
      | handle_in Γ _ _ PM' nh' hps' hM' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn] at hpn
          contradiction
      | handle_bot Γ _ _ hps' hp'n => rfl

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
    ProjChoreo F D hWFF hWFD r (a.binders ++ Γ) M (Network.shiftProc 0 a.binderCount PM) := by
  cases a with
  | letA t M' =>
    simp [AnsCtx.fill] at hProj
    simp [AnsCtx.pn] at hpn
    simp [AnsCtx.binders, AnsCtx.binderCount]
    cases hProj with
    | letIn_in => rw [←not_or] at hpn; contradiction
    | letIn_obs _ _ _ _ _ _ h2 => exact h2
  | selA p q l =>
    simp [AnsCtx.fill] at hProj
    simp [AnsCtx.pn] at hpn
    simp [AnsCtx.binders, AnsCtx.binderCount, Network.shiftProc_zero]
    cases hProj with
    | select_sender => absurd hpn.1; rfl
    | select_receiver => absurd hpn.2; rfl
    | select_obs _ _ _ _ _ _ _ _ hPM => exact hPM

theorem lem_proj_ansCtx_in
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx) (hpn : r ∈ a.pn Γ)
    (hProj: ProjChoreo F D hWFF hWFD r Γ (a.fill M) PaM)
    (hMProj: ProjChoreo F D hWFF hWFD r (a.binders ++ Γ) M PM) :
    ∃ (B : DegenerateFrame),
      ProjChoreo F D hWFF hWFD r Γ (a.fill M) (B.fill PM) := by
  cases a with
  | letA t M' =>
    simp [AnsCtx.pn] at hpn
    simp [AnsCtx.binders] at hMProj
    cases hProj with
    | letIn_in _ _ _ _ PM1 PM2 _ hM'Proj hM2Proj =>
      exists DegenerateFrame.lamapp (projTy t r) PM1
      simp [AnsCtx.fill, DegenerateFrame.fill]
      exact ProjChoreo.letIn_in _ _ _ _ _ _ hpn hM'Proj hMProj
    | letIn_obs => contradiction
  | selA p q l =>
    simp [AnsCtx.pn] at hpn
    simp [AnsCtx.binders] at hMProj
    cases hProj with
    | select_sender _ _ _ _ _ hrq _ =>
      exists DegenerateFrame.select q l
      simp [AnsCtx.fill, DegenerateFrame.fill]
      exact ProjChoreo.select_sender _ _ _ _ _ hrq hMProj
    | select_receiver _ _ _ _ _ hrq _ =>
      exists DegenerateFrame.offer p l
      simp [AnsCtx.fill, DegenerateFrame.fill]
      exact ProjChoreo.select_receiver _ _ _ _ _ hrq hMProj
    | select_obs _ _ _ _ _ _ hpq hrq hPM => absurd hpn; rw [not_or]; exact ⟨hpq, hrq⟩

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

-- ─── Helper: pnEffRow membership ──────────────────────────────────────────────

-- Generalized foldl-union membership.
private lemma mem_foldl_union_effect {p : PName} {ē : List Effect} {acc : Finset PName} :
    p ∈ ē.foldl (fun a e => a ∪ e.params.toFinset) acc ↔ p ∈ acc ∨ ∃ e ∈ ē, p ∈ e.params := by
  induction ē generalizing acc with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_toFinset, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨e', he', hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl rfl, h⟩
      · exact Or.inr ⟨e', Or.inr he', hp⟩
    · rintro (h | ⟨e', rfl | he', hp⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨e', he', hp⟩

private lemma mem_pnEffRow_iff {p : PName} {ē : List Effect} :
    p ∈ Choreo.pnEffRow ē ↔ ∃ e ∈ ē, p ∈ e.params := by
  simp only [Choreo.pnEffRow, Choreo.pnEff]
  rw [mem_foldl_union_effect]
  simp

-- ─── Helper: projTy returns .bot when p is not in pnTy ───────────────────────

private lemma projTy_bot_of_not_mem : ∀ {t : Choreo.Ty} {p : PName},
    p ∉ Choreo.pnTy t → projTy t p = .bot := by
  intro t
  induction t with
  | baseat α q =>
    intro p h
    simp only [Choreo.pnTy, Finset.mem_singleton] at h
    simp [projTy, beq_iff_eq, h]
  | arrow t1 ps ē t2 ih1 ih2 =>
    intro p h
    simp only [Choreo.pnTy] at h
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, List.mem_toFinset] at h
    simp only [not_or] at h
    obtain ⟨⟨⟨hps, ht1⟩, ht2⟩, hē⟩ := h
    have hany : ē.any (fun e => p ∈ e.params) = false := by
      rw [List.any_eq_false]
      intro e he
      simp only [decide_eq_true_eq]
      exact fun hp => hē (mem_pnEffRow_iff.mpr ⟨e, he, hp⟩)
    have hcond : ¬(p ∈ ps ∨ p ∈ Choreo.pnTy t1 ∨ p ∈ Choreo.pnTy t2 ∨
                   ē.any (fun e => p ∈ e.params) = true) := by
      simp only [not_or]
      exact ⟨hps, ht1, ht2, by rw [hany]; exact Bool.false_ne_true⟩
    unfold projTy
    rw [if_neg hcond]

-- projEffRow (foldl-based) equals filterMap, making membership/append proofs easier.
private lemma projEffRow_eq_filterMap {ē : List Effect} {r : PName} :
    projEffRow ē r = ē.filterMap (projEffect · r) := by
  simp only [projEffRow]
  suffices ∀ acc,
      ē.foldl (fun a e => match projEffect e r with | some e' => a ++ [e'] | none => a) acc
      = acc ++ ē.filterMap (projEffect · r) by simpa using this []
  induction ē with
  | nil => simp
  | cons e es ih =>
    intro acc; simp only [List.foldl_cons, List.filterMap_cons]
    cases projEffect e r with
    | none   => simp [ih]
    | some e' => simp [ih, List.append_assoc]

-- Network.EvalCtx.boundHandlers distributes over ++ (it's really a filterMap).
private lemma Network.EvalCtx.boundHandlers_append (l1 : Network.EvalCtx) (f : Network.Frame) :
    (l1 ++ [f]).boundHandlers = l1.boundHandlers ++ f.boundHandler := by
  induction l1 with
  | nil => cases f <;> simp [Network.EvalCtx.boundHandlers, Network.Frame.boundHandler]
  | cons hd tl ih => cases hd <;> simp [Network.EvalCtx.boundHandlers, ih]

-- shiftProc distributes over Network.Frame.fill, carrying the frame itself along
-- (shiftFrame). Provable directly by cases on the frame shape.
private lemma Network.shiftProc_frame_fill (c d : Nat) (nf : Network.Frame) (P : Network.Proc) :
    Network.shiftProc c d (nf.fill P) = (Network.shiftFrame c d nf).fill (Network.shiftProc c d P) := by
  cases nf <;> simp [Network.Frame.fill, Network.shiftProc, Network.shiftFrame]

-- shiftFrame doesn't touch the Effect payload of a `.handle` frame, so it
-- preserves our private boundHandler projection.
private lemma Network.Frame.boundHandler_shiftFrame (c d : Nat) (f : Network.Frame) :
    (Network.shiftFrame c d f).boundHandler = f.boundHandler := by
  cases f with
  | handle h =>
    cases h with
    | mk eff tx tk be tr br =>
      simp [Network.shiftFrame, Network.shiftHandler, Network.Frame.boundHandler, Network.Handler.eff]
  | _ => simp [Network.shiftFrame, Network.Frame.boundHandler]

theorem lem_proj_frame
    (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c)
    (F_n : List Network.EffSig) (D_n : List Network.ProcDef)
    (Γ : List Choreo.Ty) (f : Choreo.Frame) (r : PName)
    (hProj: ProjChoreo F D_c hWFF hWFD r Γ (f.fill M) nfM) :
    ∃ (nf : Network.Frame),
      nf.boundHandler = projEffRow (f.boundHandler) r ∧
      ∀ (N : Choreo.Choreo) (nfN : Network.Proc) Θ' t ē,
        (hTypedN : Choreo.TypedC F D_c Θ' Γ N t ē) →
        (hfNProj : ProjChoreo F D_c hWFF hWFD r Γ (f.fill N) nfN) →
        (∃ nN, ProjChoreo F D_c hWFF hWFD r Γ N nN ∧
          ((r ∈ pnChoreo Γ N) → nfN = (nf.fill nN)) ∧
          ((r ∉ pnChoreo Γ N) → ProcSilentSteps F_n D_n (nf.fill nN) nfN))
        := by
  cases f with
  | appL M' =>
    simp [Frame.fill] at hProj
    cases hProj with
    | app_in _ _ _ P1 P2 hr h1 h2 =>
      exists .appL P2
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      simp [Choreo.Frame.fill] at hfNProj
      cases hfNProj with
      | app_in _ _ _ P1' P2' hr' h1' h2' =>
        rw [ProjChoreo.inj_eq h2 h2']
        refine ⟨P1', h1', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.refl _
      | app_bot _ _ _ P1' P2' hr' h1' h2' =>
        rw [ProjChoreo.inj_eq h2 h2']
        rw [not_or] at hr'
        rw [(lem_proj_bot h2').mpr hr'.2]
        obtain ⟨rfl⟩ := (lem_proj_bot h1').mpr hr'.1
        refine ⟨_, h1', ?_, ?_⟩
        · intro hIn
          absurd hIn; exact hr'.1
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.step (Network.ProcStep.ofRed Network.ProcRed.pBot) (ProcSilentSteps.refl _)
    | app_bot _ _ _ P1 P2 hr h1 h2 =>
      exists .appL (Network.Proc.val Network.Val.bot)
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      rw [not_or] at hr
      obtain ⟨rfl⟩ := (lem_proj_bot h1).mpr hr.1
      obtain ⟨rfl⟩ := (lem_proj_bot h2).mpr hr.2
      cases hfNProj with
      | app_in _ _ _ P1' P2' hr' h1' h2' =>
        simp [hr.2] at hr'
        obtain ⟨rfl⟩ := (lem_proj_bot h2').mpr hr.2
        refine ⟨_, h1', ?_, ?_⟩
        · intro hIn; simp [Network.Frame.fill]
        · intro hNotIn; contradiction
      | app_bot _ _ _ P1' P2' hr' h1' h2' =>
        rw [not_or] at hr'
        obtain ⟨rfl⟩ := (lem_proj_bot h1').mpr hr'.1
        obtain ⟨rfl⟩ := (lem_proj_bot h2').mpr hr'.2
        refine ⟨_, h1', ?_, ?_⟩
        · intro hIn; absurd hIn; exact hr'.1
        · intro hNotIn; exact ProcSilentSteps.step (Network.ProcStep.ofRed Network.ProcRed.pBot) (ProcSilentSteps.refl _)
  | appR V =>
    simp [Frame.fill] at hProj
    cases hProj with
    | app_in _ _ _ PV PM hr hVProj hMProj =>
      cases hVProj with
      | val _ _ vP hVProj =>
        exists .appR vP
        simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
        intros N nfN Θ' t ē hTypedN hfNProj
        simp [Choreo.Frame.fill] at hfNProj
        cases hfNProj with
        | app_in _ _ _ PV' PM' hr' hVProj' hMProj' =>
          cases hVProj' with
          | val _ _ vP' hVProj' =>
            rw [ProjVal.inj_eq hVProj hVProj']
            refine ⟨PM', hMProj', ?_, ?_⟩
            · intro hIn
              simp [Network.Frame.fill]
            · intro hNotIn
              simp [Network.Frame.fill]
              exact ProcSilentSteps.refl _
        | app_bot _ _ _ PV' PM' hr' hVProj' hMProj' =>
          cases hVProj' with
          | val _ _ vP' hVProj' =>
            rw [ProjVal.inj_eq hVProj hVProj']
            rw [not_or] at hr'
            obtain ⟨rfl⟩ := (lem_proj_bot_val hVProj').mpr hr'.1
            refine ⟨_, hMProj', ?_, ?_⟩
            · intro hIn
              absurd hIn; exact hr'.2
            · intro hNotIn
              simp [Network.Frame.fill]
              rw [(lem_proj_bot hMProj').mpr hr'.2]
              exact ProcSilentSteps.step (Network.ProcStep.ofRed Network.ProcRed.pBot) (ProcSilentSteps.refl _)
    | app_bot _ _ _ PV PM hr hVProj hMProj =>
      cases hVProj with
      | val _ _ vP hVProj =>
        exists .appR vP
        simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
        intros N nfN Θ' t ē hTypedN hfNProj
        simp [not_or, pnChoreo] at hr
        obtain ⟨rfl⟩ := (lem_proj_bot_val hVProj).mpr hr.1
        obtain ⟨rfl⟩ := (lem_proj_bot hMProj).mpr hr.2
        cases hfNProj with
        | app_in _ _ _ PV' PM' hr' hVProj' hMProj' =>
          cases hVProj' with
          | val _ _ vP' hVProj' =>
            rw [ProjVal.inj_eq hVProj hVProj']
            refine ⟨PM', hMProj', ?_, ?_⟩
            · intro hIn; simp [Network.Frame.fill]
            · intro hNotIn; simp [Network.Frame.fill]; exact ProcSilentSteps.refl _
        | app_bot _ _ _ PV' PM' hr' hVProj' hMProj' =>
          cases hVProj' with
          | val _ _ vP' hVProj' =>
            rw [ProjVal.inj_eq hVProj hVProj']
            rw [not_or] at hr'
            obtain ⟨rfl⟩ := (lem_proj_bot_val hVProj').mpr hr'.1
            obtain ⟨rfl⟩ := (lem_proj_bot hMProj').mpr hr'.2
            refine ⟨_, hMProj', ?_, ?_⟩
            · intro hIn; absurd hIn; exact hr'.2
            · intro hNotIn; simp [Network.Frame.fill]
              exact ProcSilentSteps.step (Network.ProcStep.ofRed Network.ProcRed.pBot) (ProcSilentSteps.refl _)
  | ite p M1 M2 =>
    simp [Frame.fill] at hProj
    cases hProj with
    | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
      exists .ite PM1 PM2
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | ite_owner _ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM1 hM1'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        refine ⟨PM', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.refl _
      | _ => contradiction
    | ite_obs_in _ _ _ _ PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
      exists .appR (Network.Val.lam Network.Ty.bot (Network.shiftProc 0 1 merged))
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | ite_obs_in _ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM1 hM1'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        obtain ⟨rfl⟩ := MergeProc.inj_eq hMerge hMerge'
        refine ⟨PM', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.refl _
      | ite_owner _ _ _ _ PM' PM1' PM2' hM' hM1' hM2' => contradiction
      | ite_obs_out _ _ _ _ PM1' PM2' merged' hpM' _ hrp hM1' hM2' hMerge' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM1 hM1'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        obtain ⟨rfl⟩ := MergeProc.inj_eq hMerge hMerge'
        refine ⟨Network.Proc.val Network.Val.bot, lem_proj_bot_typed hTypedN hWFF hWFD hpM', ?_, ?_⟩
        · intro hIn; contradiction
        · intro hNotIn
          simp [Network.Frame.fill]
          have hRed := @Network.ProcRed.pApp F_n D_n Network.Ty.bot (Network.shiftProc 0 1 merged) Network.Val.bot
          rw [Network.lem_subst_shift_cancel] at hRed
          exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
    | ite_obs_out _ _ _ _ PM1 PM2 _ hpM _ hrp hM1 hM2 hMerge =>
      exists .appR (Network.Val.lam Network.Ty.bot (Network.shiftProc 0 1 nfM))
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | ite_owner _ _ _ _ PM' PM1' PM2' hM' hM1' hM2' => contradiction
      | ite_obs_in _ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM1 hM1'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        obtain ⟨rfl⟩ := MergeProc.inj_eq hMerge hMerge'
        refine ⟨PM', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn; contradiction
      | ite_obs_out _ _ _ _ PM1' PM2' merged' hpM' _ hrp hM1' hM2' hMerge' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM1 hM1'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        obtain ⟨rfl⟩ := MergeProc.inj_eq hMerge hMerge'
        refine ⟨Network.Proc.val Network.Val.bot, lem_proj_bot_typed hTypedN hWFF hWFD hpM', ?_, ?_⟩
        · intro hIn; contradiction
        · intro hNotIn
          simp [Network.Frame.fill]
          have hRed := @Network.ProcRed.pApp F_n D_n Network.Ty.bot (Network.shiftProc 0 1 nfM) Network.Val.bot
          rw [Network.lem_subst_shift_cancel] at hRed
          exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
  | letL T M' =>
    simp [Frame.fill] at hProj
    cases hProj with
    | letIn_in _ _ _ _ PM1 PM2 hp hM hM2 =>
      exists .appR (Network.Val.lam (projTy T r) PM2)
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | letIn_in _ _ _ _ PM1' PM2' hp' hM' hM2' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        refine ⟨PM1', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.refl _
      | letIn_obs _ _ _ _ P2' hp' hM2' =>
        rw [not_or] at hp'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        refine ⟨_, lem_proj_bot_typed hTypedN hWFF hWFD hp'.2, ?_, ?_⟩
        · intro hIn; absurd hIn; exact hp'.2
        · intro hNotIn
          simp [Network.Frame.fill]
          have hRed := @Network.ProcRed.pApp F_n D_n (projTy T r) (Network.shiftProc 0 1 nfN) Network.Val.bot
          rw [Network.lem_subst_shift_cancel] at hRed
          exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
    | letIn_obs _ _ _ _ P2 hp hM2 =>
      exists .appR (Network.Val.lam (projTy T r) (Network.shiftProc 0 1 nfM))
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | letIn_in _ _ _ _ PM1' PM2' hp' hM' hM2' =>
        rw [not_or] at hp
        simp [hp] at hp'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        refine ⟨PM1', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn; contradiction
      | letIn_obs _ _ _ _ P2' hp' hM2' =>
        rw [not_or] at hp hp'
        rw [ProjChoreo.inj_eq hM2 hM2']
        refine ⟨_, lem_proj_bot_typed hTypedN hWFF hWFD hp'.2, ?_, ?_⟩
        · intro hIn; absurd hIn; exact hp'.2
        · intro hNotIn
          simp [Network.Frame.fill]
          have hRed := @Network.ProcRed.pApp F_n D_n (projTy T r) (Network.shiftProc 0 1 nfN) Network.Val.bot
          rw [Network.lem_subst_shift_cancel] at hRed
          exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
  | handle h =>
    simp [Frame.fill] at hProj
    cases hProj with
    | handle_in _ _ _ PM nh hps hM hh =>
      exists .handle nh
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
      have hEff' : [nh.eff] = projEffRow [h.eff] r := by
        cases hh with
        | mk Γ eff tx tk tr effBody retBody neff PeffBody PretBody merged hEffBody hRetBody =>
          simp [Choreo.CHandler.eff, Network.Handler.eff] at *
          simp [projEffRow, merged]
      simp [hEff']
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | handle_in _ _ _ PM' nh' hps' hM' hh' =>
        obtain ⟨rfl⟩ := ProjHandlerInScope.inj_eq hh hh'
        refine ⟨PM', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.refl _
      | handle_handler _ _ _ PM' fixProc hps' hpn' hM' hh' => contradiction
      | handle_bot _ _ _ hps' hpn' => contradiction
    | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
      exists .appR fixProc
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
      have hEff : projEffRow [h.eff] r = [] := by
        have hfind : h.eff.params.findIdx? (· == r) = none :=
          List.findIdx?_eq_none_iff.mpr (fun x hx => by
            simp only [beq_eq_false_iff_ne]
            rintro rfl
            exact hps hx)
        simp [projEffRow, projEffect, hfind]
      simp [hEff]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | handle_in _ _ _ PM' nh' hps' hM' hh' => contradiction
      | handle_handler _ _ _ PM' fixProc' hps' hpn' hM' hh' =>
        obtain ⟨rfl⟩ := ProjHandlerOutOfScope.inj_eq hh hh'
        refine ⟨PM', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.refl _
      | handle_bot _ _ _ hps' hpn' =>
        simp at hpn'
        simp [hpn'] at hpn
        refine ⟨_, lem_proj_bot_typed hTypedN hWFF hWFD hpn'.1, ?_, ?_⟩
        · intro hIn; absurd hIn; exact hpn'.1
        · intro hNotIn
          simp [Network.Frame.fill]
          cases hh with
          | mk Γ eff tx tk tr effBody retBody PeffBody PretBody merged hEffBody hRetBody hMerge =>
            simp [Choreo.CHandler.eff] at *
            simp [pnCHandler] at hpn'
            obtain ⟨rfl⟩ := (lem_proj_bot hEffBody).mpr hpn'.2.2.2.2.1
            obtain ⟨rfl⟩ := (lem_proj_bot hRetBody).mpr hpn'.2.2.2.2.2.2
            simp [Network.shiftProc, Network.shiftVal] at hMerge
            cases hMerge with
            | merge_bot =>
              have hRed1 := @Network.ProcRed.pFix F_n D_n (projTy tr r)  ((Proc.val (Network.Val.lam (projTy tk r) (Proc.val Network.Val.bot))).app
                (Proc.val
                  (Network.Val.lam (projTy tx r) ((Proc.val (Network.Val.var 2)).app (Proc.val Network.Val.bot)))))
                Network.Val.bot
              simp [Network.substProc, Network.substVal] at hRed1
              have hRed2 := @Network.ProcRed.pApp F_n D_n (projTy tk r) (Network.Proc.val (Network.Val.bot))
              simp [Network.substProc, Network.substVal] at hRed2
              exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed1) (ProcSilentSteps.step (Network.ProcStep.ofRed (hRed2 _)) (ProcSilentSteps.refl _))
    | handle_bot _ _ _ hps hpn =>
      exists .appR (Network.Val.fix (Network.Ty.bot)
        ((Proc.val (Network.Val.lam Network.Ty.bot (Network.Proc.val (Network.Val.bot)))).app
      (Proc.val (Network.Val.lam Network.Ty.bot ((Proc.val (Network.Val.var 2)).app (Proc.val Network.Val.bot))))))
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
      have hEff : projEffRow [h.eff] r = [] := by
        have hfind : h.eff.params.findIdx? (· == r) = none :=
          List.findIdx?_eq_none_iff.mpr (fun x hx => by
            simp only [beq_eq_false_iff_ne]
            rintro rfl
            exact hps hx)
        simp [projEffRow, projEffect, hfind]
      simp [hEff]
      simp at hpn
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | handle_in _ _ _ PM' nh' hps' hM' hh' => contradiction
      | handle_handler _ _ _ PM' fixProc' hps' hpn' hM' hh' =>
        simp [hpn] at hpn'
        refine ⟨_, hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
          cases hh' with
          | mk Γ eff tx tk tr effBody retBody PeffBody PretBody merged hEffBody hRetBody hMerge =>
            simp [Choreo.CHandler.eff] at *
            simp [pnCHandler] at hpn
            obtain ⟨rfl⟩ := (lem_proj_bot hEffBody).mpr hpn.2.2.2.2.1
            obtain ⟨rfl⟩ := (lem_proj_bot hRetBody).mpr hpn.2.2.2.2.2.2
            simp [Network.shiftProc, Network.shiftVal] at hMerge
            cases hMerge with
            | merge_bot =>
              exact ⟨projTy_bot_of_not_mem hpn.2.2.2.2.2.1, ⟨projTy_bot_of_not_mem hpn.2.2.2.1, rfl⟩, projTy_bot_of_not_mem hpn.2.2.1⟩
        · intro hNotIn; contradiction
      | handle_bot _ _ _ hps' hpn' =>
        simp at hpn'
        refine ⟨_, lem_proj_bot_typed hTypedN hWFF hWFD hpn'.1, ?_, ?_⟩
        · intro hIn; absurd hIn; exact hpn'.1
        · intro hNotIn
          simp [Network.Frame.fill]
          have hRed1 := @Network.ProcRed.pFix F_n D_n Network.Ty.bot
            ((Proc.val (Network.Val.lam Network.Ty.bot (Proc.val Network.Val.bot))).app
            (Proc.val
              (Network.Val.lam Network.Ty.bot ((Proc.val (Network.Val.var 2)).app (Proc.val Network.Val.bot)))))
            Network.Val.bot
          simp [Network.substProc, Network.substVal] at hRed1
          have hRed2 := @Network.ProcRed.pApp F_n D_n Network.Ty.bot (Network.Proc.val (Network.Val.bot))
          simp [Network.substProc, Network.substVal] at hRed2
          exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed1) (ProcSilentSteps.step (Network.ProcStep.ofRed (hRed2 _)) (ProcSilentSteps.refl _))

-- Choreo.EvalCtx.boundVariables, unfolded generically for an `.ans` layer
-- (the raw def pattern-matches on whether `a` is `.letA`/`.selA`).
private lemma EvalCtx.boundVariables_ans (a : Choreo.AnsCtx) (rest : Choreo.EvalCtx) :
    (Choreo.EvalCtx.ans a rest).boundVariables = rest.boundVariables ++ a.binders := by
  cases a <;> simp [Choreo.EvalCtx.boundVariables, Choreo.AnsCtx.binders]

-- Choreo.EvalCtx.depth, unfolded generically for an `.ans` layer (mirrors
-- boundVariables_ans; `a.binderCount` is exactly the depth this layer adds).
private lemma EvalCtx.depth_ans (a : Choreo.AnsCtx) (rest : Choreo.EvalCtx) :
    (Choreo.EvalCtx.ans a rest).depth = rest.depth + a.binderCount := by
  cases a <;> simp [Choreo.EvalCtx.depth, Choreo.AnsCtx.binderCount]

-- ─── §5.2 Lemma 7: Projection of evaluation contexts ────────────────────────

theorem lem_proj_evalCtx
    (F_n : List Network.EffSig) (D_n : List Network.ProcDef)
    (hTypedM : Choreo.TypedC F D_c Θ₀ Γ (ctx.fill M) T₀ ē₀)
    (hSteppable : Steppable r Γ ctx)
    (hProj: ProjChoreo F D_c hWFF hWFD r Γ (ctx.fill M) PM) :
    ∃ (netCtx : Network.EvalCtx),
      netCtx.boundHandlers = projEffRow ctx.boundHandlers r ∧
      ∀ (N : Choreo.Choreo) (PctxN : Network.Proc) Θ T ē,
        (hTypedN : Choreo.TypedC F D_c Θ Γ (ctx.fill N) T ē) →
        (hctxNProj : ProjChoreo F D_c hWFF hWFD r Γ (ctx.fill N) PctxN) →
        (∃ nfN, ProjChoreo F D_c hWFF hWFD r (ctx.boundVariables ++ Γ) N nfN ∧
          (r ∈ pnChoreo (ctx.boundVariables ++ Γ) N → (Network.shiftProc 0 ctx.depth PctxN) = netCtx.fill nfN) ∧
          (r ∉ pnChoreo (ctx.boundVariables ++ Γ) N → ProcSilentSteps F_n D_n (netCtx.fill nfN) (Network.shiftProc 0 ctx.depth PctxN))) := by
  induction ctx generalizing Γ PM Θ₀ T₀ ē₀ with
  | nil =>
    exists []
    simp [Network.EvalCtx.fill, EvalCtx.fill, Network.EvalCtx.boundHandlers, EvalCtx.boundHandlers,
          projEffRow, EvalCtx.boundVariables]
    simp [EvalCtx.fill] at hProj
    intros N PN Θ T ē hTypedN hNProj
    refine ⟨PN, hNProj, ?_, ?_⟩
    · intro hIn; simp [EvalCtx.depth, Network.shiftProc_zero]
    · intro hNotIn; simp [EvalCtx.depth, Network.shiftProc_zero]; exact ProcSilentSteps.refl _
  | frame f ctx' ih =>
    simp only [EvalCtx.fill, EvalCtx.boundVariables] at hProj hTypedM ⊢
    obtain ⟨nf, hbh, hf⟩ := lem_proj_frame F D_c hWFF hWFD F_n D_n Γ f r hProj
    obtain ⟨Θ', T', ē', _, hTypedM'⟩ :=
      Choreo.lem_effectsToContexts F D_c hWFF hWFD Θ₀ Γ
        (Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) (ctx'.fill M) T₀ ē₀
        (by simpa [Choreo.EvalCtx.fill] using hTypedM)
    simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedM'
    cases hSteppable with
    | frame _ _ _ hSteppable' =>
      obtain ⟨nN, hNProj, hEqIn, hStepsOut⟩ := hf (ctx'.fill M) PM Θ' T' ē' hTypedM' hProj
      obtain ⟨netCtx', hbh', hInner⟩ := ih hTypedM' hSteppable' hNProj
      refine ⟨netCtx' ++ [Network.shiftFrame 0 ctx'.depth nf], ?_, ?_⟩
      · rw [Network.EvalCtx.boundHandlers_append, hbh', Network.Frame.boundHandler_shiftFrame, hbh]
        cases f <;>
          simp [EvalCtx.boundHandlers, Choreo.Frame.boundHandler, projEffRow_eq_filterMap,
                List.filterMap_append]
      · intro N PctxN Θ T ē hTypedN hctxNProj
        obtain ⟨Θ'', T'', ē'', _, hTypedN'⟩ :=
          Choreo.lem_effectsToContexts F D_c hWFF hWFD Θ Γ
            (Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) (ctx'.fill N) T ē
            (by simpa [Choreo.EvalCtx.fill] using hTypedN)
        simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedN'
        obtain ⟨nN', hNProj', hEqIn', hStepsOut'⟩ :=
          hf (ctx'.fill N) PctxN Θ'' T'' ē'' hTypedN' hctxNProj
        obtain ⟨nfN, hnfNProj, hEqIn'', hStepsOut''⟩ :=
          hInner N nN' Θ'' T'' ē'' hTypedN' hNProj'
        refine ⟨nfN, hnfNProj, ?_, ?_⟩
        · intro hInN
          have hpnBig : r ∈ pnChoreo Γ (ctx'.fill N) := (Choreo.evalCtx_fill_pn Γ ctx' N).2.2 hInN
          have hfoldEq :
              (netCtx' ++ [Network.shiftFrame 0 ctx'.depth nf]).fill nfN
                = (Network.shiftFrame 0 ctx'.depth nf).fill (netCtx'.fill nfN) := by
            simp [Network.EvalCtx.fill, List.foldl_append]
          rw [hfoldEq, ← hEqIn'' hInN, ← Network.shiftProc_frame_fill, hEqIn' hpnBig]
          simp [EvalCtx.depth]
        · intro hNotInN
          have hcombined := ProcSilentSteps.frame_cong (Network.shiftFrame 0 ctx'.depth nf) (hStepsOut'' hNotInN)
          rw [← Network.shiftProc_frame_fill] at hcombined
          have hfoldEq :
              (netCtx' ++ [Network.shiftFrame 0 ctx'.depth nf]).fill nfN
                = (Network.shiftFrame 0 ctx'.depth nf).fill (netCtx'.fill nfN) := by
            simp [Network.EvalCtx.fill, List.foldl_append]
          rw [hfoldEq]
          simp only [EvalCtx.depth]
          by_cases hBig : r ∈ pnChoreo Γ (ctx'.fill N)
          · rw [hEqIn' hBig]; exact hcombined
          · -- GAP: hcombined relates shifted values on the "not-hBig" side; we still
            -- need `ProcSilentSteps` to be preserved under `Network.shiftProc`,
            -- which isn't established. See stub note in the `ans` case above.
            have hSteps := hStepsOut' hBig
            sorry
  | ans a ctx' ih =>
    simp only [EvalCtx.fill, EvalCtx.boundVariables_ans] at hProj hTypedM ⊢
    obtain ⟨Θ', T', ē', _, hTypedM'⟩ :=
      Choreo.lem_effectsToContexts F D_c hWFF hWFD Θ₀ Γ
        (Choreo.EvalCtx.ans a Choreo.EvalCtx.nil) (ctx'.fill M) T₀ ē₀
        (by simpa [Choreo.EvalCtx.fill] using hTypedM)
    simp only [EvalCtx.boundVariables_ans, EvalCtx.boundVariables, List.nil_append] at hTypedM'
    cases hSteppable
    rename_i hpn hSteppable'
    · have hNProj := lem_proj_ansCtx_out F D_c hWFF hWFD Γ r a hpn hProj
      obtain ⟨netCtx', hbh', hInner⟩ := ih hTypedM' hSteppable' hNProj
      refine ⟨netCtx', ?_, ?_⟩
      · simpa [EvalCtx.boundHandlers] using hbh'
      · intro N PctxN Θ T ē hTypedN hctxNProj
        obtain ⟨Θ'', T'', ē'', _, hTypedN'⟩ :=
          Choreo.lem_effectsToContexts F D_c hWFF hWFD Θ Γ
            (Choreo.EvalCtx.ans a Choreo.EvalCtx.nil) (ctx'.fill N) T ē
            (by simpa [Choreo.EvalCtx.fill] using hTypedN)
        simp only [EvalCtx.boundVariables_ans, EvalCtx.boundVariables, List.nil_append] at hTypedN'
        have hNProj' := lem_proj_ansCtx_out F D_c hWFF hWFD Γ r a hpn hctxNProj
        obtain ⟨nfN, hnfNProj, hEqIn, hStepsOut⟩ :=
          hInner N (Network.shiftProc 0 a.binderCount PctxN) Θ'' T'' ē'' hTypedN' hNProj'
        refine ⟨nfN, ?_, ?_, ?_⟩
        · rw [List.append_assoc]; exact hnfNProj
        · intro hInN
          rw [List.append_assoc] at hInN
          have hShifted := hEqIn hInN
          rw [Network.shiftProc_add] at hShifted
          rw [EvalCtx.depth_ans]
          exact hShifted
        · intro hNotInN
          rw [List.append_assoc] at hNotInN
          have hShifted := hStepsOut hNotInN
          rw [Network.shiftProc_add] at hShifted
          rw [EvalCtx.depth_ans]
          exact hShifted

-- ─── §5.2 Lemma 8: Distinct-process context projection ───────────────────────

theorem lem_proj_distinct
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c)
    (F_n : List Network.EffSig) (D_n : List Network.ProcDef)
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
                 ProcSilentSteps F_n D_n (netCtx.fill PN') Q) := by
  sorry


-- ─── Context projection ───────────────────────────────────────────────────────

-- Project every type in a term context by p.
def projCtx (Γ : List Choreo.Ty) (p : PName) : Network.TyCtx :=
  Γ.map (fun t => projTy t p)

-- ─── Helper: projTy of an arrow when p is in pnTy ───────────────────────────

-- Membership in pnTy of an arrow is equivalent to the if-condition inside projTy.
private lemma pnTy_arrow_iff {r : PName} {t1 : Choreo.Ty} {ps : List PName}
    {ē : List Effect} {t2 : Choreo.Ty} :
    r ∈ Choreo.pnTy (.arrow t1 ps ē t2) ↔
    (r ∈ ps ∨ r ∈ Choreo.pnTy t1 ∨ r ∈ Choreo.pnTy t2 ∨
     ē.any (fun e => decide (r ∈ e.params)) = true) := by
  simp only [Choreo.pnTy, Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · right; right; right
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact mem_pnEffRow_iff.mp h
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · apply Or.inr; rw [mem_pnEffRow_iff]
      simp only [List.any_eq_true, decide_eq_true_eq] at h; exact h

private lemma projTy_arrow_of_mem {r : PName} {t1 : Choreo.Ty} {ps : List PName}
    {ē : List Effect} {t2 : Choreo.Ty}
    (h : r ∈ Choreo.pnTy (.arrow t1 ps ē t2)) :
    projTy (.arrow t1 ps ē t2) r = .arrow (projTy t1 r) (projEffRow ē r) (projTy t2 r) := by
  simp only [projTy, if_pos (pnTy_arrow_iff.mp h)]

-- ─── Helper: projEffRow preserves effect-row subset ──────────────────────────

private lemma lem_projEffRow_sub (Θ : PCtx) (r : PName) {ē1 ē2 : List Effect}
    (h : Choreo.EffRow.sub Θ ē1 ē2) :
    Network.EffRow.sub (Θ \ {r}) (projEffRow ē1 r) (projEffRow ē2 r) := by
  simp only [Choreo.EffRow.sub] at h
  simp only [projEffRow_eq_filterMap, Network.EffRow.sub]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_filterMap] at *
    obtain ⟨e, he, hpe⟩ := hx
    exact ⟨e, h.2 he, hpe⟩
  · sorry

-- -- ─── Helper: Network.TySub transitivity ─────────────────────────────────────

-- private theorem TySub_trans : ∀ {a b c : Network.Ty},
--     Network.TySub a b → Network.TySub b c → Network.TySub a c
--   | _, _, _, .base _, h2 => h2
--   | _, _, _, .bot, h2 => h2
--   | _, _, _, .arrow t2 t1 t1' t2' e1 e2 hc hco he, h2 => by
--     cases h2 with
--     | arrow t3 _ _ t3' _ e3 hc' hco' he' =>
--       exact .arrow t3 t1 t1' t3' e1 e3 (TySub_trans hc' hc) (TySub_trans hco hco') (he.trans he')
--   | _, _, _, .bot_unfold e, h2 =>
--     match h2 with
--     | .arrow _ _ _ _ _ _ hc hco _ =>
--       match hc with
--       | .bot =>
--         match hco with
--         | .bot => .bot_unfold _
--         | .bot_unfold _ => sorry

-- ─── Helper: Network.TySub is reflexive ──────────────────────────────────────

private def TySub_refl : ∀ (τ : Network.Ty), Network.pnTy τ ⊆ Θ → Network.TySub Θ τ τ
  | .base α, hpn   => .base α
  | .bot, hpn      => .bot
  | .arrow t e t', hpn => by
    simp [Network.pnTy] at hpn
    exact .arrow t t t' t' e e (TySub_refl t (sorry)) (TySub_refl t' (sorry)) (by simp [Network.EffRow.sub]; sorry)

-- ─── Helper: projTy preserves Choreo type subtyping ──────────────────────────

private lemma lem_projTy_TySub (Θ : PCtx) (r : PName) : ∀ {t t' : Choreo.Ty},
    Choreo.TySub Θ t t' → Network.TySub (Θ \ {r}) (projTy t r) (projTy t' r)
  | _, _, .baseat α p hp => by
      by_cases h : r = p
      · subst h; simp only [projTy, beq_self_eq_true, ↓reduceIte]; exact .base α
      · simp only [projTy, show (r == p) = false from beq_false_of_ne h]; exact .bot
  | _, _, .arrow t1 t1' t2 t2' ps ps' e1 e2 h1 h2 hpn hpnθ heff => by
      have ih1 := lem_projTy_TySub Θ r h1  -- Network.TySub (projTy t2 r) (projTy t1 r)
      have ih2 := lem_projTy_TySub Θ r h2  -- Network.TySub (projTy t1' r) (projTy t2' r)
      have heff' := lem_projEffRow_sub Θ r heff
      by_cases hr1 : r ∈ Choreo.pnTy (.arrow t1 ps e1 t1')
      · -- r is in the domain arrow's pnTy, so also in the codomain arrow's
        have hr2 := hpn hr1
        rw [projTy_arrow_of_mem hr1, projTy_arrow_of_mem hr2]
        exact .arrow _ _ _ _ _ _ ih1 ih2 heff'
      · -- r not in domain arrow's pnTy → projTy gives .bot for it
        rw [projTy_bot_of_not_mem hr1]
        by_cases hr2 : r ∈ Choreo.pnTy (.arrow t2 ps' e2 t2')
        · -- r is in codomain arrow's pnTy → need .bot ≤ .arrow (projTy t2 r) ...
          rw [projTy_arrow_of_mem hr2]
          -- r ∉ pnTy t1 and r ∉ pnTy t1' (since r ∉ pnTy (.arrow t1 ...))
          have ht1 : projTy t1 r = .bot := projTy_bot_of_not_mem
            (fun h => hr1 (by simp only [Choreo.pnTy, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr h))))
          have ht1' : projTy t1' r = .bot := projTy_bot_of_not_mem
            (fun h => hr1 (by simp only [Choreo.pnTy, Finset.mem_union]; exact Or.inl (Or.inr h)))
          rw [ht1] at ih1   -- ih1 : Network.TySub (projTy t2 r) .bot
          rw [ht1'] at ih2  -- ih2 : Network.TySub .bot (projTy t2' r)
          -- .bot ≤ .arrow .bot ē .bot ≤ .arrow (projTy t2 r) (projEffRow e2 r) (projTy t2' r)
          exact Network.TySub.trans _ _ _ (Network.TySub.bot_unfold)
            (.arrow _ _ _ _ _ _ ih1 ih2 (by simp [Network.EffRow.sub]; simp [Network.EffRow.sub] at heff'; exact heff'.2))
        · rw [projTy_bot_of_not_mem hr2]; exact .bot

private lemma lem_pnTy_arrow (hrpn : r ∈ Choreo.pnTy (.arrow t ps ē t')) :
    r ∈ ps ∨ r ∈ Choreo.pnTy t ∨ r ∈ Choreo.pnTy t' ∨
    ē.any (fun e => decide (r ∈ e.params)) = true := by
  simp only [Choreo.pnTy, Finset.mem_union, List.mem_toFinset] at hrpn
  rcases hrpn with (((h | h) | h) | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact mem_pnEffRow_iff.mp h

-- ─── §5.3 Auxiliary subtyping lemmas for ⊥ ───────────────────────────────────

-- If .val .bot typechecks at type τ, then ⊥ ≤ τ.
-- Proved by tactic induction with P kept as a free variable so Lean's motive is
-- well-formed.  The sub case chains via TySub.trans; all other constructors
-- produce P ≠ .val .bot and are closed by simp_all from hP.
private lemma lem_TySub_bot_of_typed_bot
    {FN : List Network.EffSig} {DN : List Network.ProcDef}
    {Θ : Network.PCtx} {Γ : Network.TyCtx} {τ : Network.Ty} {ē : List Effect}
    (h : Network.TypedN FN DN Θ Γ (.val .bot) τ ē) : Network.TySub Θ .bot τ := by
  generalize hP : Network.Proc.val .bot = P at h
  induction h with
  | bot => exact .bot
  | sub _ _ _ _ _ _ _ h_tysub _ ih => exact Network.TySub.trans _ _ _ (ih hP) h_tysub
  | _ => simp_all

-- ⊥ ≤ τ → ⊥ ≤ (⊥ → τ)
-- via: ⊥ ≤ ⊥ →^ē ⊥  (bot_unfold)  +  ⊥ → ⊥ ≤ ⊥ → τ  (arrow, using h)
private lemma lem_TySub_bot_arrow (τ : Network.Ty)
    (h : Network.TySub Θ .bot τ) : Network.TySub Θ .bot (.arrow .bot [] τ) :=
  Network.TySub.trans _ _ _ (.bot_unfold)
    (.arrow .bot .bot .bot τ _ _ .bot h (by simp [Network.EffRow.sub, Network.pnEffRow]))

def Network.Ty.depth : Network.Ty → Nat
  | .base _ => 0
  | .bot => 0
  | .arrow t1 _ t2 => 1 + t1.depth + t2.depth

-- ⊥ ≤ (τ₁ →^ē τ₂) implies ⊥ ≤ τ₂  (codomain only)
-- The domain direction ⊥ ≤ τ₁ does NOT follow in general: the domain is contravariant,
-- so the derivation yields TySub τ₁ .bot rather than TySub .bot τ₁, and recovering
-- the latter requires τ₁'s nested arrow effect rows to be empty (not always true).
-- Proof: generalise the arrow type, induct on the TySub derivation;
-- bot_unfold gives τ₂ = .bot directly; trans delegates to its second IH.
-- private lemma lem_TySub_bot_arrow_conv (τ₁ τ₂ : Network.Ty) (ē : List Effect)
--     (h : Network.TySub Θ .bot (.arrow τ₁ ē τ₂)) : Network.TySub Θ .bot τ₂ := by
--   generalize hτ : Network.Ty.arrow τ₁ ē τ₂ = τ at h
--   cases h with
--   | bot_unfold =>
--     simp only [Network.Ty.arrow.injEq] at hτ
--     obtain ⟨-, -, rfl⟩ := hτ
--     exact .bot
--   | bot => simp at hτ
--   | trans t1 t2 t3 h12 h23 =>
--     rw [←hτ] at h23
--     cases h23 with
--     | arrow _ _ _ _ _ _ htSub ht'Sub hEffSub =>
--       have ih := lem_TySub_bot_arrow_conv _ _ _ h12
--       exact Network.TySub.trans _ _ _ ih ht'Sub
--     | bot_unfold => exact Network.TySub.bot
--     | trans _ _ _ h12' h23' =>

    -- have hsub := Network.TySub.trans _ _ _ h12 h23
    -- exact lem_TySub_bot_arrow_conv τ₁ τ₂ ē hsub
  -- termination_by τ₂.depth

-- ─── §5.3 Theorem: Projection preserves typing ────────────────────────────────
--
-- If  Θ ; Γ ⊢ M : T | ē  (choreo, signed F / D_c), and D_n is a valid projection
-- of D_c (via hDn : IsProjProcDefs), then for every participant p ∈ Θ there exists
-- a network process PM such that:
--   (1)  ProjChoreo F D_c hWFF hWFD p Γ M PM
--   (2)  (Θ \ {p}) ; projCtx Γ p ⊢_N PM : projTy T p | projEffRow ē p
--          (signed projCEffSigs F / D_n)

theorem lem_MergeProc_typed
    (hMerge : MergeProc PM1 PM2 merged)
    (hTyped1 : Network.TypedN F D Γ Θ PM1 τ ē) (hTyped2 : Network.TypedN F D Γ Θ PM2 τ ē) :
    Network.TypedN F D Γ Θ merged τ ē := by
  cases hMerge with
  | merge_bot => exact hTyped1
  | merge_offer bs1 bs2 p hBs1 hBs2 hDisjoint =>
    match hTyped1, hTyped2 with
    | .offer _ _ _ _ _ _ hp hBr1s hPnτ hPnē , .offer _ _ _ _ _ _ _ hBr2s _ _ =>
      have hBrs : ∀ (l : BrLabel) (P : Proc), (l, P) ∈ bs1 ++ bs2 → Network.TypedN F D Γ Θ P τ ē := by
        intro l P h
        simp only [List.mem_append] at h
        cases h with
        | inl h1 => exact hBr1s l P h1
        | inr h2 => exact hBr2s l P h2
      exact Network.TypedN.offer _ _ _ _ _ _ hp hBrs hPnτ hPnē
    | _, _ => sorry

-- theorem proj_type_preservation
--     (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
--     (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c)
--     (D_n : List Network.ProcDef)
--     (hDn : IsProjProcDefs F D_c hWFF hWFD D_n)
--     (Θ : PCtx) (Γ : List Choreo.Ty) (M : Choreo.Choreo)
--     (T : Choreo.Ty) (ē : List Effect)
--     (hTyped : TypedC F D_c Θ Γ M T ē) :
--     ∀ p ∈ Θ, ∀ PM : Network.Proc, ProjChoreo F D_c hWFF hWFD p Γ M PM →
--       Network.TypedN (projCEffSigs F) D_n (Θ \ {p})
--         (projCtx Γ p) PM (projTy T p) (projEffRow ē p) := by
--   induction hTyped with
--   | com Θ Γ p q α hp hq =>
--     intro r hr PM hProj
--     have hEff : projEffRow [] r = [] := by simp [projEffRow]
--     cases hProj with
--     | val _ _ _ hv =>
--       cases hv with
--       | com_send _ _ hpq =>
--         -- r unified with p (sender); PM = .val (.send q); hpq : p ≠ q
--         have hTy : projTy (.arrow (.baseat α p) [] [] (.baseat α q)) p =
--             .arrow (.base α) [] .bot := by
--           simp [projTy, Choreo.pnTy, projEffRow, hpq]
--         rw [hTy, hEff]
--         exact Network.TypedN.send _ _ q (.base α)
--           (by simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hq, hpq.symm⟩)
--       | com_recv _ _ hpq =>
--         -- r unified with q (receiver); PM = .val (.recv p); hpq : q ≠ p
--         have hTy : projTy (.arrow (.baseat α p) [] [] (.baseat α q)) q =
--             .arrow .bot [] (.base α) := by
--           simp [projTy, Choreo.pnTy, projEffRow, hpq]
--         rw [hTy, hEff]
--         exact Network.TypedN.recv _ _ p (.base α)
--           (by simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hp, hpq.symm⟩)
--       | com_bot _ _ _ hq' hr' =>
--         -- r stays (observer); PM = .val .bot; hq' : r ≠ p, hr' : r ≠ q
--         have hTy : projTy (.arrow (.baseat α p) [] [] (.baseat α q)) r = .bot := by
--           simp [projTy, Choreo.pnTy, hq', hr']
--         rw [hTy, hEff]
--         exact Network.TypedN.bot _ _
--   | sel Θ Γ p q l m t ē hp hq hm ihm =>
--     -- select_sender: r unified to p (sender), PM = .select q l PM'; TypedN.choose (q ∈ Θ \ {p})
--     -- select_receiver: r unified to q (receiver), PM = .offer p [(l, PM')]; TypedN.offer (p ∈ Θ \ {q})
--     -- select_obs: r stays (observer), PM = PM'; IH directly
--     intro r hr PM hProj
--     cases hProj with
--     | select_sender _ _ _ _ PM' hpq hM' =>
--       -- r unified with p; hpq : p ≠ q
--       exact Network.TypedN.choose _ _ q l PM' _ _
--         (by simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hq, hpq.symm⟩)
--         (ihm p hr PM' hM')
--     | select_receiver _ _ _ _ PM' hpq hM' =>
--       -- r unified with q; hpq : q ≠ p
--       apply Network.TypedN.offer
--       · simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hp, hpq.symm⟩
--       · intro l' P' h
--         simp only [List.mem_singleton] at h
--         cases h
--         exact ihm q hr PM' hM'
--     | select_obs _ _ _ _ _ _ _ _ hM' =>
--       -- PM is the outer variable unified with the constructor's PM
--       exact ihm r hr PM hM'
--   | var Θ Γ x t hLookup hpn =>
--     -- var_in: r ∈ pnTy t, PM = .val (.var x); TypedN.var
--     -- var_bot: r ∉ pnTy t, PM = .val .bot; TypedN.bot
--     intro r hr PM hProj
--     have hEff : projEffRow [] r = [] := by simp [projEffRow]
--     cases hProj with
--     | val _ _ _ hv =>
--       cases hv with
--       | var_in _ _ _ _ =>
--         have hCtxLookup : (projCtx Γ r)[x]? = some (projTy t r) := by
--           unfold projCtx; rw [List.getElem?_map, hLookup]; rfl
--         rw [hEff]; exact Network.TypedN.var _ _ _ _ hCtxLookup
--       | var_bot _ _ hL hp' =>
--         have hTy : projTy t r = .bot :=
--           projTy_bot_of_not_mem ((Option.some.inj (hL.symm.trans hLookup)) ▸ hp')
--         rw [hTy, hEff]; exact Network.TypedN.bot _ _
--   | const Θ Γ c q hqΘ =>
--     -- const_in: r = q (unified), PM = .val (.const c); TypedN.const
--     -- const_bot: r ≠ q, PM = .val .bot; TypedN.bot
--     intro r hr PM hProj
--     have hEff : projEffRow [] r = [] := by simp [projEffRow]
--     cases hProj with
--     | val _ _ _ hv =>
--       cases hv with
--       | const_in _ _ =>
--         -- r = q unified; projTy (.baseat (constTy c) q) q = .base (constTy c)
--         have hTy : projTy (.baseat (constTy c) q) q = .base (constTy c) := by
--           simp [projTy]
--         rw [hTy, hEff]; exact Network.TypedN.const _ _ _
--       | const_bot _ _ _ heq =>
--         -- heq : r ≠ q; projTy (.baseat (constTy c) q) r = .bot
--         have hpn : r ∉ Choreo.pnTy (.baseat (constTy c) q) := by simp [Choreo.pnTy, heq]
--         have hTy : projTy (.baseat (constTy c) q) r = .bot := projTy_bot_of_not_mem hpn
--         rw [hTy, hEff]; exact Network.TypedN.bot _ _
--   | abs Θ Γ t t' ps ē body hBody hpn ihm =>
--     intro r hr PM hProj
--     have hEff : projEffRow [] r = [] := by simp [projEffRow]
--     -- lem_pn_in_pctx: pnChoreo (t :: Γ) body ⊆ pnTy (.arrow t ps ē t')
--     have hpnChoreo := (Choreo.lem_pn_in_pctx F D_c hWFF hWFD _ _ _ _ _ hBody).1
--     cases hProj with
--     | val _ _ _ hv =>
--       cases hv with
--       | lam_in _ _ _ _ hp hb =>
--         -- hp : r ∈ pnTy t ∨ r ∈ pnChoreo (t :: Γ) body
--         -- hb : ProjChoreo ... r (t :: Γ) body bodyP
--         -- PM = .val (.lam (projTy t r) bodyP)
--         -- In both sub-cases r ∈ pnTy (.arrow t ps ē t'):
--         --   r ∈ pnTy t : directly (pnTy t ⊆ pnTy (.arrow ...) via union)
--         --   r ∈ pnChoreo body : from hpnChoreo
--         have hrpn : r ∈ Choreo.pnTy (.arrow t ps ē t') := by
--           rcases hp with h | h
--           · simp only [Choreo.pnTy, Finset.mem_union, List.mem_toFinset]
--             exact Or.inl (Or.inl (Or.inr h))
--           · exact hpnChoreo h
--         have hIH := ihm r hrpn _ hb
--         -- hIH : TypedN ... (pnTy (.arrow t ps ē t') \ {r}) (projCtx (t :: Γ) r) bodyP (projTy t' r) (projEffRow ē r)
--         have hCtx : projCtx (t :: Γ) r = projTy t r :: projCtx Γ r := by
--           simp [projCtx]
--         rw [hCtx] at hIH
--         rw [projTy_arrow_of_mem hrpn, hEff]
--         apply Network.TypedN.abs
--         -- Need TypedN (Θ \ {r}) (projTy t r :: projCtx Γ r) bodyP (projTy t' r) (projEffRow ē r)
--         -- hIH gives (pnTy (.arrow t ps ē t') \ {r}); need monotonicity since
--         -- pnTy (.arrow t ps ē t') \ {r} ⊆ Θ \ {r} (from hpn)
--         -- TODO: requires TypedN_mono : Θ₁ ⊆ Θ₂ → TypedN F D Θ₁ Γ P τ ē → TypedN F D Θ₂ Γ P τ ē
--         sorry
--       | lam_bot _ _ _ _ hp hb =>
--         -- hp : ¬(r ∈ pnTy t ∨ r ∈ pnChoreo (t :: Γ) body)
--         -- PM = .val .bot
--         rw [hEff]
--         by_cases hrpn : r ∈ Choreo.pnTy (.arrow t ps ē t')
--         · -- r ∈ pnTy (.arrow t ps ē t') but r ∉ pnTy t (from hp) and r ∉ pnChoreo body
--           -- projTy t r = .bot since r ∉ pnTy t
--           have htBot : projTy t r = .bot :=
--             projTy_bot_of_not_mem (fun h => hp (Or.inl h))
--           rw [projTy_arrow_of_mem hrpn, htBot]
--           -- Need TypedN ... (.val .bot) (.arrow .bot (projEffRow ē r) (projTy t' r)) []
--           by_cases hrpnt' : r ∈ Choreo.pnTy t'
--           · -- r ∈ pnTy t' but r ∉ pnChoreo body: projTy t' r may be non-bot
--             -- lem_pnTy_inner_sub_pnChoreo gives only pnTy_inner t' ⊆ pnChoreo body,
--             -- not pnTy t' ⊆ pnChoreo body (difference arises for arrow t')
--             -- TODO: auxiliary lemma or additional bot subtyping rule needed
--             rw [not_or] at hp
--             rw [(lem_proj_bot hb).mpr hp.2] at hb
--             have htSub := lem_TySub_bot_arrow (projTy t' r) (projEffRow ē r) (lem_TySub_bot_of_typed_bot (ihm r hrpn _ hb))
--             exact Network.TypedN.sub _ _ _ _ _ _ _ (Network.TypedN.bot _ _) (by sorry) htSub (List.Subset.refl _)
--           · -- r ∉ pnTy t': projTy t' r = .bot; use bot_unfold
--             rw [projTy_bot_of_not_mem hrpnt']
--             exact Network.TypedN.sub _ _ _ .bot (.arrow .bot (projEffRow ē r) .bot) [] []
--               (Network.TypedN.bot _ _)
--               (by sorry)
--               (.bot_unfold (projEffRow ē r))
--               (List.nil_subset _)
--         · -- r ∉ pnTy (.arrow t ps ē t'): projTy = .bot, PM = .val .bot
--           rw [projTy_bot_of_not_mem hrpn]
--           exact Network.TypedN.bot _ _
--   | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
--     intro r hr PM hProj
--     cases hProj with
--     | app_in _ _ _ P1 P2 hp h1 h2 =>
--       -- PM = .app P1 P2
--       have hP1 := ihm1 r hr _ h1
--       have hP2 := ihm2 r hr _ h2
--       by_cases hrpn : r ∈ Choreo.pnTy (.arrow t ps ē t')
--       · rw [projTy_arrow_of_mem hrpn] at hP1
--         exact Network.TypedN.app _ _ _ _ _ _ _ hP1 hP2
--       · rw [projTy_bot_of_not_mem hrpn] at hP1
--         simp [pnTy] at hrpn
--         rw [projTy_bot_of_not_mem hrpn.2.1] at hP2
--         rw [projTy_bot_of_not_mem hrpn.2.2.1]
--         exact Network.TypedN.app _ _ _ _ _ _ _
--           (Network.TypedN.sub _ _ _ _ _ _ _ hP1 (by sorry) (.bot_unfold (projEffRow ē r)) (List.Subset.refl _))
--           hP2
--     | app_bot _ _ _ P1 P2 hp h1 h2 =>
--       -- PM = .val .bot; r ∉ pnChoreo Γ m1, r ∉ pnChoreo Γ m2
--       have hP1 := ihm1 r hr _ h1
--       have hP2 := ihm2 r hr _ h2
--       rw [not_or] at hp
--       rw [(lem_proj_bot h1).mpr hp.1] at hP1
--       rw [(lem_proj_bot h2).mpr hp.2] at hP2
--       by_cases hrpn : r ∈ Choreo.pnTy (.arrow t ps ē t')
--       · rw [projTy_arrow_of_mem hrpn] at hP1
--         exact Network.TypedN.sub _ _ _ _ _ _ _ (Network.TypedN.bot _ _)
--           (by sorry)
--           (lem_TySub_bot_arrow_conv _ _ _ (lem_TySub_bot_of_typed_bot hP1))
--           (by simp [Network.EffRow.sub])
--       · simp [pnTy] at hrpn
--         rw [projTy_bot_of_not_mem hrpn.2.2.1]
--         exact Network.TypedN.sub _ _ _ _ _ _ _ (Network.TypedN.bot _ _) (by sorry) (Network.TySub.refl _) (by simp [Network.EffRow.sub])
--   | ite Θ Γ m m1 m2 q t ē hqΘ hCond hBranch1 hBranch2 ihCond ih1 ih2 =>
--     intro r hr PM hProj
--     cases hProj with
--     | ite_owner _ _ _ _ PM_c PM1 PM2 hTypedM hM hM1 hM2 =>
--       -- q is the condition owner (r unified with q)
--       have hcondTy : projTy (.baseat "Bool" q) q = .base "Bool" := by simp [projTy]
--       have hTN_c := ihCond q hqΘ PM_c hM; rw [hcondTy] at hTN_c
--       exact Network.TypedN.ite _ _ PM_c PM1 PM2 _ _ hTN_c (ih1 q hqΘ PM1 hM1) (ih2 q hqΘ PM2 hM2)
--     | ite_obs_in _ _ _ _ PM_c PM1 PM2 merged hpM q' hpq hM hM1 hM2 hMerge =>
--       -- r ≠ condition owner; r ∈ pnChoreo Γ m; PM = .app (.val (.lam .bot merged)) PM_c
--       -- PENDING: lem_MergeProc_typed + typing of lam wrapper
--       sorry
--     | ite_obs_out _ _ _ _ PM1 PM2 merged hpM q' hpq hM1 hM2 hMerge =>
--       -- r ∉ pnChoreo Γ m; PM = merged; need TypedN merged (projTy t r) (projEffRow ē r)
--       exact lem_MergeProc_typed hMerge (ih1 r hr PM1 hM1) (ih2 r hr PM2 hM2)
--   | letIn Θ Γ t1 t2 m1 m2 ē hpn hm1 hm2 ihm1 ihm2 =>
--     intro r hr PM hProj
--     have hCtx : projCtx (t1 :: Γ) r = projTy t1 r :: projCtx Γ r := by simp [projCtx]
--     cases hProj with
--     | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
--       -- PM = .app (.val (.lam (projTy t1 r) P2)) P1
--       -- ihm2 gives P2 typed under projTy t1 r :: projCtx Γ r
--       have hP2 := ihm2 r hr P2 h2; rw [hCtx] at hP2
--       -- abs: typed under projCtx Γ r at [] effects
--       have hAbs : Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
--           (.val (.lam (projTy t1 r) P2)) (.arrow (projTy t1 r) (projEffRow ē r) (projTy t2 r)) [] :=
--         Network.TypedN.abs _ _ _ _ _ _ hP2
--       -- sub: lift [] to projEffRow ē r
--       have hAbsSub := Network.TypedN.sub _ _ _ _ _ [] (projEffRow ē r) hAbs (by sorry) (TySub_refl _) (List.nil_subset _)
--       -- ihm1 gives P1 typed at projTy t1 r
--       have hP1 := ihm1 r hr P1 h1
--       exact Network.TypedN.app _ _ _ _ _ _ _ hAbsSub hP1
--     | letIn_obs _ _ _ _ P2 hp h2 =>
--       -- PM = P2; r ∉ pnTy t1 (so projTy t1 r = .bot) and r ∉ pnChoreo Γ m1
--       -- ihm2 gives P2 typed under .bot :: projCtx Γ r; but goal needs projCtx Γ r.
--       -- PENDING: binder-removal lemma
--       --   (the .bot binder is never used, but we need a de Bruijn index shift lemma)
--       sorry
--   | call Θ Γ f ps qs t ē body hInD hLen hNodup hps =>
--     -- Choreography: .call f ps, type = substPNamesTy qs ps t, effs = substPNamesEffRow qs ps ē
--     -- r ∈ ps at position i: ProjChoreo.call_in → .call (f ++ "_" ++ i) (ps.eraseIdx i)
--     --   Need network ProcDef with name (f ++ "_" ++ i) in D_n, obtained from hDn.
--     --   Key auxiliary lemma needed:
--     --     projTy (substPNamesTy qs ps t) r = substPNamesTy (qs.eraseIdx i) (ps.eraseIdx i) (projTy t r)
--     --     (projection commutes with process-name substitution)
--     -- r ∉ ps: ProjChoreo.call_bot → .val .bot; MISMATCH
--     intro r hr PM hProj
--     cases hProj with
--     | call_in _ _ _ i hIdx => sorry
--     | call_bot _ _ _ hIdx =>
--       have hrps : r ∉ ps.toFinset := by
--         simp at hIdx
--         sorry
--       -- TODO: show that both projTy and projEffRow give .bot when r ∉ ps
--       sorry
--   | handle Θ Γ m h t ē qs rs sig
--       hSig hName hParams hLen hNodup hEffVarTy hContVarTy hSubset hpn
--       hEffBody hRetBody hM ihEffBody ihRetBody ihM =>
--     -- ihEffBody : ∀ r ∈ pnTy h.contVarTy, ∃ PE, ProjChoreo ... r (h.contVarTy :: h.effVarTy :: Γ) h.effBody PE
--     --              ∧ TypedN ... (projCtx (h.contVarTy :: h.effVarTy :: Γ) r) PE (projTy t r) (projEffRow ē r)
--     -- ihRetBody : ∀ r ∈ pnTy h.contVarTy, ∃ PR, ProjChoreo ... r (h.retVarTy :: Γ) h.retBody PR
--     --              ∧ TypedN ... (projCtx (h.retVarTy :: Γ) r) PR (projTy t r) (projEffRow ē r)
--     -- ihM       : ∀ r ∈ h.eff.params.toFinset, ∃ PM_m, ProjChoreo ... r Γ m PM_m
--     --              ∧ TypedN ... (projCtx Γ r) PM_m (projTy h.retVarTy r) (projEffRow (h.eff :: ē) r)
--     -- r ∈ h.eff.params: ProjChoreo.handle_in; construct ProjHandlerInScope; TypedN.handle
--     --   projEffect h.eff r = some eff' (since r ∈ h.eff.params)
--     --   ihM applies (r ∈ h.eff.params.toFinset)
--     -- r ∉ h.eff.params ∧ r ∈ pnCHandler Γ h: ProjChoreo.handle_handler
--     --   ProjHandlerOutOfScope; TypedN.app + fixpoint construction
--     -- r ∉ h.eff.params ∧ r ∉ pnCHandler Γ h: ProjChoreo.handle_bot; PM = PM_m from ihM
--     --   NOTE: ihM requires r ∈ h.eff.params.toFinset. Since r ∉ h.eff.params here, ihM
--     --   does not directly apply. The handled term m is typed under h.eff.params.toFinset,
--     --   not Θ. We need r to also participate in m's participant set, which is a subtlety.
--     --   PENDING: this sub-case needs careful analysis.
--     intro r hr; sorry
--   | raise Θ Γ ps qs t1 t2 sig eff hSig hps hName hParams hEff hLen hNodup ht1 ht2 =>
--     intro r hr PM hProj
--     -- pnTy t1, t2 ⊆ ps.toFinset: from WF (pnTy sig.argType ⊆ sig.params = qs) +
--     --   lem_pnTy_substPNames (pnTy t = image of pnTy sig... under substPName qs ps) +
--     --   lem_procsub_in_p (substPName maps qs → ps)
--     obtain ⟨_, hArgSub, hRetSub⟩ := hWFF.2 sig hSig
--     have hpnT1 : Choreo.pnTy t1 ⊆ ps.toFinset := by
--       intro q hq
--       rw [ht1, Choreo.lem_pnTy_substPNames] at hq
--       obtain ⟨q₀, hq₀mem, rfl⟩ := Finset.mem_image.mp hq
--       exact List.mem_toFinset.mpr (Choreo.lem_procsub_in_p qs ps q₀
--         (List.mem_toFinset.mp (hParams ▸ hArgSub hq₀mem)) hLen)
--     have hpnT2 : Choreo.pnTy t2 ⊆ ps.toFinset := by
--       intro q hq
--       rw [ht2, Choreo.lem_pnTy_substPNames] at hq
--       obtain ⟨q₀, hq₀mem, rfl⟩ := Finset.mem_image.mp hq
--       exact List.mem_toFinset.mpr (Choreo.lem_procsub_in_p qs ps q₀
--         (List.mem_toFinset.mp (hParams ▸ hRetSub hq₀mem)) hLen)
--     cases hProj with
--     | val _ _ _ hv =>
--       cases hv with
--       | raise_in _ _ _ hProjEff =>
--         -- hProjEff : projEffect eff r = some e'
--         -- → r ∈ eff.params, so projTy (.arrow t1 [] [eff] t2) r = .arrow ... [e'] ...
--         -- Need TypedN.raise for the matching network sig in projCEffSigs F.
--         -- PENDING: lem_projTy_commutes_substPNamesTy
--         --   projTy (substPNamesTy qs ps sig.argType) r
--         --     = substPNamesTy (qs.eraseIdx i) (ps.eraseIdx i) (projTy sig.argType r)
--         --   where i is the index of r in eff.params = ps.
--         sorry
--       | raise_bot _ _ hProjEff =>
--         -- hProjEff : projEffect eff r = none
--         -- → r ∉ eff.params = ps (by: if r ∈ eff.params then findIdx? ≠ none → projEffect ≠ none)
--         -- → r ∉ pnTy t1, r ∉ pnTy t2, r ∉ eff.params
--         -- → projTy (.arrow t1 [] [eff] t2) r = .bot → TypedN.bot
--         have hNotInPs : r ∉ ps := by
--           intro hmem
--           -- if r ∈ eff.params then findIdx? finds it → projEffect returns some, contradiction
--           -- PENDING: List.findIdx?_isSome (or equivalent) to close this
--           -- The key fact: r ∈ eff.params ↔ projEffect eff r ≠ none
--           simp [projEffect] at hProjEff
--           subst hParams hEff
--           cases h_eq : List.findIdx? (fun x => x == r) eff.params with
--           | none =>
--             rw [List.findIdx?_eq_none_iff.mpr] at h_eq; sorry
--             -- simp [h_eq] at hProjEff
--             sorry
--           | some i => sorry
--         have hprojTy : projTy (.arrow t1 [] [eff] t2) r = .bot :=
--           projTy_bot_of_not_mem (by
--             -- need r ∉ pnTy (.arrow t1 [] [eff] t2)
--             -- = r ∉ pnTy t1 ∪ pnTy t2 ∪ pnEff eff ∪ {}
--             -- follows from hpnT1, hpnT2 (pnTy ti ⊆ ps.toFinset, r ∉ ps),
--             -- and hEff (eff.params = ps) for pnEff eff = eff.params.toFinset
--             sorry)
--         rw [hprojTy]; exact Network.TypedN.bot _ _
--   | sub Θ Γ m t t' ē1 ē2 hm hpn hpe hTySub hEffSub ihm =>
--     -- ihm : ∀ r ∈ Θ, ∃ PM, ProjChoreo ... r Γ m PM ∧ TypedN ... PM (projTy t r) (projEffRow ē1 r)
--     intro r hr PM hProj
--     have hTN := ihm r hr PM hProj
--     exact Network.TypedN.sub _ _ _ _ _ _ _ hTN (by sorry) (lem_projTy_TySub r hTySub) (lem_projEffRow_sub r hEffSub)

lemma projection_evalCtx_inner
    (hProj: ProjChoreo F D_c hWFF hWFD p Γ (EvalCtx.fill ctx M) PM):
    ∃ PM', ProjChoreo F D_c hWFF hWFD p (ctx.boundVariables ++ Γ) M PM' := by
    induction ctx with
    | nil => exact ⟨PM, hProj⟩
    | frame f rest ih =>

      sorry
    | ans a rest ih => sorry

-- theorem projection_preservation
--     (hProj: ProjChoreo F D_c hWFF hWFD p Γ M PM)
--     (hStep: Choreo.ChoreoStep F D_c Γ M l M') :
--     ∃ PM', ProjChoreo F D_c hWFF hWFD p Γ M' PM' := by

--   sorry

end Choreff
