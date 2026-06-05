import Choreff.Projection
import Choreff.Choreo.Properties
import Choreff.Network.Semantics

-- Properties of Projection (§5.2 of choreo-par.lyx).
--
-- Convention: F D are the global effect/process signatures shared throughout.
-- Every ProjChoreo/ProjVal constructor carries a TypedC hypothesis internally,
-- so theorem statements no longer need a separate TypedC hypothesis — it is
-- extracted by case-analysis on the projection derivation.

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx)
open Network  (ProcStep PLabel)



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
    ProjChoreo F D p Γ M P1 → ProjChoreo F D p Γ M P2 → P1 = P2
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
  | .ite_owner _ _ _ _ _ _ _ _ _ hM hM1 hM2, .ite_owner _ _ _ _ _ _ _ _ _ hM' hM1' hM2' =>
      by simp [ProjChoreo.inj_eq hM hM', ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2']
  | .ite_owner _ _ _ _ _ _ _ _ _ _ _ _, .ite_obs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sorry
  | .ite_owner _ _ _ _ _ _ _ _ _ _ _ _, .ite_obs_out _ _ _ _ _ _ _ _ _ _ _ _ _ => sorry
  | .ite_obs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, .ite_owner _ _ _ _ _ _ _ _ _ _ _ _ => sorry
  | .ite_obs_in _ _ _ _ _ _ _ _ _ hpM _ _ _ _ _, .ite_obs_out _ _ _ _ _ _ _ _ hpM' _ _ _ _ =>
      absurd hpM hpM'
  | .ite_obs_in _ _ _ _ PM PM1 PM2 merged _ _ _ hM hM1 hM2 hMerge,
    .ite_obs_in _ _ _ _ PM' PM1' PM2' merged' _ _ _ hM' hM1' hM2' hMerge' => by
      have e1 := ProjChoreo.inj_eq hM1 hM1'
      have e2 := ProjChoreo.inj_eq hM2 hM2'
      rw [←e1, ←e2] at hMerge'
      have eMerge := Option.some.inj (hMerge.symm.trans hMerge')
      simp [ProjChoreo.inj_eq hM hM', eMerge]
  | .ite_obs_out _ _ _ _ _ _ _ _ _ _ _ _ _, .ite_owner _ _ _ _ _ _ _ _ _ _ _ _ => sorry
  | .ite_obs_out _ _ _ _ _ _ _ _ hpM' _ _ _ _, .ite_obs_in _ _ _ _ _ _ _ _ _ hpM _ _ _ _ _ =>
      absurd hpM hpM'
  | .ite_obs_out _ _ _ _ _ PM1 PM2 merged _ _ hM1 hM2 hMerge,
    .ite_obs_out _ _ _ _ _ PM1' PM2' merged' _ _ hM1' hM2' hMerge' => by
      have e1 := ProjChoreo.inj_eq hM1 hM1'
      have e2 := ProjChoreo.inj_eq hM2 hM2'
      rw [←e1, ←e2] at hMerge'
      exact Option.some.inj (hMerge.symm.trans hMerge')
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
  -- raise
  | .raise_in _ _ _ h, .raise_in _ _ _ h' =>
      congrArg Network.Val.raise (Option.some.inj (h.symm.trans h'))
  | .raise_in _ _ _ h, .raise_bot _ _ h' => by simp_all
  | .raise_bot _ _ h, .raise_in _ _ _ h' => by simp_all
  | .raise_bot _ _ _, .raise_bot _ _ _ => rfl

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
  | .mk _ _ _ _ _ _ _ bodyEff bodyRet merged hEffBody hRetBody hMerge,
    .mk _ _ _ _ _ _ _ bodyEff' bodyRet' merged' hEffBody' hRetBody' hMerge' => by
      have hbody := ProjChoreo.inj_eq hEffBody hEffBody'
      have hret  := ProjChoreo.inj_eq hRetBody hRetBody'
      rw [←hbody, ←hret] at hMerge'
      have hmerge := Option.some.inj (hMerge.symm.trans hMerge')
      simp [hmerge]
end

-- ─── Silent multi-step reduction on processes ─────────────────────────────────

private inductive ProcSilentSteps (D : List Network.ProcDef) :
    Network.Proc → Network.Proc → Prop where
  | refl (P : Network.Proc) : ProcSilentSteps D P P
  | step {P Q R : Network.Proc} :
      Network.ProcStep D P .silent Q →
      ProcSilentSteps D Q R →
      ProcSilentSteps D P R

-- ─── Bound handlers ───────────────────────────────────────────────────────────

private def Choreo.Frame.boundHandler : Choreo.Frame → Option Effect
  | .handle h => some h.eff
  | _         => none

private def Network.Frame.boundHandler : Network.Frame → Option Effect
  | .handle _ h => some h.eff
  | _           => none

-- ─── §5.2 Lemma 1 ────────────────────────────────────────────────────────────
-- Encoded in the definition: ProjVal F D returns a Network.Val.

-- ─── §5.2 Lemma 2: Bottom iff not-participant ────────────────────────────────
-- TODO: Replace pnChoreo with pnChoreoCtx (context-aware).

theorem lem_proj_bot_val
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
    (hP : ProjChoreo F D p Γ M P)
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
    | ite_obs_out Γ M M1 M2 PM PM1 PM2 merged hpM hM hM1 hM2 hMerge =>
        rw [hBot] at hMerge
        have hPMs : PM1 = .val .bot ∧ PM2 = .val .bot := by
          simp only [mergeProc] at hMerge; split at hMerge <;> simp_all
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
        · sorry  -- definitional bug: hp' uses pnChoreo (T :: Γ) M1 but hp has pnChoreo Γ M1
    | letIn_obs Γ T M1 M2 P2 hp' hM2 =>
        simp [pnChoreo] at hp
        exact (lem_proj_bot hM2).mpr hp.2.2
    | ite_owner Γ M M1 M2 PM PM1 PM2 hp' hTypedM hM hM1 hM2 =>
      simp [pnChoreo] at hp
      rw [←not_or] at hp
      sorry
    | ite_obs_in Γ M M1 M2 PM PM1 PM2 merged hpM hM hM1 hM2 hMerge =>
      simp [pnChoreo] at hp
      rw [←not_or] at hp
      sorry
    | ite_obs_out Γ M M1 M2 PM PM1 PM2 merged hpM hM hM1 hM2 hMerge =>
      simp [pnChoreo] at hp
      rw [(lem_proj_bot hM1).mpr hp.2.1, (lem_proj_bot hM2).mpr hp.2.2] at hMerge
      simp [mergeProc] at hMerge
      exact hMerge.symm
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
    (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (M : Choreo.Choreo)
    (p : PName)
    (v'  : Network.Val)  (hPV : ProjVal F D p Γ V v')
    (PM  : Network.Proc) (hPM : ProjChoreo F D p (T :: Γ) M PM) :
    ProjChoreo F D p Γ (Choreo.substChoreo 0 V M) (Network.substProc 0 v' PM) := by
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
    sorry
  | appR V ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
  | ite ctx M1 M2 =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    sorry
  | iteL M1 ctx M2 =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    sorry
  | iteR M1 M2 ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
  | letL t ctx M' =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    sorry
  | letR t M' ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn (t :: Γ) ctx m]
  | handle ctx h =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    sorry
  | handler M' hdlCtx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [hdlContext_fill_pn Γ hdlCtx m]

theorem hdlContext_fill_pn (Γ : Choreo.TyCtx) (hdlCtx : HdlContext) (m : Choreo.Choreo) :
  pnCHandler Γ (hdlCtx.fill m) = hdlCtx.pn Γ ∪ pnChoreo (hdlCtx.binders ++ Γ) m := by
  cases hdlCtx with
  | eff eff tx tk ctx tr body_ret =>
    simp [HdlContext.binders, HdlContext.fill, HdlContext.pn, pnCHandler]
    rw [context_fill_pn (tk :: tx :: Γ) ctx m]
    sorry
  | ret eff tx tk body_eff tr ctx =>
    simp [HdlContext.binders, HdlContext.fill, HdlContext.pn, pnCHandler]
    rw [context_fill_pn (tr :: Γ) ctx m]

end

mutual
theorem lem_proj_modularity
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (C : Context)
    (M1 M2 : Choreo.Choreo) (p : PName)
    -- (hTyped1 : TypedC F D Θ Γ (C.fill M1) T ē)
    -- (hTyped2 : TypedC F D Θ Γ (C.fill M2) T ē)
    (h1 : p ∉ pnChoreo (C.binders ++ Γ) M1) (h2 : p ∉ pnChoreo (C.binders ++ Γ) M2)
    (hP1 : ProjChoreo F D p Γ (C.fill M1) P1)
    (hP2 : ProjChoreo F D p Γ (C.fill M2) P2) :
    P1 = P2:= by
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
        rw [lem_proj_modularity F D Γ ctx' M1 M2 p h1 h2 hM1 hM2]
      | select_receiver Γ _ l _ PM2 hpq hM2 => contradiction
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 => contradiction
    | select_receiver Γ _ l _ PM hpq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 hpq hM2 => contradiction
      | select_receiver Γ _ l _ PM2 _ hM2 =>
        rw [lem_proj_modularity F D Γ ctx' M1 M2 _ h1 h2 hM1 hM2]
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 => contradiction
    | select_obs Γ _ _ _ _ PM hp hq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 hpq hM2 => contradiction
      | select_receiver Γ _ l _ PM2 hpq hM2 => contradiction
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 =>
        rw [lem_proj_modularity F D Γ ctx' M1 M2 _ h1 h2 hM1 hM2]
  | appL C' M' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | app_in Γ M' _ PM1 PM'1 hp hM1 hM'1 =>
      cases hP2 with
      | app_in Γ _ _ PM2 PM'2 hp hM2 hM'2 =>
        simp [context_fill_pn] at hp
        rw [lem_proj_modularity F D Γ C' M1 M2 p h1 h2 hM1 hM2]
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
  | _ => sorry

    -- have hPBot := ProjChoreo.select_sender _ p q _ _ _ l _ _ hTyped1 hP
    -- obtain ⟨rfl⟩ := ProjChoreo.inj_eq hP hPBot
    -- exact (lem_proj_bot F D Γ M2 p hTyped2).mpr h2
    -- · sorry

end

-- ─── §5.2 Lemma 5: Projection of answering contexts ─────────────────────────

theorem lem_proj_ansCtx_out
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx) (M : Choreo.Choreo)
    (h    : r ∉ a.pn Γ)
    (PaM PM : Network.Proc)
    (hPaM : ProjChoreo F D r Γ (a.fill M) PaM)
    (hPM  : ProjChoreo F D r (a.binders ++ Γ) M PM) :
    PaM = PM := by
  sorry

theorem lem_proj_ansCtx_in
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx) (h : r ∈ a.pn Γ) :
    ∃ (B : Network.EvalCtx),
      ∀ (M' : Choreo.Choreo) (PM' : Network.Proc),
        ProjChoreo F D r Γ M' PM' →
        ProjChoreo F D r Γ (a.fill M') (B.fill PM') := by
  sorry

-- ─── §5.2 Lemma 6: Projection of frames ──────────────────────────────────────

theorem lem_proj_frame_out
    (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (D_n : List Network.ProcDef)
    (Γ : List Choreo.Ty) (M N : Choreo.Choreo) (f : Choreo.Frame) (r : PName)
    (hM  : M = f.fill N)
    (nM  : Network.Proc) (hMProj : ProjChoreo F D_c r Γ M nM) :
    ∃ (nf : Network.Frame),
      nf.boundHandler = (f.boundHandler >>= fun e => projEffect e r) ∧
      ∀ (N' : Choreo.Choreo) (nN' : Network.Proc),
        (hN'Proj : ProjChoreo F D_c r Γ N' nN') →
        (hr      : r ∉ pnChoreo Γ N') →
        ∃ Q, ProjChoreo F D_c r Γ (f.fill N') Q ∧
              ProcSilentSteps D_n (nf.fill nN') Q := by
  sorry

theorem lem_proj_frame_in
    (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (D_n : List Network.ProcDef)
    (Γ : List Choreo.Ty) (M N : Choreo.Choreo) (f : Choreo.Frame) (r : PName)
    (hM  : M = f.fill N)
    (nM  : Network.Proc) (hMProj : ProjChoreo F D_c r Γ M nM) :
    ∃ (nf : Network.Frame),
      nf.boundHandler = (f.boundHandler >>= fun e => projEffect e r) ∧
      ∀ (N' : Choreo.Choreo) (nN' : Network.Proc),
        (hN'Proj : ProjChoreo F D_c r Γ N' nN') →
        (hr      : r ∈ pnChoreo Γ N') →
        ProjChoreo F D_c r Γ (f.fill N') (nf.fill nN') := by
  sorry

-- ─── §5.2 Lemma 7: Projection of evaluation contexts ────────────────────────

theorem lem_proj_evalCtx
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Θ Θ' : PCtx) (Γ : List Choreo.Ty) (T T' : Choreo.Ty) (ē ē' : List Effect)
    (ctx : Choreo.EvalCtx) (r : PName)
    (hCtx : TypedEC F D_c Θ Γ ctx Θ' T T' ē ē') :
    ∃ (netCtx : Network.EvalCtx),
      netCtx.boundHandlers = projEffRow ctx.boundHandlers r ∧
      ∀ (N' : Choreo.Choreo),
        (r ∈ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), ProjChoreo F D_c r Γ N' PN' →
            ProjChoreo F D_c r Γ (ctx.fill N') (netCtx.fill PN')) ∧
        (r ∉ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), ProjChoreo F D_c r Γ N' PN' →
            ∃ Q, ProjChoreo F D_c r Γ (ctx.fill N') Q ∧
                 ProcSilentSteps D_n (netCtx.fill PN') Q) := by
  sorry

-- ─── §5.2 Lemma 8: Distinct-process context projection ───────────────────────

theorem lem_proj_distinct
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Θ Θ' : PCtx) (Γ : List Choreo.Ty) (T T' : Choreo.Ty) (ē ē' : List Effect)
    (ctx : Choreo.EvalCtx) (p r : PName)
    (hne  : p ≠ r)
    (hCtx : TypedEC F D_c Θ Γ ctx Θ' T T' ē ē') :
    ∃ (netCtx : Network.EvalCtx),
      ∀ (N' : Choreo.Choreo),
        (p ∈ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), ProjChoreo F D_c r Γ N' PN' →
            ProjChoreo F D_c r Γ (ctx.fill N') (netCtx.fill PN')) ∧
        (p ∉ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), ProjChoreo F D_c r Γ N' PN' →
            ∃ Q, ProjChoreo F D_c r Γ (ctx.fill N') Q ∧
                 ProcSilentSteps D_n (netCtx.fill PN') Q) := by
  sorry

-- ─── §5.2 Lemma 9: Redex maps to redex ──────────────────────────────────────

theorem lem_proj_redex_to_redex
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Γ : List Choreo.Ty) (Δ : Choreo.Choreo) (r : PName)
    (hRed    : ∃ lbl Δ', Choreo.ChoreoRed F D_c Γ Δ lbl Δ' ∧ lbl ≠ .norm)
    (hNotApp : ∀ v M, Δ ≠ .app (.val v) M)
    (Pδ : Network.Proc) (hPδ : ProjChoreo F D_c r Γ Δ Pδ) :
    ∃ (lbl : Network.PLabel) (δ' : Network.Proc),
      Network.ProcStep D_n Pδ lbl δ' := by
  sorry

end Choreff
