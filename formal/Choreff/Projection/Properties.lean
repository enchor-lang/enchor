import Choreff.Projection.Defs
import Choreff.Choreo.Properties
import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Prophecy.Defs

-- Properties of Projection (§5.2 of choreo-par.lyx).
--
-- Convention: F D are the global effect/process signatures shared throughout.
-- Every ProjChoreo/ProjVal constructor carries a TypedC hypothesis internally,
-- so theorem statements no longer need a separate TypedC hypothesis — it is
-- extracted by case-analysis on the projection derivation.

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx Steppable)
open Network  (ProcRed PLabel Proc)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx)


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

-- ─── Projection commutes with shifting ───────────────────────────────────────
--
-- Weakening a projection by a block of binders: if `M` projects to `P` in `Γ₁ ++ Γ`
-- then `M` shifted past `Δ` projects to `P` shifted past `Δ` in `Γ₁ ++ Δ ++ Γ`.
-- Needed wherever a choreography reduction moves a term under a binder without
-- changing it — notably `ChoreoRed.commute`, whose contractum contains
-- `shiftFrame 0 𝒜.binderCount ℱ`.  The `_nil` corollaries at the end (`Γ₁ = []`)
-- are the instances that use has.

section ProjShift

open Choreo (Ty Val Choreo CHandler pnVal pnChoreo pnCHandler
  shiftVal shiftChoreo shiftCHandler)



-- ─── Context insertion does not change a de Bruijn lookup ────────────────────

theorem Choreo.getElem?_ctx_insert (Γ₁ Δ Γ : List Choreo.Ty) (i : Nat) :
    (Γ₁ ++ Δ ++ Γ)[if i < Γ₁.length then i else i + Δ.length]? = (Γ₁ ++ Γ)[i]? := by
  by_cases h : i < Γ₁.length
  · rw [if_pos h]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left h,
      List.getElem?_append_left h]
  · rw [if_neg h]
    simp only [Nat.not_lt] at h
    rw [List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by omega)]
    simp only [List.length_append]
    congr 1
    omega



-- ─── `pn` is invariant under shifting into an extended context ───────────────

mutual

theorem Choreo.pnVal_shift (Δ Γ : List Ty) : ∀ (v : Val) (Γ₁ : List Ty),
    pnVal (Γ₁ ++ Δ ++ Γ) (shiftVal Γ₁.length Δ.length v) = pnVal (Γ₁ ++ Γ) v
  | .var i, Γ₁ => by
      simp only [shiftVal, pnVal, Choreo.getElem?_ctx_insert]
  | .lam t body, Γ₁ => by
      have h := Choreo.pnChoreo_shift Δ Γ body (t :: Γ₁)
      simp only [List.length_cons, List.cons_append] at h ⊢
      simp only [shiftVal, pnVal, h]
  | .com _ _, _ => rfl
  | .const _ _, _ => rfl

theorem Choreo.pnChoreo_shift (Δ Γ : List Ty) : ∀ (M : Choreo) (Γ₁ : List Ty),
    pnChoreo (Γ₁ ++ Δ ++ Γ) (shiftChoreo Γ₁.length Δ.length M) = pnChoreo (Γ₁ ++ Γ) M
  | .val v, Γ₁ => by simp only [shiftChoreo, pnChoreo, Choreo.pnVal_shift Δ Γ v Γ₁]
  | .app v m, Γ₁ => by
      simp only [shiftChoreo, pnChoreo, Choreo.pnVal_shift Δ Γ v Γ₁, Choreo.pnChoreo_shift Δ Γ m Γ₁]
  | .letIn t m1 m2, Γ₁ => by
      have h := Choreo.pnChoreo_shift Δ Γ m2 (t :: Γ₁)
      simp only [List.length_cons, List.cons_append] at h ⊢
      simp only [shiftChoreo, pnChoreo, Choreo.pnChoreo_shift Δ Γ m1 Γ₁, h]
  | .ite q m1 m2 m3, Γ₁ => by
      simp only [shiftChoreo, pnChoreo, Choreo.pnChoreo_shift Δ Γ m1 Γ₁,
        Choreo.pnChoreo_shift Δ Γ m2 Γ₁, Choreo.pnChoreo_shift Δ Γ m3 Γ₁]
  | .select _ _ _ m, Γ₁ => by simp only [shiftChoreo, pnChoreo, Choreo.pnChoreo_shift Δ Γ m Γ₁]
  | .handle m h, Γ₁ => by
      simp only [shiftChoreo, pnChoreo, Choreo.pnChoreo_shift Δ Γ m Γ₁, Choreo.pnCHandler_shift Δ Γ h Γ₁]
  | .raise _ v, Γ₁ => by simp only [shiftChoreo, pnChoreo, Choreo.pnVal_shift Δ Γ v Γ₁]
  | .call _ _, _ => rfl

theorem Choreo.pnCHandler_shift (Δ Γ : List Ty) : ∀ (h : CHandler) (Γ₁ : List Ty),
    pnCHandler (Γ₁ ++ Δ ++ Γ) (shiftCHandler Γ₁.length Δ.length h) = pnCHandler (Γ₁ ++ Γ) h
  | .mk eff tx tk be tr br, Γ₁ => by
      have he := Choreo.pnChoreo_shift Δ Γ be (tk :: tx :: Γ₁)
      have hr := Choreo.pnChoreo_shift Δ Γ br (tr :: Γ₁)
      simp only [List.length_cons, List.cons_append] at he hr ⊢
      have e2 : Γ₁.length + 1 + 1 = Γ₁.length + 2 := by omega
      rw [e2] at he
      simp only [shiftCHandler, pnCHandler, he, hr]

end



-- ─── `MergeProc` survives shifting ───────────────────────────────────────────

theorem Network.shiftBrs_map_eq (c d : Nat) : ∀ (brs : List (BrLabel × Network.Proc)),
    Network.shiftBrs c d brs = brs.map (fun b => (b.1, Network.shiftProc c d b.2))
  | [] => rfl
  | (_, _) :: rest => by simp [Network.shiftBrs, Network.shiftBrs_map_eq c d rest]

theorem MergeProc.shift (c d : Nat) {P1 P2 P : Network.Proc} (h : MergeProc P1 P2 P) :
    MergeProc (Network.shiftProc c d P1) (Network.shiftProc c d P2)
      (Network.shiftProc c d P) := by
  cases h with
  | merge_bot => exact .merge_bot
  | merge_offer bs1 bs2 q hne1 hne2 hDisj =>
      simp only [Network.shiftProc, Network.shiftBrs_map_eq, List.map_append]
      refine .merge_offer _ _ q (by simpa using hne1) (by simpa using hne2) ?_
      simpa [labelsDisjoint, List.map_map, Function.comp] using hDisj



variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {p : PName}
  {Γ : List Choreo.Ty}

theorem Choreo.shiftCHandler_eff (c d : Nat) (h : Choreo.CHandler) :
    (Choreo.shiftCHandler c d h).eff = h.eff := by
  cases h; rfl

theorem Network.shiftProc_comm_zero (c d : Nat) (P : Network.Proc) :
    Network.shiftProc (c + 1) d (Network.shiftProc 0 1 P)
      = Network.shiftProc 0 1 (Network.shiftProc c d P) := by
  have h := Network.shift_comm_proc c d 1 0 P
  simpa using h.symm

mutual

theorem ProjVal.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {V : Choreo.Val} {v : Network.Val},
      ProjVal F D hWFF hWFD p (Γ₁ ++ Γ) V v →
      ProjVal F D hWFF hWFD p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftVal Γ₁.length Δ.length V) (Network.shiftVal Γ₁.length Δ.length v)
  | Γ₁, _, _, .var_in _ i hLookup hp => by
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .var_in _ _ (by rw [Choreo.getElem?_ctx_insert]; exact hLookup) hp
  | Γ₁, _, _, .var_bot _ i hLookup hp => by
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .var_bot _ _ (by rw [Choreo.getElem?_ctx_insert]; exact hLookup) hp
  | Γ₁, _, _, .lam_in _ T body bodyP hp hb => by
      have hb' := ProjChoreo.shift Δ (T :: Γ₁) hb
      have hpn := Choreo.pnChoreo_shift Δ Γ body (T :: Γ₁)
      simp only [List.length_cons, List.cons_append] at hb' hpn ⊢
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .lam_in _ T _ _ (by rw [hpn]; exact hp) hb'
  | Γ₁, _, _, .lam_bot _ T body bodyP hp hb => by
      have hb' := ProjChoreo.shift Δ (T :: Γ₁) hb
      have hpn := Choreo.pnChoreo_shift Δ Γ body (T :: Γ₁)
      simp only [List.length_cons, List.cons_append] at hb' hpn ⊢
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .lam_bot _ T _ _ (by rw [hpn]; exact hp) hb'
  | Γ₁, _, _, .com_send _ q hpq => by exact .com_send _ q hpq
  | Γ₁, _, _, .com_recv _ q hpq => by exact .com_recv _ q hpq
  | Γ₁, _, _, .com_bot _ q r hq hr => by exact .com_bot _ q r hq hr
  | Γ₁, _, _, .const_in _ c => by exact .const_in _ c
  | Γ₁, _, _, .const_bot _ q c h => by exact .const_bot _ q c h

theorem ProjChoreo.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {M : Choreo.Choreo} {P : Network.Proc},
      ProjChoreo F D hWFF hWFD p (Γ₁ ++ Γ) M P →
      ProjChoreo F D hWFF hWFD p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftChoreo Γ₁.length Δ.length M) (Network.shiftProc Γ₁.length Δ.length P)
  | Γ₁, _, _, .val _ v vP hv => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .val _ _ _ (ProjVal.shift Δ Γ₁ hv)
  | Γ₁, _, _, .app_in _ V M v P hp h1 h2 => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .app_in _ _ _ _ _
        (by rw [Choreo.pnVal_shift Δ Γ V Γ₁, Choreo.pnChoreo_shift Δ Γ M Γ₁]; exact hp)
        (ProjVal.shift Δ Γ₁ h1) (ProjChoreo.shift Δ Γ₁ h2)
  | Γ₁, _, _, .app_bot _ V M v P hp h1 h2 => by
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftVal]
      exact .app_bot _ _ _ _ _
        (by rw [Choreo.pnVal_shift Δ Γ V Γ₁, Choreo.pnChoreo_shift Δ Γ M Γ₁]; exact hp)
        (ProjVal.shift Δ Γ₁ h1) (ProjChoreo.shift Δ Γ₁ h2)
  | Γ₁, _, _, .letIn_in _ T M1 M2 P1 P2 hp h1 h2 => by
      have h2' := ProjChoreo.shift Δ (T :: Γ₁) h2
      simp only [List.length_cons, List.cons_append] at h2'
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftVal]
      exact .letIn_in _ T _ _ _ _
        (by rw [Choreo.pnChoreo_shift Δ Γ M1 Γ₁]; exact hp) (ProjChoreo.shift Δ Γ₁ h1) h2'
  | Γ₁, _, _, .letIn_obs _ T M1 M2 P2 hp h2 => by
      have h2' := ProjChoreo.shift Δ (T :: Γ₁) h2
      simp only [List.length_cons, List.cons_append, Network.shiftProc_comm_zero] at h2'
      simp only [Choreo.shiftChoreo]
      exact .letIn_obs _ T _ _ _ (by rw [Choreo.pnChoreo_shift Δ Γ M1 Γ₁]; exact hp) h2'
  | Γ₁, _, _, .ite_owner _ M M1 M2 PM PM1 PM2 hM hM1 hM2 => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .ite_owner _ _ _ _ _ _ _ (ProjChoreo.shift Δ Γ₁ hM)
        (ProjChoreo.shift Δ Γ₁ hM1) (ProjChoreo.shift Δ Γ₁ hM2)
  | Γ₁, _, _, .ite_obs_in _ M M1 M2 PM PM1 PM2 merged hpM q hpq hM hM1 hM2 hMerge => by
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftVal,
        Network.shiftProc_comm_zero]
      exact .ite_obs_in _ _ _ _ _ _ _ _
        (by rw [Choreo.pnChoreo_shift Δ Γ M Γ₁]; exact hpM) q hpq
        (ProjChoreo.shift Δ Γ₁ hM) (ProjChoreo.shift Δ Γ₁ hM1) (ProjChoreo.shift Δ Γ₁ hM2)
        (MergeProc.shift Γ₁.length Δ.length hMerge)
  | Γ₁, _, _, .ite_obs_out _ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge => by
      simp only [Choreo.shiftChoreo]
      exact .ite_obs_out _ _ _ _ _ _ _
        (by rw [Choreo.pnChoreo_shift Δ Γ M Γ₁]; exact hpM) q hpq
        (ProjChoreo.shift Δ Γ₁ hM1) (ProjChoreo.shift Δ Γ₁ hM2)
        (MergeProc.shift Γ₁.length Δ.length hMerge)
  | Γ₁, _, _, .select_sender _ q l M PM hpq hM => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .select_sender _ q l _ _ hpq (ProjChoreo.shift Δ Γ₁ hM)
  | Γ₁, _, _, .select_receiver _ q l M PM hpq hM => by
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftBrs]
      exact .select_receiver _ q l _ _ hpq (ProjChoreo.shift Δ Γ₁ hM)
  | Γ₁, _, _, .select_obs _ q r l M PM hpq hpr hM => by
      simp only [Choreo.shiftChoreo]
      exact .select_obs _ q r l _ _ hpq hpr (ProjChoreo.shift Δ Γ₁ hM)
  | Γ₁, _, _, .handle_in _ M h PM nh hps hM hh => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .handle_in _ _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
        (ProjChoreo.shift Δ Γ₁ hM) (ProjHandlerInScope.shift Δ Γ₁ hh)
  | Γ₁, _, _, .handle_handler _ M h PM fixProc hps hpn hM hh => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .handle_handler _ _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
        (by rw [Choreo.pnChoreo_shift Δ Γ M Γ₁, Choreo.pnCHandler_shift Δ Γ h Γ₁]; exact hpn)
        (ProjChoreo.shift Δ Γ₁ hM) (ProjHandlerOutOfScope.shift Δ Γ₁ hh)
  | Γ₁, _, _, .handle_bot _ M h hps hpn => by
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftVal]
      exact .handle_bot _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
        (by rw [Choreo.pnChoreo_shift Δ Γ M Γ₁, Choreo.pnCHandler_shift Δ Γ h Γ₁]; exact hpn)
  | Γ₁, _, _, .raise_in _ eff e V v hE hv => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .raise_in _ eff e _ _ hE (ProjVal.shift Δ Γ₁ hv)
  | Γ₁, _, _, .raise_bot _ eff V hE hp => by
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftVal]
      exact .raise_bot _ eff _ hE (by rw [Choreo.pnVal_shift Δ Γ V Γ₁]; exact hp)
  | Γ₁, _, _, .call_in _ f ps i h => by exact .call_in _ f ps i h
  | Γ₁, _, _, .call_bot _ f ps h => by exact .call_bot _ f ps h

theorem ProjHandlerInScope.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {h : Choreo.CHandler} {nh : Network.Handler},
      ProjHandlerInScope F D hWFF hWFD p (Γ₁ ++ Γ) h nh →
      ProjHandlerInScope F D hWFF hWFD p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftCHandler Γ₁.length Δ.length h) (Network.shiftHandler Γ₁.length Δ.length nh)
  | Γ₁, _, _, .mk _ eff tx tk tr be br eff' bodyEff bodyRet hE hBe hBr => by
      have hBe' := ProjChoreo.shift Δ (tk :: tx :: Γ₁) hBe
      have hBr' := ProjChoreo.shift Δ (tr :: Γ₁) hBr
      simp only [List.length_cons, List.cons_append] at hBe' hBr'
      rw [show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at hBe'
      simp only [Choreo.shiftCHandler, Network.shiftHandler]
      exact .mk _ eff tx tk tr _ _ eff' _ _ hE hBe' hBr'

theorem ProjHandlerOutOfScope.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {h : Choreo.CHandler} {fp : Network.Val},
      ProjHandlerOutOfScope F D hWFF hWFD p (Γ₁ ++ Γ) h fp →
      ProjHandlerOutOfScope F D hWFF hWFD p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftCHandler Γ₁.length Δ.length h) (Network.shiftVal Γ₁.length Δ.length fp)
  | Γ₁, _, _, .mk _ eff tx tk tr be br bodyEff bodyRet merged hBe hBr hM => by
      have hBe' := ProjChoreo.shift Δ (tk :: tx :: Γ₁) hBe
      have hBr' := ProjChoreo.shift Δ (tr :: Γ₁) hBr
      simp only [List.length_cons, List.cons_append] at hBe' hBr'
      rw [show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at hBe'
      -- the merge lives three binders in (`fix` adds 2, the inner `λ` one more)
      have e1 : ∀ X : Network.Proc,
          Network.shiftProc (Γ₁.length + 3) Δ.length (Network.shiftProc 2 1 X)
            = Network.shiftProc 2 1 (Network.shiftProc (Γ₁.length + 2) Δ.length X) := by
        intro X
        have h := Network.shift_comm_proc Γ₁.length Δ.length 1 2 X
        rw [show Γ₁.length + 2 + 1 = Γ₁.length + 3 from by omega] at h
        exact h.symm
      have e2 : ∀ X : Network.Proc,
          Network.shiftProc (Γ₁.length + 3) Δ.length
              (Network.shiftProc 0 1 (Network.shiftProc 1 1 X))
            = Network.shiftProc 0 1 (Network.shiftProc 1 1
                (Network.shiftProc (Γ₁.length + 1) Δ.length X)) := by
        intro X
        have h1 := Network.shift_comm_proc Γ₁.length Δ.length 1 1 X
        have h2 := Network.shift_comm_proc (Γ₁.length + 2) Δ.length 1 0
          (Network.shiftProc 1 1 X)
        rw [show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at h1
        simp only [Nat.add_zero] at h2
        rw [show Γ₁.length + 2 + 1 = Γ₁.length + 3 from by omega] at h2
        rw [h1, ← h2]
      have hM' := MergeProc.shift (Γ₁.length + 3) Δ.length hM
      rw [e1, e2] at hM'
      simp only [Choreo.shiftCHandler, Network.shiftVal, Network.shiftProc]
      exact .mk _ eff tx tk tr _ _ _ _ _ hBe' hBr' hM'

end



-- The instances actually used downstream: weakening a projection by a block of
-- binders pushed in at the *front* of the context (`Γ₁ = []`), which is what a
-- Choreo `AnsCtx` does to the frame it commutes past.

theorem ProjVal.shift_nil (Δ : List Choreo.Ty) {V : Choreo.Val} {v : Network.Val}
    (h : ProjVal F D hWFF hWFD p Γ V v) :
    ProjVal F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.shiftVal 0 Δ.length V) (Network.shiftVal 0 Δ.length v) := by
  simpa using ProjVal.shift Δ [] h

theorem ProjChoreo.shift_nil (Δ : List Choreo.Ty) {M : Choreo.Choreo} {P : Network.Proc}
    (h : ProjChoreo F D hWFF hWFD p Γ M P) :
    ProjChoreo F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.shiftChoreo 0 Δ.length M) (Network.shiftProc 0 Δ.length P) := by
  simpa using ProjChoreo.shift Δ [] h

theorem ProjHandlerInScope.shift_nil (Δ : List Choreo.Ty)
    {h : Choreo.CHandler} {nh : Network.Handler}
    (hh : ProjHandlerInScope F D hWFF hWFD p Γ h nh) :
    ProjHandlerInScope F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.shiftCHandler 0 Δ.length h) (Network.shiftHandler 0 Δ.length nh) := by
  simpa using ProjHandlerInScope.shift Δ [] hh

theorem ProjHandlerOutOfScope.shift_nil (Δ : List Choreo.Ty)
    {h : Choreo.CHandler} {fp : Network.Val}
    (hh : ProjHandlerOutOfScope F D hWFF hWFD p Γ h fp) :
    ProjHandlerOutOfScope F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.shiftCHandler 0 Δ.length h) (Network.shiftVal 0 Δ.length fp) := by
  simpa using ProjHandlerOutOfScope.shift Δ [] hh


end ProjShift

-- ─── Silent multi-step reduction on processes ─────────────────────────────────

-- (public: the `p ∉ pn` clauses of `lem_proj_frame*` are consumed in `Prophecy/`)
inductive ProcSilentSteps (F: List Network.EffSig) (D : List Network.ProcDef) :
    Network.Proc → Network.Proc → Prop where
  | refl (P : Network.Proc) : ProcSilentSteps F D P P
  | step {P Q R : Network.Proc} :
      Network.ProcStep F D P .silent Q →
      ProcSilentSteps F D Q R →
      ProcSilentSteps F D P R

-- Silent reduction is preserved under wrapping by an arbitrary Network.Frame,
-- since ProcStep (unlike raw ProcRed) is already closed under EvalCtx = List Frame.
theorem ProcSilentSteps.frame_cong {F : List Network.EffSig} {D : List Network.ProcDef}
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

theorem ProcSilentSteps.trans {F : List Network.EffSig} {D : List Network.ProcDef}
    {P Q R : Network.Proc} (h1 : ProcSilentSteps F D P Q) (h2 : ProcSilentSteps F D Q R) :
    ProcSilentSteps F D P R := by
  induction h1 with
  | refl => exact h2
  | step hStep _ ih => exact ProcSilentSteps.step hStep (ih h2)

-- Silent multi-step reduction is preserved under shiftProc, by induction on the
-- chain, using Network.ProcStep_shift for each individual step.
theorem ProcSilentSteps.shift {F : List Network.EffSig} {D : List Network.ProcDef}
    (c d : Nat) {P Q : Network.Proc} (hWFD : Network.WFProcDefs F D) (h : ProcSilentSteps F D P Q) :
    ProcSilentSteps F D (Network.shiftProc c d P) (Network.shiftProc c d Q) := by
  induction h with
  | refl => exact ProcSilentSteps.refl _
  | step hStep _ ih => exact ProcSilentSteps.step (Network.ProcStep_shift hWFD c d hStep) ih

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
    | _ => contradiction
  · intro hp
    cases hP with
    | var_in Γ i hLookup hp' => simp [pnVal, hLookup] at hp; contradiction
    | lam_in Γ t body bodyP hp' hbody => simp [pnVal] at hp; rw [←not_or] at hp; contradiction
    | com_send Γ q => simp [pnVal] at hp
    | com_recv Γ q => simp [pnVal] at hp
    | const_in Γ c => simp [pnVal] at hp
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

lemma lem_proj_bot_val_typed
    (hTyped : TypedC F D Θ Γ (.val V) T ē)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hp : p ∉ pnVal Γ V):
    ProjVal F D hWFF hWFD p Γ V .bot := by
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
    obtain ⟨_, _, _, _, _, hNodup, _, _, hBody⟩ := Choreo.lem_inv_lam hTyped
    simp [pnVal] at hp
    have hBodyProj := lem_proj_bot_typed hBody hWFF hWFD (by simp; exact ⟨hNodup, hΓ⟩) hp.2
    exact ProjVal.lam_bot _ _ _ _ (by rw [not_or]; exact hp) hBodyProj
  | com q r =>
    simp [pnVal] at hp
    exact ProjVal.com_bot _ _ _ hp.1 hp.2
  | const c =>
    simp [pnVal] at hp
    exact ProjVal.const_bot _ _ _ hp

lemma lem_proj_bot_typed
    (hTyped : TypedC F D Θ Γ M T ē)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hp : p ∉ pnChoreo Γ M):
    ProjChoreo F D hWFF hWFD p Γ M (.val .bot) := by
  cases M with
  | val v => exact ProjChoreo.val _ _ _ (lem_proj_bot_val_typed hTyped hWFF hWFD hΓ hp)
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
    obtain ⟨T', ps, hV, hM⟩ := Choreo.lem_inv_app hWFF hWFD hΓ hTyped
    simp [pnChoreo] at hp
    have hV1Proj := lem_proj_bot_val_typed hV hWFF hWFD hΓ hp.1
    have hM2Proj := lem_proj_bot_typed hM hWFF hWFD hΓ hp.2
    exact ProjChoreo.app_bot _ _ _ _ _ (by rw [not_or]; exact hp) hV1Proj hM2Proj
  | letIn T M1 M2 =>
    obtain ⟨hpn, hWFT, hM1, hM2⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hTyped
    simp [pnChoreo] at hp
    have hM2Proj := lem_proj_bot_typed hM2 hWFF hWFD (by simp; exact ⟨hWFT, hΓ⟩) hp.2.2
    exact ProjChoreo.letIn_obs _ _ _ _ _ (by rw [not_or]; exact ⟨hp.1, hp.2.1⟩) hM2Proj
  | ite q M M1 M2 =>
    obtain ⟨hq, hM, hM1, hM2⟩ := Choreo.lem_inv_ite hTyped
    simp [pnChoreo] at hp
    have hM1Proj := lem_proj_bot_typed hM1 hWFF hWFD hΓ hp.2.2.1
    have hM2Proj := lem_proj_bot_typed hM2 hWFF hWFD hΓ hp.2.2.2
    exact ProjChoreo.ite_obs_out _ _ _ _ _ _ _ hp.2.1 _ hp.1 hM1Proj hM2Proj (MergeProc.merge_bot)
  | select q r l M =>
    obtain ⟨hq, hr, hM⟩ := Choreo.lem_inv_sel hTyped
    simp [pnChoreo] at hp
    have hMProj := lem_proj_bot_typed hM hWFF hWFD hΓ hp.2.2
    exact ProjChoreo.select_obs _ _ _ _ _ _ hp.1 hp.2.1 hMProj
  | handle M h =>
    obtain ⟨t, ē₀, qs, rs, sig,
          hSub, hESub, hWFtx, hWFtr, hWFtk, hSig, hName, hSigPs, hLen, hNodup, hT1, hTk, hIn, hTkPn,
          hEffBody, hRetBody, hM⟩ := Choreo.lem_inv_handle hWFF hWFD hΓ hTyped
    cases h with
    | mk eff tx tk effBody tr retBody =>
      simp [Choreo.CHandler.eff, Choreo.CHandler.contVarTy, Choreo.CHandler.effVarTy, Choreo.CHandler.retVarTy,
        Choreo.CHandler.effBody, Choreo.CHandler.retBody] at *
      simp [pnChoreo] at hp
      have hMProj := lem_proj_bot_typed hM hWFF hWFD hΓ hp.1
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
  private def FreeInNVal (j : Nat) : Network.Val → Prop
    | .var i      => i = j
    | .lam _ body => FreeInNProc (j + 1) body
    | .fix _ _ body => FreeInNProc (j + 2) body
    | _           => False
  private def FreeInNProc (j : Nat) : Network.Proc → Prop
    | .val v           => FreeInNVal j v
    | .app P1 P2       => FreeInNProc j P1 ∨ FreeInNProc j P2
    | .ite P1 P2 P3    => FreeInNProc j P1 ∨ FreeInNProc j P2 ∨ FreeInNProc j P3
    | .select _ _ body => FreeInNProc j body
    | .offer _ brs     => FreeInNBrs j brs
    | .handle body h   => FreeInNProc j body ∨ FreeInNHandler j h
    | .raise _ P       => FreeInNProc j P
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
    | .app V M       => FreeInCVal j V ∨ FreeInCChoreo j M
    | .letIn _ M1 M2   => FreeInCChoreo j M1 ∨ FreeInCChoreo (j + 1) M2
    | .ite _ M M1 M2   => FreeInCChoreo j M ∨ FreeInCChoreo j M1 ∨ FreeInCChoreo j M2
    | .select _ _ _ M  => FreeInCChoreo j M
    | .handle M h      => FreeInCChoreo j M ∨ FreeInCCHandler j h
    | .raise _ V       => FreeInCVal j V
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
    | .fix tf ty body, hF => by
        simp only [FreeInNVal] at hF
        simp only [Network.shiftVal, Network.substVal]
        exact congrArg (Network.Val.fix tf ty) (shift_subst_recover_proc (c + 2) w body hF)
    | .send _, _ | .recv _, _ | .const _, _ | .bot, _ => by
        simp [Network.shiftVal, Network.substVal]
  private theorem shift_subst_recover_proc (c : Nat) (w : Network.Val) :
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

theorem lem_shift_subst_recover_proc (c : Nat) (w : Network.Val) (P : Network.Proc)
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
    | fix tf ty body =>
        simp only [Network.shiftVal, FreeInNVal]
        exact fv_shift_proc (c + 2) (j + 2) body (by omega)
    | send _ | recv _ | const _ | bot =>
        simp [Network.shiftVal, FreeInNVal]

  private theorem fv_shift_proc (c j : Nat) (P : Network.Proc) (hjc : c ≤ j) :
      (FreeInNProc (j + 1) (Network.shiftProc c 1 P) ↔ FreeInNProc j P) := by
    cases P with
    | val v =>
        simp only [Network.shiftProc, FreeInNProc]
        exact fv_shift_val c j v hjc
    | raise _ P =>
        simp only [Network.shiftProc, FreeInNProc]
        exact fv_shift_proc c j P hjc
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
  private theorem fv_pnCChoreo (j : Nat) (p : PName) (Γ : List Choreo.Ty)
      (T : Choreo.Ty) (hLookup : Γ[j]? = some T) (hp : p ∈ pnTy T) :
      ∀ M : Choreo.Choreo, FreeInCChoreo j M → p ∈ pnChoreo Γ M
    | .val v, hF => by
        simp only [Choreo.pnChoreo]
        exact fv_pnCVal j p Γ T hLookup hp v hF
    | .raise _ V, hF => by
        simp only [FreeInCChoreo] at hF
        simp only [Choreo.pnChoreo, Finset.mem_union]
        exact Or.inr (fv_pnCVal j p Γ T hLookup hp V hF)
    | .app V M, hF => by
        simp only [FreeInCChoreo, Choreo.pnChoreo, Finset.mem_union] at *
        rcases hF with h | h
        · exact Or.inl (fv_pnCVal j p Γ T hLookup hp V h)
        · exact Or.inr (fv_pnCChoreo j p Γ T hLookup hp M h)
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


  private theorem fv_proj_choreo_fwd {Γ M PM} (hPM : ProjChoreo F D hWFF hWFD p Γ M PM) (j : Nat)
      (hF : FreeInNProc j PM) :
      FreeInCChoreo j M ∧ ∃ T, Γ[j]? = some T ∧ p ∈ pnTy T :=
    match hPM with
    | .val _ v vP hv => by
        simp only [FreeInNProc] at hF
        have ⟨hCV, T, hL, hr⟩ := fv_proj_val_fwd hv j hF
        exact ⟨hCV, T, hL, hr⟩
    | .raise_in _ _ _ V v h hv => by
        simp only [FreeInNProc] at hF
        have ⟨hCV, T, hL, hr⟩ := fv_proj_val_fwd hv j hF
        exact ⟨hCV, T, hL, hr⟩
    | .raise_bot _ _ V h hp => by simp [FreeInNProc, FreeInNVal] at hF
    | .app_in _ V M P1 P2 hp h1 h2 => by
        simp only [FreeInNProc] at hF
        rcases hF with hF1 | hF2
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_val_fwd h1 j hF1
          exact ⟨Or.inl hCF, T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd h2 j hF2
          exact ⟨Or.inr hCF, T, hL, hr⟩
    | .app_bot _ V M P1 P2 hp h1 h2 => by simp [FreeInNProc, FreeInNVal] at hF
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
            rw [fv_shift_proc 2 (j + 2) bodyEff (Nat.le_add_left 2 j),
              fv_shift_proc 0 (j + 2) _ (Nat.zero_le (j + 2)),
              fv_shift_proc 1 (j + 1) _ (Nat.le_add_left 1 j)] at hMerge'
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

-- ─── §5.2 Lemma 4: Modularity ────────────────────────────────────────────────

-- Context: a choreography with a single hole in place of some subexpression.

mutual
inductive Context: Type where
  | nil  : Context
  | sel  : PName → PName → BrLabel → Context → Context -- select p, q l (·)
  -- | appL : Context → Choreo.Choreo → Context -- (·) M
  | appR : Choreo.Val → Context → Context -- V (·)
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
  -- | .appL ctx M', M => .app (ctx.fill M) M'
  | .appR V ctx, M => .app V (ctx.fill M)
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
  -- | .appL ctx M' => ctx.pn Γ ∪ pnChoreo Γ M'
  | .appR V ctx => pnVal Γ V ∪ ctx.pn Γ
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
  -- | .appL ctx _ => ctx.binders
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
  -- | appL ctx M' =>
  --   simp [Context.binders, Context.fill, Context.pn, pnChoreo]
  --   rw [context_fill_pn Γ ctx m]
  --   ac_rfl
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
theorem lem_ctx_pnTy_inner {C : Context}
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hpM1 : p ∉ pnChoreo (C.binders ++ Γ) M1)
    (hpM2 : p ∉ pnChoreo (C.binders ++ Γ) M2)
    -- (Θ1 Θ2 : PCtx) (t1 t2 : Choreo.Ty) (ē1 ē2 : List Effect)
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
    obtain ⟨_, _, hM1'⟩ := Choreo.lem_inv_sel hM1
    obtain ⟨_, _, hM2'⟩ := Choreo.lem_inv_sel hM2
    exact lem_ctx_pnTy_inner hWFF hWFD hΓ
      hpM1 hpM2 hM1' hM2' hp
  | appR M0 ctx =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, hM0_1, _⟩ :=
      Choreo.lem_inv_app hWFF hWFD hΓ hM1
    obtain ⟨_, _, hM0_2, _⟩ :=
      Choreo.lem_inv_app hWFF hWFD hΓ hM2
    have h := Choreo.lem_pnTy_inner_unique hWFF hWFD hΓ hM0_1 hM0_2
    simpa [Choreo.pnTy_inner] using h
  | ite q ctx M1b M2b =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, hMt1, _⟩ :=
      Choreo.lem_inv_ite hM1
    obtain ⟨_, _, hMt2, _⟩ :=
      Choreo.lem_inv_ite hM2
    exact Choreo.lem_pnTy_inner_unique hWFF hWFD hΓ hMt1 hMt2
  | iteL q M_cond ctx M2b =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, hMb1, _⟩ := Choreo.lem_inv_ite hM1
    obtain ⟨_, _, hMb2, _⟩ := Choreo.lem_inv_ite hM2
    exact lem_ctx_pnTy_inner hWFF hWFD hΓ hpM1 hpM2 hMb1 hMb2 hp
  | iteR q M_cond M1b ctx =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, _, _, hMb1⟩ := Choreo.lem_inv_ite hM1
    obtain ⟨_, _, _, hMb2⟩ := Choreo.lem_inv_ite hM2
    exact lem_ctx_pnTy_inner hWFF hWFD hΓ hpM1 hpM2 hMb1 hMb2 hp
  | letL T ctx M0 =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨_, hNodup, _, hM0_1⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hM1
    obtain ⟨_, _, _, hM0_2⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hM2
    exact Choreo.lem_pnTy_inner_unique hWFF hWFD (by simp; exact ⟨hNodup, hΓ⟩) hM0_1 hM0_2
  | letR T M0 ctx =>
    simp only [Context.fill, Context.binders, List.append_assoc, List.singleton_append] at *
    obtain ⟨_, hNodup, _, hMb1⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hM1
    obtain ⟨_, _, _, hMb2⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hM2
    exact lem_ctx_pnTy_inner hWFF hWFD (by simp; exact ⟨hNodup, hΓ⟩) hpM1 hpM2 hMb1 hMb2 hp
  | handle ctx h =>
    simp only [Context.fill, Context.binders] at *
    obtain ⟨t1₀, _, _, _, _, hSub1, _, hWFtx, hWFtr, hWFtk, _, _, _, _, _, _, _, _, _, _, hRet1, _⟩ :=
      Choreo.lem_inv_handle hWFF hWFD hΓ hM1
    obtain ⟨t2₀, _, _, _, _, hSub2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRet2, _⟩ :=
      Choreo.lem_inv_handle hWFF hWFD hΓ hM2
    have heq :=
      Choreo.lem_pnTy_inner_unique hWFF hWFD (by simp; exact ⟨hWFtr, hΓ⟩) hRet1 hRet2
    rw [← Choreo.TySub_pnTy_inner hSub1, ← Choreo.TySub_pnTy_inner hSub2]
    exact heq
  | handler M0 hdlCtx =>
    simp only [Context.fill, Context.binders] at *
    exact lem_hdlCtx_pnTy_inner F D hWFF hWFD hΓ hpM1 hpM2 hM1 hM2 hp

-- Variant for handler contexts: the hole is inside the handler of a `.handle M0 h` expression.
theorem lem_hdlCtx_pnTy_inner {HC : HdlContext}
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hpM1 : p ∉ pnChoreo (HC.binders ++ Γ) M1)
    (hpM2 : p ∉ pnChoreo (HC.binders ++ Γ) M2)
    (hM1 : TypedC F D Θ1 Γ (.handle M0 (HC.fill M1)) t1 ē1)
    (hM2 : TypedC F D Θ2 Γ (.handle M0 (HC.fill M2)) t2 ē2)
    (hp : p ∈ Choreo.pnTy_inner t1) :
    Choreo.pnTy_inner t1 = Choreo.pnTy_inner t2 := by
  cases HC with
  | eff eff0 tx tk ctx tr body_ret =>
    -- Hole is in effBody; retBody = body_ret is fixed for both M1 and M2.
    simp only [HdlContext.fill, HdlContext.binders] at *
    obtain ⟨t1₀, _, _, _, _, hSub1, _, hWFtx, hWFtr, hWFtk , _,  _, _, _, _, _, _, _, _, _, hRet1, _⟩ :=
      Choreo.lem_inv_handle hWFF hWFD hΓ hM1
    obtain ⟨t2₀, _, _, _, _, hSub2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRet2, _⟩ :=
      Choreo.lem_inv_handle hWFF hWFD hΓ hM2
    simp only [Choreo.CHandler.retBody, Choreo.CHandler.retVarTy,
               Choreo.CHandler.contVarTy] at hRet1 hRet2
    have heq :=
      Choreo.lem_pnTy_inner_unique hWFF hWFD (by simp; exact ⟨hWFtr, hΓ⟩) hRet1 hRet2
    rw [← Choreo.TySub_pnTy_inner hSub1, ← Choreo.TySub_pnTy_inner hSub2]
    exact heq
  | ret eff0 tx tk body_eff tr ctx =>
    -- Hole is in retBody = ctx.fill M; recurse via lem_ctx_pnTy_inner on ctx.
    simp only [HdlContext.fill, HdlContext.binders,
               List.append_assoc, List.singleton_append] at *
    obtain ⟨t1₀, _, _, _, _, hSub1, _, hWFtx, hWFtr, hWFtk, _, _, _, _, _, _, _, _, _, _, hRet1, _⟩ :=
      Choreo.lem_inv_handle hWFF hWFD hΓ hM1
    obtain ⟨t2₀, _, _, _, _, hSub2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRet2, _⟩ :=
      Choreo.lem_inv_handle hWFF hWFD hΓ hM2
    simp only [Choreo.CHandler.retBody, Choreo.CHandler.retVarTy,
               Choreo.CHandler.contVarTy] at hRet1 hRet2
    have hp' : p ∈ Choreo.pnTy_inner t1₀ := by rwa [Choreo.TySub_pnTy_inner hSub1]
    have heq := lem_ctx_pnTy_inner hWFF hWFD (by simp; exact ⟨hWFtr, hΓ⟩) hpM1 hpM2 hRet1 hRet2 hp'
    rw [← Choreo.TySub_pnTy_inner hSub1, ← Choreo.TySub_pnTy_inner hSub2]
    exact heq

end

mutual

/-- Projection is modular: if `p ∉ pn(M1)` and `p ∉ pn(M2)`, then plugging
`M1` or `M2` into the same choreography context `C` gives the same
projection for `p`. So `p`'s projected code only depends on the parts of
the choreography that mention `p`. -/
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
  | appR V C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | app_in Γ V' _ vP1 PM'1 hp hV'1 hM'1 =>
      cases hP2 with
      | app_in Γ _ _ vP2 PM'2 hp hV'2 hM'2 =>
        simp [context_fill_pn] at hp
        rw [lem_proj_modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM'1 hM'2]
        rw [ProjVal.inj_eq hV'1 hV'2]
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

-- Project every type in a term context by p.
def projCtx (Γ : List Choreo.Ty) (p : PName) : Network.TyCtx :=
  Γ.map (fun t => projTy t p)

@[simp] theorem projCtx_cons (T : Choreo.Ty) (Γ : List Choreo.Ty) (p : PName) :
    projCtx (T :: Γ) p = projTy T p :: projCtx Γ p := rfl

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

private lemma mem_pnEffRow_iff_network {p : PName} {ē : List Effect} :
    p ∈ Network.pnEffRow ē ↔ ∃ e ∈ ē, p ∈ e.params := by
  simp only [Network.pnEffRow, Network.pnEff]
  rw [mem_foldl_union_effect]
  simp

-- ─── §5.2: Projection never invents participants ─────────────────────────────
--
-- Every process name occurring in a projected network term already occurs in
-- the source choreography. Projecting only ever *erases* participants (a
-- non-participant's projection is `⊥`; `projEffect` drops `p`'s own slot from
-- an effect's parameter list; `call_in` erases `p`'s index from the argument
-- list), so `pn` shrinks along projection.
--
-- Used by `lem_proj_ansCtx_in` to bound the process names of the degenerate
-- frame it produces by those of the answering context it came from.

-- `projEffect` erases the slot at `p`'s first index, keeping every other param.
private lemma projEffect_params_subset {eff e : Effect} {p : PName}
    (h : projEffect eff p = some e) : e.params ⊆ eff.params := by
  obtain ⟨i, -, rfl⟩ := projEffect_eq_some_iff.mp h
  exact (List.eraseIdx_sublist eff.params i).subset

private lemma pnEffRow_projEffRow_subset (ē : List Effect) (p : PName) :
    Network.pnEffRow (projEffRow ē p) ⊆ Choreo.pnEffRow ē := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_pnEffRow_iff_network.mp hx
  obtain ⟨e', he', hproj⟩ := mem_projEffRow_iff.mp he
  exact mem_pnEffRow_iff.mpr ⟨e', he', projEffect_params_subset hproj hxe⟩

private lemma pnTy_projTy_subset : ∀ (T : Choreo.Ty) (p : PName),
    Network.pnTy (projTy T p) ⊆ pnTy T
  | .baseat _ _, _ => by
      simp only [projTy]
      split <;> simp [Network.pnTy]
  | .arrow T1 ps ē T2, p => by
      simp only [projTy]
      split
      · intro x hx
        simp only [Network.pnTy, Finset.mem_union] at hx
        simp only [pnTy, Finset.mem_union]
        rcases hx with (hx | hx) | hx
        · exact Or.inl (Or.inl (Or.inr (pnTy_projTy_subset T1 p hx)))
        · exact Or.inl (Or.inr (pnTy_projTy_subset T2 p hx))
        · exact Or.inr (pnEffRow_projEffRow_subset ē p hx)
      · simp [Network.pnTy]

-- Merging two projections of the same choreography introduces no new names.
private lemma mergeProc_pn_subset {P1 P2 P : Network.Proc} (Δ : Network.TyCtx)
    (h : MergeProc P1 P2 P) :
    Network.pnProc Δ P ⊆ Network.pnProc Δ P1 ∪ Network.pnProc Δ P2 := by
  cases h with
  | merge_bot => simp [Network.pnProc, Network.pnVal]
  | merge_offer bs1 bs2 q _ _ _ =>
      simp only [Network.pnProc, Network.pnBranches_append]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto

mutual

theorem lem_proj_pn_val {Γ V v} (hV : ProjVal F D hWFF hWFD p Γ V v) :
    Network.pnVal (projCtx Γ p) v ⊆ pnVal Γ V := by
  cases hV with
  | var_in  => simp [Network.pnVal]
  | var_bot => simp [Network.pnVal]
  | lam_in Γ T body bodyP _ hb =>
      simp only [Network.pnVal, pnVal]
      exact Finset.union_subset_union (pnTy_projTy_subset T p) (lem_proj_pn_choreo hb)
  | lam_bot => simp [Network.pnVal]
  | com_send Γ q _ => simp [Network.pnVal, pnVal]
  | com_recv Γ q _ => simp [Network.pnVal, pnVal]
  | com_bot => simp [Network.pnVal]
  | const_in => simp [Network.pnVal]
  | const_bot => simp [Network.pnVal]

theorem lem_proj_pn_choreo {Γ M P} (hM : ProjChoreo F D hWFF hWFD p Γ M P) :
    Network.pnProc (projCtx Γ p) P ⊆ pnChoreo Γ M := by
  cases hM with
  | val Γ v vP hv =>
      simp only [Network.pnProc, pnChoreo]
      exact lem_proj_pn_val hv
  | app_in Γ V M P1 P2 _ h1 h2 =>
      simp only [Network.pnProc, pnChoreo]
      exact Finset.union_subset_union (lem_proj_pn_val h1) (lem_proj_pn_choreo h2)
  | app_bot => simp [Network.pnProc, Network.pnVal]
  | raise_in Γ eff e V v h hv =>
      simp only [Network.pnProc, Network.pnEff, pnChoreo, Choreo.pnEff]
      refine Finset.union_subset_union ?_ (lem_proj_pn_val hv)
      intro x hx
      exact List.mem_toFinset.mpr (projEffect_params_subset h (List.mem_toFinset.mp hx))
  | raise_bot => simp [Network.pnProc, Network.pnVal]
  | letIn_in Γ T M1 M2 P1 P2 _ h1 h2 =>
      -- (λ x : T↾p. P2) P1  vs  let x : T = M1 in M2
      simp only [Network.pnProc, Network.pnVal, pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (pnTy_projTy_subset T p hx))
      · exact Or.inr (lem_proj_pn_choreo h2 hx)
      · exact Or.inl (Or.inr (lem_proj_pn_choreo h1 hx))
  | letIn_obs Γ T M1 M2 P2 _ h2 =>
      -- P2 is the projection of M2 *after* a shift; pn is shift- and ctx-invariant.
      intro x hx
      simp only [pnChoreo, Finset.mem_union]
      refine Or.inr (lem_proj_pn_choreo h2 ?_)
      rwa [Network.pnProc_shift, Network.pnProc_ctx_irrel (projCtx (T :: Γ) p) (projCtx Γ p)]
  | ite_owner Γ M M1 M2 PM PM1 PM2 hM hM1 hM2 =>
      simp only [Network.pnProc, pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (Or.inr (lem_proj_pn_choreo hM hx)))
      · exact Or.inl (Or.inr (lem_proj_pn_choreo hM1 hx))
      · exact Or.inr (lem_proj_pn_choreo hM2 hx)
  | ite_obs_in Γ M M1 M2 PM PM1 PM2 merged _ q _ hM hM1 hM2 hMerge =>
      simp only [Network.pnProc, Network.pnVal, Network.pnTy, pnChoreo]
      intro x hx
      simp only [Finset.mem_union, Finset.notMem_empty, false_or] at hx ⊢
      rcases hx with hx | hx
      · rw [Network.pnProc_shift] at hx
        rcases Finset.mem_union.mp (mergeProc_pn_subset _ hMerge hx) with hx | hx
        · exact Or.inl (Or.inr (lem_proj_pn_choreo hM1
            (by rwa [Network.pnProc_ctx_irrel _ (projCtx Γ p)] at hx)))
        · exact Or.inr (lem_proj_pn_choreo hM2
            (by rwa [Network.pnProc_ctx_irrel _ (projCtx Γ p)] at hx))
      · exact Or.inl (Or.inl (Or.inr (lem_proj_pn_choreo hM hx)))
  | ite_obs_out Γ M M1 M2 PM1 PM2 merged _ q _ hM1 hM2 hMerge =>
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases Finset.mem_union.mp (mergeProc_pn_subset _ hMerge hx) with hx | hx
      · exact Or.inl (Or.inr (lem_proj_pn_choreo hM1 hx))
      · exact Or.inr (lem_proj_pn_choreo hM2 hx)
  | select_sender Γ q l M PM _ hM =>
      simp only [Network.pnProc, pnChoreo]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (lem_proj_pn_choreo hM hx)
  | select_receiver Γ q l M PM _ hM =>
      simp only [Network.pnProc, Network.pnBranches, pnChoreo]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (lem_proj_pn_choreo hM hx)
  | select_obs Γ q r l M PM _ _ hM =>
      simp only [pnChoreo]
      exact fun x hx => Finset.mem_union_right _ (lem_proj_pn_choreo hM hx)
  | handle_in Γ M h PM nh _ hM hh =>
      simp only [Network.pnProc, pnChoreo]
      exact Finset.union_subset_union (lem_proj_pn_choreo hM) (lem_proj_pn_hIn hh)
  | handle_handler Γ M h PM fixProc _ _ hM hh =>
      -- (fix …) PM  vs  handle M with h : the fixpoint carries the handler's names
      simp only [Network.pnProc, pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inr (lem_proj_pn_hOut hh hx)
      · exact Or.inl (lem_proj_pn_choreo hM hx)
  | handle_bot => simp [Network.pnProc, Network.pnVal]
  | call_in Γ f ps i h =>
      simp only [Network.pnProc, pnChoreo]
      intro x hx
      exact List.mem_toFinset.mpr
        ((List.eraseIdx_sublist ps i).subset (List.mem_toFinset.mp hx))
  | call_bot => simp [Network.pnProc, Network.pnVal]

theorem lem_proj_pn_hIn {Γ h nh} (hh : ProjHandlerInScope F D hWFF hWFD p Γ h nh) :
    Network.pnHandler (projCtx Γ p) nh ⊆ pnCHandler Γ h := by
  cases hh with
  | mk Γ eff tx tk tr effBody retBody eff' bodyEff bodyRet hEff' hEffBody hRetBody =>
      simp only [Network.pnHandler, Network.pnEff, pnCHandler, Choreo.pnEff]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (List.mem_toFinset.mpr (projEffect_params_subset hEff' (List.mem_toFinset.mp hx)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (pnTy_projTy_subset tx p hx)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (pnTy_projTy_subset tk p hx))))
      · exact Or.inl (Or.inl (Or.inr (lem_proj_pn_choreo hEffBody hx)))
      · exact Or.inl (Or.inr (pnTy_projTy_subset tr p hx))
      · exact Or.inr (lem_proj_pn_choreo hRetBody hx)

theorem lem_proj_pn_hOut {Γ h fp} (hh : ProjHandlerOutOfScope F D hWFF hWFD p Γ h fp) :
    Network.pnVal (projCtx Γ p) fp ⊆ pnCHandler Γ h := by
  cases hh with
  | mk Γ eff tx tk tr effBody retBody bodyEff bodyRet merged hEffBody hRetBody hMerge =>
      -- fp = μ f : tk↾p. λ x : tr↾p. (λ k : tk↾p. merged) (λ y : tx↾p. f ⊥)
      -- `merged` is a merge of *shifted* projections of effBody / retBody, and pn is
      -- invariant under both shifting and change of context.
      have hMergedSub : ∀ Δ, Network.pnProc Δ merged ⊆
          Network.pnProc (projCtx (tk :: tx :: Γ) p) bodyEff ∪
            Network.pnProc (projCtx (tr :: Γ) p) bodyRet := by
        intro Δ y hy
        have hy' := mergeProc_pn_subset Δ hMerge hy
        rw [Network.pnProc_shift, Network.pnProc_shift, Network.pnProc_shift,
          Network.pnProc_ctx_irrel Δ (projCtx (tk :: tx :: Γ) p),
          Network.pnProc_ctx_irrel Δ (projCtx (tr :: Γ) p)] at hy'
        exact hy'
      simp only [Network.pnVal, Network.pnProc, pnCHandler]
      intro x hx
      simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hx ⊢
      rcases hx with (hx | hx) | ((hx | hx) | hx)
      · exact Or.inl (Or.inl (Or.inl (Or.inr (pnTy_projTy_subset tk p hx))))
      · exact Or.inl (Or.inr (pnTy_projTy_subset tr p hx))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (pnTy_projTy_subset tk p hx))))
      · rcases Finset.mem_union.mp (hMergedSub _ hx) with hx | hx
        · exact Or.inl (Or.inl (Or.inr (lem_proj_pn_choreo hEffBody hx)))
        · exact Or.inr (lem_proj_pn_choreo hRetBody hx)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (pnTy_projTy_subset tx p hx)))))

end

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
      B.pn (projCtx Γ r) ⊆ a.pn Γ ∧
      ProjChoreo F D hWFF hWFD r Γ (a.fill M) (B.fill PM) := by
  cases a with
  | letA t M' =>
    simp [AnsCtx.pn] at hpn
    simp [AnsCtx.binders] at hMProj
    cases hProj with
    | letIn_in _ _ _ _ PM1 PM2 _ hM'Proj hM2Proj =>
      refine ⟨DegenerateFrame.lamapp (projTy t r) PM1, ?_, ?_⟩
      · -- pn(λ x : t↾r. •) PM1 = pn(t↾r) ∪ pn(PM1) ⊆ pn(t) ∪ pn(M')
        simp only [DegenerateFrame.pn, AnsCtx.pn]
        exact Finset.union_subset_union (pnTy_projTy_subset t r) (lem_proj_pn_choreo hM'Proj)
      · simp [AnsCtx.fill, DegenerateFrame.fill]
        exact ProjChoreo.letIn_in _ _ _ _ _ _ hpn hM'Proj hMProj
    | letIn_obs => contradiction
  | selA p q l =>
    simp [AnsCtx.pn] at hpn
    simp [AnsCtx.binders] at hMProj
    cases hProj with
    | select_sender _ _ _ _ _ hrq _ =>
      refine ⟨DegenerateFrame.select q l, ?_, ?_⟩
      · simp [DegenerateFrame.pn, AnsCtx.pn]
      · simp [AnsCtx.fill, DegenerateFrame.fill]
        exact ProjChoreo.select_sender _ _ _ _ _ hrq hMProj
    | select_receiver _ _ _ _ _ hrq _ =>
      refine ⟨DegenerateFrame.offer p l, ?_, ?_⟩
      · simp [DegenerateFrame.pn, AnsCtx.pn]
      · simp [AnsCtx.fill, DegenerateFrame.fill]
        exact ProjChoreo.select_receiver _ _ _ _ _ hrq hMProj
    | select_obs _ _ _ _ _ _ hpq hrq hPM => absurd hpn; rw [not_or]; exact ⟨hpq, hrq⟩

-- ─── §5.2 Lemma 6: Projection of frames ──────────────────────────────────────

-- ─── Helper: participant-Nodup of effect rows ────────────────────────────────
--
-- `projEffect` erases only the *first* occurrence of `p` from `eff.params`
-- (via `findIdx?`): if `p` occurred twice, the projected effect would still
-- mention `p`, breaking the "p is excluded from its own projection" property
-- relied on throughout `proj_type_preservation`. Every effect actually
-- introduced by `raise`/`handle` has `Nodup` params by construction (both
-- rules require it directly), but nothing in `Choreo.Ty`'s structure prevents
-- an effect row *merely embedded* inside an arbitrary type (e.g. one pulled
-- opaquely from a term context Γ) from violating it, so this is threaded as
-- an explicit hypothesis rather than derived from `WFEffSigs`/`WFProcDefs`.
-- private def EffRowNodup (ē : List Effect) : Prop := ∀ e ∈ ē, e.params.Nodup

-- If `l.Nodup` and `p` first occurs in `l` at index `i`, `p` cannot occur
-- again elsewhere in `l`, so erasing index `i` removes `p` entirely.
private lemma nodup_eraseIdx_findIdx_not_mem {p : PName} {l : List PName} {i : Nat}
    (hND : l.Nodup) (hi : l.findIdx? (· == p) = some i) :
    p ∉ l.eraseIdx i := by
  obtain ⟨hlt, hpi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  simp only [beq_iff_eq] at hpi
  rw [List.mem_iff_getElem?]
  rintro ⟨j, hj⟩
  rw [List.getElem?_eraseIdx] at hj
  split_ifs at hj with hji
  · have hjlt : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
    have hjval : l[j] = p := by
      have h2 := (List.getElem?_eq_some_iff.mp hj).2
      rw [List.getElem?_eq_getElem hjlt] at hj
      exact Option.some.inj hj
    exact absurd (hND.getElem_inj_iff.mp (hjval.trans hpi.symm)) (by omega)
  · have hj1lt : j + 1 < l.length := (List.getElem?_eq_some_iff.mp hj).1
    have hj1val : l[j + 1] = p := by
      rw [List.getElem?_eq_getElem hj1lt] at hj
      exact Option.some.inj hj
    exact absurd (hND.getElem_inj_iff.mp (hj1val.trans hpi.symm)) (by omega)

-- The core content of the exclusion: projecting an effect whose params are
-- Nodup removes `p` from the result's pn, not just from the surviving Finset
-- union.
private lemma lem_pnEff_projEffect_sub {e e' : Effect} {p : PName}
    (hND : e.params.Nodup) (h : projEffect e p = some e') :
    e'.params.toFinset ⊆ e.params.toFinset \ {p} := by
  obtain ⟨i, hi, rfl⟩ := projEffect_eq_some_iff.mp h
  intro x hx
  simp only [List.mem_toFinset] at hx
  simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset]
  refine ⟨List.eraseIdx_subset hx, ?_⟩
  rintro rfl
  exact nodup_eraseIdx_findIdx_not_mem hND hi hx

-- ─── Helper: projEffRow excludes p (Nodup-conditioned) ───────────────────────

private lemma lem_pnEffRow_projEffRow_sub {ē : List Effect} {p : PName} (hND : Choreo.EffRowNodup ē) :
    Network.pnEffRow (projEffRow ē p) ⊆ Choreo.pnEffRow ē \ {p} := by
  intro x hx
  rw [mem_pnEffRow_iff_network] at hx
  obtain ⟨e', he', hxe'⟩ := hx
  rw [mem_projEffRow_iff] at he'
  obtain ⟨e0, he0, hproj⟩ := he'
  have hsub := lem_pnEff_projEffect_sub (hND e0 he0) hproj
  have hx' := hsub (List.mem_toFinset.mpr hxe')
  simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset] at hx'
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  exact ⟨mem_pnEffRow_iff.mpr ⟨e0, he0, hx'.1⟩, hx'.2⟩

-- ─── Helper: projTy returns .bot when p is not in pnTy ───────────────────────

-- (public: also used by `Prophecy/Projection.lean`)
lemma projTy_bot_of_not_mem : ∀ {t : Choreo.Ty} {p : PName},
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
-- private lemma projEffRow_eq_filterMap {ē : List Effect} {r : PName} :
--     projEffRow ē r = ē.filterMap (projEffect · r) := by
--   simp only [projEffRow]
--   suffices ∀ acc,
--       ē.foldl (fun a e => match projEffect e r with | some e' => a ++ [e'] | none => a) acc
--       = acc ++ ē.filterMap (projEffect · r) by simpa using this []
--   induction ē with
--   | nil => simp
--   | cons e es ih =>
--     intro acc; simp only [List.foldl_cons, List.filterMap_cons]
--     cases projEffect e r with
--     | none   => simp [ih]
--     | some e' => simp [ih, List.append_assoc]

-- Network.EvalCtx.boundHandlers distributes over ++ (it's really a filterMap).
private lemma Network.EvalCtx.boundHandlers_append (l1 : Network.EvalCtx) (f : Network.Frame) :
    (l1 ++ [f]).boundHandlers = l1.boundHandlers ++ f.boundHandler := by
  induction l1 with
  | nil => cases f <;> simp [Network.EvalCtx.boundHandlers, Network.Frame.boundHandler]
  | cons hd tl ih => cases hd <;> simp [Network.EvalCtx.boundHandlers, ih]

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

theorem lem_proj_frame {f : Choreo.Frame}
    -- (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c) (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (F_n : List Network.EffSig) (D_n : List Network.ProcDef)
    -- (Γ : List Choreo.Ty) (f : Choreo.Frame) (r : PName)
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
  | appR V =>
    simp [Frame.fill] at hProj
    cases hProj with
    | app_in _ _ _ vP PM hr hVProj hMProj =>
      -- cases hVProj with
      -- | val _ _ vP hVProj =>
        exists .appR vP
        simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
        intros N nfN Θ' t ē hTypedN hfNProj
        simp [Choreo.Frame.fill] at hfNProj
        cases hfNProj with
        | app_in _ _ _ PV' PM' hr' hVProj' hMProj' =>
          -- cases hVProj' with
          -- | val _ _ vP' hVProj' =>
            rw [ProjVal.inj_eq hVProj hVProj']
            refine ⟨PM', hMProj', ?_, ?_⟩
            · intro hIn
              simp [Network.Frame.fill]
            · intro hNotIn
              simp [Network.Frame.fill]
              exact ProcSilentSteps.refl _
        | app_bot _ _ _ PV' PM' hr' hVProj' hMProj' =>
          -- cases hVProj' with
          -- | val _ _ vP' hVProj' =>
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
    | app_bot _ _ _ vP PM hr hVProj hMProj =>
      -- cases hVProj with
      -- | val _ _ vP hVProj =>
        exists .appR vP
        simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
        intros N nfN Θ' t ē hTypedN hfNProj
        simp [not_or] at hr
        obtain ⟨rfl⟩ := (lem_proj_bot_val hVProj).mpr hr.1
        obtain ⟨rfl⟩ := (lem_proj_bot hMProj).mpr hr.2
        cases hfNProj with
        | app_in _ _ _ PV' PM' hr' hVProj' hMProj' =>
          -- cases hVProj' with
          -- | val _ _ vP' hVProj' =>
            rw [ProjVal.inj_eq hVProj hVProj']
            refine ⟨PM', hMProj', ?_, ?_⟩
            · intro hIn; simp [Network.Frame.fill]
            · intro hNotIn; simp [Network.Frame.fill]; exact ProcSilentSteps.refl _
        | app_bot _ _ _ PV' PM' hr' hVProj' hMProj' =>
          -- cases hVProj' with
          -- | val _ _ vP' hVProj' =>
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
        refine ⟨Network.Proc.val Network.Val.bot, lem_proj_bot_typed hTypedN hWFF hWFD hΓ hpM', ?_, ?_⟩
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
        refine ⟨Network.Proc.val Network.Val.bot, lem_proj_bot_typed hTypedN hWFF hWFD hΓ hpM', ?_, ?_⟩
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
        refine ⟨_, lem_proj_bot_typed hTypedN hWFF hWFD hΓ hp'.2, ?_, ?_⟩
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
        refine ⟨_, lem_proj_bot_typed hTypedN hWFF hWFD hΓ hp'.2, ?_, ?_⟩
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
        refine ⟨_, lem_proj_bot_typed hTypedN hWFF hWFD hΓ hpn'.1, ?_, ?_⟩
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
              have hRed1 := @Network.ProcRed.pFix F_n D_n (projTy tk r) (projTy tr r)  ((Proc.val (Network.Val.lam (projTy tk r) (Proc.val Network.Val.bot))).app
                (Proc.val
                  (Network.Val.lam (projTy tx r) ((Proc.val (Network.Val.var 2)).app (Proc.val Network.Val.bot)))))
                Network.Val.bot
              simp [Network.substProc, Network.substVal] at hRed1
              have hRed2 := @Network.ProcRed.pApp F_n D_n (projTy tk r) (Network.Proc.val (Network.Val.bot))
              simp [Network.substProc, Network.substVal] at hRed2
              exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed1) (ProcSilentSteps.step (Network.ProcStep.ofRed (hRed2 _)) (ProcSilentSteps.refl _))
    | handle_bot _ _ _ hps hpn =>
      exists .appR (Network.Val.fix (Network.Ty.bot) (Network.Ty.bot)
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
              exact ⟨projTy_bot_of_not_mem hpn.2.2.2.1, projTy_bot_of_not_mem hpn.2.2.2.2.2.1,
                ⟨projTy_bot_of_not_mem hpn.2.2.2.1, rfl⟩, projTy_bot_of_not_mem hpn.2.2.1⟩
        · intro hNotIn; contradiction
      | handle_bot _ _ _ hps' hpn' =>
        simp at hpn'
        refine ⟨_, lem_proj_bot_typed hTypedN hWFF hWFD hΓ hpn'.1, ?_, ?_⟩
        · intro hIn; absurd hIn; exact hpn'.1
        · intro hNotIn
          simp [Network.Frame.fill]
          have hRed1 := @Network.ProcRed.pFix F_n D_n Network.Ty.bot Network.Ty.bot
            ((Proc.val (Network.Val.lam Network.Ty.bot (Proc.val Network.Val.bot))).app
            (Proc.val
              (Network.Val.lam Network.Ty.bot ((Proc.val (Network.Val.var 2)).app (Proc.val Network.Val.bot)))))
            Network.Val.bot
          simp [Network.substProc, Network.substVal] at hRed1
          have hRed2 := @Network.ProcRed.pApp F_n D_n Network.Ty.bot (Network.Proc.val (Network.Val.bot))
          simp [Network.substProc, Network.substVal] at hRed2
          exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed1) (ProcSilentSteps.step (Network.ProcStep.ofRed (hRed2 _)) (ProcSilentSteps.refl _))

-- When `p` is outside the handler entirely, the out-of-scope projection is the
-- canonical all-⊥ fixpoint: every body projects to ⊥, so the merge is ⊥ and all
-- three type annotations are ⊥.
theorem projHandlerOutOfScope_bot {Γ' : List Choreo.Ty} {h' : Choreo.CHandler}
    {fp : Network.Val}
    (hh : ProjHandlerOutOfScope F D hWFF hWFD p Γ' h' fp)
    (hpc : p ∉ Choreo.pnCHandler Γ' h') :
    fp = .fix .bot .bot ((Proc.val (.lam .bot (Proc.val .bot))).app
      (Proc.val (.lam .bot ((Proc.val (.var 2)).app (Proc.val .bot))))) := by
  cases hh with
  | mk _ eff tx tk tr effBody retBody bodyEff bodyRet merged hEffBody hRetBody hMerge =>
      simp only [Choreo.pnCHandler, Finset.mem_union, not_or] at hpc
      obtain ⟨rfl⟩ := (lem_proj_bot hEffBody).mpr hpc.1.1.2
      obtain ⟨rfl⟩ := (lem_proj_bot hRetBody).mpr hpc.2
      simp only [Network.shiftProc, Network.shiftVal] at hMerge
      cases hMerge with
      | merge_bot =>
          rw [projTy_bot_of_not_mem hpc.1.1.1.2, projTy_bot_of_not_mem hpc.1.2,
            projTy_bot_of_not_mem hpc.1.1.1.1.2]

-- The network frame a Choreo frame projects to is determined by the frame alone,
-- and projecting the *shifted* frame gives the *shifted* network frame.  Stated
-- as a single existential over both instances so the caller never has to name
-- `nf` (which `lem_proj_frame` only produces existentially).
--
-- Each side gets `lem_proj_frame`'s own pair of clauses: an equation when the
-- hole's contents mention `p`, silent steps when they do not (the frame is then
-- wrapped around `⊥` and collapses).
theorem lem_proj_frame_shift (Δ : List Choreo.Ty) {f : Choreo.Frame}
    (F_n : List Network.EffSig) (D_n : List Network.ProcDef)
    {N : Choreo.Choreo} {nN nfN : Network.Proc}
    (hN : ProjChoreo F D hWFF hWFD p Γ N nN)
    (hfN : ProjChoreo F D hWFF hWFD p Γ (f.fill N) nfN)
    {N' : Choreo.Choreo} {nN' nfN' : Network.Proc}
    (hN' : ProjChoreo F D hWFF hWFD p (Δ ++ Γ) N' nN')
    (hfN' : ProjChoreo F D hWFF hWFD p (Δ ++ Γ)
              ((Choreo.shiftFrame 0 Δ.length f).fill N') nfN') :
    ∃ nf : Network.Frame,
      (p ∈ Choreo.pnChoreo Γ N → nfN = nf.fill nN) ∧
      (p ∉ Choreo.pnChoreo Γ N → ProcSilentSteps F_n D_n (nf.fill nN) nfN) ∧
      (p ∈ Choreo.pnChoreo (Δ ++ Γ) N' →
        nfN' = (Network.shiftFrame 0 Δ.length nf).fill nN') ∧
      (p ∉ Choreo.pnChoreo (Δ ++ Γ) N' →
        ProcSilentSteps F_n D_n ((Network.shiftFrame 0 Δ.length nf).fill nN') nfN') ∧
      -- only a Choreo `handle` frame whose effect `p` participates in can give a
      -- network `handle` frame; callers need this to discharge
      -- `ProphecyRed.commute`'s side condition.
      (∀ nh : Network.Handler, nf = Network.Frame.handle nh →
        ∃ H : Choreo.CHandler, f = Choreo.Frame.handle H ∧ p ∈ H.eff.params ∧
          projEffect H.eff p = some nh.eff) := by
  cases f with
  | appR V =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      obtain ⟨v, hv, hUnIn, hUnBot⟩ :
          ∃ v, ProjVal F D hWFF hWFD p Γ V v ∧
            (p ∈ Choreo.pnChoreo Γ N → nfN = (Network.Frame.appR v).fill nN) ∧
            (p ∉ Choreo.pnChoreo Γ N →
              ProcSilentSteps F_n D_n ((Network.Frame.appR v).fill nN) nfN) := by
        cases hfN with
        | app_in _ _ _ v PN hp hv hPN =>
            obtain rfl : nN = PN := ProjChoreo.inj_eq hN hPN
            exact ⟨v, hv, fun _ => rfl, fun _ => ProcSilentSteps.refl _⟩
        | app_bot _ _ _ v PN hp hv hPN =>
            obtain rfl : nN = PN := ProjChoreo.inj_eq hN hPN
            simp only [not_or] at hp
            obtain rfl : v = .bot := (lem_proj_bot_val hv).mpr hp.1
            obtain rfl : nN = .val .bot := (lem_proj_bot hPN).mpr hp.2
            exact ⟨.bot, hv, fun h => absurd h hp.2, fun _ =>
              ProcSilentSteps.step (Network.ProcStep.ofRed Network.ProcRed.pBot)
                (ProcSilentSteps.refl _)⟩
      obtain ⟨hPrIn, hPrBot⟩ :
          (p ∈ Choreo.pnChoreo (Δ ++ Γ) N' →
            nfN' = (Network.shiftFrame 0 Δ.length (Network.Frame.appR v)).fill nN') ∧
          (p ∉ Choreo.pnChoreo (Δ ++ Γ) N' →
            ProcSilentSteps F_n D_n
              ((Network.shiftFrame 0 Δ.length (Network.Frame.appR v)).fill nN') nfN') := by
        cases hfN' with
        | app_in _ _ _ v2 PN2 hp2 hv2 hPN2 =>
            obtain rfl : nN' = PN2 := ProjChoreo.inj_eq hN' hPN2
            obtain rfl : v2 = Network.shiftVal 0 Δ.length v :=
              ProjVal.inj_eq hv2 (ProjVal.shift_nil Δ hv)
            exact ⟨fun _ => rfl, fun _ => ProcSilentSteps.refl _⟩
        | app_bot _ _ _ v2 PN2 hp2 hv2 hPN2 =>
            obtain rfl : nN' = PN2 := ProjChoreo.inj_eq hN' hPN2
            simp only [not_or] at hp2
            rw [show pnVal (Δ ++ Γ) (Choreo.shiftVal 0 Δ.length V) = pnVal Γ V from
              by simpa using Choreo.pnVal_shift Δ Γ V []] at hp2
            obtain rfl : v = .bot := (lem_proj_bot_val hv).mpr hp2.1
            obtain rfl : nN' = .val .bot := (lem_proj_bot hPN2).mpr hp2.2
            refine ⟨fun h => absurd h hp2.2, fun _ => ?_⟩
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
            exact ProcSilentSteps.step (Network.ProcStep.ofRed Network.ProcRed.pBot)
              (ProcSilentSteps.refl _)
      exact ⟨.appR v, hUnIn, hUnBot, hPrIn, hPrBot, by simp⟩
  | ite q mt me =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      by_cases hq : p = q
      · subst hq
        cases hfN with
        | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _ => exact absurd rfl hpq
        | ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _ => exact absurd rfl hpq
        | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
            obtain rfl : nN = PM := ProjChoreo.inj_eq hN hM
            cases hfN' with
            | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _ => exact absurd rfl hpq
            | ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _ => exact absurd rfl hpq
            | ite_owner _ _ _ _ PM2' PM12 PM22 hM2' hM12 hM22 =>
                obtain rfl : PM2' = nN' := ProjChoreo.inj_eq hM2' hN'
                obtain rfl := ProjChoreo.inj_eq hM12 (ProjChoreo.shift_nil Δ hM1)
                obtain rfl := ProjChoreo.inj_eq hM22 (ProjChoreo.shift_nil Δ hM2)
                exact ⟨.ite PM1 PM2, fun _ => rfl, fun _ => ProcSilentSteps.refl _,
                  fun _ => rfl, fun _ => ProcSilentSteps.refl _, by simp⟩
      · obtain ⟨PM1, PM2, merged, hM1, hM2, hMerge, hUnIn, hUnBot⟩ :
            ∃ PM1 PM2 merged, ProjChoreo F D hWFF hWFD p Γ mt PM1 ∧
              ProjChoreo F D hWFF hWFD p Γ me PM2 ∧ MergeProc PM1 PM2 merged ∧
              (p ∈ Choreo.pnChoreo Γ N → nfN =
                (Network.Frame.appR (.lam .bot (Network.shiftProc 0 1 merged))).fill nN) ∧
              (p ∉ Choreo.pnChoreo Γ N → ProcSilentSteps F_n D_n
                ((Network.Frame.appR (.lam .bot (Network.shiftProc 0 1 merged))).fill nN)
                  nfN) := by
          cases hfN with
          | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hq
          | ite_obs_in _ _ _ _ PM PM1 PM2 merged hpM _ _ hM hM1 hM2 hMerge =>
              obtain rfl : nN = PM := ProjChoreo.inj_eq hN hM
              exact ⟨PM1, PM2, merged, hM1, hM2, hMerge, fun _ => rfl,
                fun _ => ProcSilentSteps.refl _⟩
          | ite_obs_out _ _ _ _ PM1 PM2 _ hpM _ _ hM1 hM2 hMerge =>
              obtain rfl : nN = .val .bot := (lem_proj_bot hN).mpr hpM
              refine ⟨PM1, PM2, nfN, hM1, hM2, hMerge, fun h => absurd h hpM, fun _ => ?_⟩
              simp only [Network.Frame.fill]
              refine ProcSilentSteps.step (Network.ProcStep.ofRed ?_) (ProcSilentSteps.refl _)
              have hBeta := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot
                (Network.shiftProc 0 1 nfN) .bot
              rwa [Network.lem_subst_shift_cancel] at hBeta
        obtain ⟨hPrIn, hPrBot⟩ :
            (p ∈ Choreo.pnChoreo (Δ ++ Γ) N' → nfN' =
              (Network.shiftFrame 0 Δ.length
                (Network.Frame.appR (.lam .bot (Network.shiftProc 0 1 merged)))).fill nN') ∧
            (p ∉ Choreo.pnChoreo (Δ ++ Γ) N' → ProcSilentSteps F_n D_n
              ((Network.shiftFrame 0 Δ.length
                (Network.Frame.appR (.lam .bot (Network.shiftProc 0 1 merged)))).fill nN')
                nfN') := by
          cases hfN' with
          | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hq
          | ite_obs_in _ _ _ _ PMb PM1b PM2b mergedb _ _ _ hMb hM1b hM2b hMergeb =>
              obtain rfl : nN' = PMb := ProjChoreo.inj_eq hN' hMb
              obtain rfl := ProjChoreo.inj_eq hM1b (ProjChoreo.shift_nil Δ hM1)
              obtain rfl := ProjChoreo.inj_eq hM2b (ProjChoreo.shift_nil Δ hM2)
              obtain rfl : mergedb = Network.shiftProc 0 Δ.length merged :=
                MergeProc.inj_eq hMergeb (MergeProc.shift 0 Δ.length hMerge)
              refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
                simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill,
                  Network.shiftProc_comm_zero]
              exact ProcSilentSteps.refl _
          | ite_obs_out _ _ _ _ PM1b PM2b _ hpMb _ _ hM1b hM2b hMergeb =>
              obtain rfl := ProjChoreo.inj_eq hM1b (ProjChoreo.shift_nil Δ hM1)
              obtain rfl := ProjChoreo.inj_eq hM2b (ProjChoreo.shift_nil Δ hM2)
              obtain rfl : nfN' = Network.shiftProc 0 Δ.length merged :=
                MergeProc.inj_eq hMergeb (MergeProc.shift 0 Δ.length hMerge)
              obtain rfl : nN' = .val .bot := (lem_proj_bot hN').mpr hpMb
              refine ⟨fun h => absurd h hpMb, fun _ => ?_⟩
              simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill,
                Network.shiftProc_comm_zero]
              refine ProcSilentSteps.step (Network.ProcStep.ofRed ?_) (ProcSilentSteps.refl _)
              have hBeta := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot
                (Network.shiftProc 0 1 (Network.shiftProc 0 Δ.length merged)) .bot
              rwa [Network.lem_subst_shift_cancel] at hBeta
        exact ⟨_, hUnIn, hUnBot, hPrIn, hPrBot, by simp⟩
  | letL ty m2 =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      obtain ⟨Q2, hQ2, hUnIn, hUnBot⟩ :
          ∃ Q2, ProjChoreo F D hWFF hWFD p (ty :: Γ) m2 Q2 ∧
            (p ∈ Choreo.pnChoreo Γ N → nfN =
              (Network.Frame.appR (.lam (projTy ty p) Q2)).fill nN) ∧
            (p ∉ Choreo.pnChoreo Γ N → ProcSilentSteps F_n D_n
              ((Network.Frame.appR (.lam (projTy ty p) Q2)).fill nN) nfN) := by
        cases hfN with
        | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
            obtain rfl : nN = P1 := ProjChoreo.inj_eq hN h1
            exact ⟨P2, h2, fun _ => rfl, fun _ => ProcSilentSteps.refl _⟩
        | letIn_obs _ _ _ _ _ hp h2 =>
            simp only [not_or] at hp
            obtain rfl : nN = .val .bot := (lem_proj_bot hN).mpr hp.2
            have hTb : projTy ty p = .bot := projTy_bot_of_not_mem hp.1
            refine ⟨Network.shiftProc 0 1 nfN, h2, fun h => absurd h hp.2, fun _ => ?_⟩
            simp only [Network.Frame.fill, hTb]
            refine ProcSilentSteps.step (Network.ProcStep.ofRed ?_) (ProcSilentSteps.refl _)
            have hBeta := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot
              (Network.shiftProc 0 1 nfN) .bot
            rwa [Network.lem_subst_shift_cancel] at hBeta
      obtain ⟨hPrIn, hPrBot⟩ :
          (p ∈ Choreo.pnChoreo (Δ ++ Γ) N' → nfN' =
            (Network.shiftFrame 0 Δ.length
              (Network.Frame.appR (.lam (projTy ty p) Q2))).fill nN') ∧
          (p ∉ Choreo.pnChoreo (Δ ++ Γ) N' → ProcSilentSteps F_n D_n
            ((Network.shiftFrame 0 Δ.length
              (Network.Frame.appR (.lam (projTy ty p) Q2))).fill nN') nfN') := by
        cases hfN' with
        | letIn_in _ _ _ _ P1b P2b hpb h1b h2b =>
            obtain rfl : nN' = P1b := ProjChoreo.inj_eq hN' h1b
            obtain rfl : P2b = Network.shiftProc 1 Δ.length Q2 :=
              ProjChoreo.inj_eq h2b (by simpa using ProjChoreo.shift Δ [ty] hQ2)
            exact ⟨fun _ => rfl, fun _ => ProcSilentSteps.refl _⟩
        | letIn_obs _ _ _ _ _ hpb h2b =>
            simp only [not_or] at hpb
            obtain rfl : nN' = .val .bot := (lem_proj_bot hN').mpr hpb.2
            have hTb : projTy ty p = .bot := projTy_bot_of_not_mem hpb.1
            have hP2eq : Network.shiftProc 0 1 nfN' = Network.shiftProc 1 Δ.length Q2 :=
              ProjChoreo.inj_eq h2b (by simpa using ProjChoreo.shift Δ [ty] hQ2)
            refine ⟨fun h => absurd h hpb.2, fun _ => ?_⟩
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill, hTb]
            refine ProcSilentSteps.step (Network.ProcStep.ofRed ?_) (ProcSilentSteps.refl _)
            have hBeta := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot
              (Network.shiftProc 0 1 nfN') .bot
            rw [Network.lem_subst_shift_cancel] at hBeta
            rwa [hP2eq] at hBeta
      exact ⟨_, hUnIn, hUnBot, hPrIn, hPrBot, by simp⟩
  | handle h =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      have hEffShift := Choreo.shiftCHandler_eff 0 Δ.length h
      have hPnShift : Choreo.pnCHandler (Δ ++ Γ) (Choreo.shiftCHandler 0 Δ.length h)
          = Choreo.pnCHandler Γ h := by simpa using Choreo.pnCHandler_shift Δ Γ h []
      by_cases hps : p ∈ h.eff.params
      · cases hfN with
        | handle_handler _ _ _ _ _ hpsA _ _ _ => exact absurd hps hpsA
        | handle_bot _ _ _ hpsA _ => exact absurd hps hpsA
        | handle_in _ _ _ PM nh hpsIn hM hh =>
            obtain rfl : nN = PM := ProjChoreo.inj_eq hN hM
            cases hfN' with
            | handle_handler _ _ _ _ _ hpsB _ _ _ =>
                rw [hEffShift] at hpsB; exact absurd hps hpsB
            | handle_bot _ _ _ hpsB _ =>
                rw [hEffShift] at hpsB; exact absurd hps hpsB
            | handle_in _ _ _ PMb nhb hpsC hMb hhb =>
                obtain rfl : nN' = PMb := ProjChoreo.inj_eq hN' hMb
                obtain rfl : nhb = Network.shiftHandler 0 Δ.length nh :=
                  ProjHandlerInScope.inj_eq hhb (ProjHandlerInScope.shift_nil Δ hh)
                refine ⟨.handle nh, fun _ => rfl, fun _ => ProcSilentSteps.refl _,
                  fun _ => rfl, fun _ => ProcSilentSteps.refl _, ?_⟩
                rintro nhc ⟨rfl⟩
                cases hh with
                | mk _ e0 _ _ _ _ _ e0b _ _ hE0 _ _ => exact ⟨_, rfl, hpsIn, hE0⟩
      · by_cases hpc : p ∈ Choreo.pnCHandler Γ h
        · cases hfN with
          | handle_in _ _ _ _ _ hpsIn _ _ => exact absurd hpsIn hps
          | handle_bot _ _ _ _ hpn => exact absurd (Finset.mem_union_right _ hpc) hpn
          | handle_handler _ _ _ PM fixProc _ hpn hM hh =>
              obtain rfl : nN = PM := ProjChoreo.inj_eq hN hM
              cases hfN' with
              | handle_in _ _ _ _ _ hpsB _ _ => rw [hEffShift] at hpsB; exact absurd hpsB hps
              | handle_bot _ _ _ _ hpnB =>
                  rw [hPnShift] at hpnB
                  exact absurd (Finset.mem_union_right _ hpc) hpnB
              | handle_handler _ _ _ PMb fixProcb _ hpnb hMb hhb =>
                  obtain rfl : nN' = PMb := ProjChoreo.inj_eq hN' hMb
                  obtain rfl : fixProcb = Network.shiftVal 0 Δ.length fixProc :=
                    ProjHandlerOutOfScope.inj_eq hhb (ProjHandlerOutOfScope.shift_nil Δ hh)
                  exact ⟨.appR fixProc, fun _ => rfl, fun _ => ProcSilentSteps.refl _,
                    fun _ => rfl, fun _ => ProcSilentSteps.refl _, by simp⟩
        · -- `p` is outside the handler entirely: the canonical all-⊥ fixpoint
          obtain ⟨hUnIn, hUnBot⟩ :
              (p ∈ Choreo.pnChoreo Γ N → nfN = (Network.Frame.appR (.fix .bot .bot
                ((Proc.val (.lam .bot (Proc.val .bot))).app
                  (Proc.val (.lam .bot ((Proc.val (.var 2)).app (Proc.val .bot))))))).fill nN) ∧
              (p ∉ Choreo.pnChoreo Γ N → ProcSilentSteps F_n D_n
                ((Network.Frame.appR (.fix .bot .bot
                  ((Proc.val (.lam .bot (Proc.val .bot))).app
                    (Proc.val (.lam .bot ((Proc.val (.var 2)).app
                      (Proc.val .bot))))))).fill nN) nfN) := by
            cases hfN with
            | handle_in _ _ _ _ _ hpsIn _ _ => exact absurd hpsIn hps
            | handle_handler _ _ _ PM fixProc _ hpn hM hh =>
                obtain rfl : nN = PM := ProjChoreo.inj_eq hN hM
                obtain rfl := projHandlerOutOfScope_bot hh hpc
                exact ⟨fun _ => rfl, fun _ => ProcSilentSteps.refl _⟩
            | handle_bot _ _ _ _ hpn =>
                simp only [Finset.mem_union, not_or] at hpn
                obtain rfl : nN = .val .bot := (lem_proj_bot hN).mpr hpn.1
                refine ⟨fun hx => absurd hx hpn.1, fun _ => ?_⟩
                simp only [Network.Frame.fill]
                have hRed1 := @Network.ProcRed.pFix F_n D_n Network.Ty.bot Network.Ty.bot
                  ((Proc.val (Network.Val.lam Network.Ty.bot (Proc.val Network.Val.bot))).app
                    (Proc.val (Network.Val.lam Network.Ty.bot
                      ((Proc.val (Network.Val.var 2)).app (Proc.val Network.Val.bot)))))
                  Network.Val.bot
                simp only [Network.substProc, Network.substVal] at hRed1
                have hRed2 := @Network.ProcRed.pApp F_n D_n Network.Ty.bot
                  (Network.Proc.val Network.Val.bot)
                simp only [Network.substProc, Network.substVal] at hRed2
                exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed1)
                  (ProcSilentSteps.step (Network.ProcStep.ofRed (hRed2 _))
                    (ProcSilentSteps.refl _))
          obtain ⟨hPrIn, hPrBot⟩ :
              (p ∈ Choreo.pnChoreo (Δ ++ Γ) N' → nfN' =
                (Network.shiftFrame 0 Δ.length (Network.Frame.appR (.fix .bot .bot
                  ((Proc.val (.lam .bot (Proc.val .bot))).app
                    (Proc.val (.lam .bot ((Proc.val (.var 2)).app
                      (Proc.val .bot)))))))).fill nN') ∧
              (p ∉ Choreo.pnChoreo (Δ ++ Γ) N' → ProcSilentSteps F_n D_n
                ((Network.shiftFrame 0 Δ.length (Network.Frame.appR (.fix .bot .bot
                  ((Proc.val (.lam .bot (Proc.val .bot))).app
                    (Proc.val (.lam .bot ((Proc.val (.var 2)).app
                      (Proc.val .bot)))))))).fill nN') nfN') := by
            simp only [Network.shiftFrame, Network.shiftVal, Network.shiftProc]
            cases hfN' with
            | handle_in _ _ _ _ _ hpsB _ _ => rw [hEffShift] at hpsB; exact absurd hpsB hps
            | handle_handler _ _ _ PMb fixProcb _ hpnb hMb hhb =>
                obtain rfl : nN' = PMb := ProjChoreo.inj_eq hN' hMb
                obtain rfl := projHandlerOutOfScope_bot hhb (by rw [hPnShift]; exact hpc)
                exact ⟨fun _ => rfl, fun _ => ProcSilentSteps.refl _⟩
            | handle_bot _ _ _ _ hpnb =>
                simp only [Finset.mem_union, not_or] at hpnb
                obtain rfl : nN' = .val .bot := (lem_proj_bot hN').mpr hpnb.1
                refine ⟨fun hx => absurd hx hpnb.1, fun _ => ?_⟩
                simp only [Network.Frame.fill]
                have hRed1 := @Network.ProcRed.pFix F_n D_n Network.Ty.bot Network.Ty.bot
                  ((Proc.val (Network.Val.lam Network.Ty.bot (Proc.val Network.Val.bot))).app
                    (Proc.val (Network.Val.lam Network.Ty.bot
                      ((Proc.val (Network.Val.var 2)).app (Proc.val Network.Val.bot)))))
                  Network.Val.bot
                simp only [Network.substProc, Network.substVal] at hRed1
                have hRed2 := @Network.ProcRed.pApp F_n D_n Network.Ty.bot
                  (Network.Proc.val Network.Val.bot)
                simp only [Network.substProc, Network.substVal] at hRed2
                exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed1)
                  (ProcSilentSteps.step (Network.ProcStep.ofRed (hRed2 _))
                    (ProcSilentSteps.refl _))
          exact ⟨_, hUnIn, hUnBot, hPrIn, hPrBot, by simp⟩

-- When `p` mentions neither hole's contents, the projection of a framed term and
-- of its shifted counterpart are related by the shift.  The frame's *own*
-- `p`-membership is shift-invariant, so both sides take the same projection
-- variant and the results line up.
theorem lem_proj_frame_shift_bot (Δ : List Choreo.Ty) {f : Choreo.Frame}
    {N : Choreo.Choreo} {nfN : Network.Proc}
    {N' : Choreo.Choreo} {nfN' : Network.Proc}
    (hpN : p ∉ Choreo.pnChoreo Γ N)
    (hpN' : p ∉ Choreo.pnChoreo (Δ ++ Γ) N')
    (hfN : ProjChoreo F D hWFF hWFD p Γ (f.fill N) nfN)
    (hfN' : ProjChoreo F D hWFF hWFD p (Δ ++ Γ)
              ((Choreo.shiftFrame 0 Δ.length f).fill N') nfN') :
    nfN' = Network.shiftProc 0 Δ.length nfN := by
  cases f with
  | appR V =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      have hVeq : pnVal (Δ ++ Γ) (Choreo.shiftVal 0 Δ.length V) = pnVal Γ V := by
        simpa using Choreo.pnVal_shift Δ Γ V []
      cases hfN with
      | app_in _ _ _ v PN hp hv hPN =>
          obtain rfl : PN = .val .bot := (lem_proj_bot hPN).mpr hpN
          cases hfN' with
          | app_bot _ _ _ v2 PN2 hp2 hv2 hPN2 =>
              rw [hVeq] at hp2
              simp only [not_or] at hp2
              exact absurd (hp.resolve_right hpN) hp2.1
          | app_in _ _ _ v2 PN2 hp2 hv2 hPN2 =>
              obtain rfl : PN2 = .val .bot := (lem_proj_bot hPN2).mpr hpN'
              obtain rfl : v2 = Network.shiftVal 0 Δ.length v :=
                ProjVal.inj_eq hv2 (ProjVal.shift_nil Δ hv)
              simp [Network.shiftProc, Network.shiftVal]
      | app_bot _ _ _ v PN hp hv hPN =>
          simp only [not_or] at hp
          cases hfN' with
          | app_in _ _ _ v2 PN2 hp2 hv2 hPN2 =>
              rw [hVeq] at hp2
              exact absurd (hp2.resolve_right hpN') hp.1
          | app_bot _ _ _ v2 PN2 hp2 hv2 hPN2 => simp [Network.shiftProc, Network.shiftVal]
  | ite q mt me =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      cases hfN with
      | ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _ => exact absurd hpM hpN
      | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
          obtain rfl : PM = .val .bot := (lem_proj_bot hM).mpr hpN
          cases hfN' with
          | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _ => exact absurd rfl hpq
          | ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _ => exact absurd rfl hpq
          | ite_owner _ _ _ _ PMb PM1b PM2b hMb hM1b hM2b =>
              obtain rfl : PMb = .val .bot := (lem_proj_bot hMb).mpr hpN'
              obtain rfl := ProjChoreo.inj_eq hM1b (ProjChoreo.shift_nil Δ hM1)
              obtain rfl := ProjChoreo.inj_eq hM2b (ProjChoreo.shift_nil Δ hM2)
              simp [Network.shiftProc, Network.shiftVal]
      | ite_obs_out _ _ _ _ PM1 PM2 _ hpM _ hpq hM1 hM2 hMerge =>
          cases hfN' with
          | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hpq
          | ite_obs_in _ _ _ _ _ _ _ _ hpMb _ _ _ _ _ _ => exact absurd hpMb hpN'
          | ite_obs_out _ _ _ _ PM1b PM2b _ _ _ _ hM1b hM2b hMergeb =>
              obtain rfl := ProjChoreo.inj_eq hM1b (ProjChoreo.shift_nil Δ hM1)
              obtain rfl := ProjChoreo.inj_eq hM2b (ProjChoreo.shift_nil Δ hM2)
              exact MergeProc.inj_eq hMergeb (MergeProc.shift 0 Δ.length hMerge)
  | letL ty m2 =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      cases hfN with
      | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
          obtain rfl : P1 = .val .bot := (lem_proj_bot h1).mpr hpN
          cases hfN' with
          | letIn_obs _ _ _ _ _ hpb h2b =>
              simp only [not_or] at hpb
              exact absurd (hp.resolve_right hpN) hpb.1
          | letIn_in _ _ _ _ P1b P2b hpb h1b h2b =>
              obtain rfl : P1b = .val .bot := (lem_proj_bot h1b).mpr hpN'
              obtain rfl : P2b = Network.shiftProc 1 Δ.length P2 :=
                ProjChoreo.inj_eq h2b (by simpa using ProjChoreo.shift Δ [ty] h2)
              simp [Network.shiftProc, Network.shiftVal]
      | letIn_obs _ _ _ _ _ hp h2 =>
          simp only [not_or] at hp
          cases hfN' with
          | letIn_in _ _ _ _ P1b P2b hpb h1b h2b =>
              exact absurd (hpb.resolve_right hpN') hp.1
          | letIn_obs _ _ _ _ _ hpb h2b =>
              have hEq : Network.shiftProc 0 1 nfN'
                  = Network.shiftProc 0 1 (Network.shiftProc 0 Δ.length nfN) := by
                rw [← Network.shiftProc_comm_zero]
                exact ProjChoreo.inj_eq h2b (by simpa using ProjChoreo.shift Δ [ty] h2)
              have := congrArg (Network.substProc 0 Network.Val.bot) hEq
              rwa [Network.lem_subst_shift_cancel, Network.lem_subst_shift_cancel] at this
  | handle h =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      have hEffShift := Choreo.shiftCHandler_eff 0 Δ.length h
      have hPnShift : Choreo.pnCHandler (Δ ++ Γ) (Choreo.shiftCHandler 0 Δ.length h)
          = Choreo.pnCHandler Γ h := by simpa using Choreo.pnCHandler_shift Δ Γ h []
      cases hfN with
      | handle_in _ _ _ PM nh hps hM hh =>
          obtain rfl : PM = .val .bot := (lem_proj_bot hM).mpr hpN
          cases hfN' with
          | handle_handler _ _ _ _ _ hpsb _ _ _ =>
              rw [hEffShift] at hpsb; exact absurd hps hpsb
          | handle_bot _ _ _ hpsb _ => rw [hEffShift] at hpsb; exact absurd hps hpsb
          | handle_in _ _ _ PMb nhb hpsb hMb hhb =>
              obtain rfl : PMb = .val .bot := (lem_proj_bot hMb).mpr hpN'
              obtain rfl : nhb = Network.shiftHandler 0 Δ.length nh :=
                ProjHandlerInScope.inj_eq hhb (ProjHandlerInScope.shift_nil Δ hh)
              simp [Network.shiftProc, Network.shiftVal]
      | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
          obtain rfl : PM = .val .bot := (lem_proj_bot hM).mpr hpN
          simp only [Finset.mem_union] at hpn
          have hpc : p ∈ Choreo.pnCHandler Γ h := hpn.resolve_left hpN
          cases hfN' with
          | handle_in _ _ _ _ _ hpsb _ _ => rw [hEffShift] at hpsb; exact absurd hpsb hps
          | handle_bot _ _ _ _ hpnb =>
              rw [hPnShift] at hpnb
              exact absurd (Finset.mem_union_right _ hpc) hpnb
          | handle_handler _ _ _ PMb fixProcb _ hpnb hMb hhb =>
              obtain rfl : PMb = .val .bot := (lem_proj_bot hMb).mpr hpN'
              obtain rfl : fixProcb = Network.shiftVal 0 Δ.length fixProc :=
                ProjHandlerOutOfScope.inj_eq hhb (ProjHandlerOutOfScope.shift_nil Δ hh)
              simp [Network.shiftProc, Network.shiftVal]
      | handle_bot _ _ _ hps hpn =>
          simp only [Finset.mem_union, not_or] at hpn
          cases hfN' with
          | handle_in _ _ _ _ _ hpsb _ _ => rw [hEffShift] at hpsb; exact absurd hpsb hps
          | handle_handler _ _ _ _ _ _ hpnb _ _ =>
              rw [hPnShift] at hpnb
              simp only [Finset.mem_union] at hpnb
              exact absurd (hpnb.resolve_left hpN') hpn.2
          | handle_bot _ _ _ _ _ => simp [Network.shiftProc, Network.shiftVal]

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
    (hWFD_n : Network.WFProcDefs F_n D_n)
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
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
    obtain ⟨nf, hbh, hf⟩ := lem_proj_frame hWFF hWFD hΓ F_n D_n hProj
    obtain ⟨Θ', T', ē', _, hTypedM', hWFctxBv⟩ :=
      Choreo.lem_effectsToContexts (ctx := Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) hWFF hWFD hΓ
        -- (Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) (ctx'.fill M) T₀ ē₀
        (by simpa [Choreo.EvalCtx.fill] using hTypedM)
    simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedM'
    cases hSteppable with
    | frame _ _ _ hSteppable' =>
      obtain ⟨nN, hNProj, hEqIn, hStepsOut⟩ := hf (ctx'.fill M) PM Θ' T' ē' hTypedM' hProj
      obtain ⟨netCtx', hbh', hInner⟩ := ih hΓ hTypedM' hSteppable' hNProj
      refine ⟨netCtx' ++ [Network.shiftFrame 0 ctx'.depth nf], ?_, ?_⟩
      · rw [Network.EvalCtx.boundHandlers_append, hbh', Network.Frame.boundHandler_shiftFrame, hbh]
        cases f <;>
          simp [EvalCtx.boundHandlers, Choreo.Frame.boundHandler, projEffRow_eq_filterMap,
                List.filterMap_append]
      · intro N PctxN Θ T ē hTypedN hctxNProj
        obtain ⟨Θ'', T'', ē'', _, hTypedN', _⟩ :=
          Choreo.lem_effectsToContexts (ctx := Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) hWFF hWFD hΓ
            -- (Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) (ctx'.fill N) T ē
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
          · exact ProcSilentSteps.trans hcombined (ProcSilentSteps.shift 0 ctx'.depth hWFD_n (hStepsOut' hBig))
  | ans a ctx' ih =>
    simp only [EvalCtx.fill, EvalCtx.boundVariables_ans] at hProj hTypedM ⊢
    obtain ⟨Θ', T', ē', _, hTypedM', hWFCtxbv⟩ :=
      Choreo.lem_effectsToContexts (ctx := Choreo.EvalCtx.ans a Choreo.EvalCtx.nil) hWFF hWFD hΓ
        -- (Choreo.EvalCtx.ans a Choreo.EvalCtx.nil) (ctx'.fill M) T₀ ē₀
        (by simpa [Choreo.EvalCtx.fill] using hTypedM)
    simp only [EvalCtx.boundVariables_ans, EvalCtx.boundVariables, List.nil_append] at hTypedM'
    cases hSteppable
    rename_i hpn hSteppable'
    · have hNProj := lem_proj_ansCtx_out F D_c hWFF hWFD Γ r a hpn hProj
      have hWFTys : ∀ t ∈ a.binders ++ Γ, Choreo.TyEffNodup t := by
        intro t ht
        simp only [List.mem_append] at ht
        cases ht with
        | inl hIn => cases a with
          | letA _ _ =>
            simp [AnsCtx.binders] at hIn; subst hIn
            simp [AnsCtx.fill] at hTypedM
            obtain ⟨_, hWFt, _⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hTypedM
            exact hWFt
          | selA => simp [AnsCtx.binders] at hIn
        | inr hIn => exact hΓ t hIn
      obtain ⟨netCtx', hbh', hInner⟩ := ih hWFTys hTypedM' hSteppable' hNProj
      refine ⟨netCtx', ?_, ?_⟩
      · simpa [EvalCtx.boundHandlers] using hbh'
      · intro N PctxN Θ T ē hTypedN hctxNProj
        obtain ⟨Θ'', T'', ē'', _, hTypedN', _⟩ :=
          Choreo.lem_effectsToContexts (ctx := Choreo.EvalCtx.ans a Choreo.EvalCtx.nil) hWFF hWFD hΓ
            -- (Choreo.EvalCtx.ans a Choreo.EvalCtx.nil) (ctx'.fill N) T ē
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

-- `hND` is the same Nodup caveat as `lem_pnEffRow_projEffRow_sub`: without it,
-- an effect in `ē2` repeating `r` in its params could survive projection and
-- violate the "r excluded" property that `Network.EffRow.sub`'s pn side
-- condition needs.
private lemma lem_projEffRow_sub (Θ : PCtx) (r : PName) {ē1 ē2 : List Effect}
    (h : Choreo.EffRow.sub Θ ē1 ē2) (hND : Choreo.EffRowNodup ē2) :
    Network.EffRow.sub (Θ \ {r}) (projEffRow ē1 r) (projEffRow ē2 r) := by
  simp only [Choreo.EffRow.sub] at h
  refine ⟨?_, (lem_pnEffRow_projEffRow_sub hND).trans (Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl _))⟩
  simp only [projEffRow_eq_filterMap]
  intro x hx
  simp only [List.mem_filterMap] at *
  obtain ⟨e, he, hpe⟩ := hx
  exact ⟨e, h.2.1 he, hpe⟩

-- ─── Helper: projTy preserves Choreo type subtyping ──────────────────────────

-- Recursive closure of `EffRowNodup` over every arrow layer of a type: needed
-- to discharge the same Nodup caveat (see `EffRowNodup`) at every nested
-- effect row `lem_projTy_TySub` recurses through, not just the top one.
-- private def TyEffNodup : Choreo.Ty → Prop
--   | .baseat _ _      => True
--   | .arrow t1 _ ē t2 => EffRowNodup ē ∧ TyEffNodup t1 ∧ TyEffNodup t2

private lemma lem_projTy_TySub (Θ : PCtx) (r : PName) : ∀ {t t' : Choreo.Ty},
    Choreo.TySub Θ t t' → Choreo.TyEffNodup t → Choreo.TyEffNodup t' →
    Network.TySub (Θ \ {r}) (projTy t r) (projTy t' r)
  | _, _, .baseat α p hp, _, _ => by
      by_cases h : r = p
      · subst h; simp only [projTy, beq_self_eq_true, ↓reduceIte]; exact .base α
      · simp only [projTy, show (r == p) = false from beq_false_of_ne h]; exact .bot
  | _, _, .arrow t1 t1' t2 t2' ps ps' e1 e2 h1 h2 hpn hpnθ heff, hND, hND' => by
      obtain ⟨hNDe1, hNDt1, hNDt1'⟩ := hND
      obtain ⟨hNDe2, hNDt2, hNDt2'⟩ := hND'
      have ih1 := lem_projTy_TySub Θ r h1 hNDt2 hNDt1  -- Network.TySub (projTy t2 r) (projTy t1 r)
      have ih2 := lem_projTy_TySub Θ r h2 hNDt1' hNDt2'  -- Network.TySub (projTy t1' r) (projTy t2' r)
      have heff' := lem_projEffRow_sub Θ r heff hNDe2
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

-- ─── Helper: pnTy of a projected type excludes the projection target ────────
--
-- Network.pnTy only ever accumulates through arrow effect-row annotations
-- (base/bot types contribute ∅), so the only way `p` could survive into
-- `Network.pnTy (projTy t p)` is via a nested effect row's params — precisely
-- what `EffRowNodup`/`TyEffNodup` guard against.
private lemma lem_pnTy_projTy_sub {p : PName} : ∀ {t : Choreo.Ty}, Choreo.TyEffNodup t →
    Network.pnTy (projTy t p) ⊆ Choreo.pnTy t \ {p}
  | .baseat _ _, _ => by unfold projTy; split <;> simp [Network.pnTy]
  | .arrow t1 ps ē t2, hND => by
      obtain ⟨hNDe, hNDt1, hNDt2⟩ := hND
      by_cases hp : p ∈ Choreo.pnTy (.arrow t1 ps ē t2)
      · rw [projTy_arrow_of_mem hp]
        have ih1 := lem_pnTy_projTy_sub (p := p) hNDt1
        have ih2 := lem_pnTy_projTy_sub (p := p) hNDt2
        have ihe := lem_pnEffRow_projEffRow_sub (p := p) hNDe
        intro x hx
        simp only [Network.pnTy, Finset.mem_union] at hx
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Choreo.pnTy, Finset.mem_union]
        rcases hx with (hx | hx) | hx
        · have h1 := ih1 hx; simp only [Finset.mem_sdiff, Finset.mem_singleton] at h1; tauto
        · have h2 := ih2 hx; simp only [Finset.mem_sdiff, Finset.mem_singleton] at h2; tauto
        · have he := ihe hx; simp only [Finset.mem_sdiff, Finset.mem_singleton] at he; tauto
      · rw [projTy_bot_of_not_mem hp]; simp [Network.pnTy]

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

-- ─── Helper: projection commutes with process-name substitution ─────────────
--
-- Needed for `call`/`raise`/`handle`: their network-level types/signatures are
-- stated via `substPNamesTy`/`projCEffSigAt` over the *formal* parameter names
-- `qs`, while the choreography-level ones use the real participants `ps`.

-- Only `qs[i] = q0` maps to `r = ps[i]` under `substPName qs ps`, among names
-- actually drawn from `qs` (names outside `qs` pass through unchanged, so this
-- restriction to `q ∈ qs` is essential — a real participant name coincidentally
-- outside `qs` is not excluded by anything here).
private lemma substPName_eq_r_iff {qs ps : List PName} {i : Nat} {q0 r : PName}
    (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq0 : qs[i]? = some q0) (hr : ps[i]? = some r) {q : PName} (hq : q ∈ qs) :
    Choreo.substPName qs ps q = r ↔ q = q0 := by
  have hilt : i < qs.length := (List.getElem?_eq_some_iff.mp hq0).1
  have hilt' : i < ps.length := hLen ▸ hilt
  have hq0' : qs[i] = q0 := by
    have h := hq0; rw [List.getElem?_eq_getElem hilt] at h; exact Option.some.inj h
  have hr' : ps[i] = r := by
    have h := hr; rw [List.getElem?_eq_getElem hilt'] at h; exact Option.some.inj h
  have hk : qs.idxOf q < qs.length := List.idxOf_lt_length_iff.mpr hq
  have hk' : qs.idxOf q < ps.length := hLen ▸ hk
  have hval : Choreo.substPName qs ps q = ps.getD (qs.idxOf q) q := by
    simp only [Choreo.substPName, List.idxOf]
  have hqk? : qs[qs.idxOf q]? = some q := List.getElem?_idxOf hq
  constructor
  · intro hsub
    rw [hval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] at hsub
    simp only [Option.getD_some] at hsub
    have hki : qs.idxOf q = i := hNDps.getElem_inj_iff.mp (hsub.trans hr'.symm)
    rw [hki, hq0] at hqk?
    exact Option.some.inj hqk?.symm
  · intro heq
    rw [heq]
    have hqi : qs.idxOf q0 = i := by
      have h := hNDqs.idxOf_getElem i hilt
      rwa [hq0'] at h
    have hval0 : Choreo.substPName qs ps q0 = ps.getD (qs.idxOf q0) q0 := by
      simp only [Choreo.substPName, List.idxOf]
    rw [hval0, hqi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt']
    simpa using hr'

-- Two boolean predicates that agree on every element of `l` yield the same
-- `findIdx?` result (needed since `substPName qs ps` only needs to match
-- `projEffect`'s target predicate on elements actually drawn from `qs`).
private lemma findIdx?_congr_of_mem {α : Type*} {l : List α} {p q : α → Bool}
    (hpq : ∀ x ∈ l, p x = q x) : l.findIdx? p = l.findIdx? q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findIdx?_cons]
    rw [hpq x List.mem_cons_self, ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))]

-- Combinatorial fact: substituting via qs/ps agrees with the reduced substitution
-- (qs with index i removed, ps likewise) on any name other than qs[i]. Intuitively:
-- erasing a single (unrelated) entry from a Nodup list only shifts *other* names'
-- positions, it never changes which *name* an unrelated lookup resolves to. Left
private lemma substPName_eraseIdx_eq {qs ps : List PName} {i : Nat} {q0 : PName}
    (hNDqs : qs.Nodup) (hq0 : qs[i]? = some q0)
    {x : PName} (hx : x ∈ qs) (hxne : x ≠ q0) :
    Choreo.substPName qs ps x = Choreo.substPName (qs.eraseIdx i) (ps.eraseIdx i) x := by
  have hilt : i < qs.length := (List.getElem?_eq_some_iff.mp hq0).1
  set j := qs.idxOf x with hjdef
  have hjqsOpt : qs[j]? = some x := List.getElem?_idxOf hx
  have hji : j ≠ i := by
    rintro rfl
    exact hxne (Option.some.inj (hjqsOpt.symm.trans hq0))
  have hNDqsErase : (qs.eraseIdx i).Nodup := hNDqs.eraseIdx i
  have hidxOf_of_getElem? : ∀ {l : List PName}, l.Nodup → ∀ {k : Nat}, l[k]? = some x → l.idxOf x = k := by
    intro l hl k hk
    obtain ⟨hb, hEq⟩ := List.getElem?_eq_some_iff.mp hk
    have h := hl.idxOf_getElem k hb
    rwa [hEq] at h
  have hsubst : ∀ (l m : List PName) (y : PName), Choreo.substPName l m y = m.getD (l.idxOf y) y :=
    fun l m y => rfl
  rw [hsubst qs ps x, hsubst (qs.eraseIdx i) (ps.eraseIdx i) x, ← hjdef]
  rcases Nat.lt_or_ge j i with hlt | hge
  · have hk : (qs.eraseIdx i)[j]? = some x := (List.getElem?_eraseIdx_of_lt hlt).trans hjqsOpt
    have hidx : (qs.eraseIdx i).idxOf x = j := hidxOf_of_getElem? hNDqsErase hk
    have hopt : ps[j]? = (ps.eraseIdx i)[j]? := (List.getElem?_eraseIdx_of_lt hlt).symm
    rw [hidx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hopt]
  · have hj1 : i ≤ j - 1 := by omega
    have hk : (qs.eraseIdx i)[j - 1]? = some x := by
      rw [List.getElem?_eraseIdx_of_ge hj1, show j - 1 + 1 = j from by omega]
      exact hjqsOpt
    have hidx : (qs.eraseIdx i).idxOf x = j - 1 := hidxOf_of_getElem? hNDqsErase hk
    have hopt : ps[j]? = (ps.eraseIdx i)[j - 1]? := by
      rw [List.getElem?_eraseIdx_of_ge hj1, show j - 1 + 1 = j from by omega]
    rw [hidx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hopt]

-- projEffect commutes with process-name substitution, provided `e`'s own params
-- are Nodup (see `EffRowNodup`) and drawn from `qs` (`hContain`).
private lemma lem_projEffect_substPNames {qs ps : List PName} {i : Nat} {q0 r : PName} {e : Effect}
    (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq0 : qs[i]? = some q0) (hr : ps[i]? = some r)
    (hContain : e.params.toFinset ⊆ qs.toFinset) (hNDe : e.params.Nodup) :
    projEffect (Choreo.substPNamesEffect qs ps e) r =
      (projEffect e q0).map (Choreo.substPNamesEffect (qs.eraseIdx i) (ps.eraseIdx i)) := by
  have hfind : (e.params.map (Choreo.substPName qs ps)).findIdx? (· == r)
      = e.params.findIdx? (· == q0) := by
    rw [List.findIdx?_map]
    apply findIdx?_congr_of_mem
    intro x hx
    have hxqs : x ∈ qs := List.mem_toFinset.mp (hContain (List.mem_toFinset.mpr hx))
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp, beq_iff_eq]
    exact substPName_eq_r_iff hNDqs hNDps hLen hq0 hr hxqs
  unfold projEffect Choreo.substPNamesEffect
  simp only [hfind]
  cases h : e.params.findIdx? (· == q0) with
  | none => rfl
  | some j =>
    refine congrArg some ?_
    congr 1
    have hq0notin : q0 ∉ e.params.eraseIdx j := nodup_eraseIdx_findIdx_not_mem hNDe h
    rw [List.eraseIdx_map]
    apply List.map_congr_left
    intro x hx
    have hxne : x ≠ q0 := fun hxeq => hq0notin (hxeq ▸ hx)
    have hxqs : x ∈ qs :=
      List.mem_toFinset.mp (hContain (List.mem_toFinset.mpr (List.eraseIdx_subset hx)))
    exact substPName_eraseIdx_eq hNDqs hq0 hxqs hxne

-- Lifting `lem_projEffect_substPNames` from a single effect to a whole row.
private lemma lem_projEffRow_substPNames {qs ps : List PName} {i : Nat} {q0 r : PName} {ē : List Effect}
    (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq0 : qs[i]? = some q0) (hr : ps[i]? = some r)
    (hContain : Choreo.pnEffRow ē ⊆ qs.toFinset) (hNDē : Choreo.EffRowNodup ē) :
    projEffRow (Choreo.substPNamesEffRow qs ps ē) r =
      Choreo.substPNamesEffRow (qs.eraseIdx i) (ps.eraseIdx i) (projEffRow ē q0) := by
  simp only [projEffRow_eq_filterMap, Choreo.substPNamesEffRow]
  rw [List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  intro e he
  have hContainE : e.params.toFinset ⊆ qs.toFinset := by
    intro x hx
    exact hContain (mem_pnEffRow_iff.mpr ⟨e, he, List.mem_toFinset.mp hx⟩)
  exact lem_projEffect_substPNames hNDqs hNDps hLen hq0 hr hContainE (hNDē e he)

-- Projection commutes with process-name substitution: projecting the type of a
-- procedure/effect-signature instantiated at real participants `ps` (for participant
-- `r = ps[i]`) equals projecting the *template* type (in terms of the formal
-- parameters `qs`) at the formal name `q0 = qs[i]`, then re-instantiating the
-- remaining formal parameters. `hContain` (every name in `t` is a formal parameter)
-- and `hND` (Nodup caveat, see `EffRowNodup`) mirror `lem_pnTy_projTy_sub`.
private lemma lem_projTy_substPNames {qs ps : List PName} {i : Nat} {q0 r : PName}
    (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq0 : qs[i]? = some q0) (hr : ps[i]? = some r) :
    ∀ {t : Choreo.Ty}, Choreo.pnTy t ⊆ qs.toFinset → Choreo.TyEffNodup t →
      projTy (Choreo.substPNamesTy qs ps t) r =
        Network.substPNamesTy (qs.eraseIdx i) (ps.eraseIdx i) (projTy t q0)
  | .baseat α q => fun hContain _ => by
      have hqqs : q ∈ qs := List.mem_toFinset.mp (hContain (by simp [Choreo.pnTy]))
      have hiff : (r == Choreo.substPName qs ps q) = (q0 == q) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, beq_iff_eq, eq_comm (a := r), eq_comm (a := q0)]
        exact substPName_eq_r_iff hNDqs hNDps hLen hq0 hr hqqs
      simp only [Choreo.substPNamesTy, projTy, hiff]
      by_cases h : q0 == q <;> simp [h, Network.substPNamesTy]
  | .arrow t1 pnames ē t2 => fun hContain hND => by
      obtain ⟨hNDē, hNDt1, hNDt2⟩ := hND
      have hContainT1 : Choreo.pnTy t1 ⊆ qs.toFinset := by
        intro x hx; apply hContain; simp only [Choreo.pnTy, Finset.mem_union]; tauto
      have hContainT2 : Choreo.pnTy t2 ⊆ qs.toFinset := by
        intro x hx; apply hContain; simp only [Choreo.pnTy, Finset.mem_union]; tauto
      have hContainĒ : Choreo.pnEffRow ē ⊆ qs.toFinset := by
        intro x hx; apply hContain; simp only [Choreo.pnTy, Finset.mem_union]; tauto
      have ih1 := lem_projTy_substPNames hNDqs hNDps hLen hq0 hr hContainT1 hNDt1
      have ih2 := lem_projTy_substPNames hNDqs hNDps hLen hq0 hr hContainT2 hNDt2
      have ihe := lem_projEffRow_substPNames hNDqs hNDps hLen hq0 hr hContainĒ hNDē
      have hcond_iff : r ∈ Choreo.pnTy (Choreo.substPNamesTy qs ps (.arrow t1 pnames ē t2)) ↔
          q0 ∈ Choreo.pnTy (.arrow t1 pnames ē t2) := by
        rw [Choreo.lem_pnTy_substPNames, Finset.mem_image]
        constructor
        · rintro ⟨q, hqmem, hqeq⟩
          have hqqs : q ∈ qs := List.mem_toFinset.mp (hContain hqmem)
          rwa [(substPName_eq_r_iff hNDqs hNDps hLen hq0 hr hqqs).mp hqeq] at hqmem
        · intro hq0mem
          have hqqs : q0 ∈ qs := List.mem_toFinset.mp (hContain hq0mem)
          exact ⟨q0, hq0mem, (substPName_eq_r_iff hNDqs hNDps hLen hq0 hr hqqs).mpr rfl⟩
      simp only [Choreo.substPNamesTy]
      by_cases hcond : r ∈ Choreo.pnTy
          (.arrow (Choreo.substPNamesTy qs ps t1) (pnames.map (Choreo.substPName qs ps))
            (Choreo.substPNamesEffRow qs ps ē) (Choreo.substPNamesTy qs ps t2))
      · have hcond0 := hcond_iff.mp (by simpa [Choreo.substPNamesTy] using hcond)
        rw [projTy_arrow_of_mem hcond, projTy_arrow_of_mem hcond0]
        -- `Choreo.substPNamesEffRow`/`Network.substPNamesEffRow` are definitionally
        -- the same computation (both just `List.map` over the shared `substPName`),
        -- so `ihe` (stated on the Choreo side, matching `lem_projEffRow_substPNames`)
        -- transfers to the Network-side goal by `rfl`.
        have iheNet : projEffRow (Choreo.substPNamesEffRow qs ps ē) r =
            Network.substPNamesEffRow (qs.eraseIdx i) (ps.eraseIdx i) (projEffRow ē q0) := ihe
        simp only [Network.substPNamesTy]
        rw [ih1, ih2, iheNet]
      · have hcond0 : q0 ∉ Choreo.pnTy (.arrow t1 pnames ē t2) := fun h =>
          hcond (by simpa [Choreo.substPNamesTy] using hcond_iff.mpr h)
        rw [projTy_bot_of_not_mem hcond, projTy_bot_of_not_mem hcond0]
        simp [Network.substPNamesTy]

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

-- ⊥ ≤ τ → ⊥ ≤ (⊥ →^ē τ)  for any effect row ē in scope
-- via: ⊥ ≤ ⊥ →^[] ⊥  (bot_unfold)  +  ⊥ →^[] ⊥ ≤ ⊥ →^ē τ  (arrow, using h)
private lemma lem_TySub_bot_arrow (τ : Network.Ty) (ē : List Effect)
    (hpn : Network.pnEffRow ē ⊆ Θ) (h : Network.TySub Θ .bot τ) :
    Network.TySub Θ .bot (.arrow .bot ē τ) :=
  Network.TySub.trans _ _ _ (.bot_unfold)
    (.arrow .bot .bot .bot τ _ _ .bot h ⟨List.nil_subset _, hpn⟩)

def Network.Ty.depth : Network.Ty → Nat
  | .base _ => 0
  | .bot => 0
  | .arrow t1 _ t2 => 1 + t1.depth + t2.depth

-- ─── §5.3 Theorem: Projection preserves typing ────────────────────────────────
--
-- If  Θ ; Γ ⊢ M : T | ē  (choreo, signed F / D_c), and D_n is a valid projection
-- of D_c (via hDn : IsProjProcDefs), then for every participant p ∈ Θ there exists
-- a network process PM such that:
--   (1)  ProjChoreo F D_c hWFF hWFD p Γ M PM
--   (2)  (Θ \ {p}) ; projCtx Γ p ⊢_N PM : projTy T p | projEffRow ē p
--          (signed projCEffSigs F / D_n)

/-- `MergeProc` preserves typing: merging two projected branches (e.g. from
projecting `ite`/`offer` for a non-participant) that both have type `τ | ē`
yields a merged process of the same type. -/
theorem lem_MergeProc_typed
    (hMerge : MergeProc PM1 PM2 merged)
    (hTyped1 : Network.TypedN F D Γ Θ PM1 τ ē) (hTyped2 : Network.TypedN F D Γ Θ PM2 τ ē) :
    Network.TypedN F D Γ Θ merged τ ē := by
  cases hMerge with
  | merge_bot => exact hTyped1
  | merge_offer bs1 bs2 p hBs1 hBs2 hDisjoint =>
    -- `hTyped1 : TypedN ... (.offer p bs1) τ ē` might be derived through `.sub` layers
    -- wrapping the actual `offer` constructor, so a bare `match`/`cases` on it can't see
    -- through to `hp`/`hNe1`/`hBr1s` directly; `Network.lem_inv_offer` peels those off.
    obtain ⟨hp, hNe1, hBr1s⟩ := Network.lem_inv_offer F D Γ Θ p bs1 τ ē hTyped1
    obtain ⟨-, -, hBr2s⟩ := Network.lem_inv_offer F D Γ Θ p bs2 τ ē hTyped2
    have hBrs : ∀ (l : BrLabel) (P : Proc), (l, P) ∈ bs1 ++ bs2 → Network.TypedN F D Γ Θ P τ ē := by
      intro l P h
      simp only [List.mem_append] at h
      cases h with
      | inl h1 => exact hBr1s l P h1
      | inr h2 => exact hBr2s l P h2
    exact Network.TypedN.offer _ _ _ _ _ _ hp
      (fun h => hNe1 (by cases bs1 with | nil => rfl | cons a as => exact absurd h (by simp)))
      hBrs

/-- **EPP preserves typing.** If a choreography `M` is well-typed with
`T | ē`, then for every participant `p` its projection `PM` (via
`ProjChoreo`) is a well-typed Network process at the projected type and
effect row (`projTy T p | projEffRow ē p`), against the projected global
environment `D_n`. This is the central correctness result for endpoint
projection at the type level. -/
theorem proj_type_preservation
    (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c) (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (D_n : List Network.ProcDef)
    (hDn : IsProjProcDefs F D_c hWFF hWFD D_n)
    -- (Θ : PCtx) (Γ : List Choreo.Ty) (M : Choreo.Choreo)
    -- (T : Choreo.Ty) (ē : List Effect)
    (hTyped : TypedC F D_c Θ Γ M T ē) :
    ∀ p, ∀ PM : Network.Proc, ProjChoreo F D_c hWFF hWFD p Γ M PM →
      Network.TypedN (projCEffSigs F) D_n (Θ \ {p})
        (projCtx Γ p) PM (projTy T p) (projEffRow ē p) := by
  induction hTyped with
  | com Θ Γ p q α hp hq =>
    intro r PM hProj
    have hEff : projEffRow [] r = [] := by simp [projEffRow]
    cases hProj with
    | val _ _ _ hv =>
      cases hv with
      | com_send _ _ hpq =>
        -- r unified with p (sender); PM = .val (.send q); hpq : p ≠ q
        have hTy : projTy (.arrow (.baseat α p) [] [] (.baseat α q)) p =
            .arrow (.base α) [] .bot := by
          simp [projTy, Choreo.pnTy, projEffRow, hpq]
        rw [hTy, hEff]
        exact Network.TypedN.send _ _ q (.base α)
          (by simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hq, hpq.symm⟩)
          (by simp [Network.pnTy])
      | com_recv _ _ hpq =>
        -- r unified with q (receiver); PM = .val (.recv p); hpq : q ≠ p
        have hTy : projTy (.arrow (.baseat α p) [] [] (.baseat α q)) q =
            .arrow .bot [] (.base α) := by
          simp [projTy, Choreo.pnTy, projEffRow, hpq]
        rw [hTy, hEff]
        exact Network.TypedN.recv _ _ p (.base α)
          (by simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hp, hpq.symm⟩)
          (by simp [Network.pnTy])
      | com_bot _ _ _ hq' hr' =>
        -- r stays (observer); PM = .val .bot; hq' : r ≠ p, hr' : r ≠ q
        have hTy : projTy (.arrow (.baseat α p) [] [] (.baseat α q)) r = .bot := by
          simp [projTy, Choreo.pnTy, hq', hr']
        rw [hTy, hEff]
        exact Network.TypedN.bot _ _
  | sel Θ Γ p q l m t ē hp hq hm ihm =>
    -- select_sender: r unified to p (sender), PM = .select q l PM'; TypedN.choose (q ∈ Θ \ {p})
    -- select_receiver: r unified to q (receiver), PM = .offer p [(l, PM')]; TypedN.offer (p ∈ Θ \ {q})
    -- select_obs: r stays (observer), PM = PM'; IH directly
    intro r PM hProj
    cases hProj with
    | select_sender _ _ _ _ PM' hpq hM' =>
      -- r unified with p; hpq : p ≠ q
      exact Network.TypedN.choose _ _ q l PM' _ _
        (by simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hq, hpq.symm⟩)
        (ihm hΓ p PM' hM')
    | select_receiver _ _ _ _ PM' hpq hM' =>
      -- r unified with q; hpq : q ≠ p
      apply Network.TypedN.offer
      · simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hp, hpq.symm⟩
      · simp
      · intro l' P' h
        simp only [List.mem_singleton] at h
        cases h
        exact ihm hΓ q PM' hM'
    | select_obs _ _ _ _ _ _ _ _ hM' =>
      -- PM is the outer variable unified with the constructor's PM
      exact ihm hΓ r PM hM'
  | var Θ Γ x t hLookup hpn =>
    -- var_in: r ∈ pnTy t, PM = .val (.var x); TypedN.var
    -- var_bot: r ∉ pnTy t, PM = .val .bot; TypedN.bot
    intro r PM hProj
    have hEff : projEffRow [] r = [] := by simp [projEffRow]
    cases hProj with
    | val _ _ _ hv =>
      cases hv with
      | var_in _ _ _ _ =>
        have hCtxLookup : (projCtx Γ r)[x]? = some (projTy t r) := by
          unfold projCtx; rw [List.getElem?_map, hLookup]; rfl
        have hTinΓ : t ∈ Γ := List.mem_of_getElem? hLookup
        rw [hEff]
        exact Network.TypedN.var _ _ _ _ hCtxLookup
          -- GAP: needs `TyEffNodup t` (see the note on `EffRowNodup`) — `t` here comes
          -- opaquely from Γ, so this isn't derivable from `hpn : Choreo.pnTy t ⊆ Θ` alone.
          ((lem_pnTy_projTy_sub (hΓ _ hTinΓ)).trans (Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)))
      | var_bot _ _ hL hp' =>
        have hTy : projTy t r = .bot :=
          projTy_bot_of_not_mem ((Option.some.inj (hL.symm.trans hLookup)) ▸ hp')
        rw [hTy, hEff]; exact Network.TypedN.bot _ _
  | const Θ Γ c q hqΘ =>
    -- const_in: r = q (unified), PM = .val (.const c); TypedN.const
    -- const_bot: r ≠ q, PM = .val .bot; TypedN.bot
    intro r PM hProj
    have hEff : projEffRow [] r = [] := by simp [projEffRow]
    cases hProj with
    | val _ _ _ hv =>
      cases hv with
      | const_in _ _ =>
        -- r = q unified; projTy (.baseat (constTy c) q) q = .base (constTy c)
        have hTy : projTy (.baseat (constTy c) q) q = .base (constTy c) := by
          simp [projTy]
        rw [hTy, hEff]; exact Network.TypedN.const _ _ _
      | const_bot _ _ _ heq =>
        -- heq : r ≠ q; projTy (.baseat (constTy c) q) r = .bot
        have hpn : r ∉ Choreo.pnTy (.baseat (constTy c) q) := by simp [Choreo.pnTy, heq]
        have hTy : projTy (.baseat (constTy c) q) r = .bot := projTy_bot_of_not_mem hpn
        rw [hTy, hEff]; exact Network.TypedN.bot _ _
  | abs Θ Γ t t' ps ē body hBody hNodup hpn ihm =>
    intro r PM hProj
    have hEff : projEffRow [] r = [] := by simp [projEffRow]
    -- lem_pn_in_pctx: pnChoreo (t :: Γ) body ⊆ pnTy (.arrow t ps ē t')
    have hpnChoreo := (Choreo.lem_pn_in_pctx hWFF hWFD hBody).1
    cases hProj with
    | val _ _ _ hv =>
      cases hv with
      | lam_in _ _ _ _ hp hb =>
        -- hp : r ∈ pnTy t ∨ r ∈ pnChoreo (t :: Γ) body
        -- hb : ProjChoreo ... r (t :: Γ) body bodyP
        -- PM = .val (.lam (projTy t r) bodyP)
        -- In both sub-cases r ∈ pnTy (.arrow t ps ē t'):
        --   r ∈ pnTy t : directly (pnTy t ⊆ pnTy (.arrow ...) via union)
        --   r ∈ pnChoreo body : from hpnChoreo
        have hrpn : r ∈ Choreo.pnTy (.arrow t ps ē t') := by
          rcases hp with h | h
          · simp only [Choreo.pnTy, Finset.mem_union, List.mem_toFinset]
            exact Or.inl (Or.inl (Or.inr h))
          · exact hpnChoreo h
        have hIH := ihm (by simp; exact ⟨hNodup, hΓ⟩) r _ hb
        -- hIH : TypedN ... (pnTy (.arrow t ps ē t') \ {r}) (projCtx (t :: Γ) r) bodyP (projTy t' r) (projEffRow ē r)
        have hCtx : projCtx (t :: Γ) r = projTy t r :: projCtx Γ r := by
          simp [projCtx]
        rw [hCtx] at hIH
        rw [projTy_arrow_of_mem hrpn, hEff]
        obtain ⟨hWFt', hWFē⟩ := Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hBody (by simp; exact ⟨hNodup, hΓ⟩)
        -- apply Network.TypedN.abs
        -- Need TypedN (Θ \ {r}) (projTy t r :: projCtx Γ r) bodyP (projTy t' r) (projEffRow ē r)
        -- hIH gives (pnTy (.arrow t ps ē t') \ {r}); need monotonicity since
        -- pnTy (.arrow t ps ē t') \ {r} ⊆ Θ \ {r} (from hpn)
        -- TODO: requires TypedN_mono : Θ₁ ⊆ Θ₂ → TypedN F D Θ₁ Γ P τ ē → TypedN F D Θ₂ Γ P τ ē
        have hPn : Choreo.pnTy (.arrow t ps ē t') \ {r} ⊆ Θ \ {r} := by
          exact Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)
        have h := Network.lem_pctx_extend _ _ _ _ _ _ _ _ hIH hPn
        exact Network.TypedN.abs _ _ _ _ _ _ h
          (by
            rw [← projTy_arrow_of_mem hrpn]
            -- GAP: needs `TyEffNodup (.arrow t ps ē t')` (see `EffRowNodup` note).
            exact (lem_pnTy_projTy_sub (by simp [Choreo.TyEffNodup]; exact ⟨hWFē, hNodup, hWFt'⟩)).trans
              (Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)))
      | lam_bot _ _ _ _ hp hb =>
        -- hp : ¬(r ∈ pnTy t ∨ r ∈ pnChoreo (t :: Γ) body)
        -- PM = .val .bot
        rw [hEff]
        rw [not_or] at hp
        by_cases hrpn : r ∈ Choreo.pnTy (.arrow t ps ē t')
        · -- r ∈ pnTy (.arrow t ps ē t'); r ∉ pnTy t (hp.1) and r ∉ pnChoreo body (hp.2).
          -- Route through `lem_proj_bot_typed` (r ∉ pnChoreo body ⇒ body projects to ⊥ for r)
          -- and the already-complete `lem_TySub_bot_of_typed_bot`, rather than needing any
          -- new subtyping rule: this resolves what was flagged as a possible semantic gap.
          rw [projTy_arrow_of_mem hrpn, projTy_bot_of_not_mem hp.1]
          have hBotProj := lem_proj_bot_typed hBody hWFF hWFD (by simp; exact ⟨hNodup, hΓ⟩) hp.2
          have hTN := ihm (by simp; exact ⟨hNodup, hΓ⟩) r _ hBotProj
          have hPn : Choreo.pnTy (.arrow t ps ē t') \ {r} ⊆ Θ \ {r} :=
            Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)
          have hBotSub := Network.TySub_mono hPn (lem_TySub_bot_of_typed_bot hTN)
          have hWFBody := Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hBody (by simp; exact ⟨hNodup, hΓ⟩)
          have hEffPn : Network.pnEffRow (projEffRow ē r) ⊆ Θ \ {r} := by
            have hEffSub : Choreo.pnEffRow ē ⊆ Θ := by
              refine Finset.Subset.trans ?_ hpn
              simp only [Choreo.pnTy]
              exact Finset.subset_union_right
            -- GAP: needs `EffRowNodup ē` (see the note on `EffRowNodup`).
            exact (lem_pnEffRow_projEffRow_sub hWFBody.2).trans
              (Finset.sdiff_subset_sdiff hEffSub (Finset.Subset.refl _))
          exact Network.TypedN.sub _ _ _ _ _ _ _ (Network.TypedN.bot _ _)
            (lem_TySub_bot_arrow (projTy t' r) (projEffRow ē r) hEffPn hBotSub)
            ⟨List.nil_subset _, by simp [Network.pnEffRow]⟩
        · -- r ∉ pnTy (.arrow t ps ē t'): projTy = .bot, PM = .val .bot
          rw [projTy_bot_of_not_mem hrpn]
          exact Network.TypedN.bot _ _
  | app Θ Γ v m t t' ps ē hm1 hm2 ihm1 ihm2 =>
    intro r PM hProj
    cases hProj with
    | app_in _ _ _ vP mP hp h1 h2 =>
      -- PM = .app P1 P2
      have hP1 := ihm1 hΓ r _ (ProjChoreo.val _ _ _ h1)
      have hP2 := ihm2 hΓ r _ h2
      by_cases hrpn : r ∈ Choreo.pnTy (.arrow t ps ē t')
      · rw [projTy_arrow_of_mem hrpn] at hP1
        exact Network.TypedN.app _ _ _ _ _ _ _ hP1 hP2
      · rw [projTy_bot_of_not_mem hrpn] at hP1
        simp [pnTy] at hrpn
        rw [projTy_bot_of_not_mem hrpn.2.1] at hP2
        rw [projTy_bot_of_not_mem hrpn.2.2.1]
        have hWFm2 := Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm2 hΓ
        have hEffPn : Network.pnEffRow (projEffRow ē r) ⊆ Θ \ {r} := by
          have hEffSub := (Choreo.lem_pn_in_pctx hWFF hWFD hm1).2.2
          -- GAP: needs `EffRowNodup ē` (see the note on `EffRowNodup`).
          exact (lem_pnEffRow_projEffRow_sub hWFm2.2).trans
            (Finset.sdiff_subset_sdiff hEffSub (Finset.Subset.refl _))
        exact Network.TypedN.app _ _ _ _ _ _ _
          (Network.TypedN.sub _ _ _ _ _ _ _ hP1
            (lem_TySub_bot_arrow .bot (projEffRow ē r) hEffPn Network.TySub.bot)
            ⟨List.Subset.refl _, hEffPn⟩)
          hP2
    | app_bot _ _ _ vP mP hp h1 h2 =>
      -- PM = .val .bot; r ∉ pnChoreo Γ m1, r ∉ pnChoreo Γ m2
      have hP1 := ihm1 hΓ r _ (ProjChoreo.val _ _ _ h1)
      have hP2 := ihm2 hΓ r _ h2
      rw [not_or] at hp
      rw [(lem_proj_bot_val h1).mpr hp.1] at hP1
      rw [(lem_proj_bot h2).mpr hp.2] at hP2
      have hWFm2 := Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm2 hΓ
      have hEffPn : Network.pnEffRow (projEffRow ē r) ⊆ Θ \ {r} := by
        have hEffSub := (Choreo.lem_pn_in_pctx hWFF hWFD hm1).2.2
        -- GAP: needs `EffRowNodup ē` (see the note on `EffRowNodup`).
        exact (lem_pnEffRow_projEffRow_sub hWFm2.2).trans
          (Finset.sdiff_subset_sdiff hEffSub (Finset.Subset.refl _))
      by_cases hrpn : r ∈ Choreo.pnTy (.arrow t ps ē t')
      · rw [projTy_arrow_of_mem hrpn] at hP1
        exact Network.TypedN.sub _ _ _ _ _ _ _ (Network.TypedN.bot _ _)
          (Network.lem_TySub_bot_codomain _ _ _ (lem_TySub_bot_of_typed_bot hP1) rfl)
          ⟨List.nil_subset _, hEffPn⟩
      · simp [pnTy] at hrpn
        rw [projTy_bot_of_not_mem hrpn.2.2.1]
        exact Network.TypedN.sub _ _ _ _ _ _ _ (Network.TypedN.bot _ _) (Network.TySub.bot)
          ⟨List.nil_subset _, hEffPn⟩
  | ite Θ Γ m m1 m2 q t ē hqΘ hCond hBranch1 hBranch2 ihCond ih1 ih2 =>
    intro r PM hProj
    cases hProj with
    | ite_owner _ _ _ _ PM_c PM1 PM2 hM hM1 hM2 =>
      -- q is the condition owner (r unified with q)
      have hcondTy : projTy (.baseat "Bool" q) q = .base "Bool" := by simp [projTy]
      have hTN_c := ihCond hΓ q PM_c hM; rw [hcondTy] at hTN_c
      exact Network.TypedN.ite _ _ PM_c PM1 PM2 _ _ hTN_c (ih1 hΓ q PM1 hM1) (ih2 hΓ q PM2 hM2)
    | ite_obs_in _ _ _ _ PM_c PM1 PM2 merged hpM q' hpq hM hM1 hM2 hMerge =>
      -- r ≠ condition owner; r ∈ pnChoreo Γ m; PM = .app (.val (.lam .bot (shift merged))) PM_c
      have hcondBot : projTy (.baseat "Bool" q) r = .bot :=
        projTy_bot_of_not_mem (by simp [Choreo.pnTy]; exact hpq)
      have hTNc := ihCond hΓ r PM_c hM
      rw [hcondBot] at hTNc
      have hMergedTyped := lem_MergeProc_typed hMerge (ih1 hΓ r PM1 hM1) (ih2 hΓ r PM2 hM2)
      have hWeaken := Network.lem_weakening_general (projCEffSigs F) D_n (Θ \ {r})
        (projCtx Γ r) [Network.Ty.bot] [] merged (projTy t r) (projEffRow ē r) hMergedTyped
      simp only [List.nil_append, List.length_nil, List.singleton_append, List.length_cons,
        Nat.zero_add] at hWeaken
      have hWFbr1 := Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hBranch1 hΓ
      have hpnTyT : Choreo.pnTy t ⊆ Θ :=
        (Choreo.lem_pn_in_pctx hWFF hWFD hBranch1).2.1
      have hpnEffT : Choreo.pnEffRow ē ⊆ Θ :=
        (Choreo.lem_pn_in_pctx hWFF hWFD hBranch1).2.2
      have hEffPn : Network.pnEffRow (projEffRow ē r) ⊆ Θ \ {r} :=
        -- GAP: needs `EffRowNodup ē` (see the note on `EffRowNodup`).
        (lem_pnEffRow_projEffRow_sub hWFbr1.2).trans
          (Finset.sdiff_subset_sdiff hpnEffT (Finset.Subset.refl _))
      have hAbsPn : Network.pnTy (.arrow .bot (projEffRow ē r) (projTy t r)) ⊆ Θ \ {r} := by
        simp only [Network.pnTy, Finset.union_subset_iff]
        refine ⟨⟨by simp, ?_⟩, hEffPn⟩
        -- GAP: needs `TyEffNodup t` (see the note on `EffRowNodup`).
        exact (lem_pnTy_projTy_sub hWFbr1.1).trans
          (Finset.sdiff_subset_sdiff hpnTyT (Finset.Subset.refl _))
      exact Network.TypedN.app _ _ _ _ _ _ _
        (Network.TypedN.sub _ _ _ _ _ [] (projEffRow ē r)
          (Network.TypedN.abs _ _ _ _ _ _ hWeaken hAbsPn)
          (Network.TySub.refl _ _ hAbsPn) ⟨List.nil_subset _, hEffPn⟩)
        hTNc
    | ite_obs_out _ _ _ _ PM1 PM2 merged hpM q' hpq hM1 hM2 hMerge =>
      -- r ∉ pnChoreo Γ m; PM = merged; need TypedN merged (projTy t r) (projEffRow ē r)
      exact lem_MergeProc_typed hMerge (ih1 hΓ r PM1 hM1) (ih2 hΓ r PM2 hM2)
  | letIn Θ Γ t1 t2 m1 m2 ē hpn hm1 hm2 ihm1 ihm2 =>
    intro r PM hProj
    have hWFm1 := Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ
    have hCtx : projCtx (t1 :: Γ) r = projTy t1 r :: projCtx Γ r := by simp [projCtx]
    cases hProj with
    | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
      -- PM = .app (.val (.lam (projTy t1 r) P2)) P1
      -- ihm2 gives P2 typed under projTy t1 r :: projCtx Γ r
      have hP2 := ihm2 (by simp; exact ⟨hWFm1.1, hΓ⟩) r P2 h2; rw [hCtx] at hP2
      have hpnT2 : Choreo.pnTy t2 ⊆ Θ := (Choreo.lem_pn_in_pctx hWFF hWFD hm2).2.1
      have hpnEff : Choreo.pnEffRow ē ⊆ Θ := (Choreo.lem_pn_in_pctx hWFF hWFD hm2).2.2
      have hWFm1 := Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ
      have hWFm2 := Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm2 (by simp; exact ⟨hWFm1.1, hΓ⟩)
      have hEffPn : Network.pnEffRow (projEffRow ē r) ⊆ Θ \ {r} :=
        -- GAP: needs `EffRowNodup ē` (see the note on `EffRowNodup`).
        (lem_pnEffRow_projEffRow_sub hWFm1.2).trans (Finset.sdiff_subset_sdiff hpnEff (Finset.Subset.refl _))
      have hAbsPn : Network.pnTy (.arrow (projTy t1 r) (projEffRow ē r) (projTy t2 r)) ⊆ Θ \ {r} := by
        simp only [Network.pnTy, Finset.union_subset_iff]
        -- GAP: needs `TyEffNodup t1`/`TyEffNodup t2` (see the note on `EffRowNodup`).
        exact ⟨⟨(lem_pnTy_projTy_sub hWFm1.1).trans (Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)),
                (lem_pnTy_projTy_sub hWFm2.1).trans (Finset.sdiff_subset_sdiff hpnT2 (Finset.Subset.refl _))⟩,
              hEffPn⟩
      -- abs: typed under projCtx Γ r at [] effects (a lambda value itself raises none)
      have hAbs : Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (.val (.lam (projTy t1 r) P2)) (.arrow (projTy t1 r) (projEffRow ē r) (projTy t2 r)) [] :=
        Network.TypedN.abs _ _ _ _ _ _ hP2 hAbsPn
      -- sub: lift [] to projEffRow ē r so it matches hP1's effect row
      have hAbsSub := Network.TypedN.sub _ _ _ _ _ [] (projEffRow ē r) hAbs
        (Network.TySub.refl _ _ hAbsPn) ⟨List.nil_subset _, hEffPn⟩
      have hP1 := ihm1 hΓ r P1 h1
      exact Network.TypedN.app _ _ _ _ _ _ _ hAbsSub hP1
    | letIn_obs _ _ _ _ _ hp h2 =>
      -- r ∉ pnTy t1 (so projTy t1 r = .bot) and r ∉ pnChoreo Γ m1.
      -- ihm2 gives (shiftProc 0 1 PM) typed under .bot :: projCtx Γ r; the extra binder
      -- is never used (it's exactly what `letIn_obs`'s shiftProc-shape hypothesis
      -- witnesses), so substituting `.bot` for it and cancelling the shift recovers PM
      -- typed under the smaller context — no new "binder-removal" lemma needed, the
      -- combination of `lem_varSub_proc` + `lem_subst_shift_cancel` already suffices.
      rw [not_or] at hp
      have hIH := ihm2 (by simp; exact ⟨hWFm1.1, hΓ⟩) r _ h2
      rw [hCtx, projTy_bot_of_not_mem hp.1] at hIH
      have hSub := Network.lem_varSub_proc _ _ _ _ _ _ _ _ _ hIH (Network.TypedN.bot _ _)
      rwa [Network.lem_subst_shift_cancel 0 .bot PM] at hSub
  | call Θ Γ f ps qs t ē body hInD hLen hNodup hps =>
    -- Choreography: .call f ps, type = substPNamesTy qs ps t, effs = substPNamesEffRow qs ps ē
    -- r ∈ ps at position i: ProjChoreo.call_in → .call (f ++ "_" ++ i) (ps.eraseIdx i)
    --   Need network ProcDef with name (f ++ "_" ++ i) in D_n, obtained from hDn.
    --   Key auxiliary lemma needed:
    --     projTy (substPNamesTy qs ps t) r = substPNamesTy (qs.eraseIdx i) (ps.eraseIdx i) (projTy t r)
    --     (projection commutes with process-name substitution)
    -- r ∉ ps: ProjChoreo.call_bot → .val .bot; MISMATCH
    intro r PM hProj
    cases hProj with
    | call_in _ _ _ i hIdx =>
      have hilt : i < ps.length := (List.findIdx?_eq_some_iff_getElem.mp hIdx).1
      have hr : ps[i]? = some r := by
        have h2 := (List.findIdx?_eq_some_iff_getElem.mp hIdx).2.1
        simp only [beq_iff_eq] at h2
        rw [List.getElem?_eq_getElem hilt, h2]
      have hiltq : i < qs.length := hLen ▸ hilt
      obtain ⟨q0, hq0⟩ : ∃ q0, qs[i]? = some q0 := ⟨qs[i], List.getElem?_eq_getElem hiltq⟩
      obtain ⟨-, hqsNodup, -, hPnT, hPnE⟩ := hWFD.2 _ hInD
      -- GAP: needs `TyEffNodup t`/`EffRowNodup ē` (see the note on `EffRowNodup`) —
      -- not tracked by `WFProcDef`, which only bounds `pnTy`/`pnEffRow` as Finsets.
      have hNDt : Choreo.TyEffNodup t := (hWFD.2 _ hInD).2.2.2.2.2.1
      have hNDē : Choreo.EffRowNodup ē := (hWFD.2 _ hInD).2.2.2.2.2.2
      obtain ⟨Pbody, hBodyProj⟩ := hDn.2.1 ⟨f, qs, t, ē, body⟩ hInD i q0 hq0
      have hNdMem : (⟨f ++ "_" ++ toString i, qs.eraseIdx i, projTy t q0, projEffRow ē q0, Pbody⟩ : Network.ProcDef) ∈ D_n :=
        (hDn.1 _).mpr ⟨⟨f, qs, t, ē, body⟩, hInD, ProjCProcDef.mk _ i q0 Pbody hq0 hBodyProj⟩
      have hLenErase : (ps.eraseIdx i).length = (qs.eraseIdx i).length := by
        rw [List.length_eraseIdx, List.length_eraseIdx, if_pos hilt, if_pos hiltq, hLen]
      have hNodupErase : (ps.eraseIdx i).Nodup := hNodup.eraseIdx i
      have hInΘ : ∀ p, p ∈ ps.eraseIdx i → p ∈ Θ \ {r} := by
        intro p hp
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨hps (List.mem_toFinset.mpr (List.eraseIdx_subset hp)), ?_⟩
        exact fun heq => nodup_eraseIdx_findIdx_not_mem hNodup hIdx (heq ▸ hp)
      have heffNet : projEffRow (Choreo.substPNamesEffRow qs ps ē) r =
          Network.substPNamesEffRow (qs.eraseIdx i) (ps.eraseIdx i) (projEffRow ē q0) :=
        lem_projEffRow_substPNames hqsNodup hNodup hLen hq0 hr (hWFD.2 _ hInD).2.2.2.2.1 hNDē
      rw [lem_projTy_substPNames hqsNodup hNodup hLen hq0 hr hPnT hNDt, heffNet]
      exact Network.TypedN.call _ _ _ _ _ _ _ _ hNdMem hLenErase hNodupErase hInΘ
    | call_bot _ _ _ hIdx =>
      have hrps : r ∉ ps.toFinset := by
        rw [List.findIdx?_eq_none_iff] at hIdx
        intro hmem
        have := hIdx r (List.mem_toFinset.mp hmem)
        simp at this
      obtain ⟨-, -, -, hPnT, hPnE, _⟩ := hWFD.2 _ hInD
      have hty : projTy (Choreo.substPNamesTy qs ps t) r = .bot :=
        projTy_bot_of_not_mem (fun h => hrps (Choreo.lem_procsub_in_ty qs ps t hLen hPnT h))
      have heff : projEffRow (Choreo.substPNamesEffRow qs ps ē) r = [] := by
        rw [projEffRow_eq_filterMap]
        apply List.filterMap_eq_nil_iff.mpr
        intro e he
        simp only [Choreo.substPNamesEffRow, List.mem_map] at he
        obtain ⟨e0, he0, rfl⟩ := he
        rw [projEffect_eq_none_iff, List.findIdx?_eq_none_iff]
        intro q hq
        simp only [Choreo.substPNamesEffect] at hq
        obtain ⟨q0, hq0mem, rfl⟩ := List.mem_map.mp hq
        simp only [Bool.eq_false_iff, ne_eq, beq_iff_eq]
        exact fun heq => hrps (List.mem_toFinset.mpr (heq ▸
          Choreo.lem_procsub_in_p qs ps q0
            (List.mem_toFinset.mp (hPnE (mem_pnEffRow_iff.mpr ⟨e0, he0, hq0mem⟩))) hLen))
      rw [hty, heff]
      exact Network.TypedN.bot _ _
  | handle Θ Γ m h t ē qs rs sig
      hSig hName hParams hLen hNodup hEffVarTy hContVarTy hSubset hpn
      hEffBody hRetBody hM ihEffBody ihRetBody ihM =>
    -- ihEffBody : ∀ r ∈ pnTy h.contVarTy, ∃ PE, ProjChoreo ... r (h.contVarTy :: h.effVarTy :: Γ) h.effBody PE
    --              ∧ TypedN ... (projCtx (h.contVarTy :: h.effVarTy :: Γ) r) PE (projTy t r) (projEffRow ē r)
    -- ihRetBody : ∀ r ∈ pnTy h.contVarTy, ∃ PR, ProjChoreo ... r (h.retVarTy :: Γ) h.retBody PR
    --              ∧ TypedN ... (projCtx (h.retVarTy :: Γ) r) PR (projTy t r) (projEffRow ē r)
    -- ihM       : ∀ r ∈ h.eff.params.toFinset, ∃ PM_m, ProjChoreo ... r Γ m PM_m
    --              ∧ TypedN ... (projCtx Γ r) PM_m (projTy h.retVarTy r) (projEffRow (h.eff :: ē) r)
    -- r ∈ h.eff.params: ProjChoreo.handle_in; construct ProjHandlerInScope; TypedN.handle
    --   projEffect h.eff r = some eff' (since r ∈ h.eff.params)
    --   ihM applies (r ∈ h.eff.params.toFinset)
    -- r ∉ h.eff.params ∧ r ∈ pnCHandler Γ h: ProjChoreo.handle_handler
    --   ProjHandlerOutOfScope; TypedN.app + fixpoint construction
    -- r ∉ h.eff.params ∧ r ∉ pnCHandler Γ h: ProjChoreo.handle_bot; PM = PM_m from ihM
    --   NOTE: ihM requires r ∈ h.eff.params.toFinset. Since r ∉ h.eff.params here, ihM
    --   does not directly apply. The handled term m is typed under h.eff.params.toFinset,
    --   not Θ. We need r to also participate in m's participant set, which is a subtlety.
    --   PENDING: this sub-case needs careful analysis.
    intro r PM hProj
    obtain ⟨_, _, _, _, _, _, _, hWFtx, hWFtr, hWFtk, _⟩ := Choreo.lem_inv_handle hWFF hWFD hΓ (Choreo.TypedC.handle _ _ _ _ _ _ _ _ _ hSig hName hParams hLen hNodup hEffVarTy hContVarTy hSubset hpn
          hEffBody hRetBody hM)
    have hWFret := Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hRetBody (by simp; exact ⟨hWFtr, hΓ⟩)
    cases hProj with
    | handle_in _ _ _ PM_m h hps hM hHandler =>
      have ihM := ihM hΓ r PM_m hM
      cases hHandler with
      | mk _ eff tx tk tr effBody retBody neff PeffBody PretBody heff hProjEff hProjRet =>
        have ihEffBody := ihEffBody (by simp; exact ⟨hWFtk, hWFtx, hΓ⟩) r _ hProjEff
        have ihRetBody := ihRetBody (by simp; exact ⟨hWFtr, hΓ⟩) r _ hProjRet
        simp only [Choreo.CHandler.eff, Choreo.CHandler.effVarTy, Choreo.CHandler.retVarTy,
          Choreo.CHandler.contVarTy] at *
        obtain ⟨i, hIdx, rfl⟩ := projEffect_eq_some_iff.mp heff
        have hilt : i < eff.params.length := (List.findIdx?_eq_some_iff_getElem.mp hIdx).1
        have hiltq : i < qs.length := hLen ▸ hilt
        obtain ⟨q0, hq0⟩ : ∃ q0, qs[i]? = some q0 := ⟨qs[i], List.getElem?_eq_getElem hiltq⟩
        have hr : eff.params[i]? = some r := by
          have h3 := (List.findIdx?_eq_some_iff_getElem.mp hIdx).2.1
          simp only [beq_iff_eq] at h3
          rw [List.getElem?_eq_getElem hilt, h3]
        have hqsNodup : qs.Nodup := hParams ▸ (hWFF.2 sig hSig).1
        obtain ⟨_, hArgSubQs, hRetSubQs, _⟩ := hWFF.2 sig hSig
        -- GAP: needs `TyEffNodup sig.argType`/`sig.retType` (see the note on `EffRowNodup`).
        have hArgNodup : Choreo.TyEffNodup sig.argType := (hWFF.2 sig hSig).2.2.2.1
        have hRetNodup : Choreo.TyEffNodup sig.retType := (hWFF.2 sig hSig).2.2.2.2
        have hSigLen : i < sig.params.length := by rw [hParams]; exact hiltq
        have hLenErase : (eff.params.eraseIdx i).length = (qs.eraseIdx i).length := by
          rw [List.length_eraseIdx, List.length_eraseIdx, if_pos hilt, if_pos hiltq, hLen]
        have hEffParamsInTheta : eff.params.toFinset ⊆ Θ := hSubset.trans hpn
        have hInΘ : (eff.params.eraseIdx i).toFinset ⊆ Θ \ {r} := by
          intro p hp
          rw [List.mem_toFinset] at hp
          simp only [Finset.mem_sdiff, Finset.mem_singleton]
          refine ⟨hEffParamsInTheta (List.mem_toFinset.mpr (List.eraseIdx_subset hp)), ?_⟩
          exact fun heq => nodup_eraseIdx_findIdx_not_mem hNodup hIdx (heq ▸ hp)
        have hq0' : sig.params.getD i "" = q0 := by rw [hParams, List.getD_eq_getElem?_getD, hq0]; rfl
        have hEffVarTyEq : projTy tx r =
            Network.substPNamesTy (qs.eraseIdx i) (eff.params.eraseIdx i) (projCEffSigAt sig i).argType := by
          simp only [projCEffSigAt, hq0']
          rw [hEffVarTy]
          exact lem_projTy_substPNames hqsNodup hNodup hLen hq0 hr (hParams ▸ hArgSubQs) hArgNodup
        have hContVarTyEq : projTy tk r =
            .arrow (Network.substPNamesTy (qs.eraseIdx i) (eff.params.eraseIdx i) (projCEffSigAt sig i).retType)
              (projEffRow ē r) (projTy t r) := by
          have hrpn : r ∈ Choreo.pnTy tk := hSubset (List.mem_toFinset.mpr hps)
          rw [hContVarTy] at hrpn ⊢
          rw [projTy_arrow_of_mem hrpn]
          simp only [projCEffSigAt, hq0']
          congr 1
          exact lem_projTy_substPNames hqsNodup hNodup hLen hq0 hr (hParams ▸ hRetSubQs) hRetNodup
        have hCtx1 : projCtx (tk :: tx :: Γ) r = projTy tk r :: projTy tx r :: projCtx Γ r := by simp [projCtx]
        have hCtx2 : projCtx (tr :: Γ) r = projTy tr r :: projCtx Γ r := by simp [projCtx]
        rw [hCtx1] at ihEffBody
        rw [hCtx2] at ihRetBody
        have hPnMono : pnTy tk \ {r} ⊆ Θ \ {r} := Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)
        have hEffBodyMono := Network.lem_pctx_extend _ _ _ _ _ _ _ _ ihEffBody hPnMono
        have hRetBodyMono := Network.lem_pctx_extend _ _ _ _ _ _ _ _ ihRetBody hPnMono
        have hProjEffRowCons : projEffRow (eff :: ē) r =
            { name := eff.name ++ "_" ++ toString i, params := eff.params.eraseIdx i } :: projEffRow ē r := by
          simp only [projEffRow_eq_filterMap, List.filterMap_cons,
            projEffect_eq_some_iff.mpr ⟨i, hIdx, rfl⟩]
        have hMMono := Network.lem_pctx_extend _ _ _ _ _ _ _ _ ihM
          (Finset.sdiff_subset_sdiff hEffParamsInTheta (Finset.Subset.refl _))
        rw [hProjEffRowCons] at hMMono
        rw [hContVarTyEq, hEffVarTyEq] at hEffBodyMono
        rw [hEffVarTyEq, hContVarTyEq]
        refine Network.TypedN.handle _ _ (qs.eraseIdx i) _ _ _ _ (projCEffSigAt sig i)
          (projCEffSigAt_mem_projCEffSigs hSig i hSigLen) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hEffBodyMono hRetBodyMono hMMono
        · simp only [Network.Handler.eff, projCEffSigAt, hName]
        · simp only [projCEffSigAt, hParams]
        · simp only [Network.Handler.eff]; exact hLenErase
        · simp only [Network.Handler.eff]; exact hNodup.eraseIdx i
        · simp only [Network.Handler.eff, Network.Handler.effVarTy]
        · simp only [Network.Handler.eff, Network.Handler.contVarTy]
        · simp only [Network.Handler.eff]; exact hInΘ
    | handle_handler _ _ _ PM_m fixPoint hps hpnHandler hMProj hHandler =>
      have ihM := ihM hΓ r PM_m hMProj
      cases hHandler with
      | mk _ eff tx tk tr effBody retBody bodyEff bodyRet merged hProjEff hProjRet hMerge =>
        simp only [Choreo.CHandler.eff, Choreo.CHandler.effVarTy, Choreo.CHandler.contVarTy,
          Choreo.CHandler.retVarTy, Choreo.CHandler.retBody, Choreo.CHandler.effBody] at *
        -- WF facts about the effect signature (mirrors handle_in).
        have hqsNodup : qs.Nodup := hParams ▸ (hWFF.2 sig hSig).1
        obtain ⟨_, hArgSubQs, hRetSubQs, _⟩ := hWFF.2 sig hSig
        -- r ∉ eff.params excludes r from tx's and tr's own pn (same argument as handle_in).
        have hPnTxSub : pnTy tx ⊆ eff.params.toFinset := by
          rw [hEffVarTy]
          exact Choreo.lem_procsub_in_ty qs eff.params sig.argType hLen (hParams ▸ hArgSubQs)
        have hPnTrSub : pnTy tr ⊆ eff.params.toFinset :=
          (Choreo.lem_pn_in_pctx hWFF hWFD hM).2.1
        have hTxBot : projTy tx r = .bot :=
          projTy_bot_of_not_mem (fun hmem => hps (List.mem_toFinset.mp (hPnTxSub hmem)))
        have hTrBot : projTy tr r = .bot :=
          projTy_bot_of_not_mem (fun hmem => hps (List.mem_toFinset.mp (hPnTrSub hmem)))
        -- Key insight: every route by which r can participate at all (m, the effect's own
        -- params, effBody, retBody) factors through pnTy tk, so hpnHandler forces r ∈ pnTy tk
        -- unconditionally — there is no "r involved elsewhere but not via tk" sub-case.
        have hPnEffBodySub : pnChoreo (tk :: tx :: Γ) effBody ⊆ pnTy tk :=
          (Choreo.lem_pn_in_pctx hWFF hWFD hEffBody).1
        have hPnRetBodySub : pnChoreo (tr :: Γ) retBody ⊆ pnTy tk :=
          (Choreo.lem_pn_in_pctx hWFF hWFD hRetBody).1
        have hPnMSub : pnChoreo Γ m ⊆ pnTy tk :=
          (Choreo.lem_pn_in_pctx hWFF hWFD hM).1.trans hSubset
        have hPnCHandlerSub : pnCHandler Γ (Choreo.CHandler.mk eff tx tk effBody tr retBody) ⊆ pnTy tk := by
          simp only [Choreo.pnCHandler, Choreo.pnEff, Finset.union_subset_iff]
          exact ⟨⟨⟨⟨⟨hSubset, hPnTxSub.trans hSubset⟩, Finset.Subset.refl _⟩, hPnEffBodySub⟩,
                 hPnTrSub.trans hSubset⟩, hPnRetBodySub⟩
        have hRPnTk : r ∈ pnTy tk :=
          (Finset.mem_union.mp hpnHandler).elim (fun h => hPnMSub h) (fun h => hPnCHandlerSub h)
        -- So projTy tk r unfolds to an arrow whose domain (tk's own domain, always ⊆
        -- eff.params) is .bot, exactly matching the self-arrow's domain.
        have hTkDomSub : pnTy (Choreo.substPNamesTy qs eff.params sig.retType) ⊆ eff.params.toFinset :=
          Choreo.lem_procsub_in_ty qs eff.params sig.retType hLen (hParams ▸ hRetSubQs)
        have hTkDomBot : projTy (Choreo.substPNamesTy qs eff.params sig.retType) r = .bot :=
          projTy_bot_of_not_mem (fun hmem => hps (List.mem_toFinset.mp (hTkDomSub hmem)))
        have hTkEq : projTy tk r = .arrow .bot (projEffRow ē r) (projTy t r) := by
          rw [hContVarTy] at hRPnTk ⊢
          rw [projTy_arrow_of_mem hRPnTk, hTkDomBot]
        -- Simplify ihM's effect row: r ∉ eff.params means the head effect projects away.
        have hProjEffNone : projEffect eff r = none := by
          rw [projEffect_eq_none_iff, List.findIdx?_eq_none_iff]
          intro x hx
          simp only [Bool.eq_false_iff, ne_eq, beq_iff_eq]
          exact fun heq => hps (heq ▸ hx)
        have hProjEffRowCons : projEffRow (eff :: ē) r = projEffRow ē r := by
          simp [projEffRow_eq_filterMap, hProjEffNone]
        rw [hProjEffRowCons] at ihM
        have hEffParamsInTheta : eff.params.toFinset ⊆ Θ := hSubset.trans hpn
        have hMMono := Network.lem_pctx_extend _ _ _ _ _ _ _ _ ihM
          (Finset.sdiff_subset_sdiff hEffParamsInTheta (Finset.Subset.refl _))
        -- Type bodyEff/bodyRet (via ihEffBody/ihRetBody), widen Θ, then weaken/shift to align
        -- both under one common context, inserting the self-arrow type at the free slot.
        have hEffBodyTyped := ihEffBody (by simp; exact ⟨hWFtk, hWFtx, hΓ⟩) r bodyEff hProjEff
        have hRetBodyTyped := ihRetBody (by simp; exact ⟨hWFtr, hΓ⟩) r bodyRet hProjRet
        have hCtx1 : projCtx (tk :: tx :: Γ) r = projTy tk r :: projTy tx r :: projCtx Γ r := by simp [projCtx]
        have hCtx2 : projCtx (tr :: Γ) r = projTy tr r :: projCtx Γ r := by simp [projCtx]
        rw [hCtx1] at hEffBodyTyped
        rw [hCtx2] at hRetBodyTyped
        have hPnMono : pnTy tk \ {r} ⊆ Θ \ {r} := Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)
        have hEffBodyMono := Network.lem_pctx_extend _ _ _ _ _ _ _ _ hEffBodyTyped hPnMono
        have hRetBodyMono := Network.lem_pctx_extend _ _ _ _ _ _ _ _ hRetBodyTyped hPnMono
        rw [hTxBot] at hEffBodyMono
        rw [hTrBot] at hRetBodyMono
        have hEffBodyShift := Network.lem_weakening_general (projCEffSigs F) D_n (Θ \ {r})
          (projCtx Γ r) [Network.Ty.arrow .bot (projEffRow ē r) (projTy t r)] [projTy tk r, Network.Ty.bot]
          bodyEff (projTy t r) (projEffRow ē r) hEffBodyMono
        have hRetBodyShift1 := Network.lem_weakening_general (projCEffSigs F) D_n (Θ \ {r})
          (projCtx Γ r) [Network.Ty.arrow .bot (projEffRow ē r) (projTy t r)] [Network.Ty.bot]
          bodyRet (projTy t r) (projEffRow ē r) hRetBodyMono
        have hRetBodyShift2 := Network.lem_weakening_general (projCEffSigs F) D_n (Θ \ {r})
          (Network.Ty.bot :: Network.Ty.arrow .bot (projEffRow ē r) (projTy t r) :: projCtx Γ r)
          [projTy tk r] [] (Network.shiftProc 1 1 bodyRet) (projTy t r) (projEffRow ē r) hRetBodyShift1
        have hMergedTyped := lem_MergeProc_typed hMerge hEffBodyShift hRetBodyShift2
        -- Type the outer `.lam (projTy tk r) merged`.
        have hPnTContain : Choreo.pnTy t ⊆ Θ := by
          have hcv := hpn; rw [hContVarTy] at hcv
          intro x hx; apply hcv; simp only [Choreo.pnTy, Finset.mem_union]; tauto
        have hPnEContain : Choreo.pnEffRow ē ⊆ Θ := by
          have hcv := hpn; rw [hContVarTy] at hcv
          intro x hx; apply hcv; simp only [Choreo.pnTy, Finset.mem_union, hx]; simp
        have hEffRowPn : Network.pnEffRow (projEffRow ē r) ⊆ Θ \ {r} :=
          -- GAP: needs `EffRowNodup ē` (see the note on `EffRowNodup`).
          (lem_pnEffRow_projEffRow_sub hWFret.2).trans
            (Finset.sdiff_subset_sdiff hPnEContain (Finset.Subset.refl _))
        have hTPn : Network.pnTy (projTy t r) ⊆ Θ \ {r} :=
          -- GAP: needs `TyEffNodup t` (see the note on `EffRowNodup`).
          (lem_pnTy_projTy_sub hWFret.1).trans (Finset.sdiff_subset_sdiff hPnTContain (Finset.Subset.refl _))
        have hSelfPn : Network.pnTy (.arrow (Network.Ty.bot) (projEffRow ē r) (projTy t r)) ⊆ Θ \ {r} :=
          Finset.union_subset (Finset.union_subset (by simp [Network.pnTy]) hTPn) hEffRowPn
        have hAbsPn1 : Network.pnTy (.arrow (projTy tk r) (projEffRow ē r) (projTy t r)) ⊆ Θ \ {r} := by
          rw [hTkEq]
          exact Finset.union_subset (Finset.union_subset hSelfPn hTPn) hEffRowPn
        have hLamMerged := Network.TypedN.abs _ _ _ _ _ _ hMergedTyped hAbsPn1
        -- Type the inner `.lam (projTy tx r) (.app (.val (.var 2)) (.val .bot))`: `.var 2` is
        -- self, whose domain is `.bot` (= `projTy tr r`), matching `.val .bot` exactly. Both
        -- `.var`/`.bot` naturally have effect row `[]`; lift to `projEffRow ē r` via `.sub` so
        -- `TypedN.app` can thread a common effect row through.
        have hVar2 : Network.TypedN (projCEffSigs F) D_n (Θ \ {r})
            (projTy tx r :: Network.Ty.bot :: Network.Ty.arrow .bot (projEffRow ē r) (projTy t r) :: projCtx Γ r)
            (.val (.var 2)) (.arrow .bot (projEffRow ē r) (projTy t r)) [] :=
          Network.TypedN.var _ _ _ _ rfl hSelfPn
        have hVar2Lifted := Network.TypedN.sub _ _ _ _ _ [] (projEffRow ē r) hVar2
          (Network.TySub.refl _ _ hSelfPn) ⟨List.nil_subset _, hEffRowPn⟩
        have hBotLifted : Network.TypedN (projCEffSigs F) D_n (Θ \ {r})
            (projTy tx r :: Network.Ty.bot :: Network.Ty.arrow .bot (projEffRow ē r) (projTy t r) :: projCtx Γ r)
            (.val .bot) Network.Ty.bot (projEffRow ē r) :=
          Network.TypedN.sub _ _ _ _ _ [] (projEffRow ē r) (Network.TypedN.bot _ _)
            Network.TySub.bot ⟨List.nil_subset _, hEffRowPn⟩
        have hApp2 := Network.TypedN.app _ _ _ _ _ _ _ hVar2Lifted hBotLifted
        have hAbsPn2 : Network.pnTy (.arrow (projTy tx r) (projEffRow ē r) (projTy t r)) ⊆ Θ \ {r} := by
          rw [hTxBot]; exact hSelfPn
        have hLamInner := Network.TypedN.abs _ _ _ _ _ _ hApp2 hAbsPn2
        -- Assemble: apply the merged-continuation lambda to the inner self-calling lambda. Both
        -- naturally carry a domain (`projTy tk r`, `projTy tx r`) that's only *propositionally*
        -- `.bot`/SELF (via `hTkEq`/`hTxBot`) — since the underlying terms (`.lam (projTy tk r)
        -- merged`, `.lam (projTy tx r) (...)`) embed that annotation literally, we widen the
        -- *ascribed type* via `TypedN.sub`/`TySub.arrow` (which keeps the term fixed) rather than
        -- `rw`-ing the hypothesis directly (which would also silently rewrite the term itself,
        -- e.g. into `.lam .bot merged`, no longer matching the actual projected `fixProc`). Both
        -- also naturally have outer effect row `[]`; lift to `projEffRow ē r` as above.
        have hDomTk : Network.TySub (Θ \ {r})
            (.arrow Network.Ty.bot (projEffRow ē r) (projTy t r)) (projTy tk r) := by
          rw [hTkEq]; exact Network.TySub.refl _ _ hSelfPn
        have hLamMergedFixed := Network.TypedN.sub _ _ _ _ _ [] [] hLamMerged
          (Network.TySub.arrow _ _ _ _ _ _ hDomTk (Network.TySub.refl _ _ hTPn)
            ⟨List.Subset.refl _, hEffRowPn⟩)
          ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
        have hAbsPn1' : Network.pnTy
            (.arrow (.arrow Network.Ty.bot (projEffRow ē r) (projTy t r)) (projEffRow ē r) (projTy t r)) ⊆ Θ \ {r} :=
          Finset.union_subset (Finset.union_subset hSelfPn hTPn) hEffRowPn
        have hLamMergedLifted := Network.TypedN.sub _ _ _ _ _ [] (projEffRow ē r) hLamMergedFixed
          (Network.TySub.refl _ _ hAbsPn1') ⟨List.nil_subset _, hEffRowPn⟩
        have hDomTx : Network.TySub (Θ \ {r}) Network.Ty.bot (projTy tx r) := by
          rw [hTxBot]; exact Network.TySub.bot
        have hLamInnerFixed := Network.TypedN.sub _ _ _ _ _ [] [] hLamInner
          (Network.TySub.arrow _ _ _ _ _ _ hDomTx (Network.TySub.refl _ _ hTPn)
            ⟨List.Subset.refl _, hEffRowPn⟩)
          ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
        have hLamInnerLifted := Network.TypedN.sub _ _ _ _ _ [] (projEffRow ē r) hLamInnerFixed
          (Network.TySub.refl _ _ hSelfPn) ⟨List.nil_subset _, hEffRowPn⟩
        have hAppOuter := Network.TypedN.app _ _ _ _ _ _ _ hLamMergedLifted hLamInnerLifted
        -- Unlike `hLamMerged`/`hLamInner`, `hAppOuter`'s own term (an `.app` of those two
        -- lambdas) never embeds `Network.Ty.bot` as a literal domain annotation itself (its
        -- domains are `projTy tk r`/`projTy tx r`; the inner `.val .bot` is a *value*
        -- `Network.Val.bot`, a different constructor entirely) — so rewriting the context's
        -- `.bot` slot into `projTy tr r` here is safe and lets `TypedN.fix`'s arg-type
        -- unify directly as `projTy tr r`, matching the actual projected `fixProc` term.
        rw [← hTrBot] at hAppOuter
        have hSelfPn' : Network.pnTy (.arrow (projTy tr r) (projEffRow ē r) (projTy t r)) ⊆ Θ \ {r} := by
          rw [hTrBot]; exact hSelfPn
        have hFixTyped := Network.TypedN.fix _ _ _ _ _ _ hAppOuter hSelfPn'
        -- [NTFix] builds the self-annotation as the literal arrow `projTy tr r →^ē projTy t r`,
        -- whereas the projected `fixProc` carries `projTy tk r`. They are propositionally equal
        -- (hTkArrow), so fold the annotation back — but only in that slot: rewriting everywhere
        -- would also hit the ascribed type (breaking the `TypedN.app` unification below) and the
        -- `.lam (projTy tk r) merged` inside the body (breaking the match with the actual term).
        have hTkArrow : projTy tk r = .arrow (projTy tr r) (projEffRow ē r) (projTy t r) := by
          rw [hTrBot]; exact hTkEq
        rw (occs := .pos [1]) [← hTkArrow] at hFixTyped
        have hFixLifted := Network.TypedN.sub _ _ _ _ _ [] (projEffRow ē r) hFixTyped
          (Network.TySub.refl _ _ hSelfPn') ⟨List.nil_subset _, hEffRowPn⟩
        exact Network.TypedN.app _ _ _ _ _ _ _ hFixLifted hMMono
    | handle_bot _ _ _ hps hpnBot =>
      cases h with
      | mk eff tx tk effBody tr retBody =>
        simp only [Choreo.CHandler.eff, Choreo.CHandler.effVarTy, Choreo.CHandler.contVarTy,
          Choreo.CHandler.retVarTy, Choreo.CHandler.retBody] at *
        have hrNotRetBody : r ∉ pnChoreo (tr :: Γ) retBody := by
          intro hmem
          apply hpnBot
          apply Finset.mem_union.mpr
          right
          simp [Choreo.pnCHandler, Finset.mem_union, hmem]
        have hBotProj := lem_proj_bot_typed hRetBody hWFF hWFD (by simp; exact ⟨hWFtr, hΓ⟩) hrNotRetBody
        have hTN := ihRetBody (by simp; exact ⟨hWFtr, hΓ⟩) r _ hBotProj
        have hBotSub := lem_TySub_bot_of_typed_bot hTN
        have hPnMono : pnTy tk \ {r} ⊆ Θ \ {r} := Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)
        have hBotSubΘ := Network.TySub_mono hPnMono hBotSub
        have hEffRowChoreoSub : Choreo.pnEffRow ē ⊆ Θ := by
          have hcv := hpn
          rw [hContVarTy] at hcv
          intro x hx
          apply hcv
          simp [Choreo.pnTy, Finset.mem_union, hx]
        have hEffRowPn : Network.pnEffRow (projEffRow ē r) ⊆ Θ \ {r} :=
          -- GAP: needs `EffRowNodup ē` (see the note on `EffRowNodup`).
          (lem_pnEffRow_projEffRow_sub hWFret.2).trans
            (Finset.sdiff_subset_sdiff hEffRowChoreoSub (Finset.Subset.refl _))
        exact Network.TypedN.sub _ _ _ _ _ _ _ (Network.TypedN.bot _ _) hBotSubΘ
          ⟨List.nil_subset _, hEffRowPn⟩
  | raise Θ Γ sig eff V hSig hName hLen hNodup hps hV ihV =>
    intro r PM hProj
    obtain ⟨hqsNodup, hArgSub, hRetSub, hArgNodup, hRetNodup⟩ := hWFF.2 sig hSig
    have hpnT2 : Choreo.pnTy (Choreo.substPNamesTy sig.params eff.params sig.retType)
        ⊆ eff.params.toFinset :=
      Choreo.lem_procsub_in_ty sig.params eff.params sig.retType hLen.symm hRetSub
    cases hProj with
    | raise_in _ _ _ _ v hProjEff hv =>
      obtain ⟨i, hIdx, rfl⟩ := projEffect_eq_some_iff.mp hProjEff
      have hilt : i < eff.params.length := (List.findIdx?_eq_some_iff_getElem.mp hIdx).1
      have hiltq : i < sig.params.length := hLen ▸ hilt
      obtain ⟨q0, hq0⟩ : ∃ q0, sig.params[i]? = some q0 :=
        ⟨sig.params[i], List.getElem?_eq_getElem hiltq⟩
      have hr : eff.params[i]? = some r := by
        have h3 := (List.findIdx?_eq_some_iff_getElem.mp hIdx).2.1
        simp only [beq_iff_eq] at h3
        rw [List.getElem?_eq_getElem hilt, h3]
      have hq0' : sig.params.getD i "" = q0 := by rw [List.getD_eq_getElem?_getD, hq0]; rfl
      have hProjEffRow : projEffRow [eff] r =
          [{ name := eff.name ++ "_" ++ toString i, params := eff.params.eraseIdx i }] := by
        simp [projEffRow_eq_filterMap, projEffect_eq_some_iff.mpr ⟨i, hIdx, rfl⟩]
      have hArg := ihV hΓ r (.val v) (ProjChoreo.val _ _ _ hv)
      rw [lem_projTy_substPNames hqsNodup hNodup hLen.symm hq0 hr hArgSub hArgNodup] at hArg
      have hmain := Network.TypedN.raise (F := projCEffSigs F) (D := D_n) (Θ \ {r}) (projCtx Γ r)
        (projCEffSigAt sig i)
        { name := eff.name ++ "_" ++ toString i, params := eff.params.eraseIdx i } (.val v)
        (projCEffSigAt_mem_projCEffSigs hSig i hiltq)
        (by simp only [projCEffSigAt, hName])
        (by simp only [projCEffSigAt]
            rw [List.length_eraseIdx, List.length_eraseIdx, if_pos hiltq, if_pos hilt, hLen])
        (hNodup.eraseIdx i)
        (by intro q hq
            rw [List.mem_toFinset] at hq
            simp only [Finset.mem_sdiff, Finset.mem_singleton]
            refine ⟨hps (List.mem_toFinset.mpr (List.eraseIdx_subset hq)), ?_⟩
            exact fun heq => nodup_eraseIdx_findIdx_not_mem hNodup hIdx (heq ▸ hq))
        (by simpa only [projCEffSigAt, hq0'] using hArg)
      rw [hProjEffRow, lem_projTy_substPNames hqsNodup hNodup hLen.symm hq0 hr hRetSub hRetNodup]
      simpa only [projCEffSigAt, hq0'] using hmain
    | raise_bot _ _ _ hProjEff hp =>
      have hNotInPs : r ∉ eff.params := by
        rw [projEffect_eq_none_iff, List.findIdx?_eq_none_iff] at hProjEff
        intro hmem
        have := hProjEff r hmem
        simp at this
      have hprojTy : projTy (Choreo.substPNamesTy sig.params eff.params sig.retType) r = .bot :=
        projTy_bot_of_not_mem (fun h => hNotInPs (List.mem_toFinset.mp (hpnT2 h)))
      have hEffRowNil : projEffRow [eff] r = [] := by
        simp [projEffRow_eq_filterMap, hProjEff]
      rw [hprojTy, hEffRowNil]
      exact Network.TypedN.bot _ _
  | sub Θ Γ m t t' ē1 ē2 hm hTySub hEffSub ihm =>
    -- ihm : ∀ r ∈ Θ, ∃ PM, ProjChoreo ... r Γ m PM ∧ TypedN ... PM (projTy t r) (projEffRow ē1 r)
    intro r PM hProj
    have hTN := ihm hΓ r PM hProj
    have hWFm := Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm hΓ
    -- GAP (see `EffRowNodup`/`TyEffNodup`): `lem_projTy_TySub`/`lem_projEffRow_sub` need
    -- every effect embedded in `t, t'` (resp. `ē2`) to have Nodup params, so that
    -- projection's "excludes r" property survives subtyping's free widening of effect
    -- rows. `TySub`/`EffRow.sub` place no such constraint on the types/rows they relate,
    -- so this isn't derivable from `hTySub`/`hEffSub` alone; it would need a separate
    -- invariant (e.g. carried by a strengthened well-formedness judgment on `Choreo.Ty`,
    -- or threaded as an extra hypothesis on `proj_type_preservation` itself).
    exact Network.TypedN.sub _ _ _ _ _ _ _ hTN
      (lem_projTy_TySub Θ r hTySub hWFm.1 (Choreo.TyEffNodup.trans _ hTySub hWFm.1))
      (lem_projEffRow_sub Θ r hEffSub hEffSub.2.2)

-- If `x ∈ l`, `x ≠ p`, and `l[i]? = some p`, then `x` survives erasing index `i`.
private lemma mem_eraseIdx_of_mem_of_ne {l : List PName} {i : Nat} {p x : PName}
    (hIdx : l[i]? = some p) (hx : x ∈ l) (hxne : x ≠ p) : x ∈ l.eraseIdx i := by
  rw [List.mem_eraseIdx_iff_getElem?]
  refine ⟨l.idxOf x, ?_, List.getElem?_idxOf hx⟩
  intro heq
  have h1 := List.getElem?_idxOf hx
  rw [heq, hIdx] at h1
  exact hxne (Option.some.inj h1).symm

/-- **EPP preserves procedure-definition well-formedness.** Projecting a
well-formed Choreo procedure environment `D` (`Choreo.WFProcDefs`) yields a
well-formed Network procedure environment `D_n` (`Network.WFProcDefs`), for
any valid projection witness `IsProjProcDefs`. -/
theorem proj_WFDef_preservation
    (hWFCDef: Choreo.WFProcDefs F D)
    (hProj: IsProjProcDefs F D hWFF hWFD D_n):
    Network.WFProcDefs (projCEffSigs F) D_n := by
  simp only [Choreo.WFProcDefs] at hWFCDef
  obtain ⟨hDNamesNodup, hWFEach⟩ := hWFCDef
  refine ⟨?_, ?_⟩
  · refine hProj.2.2.map_on (fun nd1 h1 nd2 h2 heq => ?_)
    obtain ⟨cd1, hcd1D, hProjCd1⟩ := (hProj.1 nd1).mp h1
    obtain ⟨cd2, hcd2D, hProjCd2⟩ := (hProj.1 nd2).mp h2
    cases hProjCd1 with
    | mk i1 p1 Pbody1 hIdx1 hBody1 =>
      cases hProjCd2 with
      | mk i2 p2 Pbody2 hIdx2 hBody2 =>
        obtain ⟨hnEq, hiEq⟩ := string_mangle_inj heq
        have hcdEq : cd1 = cd2 := List.inj_on_of_nodup_map hDNamesNodup hcd1D hcd2D hnEq
        subst hcdEq
        subst hiEq
        have hpEq : p1 = p2 := Option.some.inj (hIdx1.symm.trans hIdx2)
        subst hpEq
        have hPbodyEq : Pbody1 = Pbody2 := ProjChoreo.inj_eq hBody1 hBody2
        subst hPbodyEq
        rfl
  · intro nd hnd
    obtain ⟨cd, hcdD, hProjCd⟩ := (hProj.1 nd).mp hnd
    cases hProjCd with
    | mk i p Pbody hIdx hBody =>
      obtain ⟨hNE, hND, hTyped, hpnTy, hpnEff, hTyNodup, hEffNodup⟩ := hWFEach cd hcdD
      have hΓnil : ∀ t ∈ ([] : List Choreo.Ty), Choreo.TyEffNodup t := by simp
      have hTN := proj_type_preservation F D hWFF hWFD hΓnil D_n hProj hTyped p Pbody hBody
      have hCtxNil : projCtx ([] : List Choreo.Ty) p = [] := by simp [projCtx]
      rw [hCtxNil] at hTN
      have hSubCtx : cd.params.toFinset \ {p} ⊆ (cd.params.eraseIdx i).toFinset := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset] at hx
        exact List.mem_toFinset.mpr (mem_eraseIdx_of_mem_of_ne hIdx hx.1 hx.2)
      have hTN' := Network.lem_pctx_extend _ _ _ _ _ _ _ _ hTN hSubCtx
      have hpnTyProj : Network.pnTy (projTy cd.ty p) ⊆ (cd.params.eraseIdx i).toFinset :=
        (lem_pnTy_projTy_sub hTyNodup).trans
          ((Finset.sdiff_subset_sdiff hpnTy (Finset.Subset.refl _)).trans hSubCtx)
      have hpnEffProj : Network.pnEffRow (projEffRow cd.effs p) ⊆ (cd.params.eraseIdx i).toFinset :=
        (lem_pnEffRow_projEffRow_sub hEffNodup).trans
          ((Finset.sdiff_subset_sdiff hpnEff (Finset.Subset.refl _)).trans hSubCtx)
      exact ⟨hND.eraseIdx i, hTN', hpnTyProj, hpnEffProj⟩

-- ─── Projection under term substitution ─────────────────────────────────────
--
-- The obvious equation `⟦M⟧_p[x := ⟦V⟧_p] = ⟦M[x := V]⟧_p` is FALSE; see
-- `Choreff/BotSlack.lean` for a closed, well-typed counterexample.  Projection
-- collapses a non-participating subterm all the way to `⊥`, while substituting
-- into an already-projected term only replaces the leaves, so the two sides can
-- differ by a `⊥`-skeleton (`λ⊥. ⊥` against `⊥`).  The slack is `pn(T) ⊄ pn(V)`,
-- which effect-row subsumption on an arrow type makes unavoidable.
--
-- What is true splits in two:
--   (a) `M[x := V]` still *has* a projection, and that projection keeps the
--       `offer` shape of `⟦M⟧_p` — proved here, with no network typing;
--   (b) `⟦M⟧_p[x := ⟦V⟧_p]` reduces to it by prophecy steps — `Prophecy/`.
-- (a) is what the `ite`-observer merges need, and it is also the `letVal` case
-- of projectability preservation.

/-- `⟦M⟧_p` being an `offer` at `q` is preserved, labels and all.  This is the
only structural fact about the two projections that `MergeProc` needs, and it is
what lets the merge at an `ite` observer be rebuilt after a substitution. -/
def SameOffer (P Q : Network.Proc) : Prop :=
  ∀ (q : PName) (bs : List (BrLabel × Network.Proc)), P = .offer q bs →
    ∃ bs', Q = .offer q bs' ∧ bs.map Prod.fst = bs'.map Prod.fst

theorem Network.shiftProc_eq_offer_iff {c d : Nat} {P : Network.Proc} {q : PName}
    {bs : List (BrLabel × Network.Proc)} :
    Network.shiftProc c d P = .offer q bs ↔
      ∃ bs0, P = .offer q bs0 ∧ bs = Network.shiftBrs c d bs0 := by
  constructor
  · intro h
    cases P with
    | offer q0 bs0 =>
        simp only [Network.shiftProc, Network.Proc.offer.injEq] at h
        exact ⟨bs0, by rw [h.1], h.2.symm⟩
    | _ => simp [Network.shiftProc] at h
  · rintro ⟨bs0, rfl, rfl⟩
    simp [Network.shiftProc]

theorem Network.shiftBrs_map_fst (c d : Nat) :
    ∀ (bs : List (BrLabel × Network.Proc)),
      (Network.shiftBrs c d bs).map Prod.fst = bs.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => by
      simp only [Network.shiftBrs, List.map_cons, Network.shiftBrs_map_fst c d rest]

theorem SameOffer.shift (c d : Nat) {P Q : Network.Proc} (h : SameOffer P Q) :
    SameOffer (Network.shiftProc c d P) (Network.shiftProc c d Q) := by
  intro q bs hEq
  obtain ⟨bs0, rfl, rfl⟩ := Network.shiftProc_eq_offer_iff.mp hEq
  obtain ⟨bs', rfl, hL⟩ := h q bs0 rfl
  exact ⟨Network.shiftBrs c d bs', by simp [Network.shiftProc],
    by rw [Network.shiftBrs_map_fst, Network.shiftBrs_map_fst, hL]⟩

theorem SameOffer.unshift (c d : Nat) {P Q : Network.Proc}
    (h : SameOffer (Network.shiftProc c d P) (Network.shiftProc c d Q)) : SameOffer P Q := by
  intro q bs hEq
  subst hEq
  obtain ⟨bs', hQ, hL⟩ := h q (Network.shiftBrs c d bs) (by simp [Network.shiftProc])
  obtain ⟨bs0, rfl, rfl⟩ := Network.shiftProc_eq_offer_iff.mp hQ
  exact ⟨bs0, rfl, by rw [← Network.shiftBrs_map_fst c d bs, hL,
    Network.shiftBrs_map_fst]⟩

/-- Rebuilding an `ite`-observer merge after a substitution.  `MergeProc` only
ever looks at "both `⊥`" or "both `offer`s at the same peer with disjoint
labels", and both of those are preserved. -/
theorem MergeProc.subst_lift {A B C A' B' : Network.Proc}
    (hM : MergeProc A B C)
    (hbotA : A = .val .bot → A' = .val .bot) (hbotB : B = .val .bot → B' = .val .bot)
    (hA : SameOffer A A') (hB : SameOffer B B') :
    ∃ C', MergeProc A' B' C' ∧ (C = .val .bot → C' = .val .bot) ∧ SameOffer C C' := by
  cases hM with
  | merge_bot =>
      rw [hbotA rfl, hbotB rfl]
      exact ⟨_, .merge_bot, fun _ => rfl, by intro q bs h; simp at h⟩
  | merge_offer bs1 bs2 q h1 h2 hDisj =>
      obtain ⟨bs1', rfl, hL1⟩ := hA q bs1 rfl
      obtain ⟨bs2', rfl, hL2⟩ := hB q bs2 rfl
      have hNe1 : bs1' ≠ [] := by
        intro h; rw [h] at hL1; simp at hL1; exact h1 hL1
      have hNe2 : bs2' ≠ [] := by
        intro h; rw [h] at hL2; simp at hL2; exact h2 hL2
      refine ⟨_, .merge_offer bs1' bs2' q hNe1 hNe2 ?_, by intro h; simp at h, ?_⟩
      · simpa [labelsDisjoint, ← hL1, ← hL2] using hDisj
      · intro q' bs hEq
        simp only [Network.Proc.offer.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact ⟨bs1' ++ bs2', rfl, by simp [hL1, hL2]⟩

/-- `letIn_obs` needs the body's projection to be a shift, i.e. that the bound
variable is not free in it.  When `p ∉ pn(T)` that is automatic: a free index in
a projection forces `p` into the corresponding context type
(`lem_fv_proj_choreo_fwd`). -/
theorem lem_proj_shift_recover {Γ' : List Choreo.Ty} {T : Choreo.Ty} {M : Choreo.Choreo}
    {Q : Network.Proc} (hQ : ProjChoreo F D hWFF hWFD p (T :: Γ') M Q) (hp : p ∉ pnTy T) :
    ∃ Q', Q = Network.shiftProc 0 1 Q' := by
  refine ⟨Network.substProc 0 .bot Q, (lem_shift_subst_recover_proc 0 .bot Q ?_).symm⟩
  intro hFree
  obtain ⟨T', hLookup, hp'⟩ := lem_fv_proj_choreo_fwd hQ 0 hFree
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hLookup
  exact hp (hLookup ▸ hp')

/-- Index bookkeeping for a substitution: away from the substituted slot, the
lookup in `Δ ++ Γ` agrees with the one in `Δ ++ T :: Γ`. -/
theorem Choreo.getElem?_ctx_erase (Δ Γ : List Choreo.Ty) (T : Choreo.Ty) (i : Nat)
    (h : i ≠ Δ.length) :
    (Δ ++ Γ)[if i < Δ.length then i else i - 1]? = (Δ ++ T :: Γ)[i]? := by
  by_cases hlt : i < Δ.length
  · rw [if_pos hlt, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [if_neg hlt]
    have hgt : Δ.length < i := by omega
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have : i - Δ.length = (i - 1 - Δ.length) + 1 := by omega
    rw [this, List.getElem?_cons_succ]

/-- The `⊥` half of what `MergeProc.subst_lift` needs, uniformly: `⟦M⟧_p = ⊥`
says `p ∉ pn(M)`, and `pn` only shrinks under substitution. -/
theorem proj_subst_bot_clause {Θ : Choreo.PCtx} {Γ Δ : List Choreo.Ty} {T : Choreo.Ty}
    {V : Choreo.Val} {M : Choreo.Choreo} {PM Q : Network.Proc}
    (hTV : Choreo.TypedC F D Θ Γ (.val V) T [])
    (hPM : ProjChoreo F D hWFF hWFD p (Δ ++ T :: Γ) M PM)
    (hQ  : ProjChoreo F D hWFF hWFD p (Δ ++ Γ) (Choreo.substChoreo Δ.length V M) Q) :
    PM = .val .bot → Q = .val .bot := fun h =>
  (lem_proj_bot hQ).mpr (fun hmem =>
    (lem_proj_bot hPM).mp h
      (Choreo.lem_varSub_pn_choreo F D hWFF hWFD _ Δ Γ M V T hTV hmem))

theorem Choreo.substCHandler_eff (i : Nat) (V : Choreo.Val) (h : Choreo.CHandler) :
    (Choreo.substCHandler i V h).eff = h.eff := by
  cases h; rfl

theorem Network.shiftVal_eq_bot_iff {c d : Nat} {w : Network.Val} :
    Network.shiftVal c d w = .bot ↔ w = .bot := by
  cases w <;> simp [Network.shiftVal]

theorem Network.shiftProc_eq_bot_iff {c d : Nat} {P : Network.Proc} :
    Network.shiftProc c d P = .val .bot ↔ P = .val .bot := by
  cases P <;> simp [Network.shiftProc, Network.shiftVal_eq_bot_iff]

/-- The variable case of the substitution lemma, which is the only place the
substituted value actually appears.  Existence is all that is needed, so the
`_in`/`_bot` split is decided afresh rather than transported. -/
theorem proj_var_subst_total
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (v : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (i : Nat) (ty : Choreo.Ty)
    (hLookup : (Δ ++ T :: Γ)[i]? = some ty) :
    ∃ u', ProjVal F D hWFF hWFD p (Δ ++ Γ) (Choreo.substVal Δ.length V (.var i)) u' := by
  by_cases hEq : i = Δ.length
  · subst hEq
    refine ⟨Network.shiftVal 0 Δ.length v, ?_⟩
    have h := ProjVal.shift (F := F) (D := D) (hWFF := hWFF) (hWFD := hWFD) (p := p)
      (Γ := Γ) Δ [] hPV
    simpa [Choreo.substVal] using h
  · have hL := Choreo.getElem?_ctx_erase Δ Γ T i hEq
    rw [hLookup] at hL
    by_cases hlt : i < Δ.length
    · rw [if_pos hlt] at hL
      have hterm : Choreo.substVal Δ.length V (.var i) = .var i := by
        simp [Choreo.substVal, hEq, hlt]
      rw [hterm]
      by_cases hp : p ∈ pnTy ty
      · exact ⟨_, .var_in _ i hL hp⟩
      · exact ⟨_, .var_bot _ i hL hp⟩
    · rw [if_neg hlt] at hL
      have hterm : Choreo.substVal Δ.length V (.var i) = .var (i - 1) := by
        simp [Choreo.substVal, hEq, hlt]
      rw [hterm]
      by_cases hp : p ∈ pnTy ty
      · exact ⟨_, .var_in _ (i - 1) hL hp⟩
      · exact ⟨_, .var_bot _ (i - 1) hL hp⟩

mutual

/-- Values: `V[x := W]` still projects. -/
theorem proj_val_subst_total
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θ Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (U : Choreo.Val) (u : Network.Val)
    (hU : ProjVal F D hWFF hWFD p (Δ ++ T :: Γ) U u) :
    ∃ u', ProjVal F D hWFF hWFD p (Δ ++ Γ) (Choreo.substVal Δ.length V U) u' :=
  match hU with
  | .var_in _ i hLookup _ =>
      proj_var_subst_total F D hWFF hWFD Γ T V p v hPV Δ i _ hLookup
  | .var_bot _ i hLookup _ =>
      proj_var_subst_total F D hWFF hWFD Γ T V p v hPV Δ i _ hLookup
  | .lam_in _ T' body bodyP hp hb => by
      obtain ⟨bodyQ, hbodyQ, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV (T' :: Δ) body bodyP hb
      simp only [List.cons_append, List.length_cons] at hbodyQ
      simp only [Choreo.substVal]
      by_cases hc : p ∈ pnTy T' ∨
          p ∈ pnChoreo (T' :: (Δ ++ Γ)) (Choreo.substChoreo (Δ.length + 1) V body)
      · exact ⟨_, .lam_in _ T' _ _ hc hbodyQ⟩
      · exact ⟨_, .lam_bot _ T' _ _ hc hbodyQ⟩
  | .lam_bot _ T' body bodyP hp hb => by
      obtain ⟨bodyQ, hbodyQ, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV (T' :: Δ) body bodyP hb
      simp only [List.cons_append, List.length_cons] at hbodyQ
      simp only [Choreo.substVal]
      by_cases hc : p ∈ pnTy T' ∨
          p ∈ pnChoreo (T' :: (Δ ++ Γ)) (Choreo.substChoreo (Δ.length + 1) V body)
      · exact ⟨_, .lam_in _ T' _ _ hc hbodyQ⟩
      · exact ⟨_, .lam_bot _ T' _ _ hc hbodyQ⟩
  | .com_send _ q hpq => ⟨_, .com_send _ q hpq⟩
  | .com_recv _ q hpq => ⟨_, .com_recv _ q hpq⟩
  | .com_bot _ q r hq hr => ⟨_, .com_bot _ q r hq hr⟩
  | .const_in _ c => ⟨_, .const_in _ c⟩
  | .const_bot _ q c h => ⟨_, .const_bot _ q c h⟩

/-- Choreographies: `M[x := W]` still projects, and the projection keeps any
`offer` head (`SameOffer`), which is what the `ite`-observer merges need. -/
theorem proj_choreo_subst_total
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θ Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (M : Choreo.Choreo) (PM : Network.Proc)
    (hPM : ProjChoreo F D hWFF hWFD p (Δ ++ T :: Γ) M PM) :
    ∃ Q, ProjChoreo F D hWFF hWFD p (Δ ++ Γ) (Choreo.substChoreo Δ.length V M) Q ∧
      SameOffer PM Q :=
  match hPM with
  | .val _ w wP hw => by
      obtain ⟨wQ, hwQ⟩ :=
        proj_val_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ w wP hw
      exact ⟨_, .val _ _ _ hwQ, by intro q bs h; simp at h⟩
  | .app_in _ W M0 w P0 hp h1 h2 => by
      obtain ⟨wQ, hwQ⟩ :=
        proj_val_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ W w h1
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 P0 h2
      simp only [Choreo.substChoreo]
      by_cases hc : p ∈ pnVal (Δ ++ Γ) (Choreo.substVal Δ.length V W) ∨
          p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0)
      · exact ⟨_, .app_in _ _ _ _ _ hc hwQ hQ0, by intro q bs h; simp at h⟩
      · exact ⟨_, .app_bot _ _ _ _ _ hc hwQ hQ0, by intro q bs h; simp at h⟩
  | .app_bot _ W M0 w P0 hp h1 h2 => by
      obtain ⟨wQ, hwQ⟩ :=
        proj_val_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ W w h1
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 P0 h2
      simp only [Choreo.substChoreo]
      by_cases hc : p ∈ pnVal (Δ ++ Γ) (Choreo.substVal Δ.length V W) ∨
          p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0)
      · exact ⟨_, .app_in _ _ _ _ _ hc hwQ hQ0, by intro q bs h; simp at h⟩
      · exact ⟨_, .app_bot _ _ _ _ _ hc hwQ hQ0, by intro q bs h; simp at h⟩
  | .letIn_in _ T' M1 M2 P1 P2 hp h1 h2 => by
      obtain ⟨Q1, hQ1, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M1 P1 h1
      obtain ⟨Q2, hQ2, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV (T' :: Δ) M2 P2 h2
      simp only [List.cons_append, List.length_cons] at hQ2
      simp only [Choreo.substChoreo]
      by_cases hc : p ∈ pnTy T' ∨ p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M1)
      · exact ⟨_, .letIn_in _ T' _ _ _ _ hc hQ1 hQ2, by intro q bs h; simp at h⟩
      · obtain ⟨Q2', rfl⟩ :=
          lem_proj_shift_recover hQ2 (fun h => hc (Or.inl h))
        exact ⟨_, .letIn_obs _ T' _ _ _ hc hQ2, by intro q bs h; simp at h⟩
  | .letIn_obs _ T' M1 M2 P2 hp h2 => by
      obtain ⟨Q2, hQ2, hS2⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV (T' :: Δ) M2 _ h2
      simp only [List.cons_append, List.length_cons] at hQ2 hS2
      simp only [Choreo.substChoreo]
      have hc : ¬(p ∈ pnTy T' ∨
          p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M1)) := by
        rw [not_or]
        refine ⟨fun h => hp (Or.inl h), fun h => hp (Or.inr ?_)⟩
        exact Choreo.lem_varSub_pn_choreo F D hWFF hWFD Θ Δ Γ M1 V T hTV h
      obtain ⟨Q2', rfl⟩ := lem_proj_shift_recover hQ2 (fun h => hc (Or.inl h))
      exact ⟨_, .letIn_obs _ T' _ _ _ hc hQ2, SameOffer.unshift 0 1 hS2⟩
  | .ite_owner _ M0 M1 M2 PM0 PM1 PM2 h0 h1 h2 => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨Q1, hQ1, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M1 PM1 h1
      obtain ⟨Q2, hQ2, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M2 PM2 h2
      exact ⟨_, .ite_owner _ _ _ _ _ _ _ hQ0 hQ1 hQ2, by intro q bs h; simp at h⟩
  | .ite_obs_in _ M0 M1 M2 PM0 PM1 PM2 merged hpM q hpq h0 h1 h2 hMerge => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨Q1, hQ1, hS1⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M1 PM1 h1
      obtain ⟨Q2, hQ2, hS2⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M2 PM2 h2
      obtain ⟨merged', hMerge', -, -⟩ := MergeProc.subst_lift hMerge
        (proj_subst_bot_clause hTV h1 hQ1) (proj_subst_bot_clause hTV h2 hQ2) hS1 hS2
      simp only [Choreo.substChoreo]
      by_cases hc : p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0)
      · exact ⟨_, .ite_obs_in _ _ _ _ _ _ _ _ hc q hpq hQ0 hQ1 hQ2 hMerge',
          by intro q' bs h; simp at h⟩
      · exact ⟨_, .ite_obs_out _ _ _ _ _ _ _ hc q hpq hQ1 hQ2 hMerge',
          by intro q' bs h; simp at h⟩
  | .ite_obs_out _ M0 M1 M2 PM1 PM2 merged hpM q hpq h1 h2 hMerge => by
      obtain ⟨Q1, hQ1, hS1⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M1 PM1 h1
      obtain ⟨Q2, hQ2, hS2⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M2 PM2 h2
      obtain ⟨merged', hMerge', -, hSm⟩ := MergeProc.subst_lift hMerge
        (proj_subst_bot_clause hTV h1 hQ1) (proj_subst_bot_clause hTV h2 hQ2) hS1 hS2
      have hc : p ∉ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0) := fun h =>
        hpM (Choreo.lem_varSub_pn_choreo F D hWFF hWFD Θ Δ Γ M0 V T hTV h)
      exact ⟨_, .ite_obs_out _ _ _ _ _ _ _ hc q hpq hQ1 hQ2 hMerge', hSm⟩
  | .select_sender _ q l M0 PM0 hpq h0 => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      exact ⟨_, .select_sender _ q l _ _ hpq hQ0, by intro q' bs h; simp at h⟩
  | .select_receiver _ q l M0 PM0 hpq h0 => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      refine ⟨_, .select_receiver _ q l _ _ hpq hQ0, ?_⟩
      intro q' bs h
      simp only [Network.Proc.offer.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[(l, Q0)], rfl, rfl⟩
  | .select_obs _ q r l M0 PM0 hpq hpr h0 => by
      obtain ⟨Q0, hQ0, hS0⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      exact ⟨_, .select_obs _ q r l _ _ hpq hpr hQ0, hS0⟩
  | .handle_in _ M0 h PM0 nh hps h0 hh => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨nh', hnh'⟩ :=
        proj_handler_in_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ h nh hh
      exact ⟨_, .handle_in _ _ _ _ _ (by rw [Choreo.substCHandler_eff]; exact hps) hQ0 hnh',
        by intro q bs hx; simp at hx⟩
  | .handle_handler _ M0 h PM0 fixProc hps hpn h0 hh => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨fp', hfp'⟩ :=
        proj_handler_out_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ h fixProc hh
      simp only [Choreo.substChoreo]
      by_cases hc : p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0) ∪
          pnCHandler (Δ ++ Γ) (Choreo.substCHandler Δ.length V h)
      · exact ⟨_, .handle_handler _ _ _ _ _
          (by rw [Choreo.substCHandler_eff]; exact hps) hc hQ0 hfp',
          by intro q bs hx; simp at hx⟩
      · exact ⟨_, .handle_bot _ _ _ (by rw [Choreo.substCHandler_eff]; exact hps) hc,
          by intro q bs hx; simp at hx⟩
  | .handle_bot _ M0 h hps hpn => by
      simp only [Choreo.substChoreo]
      have hc : p ∉ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0) ∪
          pnCHandler (Δ ++ Γ) (Choreo.substCHandler Δ.length V h) := by
        intro hx
        refine hpn ?_
        have := Choreo.lem_varSub_pn_choreo F D hWFF hWFD Θ Δ Γ (.handle M0 h) V T hTV
        simp only [Choreo.substChoreo, pnChoreo] at this
        exact this hx
      exact ⟨_, .handle_bot _ _ _ (by rw [Choreo.substCHandler_eff]; exact hps) hc,
        by intro q bs hx; simp at hx⟩
  | .raise_in _ eff e W w hE hw => by
      obtain ⟨wQ, hwQ⟩ :=
        proj_val_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ W w hw
      exact ⟨_, .raise_in _ eff e _ _ hE hwQ, by intro q bs hx; simp at hx⟩
  | .raise_bot _ eff W hE hp => by
      simp only [Choreo.substChoreo]
      refine ⟨_, .raise_bot _ eff _ hE (fun hx => hp ?_), by intro q bs hx; simp at hx⟩
      exact Choreo.lem_varSub_pn_choreo_val F D hWFF hWFD Θ Δ Γ W V T hTV hx
  | .call_in _ f ps i hidx => ⟨_, .call_in _ f ps i hidx, by intro q bs hx; simp at hx⟩
  | .call_bot _ f ps hidx => ⟨_, .call_bot _ f ps hidx, by intro q bs hx; simp at hx⟩

/-- In-scope handlers. -/
theorem proj_handler_in_subst_total
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θ Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (h : Choreo.CHandler) (nh : Network.Handler)
    (hh : ProjHandlerInScope F D hWFF hWFD p (Δ ++ T :: Γ) h nh) :
    ∃ nh', ProjHandlerInScope F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.substCHandler Δ.length V h) nh' :=
  match hh with
  | .mk _ eff tx tk tr effBody retBody eff' bodyEff bodyRet hEff' hEffBody hRetBody => by
      obtain ⟨QE, hQE, -⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV
        (tk :: tx :: Δ) effBody bodyEff hEffBody
      obtain ⟨QR, hQR, -⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV
        (tr :: Δ) retBody bodyRet hRetBody
      simp only [List.cons_append, List.length_cons] at hQE hQR
      exact ⟨_, .mk _ eff tx tk tr _ _ eff' _ _ hEff' hQE hQR⟩


/-- Out-of-scope handlers: the merge is rebuilt with `MergeProc.subst_lift`. -/
theorem proj_handler_out_subst_total
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θ Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (h : Choreo.CHandler) (fp : Network.Val)
    (hh : ProjHandlerOutOfScope F D hWFF hWFD p (Δ ++ T :: Γ) h fp) :
    ∃ fp', ProjHandlerOutOfScope F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.substCHandler Δ.length V h) fp' :=
  match hh with
  | .mk _ eff tx tk tr effBody retBody bodyEff bodyRet merged hEffBody hRetBody hMerge => by
      obtain ⟨QE, hQE, hSE⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV
        (tk :: tx :: Δ) effBody bodyEff hEffBody
      obtain ⟨QR, hQR, hSR⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV
        (tr :: Δ) retBody bodyRet hRetBody
      have hbE := proj_subst_bot_clause hTV hEffBody hQE
      have hbR := proj_subst_bot_clause hTV hRetBody hQR
      simp only [List.cons_append, List.length_cons] at hQE hQR
      obtain ⟨merged', hMerge', -, -⟩ := MergeProc.subst_lift hMerge
        (fun hx => Network.shiftProc_eq_bot_iff.mpr
          (hbE (Network.shiftProc_eq_bot_iff.mp hx)))
        (fun hx => Network.shiftProc_eq_bot_iff.mpr (Network.shiftProc_eq_bot_iff.mpr
          (hbR (Network.shiftProc_eq_bot_iff.mp (Network.shiftProc_eq_bot_iff.mp hx)))))
        (SameOffer.shift 2 1 hSE) (SameOffer.shift 0 1 (SameOffer.shift 1 1 hSR))
      exact ⟨_, .mk _ eff tx tk tr _ _ _ _ _ hQE hQR hMerge'⟩

end

end Choreff
