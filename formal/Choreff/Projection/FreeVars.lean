import Choreff.Projection.Bot

/-!
# Free variables of projections

A projection's free variables are among the choreography's.
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal TypedC PCtx)
open Network  (ProcRed PLabel Proc)

lemma shiftProc_substProc_cancel (c : Nat) (w : Network.Val) (P : Network.Proc)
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
    | mu t body =>
        simp only [Network.shiftProc, FreeInNProc]
        exact fv_shift_proc (c + 1) (j + 1) body (by omega)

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

-- ─── FreeInNProc j (substProc c ⊥ P) → FreeInNProc (j+1) P  (when c ≤ j) ───
mutual
  private theorem fv_substBot_val (c j : Nat) (v : Network.Val) (hjc : c ≤ j)
      (h : FreeInNVal j (Network.substVal c .bot v)) : FreeInNVal (j + 1) v := by
    cases v with
    | var i =>
        simp only [Network.substVal] at h
        split_ifs at h with h1 h2
        · simp [Network.shiftVal, FreeInNVal] at h
        · simp only [FreeInNVal] at h ⊢; omega
        · simp only [FreeInNVal] at h ⊢
          simp only [beq_iff_eq] at h1; omega
    | lam ty body =>
        simp only [Network.substVal, FreeInNVal] at h ⊢
        exact fv_substBot_proc (c + 1) (j + 1) body (by omega) h
    | fix tf ty body =>
        simp only [Network.substVal, FreeInNVal] at h ⊢
        exact fv_substBot_proc (c + 2) (j + 2) body (by omega) h
    | send _ | recv _ | const _ | bot => simp [Network.substVal, FreeInNVal] at h

  private theorem fv_substBot_proc (c j : Nat) (P : Network.Proc) (hjc : c ≤ j)
      (h : FreeInNProc j (Network.substProc c .bot P)) : FreeInNProc (j + 1) P := by
    cases P with
    | val v =>
        simp only [Network.substProc, FreeInNProc] at h ⊢; exact fv_substBot_val c j v hjc h
    | raise _ P =>
        simp only [Network.substProc, FreeInNProc] at h ⊢; exact fv_substBot_proc c j P hjc h
    | app P1 P2 =>
        simp only [Network.substProc, FreeInNProc] at h ⊢
        exact h.imp (fv_substBot_proc c j P1 hjc) (fv_substBot_proc c j P2 hjc)
    | ite P1 P2 P3 =>
        simp only [Network.substProc, FreeInNProc] at h ⊢
        exact h.imp (fv_substBot_proc c j P1 hjc)
          (Or.imp (fv_substBot_proc c j P2 hjc) (fv_substBot_proc c j P3 hjc))
    | select p l body =>
        simp only [Network.substProc, FreeInNProc] at h ⊢; exact fv_substBot_proc c j body hjc h
    | offer p brs =>
        simp only [Network.substProc, FreeInNProc] at h ⊢; exact fv_substBot_brs c j brs hjc h
    | handle body hd =>
        simp only [Network.substProc, FreeInNProc] at h ⊢
        exact h.imp (fv_substBot_proc c j body hjc) (fv_substBot_handler c j hd hjc)
    | call _ _ => simp [Network.substProc, FreeInNProc] at h
    | mu t body =>
        simp only [Network.substProc, FreeInNProc] at h ⊢
        exact fv_substBot_proc (c + 1) (j + 1) body (by omega) h

  private theorem fv_substBot_handler (c j : Nat) (hd : Network.Handler) (hjc : c ≤ j)
      (h : FreeInNHandler j (Network.substHandler c .bot hd)) : FreeInNHandler (j + 1) hd := by
    cases hd with
    | mk eff tx tk bodyEff tr bodyRet =>
        simp only [Network.substHandler, FreeInNHandler] at h ⊢
        exact h.imp (fv_substBot_proc (c + 2) (j + 2) bodyEff (by omega))
          (fv_substBot_proc (c + 1) (j + 1) bodyRet (by omega))

  private theorem fv_substBot_brs (c j : Nat) (brs : List (BrLabel × Network.Proc)) (hjc : c ≤ j)
      (h : FreeInNBrs j (Network.substBrs c .bot brs)) : FreeInNBrs (j + 1) brs := by
    match brs with
    | [] => simp [Network.substBrs, FreeInNBrs] at h
    | (l, b) :: rest =>
        simp only [Network.substBrs, FreeInNBrs] at h ⊢
        exact h.imp (fv_substBot_proc c j b hjc) (fv_substBot_brs c j rest hjc)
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

private lemma fv_merge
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

  private theorem fv_proj_val_fwd {Γ V v} (hU : ProjVal F D p Γ V v) (j : Nat)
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

  private theorem fv_proj_choreo_fwd {Γ M PM} (hPM : ProjChoreo F D p Γ M PM) (j : Nat)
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
          rcases fv_merge hMerge hF1 with hF1' | hF2'
          · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM1 j hF1'
            exact ⟨Or.inr (Or.inl hCF), T, hL, hr⟩
          · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM2 j hF2'
            exact ⟨Or.inr (Or.inr hCF), T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hM j hF2
          exact ⟨Or.inl hCF, T, hL, hr⟩
    | .ite_obs_out _ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge => by
        rcases fv_merge hMerge hF with hF1 | hF2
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
    | .handle_handler _ M h P hps hpm hpn hh => by
        cases hh with
        | mk Γ' eff tx tk tr effBody retBody bodyEff bodyRet merged hEffBody hRetBody hMerge =>
            simp only [FreeInNProc] at hF
            have hF := fv_substBot_proc 1 (j + 1) merged (by omega) hF
            simp [Choreo.CHandler.eff, pnCHandler, Choreo.pnEff] at *
            simp [FreeInCChoreo, FreeInCCHandler]
            have hMerge' := fv_merge hMerge hF
            rw [fv_shift_proc 0 (j + 1) _ (Nat.zero_le (j + 1))] at hMerge'
            rcases hMerge' with hF1' | hF2'
            · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hEffBody (j + 2) hF1'
              simp only [List.getElem?_cons_succ] at hL
              exact ⟨Or.inr (Or.inl hCF), T, hL, hr⟩
            · have ⟨hCF, T, hL, hr⟩ := fv_proj_choreo_fwd hRetBody (j + 1) hF2'
              simp only [List.getElem?_cons_succ] at hL
              exact ⟨Or.inr (Or.inr hCF), T, hL, hr⟩
    | .handle_bot _ M h hps hpn => by simp [FreeInNProc, FreeInNVal] at hF
    | .call_in _ f ps i h => by simp [FreeInNProc] at hF
    | .call_bot _ f ps h => by simp [FreeInNProc, FreeInNVal] at hF

  private theorem fv_proj_handler_in_fwd {Γ h nh} (hh : ProjHandlerInScope F D p Γ h nh) (j : Nat)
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

lemma fv_proj_choreo_mem_pnTy
    {Γ M PM} (hPM : ProjChoreo F D p Γ M PM) (j : Nat)
    (hFree : FreeInNProc j PM) :
    ∃ T, Γ[j]? = some T ∧ p ∈ pnTy T :=
  (fv_proj_choreo_fwd hPM j hFree).2

-- ─── §5.2 Lemma 4: Modularity ────────────────────────────────────────────────

-- Context: a choreography with a single hole in place of some subexpression.

end Choreff
