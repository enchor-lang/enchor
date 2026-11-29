import Choreff.Projection.Bot

/-!
# Free variables of projections

A projection's free variables are among the choreography's.
-/

namespace Choreff
open Choreo (pnTy pnCExp pnCHandler pnVal TypedC PCtx)
open Network  (ProcRed Action Exp)

lemma shiftExp_substExp_cancel (c : Nat) (w : Network.Val) (P : Network.Exp)
    (hFree : ¬ FreeInNExp c P) :
    Network.shiftExp c 1 (Network.substExp c w P) = P :=
  shift_subst_recover_exp c w P hFree

-- ─── FreeInNExp (j+1) (shiftExp c 1 P) ↔ FreeInNExp j P  (when c ≤ j) ───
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
        exact fv_shift_exp (c + 1) (j + 1) body (by omega)
    | send _ | recv _ | const _ | bot =>
        simp [Network.shiftVal, FreeInNVal]

  private theorem fv_shift_exp (c j : Nat) (P : Network.Exp) (hjc : c ≤ j) :
      (FreeInNExp (j + 1) (Network.shiftExp c 1 P) ↔ FreeInNExp j P) := by
    cases P with
    | val v =>
        simp only [Network.shiftExp, FreeInNExp]
        exact fv_shift_val c j v hjc
    | raise _ P =>
        simp only [Network.shiftExp, FreeInNExp]
        exact fv_shift_exp c j P hjc
    | app P1 P2 =>
        simp only [Network.shiftExp, FreeInNExp]
        exact or_congr (fv_shift_exp c j P1 hjc) (fv_shift_exp c j P2 hjc)
    | ite P1 P2 P3 =>
        simp only [Network.shiftExp, FreeInNExp]
        exact or_congr (fv_shift_exp c j P1 hjc)
                       (or_congr (fv_shift_exp c j P2 hjc) (fv_shift_exp c j P3 hjc))
    | select p l body =>
        simp only [Network.shiftExp, FreeInNExp]
        exact fv_shift_exp c j body hjc
    | offer p brs =>
        simp only [Network.shiftExp, FreeInNExp]
        exact fv_shift_brs c j brs hjc
    | handle body H =>
        simp only [Network.shiftExp, FreeInNExp]
        exact or_congr (fv_shift_exp c j body hjc) (fv_shift_handler c j H hjc)
    | call _ _ => simp [Network.shiftExp, FreeInNExp]
    | fix t _ brs =>
        simp only [Network.shiftExp, FreeInNExp]
        exact fv_shift_brs (c + 1) (j + 1) brs (by omega)

  private theorem fv_shift_handler (c j : Nat) (H : Network.Handler) (hjc : c ≤ j) :
      (FreeInNHandler (j + 1) (Network.shiftHandler c 1 H) ↔ FreeInNHandler j H) := by
    cases H with
    | mk eff tx tk bodyEff tr bodyRet =>
        simp only [Network.shiftHandler, FreeInNHandler]
        exact or_congr (fv_shift_exp (c + 2) (j + 2) bodyEff (by omega))
                       (fv_shift_exp (c + 1) (j + 1) bodyRet (by omega))

  private theorem fv_shift_brs (c j : Nat) (brs : List (BrLabel × Network.Exp)) (hjc : c ≤ j) :
      (FreeInNBrs (j + 1) (Network.shiftBrs c 1 brs) ↔ FreeInNBrs j brs) := by
    match brs with
    | [] => simp [Network.shiftBrs, FreeInNBrs]
    | (l, b) :: rest =>
        simp only [Network.shiftBrs, FreeInNBrs]
        exact or_congr (fv_shift_exp c j b hjc) (fv_shift_brs c j rest hjc)
end

-- ─── FreeInNExp j (substExp c ⊥ P) → FreeInNExp (j+1) P  (when c ≤ j) ───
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
        exact fv_substBot_exp (c + 1) (j + 1) body (by omega) h
    | send _ | recv _ | const _ | bot => simp [Network.substVal, FreeInNVal] at h

  private theorem fv_substBot_exp (c j : Nat) (P : Network.Exp) (hjc : c ≤ j)
      (h : FreeInNExp j (Network.substExp c .bot P)) : FreeInNExp (j + 1) P := by
    cases P with
    | val v =>
        simp only [Network.substExp, FreeInNExp] at h ⊢; exact fv_substBot_val c j v hjc h
    | raise _ P =>
        simp only [Network.substExp, FreeInNExp] at h ⊢; exact fv_substBot_exp c j P hjc h
    | app P1 P2 =>
        simp only [Network.substExp, FreeInNExp] at h ⊢
        exact h.imp (fv_substBot_exp c j P1 hjc) (fv_substBot_exp c j P2 hjc)
    | ite P1 P2 P3 =>
        simp only [Network.substExp, FreeInNExp] at h ⊢
        exact h.imp (fv_substBot_exp c j P1 hjc)
          (Or.imp (fv_substBot_exp c j P2 hjc) (fv_substBot_exp c j P3 hjc))
    | select p l body =>
        simp only [Network.substExp, FreeInNExp] at h ⊢; exact fv_substBot_exp c j body hjc h
    | offer p brs =>
        simp only [Network.substExp, FreeInNExp] at h ⊢; exact fv_substBot_brs c j brs hjc h
    | handle body hd =>
        simp only [Network.substExp, FreeInNExp] at h ⊢
        exact h.imp (fv_substBot_exp c j body hjc) (fv_substBot_handler c j hd hjc)
    | call _ _ => simp [Network.substExp, FreeInNExp] at h
    | fix t _ brs =>
        simp only [Network.substExp, FreeInNExp] at h ⊢
        exact fv_substBot_brs (c + 1) (j + 1) brs (by omega) h

  private theorem fv_substBot_handler (c j : Nat) (hd : Network.Handler) (hjc : c ≤ j)
      (h : FreeInNHandler j (Network.substHandler c .bot hd)) : FreeInNHandler (j + 1) hd := by
    cases hd with
    | mk eff tx tk bodyEff tr bodyRet =>
        simp only [Network.substHandler, FreeInNHandler] at h ⊢
        exact h.imp (fv_substBot_exp (c + 2) (j + 2) bodyEff (by omega))
          (fv_substBot_exp (c + 1) (j + 1) bodyRet (by omega))

  private theorem fv_substBot_brs (c j : Nat) (brs : List (BrLabel × Network.Exp)) (hjc : c ≤ j)
      (h : FreeInNBrs j (Network.substBrs c .bot brs)) : FreeInNBrs (j + 1) brs := by
    match brs with
    | [] => simp [Network.substBrs, FreeInNBrs] at h
    | (l, b) :: rest =>
        simp only [Network.substBrs, FreeInNBrs] at h ⊢
        exact h.imp (fv_substBot_exp c j b hjc) (fv_substBot_brs c j rest hjc)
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
        exact fv_pnCExp (j + 1) p (T' :: Γ) T
              (by simp only [List.getElem?_cons_succ, hLookup]) hp body hF
    | .com _ _, hF => by simp [FreeInCVal] at hF
    | .const _ _, hF => by simp [FreeInCVal] at hF
  private theorem fv_pnCExp (j : Nat) (p : PName) (Γ : List Choreo.Ty)
      (T : Choreo.Ty) (hLookup : Γ[j]? = some T) (hp : p ∈ pnTy T) :
      ∀ M : Choreo.CExp, FreeInCExp j M → p ∈ pnCExp Γ M
    | .val v, hF => by
        simp only [Choreo.pnCExp]
        exact fv_pnCVal j p Γ T hLookup hp v hF
    | .raise _ V, hF => by
        simp only [FreeInCExp] at hF
        simp only [Choreo.pnCExp, Finset.mem_union]
        exact Or.inr (fv_pnCVal j p Γ T hLookup hp V hF)
    | .app V M, hF => by
        simp only [FreeInCExp, Choreo.pnCExp, Finset.mem_union] at *
        rcases hF with h | h
        · exact Or.inl (fv_pnCVal j p Γ T hLookup hp V h)
        · exact Or.inr (fv_pnCExp j p Γ T hLookup hp M h)
    | .letIn T' M1 M2, hF => by
        simp only [FreeInCExp, Choreo.pnCExp, Finset.mem_union] at *
        rcases hF with h | h
        · exact Or.inl (Or.inr (fv_pnCExp j p Γ T hLookup hp M1 h))
        · exact Or.inr (fv_pnCExp (j + 1) p (T' :: Γ) T
                (by simp only [List.getElem?_cons_succ, hLookup]) hp M2 h)
    | .ite q M M1 M2, hF => by
        simp only [FreeInCExp, Choreo.pnCExp, Finset.mem_union, Finset.mem_singleton] at *
        rcases hF with h | h | h
        · exact Or.inl (Or.inl (Or.inr (fv_pnCExp j p Γ T hLookup hp M h)))
        · exact Or.inl (Or.inr (fv_pnCExp j p Γ T hLookup hp M1 h))
        · exact Or.inr (fv_pnCExp j p Γ T hLookup hp M2 h)
    | .select p' q l M, hF => by
        simp only [FreeInCExp, Choreo.pnCExp, Finset.mem_union] at *
        exact Or.inr (fv_pnCExp j p Γ T hLookup hp M hF)
    | .handle M H, hF => by
        simp only [FreeInCExp, Choreo.pnCExp, Finset.mem_union] at *
        rcases hF with h1 | h1
        · exact Or.inl (fv_pnCExp j p Γ T hLookup hp M h1)
        · exact Or.inr (fv_pnCCHandler j p Γ T hLookup hp H h1)
    | .call _ _, hF => by simp [FreeInCExp] at hF
  private theorem fv_pnCCHandler (j : Nat) (p : PName) (Γ : List Choreo.Ty)
      (T : Choreo.Ty) (hLookup : Γ[j]? = some T) (hp : p ∈ pnTy T) :
      ∀ H : Choreo.CHandler, FreeInCCHandler j H → p ∈ pnCHandler Γ H
    | .mk eff tx tk effBody tr retBody, hF => by
        simp only [FreeInCCHandler, Choreo.pnCHandler, Finset.mem_union] at *
        rcases hF with h | h
        · exact Or.inl (Or.inl (Or.inr
            (fv_pnCExp (j + 2) p (tk :: tx :: Γ) T
              (by simp only [List.getElem?_cons_succ, hLookup]) hp effBody h)))
        · exact Or.inr
            (fv_pnCExp (j + 1) p (tr :: Γ) T
              (by simp only [List.getElem?_cons_succ, hLookup]) hp retBody h)
end

private lemma fv_merge
    (hMerge : MergeExp M1 M2 merged) (hFree : FreeInNExp j merged) :
    FreeInNExp j M1 ∨ FreeInNExp j M2 := by
  cases hMerge with
  | merge_bot => simp [hFree]
  | merge_offer bs1 bs2 p hbs1 hbs2 hDisjoint =>
    simp [FreeInNExp] at *
    induction bs1 with
    | nil => simp at hFree; exact Or.inr hFree
    | cons head rest ih =>
      rcases head with ⟨l, b1⟩
      by_cases hb : FreeInNExp j b1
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

  private theorem fv_proj_val_fwd {Γ V v} (hU : ProjVal 𝔽 𝔻 p Γ V v) (j : Nat)
      (hF : FreeInNVal j v) :
      FreeInCVal j V ∧ ∃ T, Γ[j]? = some T ∧ p ∈ pnTy T :=
    match hU with
    | .var_in _ i hLookup hp => by
        simp only [FreeInNVal] at hF; subst hF
        exact ⟨rfl, _, hLookup, hp⟩
    | .var_bot _ i hLookup hp => by simp [FreeInNVal] at hF
    | .lam_in _ T' body bodyP hbp hb => by
        simp only [FreeInNVal] at hF
        have ⟨hCF, T'', hL, hr⟩ := fv_proj_cexp_fwd hb (j + 1) hF
        simp only [List.getElem?_cons_succ] at hL
        exact ⟨hCF, T'', hL, hr⟩
    | .lam_bot _ T' body bodyP hp hb => by simp [FreeInNVal] at hF
    | .com_send _ q _ => by simp [FreeInNVal] at hF
    | .com_recv _ q _ => by simp [FreeInNVal] at hF
    | .com_bot _ q r hq hr => by simp [FreeInNVal] at hF
    | .const_in _ c => by simp [FreeInNVal] at hF
    | .const_bot _ q c h => by simp [FreeInNVal] at hF

  private theorem fv_proj_cexp_fwd {Γ M PM} (hPM : ProjCExp 𝔽 𝔻 p Γ M PM) (j : Nat)
      (hF : FreeInNExp j PM) :
      FreeInCExp j M ∧ ∃ T, Γ[j]? = some T ∧ p ∈ pnTy T :=
    match hPM with
    | .val _ v vP hv => by
        simp only [FreeInNExp] at hF
        have ⟨hCV, T, hL, hr⟩ := fv_proj_val_fwd hv j hF
        exact ⟨hCV, T, hL, hr⟩
    | .raise_in _ _ _ V v h hv => by
        simp only [FreeInNExp] at hF
        have ⟨hCV, T, hL, hr⟩ := fv_proj_val_fwd hv j hF
        exact ⟨hCV, T, hL, hr⟩
    | .raise_bot _ _ V h hp => by simp [FreeInNExp, FreeInNVal] at hF
    | .app_in _ V M P1 P2 hp h1 h2 => by
        simp only [FreeInNExp] at hF
        rcases hF with hF1 | hF2
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_val_fwd h1 j hF1
          exact ⟨Or.inl hCF, T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd h2 j hF2
          exact ⟨Or.inr hCF, T, hL, hr⟩
    | .app_bot _ V M P1 P2 hp h1 h2 => by simp [FreeInNExp, FreeInNVal] at hF
    | .letIn_in _ T' M1 M2 P1 P2 hp h1 h2 => by
        simp only [FreeInNExp, FreeInNVal] at hF
        rcases hF with hF2 | hF1
        · have ⟨hCF, T'', hL, hr⟩ := fv_proj_cexp_fwd h2 (j + 1) hF2
          simp only [List.getElem?_cons_succ] at hL
          exact ⟨Or.inr hCF, T'', hL, hr⟩
        · have ⟨hCF, T'', hL, hr⟩ := fv_proj_cexp_fwd h1 j hF1
          exact ⟨Or.inl hCF, T'', hL, hr⟩
    | .letIn_obs _ T' M1 M2 P2 hp h2 => by
        have hShift := (fv_shift_exp 0 j P2 (Nat.zero_le j)).mpr hF
        have ⟨hCF, T'', hL, hr⟩ := fv_proj_cexp_fwd h2 (j + 1) hShift
        simp only [List.getElem?_cons_succ] at hL
        exact ⟨Or.inr hCF, T'', hL, hr⟩
    | .ite_owner _ M M1 M2 PM PM1 PM2 hM hM1 hM2 => by
        simp only [FreeInNExp] at hF
        rcases hF with (hFM | hFM1 | hFM2)
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM j hFM
          exact ⟨Or.inl hCF, T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM1 j hFM1
          exact ⟨Or.inr (Or.inl hCF), T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM2 j hFM2
          exact ⟨Or.inr (Or.inr hCF), T, hL, hr⟩
    | .ite_obs_in _ M M1 M2 PM PM1 PM2 merged hpM q hpq hM hM1 hM2 hMerge => by
        simp only [FreeInNExp, FreeInNVal] at hF
        rcases hF with hF1 | hF2
        · rw [fv_shift_exp 0 j merged (Nat.zero_le j)] at hF1
          rcases fv_merge hMerge hF1 with hF1' | hF2'
          · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM1 j hF1'
            exact ⟨Or.inr (Or.inl hCF), T, hL, hr⟩
          · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM2 j hF2'
            exact ⟨Or.inr (Or.inr hCF), T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM j hF2
          exact ⟨Or.inl hCF, T, hL, hr⟩
    | .ite_obs_out _ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge => by
        rcases fv_merge hMerge hF with hF1 | hF2
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM1 j hF1
          exact ⟨Or.inr (Or.inl hCF), T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM2 j hF2
          exact ⟨Or.inr (Or.inr hCF), T, hL, hr⟩
    | .select_sender _ q l M PM hpq hM => by
        simp only [FreeInNExp] at hF
        have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM j hF
        exact ⟨hCF, T, hL, hr⟩
    | .select_receiver _ q l M PM hpq hM => by
        simp only [FreeInNExp, FreeInNBrs, or_false] at hF
        have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM j hF
        exact ⟨hCF, T, hL, hr⟩
    | .select_obs _ q r' l M PM hpq hpr hM => by
        have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM j hF
        exact ⟨hCF, T, hL, hr⟩
    | .handle_in _ M H PM Hn hps hM hh => by
        simp only [FreeInNExp] at hF
        rcases hF with hF1 | hF2
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hM j hF1
          exact ⟨Or.inl hCF, T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_handler_in_fwd hh j hF2
          exact ⟨Or.inr hCF, T, hL, hr⟩
    | .handle_handler _ M H P hps hpm hpn hh => by
        cases hh with
        | mk Γ' eff tx tk tr effBody retBody bodyEff bodyRet q brs hEffBody hRetBody hMerge =>
            simp only [FreeInNExp] at hF
            have hF := fv_substBot_exp 1 (j + 1) (.offer q brs) (by omega)
              (by simpa only [Network.substExp, FreeInNExp] using hF)
            simp [Choreo.CHandler.eff, pnCHandler, Choreo.pnEff] at *
            simp [FreeInCExp, FreeInCCHandler]
            have hMerge' := fv_merge hMerge hF
            rw [fv_shift_exp 0 (j + 1) _ (Nat.zero_le (j + 1))] at hMerge'
            rcases hMerge' with hF1' | hF2'
            · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hEffBody (j + 2) hF1'
              simp only [List.getElem?_cons_succ] at hL
              exact ⟨Or.inr (Or.inl hCF), T, hL, hr⟩
            · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hRetBody (j + 1) hF2'
              simp only [List.getElem?_cons_succ] at hL
              exact ⟨Or.inr (Or.inr hCF), T, hL, hr⟩
    | .handle_bot _ M H hps hpn => by simp [FreeInNExp, FreeInNVal] at hF
    | .call_in _ f ps i h => by simp [FreeInNExp] at hF
    | .call_bot _ f ps h => by simp [FreeInNExp, FreeInNVal] at hF

  private theorem fv_proj_handler_in_fwd {Γ H Hn} (hh : ProjHandlerInScope 𝔽 𝔻 p Γ H Hn) (j : Nat)
      (hF : FreeInNHandler j Hn) :
      FreeInCCHandler j H ∧ ∃ T, Γ[j]? = some T ∧ p ∈ pnTy T := by
    cases hh with
    | mk Γ' eff effVarTy contVarTy retVarTy effBody retBody eff' bodyEff bodyRet hEff' hEffBody hRetBody =>
        simp only [FreeInNHandler] at hF
        rcases hF with hF1 | hF2
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hEffBody (j + 2) hF1
          simp only [List.getElem?_cons_succ] at hL
          exact ⟨Or.inl hCF, T, hL, hr⟩
        · have ⟨hCF, T, hL, hr⟩ := fv_proj_cexp_fwd hRetBody (j + 1) hF2
          simp only [List.getElem?_cons_succ] at hL
          exact ⟨Or.inr hCF, T, hL, hr⟩
end

lemma fv_proj_cexp_mem_pnTy
    {Γ M PM} (hPM : ProjCExp 𝔽 𝔻 p Γ M PM) (j : Nat)
    (hFree : FreeInNExp j PM) :
    ∃ T, Γ[j]? = some T ∧ p ∈ pnTy T :=
  (fv_proj_cexp_fwd hPM j hFree).2

end Choreff
