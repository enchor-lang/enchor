import Choreff.Network.Typing
import Choreff.Network.Semantics

namespace Choreff.Network

-- substProc c v (shiftProc c 1 P) = P
-- Standard de Bruijn identity: substituting at the freshly-created slot recovers
-- the original term. Proved by mutual structural induction on Val/Proc/Handler/Brs.

mutual

private theorem subst_shift_cancel_val (c : Nat) (v : Val) : ∀ u : Val,
    substVal c v (shiftVal c 1 u) = u := fun u =>
  match u with
  | .var j => by
      simp only [shiftVal, substVal]
      by_cases hjc : j < c
      · simp only [hjc, ↓reduceIte]
        have hne : (j == c) = false := by simp; omega
        simp [hne]
      · have hge : ¬(j < c) := hjc
        simp only [hge, ↓reduceIte]
        have hne : (j + 1 == c) = false := by simp; omega
        have hlt : ¬(j + 1 < c) := by omega
        simp [hne, hlt]
  | .lam ty body => by
      simp only [shiftVal, substVal, subst_shift_cancel_proc (c + 1) v body]
  | .fix ty body => by
      simp only [shiftVal, substVal, subst_shift_cancel_proc (c + 2) v body]
  | .send p  => by simp [shiftVal, substVal]
  | .recv p  => by simp [shiftVal, substVal]
  | .const k => by simp [shiftVal, substVal]
  | .bot     => by simp [shiftVal, substVal]
  | .raise e => by simp [shiftVal, substVal]

private theorem subst_shift_cancel_proc (c : Nat) (v : Val) : ∀ P : Proc,
    substProc c v (shiftProc c 1 P) = P := fun P =>
  match P with
  | .val u => by
      simp only [shiftProc, substProc, subst_shift_cancel_val c v u]
  | .app p1 p2 => by
      simp only [shiftProc, substProc,
                 subst_shift_cancel_proc c v p1,
                 subst_shift_cancel_proc c v p2]
  | .ite p1 p2 p3 => by
      simp only [shiftProc, substProc,
                 subst_shift_cancel_proc c v p1,
                 subst_shift_cancel_proc c v p2,
                 subst_shift_cancel_proc c v p3]
  | .select p l body => by
      simp only [shiftProc, substProc, subst_shift_cancel_proc c v body]
  | .offer p brs => by
      simp only [shiftProc, substProc, subst_shift_cancel_brs c v brs]
  | .handle body h => by
      simp only [shiftProc, substProc,
                 subst_shift_cancel_proc c v body,
                 subst_shift_cancel_handler c v h]
  | .call f ps => by simp [shiftProc, substProc]

private theorem subst_shift_cancel_handler (c : Nat) (v : Val) : ∀ h : Handler,
    substHandler c v (shiftHandler c 1 h) = h := fun h =>
  match h with
  | .mk eff tx tk body_eff tr body_ret => by
      simp only [shiftHandler, substHandler,
                 subst_shift_cancel_proc (c + 2) v body_eff,
                 subst_shift_cancel_proc (c + 1) v body_ret]

private theorem subst_shift_cancel_brs (c : Nat) (v : Val) : ∀ brs : List (BrLabel × Proc),
    substBrs c v (shiftBrs c 1 brs) = brs := fun brs =>
  match brs with
  | [] => by simp [shiftBrs, substBrs]
  | (l, b) :: rest => by
      simp only [shiftBrs, substBrs,
                 subst_shift_cancel_proc c v b,
                 subst_shift_cancel_brs c v rest]

end

theorem lem_subst_shift_cancel (c : Nat) (v : Val) (P : Proc) :
    substProc c v (shiftProc c 1 P) = P :=
  subst_shift_cancel_proc c v P

-- ─── Shift-shift commutation ─────────────────────────────────────────────────
-- shiftProc (k + n) 1 (shiftProc k d P) = shiftProc k (d + 1) P  (any k, n ≤ d)
-- Used as an auxiliary for lem_subst_shift_comm.

mutual

theorem shift_shift_val (k n d : Nat) (hnd : n ≤ d) : ∀ v : Val,
    shiftVal (k + n) 1 (shiftVal k d v) = shiftVal k (d + 1) v := fun v =>
  match v with
  | .var j => by
      simp only [shiftVal]
      by_cases hjk : j < k
      · simp [hjk, show j < k + n from by omega]
      · simp only [show ¬j < k from hjk, ↓reduceIte,
                   show ¬(j + d < k + n) from by omega, ↓reduceIte]
        congr 1
  | .lam ty body => by
      simp only [shiftVal]
      have : k + n + 1 = (k + 1) + n := by omega
      rw [this]
      exact congrArg (Val.lam ty) (shift_shift_proc (k + 1) n d hnd body)
  | .fix ty body => by
      simp only [shiftVal]
      have : k + n + 2 = (k + 2) + n := by omega
      rw [this]
      exact congrArg (Val.fix ty) (shift_shift_proc (k + 2) n d hnd body)
  | .send _ | .recv _ | .const _ | .bot | .raise _ => rfl

theorem shift_shift_proc (k n d : Nat) (hnd : n ≤ d) : ∀ P : Proc,
    shiftProc (k + n) 1 (shiftProc k d P) = shiftProc k (d + 1) P := fun P =>
  match P with
  | .val v => congrArg Proc.val (shift_shift_val k n d hnd v)
  | .app p1 p2 => by
      simp only [shiftProc, shift_shift_proc k n d hnd p1, shift_shift_proc k n d hnd p2]
  | .ite p1 p2 p3 => by
      simp only [shiftProc, shift_shift_proc k n d hnd p1,
                 shift_shift_proc k n d hnd p2, shift_shift_proc k n d hnd p3]
  | .select p l body => by
      simp only [shiftProc, shift_shift_proc k n d hnd body]
  | .offer p brs => by
      simp only [shiftProc, shift_shift_brs k n d hnd brs]
  | .handle body h => by
      simp only [shiftProc, shift_shift_proc k n d hnd body, shift_shift_handler k n d hnd h]
  | .call _ _ => rfl

theorem shift_shift_handler (k n d : Nat) (hnd : n ≤ d) : ∀ h : Handler,
    shiftHandler (k + n) 1 (shiftHandler k d h) = shiftHandler k (d + 1) h := fun h =>
  match h with
  | .mk eff tx tk body_eff tr body_ret => by
      simp only [shiftHandler]
      rw [show k + n + 2 = (k + 2) + n from by omega,
          shift_shift_proc (k + 2) n d hnd body_eff,
          show k + n + 1 = (k + 1) + n from by omega,
          shift_shift_proc (k + 1) n d hnd body_ret]

theorem shift_shift_brs (k n d : Nat) (hnd : n ≤ d) :
    ∀ brs : List (BrLabel × Proc),
    shiftBrs (k + n) 1 (shiftBrs k d brs) = shiftBrs k (d + 1) brs := fun brs =>
  match brs with
  | [] => rfl
  | (l, b) :: rest => by
      simp only [shiftBrs, shift_shift_proc k n d hnd b, shift_shift_brs k n d hnd rest]

end

-- Public corollary used in subst_shift_comm_val: shiftVal n 1 (shiftVal 0 d v) = shiftVal 0 (d+1) v  (n ≤ d)
private theorem shift_shift_val_zero (n d : Nat) (hnd : n ≤ d) (v : Val) :
    shiftVal n 1 (shiftVal 0 d v) = shiftVal 0 (d + 1) v := by
  have h := shift_shift_val 0 n d hnd v
  simpa using h

-- ─── Subst-shift commutation ──────────────────────────────────────────────────
-- substProc (d+1) v (shiftProc n 1 P) = shiftProc n 1 (substProc d v P)  (n ≤ d)

mutual

private theorem subst_shift_comm_val (n d : Nat) (hnd : n ≤ d) (v' : Val) :
    ∀ u : Val, substVal (d + 1) v' (shiftVal n 1 u) = shiftVal n 1 (substVal d v' u) := fun u =>
  match u with
  | .var j => by
      simp only [shiftVal, substVal]
      by_cases hjd : j = d
      · -- j = d: the interesting case requiring shift_shift_val_zero
        subst hjd
        simp only [show ¬(j < n) from Nat.not_lt.mpr hnd, ↓reduceIte,
                   show (j + 1 == j + 1) = true from by simp, ↓reduceIte,
                   show (j == j) = true from by simp, ↓reduceIte]
        exact (shift_shift_val_zero n j hnd v').symm
      · -- j ≠ d: v' never appears in result
        have h1 : (j == d) = false         := by simp; omega
        have h2 : (j + 1 == d + 1) = false := by simp; omega
        -- full simp converts Bool (== ... = true) to Prop (= ...) and reduces if-false
        simp [h1]
        -- RHS is shiftVal applied to an ite; case split on j vs d to unfold it
        by_cases hjd2 : j < d
        · -- j < d: both sides reduce to var (if j < n then j else j + 1)
          have h3 : ¬((if j < n then j else j + 1) = d + 1) := by split_ifs <;> omega
          have h4 : (if j < n then j else j + 1) < d + 1    := by split_ifs <;> omega
          simp only [shiftVal, hjd2, ↓reduceIte, h3, ↓reduceIte, h4, ↓reduceIte]
        · -- j > d ≥ n, so j > n and j - 1 ≥ n; both sides reduce to var j
          have hhjn   : ¬(j < n)         := by omega
          have hhjm1n : ¬(j - 1 < n)     := by omega
          have h3     : ¬(j + 1 = d + 1) := by omega
          have h4     : ¬(j + 1 < d + 1) := by omega
          have hj1    : 1 ≤ j             := by omega
          simp only [shiftVal, show ¬(j < d) from hjd2, ↓reduceIte,
                     hhjn, ↓reduceIte, h3, ↓reduceIte, h4, ↓reduceIte, hhjm1n, ↓reduceIte]
          congr 1; omega
  | .lam ty body => by
      simp only [shiftVal, substVal]
      exact congrArg (Val.lam ty)
        (subst_shift_comm_proc (n + 1) (d + 1) (by omega) v' body)
  | .fix ty body => by
      simp only [shiftVal, substVal]
      exact congrArg (Val.fix ty)
        (subst_shift_comm_proc (n + 2) (d + 2) (by omega) v' body)
  | .send _ | .recv _ | .const _ | .bot | .raise _ => rfl

private theorem subst_shift_comm_proc (n d : Nat) (hnd : n ≤ d) (v' : Val) :
    ∀ P : Proc, substProc (d + 1) v' (shiftProc n 1 P) = shiftProc n 1 (substProc d v' P) := fun P =>
  match P with
  | .val u => congrArg Proc.val (subst_shift_comm_val n d hnd v' u)
  | .app p1 p2 => by
      simp only [shiftProc, substProc,
                 subst_shift_comm_proc n d hnd v' p1,
                 subst_shift_comm_proc n d hnd v' p2]
  | .ite p1 p2 p3 => by
      simp only [shiftProc, substProc,
                 subst_shift_comm_proc n d hnd v' p1,
                 subst_shift_comm_proc n d hnd v' p2,
                 subst_shift_comm_proc n d hnd v' p3]
  | .select p l body => by
      simp only [shiftProc, substProc, subst_shift_comm_proc n d hnd v' body]
  | .offer p brs => by
      simp only [shiftProc, substProc, subst_shift_comm_brs n d hnd v' brs]
  | .handle body h => by
      simp only [shiftProc, substProc,
                 subst_shift_comm_proc n d hnd v' body,
                 subst_shift_comm_handler n d hnd v' h]
  | .call _ _ => rfl

private theorem subst_shift_comm_handler (n d : Nat) (hnd : n ≤ d) (v' : Val) :
    ∀ h : Handler, substHandler (d + 1) v' (shiftHandler n 1 h) = shiftHandler n 1 (substHandler d v' h) :=
  fun h => match h with
  | .mk eff tx tk body_eff tr body_ret => by
      simp only [shiftHandler, substHandler]
      simp only [subst_shift_comm_proc (n + 2) (d + 2) (by omega) v' body_eff,
                 subst_shift_comm_proc (n + 1) (d + 1) (by omega) v' body_ret]

private theorem subst_shift_comm_brs (n d : Nat) (hnd : n ≤ d) (v' : Val) :
    ∀ brs : List (BrLabel × Proc),
    substBrs (d + 1) v' (shiftBrs n 1 brs) = shiftBrs n 1 (substBrs d v' brs) := fun brs =>
  match brs with
  | [] => rfl
  | (l, b) :: rest => by
      simp only [shiftBrs, substBrs,
                 subst_shift_comm_proc n d hnd v' b,
                 subst_shift_comm_brs n d hnd v' rest]

end

theorem lem_subst_shift_comm (n d : Nat) (hnd : n ≤ d) (v' : Val) (P : Proc) :
    substProc (d + 1) v' (shiftProc n 1 P) = shiftProc n 1 (substProc d v' P) :=
  subst_shift_comm_proc n d hnd v' P

-- TODO: defer below to later

-- We need to prove some properties about the network language. I intend to put those in the new file @formal/Choreff/Network/Properties.lean , and these results will purely be in terms of the network, nothing related to the choregraphy language.

-- The exact results we will need involves at least a preservation theorem, stating that if a process (single process, not the whole network) is well-typed and it takes a step, the resulting process is still well-typed with the same type.

-- Following what we did for the analogous proof we did in the choreography language, we need two parts:
-- 1. Small-step preservation, which is defined in terms of ProcRed (line 62-133 of @formal/Choreff/Network/Semantics.lean .)
-- 2. Single-process preservation, which is defined in terms of ProcStep (line 135-137 of @formal/Choreff/Network/Semantics.lean ).

-- Since our language involves effect handlers, we also need the notion of evaluation context typing.  An analogous definition for the choreography language can be found in line 185-298 of @formal/Choreff/Network/Properties.lean , although I believe the rules for the network language should be simper in most cases. The results we need for the preservation theorem is:
-- 1. lem_contextSub: Plugging in a well-typed term with the expected type/effects into a well-typed context gives a new well-typed term. See line 1996 of @formal/Choreff/Choreo/Properties.lean  for an analogous definition.
-- 2. lem_effectsToContexts: If E[P] is well-typed, where E is an evaluation context and P is a process, then E and P are well-typed. See line 2074 of @formal/Choreff/Choreo/Properties.lean for an analogous definition.

-- I would imagine we also need some inversion lemmas to take care of the subtyping relation. There are analogous lemmas and proofs in @formal/Choreff/Choreo/Properties.lean , with names `lem_inv_...`.

--  Before we begin, I want you to sketch out, in high level, what definitions we need and how to organize them in the new file. Don't dive into too much details for now.

end Choreff.Network
