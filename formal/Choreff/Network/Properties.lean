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
  | .fix tf ty body => by
      simp only [shiftVal, substVal, subst_shift_cancel_proc (c + 2) v body]
  | .send p  => by simp [shiftVal, substVal]
  | .recv p  => by simp [shiftVal, substVal]
  | .const k => by simp [shiftVal, substVal]
  | .bot     => by simp [shiftVal, substVal]

private theorem subst_shift_cancel_proc (c : Nat) (v : Val) : ∀ P : Proc,
    substProc c v (shiftProc c 1 P) = P := fun P =>
  match P with
  | .val u => by
      simp only [shiftProc, substProc, subst_shift_cancel_val c v u]
  | .raise _ P => by
      simp only [shiftProc, substProc, subst_shift_cancel_proc c v P]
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
  | .mu t body => by
      simp only [shiftProc, substProc, subst_shift_cancel_proc (c + 2) v body]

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

theorem lem_subst_shift_cancel_val (c : Nat) (v : Val) (u : Val) :
    substVal c v (shiftVal c 1 u) = u :=
  subst_shift_cancel_val c v u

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
  | .fix tf ty body => by
      simp only [shiftVal]
      have : k + n + 2 = (k + 2) + n := by omega
      rw [this]
      exact congrArg (Val.fix tf ty) (shift_shift_proc (k + 2) n d hnd body)
  | .send _ | .recv _ | .const _ | .bot => rfl

theorem shift_shift_proc (k n d : Nat) (hnd : n ≤ d) : ∀ P : Proc,
    shiftProc (k + n) 1 (shiftProc k d P) = shiftProc k (d + 1) P := fun P =>
  match P with
  | .val v => congrArg Proc.val (shift_shift_val k n d hnd v)
  | .raise e P => congrArg (Proc.raise e) (shift_shift_proc k n d hnd P)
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
  | .mu t body => by
      simp only [shiftProc]
      have : k + n + 2 = (k + 2) + n := by omega
      rw [this, shift_shift_proc (k + 2) n d hnd body]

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
  | .fix tf ty body => by
      simp only [shiftVal, substVal]
      exact congrArg (Val.fix tf ty)
        (subst_shift_comm_proc (n + 2) (d + 2) (by omega) v' body)
  | .send _ | .recv _ | .const _ | .bot => rfl

private theorem subst_shift_comm_proc (n d : Nat) (hnd : n ≤ d) (v' : Val) :
    ∀ P : Proc, substProc (d + 1) v' (shiftProc n 1 P) = shiftProc n 1 (substProc d v' P) := fun P =>
  match P with
  | .val u => congrArg Proc.val (subst_shift_comm_val n d hnd v' u)
  | .raise e P => congrArg (Proc.raise e) (subst_shift_comm_proc n d hnd v' P)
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
  | .mu t body => by
      simp only [shiftProc, substProc,
        subst_shift_comm_proc (n + 2) (d + 2) (by omega) v' body]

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

theorem lem_subst_shift_comm_val (n d : Nat) (hnd : n ≤ d) (v' : Val) (u : Val) :
    substVal (d + 1) v' (shiftVal n 1 u) = shiftVal n 1 (substVal d v' u) :=
  subst_shift_comm_val n d hnd v' u

theorem lem_subst_shift_comm_handler (n d : Nat) (hnd : n ≤ d) (v' : Val) (h : Handler) :
    substHandler (d + 1) v' (shiftHandler n 1 h) = shiftHandler n 1 (substHandler d v' h) :=
  subst_shift_comm_handler n d hnd v' h

-- ─── Shift-shift swap (independent cutoffs, no side condition) ───────────────
-- shiftVal a e (shiftVal (p + a) q v) = shiftVal (p + a + e) q (shiftVal a e v)
-- Two shifts at "independent" cutoffs (one at a, one offset by p above it)
-- commute (with the second cutoff sliding up by e). Used for the case where a
-- substituted variable's own index coincides with the shift-comm2 lemma below.

mutual

theorem shift_comm_val (p q e : Nat) : ∀ (a : Nat) (v : Val),
    shiftVal a e (shiftVal (p + a) q v) = shiftVal (p + a + e) q (shiftVal a e v)
  | a, .var j => by
      simp only [shiftVal]
      congr 1
      split_ifs <;> omega
  | a, .lam ty body => by
      simp only [shiftVal]
      have h1 : p + a + 1 = p + (a + 1) := by omega
      have h2 : p + a + e + 1 = p + (a + 1) + e := by omega
      rw [h1, h2]
      exact congrArg (Val.lam ty) (shift_comm_proc p q e (a + 1) body)
  | a, .fix tf ty body => by
      simp only [shiftVal]
      have h1 : p + a + 2 = p + (a + 2) := by omega
      have h2 : p + a + e + 2 = p + (a + 2) + e := by omega
      rw [h1, h2]
      exact congrArg (Val.fix tf ty) (shift_comm_proc p q e (a + 2) body)
  | _, .send _ | _, .recv _ | _, .const _ | _, .bot => rfl

theorem shift_comm_proc (p q e : Nat) : ∀ (a : Nat) (P : Proc),
    shiftProc a e (shiftProc (p + a) q P) = shiftProc (p + a + e) q (shiftProc a e P)
  | a, .val v => congrArg Proc.val (shift_comm_val p q e a v)
  | a, .raise ef P => congrArg (Proc.raise ef) (shift_comm_proc p q e a P)
  | a, .app p1 p2 => by
      simp only [shiftProc, shift_comm_proc p q e a p1, shift_comm_proc p q e a p2]
  | a, .ite p1 p2 p3 => by
      simp only [shiftProc, shift_comm_proc p q e a p1, shift_comm_proc p q e a p2,
                 shift_comm_proc p q e a p3]
  | a, .select l bd body => by
      simp only [shiftProc, shift_comm_proc p q e a body]
  | a, .offer l brs => by
      simp only [shiftProc, shift_comm_brs p q e a brs]
  | a, .handle body h => by
      simp only [shiftProc, shift_comm_proc p q e a body, shift_comm_handler p q e a h]
  | _, .call _ _ => rfl
  | a, .mu t body => by
      simp only [shiftProc]
      have h1 : p + a + 2 = p + (a + 2) := by omega
      have h2 : p + a + e + 2 = p + (a + 2) + e := by omega
      rw [h1, h2, shift_comm_proc p q e (a + 2) body]

theorem shift_comm_handler (p q e : Nat) : ∀ (a : Nat) (h : Handler),
    shiftHandler a e (shiftHandler (p + a) q h) = shiftHandler (p + a + e) q (shiftHandler a e h)
  | a, .mk eff tx tk body_eff tr body_ret => by
      simp only [shiftHandler]
      have h1 : p + a + 2 = p + (a + 2) := by omega
      have h2 : p + a + e + 2 = p + (a + 2) + e := by omega
      have h3 : p + a + 1 = p + (a + 1) := by omega
      have h4 : p + a + e + 1 = p + (a + 1) + e := by omega
      rw [h1, h2, h3, h4, shift_comm_proc p q e (a + 2) body_eff,
          shift_comm_proc p q e (a + 1) body_ret]

theorem shift_comm_brs (p q e : Nat) : ∀ (a : Nat) (brs : List (BrLabel × Proc)),
    shiftBrs a e (shiftBrs (p + a) q brs) = shiftBrs (p + a + e) q (shiftBrs a e brs)
  | a, [] => rfl
  | a, (l, b) :: rest => by
      simp only [shiftBrs, shift_comm_proc p q e a b, shift_comm_brs p q e a rest]

end

-- Same swap, lifted to Network.Frame and Network.EvalCtx (= List Frame).
theorem shift_comm_frame (p q e a : Nat) (f : Frame) :
    shiftFrame a e (shiftFrame (p + a) q f) = shiftFrame (p + a + e) q (shiftFrame a e f) := by
  cases f <;>
    simp [shiftFrame, shift_comm_proc p q e a, shift_comm_val p q e a, shift_comm_handler p q e a]

theorem shift_comm_evalCtx (p q e a : Nat) (ctx : EvalCtx) :
    shiftEvalCtx a e (shiftEvalCtx (p + a) q ctx) = shiftEvalCtx (p + a + e) q (shiftEvalCtx a e ctx) := by
  induction ctx with
  | nil => rfl
  | cons f rest ih =>
      show shiftFrame a e (shiftFrame (p + a) q f) :: shiftEvalCtx a e (shiftEvalCtx (p + a) q rest)
         = shiftFrame (p + a + e) q (shiftFrame a e f) :: shiftEvalCtx (p + a + e) q (shiftEvalCtx a e rest)
      rw [shift_comm_frame p q e a f, ih]

-- shiftFrame preserves whether a frame is `.handle` (and its Effect, since
-- shiftHandler doesn't touch it), so shiftEvalCtx preserves boundHandlers.
theorem EvalCtx.boundHandlers_shiftEvalCtx (c d : Nat) (ctx : EvalCtx) :
    (shiftEvalCtx c d ctx).boundHandlers = ctx.boundHandlers := by
  induction ctx with
  | nil => rfl
  | cons f rest ih =>
      show EvalCtx.boundHandlers (shiftFrame c d f :: shiftEvalCtx c d rest)
         = EvalCtx.boundHandlers (f :: rest)
      cases f with
      | handle h =>
          cases h with
          | mk eff tx tk be tr br =>
              simp [EvalCtx.boundHandlers, shiftFrame, shiftHandler, Handler.eff, ih]
      | _ => simp [EvalCtx.boundHandlers, shiftFrame, ih]

-- ─── Subst-shift commutation, substituting *below* the shift's cutoff ────────
-- Dual of lem_subst_shift_comm (which handles substituting *at or above* the
-- cutoff). Here idx < c+idx+1 always, so the substituted variable sits inside
-- the shift's "untouched" zone — but the value being substituted (v) still
-- needs to be shifted on the side where the shift has already been applied,
-- which is where shift_comm_val's swap is needed (case j = idx).

mutual

theorem subst_shift_comm2_val (idx c d : Nat) (v : Val) : ∀ u : Val,
    substVal idx (shiftVal c d v) (shiftVal (c + idx + 1) d u) = shiftVal (c + idx) d (substVal idx v u)
  | .var j => by
      simp only [shiftVal, substVal]
      by_cases hjW : j < c + idx + 1
      · simp only [hjW, ↓reduceIte]
        by_cases hji : j = idx
        · simp only [hji, show (idx == idx) = true from by simp, ↓reduceIte]
          simpa using shift_comm_val c d idx 0 v
        · have hne : (j == idx) = false := by simp; omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          by_cases hjlt : j < idx
          · simp only [hjlt, ↓reduceIte, shiftVal, show j < c + idx from by omega, ↓reduceIte]
          · have hnlt : ¬ j < idx := hjlt
            simp only [hnlt, ↓reduceIte, shiftVal, show j - 1 < c + idx from by omega, ↓reduceIte]
      · have hnW : ¬ j < c + idx + 1 := hjW
        simp only [hnW, ↓reduceIte]
        have hne1 : (j + d == idx) = false := by simp; omega
        have hnlt1 : ¬ (j + d < idx) := by omega
        simp only [hne1, Bool.false_eq_true, ↓reduceIte, hnlt1, ↓reduceIte]
        have hne2 : (j == idx) = false := by simp; omega
        have hnlt2 : ¬ (j < idx) := by omega
        simp only [shiftVal, hne2, Bool.false_eq_true, ↓reduceIte, hnlt2, ↓reduceIte,
                   show ¬ (j - 1 < c + idx) from by omega, ↓reduceIte]
        congr 1; omega
  | .lam ty body => by
      simp only [shiftVal, substVal]
      have h1 : c + idx + 1 + 1 = c + (idx + 1) + 1 := by omega
      have h2 : c + idx + 1 = c + (idx + 1) := by omega
      rw [h1, h2]
      exact congrArg (Val.lam ty) (subst_shift_comm2_proc (idx + 1) c d v body)
  | .fix tf ty body => by
      simp only [shiftVal, substVal]
      have h1 : c + idx + 1 + 2 = c + (idx + 2) + 1 := by omega
      have h2 : c + idx + 2 = c + (idx + 2) := by omega
      rw [h1, h2]
      exact congrArg (Val.fix tf ty) (subst_shift_comm2_proc (idx + 2) c d v body)
  | .send _ | .recv _ | .const _ | .bot => rfl

theorem subst_shift_comm2_proc (idx c d : Nat) (v : Val) : ∀ P : Proc,
    substProc idx (shiftVal c d v) (shiftProc (c + idx + 1) d P) = shiftProc (c + idx) d (substProc idx v P)
  | .val u => congrArg Proc.val (subst_shift_comm2_val idx c d v u)
  | .raise e P => congrArg (Proc.raise e) (subst_shift_comm2_proc idx c d v P)
  | .app p1 p2 => by
      simp only [shiftProc, substProc,
                 subst_shift_comm2_proc idx c d v p1, subst_shift_comm2_proc idx c d v p2]
  | .ite p1 p2 p3 => by
      simp only [shiftProc, substProc,
                 subst_shift_comm2_proc idx c d v p1, subst_shift_comm2_proc idx c d v p2,
                 subst_shift_comm2_proc idx c d v p3]
  | .select l bd body => by
      simp only [shiftProc, substProc, subst_shift_comm2_proc idx c d v body]
  | .offer l brs => by
      simp only [shiftProc, substProc, subst_shift_comm2_brs idx c d v brs]
  | .handle body h => by
      simp only [shiftProc, substProc,
                 subst_shift_comm2_proc idx c d v body, subst_shift_comm2_handler idx c d v h]
  | .call f ps => rfl
  | .mu t body => by
      simp only [shiftProc, substProc]
      have h1 : c + idx + 1 + 2 = c + (idx + 2) + 1 := by omega
      have h2 : c + idx + 2 = c + (idx + 2) := by omega
      rw [h1, h2, subst_shift_comm2_proc (idx + 2) c d v body]

theorem subst_shift_comm2_handler (idx c d : Nat) (v : Val) : ∀ h : Handler,
    substHandler idx (shiftVal c d v) (shiftHandler (c + idx + 1) d h)
      = shiftHandler (c + idx) d (substHandler idx v h)
  | .mk eff tx tk body_eff tr body_ret => by
      simp only [shiftHandler, substHandler]
      congr 1
      · exact subst_shift_comm2_proc (idx + 2) c d v body_eff
      · exact subst_shift_comm2_proc (idx + 1) c d v body_ret

theorem subst_shift_comm2_brs (idx c d : Nat) (v : Val) : ∀ brs : List (BrLabel × Proc),
    substBrs idx (shiftVal c d v) (shiftBrs (c + idx + 1) d brs) = shiftBrs (c + idx) d (substBrs idx v brs)
  | [] => rfl
  | (l, b) :: rest => by
      simp only [shiftBrs, substBrs,
                 subst_shift_comm2_proc idx c d v b, subst_shift_comm2_brs idx c d v rest]

end

theorem subst_shift_comm2 (c d : Nat) (v : Val) (P : Proc) :
    substProc 0 (shiftVal c d v) (shiftProc (c + 1) d P) = shiftProc c d (substProc 0 v P) := by
  simpa using subst_shift_comm2_proc 0 c d v P

-- shiftProc distributes over Frame.fill, carrying the frame itself along
-- (shiftFrame) — provable directly by cases on the frame shape.
-- shiftProc and substPNamesProc touch disjoint parts of a term (de Bruijn
-- indices vs. process-name strings), so they commute.
mutual

private theorem shift_substPNames_comm_val (qs ps : List PName) (c d : Nat) : ∀ v : Val,
    shiftVal c d (substPNamesVal qs ps v) = substPNamesVal qs ps (shiftVal c d v)
  | .var _ => by simp [shiftVal, substPNamesVal]
  | .lam ty body => by
      simp only [shiftVal, substPNamesVal, shift_substPNames_comm_proc qs ps (c + 1) d body]
  | .fix tf ty body => by
      simp only [shiftVal, substPNamesVal, shift_substPNames_comm_proc qs ps (c + 2) d body]
  | .send _ => by simp [shiftVal, substPNamesVal]
  | .recv _ => by simp [shiftVal, substPNamesVal]
  | .const _ => by simp [shiftVal, substPNamesVal]
  | .bot => by simp [shiftVal, substPNamesVal]

private theorem shift_substPNames_comm_proc (qs ps : List PName) (c d : Nat) : ∀ P : Proc,
    shiftProc c d (substPNamesProc qs ps P) = substPNamesProc qs ps (shiftProc c d P)
  | .val v => by simp only [shiftProc, substPNamesProc, shift_substPNames_comm_val qs ps c d v]
  | .raise _ P => by
      simp only [shiftProc, substPNamesProc, shift_substPNames_comm_proc qs ps c d P]
  | .app p1 p2 => by
      simp only [shiftProc, substPNamesProc, shift_substPNames_comm_proc qs ps c d p1,
                 shift_substPNames_comm_proc qs ps c d p2]
  | .ite p1 p2 p3 => by
      simp only [shiftProc, substPNamesProc, shift_substPNames_comm_proc qs ps c d p1,
                 shift_substPNames_comm_proc qs ps c d p2,
                 shift_substPNames_comm_proc qs ps c d p3]
  | .select _ _ body => by
      simp only [shiftProc, substPNamesProc, shift_substPNames_comm_proc qs ps c d body]
  | .offer _ brs => by
      simp only [shiftProc, substPNamesProc, shift_substPNames_comm_brs qs ps c d brs]
  | .handle body h => by
      simp only [shiftProc, substPNamesProc, shift_substPNames_comm_proc qs ps c d body,
                 shift_substPNames_comm_handler qs ps c d h]
  | .call _ _ => by simp [shiftProc, substPNamesProc]
  | .mu t body => by
      simp only [shiftProc, substPNamesProc, shift_substPNames_comm_proc qs ps (c + 2) d body]

private theorem shift_substPNames_comm_handler (qs ps : List PName) (c d : Nat) : ∀ h : Handler,
    shiftHandler c d (substPNamesHandler qs ps h) = substPNamesHandler qs ps (shiftHandler c d h)
  | .mk eff tx tk body_eff tr body_ret => by
      simp only [shiftHandler, substPNamesHandler,
                 shift_substPNames_comm_proc qs ps (c + 2) d body_eff,
                 shift_substPNames_comm_proc qs ps (c + 1) d body_ret]

private theorem shift_substPNames_comm_brs (qs ps : List PName) (c d : Nat) :
    ∀ brs : List (BrLabel × Proc),
    shiftBrs c d (substPNamesBrs qs ps brs) = substPNamesBrs qs ps (shiftBrs c d brs)
  | [] => by simp [shiftBrs, substPNamesBrs]
  | (_, b) :: rest => by
      simp only [shiftBrs, substPNamesBrs, shift_substPNames_comm_proc qs ps c d b,
                 shift_substPNames_comm_brs qs ps c d rest]

end

-- Public wrapper: `shiftProc` and `substPNamesProc` touch disjoint parts of a
-- term, so they commute.  Needed by `ProcRed_subst`'s `pDef` case, which shows
-- a closed (hence shift-invariant) definition body is substitution-invariant.
theorem lem_shift_substPNames_comm (qs ps : List PName) (c d : Nat) (P : Proc) :
    shiftProc c d (substPNamesProc qs ps P) = substPNamesProc qs ps (shiftProc c d P) :=
  shift_substPNames_comm_proc qs ps c d P

theorem shiftProc_frame_fill (c d : Nat) (f : Frame) (P : Proc) :
    shiftProc c d (f.fill P) = (shiftFrame c d f).fill (shiftProc c d P) := by
  cases f <;> simp [Frame.fill, shiftProc, shiftFrame]

-- Generalisation to a whole EvalCtx = List Frame, by induction on the list.
theorem shiftProc_evalCtx_fill (c d : Nat) (ctx : EvalCtx) (P : Proc) :
    shiftProc c d (EvalCtx.fill ctx P) = EvalCtx.fill (shiftEvalCtx c d ctx) (shiftProc c d P) := by
  induction ctx generalizing P with
  | nil => rfl
  | cons f rest ih =>
      show shiftProc c d (EvalCtx.fill rest (f.fill P)) = _
      rw [ih (f.fill P), shiftProc_frame_fill]
      rfl

private theorem lem_shiftBrs_of_forall (Γlen n : Nat) (branches : List (BrLabel × Proc))
    (h : ∀ l P, (l, P) ∈ branches → shiftProc Γlen n P = P) :
    shiftBrs Γlen n branches = branches := by
  induction branches with
  | nil => rfl
  | cons hd rest ih =>
      obtain ⟨l, P0⟩ := hd
      simp only [shiftBrs, h l P0 List.mem_cons_self, List.cons.injEq, true_and]
      exact ih (fun l' P' hmem => h l' P' (List.mem_cons_of_mem _ hmem))

-- lem_typed_shiftfree_proc: a term typed under Γ has all free variable indices
-- below |Γ|, so shifting from any cutoff ≥ |Γ| is a no-op. (Generalized beyond
-- Choreo's lem_typed_shiftfree, which only covers cutoff = |Γ| exactly, since
-- we need arbitrary cutoffs for closed (Γ = []) terms in ProcRed_shift.)
theorem lem_typed_shiftfree_proc
    {F : List EffSig} {D : List ProcDef}
    {Θ : PCtx} {Γ : TyCtx} {P : Proc} {τ : Ty} {ē : List Effect}
    (h : TypedN F D Θ Γ P τ ē) :
    ∀ c n, Γ.length ≤ c → shiftProc c n P = P := by
  induction h with
  | bot Γ => intro c n _; rfl
  | var Γ x t hLookup _ =>
      intro c n hc
      simp only [shiftProc, shiftVal]
      have hx : x < Γ.length := (List.getElem?_eq_some_iff.mp hLookup).1
      simp only [show x < c from by omega, if_pos]
  | const Γ c' => intro c n _; rfl
  | send Γ p τ _ _ => intro c n _; rfl
  | recv Γ p τ _ _ => intro c n _; rfl
  | abs Γ τ τ' ē body _ _ ihBody =>
      intro c n hc
      simp only [shiftProc, shiftVal]
      simp [ihBody (c + 1) n (by simp only [List.length_cons] at *; omega)]
  | app Γ P1 P2 τ τ' ē _ _ ih1 ih2 =>
      intro c n hc
      simp [shiftProc, ih1 c n hc, ih2 c n hc]
  | appBot Γ P1 P2 ē _ _ ih1 ih2 =>
      intro c n hc
      simp [shiftProc, ih1 c n hc, ih2 c n hc]
  | ite Γ P0 P1 P2 τ ē _ _ _ ih0 ih1 ih2 =>
      intro c n hc
      simp [shiftProc, ih0 c n hc, ih1 c n hc, ih2 c n hc]
  | choose Γ p l P0 τ ē _ _ ih =>
      intro c n hc
      simp [shiftProc, ih c n hc]
  | offer Γ p branches τ ē _ _ hBrs ihBrs =>
      intro c n hc
      simp only [shiftProc]
      exact congrArg (Proc.offer p) (lem_shiftBrs_of_forall c n branches
        (fun l P0 hmem => ihBrs l P0 hmem c n hc))
  | fix Γ τ τ' ē body _ _ ihBody =>
      intro c n hc
      simp only [shiftProc, shiftVal]
      simp [ihBody (c + 2) n (by simp only [List.length_cons] at *; omega)]
  | mu Γ τk τ ē P _ _ _ _ ihP =>
      intro c n hc
      simp only [shiftProc]
      simp [ihP (c + 2) n (by simp only [List.length_cons] at *; omega)]
  | call Γ f ps qs τ ē body _ _ _ _ => intro c n _; rfl
  | handle Γ qs P0 h τ ē sig _ _ _ _ _ _ _ _ hEffBody hRetBody hP0 ihEffBody ihRetBody ihP0 =>
      intro c n hc
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.contVarTy, Handler.effVarTy, Handler.retVarTy] at ihEffBody ihRetBody
        simp only [shiftProc, shiftHandler, Proc.handle.injEq, Handler.mk.injEq, true_and]
        refine ⟨ihP0 c n hc, ?_, ihRetBody (c + 1) n (by simp only [List.length_cons] at *; omega)⟩
        have := ihEffBody (c + 2) n (by simp only [List.length_cons] at *; omega)
        rwa [show c + 1 + 1 = c + 2 from by omega]
  | raise Γ sig eff P0 _ _ _ _ _ _ ihP0 =>
      intro c n hc
      simp only [shiftProc, ihP0 c n hc]
  | sub Γ P0 τ1 τ2 ē1 ē2 _ _ _ ih => intro c n hc; exact ih c n hc

-- ─── ProcRed is preserved under shiftProc (silent steps only) ────────────────
-- Covers every `.silent` ProcRed rule, including pDef (via WFProcDefs: the
-- called body is closed, hence shift-invariant at any cutoff).

theorem ProcRed_shift {F : List EffSig} {D : List ProcDef} (hWFD : WFProcDefs F D)
    (c d : Nat) {P Q : Proc}
    (h : ProcRed F D P .silent Q) :
    ProcRed F D (shiftProc c d P) .silent (shiftProc c d Q) := by
  cases h with
  | pApp ty body v =>
      simp only [shiftProc, shiftVal]
      rw [← subst_shift_comm2 c d v body]
      exact ProcRed.pApp ty (shiftProc (c + 1) d body) (shiftVal c d v)
  | pIfTrue pt pe =>
      simp only [shiftProc, shiftVal]
      exact ProcRed.pIfTrue _ _
  | pIfFalse pt pe =>
      simp only [shiftProc, shiftVal]
      exact ProcRed.pIfFalse _ _
  | pBot =>
      simp only [shiftProc, shiftVal]
      exact ProcRed.pBot
  | muBot t =>
      simp only [shiftProc, shiftVal]
      exact ProcRed.muBot _
  | pFix tf ty body v =>
      simp only [shiftProc, shiftVal]
      have step1 := subst_shift_comm2_proc 1 c d (Val.fix tf ty body) body
      have step2 := subst_shift_comm2_proc 0 c d v (substProc 1 (Val.fix tf ty body) body)
      simp only [Nat.add_zero] at step2
      rw [← step2, ← step1]
      exact ProcRed.pFix tf ty (shiftProc (c + 2) d body) (shiftVal c d v)
  | pDef f ps qs ty ē body hmem hlen =>
      simp only [shiftProc]
      have hWF := hWFD.2 _ hmem
      have hClosed : shiftProc c d body = body :=
        lem_typed_shiftfree_proc hWF.2.1 c d (Nat.zero_le c)
      rw [shift_substPNames_comm_proc qs ps c d body, hClosed]
      exact ProcRed.pDef f ps qs ty ē body hmem hlen
  | pHandle ctx h v sig hbh hsig hname =>
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effBody] at hbh hname ⊢
        set K := Val.lam (substPNamesTy sig.params eff.params sig.retType)
              (Proc.handle ((shiftEvalCtx 0 1 ctx).fill (Proc.val (Val.var 0)))
                           (shiftHandler 0 1 (Handler.mk eff tx tk body_eff tr body_ret))) with hKdef
        have step2 := subst_shift_comm2_proc 0 c d K (substProc 1 v body_eff)
        simp only [Nat.add_zero] at step2
        rw [← step2]
        have step1 := subst_shift_comm2_proc 1 c d v body_eff
        have hc2 : c + 1 + 1 = c + 2 := by omega
        rw [hc2] at step1
        rw [← step1]
        simp only [shiftProc, shiftHandler]
        rw [shiftProc_evalCtx_fill]
        have hbh' : eff ∉ (shiftEvalCtx c d ctx).boundHandlers := by
          rw [EvalCtx.boundHandlers_shiftEvalCtx]; exact hbh
        have hred := ProcRed.pHandle (F := F) (D := D) (shiftEvalCtx c d ctx)
          (Handler.mk eff tx tk (shiftProc (c + 2) d body_eff) tr (shiftProc (c + 1) d body_ret))
          (shiftVal c d v) sig hbh' hsig hname
        simp only [Handler.eff, Handler.effBody] at hred
        have hK : shiftVal c d K
          = Val.lam (substPNamesTy sig.params eff.params sig.retType)
              (Proc.handle ((shiftEvalCtx 0 1 (shiftEvalCtx c d ctx)).fill (Proc.val (Val.var 0)))
                           (shiftHandler 0 1 (shiftHandler c d (Handler.mk eff tx tk body_eff tr body_ret)))) := by
          rw [hKdef]
          simp only [shiftVal, shiftProc]
          rw [shiftProc_evalCtx_fill]
          have hEC : shiftEvalCtx (c + 1) d (shiftEvalCtx 0 1 ctx) = shiftEvalCtx 0 1 (shiftEvalCtx c d ctx) := by
            have := shift_comm_evalCtx c d 1 0 ctx
            simpa using this.symm
          have hH : shiftHandler (c + 1) d (shiftHandler 0 1 (Handler.mk eff tx tk body_eff tr body_ret))
              = shiftHandler 0 1 (shiftHandler c d (Handler.mk eff tx tk body_eff tr body_ret)) := by
            have := shift_comm_handler c d 1 0 (Handler.mk eff tx tk body_eff tr body_ret)
            simpa using this.symm
          have hvar0 : shiftProc (c + 1) d (Proc.val (Val.var 0)) = Proc.val (Val.var 0) := by
            simp only [shiftProc, shiftVal]
            congr 2
          rw [hEC, hvar0, hH]
        rw [hK]
        exact hred
  | pReturn h v =>
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [shiftProc, shiftHandler, Handler.retBody]
        rw [← subst_shift_comm2 c d v body_ret]
        exact ProcRed.pReturn _ (shiftVal c d v)

-- ─── ProcStep and ProcSilentSteps are preserved under shiftProc ──────────────

theorem ProcStep_shift {F : List EffSig} {D : List ProcDef} (hWFD : WFProcDefs F D)
    (c d : Nat) {P Q : Proc}
    (h : ProcStep F D P .silent Q) :
    ProcStep F D (shiftProc c d P) .silent (shiftProc c d Q) := by
  cases h with
  | step P0 Q0 ctx0 l hRed =>
    rw [shiftProc_evalCtx_fill, shiftProc_evalCtx_fill]
    exact ProcStep.step _ _ (shiftEvalCtx c d ctx0) .silent (ProcRed_shift hWFD c d hRed)

-- ─── Evaluation context typing ────────────────────────────────────────────────
--
-- TypedEC F D Θ Γ ctx τ₁ τ₂ ē₁ ē₂
-- means: in context Θ; Γ, the evaluation context ctx maps a hole of type τ₁ | ē₁
-- to the result type τ₂ | ē₂.
--
-- Unlike the Choreo version, there is a single Θ throughout: TypedN.handle never
-- rescopes the process context, so no Θ' is needed.  Also, `EvalCtx := List Frame`
-- here has no binder-introducing frame (no let), so Γ never changes either.
--
-- IMPORTANT: `EvalCtx.fill` is `ctx.foldl (fun inner f => f.fill inner) p`, so for
-- `ctx = f :: rest`, `ctx.fill p = rest.fill (f.fill p)` — i.e. `f` (the head) is
-- the frame closest to the hole (innermost) and `rest` is everything further out.
-- This is the opposite convention from Choreo's `.frame f rest` (there, `f` is
-- outermost). Each constructor below reflects that: the *premise* about `f` is a
-- direct typing fact (not a further `TypedEC`), while `rest` carries the recursive
-- `TypedEC` from the intermediate type/effects (after applying `f`) to the result.

inductive TypedEC (F : List EffSig) (D : List ProcDef) (Θ : PCtx) (Γ : TyCtx)
    : EvalCtx → Ty → Ty → List Effect → List Effect → Prop where

  -- [EEmpty]
  -- The pn side conditions match Choreo's `TypedEC.empty`.  They record that
  -- the hole's type and row are well scoped, which is what makes `TySub.refl`
  -- available when inverting a context typing through its `sub` wrappers.
  | empty (τ : Ty) (ē : List Effect) :
      pnTy τ ⊆ Θ → pnEffRow ē ⊆ Θ →
      TypedEC F D Θ Γ [] τ τ ē ē

  -- [EAppL]   P₂ : τ₂ | ē     rest : τ₃ ∣ ē → τresult | ēresult
  --           ─────────────────────────────────────────────────────
  --           (appL P₂ :: rest) : (τ₂ →^ē τ₃) ∣ ē → τresult | ēresult
  | appL (rest : EvalCtx) (P2 : Proc) (τ2 τ3 τresult : Ty) (ē ēresult : List Effect) :
      TypedN F D Θ Γ P2 τ2 ē →
      TypedEC F D Θ Γ rest τ3 τresult ē ēresult →
      TypedEC F D Θ Γ (.appL P2 :: rest) (.arrow τ2 ē τ3) τresult ē ēresult

  -- [EAppR]   v : τ₂ →^ē τ₃     rest : τ₃ ∣ ē → τresult | ēresult
  --           ─────────────────────────────────────────────────────
  --           (appR v :: rest) : τ₂ ∣ ē → τresult | ēresult
  | appR (rest : EvalCtx) (v : Val) (τ2 τ3 τresult : Ty) (ē ēresult : List Effect) :
      TypedN F D Θ Γ (.val v) (.arrow τ2 ē τ3) [] →
      TypedEC F D Θ Γ rest τ3 τresult ē ēresult →
      TypedEC F D Θ Γ (.appR v :: rest) τ2 τresult ē ēresult

  -- [EAppLBot]   P₂ : ⊥ | ē     rest : ⊥ ∣ ē → τresult | ēresult
  | appLBot (rest : EvalCtx) (P2 : Proc) (τresult : Ty) (ē ēresult : List Effect) :
      TypedN F D Θ Γ P2 .bot ē →
      TypedEC F D Θ Γ rest .bot τresult ē ēresult →
      TypedEC F D Θ Γ (.appL P2 :: rest) .bot τresult ē ēresult

  -- [EAppRBot]   v : ⊥     rest : ⊥ ∣ ē → τresult | ēresult
  | appRBot (rest : EvalCtx) (v : Val) (τresult : Ty) (ē ēresult : List Effect) :
      TypedN F D Θ Γ (.val v) .bot [] →
      TypedEC F D Θ Γ rest .bot τresult ē ēresult →
      TypedEC F D Θ Γ (.appR v :: rest) .bot τresult ē ēresult

  -- [EIf]   Pt : τ2 | ē     Pe : τ2 | ē     rest : τ2 ∣ ē → τresult | ēresult
  --         ─────────────────────────────────────────────────────────────────
  --         (ite Pt Pe :: rest) : Bool ∣ ē → τresult | ēresult
  | ite (rest : EvalCtx) (Pt Pe : Proc) (τ2 τresult : Ty) (ē ēresult : List Effect) :
      TypedN F D Θ Γ Pt τ2 ē →
      TypedN F D Θ Γ Pe τ2 ē →
      TypedEC F D Θ Γ rest τ2 τresult ē ēresult →
      TypedEC F D Θ Γ (.ite Pt Pe :: rest) (.base "Bool") τresult ē ēresult

  -- [EHandle]   h well-formed handler for effect F(p̄); τ2 = handler's result type
  --             effBody : τ2 | ē     retBody : τ2 | ē
  --             rest : τ2 ∣ ē → τresult | ēresult
  --             ────────────────────────────────────────────────────────────────
  --             (handle h :: rest) : τ2 ∣ (F(p̄) :: ē) → τresult | ēresult
  | handle (rest : EvalCtx) (h : Handler) (τ2 τresult : Ty) (ē ēresult : List Effect)
           (qs : List PName) (sig : EffSig) :
      sig ∈ F →
      sig.name = h.eff.name →
      sig.params = qs →
      h.eff.params.length = qs.length →
      h.eff.params.Nodup →
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType →
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) ē τ2 →
      h.eff.params.toFinset ⊆ Θ →
      -- as with `empty`, the hole's type is otherwise unconstrained here (it is
      -- the handled body's type, and the body is the hole)
      pnTy h.retVarTy ⊆ Θ →
      TypedN F D Θ (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ2 ē →
      TypedN F D Θ (h.retVarTy :: Γ) h.retBody τ2 ē →
      TypedEC F D Θ Γ rest τ2 τresult ē ēresult →
      TypedEC F D Θ Γ (.handle h :: rest) h.retVarTy τresult (h.eff :: ē) ēresult

  -- [ERaise]   the hole is the raise's argument, typed at the effect's argument
  --            type with an empty row; the frame *adds* `eff` going outward.
  | raise (rest : EvalCtx) (τresult : Ty) (ēresult : List Effect)
          (sig : EffSig) (eff : Effect) :
      sig ∈ F →
      sig.name = eff.name →
      sig.params.length = eff.params.length →
      eff.params.Nodup →
      eff.params.toFinset ⊆ Θ →
      TypedEC F D Θ Γ rest (substPNamesTy sig.params eff.params sig.retType)
        τresult [eff] ēresult →
      TypedEC F D Θ Γ (.raise eff :: rest)
        (substPNamesTy sig.params eff.params sig.argType) τresult [] ēresult

  -- [ESub]
  | sub (ctx : EvalCtx) (τ1 τ2 τ1' τ2' : Ty) (ē1 ē2 ē1' ē2' : List Effect) :
      TySub Θ τ1' τ1 →
      TySub Θ τ2 τ2' →
      EffRow.sub Θ ē1' ē1 →
      EffRow.sub Θ ē2 ē2' →
      TypedEC F D Θ Γ ctx τ1 τ2 ē1 ē2 →
      TypedEC F D Θ Γ ctx τ1' τ2' ē1' ē2'

-- ─── Values are effect-free ───────────────────────────────────────────────────

theorem lem_val_EffectFree
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ Γ (.val V) τ ē) :
    TypedN F D Θ Γ (.val V) τ [] := by
  generalize h' : (Proc.val V) = p at h
  induction h generalizing V with
  | bot Γ => simpa [h'] using TypedN.bot (F := F) (D := D) Θ Γ
  | var Γ x t hx hPn => simpa [h'] using TypedN.var (F := F) (D := D) Θ Γ x t hx hPn
  | const Γ c => simpa [h'] using TypedN.const (F := F) (D := D) Θ Γ c
  | send Γ p τ hp hPn => simpa [h'] using TypedN.send (F := F) (D := D) Θ Γ p τ hp hPn
  | recv Γ p τ hp hPn => simpa [h'] using TypedN.recv (F := F) (D := D) Θ Γ p τ hp hPn
  | abs Γ τ τ' ē body hBody hPn =>
      simpa [h'] using TypedN.abs (F := F) (D := D) Θ Γ τ τ' ē body hBody hPn
  | mu => cases h'
  | fix Γ τ τ' ē body hBody hPn =>
      simpa [h'] using TypedN.fix (F := F) (D := D) Θ Γ τ τ' ē body hBody hPn
  | app => cases h'
  | appBot => cases h'
  | ite => cases h'
  | choose => cases h'
  | offer => cases h'
  | call => cases h'
  | handle => cases h'
  | raise => cases h'
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact TypedN.sub _ _ _ _ _ _ _ (ihInner V h') hTySub ⟨List.nil_subset _, by simp [pnEffRow]⟩

-- ─── Process names respect the process context ───────────────────────────────
--
-- The global invariant that lets us reconstruct TySub-reflexivity witnesses:
-- every type/effect-row appearing in a valid TypedN judgement respects Θ.
-- (This mirrors Choreff.Choreo.lem_pn_in_pctx; it needed the extra pn side
-- conditions just added to var/send/recv/abs/fix/offer/WFEffSig/WFProcDef.)

private lemma foldl_union_mem {α β : Type*} [DecidableEq α]
    (init : Finset α) (l : List β) (f : β → Finset α) (p : α) :
    p ∈ l.foldl (fun acc e => acc ∪ f e) init ↔ p ∈ init ∨ ∃ e ∈ l, p ∈ f e := by
  induction l generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨e', he', hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl rfl, h⟩
      · exact Or.inr ⟨e', Or.inr he', hp⟩
    · rintro (h | ⟨e', (rfl | he'), hp⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨e', he', hp⟩

private lemma pnEffRow_mem_iff (ē : List Effect) (p : PName) :
    p ∈ pnEffRow ē ↔ ∃ e ∈ ē, p ∈ pnEff e := by
  unfold pnEffRow
  rw [foldl_union_mem]
  simp

theorem lem_pnEffRow_mono {ē1 ē2 : List Effect} (h : ē1 ⊆ ē2) :
    pnEffRow ē1 ⊆ pnEffRow ē2 := by
  intro p hp
  rw [pnEffRow_mem_iff] at hp ⊢
  obtain ⟨e, he, hpe⟩ := hp
  exact ⟨e, h he, hpe⟩

theorem lem_procsub_in_p (qs ps : List PName) (p : PName)
    (hp : p ∈ qs) (hLen : ps.length = qs.length) :
    substPName qs ps p ∈ ps := by
  have hIdx : qs.findIdx (· == p) < ps.length := by simp [hLen, hp]
  have hEq : substPName qs ps p = ps.get ⟨qs.findIdx (· == p), hIdx⟩ := by
    simp [substPName, hIdx]
  exact hEq ▸ List.get_mem _ _

theorem lem_procsub_in_effrow (qs ps : List PName) (ē : List Effect)
    (hLen : ps.length = qs.length) (hPnContain : pnEffRow ē ⊆ qs.toFinset) :
    pnEffRow (substPNamesEffRow qs ps ē) ⊆ ps.toFinset := by
  intro p hp
  rw [pnEffRow_mem_iff] at hp
  obtain ⟨e', he'mem, hp'⟩ := hp
  simp only [substPNamesEffRow, List.mem_map] at he'mem
  obtain ⟨e, hemem, rfl⟩ := he'mem
  simp only [pnEff, substPNamesEffect, List.mem_toFinset, List.mem_map] at hp'
  obtain ⟨q, hqmem, rfl⟩ := hp'
  apply List.mem_toFinset.mpr
  apply lem_procsub_in_p qs ps q _ hLen
  apply List.mem_toFinset.mp
  apply hPnContain
  exact (pnEffRow_mem_iff ē q).mpr ⟨e, hemem, by simp [pnEff, List.mem_toFinset, hqmem]⟩

theorem lem_procsub_in_ty (qs ps : List PName) (τ : Ty)
    (hLen : ps.length = qs.length) (hPnContain : pnTy τ ⊆ qs.toFinset) :
    pnTy (substPNamesTy qs ps τ) ⊆ ps.toFinset := by
  induction τ with
  | base α => simp [pnTy, substPNamesTy]
  | bot => simp [pnTy, substPNamesTy]
  | arrow τ1 ē τ2 iht1 iht2 =>
    simp only [pnTy, substPNamesTy]
    simp only [pnTy] at hPnContain
    have ht1 : pnTy τ1 ⊆ qs.toFinset :=
      Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
        hPnContain
    have ht2 : pnTy τ2 ⊆ qs.toFinset :=
      Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
        hPnContain
    have hē : pnEffRow ē ⊆ qs.toFinset := Finset.Subset.trans Finset.subset_union_right hPnContain
    exact Finset.union_subset (Finset.union_subset (iht1 ht1) (iht2 ht2))
      (lem_procsub_in_effrow qs ps ē hLen hē)

-- Unconditional (no length/Nodup hypotheses needed): pnTy/pnEffRow commute
-- exactly with substPNames, since substitution is applied pointwise to names.
theorem lem_pnEff_substPNames (qs ps : List PName) (eff : Effect) :
    pnEff (substPNamesEffect qs ps eff) = (pnEff eff).image (substPName qs ps) := by
  simp only [pnEff, substPNamesEffect]
  ext p; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

theorem lem_pnEffRow_substPNames (qs ps : List PName) (ē : List Effect) :
    pnEffRow (substPNamesEffRow qs ps ē) = (pnEffRow ē).image (substPName qs ps) := by
  ext p
  simp only [Finset.mem_image, pnEffRow_mem_iff, substPNamesEffRow, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, hmem, rfl⟩, hp⟩
    rw [lem_pnEff_substPNames] at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, ⟨e, hmem, hq⟩, rfl⟩
  · rintro ⟨q, ⟨e, hmem, hq⟩, rfl⟩
    exact ⟨substPNamesEffect qs ps e, ⟨e, hmem, rfl⟩,
           lem_pnEff_substPNames qs ps e ▸ Finset.mem_image_of_mem _ hq⟩

theorem lem_pnTy_substPNames (qs ps : List PName) (τ : Ty) :
    pnTy (substPNamesTy qs ps τ) = (pnTy τ).image (substPName qs ps) := by
  induction τ with
  | base α => simp [pnTy, substPNamesTy]
  | bot => simp [pnTy, substPNamesTy]
  | arrow τ1 ē τ2 iht1 iht2 =>
      simp only [pnTy, substPNamesTy, iht1, iht2, lem_pnEffRow_substPNames,
        Finset.image_union]

-- ─── Composing two process-name substitutions ────────────────────────────────
-- Applying outer qs/ps after inner qs'/ps' equals applying qs'/ps'' where
-- ps'' = ps'.map (substPName qs ps), as long as the inner substitution's
-- domain (qs') covers everything being renamed. Needed for the `call`/
-- `handle`/`raise` cases of lem_procsub_in_proc, where the term already
-- embeds one process-name substitution (from D or F) before we apply ours.

private theorem lem_substPName_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) {p : PName} (hp : p ∈ qs') :
    substPName qs ps (substPName qs' ps' p) = substPName qs' (ps'.map (substPName qs ps)) p := by
  unfold substPName
  have hi : qs'.findIdx (· == p) < qs'.length := List.findIdx_lt_length.mpr ⟨p, hp, by simp⟩
  have hi' : qs'.findIdx (· == p) < ps'.length := hLen' ▸ hi
  rw [show ps'.getD (qs'.findIdx (· == p)) p = ps'[qs'.findIdx (· == p)]'hi' from
    by simp [List.getD, List.getElem?_eq_getElem hi']]
  simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi']

private theorem lem_substPNamesEffect_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (e : Effect)
    (hpnEff : pnEff e ⊆ qs'.toFinset) :
    substPNamesEffect qs ps (substPNamesEffect qs' ps' e) =
    substPNamesEffect qs' (ps'.map (substPName qs ps)) e := by
  simp only [substPNamesEffect, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hpmem
  apply lem_substPName_comm _ _ _ _ hLen'
  exact List.mem_toFinset.mp (hpnEff (by simp [pnEff, List.mem_toFinset, hpmem]))

private theorem lem_substPNamesEffRow_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (ē : List Effect)
    (hpnEffRow : pnEffRow ē ⊆ qs'.toFinset) :
    substPNamesEffRow qs ps (substPNamesEffRow qs' ps' ē) =
    substPNamesEffRow qs' (ps'.map (substPName qs ps)) ē := by
  simp only [substPNamesEffRow, List.map_map]
  apply List.map_congr_left
  intro e hemem
  apply lem_substPNamesEffect_comm _ _ _ _ hLen'
  intro p hp
  exact hpnEffRow ((pnEffRow_mem_iff ē p).mpr ⟨e, hemem, hp⟩)

private theorem lem_substPNamesTy_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (τ : Ty)
    (hpnTy : pnTy τ ⊆ qs'.toFinset) :
    substPNamesTy qs ps (substPNamesTy qs' ps' τ) =
    substPNamesTy qs' (ps'.map (substPName qs ps)) τ := by
  induction τ with
  | base α => simp [substPNamesTy]
  | bot => simp [substPNamesTy]
  | arrow τ1 ē τ2 ih1 ih2 =>
      simp only [pnTy] at hpnTy
      have ht1 : pnTy τ1 ⊆ qs'.toFinset :=
        (Finset.subset_union_left.trans Finset.subset_union_left).trans hpnTy
      have ht2 : pnTy τ2 ⊆ qs'.toFinset :=
        (Finset.subset_union_right.trans Finset.subset_union_left).trans hpnTy
      have hEffRow : pnEffRow ē ⊆ qs'.toFinset := Finset.subset_union_right.trans hpnTy
      simp only [substPNamesTy, Ty.arrow.injEq]
      exact ⟨ih1 ht1, lem_substPNamesEffRow_comm qs ps qs' ps' hLen' ē hEffRow, ih2 ht2⟩

-- substPNames preserves TySub/EffRow.sub.
theorem lem_EffRow_sub_substPNames (qs ps : List PName) {Θ : PCtx} {ē1 ē2 : List Effect}
    (h : EffRow.sub Θ ē1 ē2) :
    EffRow.sub (Θ.image (substPName qs ps)) (substPNamesEffRow qs ps ē1)
      (substPNamesEffRow qs ps ē2) :=
  ⟨List.map_subset _ h.1, lem_pnEffRow_substPNames qs ps ē2 ▸ Finset.image_subset_image h.2⟩

theorem lem_TySub_substPNames (qs ps : List PName) {Θ : PCtx} {τ1 τ2 : Ty} (h : TySub Θ τ1 τ2) :
    TySub (Θ.image (substPName qs ps)) (substPNamesTy qs ps τ1) (substPNamesTy qs ps τ2) := by
  induction h with
  | base α => simpa [substPNamesTy] using TySub.base α
  | bot => simpa [substPNamesTy] using TySub.bot
  | arrow t2 t1 t1' t2' e1 e2 hCont hCo hEffSub ihCont ihCo =>
      simpa only [substPNamesTy] using
        TySub.arrow _ _ _ _ _ _ ihCont ihCo (lem_EffRow_sub_substPNames qs ps hEffSub)
  | trans t1 t2 t3 h12 h23 ih12 ih23 => exact TySub.trans _ _ _ ih12 ih23

theorem lem_TySub_pn_both (Θ : PCtx) {τ1 τ2 : Ty} (h : TySub Θ τ1 τ2) :
    pnTy τ1 ⊆ Θ ∧ pnTy τ2 ⊆ Θ := by
  induction h with
  | base α => exact ⟨by simp [pnTy], by simp [pnTy]⟩
  | bot => exact ⟨by simp [pnTy], by simp [pnTy]⟩
  | arrow t2 t1 t1' t2' e1 e2 hCont hCo hEffSub ihCont ihCo =>
      have he1 : pnEffRow e1 ⊆ Θ := (lem_pnEffRow_mono hEffSub.1).trans hEffSub.2
      refine ⟨?_, ?_⟩
      · simp only [pnTy]; exact Finset.union_subset (Finset.union_subset ihCont.2 ihCo.1) he1
      · simp only [pnTy]; exact Finset.union_subset (Finset.union_subset ihCont.1 ihCo.2) hEffSub.2
  | trans t1 t2 t3 h12 h23 ih12 ih23 => exact ⟨ih12.1, ih23.2⟩

-- TySub's `trans` constructor means a single-step `cases` cannot invert the shape
-- of an arrow subtype (unlike Choreo's TySub, which has no `trans` constructor).
-- This lemma collapses any `trans`-chain down to a single `arrow` decomposition.
theorem lem_TySub_inv_arrow_left {Θ : PCtx} {t1 t1' : Ty} {e1 : List Effect} {X : Ty}
    (h : TySub Θ (.arrow t1 e1 t1') X) :
    ∃ t2 e2 t2', X = .arrow t2 e2 t2' ∧ TySub Θ t2 t1 ∧ TySub Θ t1' t2' ∧ EffRow.sub Θ e1 e2 := by
  generalize hEq : (Ty.arrow t1 e1 t1') = Y at h
  induction h generalizing t1 e1 t1' with
  | base α => cases hEq
  | bot => cases hEq
  | arrow t2 t1'' t1''' t2' e1' e2 hCont hCo hEffSub =>
      simp only [Ty.arrow.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      exact ⟨t2, e2, t2', rfl, hCont, hCo, hEffSub⟩
  | trans u1 u2 u3 h12 h23 ih12 ih23 =>
      obtain ⟨t2, e2, t2', hEq2, hCont2, hCo2, hEffSub2⟩ := ih12 hEq
      obtain ⟨t3, e3, t3', hEq3, hCont3, hCo3, hEffSub3⟩ := ih23 hEq2.symm
      exact ⟨t3, e3, t3', hEq3, TySub.trans _ _ _ hCont3 hCont2, TySub.trans _ _ _ hCo2 hCo3,
             ⟨hEffSub2.1.trans hEffSub3.1, hEffSub3.2⟩⟩

theorem lem_pn_in_pctx
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (P : Proc) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ Γ P τ ē) :
    pnTy τ ⊆ Θ ∧ pnEffRow ē ⊆ Θ := by
  induction h with
  | bot Γ => exact ⟨by simp [pnTy], by simp [pnEffRow]⟩
  | var Γ x t hx hPn => exact ⟨hPn, by simp [pnEffRow]⟩
  | const Γ c => exact ⟨by simp [pnTy], by simp [pnEffRow]⟩
  | send Γ p τ hp hPn => exact ⟨by simpa [pnTy, pnEffRow] using hPn, by simp [pnEffRow]⟩
  | recv Γ p τ hp hPn => exact ⟨by simpa [pnTy, pnEffRow] using hPn, by simp [pnEffRow]⟩
  | abs Γ τ τ' ē body hBody hPn => exact ⟨hPn, by simp [pnEffRow]⟩
  | app Γ P1 P2 τ τ' ē hP1 hP2 ihP1 ihP2 =>
      simp only [pnTy] at ihP1
      exact ⟨Finset.Subset.trans Finset.subset_union_right
        (Finset.Subset.trans Finset.subset_union_left ihP1.1), ihP1.2⟩
  | appBot Γ P1 P2 ē hP1 hP2 ihP1 ihP2 => exact ihP1
  | ite Γ P P1 P2 τ ē hP hP1 hP2 ihP ihP1 ihP2 => exact ihP1
  | choose Γ p l P τ ē hp hP ihP => exact ihP
  | offer Γ p branches τ ē hp hNe hBrs ihBrs =>
      cases branches with
      | nil => exact absurd rfl hNe
      | cons hd rest =>
        obtain ⟨l, P0⟩ := hd
        exact ihBrs l P0 List.mem_cons_self
  | mu Γ τk τ ē P _ _ _ _ ih => exact ih
  | fix Γ τ τ' ē body hBody hPn => exact ⟨hPn, by simp [pnEffRow]⟩
  | call Γ f ps qs τ ē body hDef hLen hNodup hIn =>
      have hWF := hWFD.2 _ hDef
      have hpsTheta : ps.toFinset ⊆ Θ := fun x hx => hIn x (List.mem_toFinset.mp hx)
      exact ⟨(lem_procsub_in_ty qs ps τ hLen hWF.2.2.1).trans hpsTheta,
             (lem_procsub_in_effrow qs ps ē hLen hWF.2.2.2).trans hpsTheta⟩
  | handle Γ qs P h τ ē sig hSig hName hSigPs hLen hNodup hEffTy hContTy hSub hEffBody hRetBody hP ihP =>
      exact ihP
  | raise Γ sig eff v hSig hName hLen hNodup hPs hv ihv =>
      have hWFsig := hWFF.2 sig hSig
      refine ⟨(lem_procsub_in_ty sig.params eff.params sig.retType hLen.symm
        hWFsig.2.2).trans hPs, ?_⟩
      simp only [pnEffRow, List.foldl_cons, List.foldl_nil, Finset.empty_union, pnEff]
      exact hPs
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact ⟨(lem_TySub_pn_both Θ hTySub).2, hEffSub.2⟩

-- ─── Inversion lemmas ─────────────────────────────────────────────────────────
--
-- Each lemma inverts a specific Proc/Val constructor, threading through any
-- number of TypedN.sub layers by inducting on the derivation.

-- `⊥` is related only to itself, on either side.
theorem lem_TySub_bot_left {Θ : PCtx} {Z Y : Ty} (h : TySub Θ Z Y) (hZ : Z = .bot) :
    Y = .bot := by
  induction h with
  | base α => cases hZ
  | bot => rfl
  | arrow => cases hZ
  | trans u1 u2 u3 h12 h23 ih12 ih23 => exact ih23 (ih12 hZ)

theorem lem_TySub_bot_right {Θ : PCtx} {Z Y : Ty} (h : TySub Θ Z Y) (hY : Y = .bot) :
    Z = .bot := by
  induction h with
  | base α    => cases hY
  | bot       => rfl
  | arrow     => cases hY
  | trans u1 u2 u3 h12 h23 ih12 ih23 => exact ih12 (ih23 hY)

/-- Inversion for an application: either the function has an arrow type
(`NTApp`), or the function, argument and result are all `⊥` (`NTAppBot`). -/
theorem lem_inv_app
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (P1 P2 : Proc) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.app P1 P2) τ ē) :
    (∃ t, TypedN F D Θ Γ P1 (.arrow t ē τ) ē ∧ TypedN F D Θ Γ P2 t ē) ∨
    (τ = .bot ∧ TypedN F D Θ Γ P1 .bot ē ∧ TypedN F D Θ Γ P2 .bot ē) := by
  generalize h : (Proc.app P1 P2) = M at hM
  induction hM generalizing P1 P2 with
  | app Γ Q1 Q2 t τ' ē hQ1 hQ2 =>
      simp only [Proc.app.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨t, hQ1, hQ2⟩
  | appBot Γ Q1 Q2 ē hQ1 hQ2 =>
      simp only [Proc.app.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, hQ1, hQ2⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      rcases ihInner P1 P2 h with ⟨t, hP1, hP2⟩ | ⟨rfl, hP1, hP2⟩
      · have hPnT : pnTy t ⊆ Θ := by
          have hPn := (lem_pn_in_pctx F D hWFF hWFD Θ Γ P1 _ _ hP1).1
          simp only [pnTy] at hPn
          exact (Finset.subset_union_left.trans Finset.subset_union_left).trans hPn
        exact Or.inl ⟨t, TypedN.sub _ _ _ _ _ _ _ hP1
          (TySub.arrow t t τ1 τ2 ē1 ē2 (TySub.refl Θ t hPnT) hTySub hEffSub) hEffSub,
          TypedN.sub _ _ _ _ _ _ _ hP2 (TySub.refl Θ t hPnT) hEffSub⟩
      · obtain rfl := lem_TySub_bot_left hTySub rfl
        exact Or.inr ⟨rfl, TypedN.sub _ _ _ _ _ _ _ hP1 TySub.bot hEffSub,
          TypedN.sub _ _ _ _ _ _ _ hP2 TySub.bot hEffSub⟩
  | _ => simp at h

-- Canonical forms at ⊥: a well-typed *value* of type ⊥ is either a variable or
-- `⊥` itself. Every other value form (`const`/`send`/`recv`/`lam`/`fix`)
-- is introduced at a `base` or `arrow` type, and `TypedN.sub` cannot lower any
-- of those to `⊥` because only `⊥` subtypes into `⊥` (`lem_TySub_bot_right`).
-- A variable survives because `Γ` may bind it at type `⊥`.
theorem lem_val_bot_shape {F : List EffSig} {D : List ProcDef}
    {Θ : PCtx} {Γ : TyCtx} {v : Val} {τ : Ty} {ē : List Effect}
    (hV : TypedN F D Θ Γ (.val v) τ ē) (hτ : τ = .bot) :
    (∃ i, v = .var i) ∨ v = .bot := by
  generalize hP : (Proc.val v) = P at hV
  induction hV generalizing v with
  | bot Γ => exact Or.inr (by simpa using hP)
  | var Γ x τ' hLook hPn => exact Or.inl ⟨x, by simpa using hP⟩
  | const => exact absurd hτ (by simp)
  | send  => exact absurd hτ (by simp)
  | recv  => exact absurd hτ (by simp)
  | abs   => exact absurd hτ (by simp)
  | fix   => exact absurd hτ (by simp)
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ih =>
      exact ih (lem_TySub_bot_right hTySub hτ) hP
  | _ => exact absurd hP (by simp)

-- Convenience form with the type fixed to ⊥.
theorem lem_val_bot {F : List EffSig} {D : List ProcDef}
    {Θ : PCtx} {Γ : TyCtx} {v : Val} {ē : List Effect}
    (hV : TypedN F D Θ Γ (.val v) .bot ē) :
    (∃ i, v = .var i) ∨ v = .bot :=
  lem_val_bot_shape hV rfl

/-- `lem_inv_app` for a function value that is neither a variable nor `⊥`
(`const`/`send`/`recv`/`lam`/`fix`): such a value has no type `⊥`, so the
application is typed by `NTApp`. -/
theorem lem_inv_app_val
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (v : Val) (P2 : Proc) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.app (.val v) P2) τ ē)
    (hv : ¬ ((∃ i, v = .var i) ∨ v = .bot) := by simp) :
    ∃ t, TypedN F D Θ Γ (.val v) (.arrow t ē τ) ē ∧ TypedN F D Θ Γ P2 t ē := by
  rcases lem_inv_app F D hWFF hWFD Θ Γ _ _ τ ē hM with h | ⟨-, h1, -⟩
  · exact h
  · exact absurd (lem_val_bot h1) hv

theorem lem_inv_ite
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (P P1 P2 : Proc) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.ite P P1 P2) τ ē) :
    TypedN F D Θ Γ P (.base "Bool") ē ∧ TypedN F D Θ Γ P1 τ ē ∧ TypedN F D Θ Γ P2 τ ē := by
  generalize h : (Proc.ite P P1 P2) = M at hM
  induction hM generalizing P P1 P2 with
  | ite Γ Q Q1 Q2 τ ē hQ hQ1 hQ2 =>
      simp only [Proc.ite.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hQ, hQ1, hQ2⟩
  | sub Γ P' τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨hQ, hQ1, hQ2⟩ := ihInner P P1 P2 h
      exact ⟨TypedN.sub _ _ _ _ _ _ _ hQ (TySub.base "Bool") hEffSub,
             TypedN.sub _ _ _ _ _ _ _ hQ1 hTySub hEffSub,
             TypedN.sub _ _ _ _ _ _ _ hQ2 hTySub hEffSub⟩
  | _ => simp at h

theorem lem_inv_bot
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.val .bot) τ ē) :
    TySub Θ .bot τ := by
  generalize h : (Proc.val Val.bot) = M at hM
  induction hM with
  | bot => exact TySub.bot
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact TySub.trans _ _ _ (ihInner h) hTySub
  | _ => simp at h

-- Rather than decomposing the arrow shape at every `.sub` layer (which would force
-- reconciling `body`'s fixed internal context with the layer's outer type — a real
-- mismatch for `fix`, whose context embeds the result type via the self-binding),
-- we accumulate the *whole* TySub chain relating the original arrow shape to the
-- final observed type, and decompose it once (via lem_TySub_inv_arrow_left) at the
-- use site.
theorem lem_inv_lam
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (ty : Ty) (body : Proc) (τ : Ty) (ē_outer : List Effect)
    (hM : TypedN F D Θ Γ (.val (.lam ty body)) τ ē_outer) :
    ∃ ē τ', TySub Θ (.arrow ty ē τ') τ ∧ TypedN F D Θ (ty :: Γ) body τ' ē := by
  generalize h : (Proc.val (Val.lam ty body)) = M at hM
  induction hM with
  | abs Γ ty_abs τ'_abs ē_abs body_abs hBody_abs hPn_abs =>
      simp only [Proc.val.injEq, Val.lam.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ē_abs, τ'_abs, TySub.refl Θ _ hPn_abs, hBody_abs⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨ē, τ', hSub, hBody⟩ := ihInner h
      exact ⟨ē, τ', TySub.trans _ _ _ hSub hTySub, hBody⟩
  | _ => simp at h

-- The self-type annotation `tf` on a well-typed `fix` is forced to be the arrow
-- type `ty →^ē τ'` by [NTFix], so inversion also yields that equation.
theorem lem_inv_fix
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (tf ty : Ty) (body : Proc) (τ : Ty) (ē_outer : List Effect)
    (hM : TypedN F D Θ Γ (.val (.fix tf ty body)) τ ē_outer) :
    ∃ ē τ', tf = .arrow ty ē τ' ∧ TySub Θ (.arrow ty ē τ') τ ∧
      TypedN F D Θ (ty :: .arrow ty ē τ' :: Γ) body τ' ē := by
  generalize h : (Proc.val (Val.fix tf ty body)) = M at hM
  induction hM with
  | fix Γ ty_abs τ'_abs ē_abs body_abs hBody_abs hPn_abs =>
      simp only [Proc.val.injEq, Val.fix.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨ē_abs, τ'_abs, rfl, TySub.refl Θ _ hPn_abs, hBody_abs⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨ē, τ', hTf, hSub, hBody⟩ := ihInner h
      exact ⟨ē, τ', hTf, TySub.trans _ _ _ hSub hTySub, hBody⟩
  | _ => simp at h

theorem lem_inv_call
    (F : List EffSig) (D : List ProcDef) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (f : ProcName) (ps : List PName) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.call f ps) τ ē) :
    ∃ qs τ' ē' body, ⟨f, qs, τ', ē', body⟩ ∈ D ∧ ps.length = qs.length ∧ ps.Nodup ∧
      (∀ p, p ∈ ps → p ∈ Θ) ∧
      TySub Θ (substPNamesTy qs ps τ') τ ∧ EffRow.sub Θ (substPNamesEffRow qs ps ē') ē := by
  generalize h : (Proc.call f ps) = M at hM
  induction hM generalizing ps with
  | call Γ f' ps' qs τ' ē' body hDef hLen hNodup hIn =>
      simp only [Proc.call.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hWF := hWFD.2 _ hDef
      have hpsTheta : ps.toFinset ⊆ Θ := fun x hx => hIn x (List.mem_toFinset.mp hx)
      exact ⟨qs, τ', ē', body, hDef, hLen, hNodup, hIn,
        TySub.refl Θ _ ((lem_procsub_in_ty qs ps τ' hLen hWF.2.2.1).trans hpsTheta),
        ⟨List.Subset.refl _, (lem_procsub_in_effrow qs ps ē' hLen hWF.2.2.2).trans hpsTheta⟩⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨qs, τ', ē', body, hDef, hLen, hNodup, hIn, hSub, hESub⟩ := ihInner ps h
      exact ⟨qs, τ', ē', body, hDef, hLen, hNodup, hIn,
        TySub.trans _ _ _ hSub hTySub, ⟨hESub.1.trans hEffSub.1, hEffSub.2⟩⟩
  | _ => simp at h

theorem lem_inv_raise
    (F : List EffSig) (D : List ProcDef) (hWFF : WFEffSigs F)
    (Θ : PCtx) (Γ : TyCtx) (eff : Effect) (P : Proc) (τ : Ty) (ē_outer : List Effect)
    (hM : TypedN F D Θ Γ (.raise eff P) τ ē_outer) :
    ∃ sig : EffSig,
      sig ∈ F ∧
      sig.name = eff.name ∧
      sig.params.length = eff.params.length ∧
      eff.params.Nodup ∧
      eff.params.toFinset ⊆ Θ ∧
      eff ∈ ē_outer ∧
      TypedN F D Θ Γ P (substPNamesTy sig.params eff.params sig.argType) [] ∧
      TySub Θ (substPNamesTy sig.params eff.params sig.retType) τ := by
  generalize h : (Proc.raise eff P) = M at hM
  induction hM with
  | raise Γ sig eff0 P0 hSig hName hLen hNodup hPs hv ihv =>
      simp only [Proc.raise.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hWFsig := hWFF.2 sig hSig
      have hRetPn : pnTy (substPNamesTy sig.params eff.params sig.retType) ⊆ Θ :=
        (lem_procsub_in_ty sig.params eff.params sig.retType hLen.symm hWFsig.2.2).trans hPs
      exact ⟨sig, hSig, hName, hLen, hNodup, hPs, by simp, hv, TySub.refl Θ _ hRetPn⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffMem, hv, hT2Sub⟩ := ihInner h
      exact ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffSub.1 hEffMem, hv,
        TySub.trans _ _ _ hT2Sub hTySub⟩
  | _ => simp at h

theorem lem_inv_handle
    (F : List EffSig) (D : List ProcDef) (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (P : Proc) (h : Handler) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.handle P h) τ ē) :
    ∃ (τ0 : Ty) (ē0 : List Effect) (qs : List PName) (sig : EffSig),
      TySub Θ τ0 τ ∧ EffRow.sub Θ ē0 ē ∧
      sig ∈ F ∧ sig.name = h.eff.name ∧ sig.params = qs ∧
      h.eff.params.length = qs.length ∧ h.eff.params.Nodup ∧
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType ∧
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) ē0 τ0 ∧
      h.eff.params.toFinset ⊆ Θ ∧
      TypedN F D Θ (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ0 ē0 ∧
      TypedN F D Θ (h.retVarTy :: Γ) h.retBody τ0 ē0 ∧
      TypedN F D Θ Γ P h.retVarTy (h.eff :: ē0) := by
  generalize heq : (Proc.handle P h) = M at hM
  induction hM generalizing P h with
  | handle Γ qs' P' h' τ0 ē0 sig hSig hName hSigPs hLen hNodup hEffTy hContTy hSub
      hEffBody hRetBody hP =>
      simp only [Proc.handle.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hPn := lem_pn_in_pctx F D hWFF hWFD Θ _ _ _ _ hEffBody
      exact ⟨τ0, ē0, qs', sig, TySub.refl Θ τ0 hPn.1, ⟨List.Subset.refl _, hPn.2⟩,
        hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy, hSub, hEffBody, hRetBody, hP⟩
  | sub Γ P'' τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨τ0, ē0, qs', sig, hSub0, hESub0, hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy,
        hSub, hEffBody, hRetBody, hP⟩ := ihInner P h heq
      exact ⟨τ0, ē0, qs', sig, TySub.trans _ _ _ hSub0 hTySub,
        ⟨hESub0.1.trans hEffSub.1, hEffSub.2⟩,
        hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy, hSub, hEffBody, hRetBody, hP⟩
  | _ => simp at heq

theorem lem_inv_offer
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (p : PName) (branches : List (BrLabel × Proc)) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.offer p branches) τ ē) :
    p ∈ Θ ∧ branches ≠ [] ∧ ∀ l P, (l, P) ∈ branches → TypedN F D Θ Γ P τ ē := by
  generalize h : (Proc.offer p branches) = M at hM
  induction hM generalizing branches with
  | offer Γ p' branches' τ' ē' hp hNe hBrs =>
      simp only [Proc.offer.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp, hNe, hBrs⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨hp, hNe, hBrs⟩ := ihInner branches h
      exact ⟨hp, hNe, fun l P hmem => TypedN.sub _ _ _ _ _ _ _ (hBrs l P hmem) hTySub hEffSub⟩
  | _ => simp at h

-- ─── Weakening ────────────────────────────────────────────────────────────────

private theorem lem_shiftBrs_mem (c d : Nat) (l : BrLabel) (P : Proc)
    (brs : List (BrLabel × Proc)) :
    (l, P) ∈ shiftBrs c d brs ↔ ∃ P', (l, P') ∈ brs ∧ P = shiftProc c d P' := by
  induction brs with
  | nil => simp [shiftBrs]
  | cons hd rest ih =>
      obtain ⟨l', P'⟩ := hd
      simp only [shiftBrs, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨P'', hmem, rfl⟩)
        · exact ⟨P', Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨P'', Or.inr hmem, rfl⟩
      · rintro ⟨P'', (⟨rfl, rfl⟩ | hmem), rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨P'', hmem, rfl⟩

theorem lem_weakening_general
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (P : Proc) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ (Γ' ++ Γ) P τ ē) :
    TypedN F D Θ (Γ' ++ Δ ++ Γ) (shiftProc Γ'.length Δ.length P) τ ē := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | bot Γ'' => simp only [shiftProc, shiftVal]; exact TypedN.bot Θ (Γ' ++ Δ ++ Γ)
  | var Γ'' x t' hLookup hPn =>
      simp only [shiftProc, shiftVal]
      by_cases hLen : x < Γ'.length
      · simp only [hLen, ↓reduceIte]
        have hLookup' : (Γ' ++ Δ ++ Γ)[x]? = some t' := by
          rw [← hΓ] at hLookup
          rw [List.getElem?_append_left hLen] at hLookup
          rw [List.getElem?_append_left
            (show x < (Γ' ++ Δ).length from by simp [List.length_append]; omega)]
          rw [List.getElem?_append_left hLen]
          exact hLookup
        exact TypedN.var Θ (Γ' ++ Δ ++ Γ) x t' hLookup' hPn
      · simp only [hLen, ↓reduceIte]
        have hLookup' : (Γ' ++ Δ ++ Γ)[x + Δ.length]? = some t' := by
          rw [← hΓ] at hLookup
          simp only [List.getElem?_append, if_neg hLen] at hLookup
          simp only [List.getElem?_append, List.length_append,
            show ¬ x + Δ.length < Γ'.length + Δ.length from by omega, ↓reduceIte]
          rw [show x + Δ.length - (Γ'.length + Δ.length) = x - Γ'.length from by omega]
          exact hLookup
        exact TypedN.var Θ (Γ' ++ Δ ++ Γ) (x + Δ.length) t' hLookup' hPn
  | const Γ'' c => simp only [shiftProc, shiftVal]; exact TypedN.const Θ (Γ' ++ Δ ++ Γ) c
  | send Γ'' p τ' hp hPn =>
      simp only [shiftProc, shiftVal]; exact TypedN.send Θ (Γ' ++ Δ ++ Γ) p τ' hp hPn
  | recv Γ'' p τ' hp hPn =>
      simp only [shiftProc, shiftVal]; exact TypedN.recv Θ (Γ' ++ Δ ++ Γ) p τ' hp hPn
  | abs Γ'' τ1 τ2 ē' body hBody hPn ihBody =>
      simp only [shiftProc, shiftVal]
      exact TypedN.abs Θ (Γ' ++ Δ ++ Γ) τ1 τ2 ē' (shiftProc (Γ'.length + 1) Δ.length body)
        (ihBody (τ1 :: Γ') (by simp [hΓ])) hPn
  | app Γ'' P1 P2 τ1 τ2 ē' hP1 hP2 ihP1 ihP2 =>
      simp only [shiftProc]
      exact TypedN.app Θ (Γ' ++ Δ ++ Γ) (shiftProc Γ'.length Δ.length P1)
        (shiftProc Γ'.length Δ.length P2) τ1 τ2 ē' (ihP1 Γ' hΓ) (ihP2 Γ' hΓ)
  | appBot Γ'' P1 P2 ē' hP1 hP2 ihP1 ihP2 =>
      simp only [shiftProc]
      exact TypedN.appBot Θ (Γ' ++ Δ ++ Γ) (shiftProc Γ'.length Δ.length P1)
        (shiftProc Γ'.length Δ.length P2) ē' (ihP1 Γ' hΓ) (ihP2 Γ' hΓ)
  | ite Γ'' P0 P1 P2 τ' ē' hP0 hP1 hP2 ihP0 ihP1 ihP2 =>
      simp only [shiftProc]
      exact TypedN.ite Θ (Γ' ++ Δ ++ Γ) (shiftProc Γ'.length Δ.length P0)
        (shiftProc Γ'.length Δ.length P1) (shiftProc Γ'.length Δ.length P2) τ' ē'
        (ihP0 Γ' hΓ) (ihP1 Γ' hΓ) (ihP2 Γ' hΓ)
  | choose Γ'' p l P0 τ' ē' hp hP0 ihP0 =>
      simp only [shiftProc]
      exact TypedN.choose Θ (Γ' ++ Δ ++ Γ) p l (shiftProc Γ'.length Δ.length P0) τ' ē' hp
        (ihP0 Γ' hΓ)
  | offer Γ'' p branches τ' ē' hp hNe hBrs ihBrs =>
      simp only [shiftProc]
      refine TypedN.offer Θ (Γ' ++ Δ ++ Γ) p (shiftBrs Γ'.length Δ.length branches) τ' ē' hp ?_ ?_
      · cases branches with
        | nil => exact absurd rfl hNe
        | cons hd rest => simp [shiftBrs]
      · intro l P0 hmem
        obtain ⟨P0', hmem', rfl⟩ := (lem_shiftBrs_mem Γ'.length Δ.length l P0 branches).mp hmem
        exact ihBrs l P0' hmem' Γ' hΓ
  | mu Γ'' τk τ' ē' P hk hPn hB hP ihP =>
      simp only [shiftProc]
      exact TypedN.mu Θ (Γ' ++ Δ ++ Γ) τk τ' ē' (shiftProc (Γ'.length + 2) Δ.length P) hk hPn
        (hB.shift _ _)
        (ihP (τk :: .bot :: Γ') (by simp [hΓ]))
  | fix Γ'' τ1 τ2 ē' body hBody hPn ihBody =>
      simp only [shiftProc, shiftVal]
      exact TypedN.fix Θ (Γ' ++ Δ ++ Γ) τ1 τ2 ē' (shiftProc (Γ'.length + 2) Δ.length body)
        (ihBody (τ1 :: .arrow τ1 ē' τ2 :: Γ') (by simp [hΓ])) hPn
  | call Γ'' f ps qs τ' ē' body hDef hLen hNodup hIn =>
      simp only [shiftProc]
      exact TypedN.call Θ (Γ' ++ Δ ++ Γ) f ps qs τ' ē' body hDef hLen hNodup hIn
  | handle Γ'' qs P0 h τ' ē' sig hSig hName hSigPs hLen hNodup hEffTy hContTy hSub
      hEffBody hRetBody hP ihEffBody ihRetBody ihP =>
      simp only [shiftProc]
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at hEffTy hContTy hSub hEffBody hRetBody hP
        refine TypedN.handle Θ (Γ' ++ Δ ++ Γ) qs (shiftProc Γ'.length Δ.length P0)
          (shiftHandler Γ'.length Δ.length (.mk eff tx tk body_eff tr body_ret))
          τ' ē' sig hSig hName hSigPs hLen hNodup ?_ ?_ hSub ?_ ?_ (ihP Γ' hΓ)
        · simpa [shiftHandler] using hEffTy
        · simpa [shiftHandler] using hContTy
        · have := ihEffBody (tk :: tx :: Γ')
            (by simp [hΓ, Handler.contVarTy, Handler.effVarTy])
          simpa [shiftHandler] using this
        · have := ihRetBody (tr :: Γ') (by simp [hΓ, Handler.retVarTy])
          simpa [shiftHandler] using this
  | raise Γ'' sig eff P0 hSig hName hLen hNodup hPs hP0 ihP0 =>
      simp only [shiftProc]
      exact TypedN.raise Θ (Γ' ++ Δ ++ Γ) sig eff (shiftProc Γ'.length Δ.length P0)
        hSig hName hLen hNodup hPs (ihP0 Γ' hΓ)
  | sub Γ'' P0 τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact TypedN.sub Θ (Γ' ++ Δ ++ Γ) _ τ1 τ2 ē1 ē2 (ihInner Γ' hΓ) hTySub hEffSub

theorem lem_weakening_val
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ Γ (.val V) τ ē) :
    TypedN F D Θ (Γ' ++ Γ) (.val (shiftVal 0 Γ'.length V)) τ ē := by
  have hP := lem_weakening_general F D Θ Γ Γ' [] (.val V) τ ē (by simpa using h)
  simpa [shiftProc] using hP

-- Weakening for evaluation contexts: inserting a fresh prefix Δ in front of Γ
-- shifts ctx by Δ.length and leaves the hole/result types and effects alone
-- (Γ never appears in TypedEC's own conclusion type/effects, only implicitly
-- through the Proc premises it carries).
theorem lem_weakening_TypedEC
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ Δ : TyCtx) (ctx : EvalCtx) (τ1 τ2 : Ty) (ē1 ē2 : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx τ1 τ2 ē1 ē2) :
    TypedEC F D Θ (Δ ++ Γ) (ctx.map (shiftFrame 0 Δ.length)) τ1 τ2 ē1 ē2 := by
  induction hCtx with
  | empty τ ē hPnτ hPnē => exact TypedEC.empty τ ē hPnτ hPnē
  | appL rest P2 τ2' τ3 τresult ē ēresult hP2 hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.appL _ (shiftProc 0 Δ.length P2) τ2' τ3 τresult ē ēresult
        (lem_weakening_general F D Θ Γ Δ [] P2 τ2' ē (by simpa using hP2)) ihRest
  | appR rest v τ2' τ3 τresult ē ēresult hV hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.appR _ (shiftVal 0 Δ.length v) τ2' τ3 τresult ē ēresult
        (by simpa using lem_weakening_val F D Θ Γ Δ v (.arrow τ2' ē τ3) [] hV) ihRest
  | appLBot rest P2 τresult ē ēresult hP2 hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.appLBot _ (shiftProc 0 Δ.length P2) τresult ē ēresult
        (lem_weakening_general F D Θ Γ Δ [] P2 .bot ē (by simpa using hP2)) ihRest
  | appRBot rest v τresult ē ēresult hV hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.appRBot _ (shiftVal 0 Δ.length v) τresult ē ēresult
        (by simpa using lem_weakening_val F D Θ Γ Δ v .bot [] hV) ihRest
  | ite rest Pt Pe τ2' τresult ē ēresult hPt hPe hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.ite _ (shiftProc 0 Δ.length Pt) (shiftProc 0 Δ.length Pe) τ2' τresult ē ēresult
        (lem_weakening_general F D Θ Γ Δ [] Pt τ2' ē (by simpa using hPt))
        (lem_weakening_general F D Θ Γ Δ [] Pe τ2' ē (by simpa using hPe)) ihRest
  | handle rest h τ2' τresult ē ēresult qs sig hSig hName hSigPs hLen hNodup hEffTy hContTy
      hSub hPnRet hEffBody hRetBody hRestT ihRest =>
      simp only [List.map_cons, shiftFrame]
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at hEffTy hContTy hSub hEffBody hRetBody
        refine TypedEC.handle (rest.map (shiftFrame 0 Δ.length))
          (.mk eff tx tk (shiftProc 2 Δ.length body_eff) tr (shiftProc 1 Δ.length body_ret))
          τ2' τresult ē ēresult qs sig hSig hName hSigPs hLen hNodup hEffTy hContTy hSub
          (by simpa [Handler.retVarTy] using hPnRet) ?_ ?_ ihRest
        · simpa using lem_weakening_general F D Θ Γ Δ [tk, tx] body_eff τ2' ē (by simpa using hEffBody)
        · simpa using lem_weakening_general F D Θ Γ Δ [tr] body_ret τ2' ē (by simpa using hRetBody)
  | raise rest τresult ēresult sig eff hSig hName hLen hNodup hPs hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.raise _ τresult ēresult sig eff hSig hName hLen hNodup hPs ihRest
  | sub ctx' τ1' τ2'' τ1'' τ2''' ē1' ē2' ē1'' ē2'' hTySub1 hTySub2 hEffSub1 hEffSub2 hInner ihInner =>
      exact TypedEC.sub _ τ1' τ2'' τ1'' τ2''' ē1' ē2' ē1'' ē2'' hTySub1 hTySub2 hEffSub1 hEffSub2
        ihInner

-- If Θ ; Γ1 ++ τ2 :: Γ ⊢ P : τ | ē  and  Θ ; Γ ⊢ V : τ2 | ē2, then
-- Θ ; Γ1 ++ Γ ⊢ P[Γ1.length := V] : τ | ē.
--
-- Simpler than the Choreo analogue: since Θ never changes across TypedN, there is
-- no need for the Θ-resizing lemmas (lem_pctx_narrow_val/lem_pctx_extend) that
-- Choreo's version needs — we just normalize V to effect-free (lem_val_EffectFree)
-- and shift it into place (lem_weakening_val).
private theorem lem_substBrs_mem (i : Nat) (V : Val) (l : BrLabel) (P : Proc)
    (brs : List (BrLabel × Proc)) :
    (l, P) ∈ substBrs i V brs ↔ ∃ P', (l, P') ∈ brs ∧ P = substProc i V P' := by
  induction brs with
  | nil => simp [substBrs]
  | cons hd rest ih =>
      obtain ⟨l', P'⟩ := hd
      simp only [substBrs, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨P'', hmem, rfl⟩)
        · exact ⟨P', Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨P'', Or.inr hmem, rfl⟩
      · rintro ⟨P'', (⟨rfl, rfl⟩ | hmem), rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨P'', hmem, rfl⟩

theorem lem_varSub_proc_generalized
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ1 Γ : TyCtx) (P : Proc) (V : Val) (τ τ2 : Ty) (ē ē2 : List Effect)
    (hP : TypedN F D Θ (Γ1 ++ τ2 :: Γ) P τ ē)
    (hV : TypedN F D Θ Γ (.val V) τ2 ē2) :
    TypedN F D Θ (Γ1 ++ Γ) (substProc Γ1.length V P) τ ē := by
  generalize hΓ' : Γ1 ++ τ2 :: Γ = Γ' at hP
  induction hP generalizing Γ Γ1 with
  | bot Γ' => exact TypedN.bot Θ (Γ1 ++ Γ)
  | var Γ' x t hx hPn =>
      by_cases hVarSub : x = Γ1.length
      · subst hVarSub
        have ht : τ2 = t := by rw [← hΓ'] at hx; simpa using hx
        subst ht
        simp only [substProc, substVal]
        simpa using lem_weakening_val F D Θ Γ Γ1 V τ2 [] (lem_val_EffectFree F D Θ Γ V τ2 ē2 hV)
      · have hVarSub' : (x == Γ1.length) = false := by simp [hVarSub]
        simp only [substProc, substVal, hVarSub']
        by_cases hVar : x < Γ1.length
        · simp only [hVar, ↓reduceIte]
          refine TypedN.var (F := F) (D := D) Θ (Γ1 ++ Γ) x t ?_ hPn
          rw [← hΓ'] at hx
          rw [List.getElem?_append_left hVar] at hx
          rwa [List.getElem?_append_left hVar]
        · simp only [hVar, ↓reduceIte]
          refine TypedN.var (F := F) (D := D) Θ (Γ1 ++ Γ) (x - 1) t ?_ hPn
          rw [← hΓ'] at hx
          simp only [List.getElem?_append, hVar, ↓reduceIte] at hx
          obtain ⟨m, hm⟩ : ∃ m, x - Γ1.length = m + 1 := ⟨x - Γ1.length - 1, by omega⟩
          rw [hm, List.getElem?_cons_succ] at hx
          simp only [List.getElem?_append, show ¬x - 1 < Γ1.length from by omega, ↓reduceIte]
          rwa [show x - 1 - Γ1.length = m from by omega]
  | const Γ' c => exact TypedN.const Θ (Γ1 ++ Γ) c
  | send Γ' p τ' hp hPn => exact TypedN.send Θ (Γ1 ++ Γ) p τ' hp hPn
  | recv Γ' p τ' hp hPn => exact TypedN.recv Θ (Γ1 ++ Γ) p τ' hp hPn
  | abs Γ' τ1' τ2' ē' body hBody hPn ihBody =>
      simp only [substProc, substVal]
      exact TypedN.abs Θ (Γ1 ++ Γ) τ1' τ2' ē' (substProc (Γ1.length + 1) V body)
        (ihBody (τ1' :: Γ1) Γ hV (by simp [hΓ'])) hPn
  | app Γ' P1 P2 τ1' τ2' ē' hP1 hP2 ihP1 ihP2 =>
      simp only [substProc]
      exact TypedN.app Θ (Γ1 ++ Γ) (substProc Γ1.length V P1) (substProc Γ1.length V P2)
        τ1' τ2' ē' (ihP1 Γ1 Γ hV hΓ') (ihP2 Γ1 Γ hV hΓ')
  | appBot Γ' P1 P2 ē' hP1 hP2 ihP1 ihP2 =>
      simp only [substProc]
      exact TypedN.appBot Θ (Γ1 ++ Γ) (substProc Γ1.length V P1) (substProc Γ1.length V P2)
        ē' (ihP1 Γ1 Γ hV hΓ') (ihP2 Γ1 Γ hV hΓ')
  | ite Γ' P0 P1 P2 τ' ē' hP0 hP1 hP2 ihP0 ihP1 ihP2 =>
      simp only [substProc]
      exact TypedN.ite Θ (Γ1 ++ Γ) (substProc Γ1.length V P0) (substProc Γ1.length V P1)
        (substProc Γ1.length V P2) τ' ē' (ihP0 Γ1 Γ hV hΓ') (ihP1 Γ1 Γ hV hΓ') (ihP2 Γ1 Γ hV hΓ')
  | choose Γ' p l P0 τ' ē' hp hP0 ihP0 =>
      simp only [substProc]
      exact TypedN.choose Θ (Γ1 ++ Γ) p l (substProc Γ1.length V P0) τ' ē' hp
        (ihP0 Γ1 Γ hV hΓ')
  | offer Γ' p branches τ' ē' hp hNe hBrs ihBrs =>
      simp only [substProc]
      refine TypedN.offer Θ (Γ1 ++ Γ) p (substBrs Γ1.length V branches) τ' ē' hp ?_ ?_
      · cases branches with
        | nil => exact absurd rfl hNe
        | cons hd rest => simp [substBrs]
      · intro l P0 hmem
        obtain ⟨P0', hmem', rfl⟩ := (lem_substBrs_mem Γ1.length V l P0 branches).mp hmem
        exact ihBrs l P0' hmem' Γ1 Γ hV hΓ'
  | mu Γ' τk τ' ē' P hk hPn hB hP ihP =>
      simp only [substProc]
      exact TypedN.mu Θ (Γ1 ++ Γ) τk τ' ē' (substProc (Γ1.length + 2) V P) hk hPn
        (hB.subst _ _)
        (ihP (τk :: .bot :: Γ1) Γ hV (by simp [hΓ']))
  | fix Γ' τ1' τ2' ē' body hBody hPn ihBody =>
      simp only [substProc, substVal]
      exact TypedN.fix Θ (Γ1 ++ Γ) τ1' τ2' ē' (substProc (Γ1.length + 2) V body)
        (ihBody (τ1' :: .arrow τ1' ē' τ2' :: Γ1) Γ hV (by simp [hΓ'])) hPn
  | call Γ' f ps qs τ' ē' body hDef hLen hNodup hIn =>
      exact TypedN.call Θ (Γ1 ++ Γ) f ps qs τ' ē' body hDef hLen hNodup hIn
  | handle Γ' qs P0 h τ' ē' sig hSig hName hSigPs hLen hNodup hEffTy hContTy hSub
      hEffBody hRetBody hP0 ihEffBody ihRetBody ihP0 =>
      simp only [substProc]
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at hEffTy hContTy hSub hEffBody hRetBody hP0
        refine TypedN.handle Θ (Γ1 ++ Γ) qs (substProc Γ1.length V P0)
          (substHandler Γ1.length V (.mk eff tx tk body_eff tr body_ret))
          τ' ē' sig hSig hName hSigPs hLen hNodup ?_ ?_ hSub ?_ ?_ (ihP0 Γ1 Γ hV hΓ')
        · simpa [substHandler] using hEffTy
        · simpa [substHandler] using hContTy
        · have := ihEffBody (tk :: tx :: Γ1) Γ hV
            (by simp [hΓ', Handler.contVarTy, Handler.effVarTy])
          simpa [substHandler] using this
        · have := ihRetBody (tr :: Γ1) Γ hV (by simp [hΓ', Handler.retVarTy])
          simpa [substHandler] using this
  | raise Γ' sig eff P0 hSig hName hLen hNodup hPs hP0 ihP0 =>
      exact TypedN.raise Θ (Γ1 ++ Γ) sig eff (substProc Γ1.length V P0)
        hSig hName hLen hNodup hPs (ihP0 Γ1 Γ hV hΓ')
  | sub Γ' P0 τ1' τ2' ē1' ē2' hInner hTySub hEffSub ihInner =>
      exact TypedN.sub Θ (Γ1 ++ Γ) _ τ1' τ2' ē1' ē2' (ihInner Γ1 Γ hV hΓ') hTySub hEffSub

theorem lem_varSub_proc
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (P : Proc) (V : Val) (τ τ2 : Ty) (ē : List Effect)
    (hP : TypedN F D Θ (τ2 :: Γ) P τ ē)
    (hV : TypedN F D Θ Γ (.val V) τ2 []) :
    TypedN F D Θ Γ (substProc 0 V P) τ ē :=
  lem_varSub_proc_generalized F D Θ [] Γ P V τ τ2 ē [] hP hV

-- ─── Effects to contexts ──────────────────────────────────────────────────────
--
-- If Θ ; Γ ⊢ ctx.fill M : τ | ē, then ctx and M can be typed separately, with
-- ctx : τ' ∣ ē' → τ | ē and M : τ' | ē'.
theorem lem_effectsToContexts
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) :
    ∀ (τ : Ty) (ē : List Effect) (M : Proc),
      TypedN F D Θ Γ (ctx.fill M) τ ē →
      ∃ τ' ē', TypedEC F D Θ Γ ctx τ' τ ē' ē ∧ TypedN F D Θ Γ M τ' ē' := by
  induction ctx with
  | nil =>
      intro τ ē M hM
      simp only [EvalCtx.fill, List.foldl_nil] at hM
      have hPn := lem_pn_in_pctx F D hWFF hWFD Θ Γ M τ ē hM
      exact ⟨τ, ē, TypedEC.empty τ ē hPn.1 hPn.2, hM⟩
  | cons f rest ih =>
      intro τ ē M hM
      simp only [EvalCtx.fill, List.foldl_cons] at hM
      obtain ⟨τ_mid, ē_mid, hRest, hFillM⟩ := ih τ ē (f.fill M) hM
      cases f with
      | raise e =>
          simp only [Frame.fill] at hFillM
          obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffMem, hArg, hRetSub⟩ :=
            lem_inv_raise F D hWFF Θ Γ e M τ_mid ē_mid hFillM
          have hPnMid := lem_pn_in_pctx F D hWFF hWFD Θ Γ _ τ_mid ē_mid hFillM
          have hPnτ := lem_pn_in_pctx F D hWFF hWFD Θ Γ _ τ ē hM
          refine ⟨substPNamesTy sig.params e.params sig.argType, [],
            TypedEC.raise rest τ ē sig e hSig hName hLen hNodup hPs ?_, hArg⟩
          exact TypedEC.sub rest τ_mid τ _ τ ē_mid ē [e] ē hRetSub
            (TySub.refl Θ τ hPnτ.1) ⟨fun x hx => by
              simpa using (List.mem_singleton.mp (by simpa using hx)) ▸ hEffMem,
             hPnMid.2⟩
            ⟨List.Subset.refl _, hPnτ.2⟩ hRest
      | appL P2 =>
          simp only [Frame.fill] at hFillM
          rcases lem_inv_app F D hWFF hWFD Θ Γ M P2 τ_mid ē_mid hFillM with
            ⟨t, hM', hP2⟩ | ⟨rfl, hM', hP2⟩
          · exact ⟨.arrow t ē_mid τ_mid, ē_mid,
              TypedEC.appL rest P2 t τ_mid τ ē_mid ē hP2 hRest, hM'⟩
          · exact ⟨.bot, ē_mid, TypedEC.appLBot rest P2 τ ē_mid ē hP2 hRest, hM'⟩
      | appR v =>
          simp only [Frame.fill] at hFillM
          rcases lem_inv_app F D hWFF hWFD Θ Γ (.val v) M τ_mid ē_mid hFillM with
            ⟨t, hV, hM'⟩ | ⟨rfl, hV, hM'⟩
          · exact ⟨t, ē_mid,
              TypedEC.appR rest v t τ_mid τ ē_mid ē (lem_val_EffectFree F D Θ Γ v _ _ hV) hRest,
              hM'⟩
          · exact ⟨.bot, ē_mid,
              TypedEC.appRBot rest v τ ē_mid ē (lem_val_EffectFree F D Θ Γ v _ _ hV) hRest, hM'⟩
      | ite Pt Pe =>
          simp only [Frame.fill] at hFillM
          obtain ⟨hM', hPt, hPe⟩ := lem_inv_ite F D Θ Γ M Pt Pe τ_mid ē_mid hFillM
          exact ⟨.base "Bool", ē_mid, TypedEC.ite rest Pt Pe τ_mid τ ē_mid ē hPt hPe hRest, hM'⟩
      | handle h =>
          simp only [Frame.fill] at hFillM
          obtain ⟨τ0, ē0, qs, sig, hSub, hESub, hSig, hName, hSigPs, hLen, hNodup, hEffTy,
            hContTy, hSubΘ, hEffBody, hRetBody, hM'⟩ :=
            lem_inv_handle F D hWFF hWFD Θ Γ M h τ_mid ē_mid hFillM
          have hPnOrig := lem_pn_in_pctx F D hWFF hWFD Θ Γ _ τ ē hM
          have hRest' : TypedEC F D Θ Γ rest τ0 τ ē0 ē :=
            TypedEC.sub rest τ_mid τ τ0 τ ē_mid ē ē0 ē hSub (TySub.refl Θ τ hPnOrig.1)
              hESub ⟨List.Subset.refl _, hPnOrig.2⟩ hRest
          have hPnRet := (lem_pn_in_pctx F D hWFF hWFD Θ Γ M h.retVarTy (h.eff :: ē0) hM').1
          exact ⟨h.retVarTy, h.eff :: ē0, TypedEC.handle rest h τ0 τ ē0 ē qs sig
            hSig hName hSigPs hLen hNodup hEffTy hContTy hSubΘ hPnRet hEffBody hRetBody hRest',
            hM'⟩

-- ─── Context substitution ─────────────────────────────────────────────────────
--
-- The converse of lem_effectsToContexts: plugging a well-typed term of the
-- expected hole type/effects into a well-typed context gives a well-typed whole.
theorem lem_contextSub
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (τ1 τ2 : Ty) (ē1 ē2 : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx τ1 τ2 ē1 ē2) :
    ∀ M : Proc, TypedN F D Θ Γ M τ1 ē1 → TypedN F D Θ Γ (ctx.fill M) τ2 ē2 := by
  induction hCtx with
  | empty τ ē _ _ => intro M hM; simpa [EvalCtx.fill] using hM
  | appL rest P2 τ2' τ3 τresult ē ēresult hP2 hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      exact ihRest (.app M P2) (TypedN.app Θ Γ M P2 τ2' τ3 ē hM hP2)
  | appR rest v τ2' τ3 τresult ē ēresult hV hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      have hPnV := (lem_pn_in_pctx F D hWFF hWFD Θ Γ (.val v) _ _ hV).1
      have hPnM := (lem_pn_in_pctx F D hWFF hWFD Θ Γ M _ _ hM).2
      exact ihRest (.app (.val v) M) (TypedN.app Θ Γ (.val v) M τ2' τ3 ē
        (TypedN.sub Θ Γ (.val v) _ _ [] ē hV (TySub.refl Θ _ hPnV) ⟨List.nil_subset _, hPnM⟩) hM)
  | appLBot rest P2 τresult ē ēresult hP2 hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      exact ihRest (.app M P2) (TypedN.appBot Θ Γ M P2 ē hM hP2)
  | appRBot rest v τresult ē ēresult hV hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      have hPnM := (lem_pn_in_pctx F D hWFF hWFD Θ Γ M _ _ hM).2
      exact ihRest (.app (.val v) M) (TypedN.appBot Θ Γ (.val v) M ē
        (TypedN.sub Θ Γ (.val v) _ _ [] ē hV TySub.bot ⟨List.nil_subset _, hPnM⟩) hM)
  | ite rest Pt Pe τ2' τresult ē ēresult hPt hPe hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      exact ihRest (.ite M Pt Pe) (TypedN.ite Θ Γ M Pt Pe τ2' ē hM hPt hPe)
  | handle rest h τ2' τresult ē ēresult qs sig hSig hName hSigPs hLen hNodup hEffTy hContTy
      hSub _ hEffBody hRetBody hRestT ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      exact ihRest (.handle M h) (TypedN.handle Θ Γ qs M h τ2' ē sig hSig hName hSigPs hLen
        hNodup hEffTy hContTy hSub hEffBody hRetBody hM)
  | raise rest τresult ēresult sig eff hSig hName hLen hNodup hPs hRest ihRest =>
      intro M hM
      simp only [EvalCtx.fill, List.foldl_cons, Frame.fill]
      exact ihRest (.raise eff M) (TypedN.raise Θ Γ sig eff M hSig hName hLen hNodup hPs hM)
  | sub ctx' τ1' τ2' τ1'' τ2'' ē1' ē2' ē1'' ē2'' hTySub1 hTySub2 hEffSub1 hEffSub2 hInner ihInner =>
      intro M hM
      exact TypedN.sub Θ Γ (ctx'.fill M) τ2' τ2'' ē2' ē2''
        (ihInner M (TypedN.sub Θ Γ M τ1'' τ1' ē1'' ē1' hM hTySub1 hEffSub1)) hTySub2 hEffSub2

private theorem lem_substPNamesBrs_mem (qs ps : List PName) (l : BrLabel) (P : Proc)
    (brs : List (BrLabel × Proc)) :
    (l, P) ∈ substPNamesBrs qs ps brs ↔ ∃ P', (l, P') ∈ brs ∧ P = substPNamesProc qs ps P' := by
  induction brs with
  | nil => simp [substPNamesBrs]
  | cons hd rest ih =>
      obtain ⟨l', P'⟩ := hd
      simp only [substPNamesBrs, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨P'', hmem, rfl⟩)
        · exact ⟨P', Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨P'', Or.inr hmem, rfl⟩
      · rintro ⟨P'', (⟨rfl, rfl⟩ | hmem), rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨P'', hmem, rfl⟩

-- ─── Θ-monotonicity ────────────────────────────────────────────────────────
-- If typed under Θ and Θ ⊆ Θ', also typed under Θ' (Choreo analogue:
-- lem_pctx_extend). Needed to widen a procedure body's own declared-parameter
-- context (qs.toFinset) up to an arbitrary call-site's Θ.
theorem EffRow_sub_mono {Θ Θ' : PCtx} (hSub : Θ ⊆ Θ') {e1 e2 : List Effect}
    (h : EffRow.sub Θ e1 e2) : EffRow.sub Θ' e1 e2 :=
  ⟨h.1, h.2.trans hSub⟩

theorem TySub_mono {Θ Θ' : PCtx} (hSub : Θ ⊆ Θ') {t1 t2 : Ty} (h : TySub Θ t1 t2) :
    TySub Θ' t1 t2 := by
  induction h with
  | base α => exact TySub.base α
  | bot => exact TySub.bot
  | arrow t2 t1 t1' t2' e1 e2 hCont hCo hEffSub ihCont ihCo =>
      exact TySub.arrow _ _ _ _ _ _ ihCont ihCo (EffRow_sub_mono hSub hEffSub)
  | trans t1 t2 t3 h12 h23 ih12 ih23 => exact TySub.trans _ _ _ ih12 ih23

theorem lem_pctx_extend
    (F : List EffSig) (D : List ProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (P : Proc) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ Γ P τ ē) (hSub : Θ ⊆ Θ') :
    TypedN F D Θ' Γ P τ ē := by
  induction h generalizing Θ' with
  | bot Γ => exact TypedN.bot _ _
  | var Γ x t hLookup hPn => exact TypedN.var _ _ x t hLookup (hPn.trans hSub)
  | const Γ c => exact TypedN.const _ _ c
  | send Γ p τ hp hPn => exact TypedN.send _ _ p τ (hSub hp) (hPn.trans hSub)
  | recv Γ p τ hp hPn => exact TypedN.recv _ _ p τ (hSub hp) (hPn.trans hSub)
  | abs Γ τ τ' ē body hBody hPn ihBody =>
      exact TypedN.abs _ _ _ _ _ _ (ihBody Θ' hSub) (hPn.trans hSub)
  | app Γ P1 P2 τ τ' ē hP1 hP2 ih1 ih2 =>
      exact TypedN.app _ _ _ _ _ _ _ (ih1 Θ' hSub) (ih2 Θ' hSub)
  | appBot Γ P1 P2 ē hP1 hP2 ih1 ih2 =>
      exact TypedN.appBot _ _ _ _ _ (ih1 Θ' hSub) (ih2 Θ' hSub)
  | ite Γ P0 P1 P2 τ ē hP0 hP1 hP2 ih0 ih1 ih2 =>
      exact TypedN.ite _ _ _ _ _ _ _ (ih0 Θ' hSub) (ih1 Θ' hSub) (ih2 Θ' hSub)
  | choose Γ p l P0 τ ē hp hP0 ih => exact TypedN.choose _ _ p l _ _ _ (hSub hp) (ih Θ' hSub)
  | offer Γ p branches τ ē hp hNe hBrs ihBrs =>
      exact TypedN.offer _ _ p branches _ _ (hSub hp) hNe (fun l P0 hmem => ihBrs l P0 hmem Θ' hSub)
  | mu Γ τk τ ē P hk hPn hB hP ihP =>
      exact TypedN.mu _ _ _ _ _ _ hk (hPn.trans hSub) hB (ihP Θ' hSub)
  | fix Γ τ τ' ē body hBody hPn ihBody =>
      exact TypedN.fix _ _ _ _ _ _ (ihBody Θ' hSub) (hPn.trans hSub)
  | call Γ f ps qs τ ē body hDef hLen hNodup hInΘ =>
      exact TypedN.call _ _ f ps qs τ ē body hDef hLen hNodup (fun p hp => hSub (hInΘ p hp))
  | handle Γ qs P0 h τ ē sig hSig hName hSigPs hLen hNodup hEffTy hContTy hSubΘ hEffBody hRetBody
      hP0 ihEffBody ihRetBody ihP0 =>
      exact TypedN.handle _ _ qs P0 h τ ē sig hSig hName hSigPs hLen hNodup hEffTy hContTy
        (hSubΘ.trans hSub) (ihEffBody Θ' hSub) (ihRetBody Θ' hSub) (ihP0 Θ' hSub)
  | raise Γ sig eff v hSig hName hLen hNodup hPsΘ hv ihv =>
      exact TypedN.raise _ _ sig eff v hSig hName hLen hNodup (hPsΘ.trans hSub)
        (ihv Θ' hSub)
  | sub Γ P0 τ1 τ2 ē1 ē2 hInner hTySub hEffSub ih =>
      exact TypedN.sub _ _ _ _ _ _ _ (ih Θ' hSub) (TySub_mono hSub hTySub) (EffRow_sub_mono hSub hEffSub)

-- substPName qs ps maps qs into ps (given ps.length = qs.length).
private theorem substPName_mem_of_mem_qs (qs ps : List PName) (hLen : ps.length = qs.length)
    {q : PName} (hq : q ∈ qs) : substPName qs ps q ∈ ps := by
  unfold substPName
  have hi : qs.findIdx (· == q) < qs.length := List.findIdx_lt_length.mpr ⟨q, hq, by simp⟩
  have hi' : qs.findIdx (· == q) < ps.length := hLen ▸ hi
  rw [show ps.getD (qs.findIdx (· == q)) q = ps[qs.findIdx (· == q)]'hi' from by
    simp [List.getD, List.getElem?_eq_getElem hi']]
  exact List.getElem_mem hi'

-- substPName qs ps is injective on qs.toFinset (given qs.Nodup and ps.Nodup).
private theorem lem_substPName_injOn (qs ps : List PName)
    (hPsNodup : ps.Nodup) (hLen : ps.length = qs.length) :
    ∀ p ∈ qs, ∀ q ∈ qs, substPName qs ps p = substPName qs ps q → p = q := by
  intro p hp q hq heq
  simp only [substPName] at heq
  set ip := qs.findIdx (· == p)
  set iq := qs.findIdx (· == q)
  have hip : ip < qs.length := List.findIdx_lt_length.mpr ⟨p, hp, by simp⟩
  have hiq : iq < qs.length := List.findIdx_lt_length.mpr ⟨q, hq, by simp⟩
  have hip' : ip < ps.length := hLen ▸ hip
  have hiq' : iq < ps.length := hLen ▸ hiq
  rw [show ps.getD ip p = ps[ip]'hip' from by simp [List.getD, List.getElem?_eq_getElem hip']] at heq
  rw [show ps.getD iq q = ps[iq]'hiq' from by simp [List.getD, List.getElem?_eq_getElem hiq']] at heq
  have hIdx : ip = iq := by
    have h := (hPsNodup.get_inj_iff (i := ⟨ip, hip'⟩) (j := ⟨iq, hiq'⟩)).mp
      (by simp [List.get_eq_getElem]; exact heq)
    exact congrArg Fin.val h
  have hp_eq : qs[ip]'hip = p :=
    beq_iff_eq.mp (@List.findIdx_getElem _ (· == p) qs hip)
  have hq_eq : qs[iq]'hiq = q :=
    beq_iff_eq.mp (@List.findIdx_getElem _ (· == q) qs hiq)
  have hGetEq : qs[ip]'hip = qs[iq]'hiq := by simp only [hIdx]
  exact hp_eq.symm.trans (hGetEq.trans hq_eq)

-- ─── Process-name substitution preserves typing ───────────────────────────────
-- Mirrors Choreo's lem_procsub_in_choreo. Needed for ProcRed.pDef's
-- preservation case.
theorem lem_procsub_in_proc
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (P : Proc) (τ : Ty) (ē : List Effect)
    (qs ps : List PName) (hLen : ps.length = qs.length) (hPsNodup : ps.Nodup)
    (hΘ : Θ ⊆ qs.toFinset)
    (hP : TypedN F D Θ Γ P τ ē) :
    TypedN F D (Θ.image (substPName qs ps)) (Γ.map (substPNamesTy qs ps))
      (substPNamesProc qs ps P) (substPNamesTy qs ps τ) (substPNamesEffRow qs ps ē) := by
  induction hP with
  | bot Γ => simpa [substPNamesProc, substPNamesVal, substPNamesTy, substPNamesEffRow] using
      TypedN.bot (F := F) (D := D) _ _
  | var Γ x t hLookup hPn =>
      simp only [substPNamesProc, substPNamesVal]
      refine TypedN.var (F := F) (D := D) _ _ x (substPNamesTy qs ps t) ?_ ?_
      · simp [List.getElem?_map, hLookup]
      · rw [lem_pnTy_substPNames]; exact Finset.image_subset_image hPn
  | const Γ c =>
      simpa [substPNamesProc, substPNamesVal, substPNamesTy, substPNamesEffRow] using
        TypedN.const (F := F) (D := D) _ _ c
  | send Γ p τ hp hPn =>
      simp only [substPNamesProc, substPNamesVal, substPNamesTy, substPNamesEffRow]
      refine TypedN.send (F := F) (D := D) _ _ (substPName qs ps p) (substPNamesTy qs ps τ)
        (Finset.mem_image_of_mem _ hp) ?_
      rw [lem_pnTy_substPNames]; exact Finset.image_subset_image hPn
  | recv Γ p τ hp hPn =>
      simp only [substPNamesProc, substPNamesVal, substPNamesTy, substPNamesEffRow]
      refine TypedN.recv (F := F) (D := D) _ _ (substPName qs ps p) (substPNamesTy qs ps τ)
        (Finset.mem_image_of_mem _ hp) ?_
      rw [lem_pnTy_substPNames]; exact Finset.image_subset_image hPn
  | abs Γ τ τ' ē body hBody hPn ihBody =>
      simp only [substPNamesProc, substPNamesVal]
      refine TypedN.abs (F := F) (D := D) _ _ _ _ _ _ ihBody ?_
      rw [show Ty.arrow (substPNamesTy qs ps τ) (substPNamesEffRow qs ps ē)
            (substPNamesTy qs ps τ') = substPNamesTy qs ps (.arrow τ ē τ') from by
        simp [substPNamesTy]]
      rw [lem_pnTy_substPNames]; exact Finset.image_subset_image hPn
  | app Γ P1 P2 τ τ' ē hP1 hP2 ih1 ih2 =>
      simp only [substPNamesProc]
      simp only [substPNamesTy] at ih1
      exact TypedN.app (F := F) (D := D) _ _ _ _ _ _ _ ih1 ih2
  | appBot Γ P1 P2 ē hP1 hP2 ih1 ih2 =>
      simp only [substPNamesProc, substPNamesTy] at ih1 ih2 ⊢
      exact TypedN.appBot (F := F) (D := D) _ _ _ _ _ ih1 ih2
  | ite Γ P0 P1 P2 τ ē hP0 hP1 hP2 ih0 ih1 ih2 =>
      simp only [substPNamesProc]
      exact TypedN.ite (F := F) (D := D) _ _ _ _ _ _ _
        (by simpa [substPNamesTy] using ih0) ih1 ih2
  | choose Γ p l P0 τ ē hp hP0 ih =>
      simp only [substPNamesProc]
      exact TypedN.choose (F := F) (D := D) _ _ (substPName qs ps p) l _ _ _
        (Finset.mem_image_of_mem _ hp) ih
  | offer Γ p branches τ ē hp hNe hBrs ihBrs =>
      simp only [substPNamesProc]
      refine TypedN.offer (F := F) (D := D) _ _ (substPName qs ps p)
        (substPNamesBrs qs ps branches) _ _ (Finset.mem_image_of_mem _ hp) ?_ ?_
      · cases branches with
        | nil => exact absurd rfl hNe
        | cons hd rest => simp [substPNamesBrs]
      · intro l P0 hmem
        obtain ⟨P0', hmem', rfl⟩ := (lem_substPNamesBrs_mem qs ps l P0 branches).mp hmem
        exact ihBrs l P0' hmem'
  | mu Γ τk τ ē P hk hPn hB hP ihP =>
      simp only [substPNamesProc]
      refine TypedN.mu (F := F) (D := D) _ _ _ _ _ _ ?_ ?_ (hB.substPNames _ _) ihP
      · rw [hk]; simp [substPNamesTy]
      · rw [lem_pnTy_substPNames]; exact Finset.image_subset_image hPn
  | fix Γ τ τ' ē body hBody hPn ihBody =>
      simp only [substPNamesProc, substPNamesVal]
      refine TypedN.fix (F := F) (D := D) _ _ _ _ _ _ ihBody ?_
      rw [show Ty.arrow (substPNamesTy qs ps τ) (substPNamesEffRow qs ps ē)
            (substPNamesTy qs ps τ') = substPNamesTy qs ps (.arrow τ ē τ') from by
        simp [substPNamesTy]]
      rw [lem_pnTy_substPNames]; exact Finset.image_subset_image hPn
  | call Γ f ps' qs' τ' ē' body hDef hLen' hNodup' hInΘ =>
      simp only [substPNamesProc]
      have hWF := hWFD.2 _ hDef
      have hpnTy' : pnTy τ' ⊆ qs'.toFinset := hWF.2.2.1
      have hpnEff' : pnEffRow ē' ⊆ qs'.toFinset := hWF.2.2.2
      have hSubQs : ∀ p ∈ ps', p ∈ qs.toFinset := fun p hp => hΘ (hInΘ p hp)
      have hNodupMap : (ps'.map (substPName qs ps)).Nodup := by
        rw [List.nodup_map_iff_inj_on hNodup']
        intro x hx y hy heq
        exact lem_substPName_injOn qs ps hPsNodup hLen x (List.mem_toFinset.mp (hSubQs x hx))
          y (List.mem_toFinset.mp (hSubQs y hy)) heq
      have hLenMap : (ps'.map (substPName qs ps)).length = qs'.length := by
        simp [hLen']
      have hInMap : ∀ p, p ∈ ps'.map (substPName qs ps) → p ∈ Θ.image (substPName qs ps) := by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        exact Finset.mem_image_of_mem _ (hInΘ p' hp')
      have hCall := TypedN.call (F := F) (D := D) (Θ.image (substPName qs ps))
        (Γ.map (substPNamesTy qs ps)) f (ps'.map (substPName qs ps)) qs' τ' ē' body hDef
        hLenMap hNodupMap hInMap
      rw [lem_substPNamesTy_comm qs ps qs' ps' hLen' τ' hpnTy',
          lem_substPNamesEffRow_comm qs ps qs' ps' hLen' ē' hpnEff']
      exact hCall
  | handle Γ qs' P0 h τ ē sig hSig hName hSigPs hLen' hNodup' hEffTy hContTy hSubΘ hEffBody
      hRetBody hP0 ihEffBody ihRetBody ihP0 =>
      obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
      obtain ⟨eff, tx, tk, body_eff, tr, body_ret⟩ := h
      simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.effBody,
                 Handler.retVarTy, Handler.retBody] at *
      have hSubQs' : ∀ p ∈ eff.params, p ∈ qs.toFinset :=
        fun p hp => hΘ (hSubΘ (List.mem_toFinset.mpr hp))
      have hNodup'' : (eff.params.map (substPName qs ps)).Nodup := by
        rw [List.nodup_map_iff_inj_on hNodup']
        intro x hx y hy heq
        exact lem_substPName_injOn qs ps hPsNodup hLen x (List.mem_toFinset.mp (hSubQs' x hx))
          y (List.mem_toFinset.mp (hSubQs' y hy)) heq
      have hmap : (eff.params.map (substPName qs ps)).toFinset =
          eff.params.toFinset.image (substPName qs ps) := by
        ext x; simp [List.mem_toFinset, Finset.mem_image, List.mem_map]
      have hEffTy' : substPNamesTy qs ps tx =
          substPNamesTy qs' (eff.params.map (substPName qs ps)) sig.argType := by
        rw [hEffTy]
        exact lem_substPNamesTy_comm qs ps qs' eff.params hLen' sig.argType (hSigPs ▸ hArgPn)
      have hContTy' : substPNamesTy qs ps tk =
          .arrow (substPNamesTy qs' (eff.params.map (substPName qs ps)) sig.retType)
            (substPNamesEffRow qs ps ē) (substPNamesTy qs ps τ) := by
        rw [hContTy]
        simp only [substPNamesTy]
        rw [lem_substPNamesTy_comm qs ps qs' eff.params hLen' sig.retType (hSigPs ▸ hRetPn)]
      have hSubΘ' : (eff.params.map (substPName qs ps)).toFinset ⊆ Θ.image (substPName qs ps) := by
        rw [hmap]; exact Finset.image_subset_image hSubΘ
      exact TypedN.handle (F := F) (D := D) _ _ qs' (substPNamesProc qs ps P0)
        (Handler.mk (substPNamesEffect qs ps eff) (substPNamesTy qs ps tx)
          (substPNamesTy qs ps tk) (substPNamesProc qs ps body_eff) (substPNamesTy qs ps tr)
          (substPNamesProc qs ps body_ret))
        (substPNamesTy qs ps τ) (substPNamesEffRow qs ps ē) sig
        hSig
        (by simp [substPNamesEffect, Handler.eff, hName])
        hSigPs
        (by simp [Handler.eff, substPNamesEffect, List.length_map, hLen'])
        (by simpa only [Handler.eff, substPNamesEffect] using hNodup'')
        (by simpa only [Handler.effVarTy] using hEffTy')
        (by simpa only [Handler.contVarTy] using hContTy')
        (by simpa only [Handler.eff, substPNamesEffect] using hSubΘ')
        (by simpa only [Handler.contVarTy, Handler.effVarTy, Handler.effBody] using ihEffBody)
        (by simpa only [Handler.retVarTy, Handler.retBody] using ihRetBody)
        (by simpa only [Handler.retVarTy] using ihP0)
  | raise Γ sig eff v hSig hName hLen' hNodup' hPsΘ hv ihv =>
      obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
      have hSubQs : ∀ p ∈ eff.params, p ∈ qs.toFinset :=
        fun p hp => hΘ (hPsΘ (List.mem_toFinset.mpr hp))
      have hNodup'' : (eff.params.map (substPName qs ps)).Nodup := by
        rw [List.nodup_map_iff_inj_on hNodup']
        intro x hx y hy heq
        exact lem_substPName_injOn qs ps hPsNodup hLen x (List.mem_toFinset.mp (hSubQs x hx))
          y (List.mem_toFinset.mp (hSubQs y hy)) heq
      have hPsΘ' : (eff.params.map (substPName qs ps)).toFinset ⊆ Θ.image (substPName qs ps) := by
        intro x hx
        simp only [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨p', hp'mem, rfl⟩ := hx
        exact Finset.mem_image_of_mem _ (hPsΘ (List.mem_toFinset.mpr hp'mem))
      have hT1' : substPNamesTy qs ps (substPNamesTy sig.params eff.params sig.argType) =
          substPNamesTy sig.params (eff.params.map (substPName qs ps)) sig.argType :=
        lem_substPNamesTy_comm qs ps sig.params eff.params hLen'.symm sig.argType hArgPn
      have hT2' : substPNamesTy qs ps (substPNamesTy sig.params eff.params sig.retType) =
          substPNamesTy sig.params (eff.params.map (substPName qs ps)) sig.retType :=
        lem_substPNamesTy_comm qs ps sig.params eff.params hLen'.symm sig.retType hRetPn
      have hv' := ihv
      simp only [substPNamesEffRow, List.map_nil, hT1'] at hv'
      simp only [substPNamesProc, substPNamesEffRow, List.map_cons, List.map_nil, hT2']
      exact TypedN.raise (F := F) (D := D) _ _ sig (substPNamesEffect qs ps eff)
        (substPNamesProc qs ps v) hSig
        (by simp [substPNamesEffect, hName])
        (by simp [substPNamesEffect, hLen'])
        (by simpa [substPNamesEffect] using hNodup'')
        (by simpa [substPNamesEffect] using hPsΘ')
        (by simpa [substPNamesEffect] using hv')
  | sub Γ P0 τ1 τ2 ē1 ē2 hInner hTySub hEffSub ih =>
      exact TypedN.sub (F := F) (D := D) _ _ _ _ _ _ _ ih
        (lem_TySub_substPNames qs ps hTySub) (lem_EffRow_sub_substPNames qs ps hEffSub)

-- ─── Small-step preservation (silent steps only) ──────────────────────────────
--
-- Restricted to PLabel.silent: recvL is not preservation-safe standalone (the
-- received constant is unconstrained by typing — real type-correctness for recv
-- only exists once paired with a matching send at the NetStep level), and
-- sendL/selectL/offerL are properly about matching two processes across a
-- network, not a single-process fact. See project discussion.
/-- The typing facts the (p-handle) contractum is assembled from: the effect
clause with `x := v` substituted, at the handler's own result indices `τ0 | ē0`
(below the redex's), and the continuation `λ. handle ℰ[#0] with h`, at exactly
the handler's continuation type. -/
theorem lem_pHandle_typed
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (h : Handler) (v : Val) (sig : EffSig)
    (τ : Ty) (ē : List Effect)
    (hP : TypedN F D Θ Γ (.handle (ctx.fill (.raise h.eff (.val v))) h) τ ē)
    (hNotBound : h.eff ∉ ctx.boundHandlers) (hSigF : sig ∈ F) (hSigName : sig.name = h.eff.name) :
    ∃ τ0 ē0, TySub Θ τ0 τ ∧ EffRow.sub Θ ē0 ē ∧
      TypedN F D Θ (h.contVarTy :: Γ) (substProc 1 v h.effBody) τ0 ē0 ∧
      TypedN F D Θ Γ (.val (.lam (substPNamesTy sig.params h.eff.params sig.retType)
          ((shiftEvalCtx 0 1 ctx).fill (.val (.var 0)) |>.handle (shiftHandler 0 1 h))))
        h.contVarTy [] := by
  obtain ⟨τ0, ē0, qs, sig', hSub, hESub, hSig', hName', hSigPs, hLen, hNodup, hEffTy, hContTy,
    hSubΘ, hEffBody, hRetBody, hM0⟩ :=
    lem_inv_handle F D hWFF hWFD Θ Γ
      (ctx.fill (.raise h.eff (.val v))) h τ ē hP
  -- sig (from the reduction) and sig' (from the typing derivation) are both
  -- the signature of h.eff in F, hence equal by uniqueness of effect names.
  have hSigEq : sig' = sig :=
    List.inj_on_of_nodup_map hWFF.1 hSig' hSigF (hName'.trans hSigName.symm)
  rw [hSigEq] at hEffTy hContTy hSigPs
  have hLen' : h.eff.params.length = sig.params.length := by rw [hSigPs]; exact hLen
  rw [← hSigPs] at hEffTy hContTy
  -- Decompose the redex `raise h.eff v` sitting in the hole of ctx.
  obtain ⟨τ1, ē1, hCtxTy, hHole⟩ :=
    lem_effectsToContexts F D hWFF hWFD Θ Γ ctx h.retVarTy (h.eff :: ē0)
      (.raise h.eff (.val v)) hM0
  obtain ⟨sig_r, hSigR, hNameR, hLenR, hNodupR, hPsΘ, hEffMem, hV, hT2Sub⟩ :=
    lem_inv_raise F D hWFF Θ Γ h.eff (.val v) τ1 ē1 hHole
  have hSigREq : sig_r = sig :=
    List.inj_on_of_nodup_map hWFF.1 hSigR hSigF (hNameR.trans hSigName.symm)
  rw [hSigREq] at hV hT2Sub
  -- v : h.effVarTy | ē1  (the raise rule already types v at exactly that type)
  have hV_eff : TypedN F D Θ Γ (.val v) h.effVarTy ē1 := by
    have hPnV := (lem_pn_in_pctx F D hWFF hWFD Θ Γ _ _ _ hV).1
    have hPnē1 := (lem_pn_in_pctx F D hWFF hWFD Θ Γ _ τ1 ē1 hHole).2
    rw [hEffTy]
    exact TypedN.sub Θ Γ (.val v) _ _ [] ē1 hV (TySub.refl Θ _ hPnV)
      ⟨List.nil_subset _, hPnē1⟩
  -- Substitute v for x (idx 1) in h.effBody, leaving h.contVarTy :: Γ.
  have hStep1 := lem_varSub_proc_generalized F D Θ [h.contVarTy] Γ h.effBody v τ0 h.effVarTy
    ē0 ē1 hEffBody hV_eff
  -- Build the continuation `cont` and type it at exactly h.contVarTy.
  set contParamTy := substPNamesTy sig.params h.eff.params sig.retType with hContParamTy
  have hPnCont : pnTy h.contVarTy ⊆ Θ := by
    have hWFsig := hWFF.2 sig hSigF
    have hPnRet1 : pnTy contParamTy ⊆ Θ :=
      (lem_procsub_in_ty sig.params h.eff.params sig.retType hLen' hWFsig.2.2).trans hSubΘ
    have hPnτ0ē0 := lem_pn_in_pctx F D hWFF hWFD Θ (h.retVarTy :: Γ) h.retBody τ0 ē0 hRetBody
    rw [hContTy]; simp only [pnTy]
    exact Finset.union_subset (Finset.union_subset hPnRet1 hPnτ0ē0.1) hPnτ0ē0.2
  have hVar0 : TypedN F D Θ (contParamTy :: Γ) (.val (.var 0)) contParamTy [] :=
    TypedN.var Θ (contParamTy :: Γ) 0 contParamTy rfl
      ((lem_procsub_in_ty sig.params h.eff.params sig.retType hLen'
        (hWFF.2 sig hSigF).2.2).trans hSubΘ)
  have hVar0' : TypedN F D Θ (contParamTy :: Γ) (.val (.var 0)) τ1 ē1 :=
    TypedN.sub Θ (contParamTy :: Γ) (.val (.var 0)) contParamTy τ1 [] ē1 hVar0 hT2Sub
      ⟨List.nil_subset _, (lem_pn_in_pctx F D hWFF hWFD Θ Γ _ τ1 ē1 hHole).2⟩
  have hCtxTy' := lem_weakening_TypedEC F D Θ Γ [contParamTy] ctx τ1 h.retVarTy ē1
    (h.eff :: ē0) hCtxTy
  have hHole' : TypedN F D Θ (contParamTy :: Γ)
      (((shiftEvalCtx 0 1 ctx)).fill (.val (.var 0))) h.retVarTy (h.eff :: ē0) :=
    lem_contextSub F D hWFF hWFD Θ (contParamTy :: Γ) (shiftEvalCtx 0 1 ctx) τ1 h.retVarTy
      ē1 (h.eff :: ē0) (by simpa using hCtxTy') (.val (.var 0)) hVar0'
  have hBodyCont : TypedN F D Θ (contParamTy :: Γ)
      ((shiftEvalCtx 0 1 ctx).fill (.val (.var 0)) |>.handle (shiftHandler 0 1 h)) τ0 ē0 := by
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
        Handler.effBody, Handler.retBody] at hEffTy hContTy hSubΘ hEffBody hRetBody hHole'
      refine TypedN.handle Θ (contParamTy :: Γ) sig.params
        ((shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
        (.mk eff tx tk (shiftProc 2 1 body_eff) tr (shiftProc 1 1 body_ret)) τ0 ē0 sig
        hSigF hSigName rfl hLen' hNodup hEffTy hContTy hSubΘ ?_ ?_ hHole'
      · simpa using lem_weakening_general F D Θ Γ [contParamTy] [tk, tx] body_eff τ0 ē0
          (by simpa using hEffBody)
      · simpa using lem_weakening_general F D Θ Γ [contParamTy] [tr] body_ret τ0 ē0
          (by simpa using hRetBody)
  have hCont : TypedN F D Θ Γ (.val (.lam contParamTy
      ((shiftEvalCtx 0 1 ctx).fill (.val (.var 0)) |>.handle (shiftHandler 0 1 h))))
      h.contVarTy [] := by
    rw [hContTy] at hPnCont ⊢
    exact TypedN.abs Θ Γ contParamTy τ0 ē0 _ hBodyCont hPnCont
  exact ⟨τ0, ē0, hSub, hESub, by simpa using hStep1, hCont⟩

/-- Subject reduction for `.silent` `ProcRed`: a well-typed single process
that takes a pure (silent) reduction step keeps the same type and effect row. -/
theorem procRed_preservation
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (P P' : Proc) (τ : Ty) (ē : List Effect)
    (hP : TypedN F D Θ Γ P τ ē)
    (hRed : ProcRed F D P .silent P') :
    TypedN F D Θ Γ P' τ ē := by
  cases hRed with
  | pApp ty body v =>
      obtain ⟨t, hLam, hV⟩ := lem_inv_app_val F D hWFF hWFD Θ Γ (.lam ty body) (.val v) τ ē hP
      obtain ⟨ē0, τ0, hArrowSub, hBody⟩ := lem_inv_lam F D Θ Γ ty body (.arrow t ē τ) ē hLam
      obtain ⟨t2, e2, t2', hEqArrow, hDomSub, hCoSub, hEffSub⟩ :=
        lem_TySub_inv_arrow_left hArrowSub
      simp only [Ty.arrow.injEq] at hEqArrow
      obtain ⟨rfl, rfl, rfl⟩ := hEqArrow
      have hV_ty : TypedN F D Θ Γ (.val v) ty ē :=
        TypedN.sub Θ Γ (.val v) t ty ē ē hV hDomSub
          ⟨List.Subset.refl _, (lem_pn_in_pctx F D hWFF hWFD Θ Γ _ _ _ hP).2⟩
      have hV_free : TypedN F D Θ Γ (.val v) ty [] := lem_val_EffectFree F D Θ Γ v ty ē hV_ty
      have hSubst := lem_varSub_proc F D Θ Γ body v τ0 ty ē0 hBody hV_free
      exact TypedN.sub Θ Γ (substProc 0 v body) τ0 τ ē0 ē hSubst hCoSub hEffSub
  | pIfTrue _ =>
      rename_i pElse
      exact (lem_inv_ite F D Θ Γ (.val (.const (.bool true))) P' pElse τ ē hP).2.1
  | pIfFalse _ =>
      rename_i pThen
      exact (lem_inv_ite F D Θ Γ (.val (.const (.bool false))) pThen P' τ ē hP).2.2
  | muBot t =>
      have hGen : ∀ {Γ' : TyCtx} {M : Proc} {τ' : Ty} {ē' : List Effect},
          TypedN F D Θ Γ' M τ' ē' → M = .mu t (.val .bot) → TypedN F D Θ Γ' (.val .bot) τ' ē' := by
        intro Γ' M τ' ē' hM
        induction hM with
        | mu Γ₀ _ τ₀ ē₀ _ _ _ _ hB _ =>
            intro hEq; cases hEq
            have hPn := (lem_pn_in_pctx F D hWFF hWFD _ _ _ _ _ hB).2
            exact TypedN.sub Θ Γ₀ (.val .bot) .bot τ₀ [] ē₀ (TypedN.bot Θ Γ₀)
              (lem_inv_bot F D _ _ τ₀ ē₀ hB) ⟨List.nil_subset _, hPn⟩
        | sub _ _ _ _ _ _ _ hS hE ih =>
            intro hEq; exact TypedN.sub _ _ _ _ _ _ _ (ih hEq) hS hE
        | _ => intro hEq; cases hEq
      exact hGen hP rfl
  | pBot =>
      rcases lem_inv_app F D hWFF hWFD Θ Γ (.val .bot) (.val .bot) τ ē hP with
        ⟨t, hFun, -⟩ | ⟨rfl, -, -⟩
      · cases lem_TySub_bot_left (lem_inv_bot F D Θ Γ _ ē hFun) rfl
      · have hPnEff := (lem_pn_in_pctx F D hWFF hWFD Θ Γ _ _ _ hP).2
        exact TypedN.sub Θ Γ (.val .bot) .bot .bot [] ē (TypedN.bot Θ Γ) TySub.bot
          ⟨List.nil_subset _, hPnEff⟩
  | pFix tf ty body v =>
      obtain ⟨t, hFix, hV⟩ :=
        lem_inv_app_val F D hWFF hWFD Θ Γ (.fix tf ty body) (.val v) τ ē hP
      obtain ⟨ē0, τ0, rfl, hArrowSub, hBody⟩ :=
        lem_inv_fix F D Θ Γ tf ty body (.arrow t ē τ) ē hFix
      obtain ⟨t2, e2, t2', hEqArrow, hDomSub, hCoSub, hEffSub⟩ :=
        lem_TySub_inv_arrow_left hArrowSub
      simp only [Ty.arrow.injEq] at hEqArrow
      obtain ⟨rfl, rfl, rfl⟩ := hEqArrow
      have hPnSelf := (lem_TySub_pn_both Θ hArrowSub).1
      have hSelfFix : TypedN F D Θ Γ (.val (.fix (.arrow ty ē0 τ0) ty body)) (.arrow ty ē0 τ0) [] :=
        TypedN.fix Θ Γ ty τ0 ē0 body hBody hPnSelf
      have hStep1 := lem_varSub_proc_generalized F D Θ [ty] Γ body (.fix (.arrow ty ē0 τ0) ty body)
        τ0 (.arrow ty ē0 τ0) ē0 [] hBody hSelfFix
      have hV_ty : TypedN F D Θ Γ (.val v) ty ē :=
        TypedN.sub Θ Γ (.val v) t ty ē ē hV hDomSub
          ⟨List.Subset.refl _, (lem_pn_in_pctx F D hWFF hWFD Θ Γ _ _ _ hP).2⟩
      have hV_free : TypedN F D Θ Γ (.val v) ty [] := lem_val_EffectFree F D Θ Γ v ty ē hV_ty
      have hStep2 :=
        lem_varSub_proc F D Θ Γ (substProc 1 (.fix (.arrow ty ē0 τ0) ty body) body) v τ0 ty ē0
          hStep1 hV_free
      exact TypedN.sub Θ Γ (substProc 0 v (substProc 1 (.fix (.arrow ty ē0 τ0) ty body) body))
        τ0 τ ē0 ē hStep2 hCoSub hEffSub
  | pDef f ps qs ty' ē' body hDef hLen =>
      obtain ⟨qs'', τ'', ē'', body'', hDef'', hLen'', hNodup'', hInΘ'', hSub, hESub⟩ :=
        lem_inv_call F D hWFD Θ Γ f ps τ ē hP
      have hEqRec : (⟨f, qs, ty', ē', body⟩ : ProcDef) = ⟨f, qs'', τ'', ē'', body''⟩ :=
        List.inj_on_of_nodup_map hWFD.1 hDef hDef'' rfl
      simp only [ProcDef.mk.injEq] at hEqRec
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hEqRec
      have hWF := hWFD.2 _ hDef
      have hWFbody : TypedN F D qs.toFinset [] body ty' ē' := hWF.2.1
      have hQsNodup : qs.Nodup := hWF.1
      have h1 := lem_procsub_in_proc F D hWFF hWFD qs.toFinset [] body ty' ē' qs ps hLen
        hNodup'' (Finset.Subset.refl _) hWFbody
      simp only [List.map_nil] at h1
      have hSubQsPs : qs.toFinset.image (substPName qs ps) ⊆ ps.toFinset := by
        intro x hx
        simp only [Finset.mem_image, List.mem_toFinset] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        exact List.mem_toFinset.mpr (substPName_mem_of_mem_qs qs ps hLen hq)
      have hPsSubΘ : ps.toFinset ⊆ Θ := fun x hx => hInΘ'' x (List.mem_toFinset.mp hx)
      have h2 := lem_pctx_extend F D _ Θ [] _ _ _ h1 (hSubQsPs.trans hPsSubΘ)
      have hShiftFree := lem_typed_shiftfree_proc h2 0 Γ.length (by simp)
      have h3 := lem_weakening_general F D Θ [] Γ [] (substPNamesProc qs ps body)
        (substPNamesTy qs ps ty') (substPNamesEffRow qs ps ē') h2
      simp only [List.nil_append, List.append_nil, List.length_nil] at h3
      rw [hShiftFree] at h3
      exact TypedN.sub (F := F) (D := D) _ _ _ _ _ _ _ h3 hSub hESub
  | pHandle ctx h v sig hNotBound hSigF hSigName =>
      obtain ⟨τ0, ē0, hSub, hESub, hStep1, hCont⟩ :=
        lem_pHandle_typed F D hWFF hWFD Θ Γ ctx h v sig τ ē hP hNotBound hSigF hSigName
      have hStep2 := lem_varSub_proc F D Θ Γ (substProc 1 v h.effBody) _ τ0 h.contVarTy ē0
        hStep1 hCont
      exact TypedN.sub Θ Γ _ τ0 τ ē0 ē hStep2 hSub hESub
  | pReturn h v =>
      obtain ⟨τ0, ē0, qs, sig, hSub, hESub, hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy,
        hSubΘ, hEffBody, hRetBody, hV0⟩ := lem_inv_handle F D hWFF hWFD Θ Γ (.val v) h τ ē hP
      have hV_free : TypedN F D Θ Γ (.val v) h.retVarTy [] :=
        lem_val_EffectFree F D Θ Γ v h.retVarTy (h.eff :: ē0) hV0
      have hSubst := lem_varSub_proc F D Θ Γ h.retBody v τ0 h.retVarTy ē0 hRetBody hV_free
      exact TypedN.sub Θ Γ (substProc 0 v h.retBody) τ0 τ ē0 ē hSubst hSub hESub

-- ─── Single-process preservation (silent steps only) ──────────────────────────
/-- Subject reduction for `.silent` `ProcStep` (a `procRed_preservation` step
taken inside an evaluation context): follows by typing the context separately
via `lem_effectsToContexts`/`lem_contextSub` and reassembling. -/
theorem procStep_preservation
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (N N' : Proc) (τ : Ty) (ē : List Effect)
    (hN : TypedN F D Θ Γ N τ ē)
    (hStep : ProcStep F D N .silent N') :
    TypedN F D Θ Γ N' τ ē := by
  cases hStep with
  | step P P' ctx =>
      rename_i hRed
      obtain ⟨τ', ē', hCtx, hP⟩ := lem_effectsToContexts F D hWFF hWFD Θ Γ ctx τ ē P hN
      exact lem_contextSub F D hWFF hWFD Θ Γ ctx τ' τ ē' ē hCtx P'
        (procRed_preservation F D hWFF hWFD Θ Γ P P' τ' ē' hP hRed)

-- ─── Structural properties of pnVal / pnProc / pnHandler / pnBranches ────────
--
-- Unlike the Choreo-side `pnVal`, whose `.var i` case looks up `Γ[i]?` and
-- collects that type's process names, the network-side `pnVal` maps `.var _` to
-- `∅`: a network term never mentions a participant through a variable, only
-- through `send`/`recv`/`select`/`offer`/`call`/`raise` and its type
-- annotations. The context is therefore never consulted, and `pn*` is invariant
-- under any change of context — and hence under de Bruijn shifting, which only
-- renumbers variables.

mutual

theorem pnVal_ctx_irrel (Γ Δ : TyCtx) : ∀ v : Val, pnVal Γ v = pnVal Δ v
  | .var _         => rfl
  | .lam t body    => by simp only [pnVal, pnProc_ctx_irrel (t :: Γ) (t :: Δ) body]
  | .fix tf t body => by simp only [pnVal, pnProc_ctx_irrel (t :: tf :: Γ) (t :: tf :: Δ) body]
  | .send _  => rfl
  | .recv _  => rfl
  | .const _ => rfl
  | .bot     => rfl

theorem pnProc_ctx_irrel (Γ Δ : TyCtx) : ∀ P : Proc, pnProc Γ P = pnProc Δ P
  | .val v        => by simp only [pnProc, pnVal_ctx_irrel Γ Δ v]
  | .raise _ P    => by simp only [pnProc, pnProc_ctx_irrel Γ Δ P]
  | .app P1 P2    => by simp only [pnProc, pnProc_ctx_irrel Γ Δ P1, pnProc_ctx_irrel Γ Δ P2]
  | .ite P P1 P2  => by
      simp only [pnProc, pnProc_ctx_irrel Γ Δ P, pnProc_ctx_irrel Γ Δ P1,
        pnProc_ctx_irrel Γ Δ P2]
  | .select _ _ P => by simp only [pnProc, pnProc_ctx_irrel Γ Δ P]
  | .offer _ brs  => by simp only [pnProc, pnBranches_ctx_irrel Γ Δ brs]
  | .handle P h   => by simp only [pnProc, pnProc_ctx_irrel Γ Δ P, pnHandler_ctx_irrel Γ Δ h]
  | .call _ _     => rfl
  | .mu t P       => by simp only [pnProc, pnProc_ctx_irrel (t :: .bot :: Γ) (t :: .bot :: Δ) P]

theorem pnHandler_ctx_irrel (Γ Δ : TyCtx) : ∀ h : Handler, pnHandler Γ h = pnHandler Δ h
  | .mk _ tx tk Peff tr Pret => by
      simp only [pnHandler, pnProc_ctx_irrel (tk :: tx :: Γ) (tk :: tx :: Δ) Peff,
        pnProc_ctx_irrel (tr :: Γ) (tr :: Δ) Pret]

theorem pnBranches_ctx_irrel (Γ Δ : TyCtx) :
    ∀ brs : List (BrLabel × Proc), pnBranches Γ brs = pnBranches Δ brs
  | []             => rfl
  | (_, P) :: rest => by
      simp only [pnBranches, pnProc_ctx_irrel Γ Δ P, pnBranches_ctx_irrel Γ Δ rest]

end

mutual

theorem pnVal_shift : ∀ (Γ : TyCtx) (c d : Nat) (v : Val), pnVal Γ (shiftVal c d v) = pnVal Γ v
  | _, _, _, .var _          => rfl
  | Γ, c, d, .lam t body     => by
      simp only [shiftVal, pnVal, pnProc_shift (t :: Γ) (c + 1) d body]
  | Γ, c, d, .fix tf t body  => by
      simp only [shiftVal, pnVal, pnProc_shift (t :: tf :: Γ) (c + 2) d body]
  | _, _, _, .send _  => rfl
  | _, _, _, .recv _  => rfl
  | _, _, _, .const _ => rfl
  | _, _, _, .bot     => rfl

theorem pnProc_shift : ∀ (Γ : TyCtx) (c d : Nat) (P : Proc), pnProc Γ (shiftProc c d P) = pnProc Γ P
  | Γ, c, d, .val v        => by simp only [shiftProc, pnProc, pnVal_shift Γ c d v]
  | Γ, c, d, .raise _ P    => by simp only [shiftProc, pnProc, pnProc_shift Γ c d P]
  | Γ, c, d, .app P1 P2    => by
      simp only [shiftProc, pnProc, pnProc_shift Γ c d P1, pnProc_shift Γ c d P2]
  | Γ, c, d, .ite P P1 P2  => by
      simp only [shiftProc, pnProc, pnProc_shift Γ c d P, pnProc_shift Γ c d P1,
        pnProc_shift Γ c d P2]
  | Γ, c, d, .select _ _ P => by simp only [shiftProc, pnProc, pnProc_shift Γ c d P]
  | Γ, c, d, .offer _ brs  => by simp only [shiftProc, pnProc, pnBranches_shift Γ c d brs]
  | Γ, c, d, .handle P h   => by
      simp only [shiftProc, pnProc, pnProc_shift Γ c d P, pnHandler_shift Γ c d h]
  | _, _, _, .call _ _     => rfl
  | Γ, c, d, .mu t P       => by
      simp only [shiftProc, pnProc, pnProc_shift (t :: .bot :: Γ) (c + 2) d P]

theorem pnHandler_shift :
    ∀ (Γ : TyCtx) (c d : Nat) (h : Handler), pnHandler Γ (shiftHandler c d h) = pnHandler Γ h
  | Γ, c, d, .mk _ tx tk Peff tr Pret => by
      simp only [shiftHandler, pnHandler, pnProc_shift (tk :: tx :: Γ) (c + 2) d Peff,
        pnProc_shift (tr :: Γ) (c + 1) d Pret]

theorem pnBranches_shift : ∀ (Γ : TyCtx) (c d : Nat) (brs : List (BrLabel × Proc)),
    pnBranches Γ (shiftBrs c d brs) = pnBranches Γ brs
  | _, _, _, []             => rfl
  | Γ, c, d, (_, P) :: rest => by
      simp only [shiftBrs, pnBranches, pnProc_shift Γ c d P, pnBranches_shift Γ c d rest]

end

theorem pnBranches_append (Γ : TyCtx) : ∀ bs1 bs2 : List (BrLabel × Proc),
    pnBranches Γ (bs1 ++ bs2) = pnBranches Γ bs1 ∪ pnBranches Γ bs2
  | [], bs2             => by simp only [List.nil_append, pnBranches, Finset.empty_union]
  | (_, P) :: rest, bs2 => by
      simp only [List.cons_append, pnBranches, pnBranches_append Γ rest bs2,
        Finset.union_assoc]

/-- Inversion for `μk:t. P` (branch `handler-muoffer`), through `sub` wrappers. -/
theorem lem_inv_mu (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {P : Proc} {τ : Ty} {ē : List Effect}
    (hM : TypedN F D Θ Γ (.mu t P) τ ē) :
    ∃ ē0 τ0, t = .arrow .bot ē0 τ0 ∧ pnTy t ⊆ Θ ∧ TySub Θ τ0 τ ∧ EffRow.sub Θ ē0 ē ∧
      MuBody P ∧ TypedN F D Θ (t :: .bot :: Γ) P τ0 ē0 := by
  generalize hS : Proc.mu t P = S at hM
  induction hM with
  | mu Γ₀ τk τ₀ ē₀ P₀ hk hpn hB hP _ =>
      simp only [Proc.mu.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      have hPn := lem_pn_in_pctx F D hWFF hWFD _ _ _ _ _ hP
      exact ⟨ē₀, τ₀, hk, hpn, TySub.refl Θ _ hPn.1, ⟨List.Subset.refl _, hPn.2⟩, hB, hP⟩
  | sub _ _ _ _ _ _ _ hT hE ih =>
      obtain ⟨ē0, τ0, hk, hpn, hτ, hē, hB, hP⟩ := ih hS
      exact ⟨ē0, τ0, hk, hpn, TySub.trans _ _ _ hτ hT, ⟨hē.1.trans hE.1, hE.2⟩, hB, hP⟩
  | _ => cases hS

/-- Unrolling a `μ` keeps its type: a term `B` typed like the body, with `x := ⊥` and
`k := λ_:⊥. μk:t. P`.  `B = P` is the `muUnfold` prophecy rule; `B` a branch of the offer
is the `muOffer` step. -/
theorem lem_mu_unfold_body_typed (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {P B : Proc} {τ : Ty} {ē : List Effect}
    (hM : TypedN F D Θ Γ (.mu t P) τ ē)
    (hPB : ∀ τ0 ē0, TypedN F D Θ (t :: .bot :: Γ) P τ0 ē0 →
      TypedN F D Θ (t :: .bot :: Γ) B τ0 ē0) :
    TypedN F D Θ Γ
      (substProc 0 (.lam .bot (shiftProc 0 1 (.mu t P))) (substProc 1 .bot B)) τ ē := by
  obtain ⟨ē0, τ0, rfl, hpn, hτ, hē, hMB, hP⟩ := lem_inv_mu F D hWFF hWFD hM
  have hMu : TypedN F D Θ Γ (.mu (.arrow .bot ē0 τ0) P) τ0 ē0 :=
    .mu Θ Γ _ τ0 ē0 P rfl hpn hMB hP
  have hW := lem_weakening_general F D Θ Γ [.bot] [] _ _ _ (by simpa using hMu)
  simp only [List.nil_append, List.length_nil, List.length_singleton,
    List.singleton_append] at hW
  have hK : TypedN F D Θ Γ (.val (.lam .bot (shiftProc 0 1 (.mu (.arrow .bot ē0 τ0) P))))
      (.arrow .bot ē0 τ0) [] := .abs Θ Γ .bot τ0 ē0 _ hW hpn
  have h1 := lem_varSub_proc_generalized F D Θ [.arrow .bot ē0 τ0] Γ B .bot τ0 .bot ē0 []
    (by simpa using hPB τ0 ē0 hP) (.bot Θ Γ)
  have h2 := lem_varSub_proc_generalized F D Θ [] Γ _ _ τ0 _ ē0 [] (by simpa using h1) hK
  exact .sub _ _ _ _ _ _ _ (by simpa using h2) hτ hē

theorem lem_mu_unfold_typed (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {P : Proc} {τ : Ty} {ē : List Effect}
    (hM : TypedN F D Θ Γ (.mu t P) τ ē) :
    TypedN F D Θ Γ
      (substProc 0 (.lam .bot (shiftProc 0 1 (.mu t P))) (substProc 1 .bot P)) τ ē :=
  lem_mu_unfold_body_typed F D hWFF hWFD hM (fun _ _ h => h)

/-- The `muOffer` step keeps the type (the chosen branch, unrolled). -/
theorem lem_muOffer_typed (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {t : Ty} {q : PName} {brs : List (BrLabel × Proc)}
    {l : BrLabel} {B : Proc} {τ : Ty} {ē : List Effect}
    (hM : TypedN F D Θ Γ (.mu t (.offer q brs)) τ ē) (hmem : (l, B) ∈ brs) :
    TypedN F D Θ Γ
      (substProc 0 (.lam .bot (shiftProc 0 1 (.mu t (.offer q brs)))) (substProc 1 .bot B)) τ ē :=
  lem_mu_unfold_body_typed F D hWFF hWFD hM
    (fun τ0 ē0 h => (lem_inv_offer F D Θ _ q brs τ0 ē0 h).2.2 l B hmem)

end Choreff.Network
