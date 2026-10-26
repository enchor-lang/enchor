import Choreff.Network.Semantics

/-!
# Shifting and substitution commute

The de Bruijn algebra of `shift*` / `subst*` / `substPNames*` on network terms, and shifting through evaluation contexts.
-/

namespace Choreff.Network

-- substProc c v (shiftProc c 1 P) = P
-- Standard de Bruijn identity: substituting at the freshly-created slot recovers
-- the original term. Proved by mutual structural induction on Val/Proc/Handler/Brs.

mutual

theorem subst_shift_cancel_val (c : Nat) (v : Val) : ∀ u : Val,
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
      simp only [shiftProc, substProc, subst_shift_cancel_proc (c + 1) v body]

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

lemma subst_shift_cancel (c : Nat) (v : Val) (P : Proc) :
    substProc c v (shiftProc c 1 P) = P :=
  subst_shift_cancel_proc c v P

-- ─── Shift-shift commutation ─────────────────────────────────────────────────
-- shiftProc (k + n) 1 (shiftProc k d P) = shiftProc k (d + 1) P  (any k, n ≤ d)
-- Used as an auxiliary for subst_shift_comm.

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
      have : k + n + 1 = (k + 1) + n := by omega
      rw [this, shift_shift_proc (k + 1) n d hnd body]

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

theorem subst_shift_comm_val (n d : Nat) (hnd : n ≤ d) (v' : Val) :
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
        subst_shift_comm_proc (n + 1) (d + 1) (by omega) v' body]

theorem subst_shift_comm_handler (n d : Nat) (hnd : n ≤ d) (v' : Val) :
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

lemma subst_shift_comm (n d : Nat) (hnd : n ≤ d) (v' : Val) (P : Proc) :
    substProc (d + 1) v' (shiftProc n 1 P) = shiftProc n 1 (substProc d v' P) :=
  subst_shift_comm_proc n d hnd v' P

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
      have h1 : p + a + 1 = p + (a + 1) := by omega
      have h2 : p + a + e + 1 = p + (a + 1) + e := by omega
      rw [h1, h2, shift_comm_proc p q e (a + 1) body]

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
-- Dual of subst_shift_comm (which handles substituting *at or above* the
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
      have h1 : c + idx + 1 + 1 = c + (idx + 1) + 1 := by omega
      have h2 : c + idx + 1 = c + (idx + 1) := by omega
      rw [h1, h2, subst_shift_comm2_proc (idx + 1) c d v body]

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

theorem shift_substPNames_comm_proc (qs ps : List PName) (c d : Nat) : ∀ P : Proc,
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
      simp only [shiftProc, substPNamesProc, shift_substPNames_comm_proc qs ps (c + 1) d body]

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
-- term, so they commute.  Needed by `ProcRed.subst`'s `pDef` case, which shows
-- a closed (hence shift-invariant) definition body is substitution-invariant.
lemma shift_substPNames_comm (qs ps : List PName) (c d : Nat) (P : Proc) :
    shiftProc c d (substPNamesProc qs ps P) = substPNamesProc qs ps (shiftProc c d P) :=
  shift_substPNames_comm_proc qs ps c d P

-- Substituting `⊥` and renaming process names also touch disjoint parts of a term.
mutual

private theorem substBot_substPNames_comm_val (qs ps : List PName) (i : Nat) : ∀ v : Val,
    substVal i .bot (substPNamesVal qs ps v) = substPNamesVal qs ps (substVal i .bot v)
  | .var _ => by simp only [substVal, substPNamesVal]; split_ifs <;> simp [shiftVal, substPNamesVal]
  | .lam ty body => by
      simp only [substVal, substPNamesVal, substBot_substPNames_comm_proc qs ps (i + 1) body]
  | .fix tf ty body => by
      simp only [substVal, substPNamesVal, substBot_substPNames_comm_proc qs ps (i + 2) body]
  | .send _ => by simp [substVal, substPNamesVal]
  | .recv _ => by simp [substVal, substPNamesVal]
  | .const _ => by simp [substVal, substPNamesVal]
  | .bot => by simp [substVal, substPNamesVal]

theorem substBot_substPNames_comm_proc (qs ps : List PName) (i : Nat) : ∀ P : Proc,
    substProc i .bot (substPNamesProc qs ps P) = substPNamesProc qs ps (substProc i .bot P)
  | .val v => by simp only [substProc, substPNamesProc, substBot_substPNames_comm_val qs ps i v]
  | .raise _ P => by
      simp only [substProc, substPNamesProc, substBot_substPNames_comm_proc qs ps i P]
  | .app p1 p2 => by
      simp only [substProc, substPNamesProc, substBot_substPNames_comm_proc qs ps i p1,
                 substBot_substPNames_comm_proc qs ps i p2]
  | .ite p1 p2 p3 => by
      simp only [substProc, substPNamesProc, substBot_substPNames_comm_proc qs ps i p1,
                 substBot_substPNames_comm_proc qs ps i p2,
                 substBot_substPNames_comm_proc qs ps i p3]
  | .select _ _ body => by
      simp only [substProc, substPNamesProc, substBot_substPNames_comm_proc qs ps i body]
  | .offer _ brs => by
      simp only [substProc, substPNamesProc, substBot_substPNames_comm_brs qs ps i brs]
  | .handle body h => by
      simp only [substProc, substPNamesProc, substBot_substPNames_comm_proc qs ps i body,
                 substBot_substPNames_comm_handler qs ps i h]
  | .call _ _ => by simp [substProc, substPNamesProc]
  | .mu t body => by
      simp only [substProc, substPNamesProc, substBot_substPNames_comm_proc qs ps (i + 1) body]

private theorem substBot_substPNames_comm_handler (qs ps : List PName) (i : Nat) : ∀ h : Handler,
    substHandler i .bot (substPNamesHandler qs ps h) = substPNamesHandler qs ps (substHandler i .bot h)
  | .mk eff tx tk body_eff tr body_ret => by
      simp only [substHandler, substPNamesHandler,
                 substBot_substPNames_comm_proc qs ps (i + 2) body_eff,
                 substBot_substPNames_comm_proc qs ps (i + 1) body_ret]

private theorem substBot_substPNames_comm_brs (qs ps : List PName) (i : Nat) :
    ∀ brs : List (BrLabel × Proc),
    substBrs i .bot (substPNamesBrs qs ps brs) = substPNamesBrs qs ps (substBrs i .bot brs)
  | [] => by simp [substBrs, substPNamesBrs]
  | (_, b) :: rest => by
      simp only [substBrs, substPNamesBrs, substBot_substPNames_comm_proc qs ps i b,
                 substBot_substPNames_comm_brs qs ps i rest]

end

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

lemma shiftBrs_of_forall (Γlen n : Nat) (branches : List (BrLabel × Proc))
    (h : ∀ l P, (l, P) ∈ branches → shiftProc Γlen n P = P) :
    shiftBrs Γlen n branches = branches := by
  induction branches with
  | nil => rfl
  | cons hd rest ih =>
      obtain ⟨l, P0⟩ := hd
      simp only [shiftBrs, h l P0 List.mem_cons_self, List.cons.injEq, true_and]
      exact ih (fun l' P' hmem => h l' P' (List.mem_cons_of_mem _ hmem))

end Choreff.Network
