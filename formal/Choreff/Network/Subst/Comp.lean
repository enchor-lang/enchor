import Choreff.Network.Subst.Shift

/-!
# The substitution lemma

Substitution through frames and evaluation contexts, and the de Bruijn substitution lemma `substExp_comp` (+ `Val`/`Handler`/`Brs`).
-/

namespace Choreff.Network

-- ─── Substitution for `Frame`/`EvalCtx` ──────────────────────────────────────
-- The `substExp` counterparts of `shiftFrame`/`shiftEvalCtx`
-- (Network/Semantics.lean).  An `EvalCtx` never binds around its hole, so the
-- index is unchanged as substitution descends into it.

def Frame.subst (i : Nat) (v : Val) : Frame → Frame
  | .appL P2   => .appL (substExp i v P2)
  | .appR w    => .appR (substVal i v w)
  | .ite pt pe => .ite (substExp i v pt) (substExp i v pe)
  | .handle H  => .handle (substHandler i v H)
  | .raise e   => .raise e

def substEvalCtx (i : Nat) (v : Val) (ℰ : EvalCtx) : EvalCtx :=
  ℰ.map (Frame.subst i v)

-- `Frame.subst` past `shiftFrame 0 1` — the frame-level `subst_shift_comm`.
-- This is what makes `ProphecyRed.commute` survive substitution: the rule shifts
-- the frame by `B.binderCount`, and substitution has to slide past that shift.
theorem Frame.subst_shift_comm (i : Nat) (v : Val) (ℱ : Frame) :
    Frame.subst (i + 1) v (shiftFrame 0 1 ℱ) = shiftFrame 0 1 (Frame.subst i v ℱ) := by
  cases ℱ <;>
    simp [shiftFrame, Frame.subst,
      Network.subst_shift_comm 0 i (Nat.zero_le i),
      subst_shift_comm_val 0 i (Nat.zero_le i),
      subst_shift_comm_handler 0 i (Nat.zero_le i)]

theorem shiftFrame_zero (c : Nat) (ℱ : Frame) : shiftFrame c 0 ℱ = ℱ := by
  cases ℱ <;> simp [shiftFrame, shiftExp_zero, shiftVal_zero, shiftHandler_zero]

theorem substExp_frame_fill (i : Nat) (v : Val) (ℱ : Frame) (P : Exp) :
    substExp i v (ℱ.fill P) = (ℱ.subst i v).fill (substExp i v P) := by
  cases ℱ <;> simp [Frame.fill, Frame.subst, substExp]

theorem substExp_evalCtx_fill (i : Nat) (v : Val) (ℰ : EvalCtx) (P : Exp) :
    substExp i v (ℰ.fill P) = (substEvalCtx i v ℰ).fill (substExp i v P) := by
  induction ℰ generalizing P with
  | nil => rfl
  | cons ℱ rest ih =>
      simp only [EvalCtx.fill, substEvalCtx, List.map_cons, List.foldl_cons]
      rw [← substExp_frame_fill]
      exact ih (ℱ.fill P)

theorem substBrs_append (i : Nat) (v : Val) :
    ∀ bs as : List (BrLabel × Exp),
      substBrs i v (bs ++ as) = substBrs i v bs ++ substBrs i v as
  | [], _ => rfl
  | (l, b) :: rest, as => by simp [substBrs, substBrs_append i v rest as]

theorem shiftBrs_append (c d : Nat) :
    ∀ bs as : List (BrLabel × Exp),
      shiftBrs c d (bs ++ as) = shiftBrs c d bs ++ shiftBrs c d as
  | [], _ => rfl
  | (l, b) :: rest, as => by simp [shiftBrs, shiftBrs_append c d rest as]

-- List lift of `Frame.subst_shift_comm`, for the continuation built by (p-handle).
theorem substEvalCtx_shift_comm (i : Nat) (v : Val) (ℰ : EvalCtx) :
    substEvalCtx (i + 1) v (shiftEvalCtx 0 1 ℰ) = shiftEvalCtx 0 1 (substEvalCtx i v ℰ) := by
  induction ℰ with
  | nil => rfl
  | cons ℱ rest ih =>
      simp only [substEvalCtx, shiftEvalCtx, List.map_cons, List.cons.injEq]
      exact ⟨Frame.subst_shift_comm i v ℱ, by
        simpa [substEvalCtx, shiftEvalCtx] using ih⟩

theorem EvalCtx.boundHandlers_substEvalCtx (i : Nat) (v : Val) (ℰ : EvalCtx) :
    (substEvalCtx i v ℰ).boundHandlers = ℰ.boundHandlers := by
  induction ℰ with
  | nil => rfl
  | cons ℱ rest ih =>
      cases ℱ <;>
        simp [substEvalCtx, EvalCtx.boundHandlers, Frame.subst, Handler.eff] at ih ⊢ <;>
        first
          | exact ih
          | (cases ‹Handler›; simp [substHandler]; rw [ih])

-- ─── The de Bruijn substitution lemma ────────────────────────────────────────
--
-- Composing two substitutions.  Needed by `ProcRed.subst` (the `substExp`
-- counterpart of `ProcRed.shift`), whose β/handle cases all contract to a
-- substitution that then has to absorb the outer one.
--
-- Both auxiliaries below reduce to lemmas already in `Network/Subst/Shift.lean`.

-- `subst_shift_comm` at cutoff 0, generalised from shift-by-1 to shift-by-k.
lemma subst_shift_comm_zero (d : Nat) (v' : Val) (P : Exp) :
    ∀ k : Nat, substExp (d + k) v' (shiftExp 0 k P) = shiftExp 0 k (substExp d v' P)
  | 0 => by simp [shiftExp_zero]
  | k + 1 => by
      have hsplit : shiftExp 0 (k + 1) P = shiftExp 0 1 (shiftExp 0 k P) := by
        rw [shiftExp_add, Nat.add_comm]
      rw [hsplit, show d + (k + 1) = (d + k) + 1 from by omega,
          subst_shift_comm 0 (d + k) (Nat.zero_le _),
          subst_shift_comm_zero d v' P k, shiftExp_add]
      congr 1
      omega

lemma subst_shift_comm_zero_val (d : Nat) (v' : Val) (u : Val) :
    ∀ k : Nat, substVal (d + k) v' (shiftVal 0 k u) = shiftVal 0 k (substVal d v' u)
  | 0 => by simp [shiftVal_zero]
  | k + 1 => by
      have hsplit : shiftVal 0 (k + 1) u = shiftVal 0 1 (shiftVal 0 k u) := by
        rw [shiftVal_add, Nat.add_comm]
      rw [hsplit, show d + (k + 1) = (d + k) + 1 from by omega,
          subst_shift_comm_val 0 (d + k) (Nat.zero_le _),
          subst_shift_comm_zero_val d v' u k, shiftVal_add]
      congr 1
      omega

-- Substituting *below* a shift just lowers the shift: index `j` was never
-- produced by `shiftVal 0 (m+1)` when `j ≤ m`.
lemma subst_shift_drop {j m : Nat} (hjm : j ≤ m) (x : Val) (u : Val) :
    substVal j x (shiftVal 0 (m + 1) u) = shiftVal 0 m u := by
  have hsplit : shiftVal 0 (m + 1) u = shiftVal j 1 (shiftVal 0 m u) := by
    have := shift_shift_val 0 j m hjm u
    simpa using this.symm
  rw [hsplit, subst_shift_cancel_val]

-- `substVal` on a variable, with the `==` turned into `=`.
theorem substVal_var (i : Nat) (v : Val) (k : Nat) :
    substVal i v (.var k)
      = if k = i then shiftVal 0 i v else if k < i then .var k else .var (k - 1) := by
  simp only [substVal, beq_iff_eq]

mutual

theorem substVal_comp (j n : Nat) (v w : Val) : ∀ u : Val,
    substVal (j + n) v (substVal j w u)
      = substVal j (substVal n v w) (substVal (j + n + 1) v u)
  | .var k => by
      rcases Nat.lt_trichotomy k j with hk | hk | hk
      · -- k < j: untouched by every substitution
        rw [substVal_var, if_neg (by omega), if_pos hk, substVal_var,
            if_neg (by omega), if_pos (by omega), substVal_var,
            if_neg (by omega), if_pos (by omega), substVal_var,
            if_neg (by omega), if_pos hk]
      · -- k = j: both sides land on `w`, shifted by j
        subst hk
        rw [substVal_var, if_pos rfl, substVal_var, if_neg (by omega),
            if_pos (by omega), substVal_var, if_pos rfl]
        rw [Nat.add_comm k n]
        exact subst_shift_comm_zero_val n v w k
      · -- k > j
        rcases Nat.lt_trichotomy k (j + n + 1) with hk2 | hk2 | hk2
        · rw [substVal_var, if_neg (by omega), if_neg (by omega), substVal_var,
              if_neg (by omega), if_pos (by omega), substVal_var,
              if_neg (by omega), if_pos (by omega), substVal_var,
              if_neg (by omega), if_neg (by omega)]
        · -- k = j+n+1: both sides expose `v`, shifted by j+n
          subst hk2
          rw [substVal_var, if_neg (by omega), if_neg (by omega), substVal_var,
              show j + n + 1 - 1 = j + n from by omega, if_pos rfl,
              substVal_var, if_pos rfl]
          exact (subst_shift_drop (by omega) (substVal n v w) v).symm
        · rw [substVal_var, if_neg (by omega), if_neg (by omega), substVal_var,
              if_neg (by omega), if_neg (by omega), substVal_var,
              if_neg (by omega), if_neg (by omega), substVal_var,
              if_neg (by omega), if_neg (by omega)]
  | .lam ty body => by
      show Val.lam ty (substExp (j + n + 1) v (substExp (j + 1) w body))
         = Val.lam ty (substExp (j + 1) (substVal n v w) (substExp (j + n + 1 + 1) v body))
      have := substExp_comp (j + 1) n v w body
      rw [show j + 1 + n = j + n + 1 from by omega] at this
      exact congrArg (Val.lam ty) this
  | .send _  => rfl
  | .recv _  => rfl
  | .const _ => rfl
  | .bot     => rfl

theorem substExp_comp (j n : Nat) (v w : Val) : ∀ P : Exp,
    substExp (j + n) v (substExp j w P)
      = substExp j (substVal n v w) (substExp (j + n + 1) v P)
  | .val u => congrArg Exp.val (substVal_comp j n v w u)
  | .raise e P0 => congrArg (Exp.raise e) (substExp_comp j n v w P0)
  | .app P1 P2 => by
      simp [substExp, substExp_comp j n v w P1, substExp_comp j n v w P2]
  | .ite P1 P2 P3 => by
      simp [substExp, substExp_comp j n v w P1, substExp_comp j n v w P2,
        substExp_comp j n v w P3]
  | .select p l body => by simp [substExp, substExp_comp j n v w body]
  | .offer p brs => by simp [substExp, substBrs_comp j n v w brs]
  | .handle body H => by
      simp [substExp, substExp_comp j n v w body, substHandler_comp j n v w H]
  | .call _ _ => rfl
  | .fix t _ brs => by
      have := substBrs_comp (j + 1) n v w brs
      rw [show j + 1 + n = j + n + 1 from by omega] at this
      simp [substExp, this]

theorem substHandler_comp (j n : Nat) (v w : Val) : ∀ H : Handler,
    substHandler (j + n) v (substHandler j w H)
      = substHandler j (substVal n v w) (substHandler (j + n + 1) v H)
  | .mk eff tx tk be tr br => by
      have he := substExp_comp (j + 2) n v w be
      have hr := substExp_comp (j + 1) n v w br
      rw [show j + 2 + n = j + n + 2 from by omega,
          show j + n + 2 + 1 = j + n + 1 + 2 from by omega] at he
      rw [show j + 1 + n = j + n + 1 from by omega] at hr
      simp [substHandler, he, hr]

theorem substBrs_comp (j n : Nat) (v w : Val) : ∀ brs : List (BrLabel × Exp),
    substBrs (j + n) v (substBrs j w brs)
      = substBrs j (substVal n v w) (substBrs (j + n + 1) v brs)
  | [] => rfl
  | (l, b) :: rest => by
      simp [substBrs, substExp_comp j n v w b, substBrs_comp j n v w rest]

end

end Choreff.Network
