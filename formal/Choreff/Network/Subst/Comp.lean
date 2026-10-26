import Choreff.Network.Subst.Shift

/-!
# The substitution lemma

Substitution through frames and evaluation contexts, and the de Bruijn substitution lemma `substProc_comp` (+ `Val`/`Handler`/`Brs`).
-/

-- Structural algebra for prophecy contexts.
--
-- `Network.Context`/`Network.HdlContext` (Prophecy/Defs.lean) are one-hole contexts
-- over `Proc`.  This file gives them the three operations every prophecy proof
-- in the appendix needs:
--
--   * composition (`comp`), so a `ProphecyProcRed` step can be re-plugged under
--     an outer context — the congruence rule the handwritten proofs use
--     silently whenever they say "by taking 𝒞 = …";
--   * `depth`, the number of binders on the path to the hole, together with
--     `subst`/`shift`, which push a de Bruijn substitution through a context.
--     In the appendix these are the "if x = x₁ … otherwise" splits at every
--     binder case; under de Bruijn they collapse into `depth` bookkeeping.
--
-- Also collects the missing closure properties of `ProphecyProcRedStar`.

namespace Choreff.Network

-- ─── Substitution for `Frame`/`EvalCtx` ──────────────────────────────────────
-- The `substProc` counterparts of `shiftFrame`/`shiftEvalCtx`
-- (Network/Semantics.lean).  An `EvalCtx` never binds around its hole, so the
-- index is unchanged as substitution descends into it.

def Frame.subst (i : Nat) (v : Val) : Frame → Frame
  | .appL P2   => .appL (substProc i v P2)
  | .appR w    => .appR (substVal i v w)
  | .ite pt pe => .ite (substProc i v pt) (substProc i v pe)
  | .handle h  => .handle (substHandler i v h)
  | .raise e   => .raise e

def substEvalCtx (i : Nat) (v : Val) (ctx : EvalCtx) : EvalCtx :=
  ctx.map (Frame.subst i v)

-- `Frame.subst` past `shiftFrame 0 1` — the frame-level `subst_shift_comm`.
-- This is what makes `ProphecyRed.commute` survive substitution: the rule shifts
-- the frame by `B.binderCount`, and substitution has to slide past that shift.
theorem Frame.subst_shift_comm (i : Nat) (v : Val) (f : Frame) :
    Frame.subst (i + 1) v (shiftFrame 0 1 f) = shiftFrame 0 1 (Frame.subst i v f) := by
  cases f <;>
    simp [shiftFrame, Frame.subst,
      Network.subst_shift_comm 0 i (Nat.zero_le i),
      subst_shift_comm_val 0 i (Nat.zero_le i),
      subst_shift_comm_handler 0 i (Nat.zero_le i)]

theorem shiftFrame_zero (c : Nat) (f : Frame) : shiftFrame c 0 f = f := by
  cases f <;> simp [shiftFrame, shiftProc_zero, shiftVal_zero, shiftHandler_zero]

theorem substProc_frame_fill (i : Nat) (v : Val) (f : Frame) (P : Proc) :
    substProc i v (f.fill P) = (f.subst i v).fill (substProc i v P) := by
  cases f <;> simp [Frame.fill, Frame.subst, substProc]

theorem substProc_evalCtx_fill (i : Nat) (v : Val) (ctx : EvalCtx) (P : Proc) :
    substProc i v (ctx.fill P) = (substEvalCtx i v ctx).fill (substProc i v P) := by
  induction ctx generalizing P with
  | nil => rfl
  | cons f rest ih =>
      simp only [EvalCtx.fill, substEvalCtx, List.map_cons, List.foldl_cons]
      rw [← substProc_frame_fill]
      exact ih (f.fill P)

theorem substBrs_append (i : Nat) (v : Val) :
    ∀ bs as : List (BrLabel × Proc),
      substBrs i v (bs ++ as) = substBrs i v bs ++ substBrs i v as
  | [], _ => rfl
  | (l, b) :: rest, as => by simp [substBrs, substBrs_append i v rest as]

theorem shiftBrs_append (c d : Nat) :
    ∀ bs as : List (BrLabel × Proc),
      shiftBrs c d (bs ++ as) = shiftBrs c d bs ++ shiftBrs c d as
  | [], _ => rfl
  | (l, b) :: rest, as => by simp [shiftBrs, shiftBrs_append c d rest as]

-- List lift of `Frame.subst_shift_comm`, for the continuation built by (p-handle).
theorem substEvalCtx_shift_comm (i : Nat) (v : Val) (ctx : EvalCtx) :
    substEvalCtx (i + 1) v (shiftEvalCtx 0 1 ctx) = shiftEvalCtx 0 1 (substEvalCtx i v ctx) := by
  induction ctx with
  | nil => rfl
  | cons f rest ih =>
      simp only [substEvalCtx, shiftEvalCtx, List.map_cons, List.cons.injEq]
      exact ⟨Frame.subst_shift_comm i v f, by
        simpa [substEvalCtx, shiftEvalCtx] using ih⟩

theorem EvalCtx.boundHandlers_substEvalCtx (i : Nat) (v : Val) (ctx : EvalCtx) :
    (substEvalCtx i v ctx).boundHandlers = ctx.boundHandlers := by
  induction ctx with
  | nil => rfl
  | cons f rest ih =>
      cases f <;>
        simp [substEvalCtx, EvalCtx.boundHandlers, Frame.subst, Handler.eff] at ih ⊢ <;>
        first
          | exact ih
          | (cases ‹Handler›; simp [substHandler]; exact ih)

-- ─── The de Bruijn substitution lemma ────────────────────────────────────────
--
-- Composing two substitutions.  Needed by `ProcRed.subst` (the `substProc`
-- counterpart of `ProcRed.shift`), whose β/fix/handle cases all contract to a
-- substitution that then has to absorb the outer one.
--
-- Both auxiliaries below reduce to lemmas already in `Network/Subst/Shift.lean`.

-- `subst_shift_comm` at cutoff 0, generalised from shift-by-1 to shift-by-k.
lemma subst_shift_comm_zero (d : Nat) (v' : Val) (P : Proc) :
    ∀ k : Nat, substProc (d + k) v' (shiftProc 0 k P) = shiftProc 0 k (substProc d v' P)
  | 0 => by simp [shiftProc_zero]
  | k + 1 => by
      have hsplit : shiftProc 0 (k + 1) P = shiftProc 0 1 (shiftProc 0 k P) := by
        rw [shiftProc_add, Nat.add_comm]
      rw [hsplit, show d + (k + 1) = (d + k) + 1 from by omega,
          subst_shift_comm 0 (d + k) (Nat.zero_le _),
          subst_shift_comm_zero d v' P k, shiftProc_add]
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
      show Val.lam ty (substProc (j + n + 1) v (substProc (j + 1) w body))
         = Val.lam ty (substProc (j + 1) (substVal n v w) (substProc (j + n + 1 + 1) v body))
      have := substProc_comp (j + 1) n v w body
      rw [show j + 1 + n = j + n + 1 from by omega] at this
      exact congrArg (Val.lam ty) this
  | .fix t1 t2 body => by
      show Val.fix t1 t2 (substProc (j + n + 2) v (substProc (j + 2) w body))
         = Val.fix t1 t2 (substProc (j + 2) (substVal n v w) (substProc (j + n + 1 + 2) v body))
      have := substProc_comp (j + 2) n v w body
      rw [show j + 2 + n = j + n + 2 from by omega,
          show j + n + 2 + 1 = j + n + 1 + 2 from by omega] at this
      exact congrArg (Val.fix t1 t2) this
  | .send _  => rfl
  | .recv _  => rfl
  | .const _ => rfl
  | .bot     => rfl

theorem substProc_comp (j n : Nat) (v w : Val) : ∀ P : Proc,
    substProc (j + n) v (substProc j w P)
      = substProc j (substVal n v w) (substProc (j + n + 1) v P)
  | .val u => congrArg Proc.val (substVal_comp j n v w u)
  | .raise e P0 => congrArg (Proc.raise e) (substProc_comp j n v w P0)
  | .app P1 P2 => by
      simp [substProc, substProc_comp j n v w P1, substProc_comp j n v w P2]
  | .ite P1 P2 P3 => by
      simp [substProc, substProc_comp j n v w P1, substProc_comp j n v w P2,
        substProc_comp j n v w P3]
  | .select p l body => by simp [substProc, substProc_comp j n v w body]
  | .offer p brs => by simp [substProc, substBrs_comp j n v w brs]
  | .handle body h => by
      simp [substProc, substProc_comp j n v w body, substHandler_comp j n v w h]
  | .call _ _ => rfl
  | .mu t body => by
      show Proc.mu t (substProc (j + n + 1) v (substProc (j + 1) w body))
         = Proc.mu t (substProc (j + 1) (substVal n v w) (substProc (j + n + 1 + 1) v body))
      have := substProc_comp (j + 1) n v w body
      rw [show j + 1 + n = j + n + 1 from by omega,
          show j + n + 1 + 1 = j + n + 1 + 1 from by omega] at this
      exact congrArg (Proc.mu t) this

theorem substHandler_comp (j n : Nat) (v w : Val) : ∀ h : Handler,
    substHandler (j + n) v (substHandler j w h)
      = substHandler j (substVal n v w) (substHandler (j + n + 1) v h)
  | .mk eff tx tk be tr br => by
      have he := substProc_comp (j + 2) n v w be
      have hr := substProc_comp (j + 1) n v w br
      rw [show j + 2 + n = j + n + 2 from by omega,
          show j + n + 2 + 1 = j + n + 1 + 2 from by omega] at he
      rw [show j + 1 + n = j + n + 1 from by omega] at hr
      simp [substHandler, he, hr]

theorem substBrs_comp (j n : Nat) (v w : Val) : ∀ brs : List (BrLabel × Proc),
    substBrs (j + n) v (substBrs j w brs)
      = substBrs j (substVal n v w) (substBrs (j + n + 1) v brs)
  | [] => rfl
  | (l, b) :: rest => by
      simp [substBrs, substProc_comp j n v w b, substBrs_comp j n v w rest]

end

end Choreff.Network
