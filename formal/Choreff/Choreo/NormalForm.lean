import Choreff.Choreo.Typing.EvalCtxBasic

/-!
# Normal forms

Every choreography reduces to a commute normal form (`exists_commuteNF`) and to a normal form (`exists_normalForm`); `RedexAt`.
-/

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val Choreo CHandler ChoreoRed ChoreoNormRed ChoreoCommuteRed IsChoreoCommuteStep ChoreoStep Steppable SteppableAll CLabel shiftFrame shiftAnsCtx shiftEvalCtx shiftCHandler shiftChoreo shiftVal)

-- ─── Definitions ─────────────────────────────────────────────────────────────

def pnLbl : CLabel → Finset PName
  | .norm => ∅
  | .com p q => {p, q}
  | .sel p q _ => {p, q}
  | .parts ps => ps

def NormalForm (F : List CEffSig) (D : List CProcDef) (Γ : TyCtx) (M : Choreo) : Prop :=
  ∀ (ctx: EvalCtx) (Δ: Choreo),
    M = ctx.fill Δ →
    -- Δ is not a (commute) or (app) redex
    ¬ (∃ M', Choreo.ChoreoRed F D (ctx.boundVariables ++ Γ) Δ .norm M')

-- Global commute-normal form (process-independent):
-- M is in CommuteNF Γ if no commute step fires anywhere in M, under any eval context.
-- Unlike commuteNormalForm, this makes no reference to a specific process p.
def CommuteNF (Γ : TyCtx) (M : Choreo) : Prop :=
  ¬ ∃ (ctx : EvalCtx) (m m' : Choreo),
    M = ctx.fill m ∧ IsChoreoCommuteStep (ctx.boundVariables ++ Γ) m m'

inductive RedexAt (F: List CEffSig) (D: List CProcDef) (Γ : TyCtx) (p : PName) : Choreo → Prop where
  | norm (Δ : Choreo) (Δ' : Choreo) (hRed : ChoreoRed F D Γ Δ .norm Δ')
    : RedexAt F D Γ p Δ
  | step (Δ : Choreo) (Δ' : Choreo) (lbl: CLabel) (hRed : ChoreoRed F D Γ Δ lbl Δ') (hp : p ∈ pnLbl lbl)
    : RedexAt F D Γ p Δ
  -- | recv (q : PName) (M: Choreo) (hpq: p ≠ q)
  --   : RedexAt F D Γ p (.app (.val (.com q p)) M)
  -- (No `letIn` case any more: it was the *slack* β of a `let` whose annotation
  --  mentions `p` while `M₁` does not.  With annotation-free blocking and views tight
  --  at `p` (`Choreo.TightC`), that β does not exist.)
  | ite (p' : PName) (M M1 M2: Choreo) (hp : p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M)
    : RedexAt F D Γ p (.ite p' M M1 M2)
  | handle (M: Choreo) (H: CHandler) (hp : p ∈ pnCHandler Γ H \ pnChoreo Γ M)
    : RedexAt F D Γ p (.handle M H)
  -- (There is deliberately no `app_raise` case.  It used to cover
  --  `handle ℰ[raise F(p̄) M] with H` where `M` was not yet a value, so that `p` counted as
  --  blocked while the other participants finished evaluating `M`.  Now that `raise` takes a
  --  *value* argument, `ChoreoRed.handle` can always fire there, and the plain `step` case
  --  covers it.)
  | app_com_recv (q : PName) (m2 : Choreo) (hp : p ∉ pnChoreo Γ m2)
    : RedexAt F D Γ p (.app (.com q p) m2)
  -- (∃ (Δ' : Choreo), ChoreoNormRed F D Γ Δ Δ')
  -- ∨ ∃ (Δ' : Choreo) (ps: Finset PName), ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ p ∈ ps
  -- ∨ ∃ (q: PName) (M: Choreo), Δ = .app (.val (.com q p)) M                -- Might not need this case; could be deleted later
  -- ∨ ∃ (M M1 M2: Choreo), Δ = .ite M M1 M2 ∧ p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M
  -- ∨ ∃ (M: Choreo) (H: CHandler), Δ = .handle M H ∧ p ∈ pnCHandler Γ H \ pnChoreo Γ M

-- semiANF M: every app subterm in M has a value in function position
-- def semiANF : Choreo → Prop
--   | .val _          => True
--   | .app m1 m2      => (∃ v, m1 = .val v) ∧ semiANF m2
--   | .letIn _ m1 m2  => semiANF m1 ∧ semiANF m2
--   | .ite _ m0 m1 m2 => semiANF m0 ∧ semiANF m1 ∧ semiANF m2
--   | .select _ _ _ m => semiANF m
--   | .handle m _     => semiANF m
--   | .call _ _       => True

-- ─── Commute potential ────────────────────────────────────────────────────────
--
-- commutePotentialAux n M counts weighted AnsCtx occurrences in M:
-- each AnsCtx found while recursing into Frame holes at depth n contributes n to the total,
-- where n = number of Frame layers strictly above the current subterm.
-- A commute step (Frame f past AnsCtx a) removes exactly one (Frame, AnsCtx) pair,
-- strictly decreasing this measure by 1.
--
-- Note on `ite p cond m1 m2`: only `cond` is in eval position (inside Frame.ite); the
-- branches m1/m2 are frozen inside the frame data, so they are excluded from the potential.
def commutePotentialAux (n : Nat) : Choreo → Nat
  | .val _           => 0
  | .app _ m         => commutePotentialAux (n + 1) m
  | .letIn _ m1 m2   => n + commutePotentialAux (n + 1) m1 + commutePotentialAux n m2
  | .ite _ m _ _     => commutePotentialAux (n + 1) m   -- branches are not in eval position
  | .select _ _ _ m  => n + commutePotentialAux n m
  | .handle m _      => commutePotentialAux (n + 1) m
  | .raise _ _       => 0
  | .call _ _        => 0

def commutePotential (M : Choreo) : Nat := commutePotentialAux 0 M

-- ─── Auxiliary lemmas for commutePotential_decreases ─────────────────────────

-- shiftChoreo does not change commutePotentialAux (potential ignores term content).
-- Uses def + equation-style structural recursion to work around mutual inductive restriction.
theorem commutePotentialAux_shift : ∀ (n c d : Nat) (M : Choreo),
    commutePotentialAux n (shiftChoreo c d M) = commutePotentialAux n M
  | n, c, d, .val _            => rfl
  | n, c, d, .app v m          => by
      simp only [shiftChoreo, commutePotentialAux,
                --  commutePotentialAux_shift (n + 1) c d m1,
                 commutePotentialAux_shift (n + 1) c d m]
  | n, c, d, .letIn _ m1 m2   => by
      simp only [shiftChoreo, commutePotentialAux,
                 commutePotentialAux_shift (n + 1) c d m1,
                 commutePotentialAux_shift n (c + 1) d m2]
  | n, c, d, .ite _ m _ _     => by
      simp only [shiftChoreo, commutePotentialAux,
                 commutePotentialAux_shift (n + 1) c d m]
  | n, c, d, .select _ _ _ m  => by
      simp only [shiftChoreo, commutePotentialAux,
                 commutePotentialAux_shift n c d m]
  | n, c, d, .handle m _      => by
      simp only [shiftChoreo, commutePotentialAux,
                 commutePotentialAux_shift (n + 1) c d m]
  | _, _, _, .raise _ _        => rfl
  | _, _, _, .call _ _         => rfl

-- commutePotentialAux is monotone in the depth parameter.
theorem commutePotentialAux_mono : ∀ (n : Nat) (M : Choreo),
    commutePotentialAux n M ≤ commutePotentialAux (n + 1) M
  | _, .val _           => le_refl _
  | n, .app v m       => by
      simp only [commutePotentialAux]
      exact commutePotentialAux_mono (n + 1) m
  | n, .letIn _ m1 m2  => by
      simp only [commutePotentialAux]
      have h1 := commutePotentialAux_mono (n + 1) m1
      have h2 := commutePotentialAux_mono n m2
      omega
  | n, .ite _ m _ _    => by
      simp only [commutePotentialAux]
      exact commutePotentialAux_mono (n + 1) m
  | n, .select _ _ _ m => by
      simp only [commutePotentialAux]
      have h := commutePotentialAux_mono n m
      omega
  | n, .handle m _     => by
      simp only [commutePotentialAux]
      exact commutePotentialAux_mono (n + 1) m
  | _, .raise _ _       => le_refl _
  | _, .call _ _        => le_refl _

-- Strict < is preserved when filling a Frame hole (frames always increase depth by 1).
private lemma commutePotentialAux_lt_frame (n : Nat) (f : Frame) (x y : Choreo)
    (h : commutePotentialAux (n + 1) x < commutePotentialAux (n + 1) y) :
    commutePotentialAux n (f.fill x) < commutePotentialAux n (f.fill y) := by
  cases f <;> simp only [commutePotentialAux] <;> omega

-- Strict < is preserved when filling an AnsCtx hole (AnsCtx leaves depth unchanged).
private lemma commutePotentialAux_lt_ans (n : Nat) (a : AnsCtx) (x y : Choreo)
    (h : commutePotentialAux n x < commutePotentialAux n y) :
    commutePotentialAux n (a.fill x) < commutePotentialAux n (a.fill y) := by
  cases a <;> simp only [commutePotentialAux] <;> omega

-- A top-level commute step (frame f bubbled past answering context a) decreases potential by ≥ 1.
private lemma commutePotentialAux_commute_top (n : Nat) (f : Frame) (a : AnsCtx) (m : Choreo) :
    commutePotentialAux n (a.fill ((shiftFrame 0 a.binderCount f).fill m)) + 1 ≤
    commutePotentialAux n (f.fill (a.fill m)) := by
  rcases a with ⟨ty', m1⟩ | ⟨p, q, l⟩
  · -- letA case: frame sits at depth n+1 before the swap, n after
    rcases f with m2 | v | ⟨fp, mt, me⟩ | ⟨fty, fm2⟩ | fh <;>
      simp only [commutePotentialAux, AnsCtx.binderCount, shiftFrame,
                 commutePotentialAux_shift] <;>
      (have hm := commutePotentialAux_mono (n + 1) m1; omega)
  · -- selA case: potential drops by exactly 1
    rcases f with m2 | v | ⟨fp, mt, me⟩ | ⟨fty, fm2⟩ | fh <;>
      simp only [commutePotentialAux, AnsCtx.binderCount, shiftFrame,
                 commutePotentialAux_shift] <;>
      omega

-- Number of Frame layers in an EvalCtx (= depth of the hole).
private def evalCtxFrameDepth : EvalCtx → Nat
  | .nil          => 0
  | .frame _ rest => evalCtxFrameDepth rest + 1
  | .ans _ rest   => evalCtxFrameDepth rest

-- A strict < at hole depth n + frameDepth propagates to depth n through any EvalCtx.
private lemma commutePotentialAux_ctx_lt
    (ctx : EvalCtx) (n : Nat) (x y : Choreo)
    (h : commutePotentialAux (n + evalCtxFrameDepth ctx) x <
         commutePotentialAux (n + evalCtxFrameDepth ctx) y) :
    commutePotentialAux n (ctx.fill x) < commutePotentialAux n (ctx.fill y) := by
  induction ctx generalizing n with
  | nil => simpa using h
  | frame f rest ih =>
      simp only [EvalCtx.fill]
      apply commutePotentialAux_lt_frame
      apply ih (n + 1)
      simp only [evalCtxFrameDepth] at h
      have heq : n + 1 + evalCtxFrameDepth rest = n + (evalCtxFrameDepth rest + 1) := by omega
      rwa [heq]
  | ans a rest ih =>
      simp only [EvalCtx.fill]
      apply commutePotentialAux_lt_ans
      apply ih
      simp only [evalCtxFrameDepth] at h
      exact h

-- ─── commutePotential_decreases ──────────────────────────────────────────────
lemma commutePotential_decreases
    {Γ : TyCtx} {m m' : Choreo} (ctx : EvalCtx)
    (hStep : IsChoreoCommuteStep (ctx.boundVariables ++ Γ) m m') :
    commutePotential (ctx.fill m') < commutePotential (ctx.fill m) := by
  obtain ⟨f, a, inner, hm, hm', _⟩ := hStep
  subst hm hm'
  unfold commutePotential
  apply commutePotentialAux_ctx_lt
  simp only [Nat.zero_add]
  exact Nat.lt_of_succ_le (commutePotentialAux_commute_top (evalCtxFrameDepth ctx) f a inner)

-- ─── exists_commuteNF ───────────────────────────────────────────────────
--
-- Every choreography can be reduced (by commute steps only) to a term in CommuteNF.
-- Proof: well-founded induction on commutePotential M (a natural-number measure).
-- - Base (n = 0): if no commute step fires, M is in CommuteNF.
--     Contrapositive: if a step fired at (ctx, m → m'), then commutePotential (ctx.fill m') < 0
--     (by commutePotential_decreases and commutePotential M = 0), which is impossible.
-- - Step (n = k+1): by classical case split:
--     (a) No step available → M is in CommuteNF. Done.
--     (b) Step (ctx, m, m') available → commutePotential (ctx.fill m') ≤ k (by decreases + hN).
--         Apply IH to get M'' ∈ CommuteNF reachable from ctx.fill m'.
--         Chain: M → ctx.fill m' →* M''.
lemma exists_commuteNF (D : List CProcDef) (Γ : TyCtx) (M : Choreo) :
    ∃ M', CommuteNF Γ M' ∧ ChoreoCommuteRed D Γ M M' := by
  suffices aux : ∀ n (N : Choreo), commutePotential N ≤ n →
      ∃ M', CommuteNF Γ M' ∧ ChoreoCommuteRed D Γ N M' from
    aux (commutePotential M) M (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro N hN
    refine ⟨N, ?_, ChoreoCommuteRed.base _ _⟩
    intro ⟨ctx, m, m', hNeq, hStep⟩
    have hLt : commutePotential (ctx.fill m') < commutePotential (ctx.fill m) :=
      commutePotential_decreases ctx hStep
    rw [← hNeq] at hLt
    exact absurd (Nat.lt_of_lt_of_le hLt hN) (Nat.not_lt_zero _)
  | succ k ih =>
    intro N hN
    by_cases hStep : ∃ (ctx : EvalCtx) (m m' : Choreo), N = ctx.fill m ∧ IsChoreoCommuteStep (ctx.boundVariables ++ Γ) m m'
    · obtain ⟨ctx, m, m', hNeq, hCommute⟩ := hStep
      have hLt : commutePotential (ctx.fill m') < commutePotential N := hNeq ▸ commutePotential_decreases ctx hCommute
      have hLeq : commutePotential (ctx.fill m') ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hLt hN)
      obtain ⟨M'', hNF, hRed⟩ := ih (ctx.fill m') hLeq
      have hOneStep : ChoreoCommuteRed D Γ N (ctx.fill m') := hNeq ▸
        ChoreoCommuteRed.lift Γ ctx m m'
          (ChoreoCommuteRed.step _ m m' m' hCommute (ChoreoCommuteRed.base _ m'))
      exact ⟨M'', hNF, ChoreoCommuteRed.trans _ _ _ _ hOneStep hRed⟩
    · exact ⟨N, hStep, ChoreoCommuteRed.base _ N⟩

-- ─── Auxiliary definitions and lemmas for exists_normalForm ────────────
--
-- Measure: count Val.lam constructors. App beta removes one lam; commute preserves all.

mutual
  def lambdaCount : Choreo → Nat
    | .val v          => lambdaCountVal v
    | .app v m        => lambdaCountVal v + lambdaCount m
    | .letIn _ m1 m2  => lambdaCount m1 + lambdaCount m2
    | .ite _ m m1 m2  => lambdaCount m + lambdaCount m1 + lambdaCount m2
    | .select _ _ _ m => lambdaCount m
    | .handle m h     => lambdaCount m + lambdaCountHandler h
    | .raise _ v      => lambdaCountVal v
    | .call _ _       => 0

  def lambdaCountVal : Val → Nat
    | .var _     => 0
    | .lam _ b   => 1 + lambdaCount b
    | .com _ _   => 0
    | .const _ _ => 0

  def lambdaCountHandler : CHandler → Nat
    | .mk _ _ _ effBody _ retBody => lambdaCount effBody + lambdaCount retBody
end

-- Lambda count of a frame's data (not the hole).
private def lambdaCountFrame : Frame → Nat
  -- | .appL m      => lambdaCount m
  | .appR v      => lambdaCountVal v
  | .ite _ mt me => lambdaCount mt + lambdaCount me
  | .letL _ m    => lambdaCount m
  | .handle h    => lambdaCountHandler h

private def lambdaCountAns : AnsCtx → Nat
  | .letA _ m   => lambdaCount m
  | .selA _ _ _ => 0

private def lambdaCountCtx : EvalCtx → Nat
  | .nil       => 0
  | .frame f r => lambdaCountFrame f + lambdaCountCtx r
  | .ans a r   => lambdaCountAns a + lambdaCountCtx r

-- Shift doesn't create or destroy lam constructors.
mutual
  private def lambdaCount_shift_eq_choreo : ∀ (c d : Nat) (M : Choreo),
      lambdaCount (shiftChoreo c d M) = lambdaCount M
    | c, d, .val v          => by
        simp only [shiftChoreo, lambdaCount]
        exact lambdaCount_shift_eq_val c d v
    | c, d, .app v m        => by
        simp only [shiftChoreo, lambdaCount,
                   lambdaCount_shift_eq_val c d v, lambdaCount_shift_eq_choreo c d m]
    | c, d, .letIn _ m1 m2  => by
        simp only [shiftChoreo, lambdaCount,
                   lambdaCount_shift_eq_choreo c d m1, lambdaCount_shift_eq_choreo (c + 1) d m2]
    | c, d, .ite _ m m1 m2  => by
        simp only [shiftChoreo, lambdaCount,
                   lambdaCount_shift_eq_choreo c d m, lambdaCount_shift_eq_choreo c d m1,
                   lambdaCount_shift_eq_choreo c d m2]
    | c, d, .select _ _ _ m => by
        simp only [shiftChoreo, lambdaCount, lambdaCount_shift_eq_choreo c d m]
    | c, d, .handle m h     => by
        simp only [shiftChoreo, lambdaCount,
                   lambdaCount_shift_eq_choreo c d m, lambdaCount_shift_eq_handler c d h]
    | c, d, .raise _ v      => by
        simp only [shiftChoreo, lambdaCount, lambdaCount_shift_eq_val c d v]
    | _, _, .call _ _       => rfl

  private def lambdaCount_shift_eq_val : ∀ (c d : Nat) (V : Val),
      lambdaCountVal (shiftVal c d V) = lambdaCountVal V
    | _, _, .var _     => rfl
    | c, d, .lam _ b   => by
        simp only [shiftVal, lambdaCountVal, lambdaCount_shift_eq_choreo (c + 1) d b]
    | _, _, .com _ _   => rfl
    | _, _, .const _ _ => rfl

  private def lambdaCount_shift_eq_handler : ∀ (c d : Nat) (H : CHandler),
      lambdaCountHandler (shiftCHandler c d H) = lambdaCountHandler H
    | c, d, .mk _ _ _ effBody _ retBody => by
        simp only [shiftCHandler, lambdaCountHandler,
                   lambdaCount_shift_eq_choreo (c + 2) d effBody,
                   lambdaCount_shift_eq_choreo (c + 1) d retBody]
end

-- Fill of a shifted frame has the same lambda count as fill of the original.
private lemma lambdaCountFrame_shiftFrame (c k : Nat) (f : Frame) :
    lambdaCountFrame (shiftFrame c k f) = lambdaCountFrame f := by
  cases f <;>
    simp [shiftFrame, lambdaCountFrame, lambdaCount_shift_eq_choreo,
          lambdaCount_shift_eq_val, lambdaCount_shift_eq_handler]

-- lambda count decomposes additively through fill.
private lemma lambdaCount_frame_fill (f : Frame) (m : Choreo) :
    lambdaCount (f.fill m) = lambdaCountFrame f + lambdaCount m := by
  cases f <;> simp [lambdaCount, lambdaCountFrame] <;> omega

private lemma lambdaCount_ans_fill (a : AnsCtx) (m : Choreo) :
    lambdaCount (a.fill m) = lambdaCountAns a + lambdaCount m := by
  cases a <;> simp [lambdaCount, lambdaCountAns]

private lemma lambdaCount_ctx_fill (ctx : EvalCtx) (m : Choreo) :
    lambdaCount (ctx.fill m) = lambdaCountCtx ctx + lambdaCount m := by
  induction ctx with
  | nil          => simp [EvalCtx.fill, lambdaCountCtx]
  | frame f r ih =>
      simp only [EvalCtx.fill, lambdaCountCtx, lambdaCount_frame_fill, ih]; omega
  | ans a r ih   =>
      simp only [EvalCtx.fill, lambdaCountCtx, lambdaCount_ans_fill, ih]; omega

-- A single commute step at the top level preserves lambda count.
private lemma lambdaCount_commute_top_eq (f : Frame) (a : AnsCtx) (inner : Choreo) :
    lambdaCount (a.fill ((shiftFrame 0 a.binderCount f).fill inner)) =
    lambdaCount (f.fill (a.fill inner)) := by
  rw [lambdaCount_frame_fill, lambdaCount_ans_fill,
      lambdaCount_ans_fill, lambdaCount_frame_fill,
      lambdaCountFrame_shiftFrame]
  omega

-- ChoreoCommuteRed preserves lambda count.
lemma lambdaCount_commuteRed_eq {D Γ m m' : _}
    (h : ChoreoCommuteRed D Γ m m') : lambdaCount m = lambdaCount m' := by
  induction h with
  | base _ _            => rfl
  | step _ _ _ _ hComm _ ih =>
    obtain ⟨f, a, inner, hm, hm', _⟩ := hComm
    subst hm hm'
    rw [← lambdaCount_commute_top_eq]; exact ih
  | lift _ ctx _ _ _ ih =>
    simp only [lambdaCount_ctx_fill]; omega
  | trans _ _ _ _ _ _ ih1 ih2 =>
    omega

-- App beta step strictly decreases lambda count (in any context).
lemma lambdaCount_app_step_lt (ctx : EvalCtx) (ty : Ty) (body m' : Choreo) :
    lambdaCount (ctx.fill (.letIn ty m' body)) < lambdaCount (ctx.fill (.app (.lam ty body) m')) := by
  rw [lambdaCount_ctx_fill, lambdaCount_ctx_fill]
  simp [lambdaCount, lambdaCountVal]
  omega

-- ChoreoCommuteRed lifts to ChoreoNormRed.
private lemma normRed_from_commuteRed {F} {D : List CProcDef} {Γ m m'}
    (h : ChoreoCommuteRed D Γ m m') : ChoreoNormRed F D Γ m m' := by
  induction h with
  | base _ _ => exact ChoreoNormRed.base _ _
  | step _ _ _ _ hComm _ ih =>
    obtain ⟨f, a, inner, hm, hm', hCond⟩ := hComm
    subst hm hm'
    exact ChoreoNormRed.trans _ _ _ _
      (ChoreoNormRed.normRed _ _ _ _ (ChoreoRed.commute f a inner hCond) (ChoreoNormRed.base _ _)) ih
  | lift _ ctx _ _ _ ih =>
    exact ChoreoNormRed.lift _ ctx _ _ ih
  | trans _ _ _ _ _ _ ih1 ih2 =>
    exact ChoreoNormRed.trans _ _ _ _ ih1 ih2

-- In CommuteNF, a failing NormalForm means there's an app beta redex somewhere.
-- (All .norm redexes are either app or commute; CommuteNF rules out commute.)
private lemma commuteNF_not_normalForm_has_app (F : List CEffSig) (D : List CProcDef)
    {M : Choreo} (hCNF : CommuteNF [] M) (hNF : ¬ NormalForm F D [] M) :
    ∃ (ctx : EvalCtx) (ty : Ty) (body m' : Choreo),
      M = ctx.fill (.app (.lam ty body) m') := by
  -- Unfold NormalForm: there exist ctx, Δ with M = ctx.fill Δ and ChoreoRed F D [] Δ .norm Δ'
  simp only [NormalForm, not_forall, not_not, exists_prop] at hNF
  obtain ⟨ctx, Δ, hDecomp, Δ', hRed⟩ := hNF
  -- The .norm rule is either app or commute
  cases hRed with
  | app ty body m' =>
    exact ⟨ctx, ty, body, m', hDecomp⟩
  | commute f a inner hCond =>
    exfalso
    exact hCNF ⟨ctx, f.fill (a.fill inner), a.fill ((shiftFrame 0 a.binderCount f).fill inner),
                hDecomp, f, a, inner, rfl, rfl, hCond⟩

-- ─── exists_normalForm ─────────────────────────────────────────────────
--
-- Every choreography reduces to normal form via only (commute) and (app) steps.
-- Proof: strong induction on lambdaCount (number of Val.lam constructors).
-- - Commute steps preserve lambdaCount (they only rearrange frames/contexts).
-- - Each app beta step strictly decreases lambdaCount by 1.
-- Strategy each iteration: reduce to CommuteNF (no lambda count change), then
-- fire one app beta step (decrement), repeat until NormalForm is reached.
/-- Every choreography reduces, via `ChoreoNormRed` (commute steps plus
`.norm`/app-beta steps), to a `NormalForm` — one with no `.norm`-reducible
redex left. Proved by strong induction on a decreasing `lambdaCount`
measure, alternating with `exists_commuteNF`. -/
lemma exists_normalForm:
    ∃ (M_r : Choreo), NormalForm F D [] M_r ∧ ChoreoNormRed F D [] M M_r := by
  suffices aux : ∀ n (N : Choreo), lambdaCount N ≤ n →
      ∃ M_r, NormalForm F D [] M_r ∧ ChoreoNormRed F D [] N M_r from
    aux _ M (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro N hN
    obtain ⟨N₁, hCNF, hCRed⟩ := exists_commuteNF D [] N
    have hLC : lambdaCount N = lambdaCount N₁ := lambdaCount_commuteRed_eq hCRed
    refine ⟨N₁, ?_, normRed_from_commuteRed hCRed⟩
    -- NormalForm: no .norm redex anywhere in N₁
    intro ctx Δ hDecomp ⟨Δ', hRed⟩
    cases hRed with
    | app ty body m' =>
      -- lambdaCount N₁ ≥ 1 (contains a lam), but lambdaCount N = 0 = lambdaCount N₁
      have hPos : 1 ≤ lambdaCount N₁ := by
        rw [hDecomp, lambdaCount_ctx_fill]; simp [lambdaCount, lambdaCountVal]; omega
      omega
    | commute f a inner hCond =>
      exact hCNF ⟨ctx, f.fill (a.fill inner), a.fill ((shiftFrame 0 a.binderCount f).fill inner),
                  hDecomp, f, a, inner, rfl, rfl, hCond⟩
  | succ k ih =>
    intro N hN
    obtain ⟨N₁, hCNF, hCRed⟩ := exists_commuteNF D [] N
    have hLC : lambdaCount N = lambdaCount N₁ := lambdaCount_commuteRed_eq hCRed
    by_cases hNF : NormalForm F D [] N₁
    · exact ⟨N₁, hNF, normRed_from_commuteRed hCRed⟩
    · obtain ⟨ctx, ty, body, m', hDecomp⟩ := commuteNF_not_normalForm_has_app F D hCNF hNF
      let N₂ := ctx.fill (.letIn ty m' body)
      have hDecr : lambdaCount N₂ < lambdaCount N₁ :=
        hDecomp ▸ lambdaCount_app_step_lt ctx ty body m'
      have hLeq : lambdaCount N₂ ≤ k := by omega
      obtain ⟨M_r, hNFr, hRedN₂⟩ := ih N₂ hLeq
      refine ⟨M_r, hNFr, ?_⟩
      -- Chain: N →*_commute N₁ →_app N₂ →*_norm M_r
      have hN₁_N₂ : ChoreoNormRed F D [] N₁ N₂ := hDecomp ▸
        ChoreoNormRed.lift _ ctx _ _ (ChoreoNormRed.normRed _ _ _ _
          (ChoreoRed.app ty body m') (ChoreoNormRed.base _ _))
      exact ChoreoNormRed.trans _ _ _ _
              (ChoreoNormRed.trans _ _ _ _ (normRed_from_commuteRed hCRed) hN₁_N₂) hRedN₂

-- ─── pn monotonicity under Γ-extension ───────────────────────────────────────
--
-- pnChoreo/pnVal/pnCHandler only ever grow when the type context is extended at the
-- end: an out-of-range .var lookup contributes ∅, so appending more entries can only
-- reveal *more* participants, never fewer. Uses def + equation-style structural
-- recursion (mutual) to work around the mutual inductive induction-tactic restriction.

-- Specialization at Γ = []: participants derived at the "empty" context are always
-- valid at any richer context (used to bridge RedexAt/NormalForm facts, which are
-- stated at Γ = [] throughout, into a deeper, correctly-scoped position).

-- ─── Auxiliary lemmas for Choreo.TypedC.next_step_eff ────────────────────────────────

end Choreff
