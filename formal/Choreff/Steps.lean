import Choreff.Choreo.Properties
import Choreff.Projection.Properties
import Choreff.Prophecy

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val Choreo CHandler ChoreoRed ChoreoNormRed ChoreoCommuteRed IsChoreoCommuteStep ChoreoStep Steppable SteppableAll CLabel shiftFrame shiftAnsCtx shiftEvalCtx shiftCHandler shiftChoreo shiftVal)
open Network  (Proc Handler ProcRed ProcStep PLabel substProc substVal substBrs substPNamesProc substHandler NetStep NetStepSilent_Star)
open Projection (ProphecyRed ProphecyProcRed ProphecyProcRed_Refl ProphecyStep DegenerateCtx DegenerateHdlCtx DegenerateFrame)

-- ─── Definitions ─────────────────────────────────────────────────────────────

def pnLbl : CLabel → Finset PName
  | .norm => ∅
  | .com p q => {p, q}
  | .sel p q _ => {p, q}
  | .parts ps => ps

def normalForm (F : List CEffSig) (D : List CProcDef) (Γ : TyCtx) (M : Choreo) : Prop :=
  ∀ (ctx: EvalCtx) (Δ: Choreo),
    M = ctx.fill Δ →
    -- Δ is not a (commute) or (app) redex
    ¬ (∃ M', Choreo.ChoreoRed F D (ctx.boundVariables ++ Γ) Δ .norm M')

def maximalCtx (M : Choreo) (Γ : TyCtx) (ctx : EvalCtx) (p : PName) (M' : Choreo) : Prop :=
  M = ctx.fill M' ∧
  p ∈ pnChoreo Γ M' ∧
  ¬ (∃ (f: Frame) (M'': Choreo), M' = f.fill M'')
  ∧ ¬ (∃ (a: AnsCtx) (M'': Choreo), M' = a.fill M'' ∧ p ∉ a.pn Γ)

def commuteNormalForm (M : Choreo) (Γ : TyCtx) (p : PName) : Prop :=
  ∀ (ctx: EvalCtx) (M': Choreo),
    maximalCtx M Γ ctx p M' →
    ∃ (as: List AnsCtx) (fs: List Frame),
    -- ctx = as[fs]
    ctx = as.foldr (fun a acc => .ans a acc) (fs.foldr (fun f acc => .frame f acc) .nil)

-- Global commute-normal form (process-independent):
-- M is in commuteNF Γ if no commute step fires anywhere in M, under any eval context.
-- Unlike commuteNormalForm, this makes no reference to a specific process p.
def commuteNF (Γ : TyCtx) (M : Choreo) : Prop :=
  ¬ ∃ (ctx : EvalCtx) (m m' : Choreo),
    M = ctx.fill m ∧ IsChoreoCommuteStep (ctx.boundVariables ++ Γ) m m'

inductive redexAt (F: List CEffSig) (D: List CProcDef) (Γ : TyCtx) (p : PName) : Choreo → Prop where
  | norm (Δ : Choreo) (Δ' : Choreo) (hRed : ChoreoRed F D Γ Δ .norm Δ')
    : redexAt F D Γ p Δ
  | step (Δ : Choreo) (Δ' : Choreo) (lbl: CLabel) (hRed : ChoreoRed F D Γ Δ lbl Δ') (hp : p ∈ pnLbl lbl)
    : redexAt F D Γ p Δ
  -- | recv (q : PName) (M: Choreo) (hpq: p ≠ q)
  --   : redexAt F D Γ p (.app (.val (.com q p)) M)
  | letIn (t : Ty) (M1 M2: Choreo) (hp : p ∈ pnTy t \ (pnChoreo Γ M1))
    : redexAt F D Γ p (.letIn t M1 M2)
  | ite (p' : PName) (M M1 M2: Choreo) (hp : p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M)
    : redexAt F D Γ p (.ite p' M M1 M2)
  | handle (M: Choreo) (H: CHandler) (hp : p ∈ pnCHandler Γ H \ pnChoreo Γ M)
    : redexAt F D Γ p (.handle M H)
  | app_raise (m2 : Choreo) (H : CHandler) (ctx : EvalCtx) (sig : CEffSig)
    (hSig : sig ∈ F) (hSigName : sig.name = H.eff.name)
    (hSteppable : SteppableAll H.eff.params Γ ctx)
    (hNotBound : H.eff ∉ ctx.boundHandlers)
    (hp : p ∈ H.eff.params.toFinset \ pnChoreo (ctx.boundVariables ++ Γ) m2)
    : redexAt F D Γ p (.handle (ctx.fill (.app (.val (.raise H.eff)) m2)) H)
  | app_com_recv (q : PName) (m2 : Choreo) (hp : p ∉ pnChoreo Γ m2)
    : redexAt F D Γ p (.app (.val (.com q p)) m2)
  -- (∃ (Δ' : Choreo), ChoreoNormRed F D Γ Δ Δ')
  -- ∨ ∃ (Δ' : Choreo) (ps: Finset PName), ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ p ∈ ps
  -- ∨ ∃ (q: PName) (M: Choreo), Δ = .app (.val (.com q p)) M                -- Might not need this case; could be deleted later
  -- ∨ ∃ (M M1 M2: Choreo), Δ = .ite M M1 M2 ∧ p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M
  -- ∨ ∃ (M: Choreo) (H: CHandler), Δ = .handle M H ∧ p ∈ pnCHandler Γ H \ pnChoreo Γ M


-- semiANF M: every app subterm in M has a value in function position
def semiANF : Choreo → Prop
  | .val _          => True
  | .app m1 m2      => (∃ v, m1 = .val v) ∧ semiANF m2
  | .letIn _ m1 m2  => semiANF m1 ∧ semiANF m2
  | .ite _ m0 m1 m2 => semiANF m0 ∧ semiANF m1 ∧ semiANF m2
  | .select _ _ _ m => semiANF m
  | .handle m _     => semiANF m
  | .call _ _       => True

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
private def commutePotentialAux (n : Nat) : Choreo → Nat
  | .val _           => 0
  | .app m1 m2       => commutePotentialAux (n + 1) m1 + commutePotentialAux (n + 1) m2
  | .letIn _ m1 m2   => n + commutePotentialAux (n + 1) m1 + commutePotentialAux n m2
  | .ite _ m _ _     => commutePotentialAux (n + 1) m   -- branches are not in eval position
  | .select _ _ _ m  => n + commutePotentialAux n m
  | .handle m _      => commutePotentialAux (n + 1) m
  | .call _ _        => 0

private def commutePotential (M : Choreo) : Nat := commutePotentialAux 0 M

-- ─── Auxiliary lemmas for commutePotential_decreases ─────────────────────────

-- shiftChoreo does not change commutePotentialAux (potential ignores term content).
-- Uses def + equation-style structural recursion to work around mutual inductive restriction.
private def commutePotentialAux_shift : ∀ (n c d : Nat) (M : Choreo),
    commutePotentialAux n (shiftChoreo c d M) = commutePotentialAux n M
  | n, c, d, .val _            => rfl
  | n, c, d, .app m1 m2        => by
      simp only [shiftChoreo, commutePotentialAux,
                 commutePotentialAux_shift (n + 1) c d m1,
                 commutePotentialAux_shift (n + 1) c d m2]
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
  | _, _, _, .call _ _         => rfl

-- Shifting a frame's content does not change the commute potential of its fill.
private lemma commutePotentialAux_frame_fill_shift (n k : Nat) (f : Frame) (m : Choreo) :
    commutePotentialAux n ((shiftFrame 0 k f).fill m) = commutePotentialAux n (f.fill m) := by
  cases f <;> simp only [shiftFrame, commutePotentialAux, commutePotentialAux_shift]

-- commutePotentialAux is monotone in the depth parameter.
private def commutePotentialAux_mono : ∀ (n : Nat) (M : Choreo),
    commutePotentialAux n M ≤ commutePotentialAux (n + 1) M
  | _, .val _           => le_refl _
  | n, .app m1 m2       => by
      simp only [commutePotentialAux]
      exact Nat.add_le_add (commutePotentialAux_mono (n + 1) m1) (commutePotentialAux_mono (n + 1) m2)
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
private lemma commutePotential_decreases
    {Γ : TyCtx} {m m' : Choreo} (ctx : EvalCtx)
    (hStep : IsChoreoCommuteStep (ctx.boundVariables ++ Γ) m m') :
    commutePotential (ctx.fill m') < commutePotential (ctx.fill m) := by
  obtain ⟨f, a, inner, hm, hm', _⟩ := hStep
  subst hm hm'
  unfold commutePotential
  apply commutePotentialAux_ctx_lt
  simp only [Nat.zero_add]
  exact Nat.lt_of_succ_le (commutePotentialAux_commute_top (evalCtxFrameDepth ctx) f a inner)

-- ─── lem_existenceCommuteNF ───────────────────────────────────────────────────
--
-- Every choreography can be reduced (by commute steps only) to a term in commuteNF.
-- Proof: well-founded induction on commutePotential M (a natural-number measure).
-- - Base (n = 0): if no commute step fires, M is in commuteNF.
--     Contrapositive: if a step fired at (ctx, m → m'), then commutePotential (ctx.fill m') < 0
--     (by commutePotential_decreases and commutePotential M = 0), which is impossible.
-- - Step (n = k+1): by classical case split:
--     (a) No step available → M is in commuteNF. Done.
--     (b) Step (ctx, m, m') available → commutePotential (ctx.fill m') ≤ k (by decreases + hN).
--         Apply IH to get M'' ∈ commuteNF reachable from ctx.fill m'.
--         Chain: M → ctx.fill m' →* M''.
theorem lem_existenceCommuteNF (D : List CProcDef) (Γ : TyCtx) (M : Choreo) :
    ∃ M', commuteNF Γ M' ∧ ChoreoCommuteRed D Γ M M' := by
  suffices aux : ∀ n (N : Choreo), commutePotential N ≤ n →
      ∃ M', commuteNF Γ M' ∧ ChoreoCommuteRed D Γ N M' from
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

-- ─── Auxiliary definitions and lemmas for lem_existenceNormalForm ────────────
--
-- Measure: count Val.lam constructors. App beta removes one lam; commute preserves all.

mutual
  private def lambdaCount : Choreo → Nat
    | .val v          => lambdaCountVal v
    | .app m1 m2      => lambdaCount m1 + lambdaCount m2
    | .letIn _ m1 m2  => lambdaCount m1 + lambdaCount m2
    | .ite _ m m1 m2  => lambdaCount m + lambdaCount m1 + lambdaCount m2
    | .select _ _ _ m => lambdaCount m
    | .handle m h     => lambdaCount m + lambdaCountHandler h
    | .call _ _       => 0

  private def lambdaCountVal : Val → Nat
    | .var _     => 0
    | .lam _ b   => 1 + lambdaCount b
    | .com _ _   => 0
    | .const _ _ => 0
    | .raise _   => 0

  private def lambdaCountHandler : CHandler → Nat
    | .mk _ _ _ effBody _ retBody => lambdaCount effBody + lambdaCount retBody
end

-- Lambda count of a frame's data (not the hole).
private def lambdaCountFrame : Frame → Nat
  | .appL m      => lambdaCount m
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
    | c, d, .app m1 m2      => by
        simp only [shiftChoreo, lambdaCount,
                   lambdaCount_shift_eq_choreo c d m1, lambdaCount_shift_eq_choreo c d m2]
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
    | _, _, .call _ _       => rfl

  private def lambdaCount_shift_eq_val : ∀ (c d : Nat) (V : Val),
      lambdaCountVal (shiftVal c d V) = lambdaCountVal V
    | _, _, .var _     => rfl
    | c, d, .lam _ b   => by
        simp only [shiftVal, lambdaCountVal, lambdaCount_shift_eq_choreo (c + 1) d b]
    | _, _, .com _ _   => rfl
    | _, _, .const _ _ => rfl
    | _, _, .raise _   => rfl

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
private lemma lambdaCount_commuteRed_eq {D Γ m m' : _}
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
private lemma lambdaCount_app_step_lt (ctx : EvalCtx) (ty : Ty) (body m' : Choreo) :
    lambdaCount (ctx.fill (.letIn ty m' body)) < lambdaCount (ctx.fill (.app (.val (.lam ty body)) m')) := by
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

-- In commuteNF, a failing normalForm means there's an app beta redex somewhere.
-- (All .norm redexes are either app or commute; commuteNF rules out commute.)
private lemma commuteNF_not_normalForm_has_app (F : List CEffSig) (D : List CProcDef)
    {M : Choreo} (hCNF : commuteNF [] M) (hNF : ¬ normalForm F D [] M) :
    ∃ (ctx : EvalCtx) (ty : Ty) (body m' : Choreo),
      M = ctx.fill (.app (.val (.lam ty body)) m') := by
  -- Unfold normalForm: there exist ctx, Δ with M = ctx.fill Δ and ChoreoRed F D [] Δ .norm Δ'
  simp only [normalForm, not_forall, not_not, exists_prop] at hNF
  obtain ⟨ctx, Δ, hDecomp, Δ', hRed⟩ := hNF
  -- The .norm rule is either app or commute
  cases hRed with
  | app ty body m' =>
    exact ⟨ctx, ty, body, m', hDecomp⟩
  | commute f a inner hCond =>
    exfalso
    exact hCNF ⟨ctx, f.fill (a.fill inner), a.fill ((shiftFrame 0 a.binderCount f).fill inner),
                hDecomp, f, a, inner, rfl, rfl, hCond⟩

-- ─── lem_existenceNormalForm ─────────────────────────────────────────────────
--
-- Every choreography reduces to normal form via only (commute) and (app) steps.
-- Proof: strong induction on lambdaCount (number of Val.lam constructors).
-- - Commute steps preserve lambdaCount (they only rearrange frames/contexts).
-- - Each app beta step strictly decreases lambdaCount by 1.
-- Strategy each iteration: reduce to commuteNF (no lambda count change), then
-- fire one app beta step (decrement), repeat until normalForm is reached.
theorem lem_existenceNormalForm:
    ∃ (M_r : Choreo), normalForm F D [] M_r ∧ ChoreoNormRed F D [] M M_r := by
  suffices aux : ∀ n (N : Choreo), lambdaCount N ≤ n →
      ∃ M_r, normalForm F D [] M_r ∧ ChoreoNormRed F D [] N M_r from
    aux _ M (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro N hN
    obtain ⟨N₁, hCNF, hCRed⟩ := lem_existenceCommuteNF D [] N
    have hLC : lambdaCount N = lambdaCount N₁ := lambdaCount_commuteRed_eq hCRed
    refine ⟨N₁, ?_, normRed_from_commuteRed hCRed⟩
    -- normalForm: no .norm redex anywhere in N₁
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
    obtain ⟨N₁, hCNF, hCRed⟩ := lem_existenceCommuteNF D [] N
    have hLC : lambdaCount N = lambdaCount N₁ := lambdaCount_commuteRed_eq hCRed
    by_cases hNF : normalForm F D [] N₁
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
mutual
private def pnChoreo_mono : ∀ (Γ Γ' : TyCtx) (M : Choreo),
    pnChoreo Γ M ⊆ pnChoreo (Γ ++ Γ') M
  | Γ, Γ', .val v => pnVal_mono Γ Γ' v
  | Γ, Γ', .app m1 m2 => by
      simp only [pnChoreo]
      gcongr
      · exact pnChoreo_mono Γ Γ' m1
      · exact pnChoreo_mono Γ Γ' m2
  | Γ, Γ', .letIn t m1 m2 => by
      simp only [pnChoreo, ← List.cons_append]
      gcongr
      · exact pnChoreo_mono Γ Γ' m1
      · exact pnChoreo_mono (t :: Γ) Γ' m2
  | Γ, Γ', .ite p m1 m2 m3 => by
      simp only [pnChoreo]
      gcongr
      · exact pnChoreo_mono Γ Γ' m1
      · exact pnChoreo_mono Γ Γ' m2
      · exact pnChoreo_mono Γ Γ' m3
  | Γ, Γ', .select p q l m => by
      simp only [pnChoreo]
      gcongr
      exact pnChoreo_mono Γ Γ' m
  | Γ, Γ', .handle m h => by
      simp only [pnChoreo]
      gcongr
      · exact pnChoreo_mono Γ Γ' m
      · exact pnCHandler_mono Γ Γ' h
  | _, _, .call _ _ => by simp [pnChoreo]

private def pnVal_mono : ∀ (Γ Γ' : TyCtx) (v : Val),
    pnVal Γ v ⊆ pnVal (Γ ++ Γ') v
  | Γ, Γ', .var i => by
      simp only [pnVal]
      cases hi : Γ[i]? with
      | none => simp
      | some t =>
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi]
  | Γ, Γ', .lam t body => by
      simp only [pnVal, ← List.cons_append]
      gcongr
      exact pnChoreo_mono (t :: Γ) Γ' body
  | _, _, .com _ _ => by simp [pnVal]
  | _, _, .const _ _ => by simp [pnVal]
  | _, _, .raise _ => by simp [pnVal]

private def pnCHandler_mono : ∀ (Γ Γ' : TyCtx) (h : CHandler),
    pnCHandler Γ h ⊆ pnCHandler (Γ ++ Γ') h
  | Γ, Γ', .mk eff tx tk body_eff tr body_ret => by
      simp only [pnCHandler, ← List.cons_append]
      gcongr
      · exact pnChoreo_mono (tk :: tx :: Γ) Γ' body_eff
      · exact pnChoreo_mono (tr :: Γ) Γ' body_ret
end

-- Specialization at Γ = []: participants derived at the "empty" context are always
-- valid at any richer context (used to bridge redexAt/normalForm facts, which are
-- stated at Γ = [] throughout, into a deeper, correctly-scoped position).
private lemma pnChoreo_mono_nil (Γ : TyCtx) (M : Choreo) :
    pnChoreo [] M ⊆ pnChoreo Γ M := by
  simpa using pnChoreo_mono [] Γ M

-- ─── Auxiliary lemmas for lem_chorNextStepEff ────────────────────────────────

-- pn of raise eff is a subset of pn of any ctx[raise eff v]
private lemma lem_pn_raise_sub_pnChoreo
    (Γ : TyCtx) (ctx : EvalCtx) (eff : Effect) (m' : Choreo) :
    eff.params.toFinset ⊆ pnChoreo Γ (ctx.fill (.app (.val (.raise eff)) m')) := by
  apply Finset.Subset.trans _ (Choreo.evalCtx_fill_pn Γ ctx _).2.2
  simp only [pnChoreo, pnVal, Choreo.pnEff]
  exact Finset.subset_union_left

-- If TypedC (.handle body H) and h.eff.params ⊆ pnChoreo body, then h.eff.params ⊆ H.eff.params
private lemma lem_inner_handle_pctx_sub {h : CHandler}
    -- (F : List CEffSig) (D : List CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    -- (h H : CHandler) (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect) (body : Choreo)
    (hTy : TypedC F D Θ Γ (.handle body H) τ ē)
    (hSub : h.eff.params.toFinset ⊆ pnChoreo Γ body) :
    h.eff.params.toFinset ⊆ H.eff.params.toFinset := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBody⟩ :=
    Choreo.lem_inv_handle hWFF hWFD hΓ hTy
  exact Finset.Subset.trans hSub (Choreo.lem_pn_in_pctx hWFF hWFD hBody).1

-- Contexts built entirely of Frame layers (no AnsCtx)
private inductive OnlyFrames : EvalCtx → Prop where
  | nil  : OnlyFrames .nil
  | frame : OnlyFrames rest → OnlyFrames (.frame f rest)

private lemma steppable_onlyFrames {ctx : EvalCtx} (hOF : OnlyFrames ctx) (p : PName) (Γ : TyCtx) :
    Steppable p Γ ctx := by
  induction hOF with
  | nil => exact Steppable.hole p Γ
  | frame _ ih => exact Steppable.frame p Γ _ _ ih

private lemma onlyFrames_boundVariables {ctx : EvalCtx} (hOF : OnlyFrames ctx) :
    ctx.boundVariables = [] := by
  induction hOF with
  | nil => rfl
  | frame _ ih => simp [EvalCtx.boundVariables, ih]

-- Structural decomposition for the raise-in-handle case:
-- Given ctx[raise h.eff v] with Steppable p and h.eff ∉ boundHandlers, one of:
--   A. SteppableAll h.eff.params [] ctx  (handle rule can fire)
--   B. ctx = .ans a rest  (outer commute with Frame.handle h fires on the whole term)
--   C. outer[f[a[inner]]] = ctx[raise_v]  with OnlyFrames outer  (inner commute fires)
private lemma lem_raise_ctx_decomp
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (h : CHandler) (m' : Choreo) (p : PName) (hp : p ∈ h.eff.params.toFinset) :
    ∀ (ctx : EvalCtx) (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect),
      (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      TypedC F D Θ Γ (ctx.fill (.app (.val (.raise h.eff)) m')) τ ē →
      Steppable p Γ ctx →
      h.eff ∉ ctx.boundHandlers →
      SteppableAll h.eff.params Γ ctx ∨
      (∃ (a : AnsCtx) (rest : EvalCtx),
        ctx = .ans a rest ∧ ¬(h.eff.params.toFinset ⊆ a.pn Γ)) ∨
      (∃ (outer : EvalCtx) (f : Frame) (a : AnsCtx) (inner : Choreo),
        OnlyFrames outer ∧
        outer.fill (f.fill (a.fill inner)) =
          ctx.fill (.app (.val (.raise h.eff)) m') ∧
        ¬(∃ H, f = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.pn Γ)) := by
  intro ctx
  induction ctx with
  | nil =>
    intro _ _ _ _ _ _ _ _
    left; intro q _; exact Steppable.hole q _
  | frame f rest ih =>
    intro Θ Γ τ ē hΓ hTy hSteppable hBh
    have hSteppableRest : Steppable p Γ rest := by
      cases hSteppable with | frame => assumption
    have hBhRest : h.eff ∉ rest.boundHandlers := by
      cases f with
      | handle H =>
        simp only [EvalCtx.boundHandlers, List.mem_append, List.mem_singleton, not_or] at hBh
        exact fun hmem => hBh.1 hmem
      | appL _ | appR _ | ite _ _ _ | letL _ _ => exact hBh
    obtain ⟨Θ', τ', ē', hTyRest⟩ : ∃ Θ' τ' ē',
        TypedC F D Θ' Γ (rest.fill (.app (.val (.raise h.eff)) m')) τ' ē' := by
      cases f with
      | appL m2 =>
        obtain ⟨_, _, hm1, _⟩ := Choreo.lem_inv_app hWFF hWFD hΓ hTy
        exact ⟨Θ, _, _, hm1⟩
      | appR v' =>
        obtain ⟨_, _, _, hm2⟩ := Choreo.lem_inv_app hWFF hWFD hΓ hTy
        exact ⟨Θ, _, _, hm2⟩
      | ite p' mt me =>
        obtain ⟨_, hm, _, _⟩ := Choreo.lem_inv_ite hTy
        exact ⟨Θ, _, _, hm⟩
      | letL t' m2 =>
        obtain ⟨_, _, hm, _⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hTy
        exact ⟨Θ, _, _, hm⟩
      | handle H =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩ :=
          Choreo.lem_inv_handle hWFF hWFD hΓ hTy
        exact ⟨H.eff.params.toFinset, _, _, hm⟩
    rcases ih Θ' Γ τ' ē' hΓ hTyRest hSteppableRest hBhRest with
      hSAC | ⟨a, rest_inner, hrfl, hNotSub⟩ | ⟨outer, f', a, inner, hOF, hDecomp', hCond'⟩
    · -- Case A: SteppableAll rest → SteppableAll (.frame f rest)
      left; intro q hq; exact Steppable.frame q Γ f rest (hSAC q hq)
    · -- Case B (from IH): rest = .ans a rest_inner → produce Case C
      subst hrfl
      right; right
      refine ⟨.nil, f, a, rest_inner.fill (.app (.val (.raise h.eff)) m'),
              OnlyFrames.nil, ?_, ?_⟩
      · simp [EvalCtx.fill, AnsCtx.fill]
      · rintro ⟨H, hfH, hHSub⟩
        apply hNotSub
        apply Finset.Subset.trans _ hHSub
        apply lem_inner_handle_pctx_sub hWFF hWFD hΓ
        · rw [hfH] at hTy; exact hTy
        · exact lem_pn_raise_sub_pnChoreo Γ (.ans a rest_inner) h.eff m'
    · -- Case C (from IH): prepend f to outer
      right; right
      exact ⟨.frame f outer, f', a, inner, OnlyFrames.frame hOF,
             by simp [EvalCtx.fill, hDecomp'], hCond'⟩
  | ans a rest _ =>
    intro _ Γ _ _ _ _ hSteppable _
    have hPnA : p ∉ a.pn Γ := by
      cases hSteppable with | ans _ _ _ hPn => exact hPn
    right; left
    exact ⟨a, rest, rfl, fun hSub => hPnA (hSub hp)⟩

-- Condition for a stack of answering contexts: each a.pn is checked at the context
-- accumulated by outer letA binders, going outermost-first.
private def AnsCtxsOK (p : PName) (Γ : TyCtx) : List AnsCtx → Prop
  | []         => True
  | a :: rest  => p ∉ a.pn Γ ∧ AnsCtxsOK p (a.binders ++ Γ) rest

-- -- lem_chorNextStepEff (Next Step with Effects)
-- -- Let M be a closed choreography with Θ ; [] ⊢ M : τ | ē and p ∈ pnChoreo [] M.
-- -- Then one of the following holds:
-- --   (1) M = ℰ[Δ] for some ℰ, Δ where Δ is a redex at p and ℰ is steppable at p, or
-- --   (2) M = 𝒜₁[𝒜₂[…[V]…]] for a stack of answering contexts where V is a value and p ∉ pn(𝒜⋆), or
-- --   (3) M = ℰ[raise_{F(p̄)} V] for some ℰ where p̄ are steppable in ℰ, F(p̄) ∈ ē, and F(p̄) ∉ ℰ.boundHandlers.
theorem lem_chorNextStepEff
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hΓ :∀ t ∈ Γ, Choreo.TyEffNodup t)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (ē : List Effect) (p: PName)
    (hM : TypedC F D Θ Γ M τ ē)
    (hp : p ∈ pnChoreo Γ M)
    (hSANF : semiANF M) :
    -- Case 1: M decomposes as ℰ[Δ] where Δ is a redex at p
    (∃ (ctx : EvalCtx) (Δ : Choreo),
        Steppable p Γ ctx ∧
        redexAt F D (ctx.boundVariables ++ Γ) p Δ ∧
        ctx.fill Δ = M) ∨
    -- Case 2: M is a handled value (stack of answering contexts around a value)
    (∃ (ansCtxs : List AnsCtx) (v : Val),
        AnsCtxsOK p Γ ansCtxs ∧
        ansCtxs.foldr (fun a acc => a.fill acc) (.val v) = M) ∨
    -- Case 3: M decomposes as ℰ[raise eff M']
    -- The raise's argument M' is either already a value, or p takes no part in it.
    -- (Both are needed: p may be blocked on another participant still evaluating M',
    -- but then p ∉ pn(M').  This disjunction is what lets the `handle` case below
    -- conclude without recursing into M'.)
    (∃ (ctx : EvalCtx) (eff : Effect) (M' : Choreo),
        Steppable p Γ ctx ∧
        eff ∈ ē ∧
        eff ∉ ctx.boundHandlers ∧
        ((∃ v : Val, M' = .val v) ∨ p ∉ pnChoreo (ctx.boundVariables ++ Γ) M') ∧
        ctx.fill (.app (.val (.raise eff)) M') = M) ∨
    -- Case 4: M = ℰ[.var i] for some steppable ℰ (stuck at a free variable with p ∈ pnTy(Γ[j]))
    (∃ (ctx : EvalCtx) (j : Nat),
        Steppable p Γ ctx ∧
        j < Γ.length ∧
        p ∈ pnVal (ctx.boundVariables ++ Γ) (.var (ctx.boundVariables.length + j)) ∧
        ctx.fill (.val (.var (ctx.boundVariables.length + j))) = M)
        := by
    -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
  cases M with
  | val v => exact Or.inr (Or.inl ⟨[], v, trivial, rfl⟩)
  | call f ps =>
    -- Notice p ∈ ps because we assumed p ∈ pn(M).
    -- Hence M = ctx [Δ] where ctx = • and Δ = M.
    have hPinPs : p ∈ ps := by
      simp [pnChoreo] at hp
      exact hp
    rcases Choreo.lem_inv_call hWFD hM with ⟨qs, M, τ', ē', hDef, hLen, hNodup, hTySub, hEffSub⟩
    exact Or.inl ⟨EvalCtx.nil, .call f ps, by simp [Steppable.hole], redexAt.step _ _ _ (ChoreoRed.def_ f _ _ _ _ _ hDef hLen hNodup) (by simp [pnLbl, hPinPs]), by simp [EvalCtx.fill]⟩
  | select q r l m =>
    -- 1. If p is q or r, then M = ctx [Δ] where ctx = • and Δ = M.
    -- 2. Otherwise, by the inductive hypothesis, we have three cases:
    --   (a) m = ctx [Δ] where Δ is a redex at p, so M = sel q r l (ctx [Δ]) = (sel q r l ctx) [Δ].
    --   (b) m = 𝒜₁[𝒜₂[…[v]…]] where p ∉ pn(𝒜⋆), so M = sel q r l (𝒜₁[𝒜₂[…[v]…]]).
    --   (c) m = ctx [raise V] where p is steppable in ctx, F(p̄) ∈ ē, and F(p̄) ∉ ctx.boundHandlers,
    --       so M = sel q r l (ctx [raise V]) = (sel q r l ctx) [raise V].
    by_cases hpr : p = q ∨ p = r
    · -- Case 1: p is q or r, so M = ctx [Δ] where ctx = • and Δ = M.
      exact Or.inl ⟨EvalCtx.nil, .select q r l m, by simp [Steppable.hole], redexAt.step _ _ _ (ChoreoRed.select q r l m) (by simp [pnLbl, hpr]), by simp [EvalCtx.fill]⟩
    · -- Case 2: p is not q or r, so we apply the inductive hypothesis to m.
      simp [pnChoreo] at hp
      have hpn := (Choreo.lem_pn_in_pctx hWFF hWFD hM).1
      simp [pnChoreo] at hpn
      obtain ⟨hq, hr, hm⟩ := Choreo.lem_inv_sel hM
      rw [not_or] at hpr
      simp [hpr] at hp
      have hInd := lem_chorNextStepEff F D hWFF hWFD hΓ Θ m τ ē p hm hp hSANF
      match hInd with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.ans (AnsCtx.selA q r l) ctx, Δ, Steppable.ans _ _ _ _ (by simp [AnsCtx.pn, hpr]) hSteppable, hRedex, by simp [EvalCtx.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v, hPn, hDecomp⟩) =>
        exact Or.inr (Or.inl ⟨(AnsCtx.selA q r l) :: ansCtxs, v, ⟨by simp [AnsCtx.pn, hpr], hPn⟩, by simp [hDecomp]⟩)
      | .inr (.inr (.inl ⟨ctx, eff, v, hSteppable, hEff, hBh, hDisj, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.ans (AnsCtx.selA q r l) ctx, eff, v, Steppable.ans _ _ _ _ (by simp [AnsCtx.pn, hpr]) hSteppable, hEff, hBh,
          by simpa [EvalCtx.boundVariables] using hDisj,
          by simp [EvalCtx.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.ans (AnsCtx.selA q r l) ctx, i,
          Steppable.ans _ _ _ _ (by simp [AnsCtx.pn, hpr]) hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, EvalCtx.boundVariables, hDecomp]⟩))
  | letIn t m1 m2 =>
    obtain ⟨_, hWFt, hm1ty, hm2ty⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hM
    simp only [semiANF] at hSANF
    by_cases hpm1 : p ∈ pnChoreo Γ m1
    · have hInd := lem_chorNextStepEff F D hWFF hWFD hΓ Θ m1 t ē p hm1ty hpm1 hSANF.1
      match hInd with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.letL t m2) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                      by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v, hPn, hDecomp⟩) =>
        by_cases ha : ansCtxs = []
        · simp only [ha, List.foldr] at hDecomp
          have hpInV : p ∈ pnVal Γ v := by rw [← hDecomp] at hpm1; simpa [pnChoreo] using hpm1
          exact Or.inl ⟨EvalCtx.nil, .letIn t m1 m2, Steppable.hole _ _,
                        hDecomp ▸ redexAt.step _ _ _ (ChoreoRed.letVal t v m2) (by simp [pnLbl, hpInV, EvalCtx.boundVariables]),
                        by simp [EvalCtx.fill]⟩
        · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ a.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.letL t m2 = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.pn Γ) :=
            fun ⟨H, hh, _⟩ => by simp at hh
          exact Or.inl ⟨EvalCtx.nil, .letIn t m1 m2, Steppable.hole _ _,
                        hDecomp ▸ redexAt.norm _ _ (ChoreoRed.commute (Frame.letL t m2) a _ hNonHandle),
                        by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ctx, eff, v, hSteppable, hEff, hBh, hDisj, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.letL t m2) ctx, eff, v,
                               Steppable.frame _ _ _ _ hSteppable, hEff,
                               by simp [EvalCtx.boundHandlers]; exact hBh,
                               by simpa [EvalCtx.boundVariables] using hDisj,
                               by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.letL t m2) ctx, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables, hDecomp]⟩))
    · simp [pnChoreo, hpm1] at hp
      have hInd := lem_chorNextStepEff F D hWFF hWFD (by simp; exact ⟨hWFt, hΓ⟩) Θ m2 τ ē p hm2ty
      -- hp : p ∈ pnTy t ∪ pnChoreo (t :: Γ) m2
      -- hInd : p ∈ pnChoreo (t :: Γ) m2 → (4 IH cases for m2 at context t :: Γ)
      by_cases hpt : p ∈ pnTy t
      · -- p ∈ pnTy t
        exact Or.inl ⟨EvalCtx.nil, .letIn t m1 m2, Steppable.hole _ _,
          redexAt.letIn t m1 m2 (by simp [EvalCtx.boundVariables, hpt, hpm1]),
          by simp [EvalCtx.fill]⟩
      · -- p ∉ pnTy t → p ∈ pnChoreo (t :: Γ) m2 (from hp)
        simp only [hpt, false_or] at hp
        match hInd hp hSANF.2 with
        | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
          -- simp [EvalCtx.boundVariables] at hSteppable
          exact Or.inl ⟨EvalCtx.ans (AnsCtx.letA t m1) ctx, Δ,
            Steppable.ans _ _ _ _ (by simp [AnsCtx.pn, hpt, hpm1]) hSteppable,
            by simp [EvalCtx.boundVariables]; exact hRedex,
            by simp [EvalCtx.fill, hDecomp]⟩
        | .inr (.inl ⟨ansCtxs, v, hPn, hDecomp⟩) =>
          -- m2 = foldr fill (val v) ansCtxs with AnsCtxsOK p (t :: Γ) ansCtxs
          -- p ∉ pnTy t ✓ and p ∉ pnChoreo Γ m1 ✓ → p ∉ (letA t m1).pn Γ → AnsCtxsOK p Γ (letA t m1 :: ansCtxs)
          exact Or.inr (Or.inl ⟨(AnsCtx.letA t m1) :: ansCtxs, v,
            ⟨by simp only [AnsCtx.pn, Finset.mem_union, not_or]; exact ⟨hpt, hpm1⟩, hPn⟩,
            by simp [AnsCtx.fill, hDecomp]⟩)
        | .inr (.inr (.inl ⟨ctx, eff, v, hStep, hEff, hBH, hDisj, hFill⟩)) =>
          -- m2 = ctx.fill (raise eff v); wrap with (.ans (.letA t m1) ctx)
          -- p ∉ pnTy t ✓ and p ∉ pnChoreo Γ m1 ✓ → p ∉ (letA t m1).pn Γ → Steppable.ans OK
          exact Or.inr (Or.inr (Or.inl ⟨.ans (.letA t m1) ctx, eff, v,
            Steppable.ans _ _ _ _ (by simp only [AnsCtx.pn, Finset.mem_union, not_or]; exact ⟨hpt, hpm1⟩)
              hStep,
            hEff,
            by simp only [EvalCtx.boundHandlers]; exact hBH,
            by simpa [EvalCtx.boundVariables] using hDisj,
            by simp [EvalCtx.fill, AnsCtx.fill, hFill]⟩))
        | .inr (.inr (.inr ⟨ctx, j, hStep, hj, hPnVal, hFill⟩)) =>
          cases j with
          | zero =>
            -- j = 0: var at ctx.bv.length in (t :: Γ) has type t, so hPnVal : p ∈ pnTy t
            -- contradicts hpt : p ∉ pnTy t
            simp only [Nat.add_zero, pnVal,
              show (ctx.boundVariables ++ t :: Γ)[ctx.boundVariables.length]? = some t from by simp] at hPnVal
            exact absurd hPnVal hpt
          | succ j' =>
            -- j = j'+1 < (t :: Γ).length = Γ.length+1, so j' < Γ.length ✓
            have hj' : j' < Γ.length := by simp only [List.length_cons] at hj; omega
            -- Convert inner pnVal at (t :: Γ, j'+1) to outer pnVal at (Γ, j')
            have hPnVal' : p ∈ pnVal ((EvalCtx.ans (.letA t m1) ctx).boundVariables ++ Γ)
                                      (.var ((EvalCtx.ans (.letA t m1) ctx).boundVariables.length + j')) := by
              simp only [EvalCtx.boundVariables, List.singleton_append,
                         List.append_assoc, List.length_append, List.length_singleton]
              rwa [show ctx.boundVariables.length + 1 + j' = ctx.boundVariables.length + (j' + 1) from by omega]
            exact Or.inr (Or.inr (Or.inr ⟨.ans (.letA t m1) ctx, j',
              Steppable.ans _ _ _ _ (by simp only [AnsCtx.pn, Finset.mem_union, not_or]; exact ⟨hpt, hpm1⟩)
                hStep,
              hj', hPnVal',
              by simp only [EvalCtx.fill, AnsCtx.fill, EvalCtx.boundVariables,
                             List.length_append, List.length_singleton]
                 have heq : ctx.boundVariables.length + 1 + j' =
                             ctx.boundVariables.length + (j' + 1) := by omega
                 rw [heq, hFill]⟩))
  | ite q m1 m2 m_else =>
    obtain ⟨_, hcond, _, _⟩ := Choreo.lem_inv_ite hM
    simp only [semiANF] at hSANF
    by_cases hpm1 : p ∈ pnChoreo Γ m1
    · -- p ∈ pn(condition): apply IH to condition
      have hInd := lem_chorNextStepEff F D hWFF hWFD hΓ Θ m1 (.baseat "Bool" q) ē p hcond hpm1 hSANF.1
      match hInd with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.ite q m2 m_else) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                      by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v, hPn, hDecomp⟩) =>
        by_cases ha : ansCtxs = []
        · -- m1 = val v; cannot determine if true/false without inversion on val typing
          subst ha
          subst hDecomp
          by_cases hvar : ∃ i, v = Val.var i
          · obtain ⟨i, rfl⟩ := hvar
            simp at hcond
            -- i < Γ.length: since p ∈ pnVal Γ (var i), Γ[i]? must be some t (else pnVal = ∅)
            have hLen : i < Γ.length := by
              simp only [List.foldr, pnChoreo, pnVal] at hpm1
              by_contra hLen
              simp only [Nat.not_lt] at hLen
              simp [List.getElem?_eq_none_iff.mpr hLen] at hpm1
            exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.ite q m2 m_else) EvalCtx.nil, i,
              Steppable.frame _ _ _ _ (Steppable.hole _ _), hLen,
              by simpa [EvalCtx.boundVariables, pnChoreo] using hpm1,
              by simp [EvalCtx.fill, EvalCtx.boundVariables]⟩))
          · have hBool : ∃ b, v = Val.const (.bool b) q :=
              Choreo.lem_val_bool_const_non_var v q hvar (Choreo.lem_val_EffectFree F D hWFF _ _ _ _ _ hcond)
            rcases hBool with ⟨b, hb⟩
            subst hb
            simp [pnChoreo, pnVal] at hpm1
            subst hpm1
            cases b with
            | true => exact Or.inl ⟨EvalCtx.nil, _, Steppable.hole _ _, redexAt.step _ _ (.parts {p}) (ChoreoRed.ifTrue p m2 m_else) (by simp [pnLbl]), by simp [EvalCtx.fill]⟩
            | false => exact Or.inl ⟨EvalCtx.nil, _, Steppable.hole _ _, redexAt.step _ _ (.parts {p}) (ChoreoRed.ifFalse p m2 m_else) (by simp [pnLbl]), by simp [EvalCtx.fill]⟩
        · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ a.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.ite q m2 m_else = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.pn Γ) :=
            fun ⟨H, hh, _⟩ => by simp at hh
          exact Or.inl ⟨EvalCtx.nil, .ite q m1 m2 m_else, Steppable.hole _ _,
                        hDecomp ▸ redexAt.norm _ _ (ChoreoRed.commute (Frame.ite q m2 m_else) a _ hNonHandle),
                        by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ctx, eff, v, hSteppable, hEff, hBh, hDisj, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.ite q m2 m_else) ctx, eff, v,
                               Steppable.frame _ _ _ _ hSteppable, hEff,
                               by simp [EvalCtx.boundHandlers]; exact hBh,
                               by simpa [EvalCtx.boundVariables] using hDisj,
                               by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.ite q m2 m_else) ctx, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables, hDecomp]⟩))
    · -- p ∉ pn(condition): p ∈ pn(branches), use redexAt.ite
      have hmm1 : q ∈ pnChoreo Γ m1 := by
        have h := Choreo.lem_pnTy_inner_sub_pnChoreo F D hWFF hWFD Θ Γ m1 (.baseat "Bool" q) ē hcond
        simp only [Choreo.pnTy_inner, Finset.singleton_subset_iff] at h; exact h
      have hpBranch : p ∈ pnChoreo Γ m2 ∪ pnChoreo Γ m_else := by
        simp only [pnChoreo, Finset.mem_union, Finset.mem_singleton] at hp ⊢
        have hpne : p ≠ q := fun heq => hpm1 (heq ▸ hmm1)
        tauto
      exact Or.inl ⟨EvalCtx.nil, .ite q m1 m2 m_else, Steppable.hole _ _,
                    redexAt.ite q m1 m2 m_else (Finset.mem_sdiff.mpr ⟨hpBranch, hpm1⟩),
                    by simp [EvalCtx.fill]⟩
  | app m1 m2 =>
    obtain ⟨t, ps, hm1, hm2⟩ := Choreo.lem_inv_app hWFF hWFD hΓ hM
    simp only [semiANF] at hSANF
    obtain ⟨v, rfl⟩ := hSANF.1
    simp [pnChoreo] at hp
    by_cases hpm1 : p ∈ pnChoreo Γ (.val v)
    · cases v with
      | var i =>
        rcases Choreo.lem_inv_var hm1 hΓ with ⟨_, hLookup, _⟩
        have hIdx : i < Γ.length := by
          simp only [List.getElem?_eq_some_iff] at hLookup
          exact hLookup.1
        simp [pnChoreo] at hpm1
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appL m2) EvalCtx.nil, i, Steppable.frame _ _ _ _ (Steppable.hole _ _), hIdx,
          by simpa [pnChoreo, pnVal, EvalCtx.boundVariables] using hpm1,
          by simp [EvalCtx.fill, EvalCtx.boundVariables]⟩))
      | lam t' m' =>
        exact Or.inl ⟨EvalCtx.nil, .app (.val (.lam t' m')) m2, Steppable.hole _ _,
                      redexAt.norm _ _ (ChoreoRed.app t' m' m2),
                      by simp [EvalCtx.fill]⟩
      | const c q =>
        rcases Choreo.lem_inv_const hm1 with ⟨_, _⟩
        contradiction
      | raise eff =>
        simp [pnChoreo, pnVal, Choreo.pnEff] at hpm1
        by_cases hpm2 : p ∈ pnChoreo Γ m2
        · have hInd2 := lem_chorNextStepEff F D hWFF hWFD hΓ Θ m2 _ _ _ hm2 hpm2 hSANF.2
          match hInd2 with
          | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
            exact Or.inl ⟨EvalCtx.frame (Frame.appR (.raise eff)) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                          by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
          | .inr (.inl ⟨ansCtxs, v', hPn, hDecomp⟩) =>
            by_cases ha : ansCtxs = []
            · rcases Choreo.lem_inv_raise _ _ hWFF _ _ _ _ _ hm1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hEff, _, _, hτ⟩
              obtain ⟨rfl⟩ := hτ
              subst ha
              subst hDecomp
              exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.nil, eff, (.val v'),
                Steppable.hole _ _, hEff,
                by simp [EvalCtx.boundHandlers],
                Or.inl ⟨v', rfl⟩,
                by simp [EvalCtx.fill]⟩))
            · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
              simp only [List.foldr] at hDecomp
              exact Or.inl ⟨EvalCtx.nil, .app (.val (.raise eff)) m2, Steppable.hole _ _,
                            hDecomp ▸ redexAt.norm _ _ (ChoreoRed.commute (Frame.appR (.raise eff)) a _ (by simp [AnsCtx.pn])),
                            by simp [EvalCtx.fill]⟩
          | .inr (.inr (.inl ⟨ctx, eff', v'', hSteppable, hEff, hBh, hDisj, hDecomp⟩)) =>
            exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.appR (.raise eff)) ctx, eff', v'',
                         Steppable.frame _ _ _ _ hSteppable, hEff,
                         by simp [EvalCtx.boundHandlers]; exact hBh,
                         by simpa [EvalCtx.boundVariables] using hDisj,
                         by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩))
          | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
            exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR (.raise eff)) ctx, i,
              Steppable.frame _ _ _ _ hSteppable,
              hIdx,
              by simp [EvalCtx.boundVariables]; exact hPnVal,
              by simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables, hDecomp]⟩))
        ·
          -- by_cases hv' : ∃ v', m2 = .val v'
          -- obtain ⟨v', rfl⟩ := hv'
          rcases Choreo.lem_inv_raise _ _ hWFF _ _ _ _ _ hm1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hEff, _, _, hτ⟩
          obtain ⟨rfl⟩ := hτ
          -- m2 need not be a value here, but p takes no part in it (hpm2), which is
          -- exactly the right-hand disjunct of Case 3.
          exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.nil, eff, m2, Steppable.hole _ _, hEff,
            by simp [EvalCtx.boundHandlers],
            Or.inr (by simpa [EvalCtx.boundVariables] using hpm2),
            by simp [EvalCtx.fill]⟩))
          -- · obtain ⟨v', rfl⟩ := hv'
          --   rcases Choreo.lem_inv_raise _ _ hWFF _ _ _ _ _ hm1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hEff, _, _, hτ⟩
          --   obtain ⟨rfl⟩ := hτ
          --   exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.nil, eff, (.val v'), Steppable.hole _ _, hEff, by simp [EvalCtx.boundHandlers], by simp [EvalCtx.fill]⟩))
          -- ·
          --   exact Or.inl ⟨EvalCtx.nil, .app (.val (.raise eff)) m2, Steppable.hole _ _,
          --               redexAt.app_raise eff m2 (by simp [hpm1, hpm2, EvalCtx.boundVariables]),
          --               by simp [EvalCtx.fill]⟩
      | com p' q =>
        simp [pnChoreo, pnVal] at hp hpm1
        by_cases hpm2 : p ∈ pnChoreo Γ m2
        · have hInd2 := lem_chorNextStepEff F D hWFF hWFD hΓ Θ m2 _ _ _ hm2 hpm2 hSANF.2
          match hInd2 with
          | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
            exact Or.inl ⟨EvalCtx.frame (Frame.appR (.com p' q)) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                          by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
          | .inr (.inl ⟨ansCtxs, v', hPn, hDecomp⟩) =>
            by_cases ha : ansCtxs = []
            · subst ha
              subst hDecomp
              rcases Choreo.lem_inv_com hm1 with ⟨_, _, _, _, _, hτ⟩
              obtain ⟨rfl⟩ := hτ
              simp only [List.foldr] at hpm2 hm2 ⊢
              rcases Choreo.lem_val_baseat hm2 with ⟨c, rfl⟩ | ⟨i, rfl⟩
              · -- v' = c@p' : a genuine (com) redex, and p ∈ {p', q} = pn(com_{p',q})
                exact Or.inl ⟨EvalCtx.nil, _, Steppable.hole _ _,
                  redexAt.step _ _ (.com p' q) (ChoreoRed.com p' q c) (by simpa [pnLbl] using hpm1),
                  by simp [EvalCtx.fill]⟩
              · -- v' = #i : stuck at a free variable, Case 4
                rcases Choreo.lem_inv_var hm2 hΓ with ⟨_, hLookup, _⟩
                have hIdx : i < Γ.length := by
                  simp only [List.getElem?_eq_some_iff] at hLookup
                  exact hLookup.1
                exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR (.com p' q)) EvalCtx.nil, i,
                  Steppable.frame _ _ _ _ (Steppable.hole _ _), hIdx,
                  by simpa [pnChoreo, pnVal, EvalCtx.boundVariables] using hpm2,
                  by simp [EvalCtx.fill, EvalCtx.boundVariables]⟩))
            · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
              simp only [List.foldr] at hDecomp
              exact Or.inl ⟨EvalCtx.nil, .app (.val (.com p' q)) m2, Steppable.hole _ _,
                            hDecomp ▸ redexAt.norm _ _ (ChoreoRed.commute (Frame.appR (.com p' q)) a _ (by simp [AnsCtx.pn])),
                            by simp [EvalCtx.fill]⟩
          | .inr (.inr (.inl ⟨ctx, eff', v'', hSteppable, hEff, hBh, hDisj, hDecomp⟩)) =>
            exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.appR (.com p' q)) ctx, eff', v'',
                         Steppable.frame _ _ _ _ hSteppable, hEff,
                         by simp [EvalCtx.boundHandlers]; exact hBh,
                         by simpa [EvalCtx.boundVariables] using hDisj,
                         by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩))
          | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
            exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR (.com p' q)) ctx, i,
              Steppable.frame _ _ _ _ hSteppable,
              hIdx,
              by simp [EvalCtx.boundVariables]; exact hPnVal,
              by simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables, hDecomp]⟩))
        · rcases Choreo.lem_inv_com hm1 with ⟨_, _, _, _, _, hτ⟩
          obtain ⟨rfl⟩ := hτ
          have hp' := Choreo.lem_baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hm2
          by_cases hq : p = q
          · -- p is the receiver and p ∉ pn(m2): the [app_com_recv] redex applies
            -- uniformly, whether or not m2 is already a value.
            subst hq
            exact Or.inl ⟨EvalCtx.nil, .app (.val (.com p' p)) m2, Steppable.hole _ _,
                          redexAt.app_com_recv p' m2 hpm2,
                          by simp [EvalCtx.fill]⟩
          · simp [hq] at hpm1
            subst hpm1
            contradiction
    · simp only [pnChoreo] at hpm1
      simp [hpm1] at hp
      have hInd := lem_chorNextStepEff F D hWFF hWFD hΓ Θ m2 _ _ _ hm2 hp hSANF.2
      match hInd with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.appR v) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                      by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v', hPn, hDecomp⟩) =>
        by_cases ha : ansCtxs = []
        · subst ha
          subst hDecomp
          simp [pnChoreo] at hp hpm1
          have hPnSub := Choreo.lem_pnVal_arg_sub_pnChoreo_fun F D hWFF hWFD _ _ _ _ _ _ _ _ hm1 hm2
          simp [pnChoreo] at hPnSub
          absurd hpm1
          exact hPnSub hp
        · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ a.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.appR v = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.pn Γ) :=
            fun ⟨H, hh, _⟩ => by simp at hh
          exact Or.inl ⟨EvalCtx.nil, .app (.val v) m2, Steppable.hole _ _,
                        hDecomp ▸ redexAt.norm _ _ (ChoreoRed.commute (Frame.appR v) a _ hNonHandle),
                        by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ctx, eff, v'', hSteppable, hEff, hBh, hDisj, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.appR v) ctx, eff, v'',
                             Steppable.frame _ _ _ _ hSteppable,
                             hEff,
                             by simp [EvalCtx.boundHandlers]; exact hBh,
                             by simpa [EvalCtx.boundVariables] using hDisj,
                             by simp [EvalCtx.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR v) ctx, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx,
          by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, EvalCtx.boundVariables, hDecomp]⟩))
  | handle m h =>
    by_cases hPnM : p ∈ pnChoreo Γ m
    · obtain ⟨t, ē', qs, rs, sig, hTySub, hEffSub, _, _, _, hSigF, hSigName, _, _, _, _, _, _, _, _, _, hMInner⟩ := Choreo.lem_inv_handle hWFF hWFD hΓ hM
      have hInd := lem_chorNextStepEff F D hWFF hWFD hΓ _ m _ _ p hMInner hPnM hSANF
      match hInd with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.handle h) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex, by simp [EvalCtx.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v, hPn, hDecomp⟩) =>
        have hpEffPs := (Choreo.lem_pn_in_pctx hWFF hWFD hMInner).1 hPnM
        by_cases ha : ansCtxs = []
        · simp [ha] at hDecomp
          exact Or.inl ⟨EvalCtx.nil, .handle (.val v) h, Steppable.hole _ _, redexAt.step _ _ _ (ChoreoRed.return_ h v) hpEffPs, by simp [EvalCtx.fill]; exact hDecomp⟩
        · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ a.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.handle h = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.pn Γ) := by
            intro ⟨H, hhH, hSub⟩
            simp only [Frame.handle.injEq] at hhH
            exact hPnA (hSub (hhH ▸ hpEffPs))
          exact Or.inl ⟨EvalCtx.nil, .handle m h, Steppable.hole _ _,
            hDecomp ▸ redexAt.norm _ _ (ChoreoRed.commute (Frame.handle h) a _ hNonHandle),
            by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ctx, eff, m', hSteppable, hEff, hBh, hDisj, hDecomp⟩)) =>
        by_cases hne : eff = h.eff
        · subst hne
          have hpEffPs' : p ∈ h.eff.params.toFinset :=
            (Choreo.lem_pn_in_pctx hWFF hWFD hMInner).1 hPnM
          have hTyCtx : TypedC F D h.eff.params.toFinset Γ
              (ctx.fill (.app (.val (.raise h.eff)) m')) h.retVarTy (h.eff :: ē') :=
            hDecomp ▸ hMInner
          rcases lem_raise_ctx_decomp F D hWFF hWFD h m' p hpEffPs' ctx h.eff.params.toFinset
              Γ h.retVarTy (h.eff :: ē') hΓ hTyCtx hSteppable hBh with
              hSAC | ⟨a, rest_ctx, rfl, hNotSub⟩ | ⟨outer, f, a, inner, hOF, hFillEq, hCond⟩
          · -- Case A: SteppableAll → ChoreoRed.handle fires
            -- exact Or.inl
            by_cases hv' : ∃ v', m' = .val v'
            · obtain ⟨v', rfl⟩ := hv'
              exact Or.inl ⟨.nil, .handle m h, Steppable.hole _ _,
                redexAt.step _ _ (.parts h.eff.params.toFinset)
                  (hDecomp ▸ ChoreoRed.handle sig ctx h v' hSAC hSigF hSigName hBh)
                  (show p ∈ pnLbl (.parts h.eff.params.toFinset) from hpEffPs'),
                by simp [EvalCtx.fill]⟩
            · -- m' is not a value, so Case 3's disjunction gives p ∉ pn(m'):
              -- p is blocked waiting on the other participants of h.eff to finish m'.
              have hpm' : p ∉ pnChoreo (ctx.boundVariables ++ Γ) m' := hDisj.resolve_left hv'
              exact Or.inl ⟨.nil, .handle _ h, Steppable.hole _ _,
                redexAt.app_raise m' _ _ _ hSigF hSigName hSAC hBh (by simp; exact ⟨List.mem_toFinset.mp hpEffPs', hpm'⟩),
                by simp [EvalCtx.fill, hDecomp]⟩
          · -- Case B: ctx = .ans a rest_ctx → commute Frame.handle h past a fires on M
            have hNH : ¬(∃ H, Frame.handle h = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.pn Γ) := by
              rintro ⟨H, hhH, hHSub⟩
              simp only [Frame.handle.injEq] at hhH
              exact hNotSub (hhH ▸ hHSub)
            have hMeq : m = a.fill (rest_ctx.fill (.app (.val (.raise h.eff)) m')) := by
              rw [← hDecomp]; simp [EvalCtx.fill]
            exact Or.inl ⟨.nil, .handle m h, Steppable.hole _ _,
              redexAt.norm _ _ (hMeq ▸ ChoreoRed.commute (Frame.handle h) a _ hNH),
              by simp [EvalCtx.fill]⟩
          · -- Case C: inner frame-AnsCtx commute fires; ctx' = frame (handle h) outer
            have hΔeq : outer.fill (f.fill (a.fill inner)) = m := by
              rw [← hDecomp]; exact hFillEq
            -- simp [EvalCtx.boundVariables] at hCond
            exact Or.inl ⟨EvalCtx.frame (Frame.handle h) outer, f.fill (a.fill inner),
              Steppable.frame _ _ _ _ (steppable_onlyFrames hOF p Γ),
              redexAt.norm _ _ (ChoreoRed.commute f a inner (by simp only [EvalCtx.boundVariables, onlyFrames_boundVariables hOF]; exact hCond)),
              by simp [EvalCtx.fill, hΔeq]⟩
        · -- eff ≠ h.eff: pass through; eff propagates to the outer effect row via hEffSub
          have hEffInOuter : eff ∈ ē := hEffSub.2.1 ((List.mem_cons.mp hEff).resolve_left hne)
          have hBhOuter : eff ∉ (EvalCtx.frame (Frame.handle h) ctx).boundHandlers := by
            simp only [EvalCtx.boundHandlers, List.mem_append, List.mem_singleton]
            rintro (h | h)
            · exact hBh h
            · exact hne h
          exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.handle h) ctx, eff, m',
            Steppable.frame _ _ _ _ hSteppable, hEffInOuter, hBhOuter,
            by simpa [EvalCtx.boundVariables] using hDisj,
            by simp [EvalCtx.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.handle h) ctx, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, EvalCtx.boundVariables, hDecomp]⟩))
    · simp [pnChoreo, hPnM] at hp
      exact Or.inl ⟨EvalCtx.nil, .handle m h, by simp [Steppable.hole], redexAt.handle _ _ (by simp [hp, hPnM, EvalCtx.boundVariables]), by simp [EvalCtx.fill]⟩
    -- 1. If p ∉ pn(m), then p ∈ pn(h). Hence, M is a redex at p with ctx = • and Δ = M.
    -- 2. Otherwise, by the inductive hypothesis for m, we have three cases:
    --   (a) m = ctx [Δ] where Δ is a redex at p, so M = (handle ctx h) [Δ].
    --   (b) m = 𝒜₁[𝒜₂[…[v]…]] where p ∉ pn(𝒜⋆). We split into two cases.
    --      i. If 𝒜⋆ = •, then m = v. Then M = is a redex for (return).
    --     ii.
    --   (c) m = ctx [raise eff V] where eff.params are steppable in ctx, eff ∈ ē, and eff ∉ ctx.boundHandlers.
    --       If h is a handler for eff, then M is a redex for (handle).
    --       Otherwise, M = (handle ctx h) [raise eff V] with eff.params steppable in (handle ctx h), eff ∈ ē, and eff ∉ (handle ctx h).boundHandlers.

-- lem_chorNextStep (Next Step, effect-free)
-- Let M be a closed choreography with θ ; [] ⊢ M : τ | [] and p ∈ pnChoreo [] M.
-- Then one of the following holds:
--   (1) M = ℰ[Δ] for some ℰ, Δ where Δ is a redex at p and ℰ is steppable at p, or
--   (2) M = 𝒜₁[𝒜₂[…[V]…]] for a stack of answering contexts where V is a value and p ∉ pn(𝒜⋆).
theorem lem_chorNextStep
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (p: PName)
    (hM : TypedC F D Θ [] M τ [])
    (hp : p ∈ pnChoreo [] M)
    (hSANF : semiANF M) :
    -- Case 1: M decomposes as ℰ[Δ] where Δ is a redex at p
     (∃ (ctx : EvalCtx) (Δ : Choreo),
        Steppable p [] ctx ∧
        redexAt F D ctx.boundVariables p Δ ∧
        ctx.fill Δ = M) ∨
    -- Case 2: M is a stack of answering contexts around a value
    (∃ (ansCtxs : List AnsCtx) (v : Val),
        AnsCtxsOK p [] ansCtxs ∧
        ansCtxs.foldr (fun a acc => a.fill acc) (.val v) = M) := by
    -- Apply lem_chorNextStepEff and rule out the third case since ē = [].
  have h := lem_chorNextStepEff F D hWFF hWFD (by simp) Θ M τ [] p hM hp hSANF
  rcases h with h1 | h2 | ⟨_, eff, _, _, hEffMem, _, _⟩ | ⟨_, _, _, hIdx, _, _⟩
  · simp only [List.append_nil] at h1; exact Or.inl h1
  · exact Or.inr h2
  · simp at hEffMem
  · simp at hIdx

-- ─── §5.2 Lemma 9: Redex maps to redex ──────────────────────────────────────

-- TODO: Replace D_n with the projection of D_c
theorem lem_proj_redex_to_redex
    -- (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c) (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (D_n : List Network.ProcDef) (hD : IsProjProcDefs F D_c hWFF hWFD D_n)
    -- (Γ : List Choreo.Ty) (Δ : Choreo.Choreo) (r : PName)
    (hTypedΔ : Choreo.TypedC F D_c Θ Γ Δ τ ē)
    (hRed : redexAt F D_c Γ r Δ)
    (hNotNorm : ¬∃ M, Choreo.ChoreoRed F D_c Γ Δ .norm M)
    -- (hNotApp : ∀ v M, Δ ≠ .app (.val v) M)
    (Pδ : Network.Proc) (hPδ : ProjChoreo F D_c hWFF hWFD r Γ Δ Pδ) :
    ∃ (lbl : Network.PLabel) (δ' : Network.Proc),
      Network.ProcRed (projCEffSigs F) D_n Pδ lbl δ' := by
    cases Δ with
    | val v =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hv : Choreo.val v = Δ at hRed
        cases hRed with
        | _ => contradiction
    | app m1 m2 =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hApp : Choreo.app m1 m2 = Δ at hRed
        cases hRed with
        | com p q c =>
          simp [pnLbl] at hp
          obtain ⟨rfl, rfl⟩ := hApp
          cases hPδ with
          | app_in _ _ _ P1 P2 hr h1 h2 =>
            cases h1 with
            | val _ _ vP hv =>
              cases hv with
              | com_bot _ _ _ hrp hrq =>
                absurd hp
                rw [not_or]
                exact ⟨hrp, hrq⟩
              | com_send =>
                cases hp with
                | inl _ =>
                  cases h2 with
                  | val _ _ vP2 hv2 =>
                    cases hv2 with
                    | const_in => exact ⟨_, _, Network.ProcRed.send q c⟩
                    | const_bot => contradiction
                | inr _ => contradiction
              | com_recv =>
                cases hp with
                | inl _ => contradiction
                | inr _ =>
                  cases h2 with
                  | val _ _ vP2 hv2 =>
                    cases hv2 with
                    | const_in => contradiction
                    | const_bot => exact ⟨_, _, Network.ProcRed.recv p c⟩
          | app_bot _ _ _ P1 P2 hr h1 h2 =>
            simp [pnChoreo, pnVal] at hr
            absurd hp
            rw [not_or]
            exact hr.1
        | _ => contradiction
      | app_com_recv q _m2 hpm2 =>
        -- Δ = com_{q,r} M2 with r ∉ pn(M2).  r is the receiver, so its projection is
        -- `recv q` applied to ⊥ (by lem_proj_bot): exactly a (p-recv) redex.
        cases hPδ with
        | app_bot _ _ _ P1 P2 hnp h1 h2 =>
          -- r ∈ pn(com_{q,r}), so the app cannot project to ⊥
          simp [pnChoreo, pnVal] at hnp
        | app_in _ _ _ P1 P2 hp' h1 h2 =>
          cases h1 with
          | val _ _ vP hv =>
            cases hv with
            | com_send _ _ hpq => exact absurd rfl hpq
            | com_bot _ _ _ hq hr => exact absurd rfl hr
            | com_recv _ hpq =>
              obtain ⟨rfl⟩ := (lem_proj_bot h2).mpr hpm2
              exact ⟨_, _, Network.ProcRed.recv q .unit⟩
    | call f ps =>
      -- obtain ⟨qs, body, τ, ē, hDef, hLen, hNodup, _⟩ := Choreo.lem_inv_call hTypedΔ
      -- rcases (hD.2 _) hDef with ⟨nd, ⟨hnd, hndProj⟩⟩
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hCall : Choreo.call f ps = Δ at hRed
        cases hRed with
        | def_ f ps qs τ' ē' body hD_c hLen hNodup =>
          obtain ⟨rfl⟩ := hCall
          simp [pnLbl] at hp
          cases hPδ with
          | call_in _ _ _ i hIdx =>
            obtain ⟨hilt, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hIdx
            have hiqs : i < qs.length := hLen ▸ hilt
            have hqsIdx : qs[i]? = some qs[i] := List.getElem?_eq_getElem hiqs
            obtain ⟨Pbody, hProjBody⟩ := hD.2.1 _ hD_c i qs[i] hqsIdx
            set nd : Network.ProcDef :=
              ⟨f ++ "_" ++ toString i, qs.eraseIdx i, projTy τ' qs[i], projEffRow ē' qs[i], Pbody⟩
              with hndDef
            have hProjDef : ProjCProcDef F D_c hWFF hWFD
                ⟨f, qs, τ', ē', body⟩ nd :=
              ProjCProcDef.mk _ i qs[i] Pbody hqsIdx hProjBody
            have hndMem : nd ∈ D_n := (hD.1 _).mpr ⟨_, hD_c, hProjDef⟩
            refine ⟨_, _, Network.ProcRed.pDef _ _ _ _ _ _ hndMem ?_⟩
            simp [List.length_eraseIdx, hLen, hiqs]
          | call_bot _ _ _ hIdx =>
            absurd hIdx
            rw [List.findIdx?_eq_none_iff] at hIdx
            simpa using hIdx r hp
        | _ => contradiction
    | select p q l m =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hSel : Choreo.select p q l m = Δ at hRed
        cases hRed with
        | select =>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hSel
          simp [pnLbl] at hp
          cases hPδ with
          | select_sender _ _ _ _ PM hrq hM => exact ⟨_, _, Network.ProcRed.choice q l PM⟩
          | select_receiver _ _ _ _ PM hrp hM => exact ⟨_, _, Network.ProcRed.offer p l _ PM (by simp)⟩
          | select_obs _ _ _ _ _ _ hrp hrq => absurd hp; rw [not_or]; exact ⟨hrp, hrq⟩
        | _ => contradiction
    | letIn t m1 m2 =>
        generalize hLet : Choreo.letIn t m1 m2 = Δ at hRed
        cases hRed with
        | step _ Δ' lbl hRed hr =>
          cases hRed with
          | letVal t v m =>
            obtain ⟨rfl, rfl, rfl⟩ := hLet
            cases hPδ with
            | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
              cases h1 with
              | val _ _ vP hv =>
                exact ⟨_, _, Network.ProcRed.pApp _ _ _⟩
            | letIn_obs _ _ _ _ _ hp h2 =>
              simp [pnChoreo] at hp
              simp [pnLbl] at hr
              rw [←not_or] at hp
              contradiction
          | _ => contradiction
        | norm _ _ hRed =>
          subst hLet
          absurd hNotNorm
          exact ⟨_, hRed⟩
        | letIn t m1 m2 hp =>
          obtain ⟨rfl, rfl, rfl⟩ := hLet
          simp at hp
          cases hPδ with
          | letIn_in _ _ _ _ P1 P2 hp' h1 h2 =>
            obtain ⟨rfl⟩ := (lem_proj_bot h1).mpr hp.2
            -- obtain ⟨rfl⟩ := (lem_proj_bot h2).mpr hp.2.2
            exact ⟨_, _, Network.ProcRed.pApp _ _ _ ⟩
          | letIn_obs _ _ _ _ _ hp' h2 =>
            simp at hp'
            absurd hp.1
            exact hp'.1
        | _ => contradiction
    | ite p m m1 m2 =>
      cases hPδ with
      | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | ite _ _ _ _ hp =>
          simp at hp
          obtain ⟨_, hm, _⟩ := Choreo.lem_inv_ite hTypedΔ
          absurd Choreo.lem_baseat_pname_in_pnChoreo F D_c hWFF hWFD _ _ _ _ _ _ hm
          exact hp.2
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite r m m1 m2 = Δ at hRed
          cases hRed with
          | ifTrue =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            cases hM with
            | val _ _ vP hv =>
              cases hv with
              | const_bot => contradiction
              | const_in =>
                exact ⟨_, _, Network.ProcRed.pIfTrue _ _⟩
          | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            cases hM with
            | val _ _ vP hv =>
              cases hv with
              | const_bot => contradiction
              | const_in =>
                exact ⟨_, _, Network.ProcRed.pIfFalse _ _⟩
          | _ => contradiction
      | ite_obs_in _ _ _ _ PM PM1 PM2 merged hrM q hrq hM hM1 hM2 hMerge =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | ite _ _ _ _ hp =>
          simp at hp
          absurd hrM
          exact hp.2
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite p m m1 m2 = Δ at hRed
          cases hRed with
          | ifTrue | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨_, _, rfl⟩ := hIte
            contradiction
          | _ => contradiction
      | ite_obs_out _ _ _ _ PM1 PM2 merge hrM q hrq hM1 hM2 hMerge =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite p m m1 m2 = Δ at hRed
          cases hRed with
          | ifTrue | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            simp [pnChoreo, pnVal] at hrM
          | _ => contradiction
        | ite _ _ _ _ hp =>
          have hNotBot : PM1 ≠ .val .bot ∨ PM2 ≠ .val .bot := by
            simp at hp
            by_cases hpn: r ∈ pnChoreo Γ m1
            · exact Or.inl ((lem_proj_bot hM1).not.mpr (by simp [hpn]))
            · simp [hpn] at hp
              exact Or.inr ((lem_proj_bot hM2).not.mpr (by simp [hp]))
          cases hMerge with
          | merge_bot => cases hNotBot with | _ => contradiction
          | merge_offer bs1 bs2 p hbs1 hbs2 hDisjoint =>
            exact ⟨_, _, Network.ProcRed.offer p (bs1.head hbs1).1 (bs1 ++ bs2) (bs1.head hbs1).2 (by simp)⟩
    | handle m h =>
      cases hPδ with
      | handle_in _ _ _ PM nh hps hM hh =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | handle _ _ hp =>
          simp at hp
          obtain ⟨rfl⟩ := (lem_proj_bot hM).mpr hp.2
          exact ⟨_, _, Network.ProcRed.pReturn _ _⟩
        | app_raise m2 H ctx sig hSig hSigName hSteppable hNotbound hr =>
          -- This is a (p-handle) redex: r's projection of the raise argument m2 is ⊥
          -- (since r ∉ pn(m2)), so PM = PCtx[raise nh.eff ⊥] with ⊥ a network value.
          -- Same shape as the ChoreoRed.handle case below, but with v := .bot.
          simp [pnChoreo, pnVal, Choreo.pnEff] at hr
          obtain ⟨t, _, qs, _, sig', hSub1, _, _, _, _, hSigMem', hSigName', hSigParams', hEffLen,
              _, _, _, _, _, _, hRet, hBody⟩ :=
            Choreo.lem_inv_handle hWFF hWFD hΓ hTypedΔ
          obtain ⟨Θ', ⟨t', ē', hCtx, hRaise, hWFCtxbv⟩⟩ :=
            Choreo.lem_effectsToContexts hWFF hWFD hΓ hBody
          have hCtxProj := lem_proj_evalCtx (projCEffSigs F) D_n
            (proj_WFDef_preservation hWFD hD) hΓ hBody (hSteppable r hps) hM
          rcases hCtxProj with ⟨PCtx, hBh, hProj⟩
          rcases hProj _ _ _ _ _ hBody hM with ⟨PRaise, hRaiseProj, hPM⟩
          have hCtxDepth : ctx.depth = 0 := by
            simp [Choreo.EvalCtx.depth_eq_boundVariables_length]
            exact Choreo.lem_steppable_ctx_empty_binders F D_c _ _ _ _ _ _ _ _ hCtx hSteppable
          rw [hCtxDepth] at hPM
          simp [Network.shiftProc_zero] at hPM
          have hPM : PM = PCtx.fill PRaise := by
            simp [pnChoreo, pnVal, Choreo.pnEff] at hPM
            exact hPM.1 (Or.inl hps)
          have hNotBound' : nh.eff ∉ PCtx.boundHandlers := by
            rw [hBh]
            intro hmem
            obtain ⟨e', he'mem, he'proj⟩ := mem_projEffRow_iff.mp hmem
            have hEffProj : projEffect h.eff r = some nh.eff := by
              cases hh with
              | mk _ eff _ _ _ _ _ eff' _ _ hEff' _ _ => exact hEff'
            have heq : e' = h.eff := projEffect_injective he'proj hEffProj
            rw [heq] at he'mem
            exact hNotbound he'mem
          cases hRaiseProj with
          | app_in _ _ _ P1 P2 hrr h1 h2 =>
            cases h1 with
            | val _ _ vRaise hRaiseV =>
              cases hRaiseV with
              | raise_in _ _ neff hneff =>
                have hnhEff : nh.eff = neff := by
                  cases hh with
                  | mk _ eff _ _ _ _ _ eff' _ _ hEff' _ _ =>
                    exact Option.some.inj (hEff'.symm.trans hneff)
                obtain ⟨i, hfi, rfl⟩ := projEffect_eq_some_iff.mp hneff
                have hilt : i < h.eff.params.length :=
                  (List.findIdx?_eq_some_iff_getElem.mp hfi).1
                have hSigLen : sig'.params.length = h.eff.params.length := by
                  rw [hSigParams']; exact hEffLen.symm
                have hiSig : i < sig'.params.length := hSigLen ▸ hilt
                have hnsigMem : projCEffSigAt sig' i ∈ projCEffSigs F :=
                  projCEffSigAt_mem_projCEffSigs hSigMem' i hiSig
                have hnsigName : (projCEffSigAt sig' i).name = nh.eff.name := by
                  simp [projCEffSigAt, hSigName', hnhEff]
                -- r ∉ pn(m2), so m2 projects to ⊥ — the value the (p-handle) rule needs
                obtain ⟨rfl⟩ := (lem_proj_bot h2).mpr hr.2
                rw [← hnhEff] at hPM
                have hstep := Network.ProcRed.pHandle (F := projCEffSigs F) (D := D_n)
                  PCtx nh .bot (projCEffSigAt sig' i) hNotBound' hnsigMem hnsigName
                rw [← hPM] at hstep
                exact ⟨_, _, hstep⟩
              | raise_bot _ _ hEff =>
                rw [projEffect_eq_none_iff, List.findIdx?_eq_none_iff] at hEff
                simpa using hEff r hps
          | app_bot _ _ _ P1 P2 hrr h1 h2 =>
            simp [pnChoreo, pnVal, Choreo.pnEff] at hrr
            absurd hps
            exact hrr.1
        | step _ Δ' lbl hRed hp =>
          generalize hHandle : Choreo.handle m h = Δ at hRed
          cases hRed with
          | handle sig ctx _ v hSteppable hSig hName hNotBound =>
            obtain ⟨rfl, rfl⟩ := hHandle
            obtain ⟨t, _, qs, _, sig, hSub1, _, _, _,  _, hSigMem, hSigName, hSigParams, hEffLen,
                _, _, _, _, _, _, hRet, hBody⟩ :=
              Choreo.lem_inv_handle hWFF hWFD hΓ hTypedΔ
            obtain ⟨Θ', ⟨t', ē', hCtx, hRaise, hWFCtxbv⟩⟩ :=
              Choreo.lem_effectsToContexts hWFF hWFD hΓ hBody
            have hCtxProj := lem_proj_evalCtx (projCEffSigs F) D_n (proj_WFDef_preservation hWFD hD) hΓ hBody (hSteppable r hps) hM
            rcases hCtxProj with ⟨PCtx, hBh, hProj⟩
            rcases hProj _ _ _ _ _ hBody hM with ⟨PRaise, hRaiseProj, hPM⟩
            have hCtxDepth : ctx.depth = 0 := by
              simp [Choreo.EvalCtx.depth_eq_boundVariables_length]
              exact Choreo.lem_steppable_ctx_empty_binders F D_c _ _ _ _ _ _ _ _ hCtx hSteppable
            rw [hCtxDepth] at hPM
            simp [Network.shiftProc_zero] at hPM
            have hPM : PM = PCtx.fill PRaise := by
              simp [pnChoreo, pnVal, Choreo.pnEff] at hPM
              simp [pnLbl] at hp
              exact hPM.1 (Or.inl hp)
            have hNotBound' : nh.eff ∉ PCtx.boundHandlers := by
              rw [hBh]
              intro hmem
              obtain ⟨e', he'mem, he'proj⟩ := mem_projEffRow_iff.mp hmem
              have hEffProj : projEffect h.eff r = some nh.eff := by
                cases hh with
                | mk _ eff _ _ _ _ _ eff' _ _ hEff' _ _ => exact hEff'
              have heq : e' = h.eff := projEffect_injective he'proj hEffProj
              rw [heq] at he'mem
              exact hNotBound he'mem
            cases hRaiseProj with
            | app_in _ _ _ P1 P2 hr h1 h2 =>
              cases h1 with
              | val _ _ vRaise hRaise =>
                cases hRaise with
                | raise_in _ _ neff hneff =>
                  have hnhEff : nh.eff = neff := by
                    cases hh with
                    | mk _ eff _ _ _ _ _ eff' _ _ hEff' _ _ =>
                      exact Option.some.inj (hEff'.symm.trans hneff)
                  obtain ⟨i, hfi, rfl⟩ := projEffect_eq_some_iff.mp hneff
                  have hilt : i < h.eff.params.length :=
                    (List.findIdx?_eq_some_iff_getElem.mp hfi).1
                  have hSigLen : sig.params.length = h.eff.params.length := by
                    rw [hSigParams]; exact hEffLen.symm
                  have hiSig : i < sig.params.length := hSigLen ▸ hilt
                  have hnsigMem : projCEffSigAt sig i ∈ projCEffSigs F :=
                    projCEffSigAt_mem_projCEffSigs hSigMem i hiSig
                  have hnsigName : (projCEffSigAt sig i).name = nh.eff.name := by
                    simp [projCEffSigAt, hSigName, hnhEff]
                  cases h2 with
                  | val _ _ vP hv =>
                    rw [← hnhEff] at hPM
                    have hstep := Network.ProcRed.pHandle (F := projCEffSigs F) (D := D_n)
                      PCtx nh vP (projCEffSigAt sig i) hNotBound' hnsigMem hnsigName
                    rw [← hPM] at hstep
                    exact ⟨_, _, hstep⟩
                | raise_bot _ _ hEff =>
                  rw [projEffect_eq_none_iff, List.findIdx?_eq_none_iff] at hEff
                  simpa using hEff r hps
            | app_bot _ _ _ P1 P2 hr h1 h2 =>
              simp [pnChoreo, pnVal, Choreo.pnEff] at hr
              absurd hps
              exact hr.1
          | return_ _ v =>
            obtain ⟨rfl, rfl⟩ := hHandle
            cases hM with
            | val _ _ vP hv =>
              exact ⟨_, _, Network.ProcRed.pReturn _ _⟩
          | _ => contradiction
      | handle_bot _ _ _ hps hpn =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | handle _ _ hp =>
          simp at hp hpn
          simp [hp] at hpn
        | step _ Δ' lbl hRed hp =>
          generalize hHandle : Choreo.handle m h = Δ at hRed
          cases hRed with
          | handle sig ctx _ v hSteppable hSig hName hNotBound =>
            obtain ⟨rfl, rfl⟩ := hHandle
            simp [pnLbl] at hp
            contradiction
          | return_ _ v =>
            obtain ⟨rfl, rfl⟩ := hHandle
            simp [pnLbl] at hp
            contradiction
          | _ => contradiction
        | app_raise _ _ _ _ hSteppable hSig hSigName hNotBound hr =>
          simp at hr
          rw [Choreo.lem_EvalCtx_fill_pnChoreo] at hpn
          simp [pnChoreo, pnVal, Choreo.pnEff] at hpn
          absurd hpn.1; exact hr.1
      | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | step _ Δ' lbl hRed hp =>
           generalize hHandle : Choreo.handle m h = Δ at hRed
           cases hRed with
           | handle sig ctx _ v hSteppable hSig hName hNotBound =>
             obtain ⟨rfl, rfl⟩ := hHandle
             simp [pnLbl] at hp
             contradiction
           | return_ _ v =>
             obtain ⟨rfl, rfl⟩ := hHandle
             simp [pnLbl] at hp
             contradiction
           | _ => contradiction
        | handle _ _ hp =>
          simp at hp
          cases hh with
          | mk _ eff tx tk tr effBody retBody PeffBody PretBody merged hEff hRet hMerge =>
            obtain ⟨t, _, _, _, _, hSub1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩ :=
              Choreo.lem_inv_handle hWFF hWFD hΓ hTypedΔ
            have hPnM := Choreo.lem_pn_in_pctx hWFF hWFD hm
            simp [CHandler.eff] at hps hPnM
            have hrM : r ∉ pnChoreo Γ m := by
              intro h
              absurd hps
              exact (List.mem_toFinset.mp (hPnM.1 h))
            have hMBot := (lem_proj_bot hM).mpr hrM
            subst hMBot
            exact ⟨_, _, Network.ProcRed.pFix _ _ _⟩
        | app_raise _ h _ _ hSteppable hSig hSigName hNotBound hr =>
          simp at hr
          rw [Choreo.lem_EvalCtx_fill_pnChoreo] at hpn
          simp [pnChoreo, pnVal, Choreo.pnEff, hr] at hpn
          absurd hps; exact hr.1


-- ─── Auxiliary lemmas for lem_normalForm_unique_decomp ──────────────────────

-- Frames and answering contexts never produce a bare value when filled: their
-- image is always headed by .app/.ite/.letIn/.handle/.select, never .val.
private lemma frame_fill_ne_val (f : Frame) (X : Choreo) (v : Val) : f.fill X ≠ .val v := by
  cases f <;> simp [Frame.fill]

private lemma ansCtx_fill_ne_val (a : AnsCtx) (X : Choreo) (v : Val) : a.fill X ≠ .val v := by
  cases a <;> simp [AnsCtx.fill]

-- An evaluation context can only fill to a value if the context itself is empty.
private lemma evalCtx_fill_eq_val {ctx : EvalCtx} {Δ : Choreo} {v : Val}
    (h : ctx.fill Δ = .val v) : ctx = .nil ∧ Δ = .val v := by
  cases ctx with
  | nil => exact ⟨rfl, h⟩
  | frame f rest => exact absurd h (frame_fill_ne_val f _ v)
  | ans a rest => exact absurd h (ansCtx_fill_ne_val a _ v)

-- Values never reduce under ChoreoRed (no notion-of-reduction rule has a bare value on the left).
private lemma choreoRed_val_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {v : Val} {lbl : CLabel} {Δ' : Choreo} (h : ChoreoRed F D Γ (.val v) lbl Δ') : False := by
  generalize hEq : Choreo.val v = Δ0 at h
  cases h with
  | commute f a m _ => exact absurd hEq.symm (frame_fill_ne_val f _ v)
  | _ => simp_all

-- Values are never a redex (for any process).
private lemma redexAt_not_val {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx} {p : PName} {v : Val}
    (h : redexAt F D Γ p (.val v)) : False := by
  cases h with
  | norm _ _ hRed => exact choreoRed_val_false hRed
  | step _ _ _ hRed _ => exact choreoRed_val_false hRed

-- A context filled by a redex is never (equal to) a value.
private lemma evalCtx_fill_not_val {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx} {p : PName}
    {ctx : EvalCtx} {Δ : Choreo} (hRedex : redexAt F D Γ p Δ) {v : Val}
    (hv : ctx.fill Δ = .val v) : False :=
  redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex)

-- If (X.app Y) takes a labeled step in which p participates, and X is not a value,
-- the only possible rule is (commute), whose label is .norm — but pnLbl .norm = ∅,
-- contradicting p ∈ pnLbl lbl.
private lemma choreoRed_app_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {X Y Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (X.app Y) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hNotVal : ∀ v, X ≠ .val v) : False := by
  generalize hEq : Choreo.app X Y = M0 at hRed
  cases hRed with
  | com _ _ _ => injection hEq with h1 h2; exact hNotVal _ h1
  | app _ _ _ => injection hEq with h1 h2; exact hNotVal _ h1
  | commute f a m _ => simp [pnLbl] at hpLbl
  | _ => injection hEq

-- Convenience form of the above: the hole is filled by a redex, hence never a value.
private lemma choreoRed_app_redex_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {ctx : EvalCtx} {Δ2 Y Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ ((ctx.fill Δ2).app Y) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hRedex : redexAt F D (ctx.boundVariables ++ Γ) p Δ2) : False :=
  choreoRed_app_step_false hRed hpLbl
    (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- Symmetric version: (val V).app Y stepping — (app) needs V = lam (norm-labeled, ruled out
-- via pnLbl), (com) needs Y to be a value.
private lemma choreoRed_valapp_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {V : Val} {Y Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ ((Choreo.val V).app Y) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hNotVal : ∀ v, Y ≠ .val v) : False := by
  generalize hEq : Choreo.app (Choreo.val V) Y = M0 at hRed
  cases hRed with
  | com _ _ _ => injection hEq with h1 h2; exact hNotVal _ h2
  | app _ _ _ => simp [pnLbl] at hpLbl
  | commute f a m _ => simp [pnLbl] at hpLbl
  | _ => injection hEq

private lemma choreoRed_valapp_redex_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {V : Val} {ctx : EvalCtx} {Δ2 Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ ((Choreo.val V).app (ctx.fill Δ2)) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hRedex : redexAt F D (ctx.boundVariables ++ Γ) p Δ2) : False :=
  choreoRed_valapp_step_false hRed hpLbl
    (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- If (ite r X mt me) takes a labeled step in which p participates, and X is not a value,
-- the only possible rule is (commute) — ruled out via pnLbl exactly as above.
private lemma choreoRed_ite_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {r : PName} {X mt me Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (Choreo.ite r X mt me) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hNotVal : ∀ v, X ≠ .val v) : False := by
  generalize hEq : Choreo.ite r X mt me = M0 at hRed
  cases hRed with
  | ifTrue _ _ _ => injection hEq with _ h _; exact hNotVal _ h
  | ifFalse _ _ _ => injection hEq with _ h _; exact hNotVal _ h
  | commute f a m _ => simp [pnLbl] at hpLbl
  | _ => injection hEq

private lemma choreoRed_ite_redex_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {r : PName} {ctx : EvalCtx} {Δ2 mt me Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (Choreo.ite r (ctx.fill Δ2) mt me) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hRedex : redexAt F D (ctx.boundVariables ++ Γ) p Δ2) : False :=
  choreoRed_ite_step_false hRed hpLbl
    (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- Every notion-of-reduction rule's label participants are already among the input
-- term's participants (checked against every ChoreoRed constructor: com/select include
-- their {p,q} directly, letVal/ifTrue/ifFalse/def_ embed the label verbatim in pnChoreo,
-- handle/return_ go through pnCHandler ⊇ pnEff h.eff = h.eff.params.toFinset). The only
-- rules with label = .norm (app, commute) are vacuous since pnLbl .norm = ∅.
private lemma choreoRed_mem_of_label {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {Δ Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ Δ lbl Δ') (hp : p ∈ pnLbl lbl) : p ∈ pnChoreo Γ Δ := by
  cases hRed with
  | com p' q' c =>
      simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [pnChoreo, pnVal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
  | select p' q' l m =>
      simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [pnChoreo, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
  | app _ _ _ => simp [pnLbl] at hp
  | letVal ty v m =>
      simp only [pnLbl] at hp
      simp only [pnChoreo, Finset.mem_union]
      simp at hp
      tauto
  | ifTrue p' mt me =>
      simp only [pnLbl, Finset.mem_singleton] at hp
      simp only [pnChoreo, Finset.mem_union, Finset.mem_singleton]
      tauto
  | ifFalse p' mt me =>
      simp only [pnLbl, Finset.mem_singleton] at hp
      simp only [pnChoreo, Finset.mem_union, Finset.mem_singleton]
      tauto
  | def_ f ps qs t ē body hD hLen hNodup => simp only [pnLbl] at hp; simp only [pnChoreo]; exact hp
  | commute f a m _ => simp [pnLbl] at hp
  | handle sig ctx h v hSteppableAll hSig hName hNotBound =>
      simp only [pnLbl] at hp
      obtain ⟨eff, tx, tk, eb, tr, rb⟩ := h
      simp only [CHandler.eff] at hp
      simp only [pnChoreo, pnCHandler, Choreo.pnEff, Finset.mem_union]
      tauto
  | return_ h v =>
      simp only [pnLbl] at hp
      obtain ⟨eff, tx, tk, eb, tr, rb⟩ := h
      simp only [CHandler.eff] at hp
      simp only [pnChoreo, pnCHandler, Choreo.pnEff, Finset.mem_union]
      tauto

-- Every redexAt witness that isn't the process-independent .norm case puts p among Δ's
-- participants: for .step this is choreoRed_mem_of_label; for the structural
-- .letIn/.ite/.handle constructors, p's membership condition is literally embedded in
-- (a superset of) pnChoreo of the whole term.
private lemma redexAt_nonnorm_mem {Γ : TyCtx} {Δ : Choreo} {p : PName} {Δ' : Choreo}
    {F : List CEffSig} {D : List CProcDef} {lbl : CLabel}
    (hStep : ChoreoRed F D Γ Δ lbl Δ') (hp : p ∈ pnLbl lbl) : p ∈ pnChoreo Γ Δ :=
  choreoRed_mem_of_label hStep hp

private lemma redexAt_letIn_mem {Γ : TyCtx}
    {t : Ty} {M1 : Choreo} {p : PName}
    (hp : p ∈ pnTy t \ (pnChoreo Γ M1)) (M2 : Choreo) :
    p ∈ pnChoreo Γ (Choreo.letIn t M1 M2) := by
  simp only [Finset.mem_sdiff] at hp
  simp only [pnChoreo, Finset.mem_union]
  tauto

private lemma redexAt_ite_mem {Γ : TyCtx}
    {r : PName} {M M1 M2 : Choreo} {p : PName}
    (hp : p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M) :
    p ∈ pnChoreo Γ (Choreo.ite r M M1 M2) := by
  simp only [Finset.mem_sdiff, Finset.mem_union] at hp
  simp only [pnChoreo, Finset.mem_union]
  tauto

private lemma redexAt_handle_mem {Γ : TyCtx}
    {M : Choreo} {H : CHandler} {p : PName}
    (hp : p ∈ pnCHandler Γ H \ pnChoreo Γ M) :
    p ∈ pnChoreo Γ (Choreo.handle M H) := by
  simp only [Finset.mem_sdiff] at hp
  simp only [pnChoreo, Finset.mem_union]
  tauto

-- Packages redexAt's five constructors into a clean dichotomy: either Δ norm-reduces
-- (ruled out separately via normalForm), or p is among Δ's participants.
private lemma redexAt_mem_or_norm {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {Δ : Choreo} {p : PName} (h : redexAt F D Γ p Δ) :
    p ∈ pnChoreo Γ Δ ∨ ∃ Δ', ChoreoRed F D Γ Δ .norm Δ' := by
  cases h with
  | norm _ Δ' hRed => exact Or.inr ⟨Δ', hRed⟩
  | step _ _ _ hRed hp => exact Or.inl (redexAt_nonnorm_mem hRed hp)
  | letIn _ _ M2 hp => exact Or.inl (redexAt_letIn_mem hp M2)
  | ite _ _ _ _ hp => exact Or.inl (redexAt_ite_mem hp)
  | handle _ _ hp => exact Or.inl (redexAt_handle_mem hp)
  | app_raise m2 H ctx sig _ _ _ _ hp =>
    -- p ∈ H.eff.params ⊆ pn(ctx[raise H.eff m2]) ⊆ pn(handle ctx[…] H)
    refine Or.inl ?_
    simp only [pnChoreo, Finset.mem_union]
    exact Or.inl (lem_pn_raise_sub_pnChoreo Γ ctx H.eff m2 (Finset.mem_sdiff.mp hp).1)
  | app_com_recv q m2 hp => exact Or.inl (by simp [pnChoreo, pnVal])

-- Workhorse: inside a normal form, a redex at p forces p to be a participant of the whole
-- term.  (The .norm alternative of redexAt_mem_or_norm is exactly what normalForm forbids.)
private lemma redexAt_mem_fill {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {ctx : EvalCtx} {Δ : Choreo} {p : PName}
    (hNorm : normalForm F D Γ (ctx.fill Δ))
    (hRed : redexAt F D (ctx.boundVariables ++ Γ) p Δ) :
    p ∈ pnChoreo Γ (ctx.fill Δ) := by
  rcases redexAt_mem_or_norm hRed with hMem | ⟨Δ', hRedNorm⟩
  · exact (Choreo.evalCtx_fill_pn Γ ctx Δ).2.2 hMem
  · exact absurd ⟨Δ', hRedNorm⟩ (hNorm ctx Δ rfl)

-- normalForm is inherited by the subterm underneath a single Frame layer: if nothing anywhere
-- in `f.fill X` admits a .norm step, the same holds for X alone (composing with `f`'s own
-- context reaches every position reachable from within X).
private lemma normalForm_frame_sub {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {f : Frame} {X : Choreo} (hNorm : normalForm F D Γ (f.fill X)) : normalForm F D Γ X := by
  intro ctx' Δ' hEq'
  exact hNorm (.frame f ctx') Δ' (by simp [EvalCtx.fill, hEq'])

-- Same as normalForm_frame_sub, but for an AnsCtx layer: peeling it off shifts the
-- typing context by the layer's own binders (nonempty only for .letA).
private lemma normalForm_ans_sub {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {a : AnsCtx} {X : Choreo} (hNorm : normalForm F D Γ (a.fill X)) :
    normalForm F D (a.binders ++ Γ) X := by
  intro ctx' Δ' hEq'
  have hb : (EvalCtx.ans a ctx').boundVariables = ctx'.boundVariables ++ a.binders := by
    cases a <;> simp [EvalCtx.boundVariables, AnsCtx.binders]
  have hthis := hNorm (.ans a ctx') Δ' (by simp [EvalCtx.fill, hEq'])
  rwa [hb, List.append_assoc] at hthis

-- ctx.fill(raise eff v) is never a bare value, regardless of ctx (Frame/AnsCtx.fill
-- never produce .val, and the raise-application itself is .app-shaped).
private lemma raise_ctx_not_val {ctx : EvalCtx} {eff : Effect} {M : Choreo} {w : Val} :
    ctx.fill (.app (.val (.raise eff)) M) ≠ .val w := by
  cases ctx with
  | nil => simp [EvalCtx.fill]
  | frame f rest => exact frame_fill_ne_val f _ w
  | ans a rest => exact ansCtx_fill_ne_val a _ w

-- The bare raise-application never satisfies redexAt (no rule reduces it, and it isn't
-- letIn/ite/handle shaped); its .norm case is excluded via normalForm at the given position.
private lemma redexAt_not_raise {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx} {p : PName}
    {eff : Effect} {M : Choreo}
    (hNormHere : normalForm F D Γ (Choreo.app (Choreo.val (Val.raise eff)) M))
    (hRedex : redexAt F D Γ p (Choreo.app (Choreo.val (Val.raise eff)) M)) :
    False := by
  cases hRedex with
  | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormHere .nil _ rfl)
  | step _ Δ' lbl hRed hp =>
    generalize hEq2 : Choreo.app (Choreo.val (Val.raise eff)) M = M0 at hRed
    cases hRed with
    | com _ _ _ => simp at hEq2
    | app _ _ _ => simp at hEq2
    | commute f a m _ => simp [pnLbl] at hp
    | _ => simp at hEq2

-- Base case of the ctx0-induction below: ctx0 = nil, i.e. rest2.fill Δ2 = raise_term directly.
private lemma raise_base_absurd {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx} {p : PName}
    {rest2 : EvalCtx} {Δ2 : Choreo} {eff : Effect} {M : Choreo}
    (hEq : rest2.fill Δ2 = Choreo.app (Choreo.val (Val.raise eff)) M)
    (hM : (∃ w : Val, M = Choreo.val w) ∨ p ∉ pnChoreo Γ M)
    (hRed2p : redexAt F D (rest2.boundVariables ++ Γ) p Δ2)
    (hNormSub : normalForm F D Γ (rest2.fill Δ2)) : False := by
  cases rest2 with
  | nil =>
    simp only [EvalCtx.fill] at hEq
    subst hEq
    exact redexAt_not_raise hNormSub hRed2p
  | frame f rest2' =>
    cases f with
    | appL Y =>
      simp only [EvalCtx.fill, Frame.fill] at hEq
      injection hEq with h1 h2
      exact evalCtx_fill_not_val hRed2p h1
    | appR V =>
      simp only [EvalCtx.fill, Frame.fill] at hEq
      injection hEq with h1 h2
      -- h2 : rest2'.fill Δ2 = M.  Either M is a value (absurd: a redex fills no value),
      -- or p ∉ pn(M) while p is a participant of the redex sitting inside it.
      rcases hM with ⟨w, rfl⟩ | hpM
      · exact evalCtx_fill_not_val hRed2p h2
      · refine hpM (h2 ▸ redexAt_mem_fill ?_ hRed2p)
        exact normalForm_frame_sub (f := Frame.appR V)
          (by simpa [EvalCtx.fill, Frame.fill] using hNormSub)
    | ite _ _ _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | letL _ _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | handle _ => simp [EvalCtx.fill, Frame.fill] at hEq
  | ans a rest2' =>
    cases a with
    | letA _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq
    | selA _ _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq

-- Two INDEPENDENT raise-decompositions of the SAME term, for DIFFERENT target effects,
-- can never coexist. Structurally: either the two EvalCtx spines clash outright (app/ite/
-- letIn/handle shape mismatches, or one side collapsing to a bare value via
-- raise_ctx_not_val), or matching layers (appL/appL, appR/appR, ite/ite, letL/letL,
-- handle/handle) recurse via ih, or the spines "cross" at a letL/letA boundary — in which
-- case the frozen value/body slot on one side is already known (via
-- lem_pn_raise_sub_pnChoreo) to contain p as a participant, contradicting the other side's
-- Steppable requirement that this very slot be free of p.
private lemma raise_vs_raise_absurd
    {H H' : CHandler} {M M' : Choreo} {p : PName}
    (hHNe : H.eff ≠ H'.eff)
    (hpMem : p ∈ H.eff.params.toFinset) (hpMem' : p ∈ H'.eff.params.toFinset) :
    ∀ (ctx0 : EvalCtx) (Γ : TyCtx) (ctx0' : EvalCtx),
    SteppableAll H.eff.params Γ ctx0 → SteppableAll H'.eff.params Γ ctx0' →
    -- Each raise argument is either a value, or p is absent from it.  Only the two
    -- `appR`-vs-`nil` cases below consume these; without them the statement is false
    -- (`raise_H' (raise_H v)` decomposes both ways).
    ((∃ w : Val, M = Choreo.val w) ∨ p ∉ pnChoreo (ctx0.boundVariables ++ Γ) M) →
    ((∃ w : Val, M' = Choreo.val w) ∨ p ∉ pnChoreo (ctx0'.boundVariables ++ Γ) M') →
    ctx0.fill (Choreo.app (Choreo.val (Val.raise H.eff)) M) =
      ctx0'.fill (Choreo.app (Choreo.val (Val.raise H'.eff)) M') →
    False := by
  intro ctx0
  induction ctx0 with
  | nil =>
    intro Γ ctx0' _ _ hM _ hEq
    cases ctx0' with
    | nil =>
      injection hEq with h1 _
      injection h1 with h1'
      injection h1' with h1''
      exact hHNe h1''
    | frame f' ctx0'' =>
      cases f' with
      | appL Y' =>
        simp only [EvalCtx.fill, Frame.fill] at hEq
        injection hEq with h1 _
        exact raise_ctx_not_val h1.symm
      | appR V' =>
        simp only [EvalCtx.fill, Frame.fill] at hEq
        injection hEq with _ h2
        -- h2 : M = ctx0''[raise H'.eff M'].  Mirror of the appR-vs-nil case below.
        rcases hM with ⟨w, rfl⟩ | hpM
        · exact raise_ctx_not_val h2.symm
        · simp only [EvalCtx.boundVariables, List.nil_append] at hpM
          exact hpM (h2 ▸ lem_pn_raise_sub_pnChoreo Γ ctx0'' H'.eff M' hpMem')
      | ite _ _ _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | letL _ _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | handle _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | ans a' ctx0'' => cases a' <;> simp [EvalCtx.fill, AnsCtx.fill] at hEq
  | frame f ctx0_smaller ih =>
    intro Γ ctx0' hSteppableAll hSteppableAll' hM hM' hEq
    have hSA : SteppableAll H.eff.params Γ ctx0_smaller :=
      fun r hr => by cases hSteppableAll r hr with | frame _ _ _ h => exact h
    cases ctx0' with
    | nil =>
      cases f with
      | appL Y =>
        simp only [EvalCtx.fill, Frame.fill] at hEq
        injection hEq with h1 _
        exact raise_ctx_not_val h1
      | appR V =>
        simp only [EvalCtx.fill, Frame.fill] at hEq
        injection hEq with _ h2
        -- h2 : ctx0_smaller[raise H.eff v] = M'.  If M' is a value this is absurd;
        -- otherwise p ∈ H.eff.params ⊆ pn(M'), contradicting hM'.
        rcases hM' with ⟨w, rfl⟩ | hpM'
        · exact raise_ctx_not_val h2
        · simp only [EvalCtx.boundVariables, List.nil_append] at hpM'
          exact hpM' (h2 ▸ lem_pn_raise_sub_pnChoreo Γ ctx0_smaller H.eff M hpMem)
      | ite _ _ _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | letL _ _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | handle _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | frame f' ctx0'_smaller =>
      have hSA' : SteppableAll H'.eff.params Γ ctx0'_smaller :=
        fun r hr => by cases hSteppableAll' r hr with | frame _ _ _ h => exact h
      cases f with
      | appL Y =>
        cases f' with
        | appL Y' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 _
          exact ih Γ ctx0'_smaller hSA hSA' (by simpa [EvalCtx.boundVariables] using hM) (by simpa [EvalCtx.boundVariables] using hM') h1
        | appR V' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 _
          exact raise_ctx_not_val h1
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | appR V =>
        cases f' with
        | appR V' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with _ h2
          exact ih Γ ctx0'_smaller hSA hSA' (by simpa [EvalCtx.boundVariables] using hM) (by simpa [EvalCtx.boundVariables] using hM') h2
        | appL Y' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 _
          exact raise_ctx_not_val h1.symm
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | ite r M1 M2 =>
        cases f' with
        | ite r' M1' M2' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with _ h2 _ _
          exact ih Γ ctx0'_smaller hSA hSA' (by simpa [EvalCtx.boundVariables] using hM) (by simpa [EvalCtx.boundVariables] using hM') h2
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | letL t M2 =>
        cases f' with
        | letL t' M2' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with _ h2 _
          exact ih Γ ctx0'_smaller hSA hSA' (by simpa [EvalCtx.boundVariables] using hM) (by simpa [EvalCtx.boundVariables] using hM') h2
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | handle Hf =>
        cases f' with
        | handle Hf' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 _
          exact ih Γ ctx0'_smaller hSA hSA' (by simpa [EvalCtx.boundVariables] using hM) (by simpa [EvalCtx.boundVariables] using hM') h1
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | ans a' ctx0'_smaller =>
      cases f with
      | letL t M2 =>
        cases a' with
        | letA t' m' =>
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with _ h2 _
          have hpInM' : p ∈ pnChoreo Γ m' :=
            h2 ▸ lem_pn_raise_sub_pnChoreo Γ ctx0_smaller H.eff M hpMem
          cases hSteppableAll' p (List.mem_toFinset.mp hpMem') with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.pn, Finset.mem_union, not_or] at hPn
            exact hPn.2 hpInM'
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | _ =>
        cases a' with
        | letA _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
  | ans a ctx0_smaller ih =>
    intro Γ ctx0' hSteppableAll hSteppableAll' hM hM' hEq
    cases a with
    | selA r s l =>
      have hSA : SteppableAll H.eff.params Γ ctx0_smaller :=
        fun r' hr' => by cases hSteppableAll r' hr' with | ans _ _ _ _ h => simpa using h
      cases ctx0' with
      | nil => simp [EvalCtx.fill, AnsCtx.fill] at hEq
      | frame f' ctx0'_smaller => cases f' <;> simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans a' ctx0'_smaller =>
        cases a' with
        | selA r' s' l' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with _ _ _ h4
          have hSA' : SteppableAll H'.eff.params Γ ctx0'_smaller :=
            fun r'' hr'' => by cases hSteppableAll' r'' hr'' with | ans _ _ _ _ h => simpa using h
          exact ih Γ ctx0'_smaller hSA hSA' (by simpa [EvalCtx.boundVariables] using hM) (by simpa [EvalCtx.boundVariables] using hM') h4
        | letA _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq
    | letA t m =>
      have hSA : SteppableAll H.eff.params (t :: Γ) ctx0_smaller :=
        fun r' hr' => by cases hSteppableAll r' hr' with | ans _ _ _ _ h => simpa using h
      cases ctx0' with
      | nil => simp [EvalCtx.fill, AnsCtx.fill] at hEq
      | frame f' ctx0'_smaller =>
        cases f' with
        | letL t' M2' =>
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with _ h2 _
          have hpInM : p ∈ pnChoreo Γ m := by
            rw [h2]; exact lem_pn_raise_sub_pnChoreo Γ ctx0'_smaller H'.eff M' hpMem'
          cases hSteppableAll p (List.mem_toFinset.mp hpMem) with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.pn, Finset.mem_union, not_or] at hPn
            exact hPn.2 hpInM
        | _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans a' ctx0'_smaller =>
        cases a' with
        | letA t' m' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with h1 _ h3
          subst h1
          have hSA' : SteppableAll H'.eff.params (t :: Γ) ctx0'_smaller :=
            fun r' hr' => by cases hSteppableAll' r' hr' with | ans _ _ _ _ h => simpa using h
          exact ih (t :: Γ) ctx0'_smaller hSA hSA' (by simpa [EvalCtx.boundVariables, List.append_assoc] using hM) (by simpa [EvalCtx.boundVariables, List.append_assoc] using hM') h3
        | selA _ _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq

-- If (letIn t X m) takes a labeled step in which p participates, and X is not a value,
-- the only possible rule is (commute) — ruled out via pnLbl exactly as above.
private lemma choreoRed_letIn_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {t : Ty} {X m Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (Choreo.letIn t X m) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hNotVal : ∀ v, X ≠ .val v) : False := by
  generalize hEq : Choreo.letIn t X m = M0 at hRed
  cases hRed with
  | letVal _ _ _ => injection hEq with _ h _; exact hNotVal _ h
  | commute f a m _ => simp [pnLbl] at hpLbl
  | _ => injection hEq

private lemma choreoRed_letIn_redex_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {t : Ty} {ctx : EvalCtx} {Δ2 m Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (Choreo.letIn t (ctx.fill Δ2) m) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hRedex : redexAt F D (ctx.boundVariables ++ Γ) p Δ2) : False :=
  choreoRed_letIn_step_false hRed hpLbl
    (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- Inductive step of the ctx0-induction, "rest2 = nil" sub-case: Δ2 = f.fill(ctx0'.fill(raise))
-- directly. appL/appR/ite/letL all resolve via not-a-value (norm/step) plus, for ite/letL,
-- the structural redexAt case is ruled out via lem_pn_raise_sub_pnChoreo + p,q ∈ H.eff.params.
-- The `handle H'` sub-case goes through raise_vs_raise_absurd: an `app_raise` redex there
-- would give a second raise-decomposition of the same term for a *different* effect, which
-- its own `p ∉ pn(m2)` side condition rules out.
private lemma raise_frame_direct_absurd {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {H : CHandler} {M0 : Choreo} {p: PName} {f : Frame} {ctx0' : EvalCtx}
    (hpMem : p ∈ H.eff.params.toFinset)
    (hSteppableAll' : SteppableAll H.eff.params Γ ctx0')
    (hNotBound : H.eff ∉ (EvalCtx.frame f ctx0').boundHandlers)
    (hM0 : (∃ w : Val, M0 = Choreo.val w) ∨ p ∉ pnChoreo (ctx0'.boundVariables ++ Γ) M0)
    (hRed2p : redexAt F D Γ p
      (f.fill (ctx0'.fill (Choreo.app (Choreo.val (Val.raise H.eff)) M0))))
    (hNormSub : normalForm F D Γ
      (f.fill (ctx0'.fill (Choreo.app (Choreo.val (Val.raise H.eff)) M0)))) :
    False := by
  cases f with
  | appL Y =>
    -- generalize the hole content so that `app_com_recv`'s index `.app (.val (.com q p)) m2`
    -- can be unified away (dependent elimination cannot solve it in place)
    simp only [Frame.fill] at hRed2p
    generalize hX : ctx0'.fill (Choreo.app (Choreo.val (Val.raise H.eff)) M0) = X
      at hRed2p
    cases hRed2p with
    | norm _ _ hRed =>
      subst hX; exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' lbl hRed hp =>
      subst hX; exact choreoRed_app_step_false hRed hp (fun _ => raise_ctx_not_val)
    | app_com_recv q m2 hp => exact raise_ctx_not_val hX
  | appR V =>
    cases hRed2p with
    | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' lbl hRed hp =>
      exact choreoRed_valapp_step_false hRed hp (fun _ => raise_ctx_not_val)
    | app_com_recv q m2 hp =>
      -- p ∈ H.eff.params ⊆ pn(ctx0'[raise H.eff v]) = pn(m2), contradicting p ∉ pn(m2)
      exact hp (lem_pn_raise_sub_pnChoreo Γ ctx0' H.eff M0 hpMem)
  | ite r M1 M2' =>
    cases hRed2p with
    | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' lbl hRed hp =>
      exact choreoRed_ite_step_false hRed hp (fun _ => raise_ctx_not_val)
    | ite _ _ _ _ hp =>
      exact (Finset.mem_sdiff.mp hp).2 (lem_pn_raise_sub_pnChoreo Γ ctx0' H.eff M0 hpMem)
  | letL t M2' =>
    cases hRed2p with
    | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' lbl hRed hp =>
      exact choreoRed_letIn_step_false hRed hp (fun _ => raise_ctx_not_val)
    | letIn _ _ _ hp =>
      exact (Finset.mem_sdiff.mp hp).2 (lem_pn_raise_sub_pnChoreo Γ ctx0' H.eff M0 hpMem)
        -- (Finset.mem_union_left _ (lem_pn_raise_sub_pnChoreo Γ ctx0' H.eff v hpMem))
  | handle H' =>
    have hHNe : H.eff ≠ H'.eff := by
      simp only [EvalCtx.boundHandlers, List.mem_append, List.mem_singleton, not_or] at hNotBound
      exact hNotBound.2
    -- as in the appL case, generalize the hole so `app_raise`'s index unifies
    simp only [Frame.fill] at hRed2p
    generalize hX : ctx0'.fill (Choreo.app (Choreo.val (Val.raise H.eff)) M0) = X
      at hRed2p
    cases hRed2p with
    | norm _ _ hRed =>
      subst hX; exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' lbl hRed hp =>
      subst hX
      generalize hEq : Choreo.handle (ctx0'.fill (Choreo.app (Choreo.val (Val.raise H.eff)) M0)) H' = M0 at hRed
      cases hRed with
      | return_ _ v'' =>
        injection hEq with h1 _
        exact raise_ctx_not_val h1
      | commute f a m _ => simp [pnLbl] at hp
      | handle sig ctx0'' h'' v'' hSteppableAll'' hSig hName hNotBound'' =>
        injection hEq with hEqFill hHeq
        subst hHeq
        simp only [pnLbl] at hp
        -- put the (value-argument) H'-side first so its disjunct is trivial
        exact raise_vs_raise_absurd (Ne.symm hHNe) hp hpMem ctx0'' Γ ctx0'
          hSteppableAll'' hSteppableAll' (Or.inl ⟨v'', rfl⟩) hM0 hEqFill.symm
      | _ => simp at hEq
    | handle m'' H''' hp'' =>
      exact (Finset.mem_sdiff.mp hp'').2
        (hX ▸ lem_pn_raise_sub_pnChoreo Γ ctx0' H.eff M0 hpMem)
    | app_raise m2 H'' ctx sig hSig hSigName hSteppable hNotBound2 hp2 =>
      -- The handled term admits two raise-decompositions, for the distinct effects
      -- H.eff and H'.eff.  The `app_raise` side gives p ∉ pn(m2), which is exactly the
      -- disjunct raise_vs_raise_absurd needs when m2 is not a value.
      exact raise_vs_raise_absurd hHNe hpMem (Finset.mem_sdiff.mp hp2).1 ctx0' Γ ctx
        hSteppableAll' hSteppable hM0 (Or.inr (Finset.mem_sdiff.mp hp2).2) hX


-- The full ctx0-induction: rest2.fill Δ2 = ctx0.fill(raise H.eff v) is impossible whenever
-- ctx0 is steppable throughout for H.eff.params, p and q both lie in H.eff.params, Δ2 is a
-- redex at both, rest2 is steppable at q, and nothing here is a norm-redex. Combines
-- raise_base_absurd (ctx0 = nil), raise_frame_direct_absurd (rest2 = nil at a deeper level),
-- matching-shape recursion via ih, value-forcing for mismatched app frames, and the
-- Steppable + lem_pn_raise_sub_pnChoreo argument for the letL/letA cross case.
private lemma raise_vs_ctx0_absurd
    {F : List CEffSig} {D : List CProcDef} {H : CHandler} {Marg : Choreo} {p q : PName} :
    ∀ (ctx0 : EvalCtx) (Γ : TyCtx) (rest2 : EvalCtx) (Δ2 : Choreo),
    SteppableAll H.eff.params Γ ctx0 →
    H.eff ∉ ctx0.boundHandlers →
    p ∈ H.eff.params.toFinset → q ∈ H.eff.params.toFinset →
    ((∃ w : Val, Marg = Choreo.val w) ∨ p ∉ pnChoreo (ctx0.boundVariables ++ Γ) Marg) →
    rest2.fill Δ2 = ctx0.fill (Choreo.app (Choreo.val (Val.raise H.eff)) Marg) →
    Steppable q Γ rest2 →
    redexAt F D (rest2.boundVariables ++ Γ) p Δ2 → redexAt F D (rest2.boundVariables ++ Γ) q Δ2 →
    normalForm F D Γ (rest2.fill Δ2) →
    False := by
  intro ctx0
  induction ctx0 with
  | nil =>
    intro Γ rest2 Δ2 _ _ _ _ hM0 hEq _ hRed2p _ hNormSub
    simp only [EvalCtx.fill] at hEq
    exact raise_base_absurd hEq (by simpa [EvalCtx.boundVariables] using hM0) hRed2p hNormSub
  | frame f ctx0' ih =>
    intro Γ rest2 Δ2 hSteppableAll hNotBound hpMem hqMem hM0 hEq hSteppable2 hRed2p hRed2q hNormSub
    have hSteppableAll' : SteppableAll H.eff.params Γ ctx0' :=
      fun r hr => by cases (hSteppableAll r hr) with | frame _ _ _ h => exact h
    have hNotBound' : H.eff ∉ ctx0'.boundHandlers := by
      cases f with
      | handle Hf =>
        simp only [EvalCtx.boundHandlers, List.mem_append, List.mem_singleton, not_or] at hNotBound
        exact hNotBound.1
      | _ => simpa only [EvalCtx.boundHandlers] using hNotBound
    cases rest2 with
    | nil =>
      simp only [EvalCtx.fill] at hEq
      subst hEq
      exact raise_frame_direct_absurd hpMem hSteppableAll' hNotBound
        (by simpa [EvalCtx.boundVariables] using hM0) hRed2p hNormSub
    | frame f' rest2' =>
      have hSteppableRest2 : Steppable q Γ rest2' := by
        cases hSteppable2 with | frame _ _ _ h => exact h
      cases f with
      | appL Y =>
        cases f' with
        | appL Y' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem (by simpa [EvalCtx.boundVariables] using hM0) h1 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (f := Frame.appL Y') hNormSub)
        | appR V' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 _
          exact raise_ctx_not_val h1.symm
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | appR V =>
        cases f' with
        | appR V' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem (by simpa [EvalCtx.boundVariables] using hM0) h2 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (f := Frame.appR V') hNormSub)
        | appL Y' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 _
          exact evalCtx_fill_not_val hRed2p h1
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | ite r M1 M2'' =>
        cases f' with
        | ite r' M1' M2''' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2 h3 h4
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem (by simpa [EvalCtx.boundVariables] using hM0) h2 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (f := Frame.ite r' M1' M2''') hNormSub)
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | letL t M2'' =>
        cases f' with
        | letL t' M2''' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2 h3
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem (by simpa [EvalCtx.boundVariables] using hM0) h2 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (f := Frame.letL t' M2''') hNormSub)
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | handle H' =>
        cases f' with
        | handle H'' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem (by simpa [EvalCtx.boundVariables] using hM0) h1 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (f := Frame.handle H'') hNormSub)
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | ans a' rest2' =>
      cases f with
      | letL t M2'' =>
        cases a' with
        | letA t' M2''' =>
          -- rest2 = ans(letA t' M2''') rest2': value-slot ↔ value-slot alignment gives
          -- M2''' = ctx0'.fill(raise), body-slot alignment gives M2'' = rest2'.fill Δ2.
          -- Steppable q Γ rest2 forces q ∉ pnChoreo Γ M2''', contradicting
          -- H.eff.params ⊆ pnChoreo Γ (ctx0'.fill(raise)) (lem_pn_raise_sub_pnChoreo) via q ∈ H.eff.params.
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 h3
          cases hSteppable2 with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.pn, Finset.mem_union, not_or] at hPn
            exact hPn.2 (by rw [h2]; exact lem_pn_raise_sub_pnChoreo Γ ctx0' H.eff Marg hqMem)
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | _ =>
        cases a' with
        | letA _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
  | ans a ctx0' ih =>
    intro Γ rest2 Δ2 hSteppableAll hNotBound hpMem hqMem hM0 hEq hSteppable2 hRed2p hRed2q hNormSub
    have hNotBound' : H.eff ∉ ctx0'.boundHandlers := by simpa only [EvalCtx.boundHandlers] using hNotBound
    cases a with
    | selA r s l =>
      -- selA binds nothing, so Γ is unchanged for ctx0' — same shape as the frame case above.
      have hSteppableAll' : SteppableAll H.eff.params Γ ctx0' := fun r' hr' => by
        cases hSteppableAll r' hr' with | ans _ _ _ _ h => simpa using h
      have hpNotRS : p ≠ r ∧ p ≠ s := by
        cases hSteppableAll p (List.mem_toFinset.mp hpMem) with
        | ans _ _ _ hPn _ => simpa [AnsCtx.pn, not_or] using hPn
      cases rest2 with
      | nil =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hEq
        subst hEq
        cases hRed2p with
        | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
        | step _ Δ' lbl hRed hp =>
          generalize hEq2 : Choreo.select r s l
              (ctx0'.fill (Choreo.app (Choreo.val (Val.raise H.eff)) Marg)) = M0 at hRed
          cases hRed with
          | select _ _ _ _ =>
            injection hEq2 with hr hs _ _
            simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with hp | hp
            · exact hpNotRS.1 (hr ▸ hp)
            · exact hpNotRS.2 (hs ▸ hp)
          | commute f a m _ => simp [pnLbl] at hp
          | _ => simp at hEq2
      | frame f2 rest2' => cases f2 <;> simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans a2 rest2' =>
        cases a2 with
        | selA r' s' l' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 h3 h4
          have hSteppableRest2 : Steppable q Γ rest2' := by
            cases hSteppable2 with | ans _ _ _ _ h => simpa using h
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem (by simpa [EvalCtx.boundVariables] using hM0) h4 hSteppableRest2 hRed2p hRed2q
            (by simpa using normalForm_ans_sub (a := AnsCtx.selA r' s' l') hNormSub)
        | letA _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq
    | letA t m =>
      -- letA shifts Γ to t :: Γ for ctx0' (per Steppable.ans's own unfolding).
      have hSteppableAll' : SteppableAll H.eff.params (t :: Γ) ctx0' := fun r hr => by
        cases hSteppableAll r hr with | ans _ _ _ _ h => simpa using h
      have hpqNotInM : (p ∉ pnTy t ∧ p ∉ pnChoreo Γ m) ∧ q ∉ pnChoreo Γ m := by
        refine ⟨?_, ?_⟩
        · cases hSteppableAll p (List.mem_toFinset.mp hpMem) with
          | ans _ _ _ hPn _ => exact (by simpa [AnsCtx.pn, not_or] using hPn : _ ∧ _)
        · cases hSteppableAll q (List.mem_toFinset.mp hqMem) with
          | ans _ _ _ hPn _ => exact (by simpa [AnsCtx.pn, not_or] using hPn : _ ∧ _).2
      cases rest2 with
      | nil =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hEq
        subst hEq
        -- Δ2 = .letIn t m (ctx0'.fill raise) directly: either m is a value contradicting
        -- p/q ∉ pnChoreo Γ m (via letVal's label ⊆ pnVal Γ v = pnChoreo Γ (.val v)), or
        -- the structural redexAt.letIn case contradicts p/q ∉ pnChoreo (t::Γ) (ctx0'.fill raise)
        -- via lem_pn_raise_sub_pnChoreo at Γ' = t :: Γ.
        cases hRed2p with
        | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
        | step _ Δ' lbl hRed hp =>
          generalize hEq2 : Choreo.letIn t m
              (ctx0'.fill (Choreo.app (Choreo.val (Val.raise H.eff)) Marg)) = M0 at hRed
          cases hRed with
          | letVal _ _ _ =>
            injection hEq2 with ht hm _
            simp [pnLbl] at hp
            absurd hpqNotInM.1
            rw [hm, pnChoreo, not_and_or]; simp
            simp [EvalCtx.boundVariables] at hp; rw [←ht] at hp
            exact hp
          | commute f a m _ => simp [pnLbl] at hp
          | _ => simp at hEq2
        | letIn _ _ _ hp =>
          have hp2 := (Finset.mem_sdiff.mp hp).2
          simp [EvalCtx.boundVariables] at hp2
          simp at hp
          absurd hp.1; exact hpqNotInM.1.1
      | frame f2 rest2' =>
        cases f2 with
        | letL t' M2' =>
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 h3
          rcases redexAt_mem_or_norm hRed2q with hMem | ⟨Δ2', hRedNorm⟩
          · have hMem' : q ∈ pnChoreo Γ (rest2'.fill Δ2) := by
              have := (Choreo.evalCtx_fill_pn Γ rest2' Δ2).2.2
              simp only [EvalCtx.boundVariables] at hMem
              exact this hMem
            rw [h2] at hMem'
            exact hpqNotInM.2 hMem'
          · exact absurd ⟨_, hRedNorm⟩ (hNormSub (.frame (.letL t' M2') rest2') Δ2 rfl)
        | _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans a2 rest2' =>
        cases a2 with
        | letA t' m' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 hEq'
          subst h1; subst h2
          cases hSteppable2 with
          | ans _ _ _ _ hSteppableRest2 =>
            have hNormSub' : normalForm F D (t' :: Γ) (rest2'.fill Δ2) :=
              normalForm_ans_sub (a := AnsCtx.letA t' m') hNormSub
            have hRed2p' : redexAt F D (rest2'.boundVariables ++ t' :: Γ) p Δ2 := by
              simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2p
            have hRed2q' : redexAt F D (rest2'.boundVariables ++ t' :: Γ) q Δ2 := by
              simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2q
            exact ih (t' :: Γ) rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem (by simpa [EvalCtx.boundVariables, List.append_assoc] using hM0) hEq'
              (by simpa using hSteppableRest2) hRed2p' hRed2q' hNormSub'
        | selA _ _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq

lemma lem_normalForm_unique_decomp
    {ctx1 ctx2 : EvalCtx} {Δ1 Δ2 : Choreo}
    (hNorm : normalForm F D Γ M)
    (hDecomp1 : M = ctx1.fill Δ1 ∧ Steppable p Γ ctx1 ∧ redexAt F D (ctx1.boundVariables ++ Γ) p Δ1 ∧ redexAt F D (ctx1.boundVariables ++ Γ) q Δ1)
    (hDecomp2 : M = ctx2.fill Δ2 ∧ Steppable q Γ ctx2 ∧ redexAt F D (ctx2.boundVariables ++ Γ) p Δ2 ∧ redexAt F D (ctx2.boundVariables ++ Γ) q Δ2)
    : ctx1 = ctx2 ∧ Δ1 = Δ2 := by
  rcases hDecomp1 with ⟨hM1, hSteppable1, hRed1p, hRed1q⟩
  rcases hDecomp2 with ⟨hM2, hSteppable2, hRed2p, hRed2q⟩
  induction ctx1 generalizing ctx2 Δ2 M Γ with
  | nil =>
    simp [EvalCtx.fill] at hM1
    subst hM1
    cases hRed1p with
    | norm _ _ hRed1p => exact absurd ⟨_, hRed1p⟩ (hNorm .nil _ rfl)
    | step _ Δ lbl hRed1p hpLbl =>
      cases hRed1q with
      | norm _ _ hRed1q => exact absurd ⟨_, hRed1q⟩ (hNorm .nil _ rfl)
      | step _ Δ' lbl' hRed1q hpLbl' =>
        subst hM2
        cases ctx2 with
        | nil => simp [EvalCtx.fill]
        | frame f2 rest2 =>
          cases f2 with
          | appL M2 =>
            simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables] at *
            exact choreoRed_app_redex_step_false hRed1p hpLbl hRed2p
          | appR V =>
            simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables] at *
            exact choreoRed_valapp_redex_step_false hRed1p hpLbl hRed2p
          | ite r M1 M2 =>
            simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables] at *
            exact choreoRed_ite_redex_step_false hRed1p hpLbl hRed2p
          | letL T M2 =>
            simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables] at *
            exact choreoRed_letIn_redex_step_false hRed1p hpLbl hRed2p
          | handle H =>
            simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables] at *
            generalize hEq : (rest2.fill Δ2).handle H = M0 at hRed1p
            cases hRed1p with
            | return_ _ v =>
              injection hEq with hXv _
              exact evalCtx_fill_not_val hRed2p hXv
            | commute f a m _ => simp [pnLbl] at hpLbl
            | handle sig ctx0 h2 v hSteppableAll hSig hName hNotBound =>
              injection hEq with hEqFill hHeq
              subst hHeq
              simp only [pnLbl] at hpLbl
              generalize hEq3 : (rest2.fill Δ2).handle H = M0 at hRed1q
              cases hRed1q with
              | handle sig' ctx0' h' v' hSteppableAll' hSig' hName' hNotBound' =>
                injection hEq3 with _ hHeq'
                subst hHeq'
                simp only [pnLbl] at hpLbl'
                have hSteppableRest2 : Steppable q Γ rest2 := by
                  cases hSteppable2 with | frame _ _ _ h => exact h
                exact raise_vs_ctx0_absurd ctx0 Γ rest2 Δ2 hSteppableAll hNotBound hpLbl hpLbl'
                  (Or.inl ⟨v, rfl⟩) hEqFill hSteppableRest2 hRed2p hRed2q
                  (normalForm_frame_sub (f := Frame.handle H) hNorm)
              | return_ _ v' =>
                injection hEq3 with hXv _
                exact evalCtx_fill_not_val hRed2q hXv
              | commute f a m _ => simp [pnLbl] at hpLbl'
              | _ => contradiction
            | _ => contradiction
        | ans a2 rest2 =>
          cases a2 with
          | letA T M2 =>
            simp [EvalCtx.fill, AnsCtx.fill] at *
            cases hSteppable2 with
            | ans _ _ _ hPn _ =>
              simp [AnsCtx.pn] at hPn
              generalize hEq : Choreo.letIn T M2 (rest2.fill Δ2) = M0 at hRed1p
              cases hRed1p with
              | letVal ty v m =>
                obtain ⟨rfl, rfl, rfl⟩ := hEq
                generalize hEq' : Choreo.letIn T (Choreo.val v) (rest2.fill Δ2) = M0' at hRed1q
                cases hRed1q with
                | letVal _ v' _ =>
                  obtain ⟨_, _, _⟩ := hEq'
                  simp [pnLbl] at hpLbl'
                  rw [←not_or] at hPn
                  exact hPn hpLbl'
                | commute f a m _ => simp [pnLbl] at hpLbl'
                | _ => contradiction
              | commute f a m _ => simp [pnLbl] at hpLbl
              | _ => contradiction
          | selA r s l =>
            simp [EvalCtx.fill, AnsCtx.fill] at *
            cases hSteppable2 with
            | ans _ _ _ hPn _ =>
              simp [AnsCtx.pn] at hPn
              generalize hΔ'' : Choreo.select r s l (rest2.fill Δ2) = M0 at hRed1q
              cases hRed1q with
              | select _ _ _ _ =>
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hΔ''
                simp [pnLbl] at hpLbl'
                rw [←not_or] at hPn
                contradiction
              | _ => contradiction
      | letIn t m1 m2 hq =>
        generalize hΔ'' : Choreo.letIn t m1 m2 = Δ'' at hRed1p
        cases hRed1p with
        | letVal _ _ _ =>
          obtain ⟨rfl, rfl, rfl⟩ := hΔ''
          cases ctx2 with
          | nil => simp [EvalCtx.fill] at hM2; subst hM2; simp
          | frame f2 rest =>
            cases f2 with
            | letL T' M2' =>
              simp [EvalCtx.fill, Frame.fill] at hM2
              obtain ⟨rfl, hEq, rfl⟩ := hM2
              exact (evalCtx_fill_not_val hRed2p hEq.symm).elim
            | _ => simp [EvalCtx.fill, Frame.fill] at hM2
          | ans a2 rest =>
            cases a2 with
            | letA T' M2' =>
              simp [EvalCtx.fill, AnsCtx.fill] at hM2
              obtain ⟨rfl, hEq, rfl⟩ := hM2
              rw [hEq] at hq
              cases hSteppable2 with
              | ans _ _ _ hPn hSteppableRest2 =>
                simp [AnsCtx.pn] at hPn
                simp at hq; absurd hPn.1; exact hq.1
            | selA r s l => simp [EvalCtx.fill, AnsCtx.fill] at hM2
        | commute => simp [pnLbl] at hpLbl
        | _ => simp at hΔ''
      | ite p' m m1 m2 hp =>
        cases ctx2 with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame f2 rest2 =>
          cases f2 with
          | ite r M1' M2' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨rfl, hEq, rfl, rfl⟩ := hM2
            rw [hEq] at hRed1p
            exact (choreoRed_ite_redex_step_false hRed1p hpLbl hRed2p).elim
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
      | handle m H hp =>
        cases ctx2 with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame f2 rest2 =>
          cases f2 with
          | handle H' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨hEq, rfl⟩ := hM2
            rw [hEq] at hRed1p
            generalize hEq2 : (rest2.fill Δ2).handle H = M0 at hRed1p
            cases hRed1p with
            | return_ _ v =>
              injection hEq2 with hXv _
              exact (evalCtx_fill_not_val hRed2p hXv).elim
            | commute f a m' _ => simp [pnLbl] at hpLbl
            | handle sig ctx0 h2 v hSteppableAll hSig hName hNotBound =>
              rcases redexAt_mem_or_norm hRed2q with hMem | ⟨Δ2', hRedNorm⟩
              · -- q ∈ pnChoreo [] Δ2 lifts to q ∈ pnChoreo [] m = pnChoreo [] (rest2.fill Δ2)
                -- via pnChoreo_mono_nil + evalCtx_fill_pn, contradicting hp's q ∉ pnChoreo [] m.
                -- (No need to go through H.eff.params/lem_pn_raise_sub_pnChoreo at all here.)
                simp [EvalCtx.boundVariables] at hMem
                -- have h1 : q ∈ pnChoreo rest2.boundVariables Δ2 := pnChoreo_mono_nil _ Δ2 hMem
                have h2 : q ∈ pnChoreo Γ (rest2.fill Δ2) :=
                  (Choreo.evalCtx_fill_pn Γ rest2 Δ2).2.2 (by simpa using hMem)
                exact ((Finset.mem_sdiff.mp hp).2 (hEq ▸ h2)).elim
              · absurd hNorm
                simp [normalForm]
                exists (EvalCtx.frame (Frame.handle H) rest2), Δ2
                simp [EvalCtx.fill, Frame.fill, hEq]
                exists Δ2'
            | _ => contradiction
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
      | app_com_recv r m2 hq =>
        -- Δ1 = com_{r,q} m2 with q ∉ pn(m2); mirror of the hRed1p app_com_recv case.
        cases ctx2 with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame f2 rest2 =>
          cases f2 with
          | appL Y =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨hEq, rfl⟩ := hM2
            exact (evalCtx_fill_not_val hRed2p hEq.symm).elim
          | appR V =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨rfl, hEq⟩ := hM2
            simp [EvalCtx.boundVariables] at hRed2q
            subst hEq
            exact absurd (redexAt_mem_fill
              (normalForm_frame_sub (f := Frame.appR (Val.com r q)) hNorm) hRed2q) hq
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
      | app_raise m2 H ctx sig hSig hSigName hSteppable hNotBound hq =>
        cases ctx2 with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame f2 rest2 =>
          cases f2 with
          | handle H'' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨hEq, rfl⟩ := hM2
            have hSteppableRest2 : Steppable q Γ rest2 := by
              cases hSteppable2 with | frame _ _ _ h => exact h
            have hNormSub : normalForm F D Γ (rest2.fill Δ2) := by
              rw [← hEq]; exact normalForm_frame_sub (f := Frame.handle H) hNorm
            -- hRed1p is a labelled step on `handle (ctx[raise H.eff m2]) H`; only
            -- ChoreoRed.handle can fire, re-decomposing the body with a *value* argument.
            generalize hG : Choreo.handle
              (ctx.fill (Choreo.app (Choreo.val (Val.raise H.eff)) m2)) H = M0 at hRed1p
            cases hRed1p with
            | return_ _ w => injection hG with h1 _; exact absurd h1 raise_ctx_not_val
            | commute _ _ _ _ => simp [pnLbl] at hpLbl
            | handle sig' ctx0 h' v' hSteppableAll hSig' hName' hNotBound' =>
              injection hG with hEqFill hHeq
              subst hHeq
              simp only [pnLbl] at hpLbl
              exact (raise_vs_ctx0_absurd ctx0 Γ rest2 Δ2 hSteppableAll hNotBound' hpLbl
                (Finset.mem_sdiff.mp hq).1 (Or.inl ⟨v', rfl⟩)
                (by rw [← hEq]; exact hEqFill) hSteppableRest2 hRed2p hRed2q hNormSub).elim
            | _ => simp at hG
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | letIn t m1 m2 hp =>
      cases hRed1q with
      | norm _ _ hRed1q => exact absurd ⟨_, hRed1q⟩ (hNorm .nil _ rfl)
      | step _ Δ' lbl' hRed1q hpLbl' =>
        generalize hΔ'' : Choreo.letIn t m1 m2 = Δ'' at hRed1q
        cases hRed1q with
        | letVal _ _ _ =>
          obtain ⟨rfl, rfl, rfl⟩ := hΔ''
          cases ctx2 with
          | nil => simp [EvalCtx.fill] at hM2; subst hM2; simp
          | frame f2 rest =>
            cases f2 with
            | letL T' M2' =>
              simp [EvalCtx.fill, Frame.fill] at hM2
              obtain ⟨rfl, hEq, rfl⟩ := hM2
              exact (evalCtx_fill_not_val hRed2p hEq.symm).elim
            | _ => simp [EvalCtx.fill, Frame.fill] at hM2
          | ans a2 rest =>
            cases a2 with
            | letA T' M2' =>
              simp [EvalCtx.fill, AnsCtx.fill] at hM2
              obtain ⟨rfl, hEq, rfl⟩ := hM2
              subst hEq
              simp [pnLbl] at hpLbl'
              cases hSteppable2 with
              | ans _ _ _ hPn hSteppableRest2 =>
                simp [AnsCtx.pn] at hPn
                rw [←not_or] at hPn
                exact (hPn hpLbl').elim
            | selA r s l => simp [EvalCtx.fill, AnsCtx.fill] at hM2
        | commute => simp [pnLbl] at hpLbl'
        | _ => simp at hΔ''
      | letIn t' m1' m2' hq =>
        cases ctx2 with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame f2 rest =>
          cases f2 with
          | letL T' M2' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨rfl, hEq, rfl⟩ := hM2
            simp [EvalCtx.boundVariables] at hRed2p
            subst hEq
            -- Δ2 is a redex at p somewhere inside m1, but redexAt.letIn asserts p ∉ pn(m1)
            exact absurd (redexAt_mem_fill (normalForm_frame_sub (f := Frame.letL t m2) hNorm) hRed2p)
              (Finset.mem_sdiff.mp hp).2
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans a2 rest2 =>
          cases a2 with
          | letA T' M2' =>
            simp [EvalCtx.fill, AnsCtx.fill] at hM2
            obtain ⟨rfl, hEq, rfl⟩ := hM2
            simp [EvalCtx.boundVariables] at hRed2p
            cases hSteppable2 with
            | ans _ _ _ hPn hSteppableRest2 =>
              simp [AnsCtx.pn] at hPn
              simp at hq
              absurd hq.1; exact hPn.1
          | selA r s l => simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | ite p' m m1 m2 hp =>
      -- redexAt.ite asserts p ∉ pn(m), so ctx2 cannot descend into the condition m.
      cases ctx2 with
      | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
      | frame f2 rest2 =>
        cases f2 with
        | ite r M1' M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq, rfl, rfl⟩ := hM2
          simp [EvalCtx.boundVariables] at hRed2p
          subst hEq
          exact absurd (redexAt_mem_fill (normalForm_frame_sub (f := Frame.ite p' m1 m2) hNorm) hRed2p)
            (Finset.mem_sdiff.mp hp).2
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | handle m H hp =>
      -- redexAt.handle asserts p ∉ pn(m), so ctx2 cannot descend into the handled body.
      cases ctx2 with
      | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
      | frame f2 rest2 =>
        cases f2 with
        | handle H'' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨hEq, rfl⟩ := hM2
          simp [EvalCtx.boundVariables] at hRed2p
          subst hEq
          exact absurd (redexAt_mem_fill (normalForm_frame_sub (f := Frame.handle H) hNorm) hRed2p)
            (Finset.mem_sdiff.mp hp).2
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | app_com_recv r m2 hp1 =>
      -- Δ1 = com_{r,p} m2 with p ∉ pn(m2): ctx2 can descend neither into the com value
      -- (a redex never fills a value) nor into m2 (that would put p in pn(m2)).
      cases ctx2 with
      | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
      | frame f2 rest2 =>
        cases f2 with
        | appL Y =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨hEq, rfl⟩ := hM2
          exact (evalCtx_fill_not_val hRed2p hEq.symm).elim
        | appR V =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq⟩ := hM2
          simp [EvalCtx.boundVariables] at hRed2p
          subst hEq
          exact absurd (redexAt_mem_fill
            (normalForm_frame_sub (f := Frame.appR (Val.com r p)) hNorm) hRed2p) hp1
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | app_raise m2 H ctx sig hSig hSigName hSteppable hNotBound hp1 =>
      cases ctx2 with
      | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
      | frame f2 rest2 =>
        cases f2 with
        | handle H'' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨hEq, rfl⟩ := hM2
          have hSteppableRest2 : Steppable q Γ rest2 := by
            cases hSteppable2 with | frame _ _ _ h => exact h
          have hNormSub : normalForm F D Γ (rest2.fill Δ2) := by
            rw [← hEq]; exact normalForm_frame_sub (f := Frame.handle H) hNorm
          -- q must also be a participant of H.eff, else it is absent from the whole body
          have hqMem : q ∈ H.eff.params.toFinset := by
            -- generalize the handled body so app_raise's own ctx.fill index can unify
            generalize hB : ctx.fill (Choreo.app (Choreo.val (Val.raise H.eff)) m2) = B at hRed1q
            cases hRed1q with
            | norm _ _ hr => subst hB; exact absurd ⟨_, hr⟩ (hNorm .nil _ rfl)
            | step _ Δ' lbl hr hql =>
              subst hB
              generalize hG : Choreo.handle
                (ctx.fill (Choreo.app (Choreo.val (Val.raise H.eff)) m2)) H = M0 at hr
              cases hr with
              | return_ _ w => injection hG with h1 _; exact absurd h1 raise_ctx_not_val
              | commute _ _ _ _ => simp [pnLbl] at hql
              | handle sig' ctx' h' v' _ _ _ _ =>
                injection hG with _ hh
                subst hh
                simpa [pnLbl] using hql
              | _ => simp at hG
            | handle m'' H''' hq =>
              subst hB
              exact absurd (redexAt_mem_fill hNormSub hRed2q)
                (by rw [← hEq]; exact (Finset.mem_sdiff.mp hq).2)
            | app_raise _ _ _ _ _ _ _ _ hq => exact (Finset.mem_sdiff.mp hq).1
          exact (raise_vs_ctx0_absurd ctx Γ rest2 Δ2 hSteppable hNotBound
            (Finset.mem_sdiff.mp hp1).1 hqMem (Or.inr (Finset.mem_sdiff.mp hp1).2)
            hEq.symm hSteppableRest2 hRed2p hRed2q hNormSub).elim
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
  | frame f1 rest1 ih =>
    cases f1 with
    | appL M2 =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ctx2 with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        -- generalize the function position so app_com_recv's `.val (.com _ p)` index unifies
        generalize hX : rest1.fill Δ1 = X at hRed2p
        cases hRed2p with
        | norm _ _ hRed2p => subst hX; exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' lbl hRed2p hpLbl =>
          subst hX
          generalize hΔ : Choreo.app (rest1.fill Δ1) M2 = Δ at hRed2p
          cases hRed2p with
          | com p q c =>
            injection hΔ with h1 _
            exact (evalCtx_fill_not_val hRed1p h1).elim
          | app T body m' =>
            injection hΔ with h1 _
            exact (evalCtx_fill_not_val hRed1p h1).elim
          | _ => contradiction
        | app_com_recv r m2 hp => exact (evalCtx_fill_not_val hRed1p hX).elim
      | frame f2 rest2 =>
        cases f2 with
        | appL M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨hEq, rfl⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (f := .appL M2) hNorm) rfl hSteppableRest1 hRed1p hRed1q hEq
                  hSteppableRest2 hRed2p hRed2q
              simp
        | appR V =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          exact (evalCtx_fill_not_val hRed1p hM2.1).elim
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a rest => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | appR V =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ctx2 with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        cases hRed2p with
        | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' lbl hRed2p hpLbl =>
          generalize hΔ : Choreo.app (Choreo.val V) (rest1.fill Δ1) = Δ at hRed2p
          cases hRed2p with
          | com p q c =>
            injection hΔ with _ h2
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | app T body m' => simp [pnLbl] at hpLbl
          | _ => contradiction
        | app_com_recv r m2 hp =>
          -- hp : p ∉ pn(rest1.fill Δ1), but Δ1 is a redex at p in a normal form
          exact absurd (redexAt_mem_fill
            (normalForm_frame_sub (f := Frame.appR (Val.com r p)) hNorm) hRed1p) hp
      | frame f2 rest2 =>
        cases f2 with
        | appL M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨h1, _⟩ := hM2
          exact (evalCtx_fill_not_val hRed2p h1.symm).elim
        | appR V' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (f := .appR V) hNorm) rfl hSteppableRest1 hRed1p hRed1q hEq
                  hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a rest => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | ite r m1 m2 =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ctx2 with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        cases hRed2p with
        | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' lbl hRed2p hpLbl =>
          generalize hΔ : Choreo.ite r (rest1.fill Δ1) m1 m2 = Δ at hRed2p
          cases hRed2p with
          | ifTrue _ _ _ =>
            injection hΔ with _ h2 _
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | ifFalse _ _ _ =>
            injection hΔ with _ h2 _
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | _ => contradiction
        | ite p' m' m1' m2' hp' =>
          -- hp' : p ∉ pn(rest1.fill Δ1), contradicting the redex at p inside it
          exact absurd (redexAt_mem_fill (normalForm_frame_sub (f := Frame.ite r m1 m2) hNorm) hRed1p)
            (Finset.mem_sdiff.mp hp').2
      | frame f2 rest2 =>
        cases f2 with
        | ite r' M1' M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq, rfl, rfl⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (f := .ite r m1 m2) hNorm) rfl hSteppableRest1 hRed1p hRed1q
                  hEq hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a rest => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | letL T M2 =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ctx2 with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        cases hRed2p with
        | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' lbl hRed2p hpLbl =>
          generalize hΔ : Choreo.letIn T (rest1.fill Δ1) M2 = Δ at hRed2p
          cases hRed2p with
          | letVal _ _ _ =>
            injection hΔ with _ h2 _
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | _ => contradiction
        | letIn t' m1' m2' hp' =>
          exact absurd (redexAt_mem_fill (normalForm_frame_sub (f := Frame.letL T M2) hNorm) hRed1p)
            (Finset.mem_sdiff.mp hp').2
      | frame f2 rest2 =>
        cases f2 with
        | letL T' M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq, rfl⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (f := .letL T M2) hNorm) rfl hSteppableRest1 hRed1p hRed1q
                  hEq hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a2 rest2 =>
        cases a2 with
        | letA T' M2' =>
          simp [EvalCtx.fill, AnsCtx.fill] at hM2
          obtain ⟨rfl, hEq, rfl⟩ := hM2
          cases hSteppable2 with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.pn, Finset.mem_union, not_or] at hPn
            -- Δ1 is a redex at q inside M2' = rest1.fill Δ1, but Steppable q forces
            -- q ∉ pn(M2') (the let's bound expression is frozen for q).
            exact absurd (hEq ▸ redexAt_mem_fill
              (normalForm_frame_sub (f := Frame.letL T (rest2.fill Δ2)) hNorm) hRed1q) hPn.2
        | selA r s l => simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | handle H =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ctx2 with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        have hSteppableRest1 : Steppable p Γ rest1 := by
          cases hSteppable1 with | frame _ _ _ h => exact h
        have hNormSub : normalForm F D Γ (rest1.fill Δ1) :=
          normalForm_frame_sub (f := Frame.handle H) hNorm
        -- generalize the handled body so app_raise's ctx.fill index can unify
        generalize hX : rest1.fill Δ1 = X at hRed2p
        cases hRed2p with
        | norm _ _ hRed2p => subst hX; exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' lbl hRed2p hpLbl =>
          subst hX
          generalize hΔ : (rest1.fill Δ1).handle H = Δ at hRed2p
          cases hRed2p with
          | return_ _ v =>
            injection hΔ with h1 _
            exact (evalCtx_fill_not_val hRed1p h1).elim
          | commute f a m _ => simp [pnLbl] at hpLbl
          | handle sig ctx0 h2 v hSteppableAll hSig hName hNotBound =>
            injection hΔ with hEqFill hHeq
            subst hHeq
            simp only [pnLbl] at hpLbl
            -- p plays both roles of raise_vs_ctx0_absurd: it is steppable in rest1 and
            -- Δ1 is a redex at it.
            exact (raise_vs_ctx0_absurd ctx0 Γ rest1 Δ1 hSteppableAll hNotBound hpLbl hpLbl
              (Or.inl ⟨v, rfl⟩) hEqFill hSteppableRest1 hRed1p hRed1p hNormSub).elim
          | _ => contradiction
        | handle m'' H'' hp'' =>
          subst hX
          exact absurd (redexAt_mem_fill hNormSub hRed1p)
            (by simpa using (Finset.mem_sdiff.mp hp'').2)
        | app_raise m2' H'' ctx' sig' hSig' hSigName' hSteppable' hNotBound' hp'' =>
          -- the redex at p is a raise inside rest1.fill Δ1, with p ∉ pn(m2')
          exact (raise_vs_ctx0_absurd ctx' Γ rest1 Δ1 hSteppable' hNotBound'
            (Finset.mem_sdiff.mp hp'').1 (Finset.mem_sdiff.mp hp'').1
            (Or.inr (Finset.mem_sdiff.mp hp'').2) hX hSteppableRest1 hRed1p hRed1p hNormSub).elim
      | frame f2 rest2 =>
        cases f2 with
        | handle H' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨hEq, rfl⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (f := .handle H) hNorm) rfl hSteppableRest1 hRed1p hRed1q
                  hEq hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a rest => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
  | ans a rest ih =>
    cases a with
    | letA T M2 =>
      simp [EvalCtx.fill, AnsCtx.fill] at hM1
      cases hSteppable1 with
      | ans _ _ _ hPn hSteppableRest1 =>
        simp [AnsCtx.pn] at hPn
        cases ctx2 with
        | nil =>
          simp [EvalCtx.fill] at hM2
          subst hM2
          subst hM1
          cases hRed2p with
          | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
          | step _ Δ' lbl hRed2p hpLbl =>
            generalize hΔ : Choreo.letIn T M2 (rest.fill Δ1) = Δ at hRed2p
            cases hRed2p with
            | letVal t v m =>
              obtain ⟨rfl⟩ := hΔ
              simp [pnLbl] at hpLbl
              simp [pnChoreo, ←not_or] at hPn
              absurd hpLbl; exact hPn
            | _ => contradiction
          | letIn t m1 m2 hp => simp at hp; absurd hp.1; exact hPn.1
        | frame f rest2 =>
          cases f with
          | letL T' M2' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            subst hM2
            obtain ⟨rfl⟩ := hM1
            absurd hPn.2
            simp [Choreo.lem_EvalCtx_fill_pnChoreo]
            rcases redexAt_mem_or_norm hRed2p with hMem | ⟨Δ2', hRedNorm⟩
            · simp [EvalCtx.boundVariables] at hMem
              exact Or.inl hMem
            · absurd hNorm
              simp [normalForm]
              exists (EvalCtx.frame (Frame.letL T (rest.fill Δ1)) rest2), Δ2
              simp [EvalCtx.fill, Frame.fill]
              exists Δ2'
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2; subst hM2; contradiction
        | ans a2 rest2 =>
          cases a2 with
          | letA T' M2' =>
            simp [EvalCtx.fill, AnsCtx.fill] at hM2
            have hEqM : Choreo.letIn T M2 (rest.fill Δ1) = Choreo.letIn T' M2' (rest2.fill Δ2) :=
              hM1 ▸ hM2
            injection hEqM with h1 h2 hEq
            subst h1; subst h2
            cases hSteppable2 with
            | ans _ _ _ hPn' hSteppableRest2 =>
              have hNormM : normalForm F D Γ (Choreo.letIn T M2 (rest.fill Δ1)) := hM1 ▸ hNorm
              have hNorm' : normalForm F D (T :: Γ) (rest.fill Δ1) :=
                normalForm_ans_sub (a := AnsCtx.letA T M2) hNormM
              have hRed1p' : redexAt F D (rest.boundVariables ++ T :: Γ) p Δ1 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed1p
              have hRed1q' : redexAt F D (rest.boundVariables ++ T :: Γ) q Δ1 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed1q
              have hRed2p' : redexAt F D (rest2.boundVariables ++ T :: Γ) p Δ2 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2p
              have hRed2q' : redexAt F D (rest2.boundVariables ++ T :: Γ) q Δ2 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2q
              obtain ⟨rfl, rfl⟩ :=
                ih hNorm' rfl hSteppableRest1 hRed1p' hRed1q' hEq hSteppableRest2 hRed2p' hRed2q'
              simp
          | selA q l M2' => simp [EvalCtx.fill, AnsCtx.fill] at hM2; subst hM2; contradiction
    | selA r s l =>
      simp [EvalCtx.fill, AnsCtx.fill] at hM1
      cases hSteppable1 with
      | ans _ _ _ hPn hSteppableRest1 =>
        simp [AnsCtx.pn] at hPn
        cases ctx2 with
        | nil =>
          simp [EvalCtx.fill] at hM2; subst hM2
          subst hM1
          cases hRed2p with
          | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
          | step _ Δ' lbl hRed2p hpLbl =>
            generalize hΔ : Choreo.select r s l (rest.fill Δ1) = Δ at hRed2p
            cases hRed2p with
            | select _ _ _ _ =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hΔ
              simp [pnLbl] at hpLbl
              rw [←not_or] at hPn
              contradiction
            | _ => contradiction
        | frame f2 rest2 =>
          cases f2 with
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2; subst hM2; contradiction
        | ans a2 rest2 =>
          cases a2 with
          | letA T' M2' => simp [EvalCtx.fill, AnsCtx.fill] at hM2; subst hM2; contradiction
          | selA r' s' l' =>
            simp [EvalCtx.fill, AnsCtx.fill] at hM2
            subst hM2
            injection hM1 with h1 h2 h3 hEq
            subst h1; subst h2; subst h3
            cases hSteppable2 with
            | ans _ _ _ hPn2 hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_ans_sub (a := .selA r' s' l') hNorm) hEq hSteppableRest1 hRed1p hRed1q rfl
                  hSteppableRest2 hRed2p hRed2q
              simp

-- Prophecy Theorems

-- Helper: no EvalCtx.fill can produce a Proc.val (values don't step).
private lemma evalCtx_fill_ne_val (E : Network.EvalCtx) (P : Proc) (v : Network.Val)
    (h : Network.EvalCtx.fill E P = Proc.val v) : E = [] ∧ P = Proc.val v := by
  revert P v h
  induction E with
  | nil => intro P v h; exact ⟨rfl, h⟩
  | cons f tl ih =>
    intro P v h
    obtain ⟨_, hfP⟩ := ih (Network.Frame.fill f P) v h
    cases f <;> simp [Network.Frame.fill] at hfP

private lemma ProcStep_val_false (F : List Network.EffSig) (D : List Network.ProcDef) (v : Network.Val)
    (lbl : PLabel) (P2 : Proc) (hStep : ProcStep F D (Proc.val v) lbl P2) : False := by
  generalize hQ : Proc.val v = Q at hStep
  rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
  obtain ⟨_, hδ⟩ := evalCtx_fill_ne_val E δ v hQ.symm
  cases hδ ▸ hRed

-- Helper: fill distributes over append-singleton (last frame determines outermost ctor).
private lemma evalCtx_fill_append_singleton (E : Network.EvalCtx) (f : Network.Frame) (δ : Proc) :
    Network.EvalCtx.fill (E ++ [f]) δ = Network.Frame.fill f (Network.EvalCtx.fill E δ) := by
  simp only [Network.EvalCtx.fill, List.foldl_append, List.foldl_cons, List.foldl_nil]

-- Helper: if E.fill δ = Proc.ite R X Y, either E is empty and δ equals the ite,
-- or E ends with Frame.ite X Y and the prefix fills δ to R.
private lemma fill_ite_inv (E : Network.EvalCtx) (δ R X Y : Proc)
    (h : Network.EvalCtx.fill E δ = Proc.ite R X Y) :
    (E = [] ∧ δ = Proc.ite R X Y)
    ∨ (∃ E' : Network.EvalCtx, E = E' ++ [Network.Frame.ite X Y]
       ∧ Network.EvalCtx.fill E' δ = R) := by
  revert δ
  induction E with
  | nil =>
    intro δ h; simp only [Network.EvalCtx.fill, List.foldl] at h
    exact Or.inl ⟨rfl, h⟩
  | cons f tl ih =>
    intro δ h
    -- (f :: tl).fill δ = tl.fill (f.fill δ) by def of foldl
    rcases ih (Network.Frame.fill f δ) h with ⟨htl, hfδ⟩ | ⟨tl', htl, hR⟩
    · -- tl = [], f.fill δ = ite R X Y
      subst htl
      cases f with
      | appL p2 => simp [Network.Frame.fill] at hfδ
      | appR v  => simp [Network.Frame.fill] at hfδ
      | ite pt pe =>
        simp only [Network.Frame.fill] at hfδ
        -- hfδ : Proc.ite δ pt pe = Proc.ite R X Y
        obtain ⟨hδR, rfl, rfl⟩ := Proc.ite.inj hfδ
        exact Or.inr ⟨[], by simp, hδR⟩
      | handle hnd => simp [Network.Frame.fill] at hfδ
    · -- tl = tl' ++ [Frame.ite X Y], tl'.fill (f.fill δ) = R
      subst htl
      exact Or.inr ⟨f :: tl', by simp [List.cons_append], hR⟩

-- Helper: if E.fill δ = Proc.select p l X, E must be empty.
-- (No Network.Frame.fill produces a select at top level.)
private lemma fill_select_inv (E : Network.EvalCtx) (δ : Proc) (p : PName) (l : BrLabel) (X : Proc)
    (h : Network.EvalCtx.fill E δ = Proc.select p l X) :
    E = [] ∧ δ = Proc.select p l X := by
  revert δ
  induction E with
  | nil => intro δ h; exact ⟨rfl, h⟩
  | cons f tl ih =>
    intro δ h
    simp only [Network.EvalCtx.fill, List.foldl_cons] at h
    obtain ⟨_, hfδ⟩ := ih (Network.Frame.fill f δ) h
    cases f <;> simp [Network.Frame.fill] at hfδ

-- Helper: if E.fill δ = Proc.offer p branches, E must be empty.
private lemma fill_offer_inv (E : Network.EvalCtx) (δ : Proc) (p : PName)
    (branches : List (BrLabel × Proc))
    (h : Network.EvalCtx.fill E δ = Proc.offer p branches) :
    E = [] ∧ δ = Proc.offer p branches := by
  revert δ
  induction E with
  | nil => intro δ h; exact ⟨rfl, h⟩
  | cons f tl ih =>
    intro δ h
    simp only [Network.EvalCtx.fill, List.foldl_cons] at h
    obtain ⟨_, hfδ⟩ := ih (Network.Frame.fill f δ) h
    cases f <;> simp [Network.Frame.fill] at hfδ

-- Helper: if E.fill δ = Proc.app P Q, three cases:
--   (1) E = [] and δ = app P Q (top-level),
--   (2) E = E' ++ [appL Q] and E'.fill δ = P (step inside function),
--   (3) E = E' ++ [appR v] and E'.fill δ = Q and P = val v (step inside argument).
private lemma fill_app_inv (E : Network.EvalCtx) (δ P Q : Proc)
    (h : Network.EvalCtx.fill E δ = Proc.app P Q) :
    (E = [] ∧ δ = Proc.app P Q)
    ∨ (∃ E' : Network.EvalCtx, E = E' ++ [Network.Frame.appL Q]
        ∧ Network.EvalCtx.fill E' δ = P)
    ∨ (∃ (E' : Network.EvalCtx) (v : Network.Val), E = E' ++ [Network.Frame.appR v]
        ∧ Network.EvalCtx.fill E' δ = Q ∧ P = Proc.val v) := by
  revert δ
  induction E with
  | nil => intro δ h; exact Or.inl ⟨rfl, h⟩
  | cons f tl ih =>
    intro δ h
    rcases ih (Network.Frame.fill f δ) h with ⟨htl, hfδ⟩ | ⟨tl', htl, hP⟩ | ⟨tl', v, htl, hQ, hPval⟩
    · -- tl = [], f.fill δ = app P Q
      subst htl
      cases f with
      | appL p2 =>
        simp only [Network.Frame.fill] at hfδ
        obtain ⟨hδP, hQp2⟩ := Proc.app.inj hfδ
        exact Or.inr (Or.inl ⟨[], by simp [hQp2], hδP ▸ rfl⟩)
      | appR v =>
        simp only [Network.Frame.fill] at hfδ
        obtain ⟨hPval, hδQ⟩ := Proc.app.inj hfδ
        exact Or.inr (Or.inr ⟨[], v, by simp, hδQ ▸ rfl, hPval.symm⟩)
      | ite pt pe => simp [Network.Frame.fill] at hfδ
      | handle hnd => simp [Network.Frame.fill] at hfδ
    · subst htl
      exact Or.inr (Or.inl ⟨f :: tl', by simp [List.cons_append], hP⟩)
    · subst htl
      exact Or.inr (Or.inr ⟨f :: tl', v, by simp [List.cons_append], hQ, hPval⟩)

inductive ProphecyProcRed_Star (F : List Network.EffSig) (D : List Network.ProcDef) : Proc → Proc → Prop where
  | refl (P : Proc) : ProphecyProcRed_Star F D P P
  | step (P1 P2 P3 : Proc) : ProphecyProcRed F D P1 P2 → ProphecyProcRed_Star F D P2 P3 → ProphecyProcRed_Star F D P1 P3

inductive ProphecyStep_Star (F : List Network.EffSig) (D : List Network.ProcDef) : Network.Network → Network.Network → Prop where
  | refl (N : Network.Network) : ProphecyStep_Star F D N N
  | step (N1 N2 N3 : Network.Network) : ProphecyStep F D N1 N2 → ProphecyStep_Star F D N2 N3 → ProphecyStep_Star F D N1 N3

theorem lem_prophecy_sub
    -- (hWFD : Network.WFProcDefs F D)
    (hProphecy : ProphecyProcRed F D P P') (v: Network.Val) (i : ℕ):
    ProphecyProcRed F D (substProc i v P) (substProc i v P') := by
  cases hProphecy with
  | step Δ Δ' O hRed =>
    cases O with
    | hole =>
      simp [DegenerateCtx.fill]
      cases hRed with
      | compute _ _ hCompute =>
        cases hCompute with
        | pApp t R v' =>
          simp [substProc, substVal]
          sorry
        | pIfTrue _ pe =>
          simp [substProc, substVal]
          exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.compute _ _ (ProcRed.pIfTrue _ _))
        | pIfFalse pt _ =>
          simp [substProc, substVal]
          exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.compute _ _ (ProcRed.pIfFalse _ _))
        | pBot =>
          simp [substProc, substVal]
          exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.compute _ _ (ProcRed.pBot))
        | pFix t R v =>
          simp [substProc, substVal]
          -- exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.compute _ _ (ProcRed.pFix _ _ _))
          sorry
        | pDef f ps qs t ē P hDef hLen =>
          simp [substProc]
          -- TODO: need well-formedness of D to show that P is closed
          sorry
        | pHandle E h v' hEff =>
          cases h with
          | mk eff tx tk R_eff tr R_ret =>
            simp [substProc, Handler.eff, Handler.contVarTy, Handler.effBody]
            -- simp [Handler.eff] at hEff
            sorry
        | pReturn h v =>
          cases h with
          | mk eff tx tk R_eff tr R_ret =>
            simp [substProc, Handler.retBody]
            sorry
      | prune q br br' hSub =>
        simp [substProc]
        have hSub' : (substBrs i v br') ⊆ (substBrs i v br) := by sorry
        exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.prune q (substBrs i v br) (substBrs i v br') hSub')
      | commute => sorry
      | bottom R =>
        simp [substProc, substVal]
        exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.bottom _)
    | frame F O' =>
      simp [DegenerateCtx.fill]
      sorry
    | degFrame B O' =>
      simp [DegenerateCtx.fill]
      sorry
    | offer => sorry
    | lam t O' =>
      simp [DegenerateCtx.fill, substProc, substVal]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | appR R O' =>
      simp [DegenerateCtx.fill, substProc]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v i
      sorry
    | ifThen R O' R' =>
      simp [DegenerateCtx.fill, substProc]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | ifElse R R' O'=>
      simp [DegenerateCtx.fill, substProc]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | handle R HO' =>
      simp [DegenerateCtx.fill, substProc]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | fix t O' =>
      simp [DegenerateCtx.fill, substProc, substVal]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v (i + 2)
      sorry

theorem lem_prophecy_shiftVal
    (h: ProphecyProcRed F D (.val v) (.val v')) (c d : ℕ) :
    ProphecyProcRed F D (.val (Network.shiftVal c d v)) (.val (Network.shiftVal c d v')) := by
  generalize hQ : Proc.val v = Q at h
  generalize hQ' : Proc.val v' = Q' at h
  cases h with
  | step Δ Δ' O hRed =>
    cases O with
    | hole =>
      simp [DegenerateCtx.fill] at hQ hQ'
      cases hRed with
      | compute _ _ hCompute =>
        rw [←hQ, ←hQ'] at hCompute
        cases hCompute
      | prune q branches branches' hSub => contradiction
      | commute F B P =>
        cases F with
        | _ => simp [Network.Frame.fill] at hQ
      | bottom R => contradiction
    | frame F O' =>
      cases F with
      | _ => simp [DegenerateCtx.fill, Network.Frame.fill] at hQ
    | degFrame B O' =>
      cases B with
      | _ => simp [DegenerateCtx.fill, DegenerateFrame.fill] at hQ
    | lam t O' =>
      simp [DegenerateCtx.fill] at hQ hQ'
      subst hQ hQ'
      simp [Network.shiftVal]
      sorry
    | fix t O' => sorry
    | _ => simp [DegenerateCtx.fill] at hQ hQ'

theorem lem_sub_prophecy
    (hProphecy: ProphecyProcRed F D (.val v) (.val v')) (P : Proc) (i : ℕ):
    ProphecyProcRed_Star F D (substProc i v P) (substProc i v' P) := by
  cases P with
  | val vP =>
    cases vP with
    | var x =>
      -- simp [substProc, substVal]
      by_cases hxi : x = i
      · simp [hxi, substProc, substVal]
        -- TODO: hProphecy is only possible if v and v' are wrapped inside a lam or fix degenerate context.
        sorry
      · simp [hxi, substProc, substVal]
        exact ProphecyProcRed_Star.refl _
    | lam t R =>
      simp [substProc, substVal]
      have h' := lem_sub_prophecy hProphecy R (i + 1)
      -- TODO: wrapping a lam degenerate frame around a ProphecyProcRed step is still a ProphecyProcRed step
      sorry
    | fix t R =>
      simp [substProc, substVal]
      have h' := lem_sub_prophecy hProphecy R (i + 2)
      -- TODO: similar to above
      sorry
    | _ =>
      simp [substProc, substVal]
      exact ProphecyProcRed_Star.refl _
  | app R1 R2 =>
    simp [substProc]
    sorry
  | ite R R1 R2 => sorry
  | select p l R => sorry
  | offer p br => sorry
  | handle R h => sorry
  | call f ps => sorry

theorem lem_raise_prophecy
    (E : Network.EvalCtx) (v : Network.Val) (eff : Effect)
    (hNotBound : eff ∉ E.boundHandlers)
    (hProphecy : ProphecyRed F D (E.fill (Proc.app (Proc.val (Network.Val.raise eff)) (Proc.val v))) P1) :
    ∃ (E' : Network.EvalCtx) (v' : Network.Val),
      eff ∉ E'.boundHandlers ∧
      P1 = E'.fill (Proc.app (Proc.val (Network.Val.raise eff)) (Proc.val v')) ∧
      ProphecyProcRed_Refl F D (E.fill (Proc.val (Network.Val.var 0))) (E'.fill (Proc.val (Network.Val.var 0))) := by
  sorry


-- Lift a ProcStep under a fixed value left argument in app.
private lemma procStep_wrap_appR {F : List Network.EffSig} {D : List Network.ProcDef} {P P' : Proc} {lbl : PLabel}
    (v : Network.Val) (hStep : ProcStep F D P lbl P') :
    ProcStep F D (Proc.app (Proc.val v) P) lbl (Proc.app (Proc.val v) P') := by
  rcases hStep with ⟨δ, δ', E, l, hRed⟩
  -- After rcases: P = E.fill δ, P' = E.fill δ', l = lbl.
  -- Rewrite both sides as (E ++ [appR v]).fill δ / δ'.
  have hfill : ∀ x, Network.EvalCtx.fill (E ++ [Network.Frame.appR v]) x =
      Proc.app (Proc.val v) (Network.EvalCtx.fill E x) := fun x => by
    rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill]
  simp only [← hfill]
  exact ProcStep.step δ δ' _ lbl hRed

-- Lift a ProcStep under a fixed right argument in app (step in function position).
private lemma procStep_wrap_appL {F : List Network.EffSig} {D : List Network.ProcDef} {P P' : Proc} {lbl : PLabel}
    (R : Proc) (hStep : ProcStep F D P lbl P') :
    ProcStep F D (Proc.app P R) lbl (Proc.app P' R) := by
  rcases hStep with ⟨δ, δ', E, l, hRed⟩
  have hfill : ∀ x, Network.EvalCtx.fill (E ++ [Network.Frame.appL R]) x =
      Proc.app (Network.EvalCtx.fill E x) R := fun x => by
    rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill]
  simp only [← hfill]
  exact ProcStep.step δ δ' _ lbl hRed

-- Lift ProphecyProcRed_Star under a fixed right argument in app (step in function position).
private lemma prophecyProcRed_star_appL {F : List Network.EffSig} {D : List Network.ProcDef} {P P' : Proc}
    (R : Proc) (hProp : ProphecyProcRed_Star F D P P') :
    ProphecyProcRed_Star F D (Proc.app P R) (Proc.app P' R) := by
  induction hProp with
  | refl => exact ProphecyProcRed_Star.refl _
  | step A B C hAB _ ih =>
    rcases hAB with ⟨α, β, O', hR'⟩
    exact ProphecyProcRed_Star.step _ _ _
      (ProphecyProcRed.step α β (DegenerateCtx.frame (Network.Frame.appL R) O') hR')
      ih

-- Lift a ProcStep under a fixed then/else in ite (step in condition position).
private lemma procStep_wrap_ite {F : List Network.EffSig} {D : List Network.ProcDef} {P P' : Proc} {lbl : PLabel}
    (R1 R2 : Proc) (hStep : ProcStep F D P lbl P') :
    ProcStep F D (Proc.ite P R1 R2) lbl (Proc.ite P' R1 R2) := by
  rcases hStep with ⟨δ, δ', E, l, hRed⟩
  have hfill : ∀ x, Network.EvalCtx.fill (E ++ [Network.Frame.ite R1 R2]) x =
      Proc.ite (Network.EvalCtx.fill E x) R1 R2 := fun x => by
    rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill]
  simp only [← hfill]
  exact ProcStep.step δ δ' _ lbl hRed

-- Lift ProphecyProcRed_Star under a fixed then/else in ite (step in condition position).
private lemma prophecyProcRed_star_ite {F : List Network.EffSig} {D : List Network.ProcDef} {P P' : Proc}
    (R1 R2 : Proc) (hProp : ProphecyProcRed_Star F D P P') :
    ProphecyProcRed_Star F D (Proc.ite P R1 R2) (Proc.ite P' R1 R2) := by
  induction hProp with
  | refl => exact ProphecyProcRed_Star.refl _
  | step A B C hAB _ ih =>
    rcases hAB with ⟨α, β, O', hR'⟩
    exact ProphecyProcRed_Star.step _ _ _
      (ProphecyProcRed.step α β (DegenerateCtx.frame (Network.Frame.ite R1 R2) O') hR')
      ih

-- Lift ProphecyProcRed_Star under a fixed left argument in app.
private lemma prophecyProcRed_star_appR {F : List Network.EffSig} {D : List Network.ProcDef} {P P' : Proc}
    (R : Proc) (hProp : ProphecyProcRed_Star F D P P') :
    ProphecyProcRed_Star F D (Proc.app R P) (Proc.app R P') := by
  induction hProp with
  | refl => exact ProphecyProcRed_Star.refl _
  | step A B C hAB _ ih =>
    rcases hAB with ⟨α, β, O', hR'⟩
    exact ProphecyProcRed_Star.step _ _ _
      (ProphecyProcRed.step α β (DegenerateCtx.appR R O') hR')
      ih

-- Prophecy Theorem (Completeness)

-- DegenerateCtx is mutually inductive with DegenerateHdlCtx so `induction` is unavailable.
-- This auxiliary takes O explicitly to allow `termination_by sizeOf O`.
private theorem lem_prophecy_completeness_proc_aux
    {F : List Network.EffSig} {D : List Network.ProcDef} {Δ Δ' : Proc} {lbl : PLabel} {P2 : Proc}
    (O : DegenerateCtx)
    (hPropRed : ProphecyRed F D Δ Δ')
    (hStep : ProcStep F D (O.fill Δ') lbl P2) :
    ∃ P3,
      (ProcStep F D (O.fill Δ) lbl P3 ∨ (∃ P', ProcStep F D (O.fill Δ) .silent P' ∧ ProcStep F D P' lbl P3))
      ∧ ProphecyProcRed_Star F D P3 P2 := by
  cases O with

  -- ─── Case O = hole ───────────────────────────────────────────────────────
  -- P = Δ, P1 = Δ', hStep : ProcStep D Δ' lbl P2
  -- Case split on the prophecy reduction rule.
  | hole =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    cases hPropRed with

    | compute _ _ hCompute =>
      -- (compute): Δ --τ--> Δ'.  P --τ--> P1 --μ--> P2.  P3 = P2.
      exact ⟨P2, Or.inr ⟨Δ', ProcStep.step Δ Δ' [] .silent hCompute, hStep⟩,
             ProphecyProcRed_Star.refl _⟩

    | prune q branches branches' hSub =>
      -- P = offer q branches, P1 = offer q branches', P1 --μ--> P2.
      -- Step must have E = [] (no frame produces offer), so hRed = ProcRed.offer.
      -- (l', body) ∈ branches' ⊆ branches, so P can take the same step. P3 = P2.
      generalize hQ : Proc.offer q branches' = Q at hStep
      rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
      obtain ⟨rfl, rfl⟩ := fill_offer_inv E δ q branches' hQ.symm
      simp only [Network.EvalCtx.fill, List.foldl] at *
      cases hRed with
      | offer _ l' _ _ hmem =>
        exact ⟨δ', Or.inl (ProcStep.step _ δ' [] (.offerL q l') (ProcRed.offer q l' branches δ' (hSub hmem))),
               ProphecyProcRed_Star.refl _⟩

    | commute F B R hNotRaise =>
      -- (commute): P = F.fill (B.fill R), P1 = B.fill (F.fill R).
      -- Case split on the shape of B.
      cases B with
      | select p l =>
        -- P1 = select p l (F.fill R).  No frame produces select, so E = [] and hRed = choice.
        -- P = F.fill (select p l R) takes the same step via EvalCtx [F].  P3 = F.fill R = P2.
        simp only [DegenerateFrame.fill] at *
        generalize hQ : Proc.select p l (Network.Frame.fill F R) = Q at hStep
        rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
        obtain ⟨rfl, rfl⟩ := fill_select_inv E δ p l (Network.Frame.fill F R) hQ.symm
        simp only [Network.EvalCtx.fill, List.foldl] at *
        cases hRed with
        | choice _ _ _ =>
          exact ⟨Network.Frame.fill F R,
            Or.inl (ProcStep.step _ _ [F] (.selectL p l) (ProcRed.choice p l R)),
            ProphecyProcRed_Star.refl _⟩
      | offer p l =>
        -- P1 = offer p [(l, F.fill R)].  No frame produces offer, so E = [] and hRed = offer.
        -- The single branch (l, F.fill R) ∈ P1 maps to (l, R) ∈ P via [F]. P3 = F.fill R = P2.
        simp only [DegenerateFrame.fill] at *
        generalize hQ : Proc.offer p [(l, Network.Frame.fill F R)] = Q at hStep
        rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
        obtain ⟨rfl, rfl⟩ := fill_offer_inv E δ p [(l, Network.Frame.fill F R)] hQ.symm
        simp only [Network.EvalCtx.fill, List.foldl] at *
        cases hRed with
        | offer _ l'' _ _ hmem =>
          -- obtain replaces l by l'' (direction: l := l''), so use l'' throughout
          obtain ⟨rfl, rfl⟩ : l'' = l ∧ δ' = Network.Frame.fill F R :=
            Prod.mk.inj (List.mem_singleton.mp hmem)
          exact ⟨Network.Frame.fill F R,
            Or.inl (ProcStep.step _ _ [F] (.offerL p l'') (ProcRed.offer p l'' [(l'', R)] R (by simp))),
            ProphecyProcRed_Star.refl _⟩
      | lamapp τ R' =>
        -- P1 = app (val (lam τ (F.fill R))) L.
        -- (a) L is a value: step is β, P2 = (F.fill R)[0 := L] = F.fill (R[0 := L]).
        --     P takes the same β step.  P --τ--> P3 = P2.
        -- (b) L is not a value: step reduces L to L', P2 = app (val (lam τ (F.fill R))) L'.
        --     P --μ--> P3 = F.fill (app (val (lam τ R)) L') ~> P2 by one (commute) step.
        -- Note: hNotRaise ensures L is not a raise expression (excludes raise-in-arg case).
        -- TODO: decompose hStep; case-split on E ([] vs [appR (lam τ (F.fill R))] ++ E').
        simp only [DegenerateFrame.fill] at *
        by_cases hVal : ∃ (L : Network.Val), R' = Proc.val L
        · rcases hVal with ⟨L, hVal⟩
          subst hVal
          sorry
        · sorry

    | bottom R =>
      -- (bottom): P = app (val bot) R, P1 = app (val (lam bot (val bot))) R.
      -- (DegenerateCtx.fill was already simplified by the hole => simp above.)
      generalize hQ : Proc.app (Proc.val (Network.Val.lam Network.Ty.bot (Proc.val Network.Val.bot))) R = Q
        at hStep
      rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
      rcases fill_app_inv E δ
              (Proc.val (Network.Val.lam Network.Ty.bot (Proc.val Network.Val.bot))) R hQ.symm with
        ⟨rfl, rfl⟩ | ⟨E', rfl, hP⟩ | ⟨E', v, rfl, hR, hPval⟩

      · -- E = []: top-level step on app (val (lam bot (val bot))) R
        -- Only pApp can fire (function = val (lam bot (val bot))), forcing R = val v.
        simp only [Network.EvalCtx.fill, List.foldl] at *
        -- P2 = δ'. hRed : ProcRed D (app (val (lam bot (val bot))) R) lbl' δ'
        cases hRed with
        | pApp ty body v =>
          -- Lean unifies: ty = bot, body = val bot, R = val v.
          -- δ' = substProc 0 v (val bot) = val bot.
          -- (a) v = bot: P = app (val bot) (val bot) --pBot--> val bot
          -- (b) v ≠ bot: P = app (val bot) (val v) has no matching step
          --     (pBot needs both args = val bot; no other rule applies).
          --     This case requires a typing hypothesis (well-typed bot-application
          --     implies the argument also has type bot, hence equals val bot).
          by_cases hVBot : v = Network.Val.bot
          · subst hVBot
            simp [substProc, substVal]
            exact ⟨Proc.val Network.Val.bot,
              Or.inl (ProcStep.step _ _ [] .silent Network.ProcRed.pBot),
              ProphecyProcRed_Star.refl _⟩
          · -- Semantic gap: app (val bot) (val v) with v ≠ bot has no ProcRed rule.
            -- Requires typing to establish v = bot.

            sorry

      · -- E = E' ++ [appL R]: step inside the function position.
        -- But the function (val (lam bot (val bot))) is a value, so this is impossible.
        obtain ⟨rfl, rfl⟩ := evalCtx_fill_ne_val E' δ
            (Network.Val.lam Network.Ty.bot (Proc.val Network.Val.bot)) hP
        -- δ = val (lam bot (val bot)) is a value; no ProcRed rule applies.
        cases hRed

      · -- E = E' ++ [appR v]: step inside R, so v = lam bot (val bot) (from hPval).
        -- P2 = app (val v) (E'.fill δ').
        -- P = app (val bot) R = app (val bot) (E'.fill δ)   (since hR : E'.fill δ = R).
        -- Step: P --lbl'--> app (val bot) (E'.fill δ')  via (E' ++ [appR Val.bot]).
        -- Prophecy: app (val bot) (E'.fill δ') ~> P2 via bottom.
        rw [evalCtx_fill_append_singleton] at *
        simp only [Network.Frame.fill] at *
        have hveq := Proc.val.inj hPval
        -- hveq : Val.lam bot (val bot) = v
        subst hveq
        -- P2 = app (val (lam bot (val bot))) (E'.fill δ')
        -- hR  : E'.fill δ = R
        refine ⟨Proc.app (Proc.val Network.Val.bot) (Network.EvalCtx.fill E' δ'),
          Or.inl ?_, ?_⟩
        · -- ProcStep D (app (val bot) R) lbl' (app (val bot) (E'.fill δ'))
          rw [show Proc.app (Proc.val Network.Val.bot) R =
                Network.EvalCtx.fill (E' ++ [Network.Frame.appR Network.Val.bot]) δ from by
                rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill, hR],
              show Proc.app (Proc.val Network.Val.bot) (Network.EvalCtx.fill E' δ') =
                Network.EvalCtx.fill (E' ++ [Network.Frame.appR Network.Val.bot]) δ' from by
                rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill]]
          exact ProcStep.step δ δ' _ lbl hRed
        · -- ProphecyProcRed_Star D (app (val bot) (E'.fill δ')) (app (val (lam bot (val bot))) (E'.fill δ'))
          exact ProphecyProcRed_Star.step _ _ _
            (ProphecyProcRed.step _ _ DegenerateCtx.hole
              (ProphecyRed.bottom (Network.EvalCtx.fill E' δ')))
            (ProphecyProcRed_Star.refl _)

  -- ─── Case O = frame F rest ───────────────────────────────────────────────
  -- P = F.fill (rest.fill Δ), P1 = F.fill (rest.fill Δ')
  -- hStep : ProcStep D (F.fill (rest.fill Δ')) lbl P2
  -- IH: lem_prophecy_completeness_proc (ProphecyProcRed.step Δ Δ' rest hPropRed) _
  | frame F rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    cases F with
    | appL R =>
      -- P = app (rest.fill Δ) R, P1 = app (rest.fill Δ') R.
      simp only [Network.Frame.fill] at hStep ⊢
      generalize hQ : Proc.app (rest.fill Δ') R = Q at hStep
      rcases hStep with ⟨δ, δ', E, l, hRed⟩
      rcases fill_app_inv E δ (rest.fill Δ') R hQ.symm with
        ⟨rfl, rfl⟩ | ⟨E', rfl, hP⟩ | ⟨E', v, rfl, hInner, hPval⟩
      · simp only [Network.EvalCtx.fill, List.foldl] at *
        by_cases hVal : ∃ (v : Network.Val), rest.fill Δ = Proc.val v
        · rcases hVal with ⟨v, hVal⟩
          rw [hVal]
          cases rest with
          | lam t O'' =>
            simp [DegenerateCtx.fill] at *
            cases hRed with
            | pApp _ _ v' =>
              subst hVal
              exact ⟨substProc 0 v' (O''.fill Δ),
                Or.inl (ProcStep.step _ _ [] .silent (ProcRed.pApp t (O''.fill Δ) v')),
                ProphecyProcRed_Star.step _ _ _ (lem_prophecy_sub (ProphecyProcRed.step _ _ O'' hPropRed) v' 0) (ProphecyProcRed_Star.refl _)⟩
          | hole =>
            simp [DegenerateCtx.fill] at *
            cases hPropRed with
            | compute _ _ hStep =>
              cases hStep with | _ => contradiction
            | prune => contradiction
            | commute F B P =>
              cases F with | _ => contradiction
            | bottom => contradiction
          | frame F => cases F with | _ => contradiction
          | degFrame B => cases B with | _ => contradiction
          | fix t O'' =>
            simp [DegenerateCtx.fill] at *
            cases hRed with
            | pFix _ _ v' =>
              subst hVal
              exact ⟨substProc 0 v' (substProc 1 (Network.Val.fix t (O''.fill Δ)) (O''.fill Δ)),
                -- Or.inl (ProcStep.step _ _ [] .silent (ProcRed.pApp t (O''.fill Δ) v')),
                Or.inl (ProcStep.step _ _ [] .silent (ProcRed.pFix t (O''.fill Δ) v')),
                ProphecyProcRed_Star.step _ _ _
                  -- TODO: for the remaining sorry, we need to apply a combination of lem_prophecy_sub and lem_sub_prophecy
                  (lem_prophecy_sub (by sorry) v' 0)
                  (ProphecyProcRed_Star.refl _)⟩
          | _ => simp [DegenerateCtx.fill] at *
        · generalize hQ' : Proc.app (rest.fill Δ') R = Q' at hRed
          cases hRed with
          | pApp t body v =>
            obtain ⟨h, rfl⟩ := Network.Proc.app.inj hQ'
            -- rw [h]
            cases hPropRed with
            | compute _ _ hStep => sorry
            | prune =>
              absurd hVal
              -- exact ⟨_, h⟩
              sorry
            | _ =>
              sorry
          | _ => sorry
      · -- E = E' ++ [appL R]: step inside rest.fill Δ' (function position). Apply IH.
        rw [evalCtx_fill_append_singleton] at *
        simp only [Network.Frame.fill] at *
        have hInnerStep : ProcStep F D (rest.fill Δ') lbl (Network.EvalCtx.fill E' δ') :=
          hP ▸ ProcStep.step δ δ' E' lbl hRed
        rcases lem_prophecy_completeness_proc_aux rest hPropRed hInnerStep with
          ⟨P3', hStep3, hProp3⟩
        refine ⟨Proc.app P3' R, ?_, ?_⟩
        · rcases hStep3 with hDirect | ⟨Pmid, hSilent, hLabeled⟩
          · exact Or.inl (procStep_wrap_appL R hDirect)
          · exact Or.inr ⟨Proc.app Pmid R,
              procStep_wrap_appL R hSilent, procStep_wrap_appL R hLabeled⟩
        · exact prophecyProcRed_star_appL R hProp3
      · -- E = E' ++ [appR v]: step inside R with rest.fill Δ' = val v.
        -- To use appR v from P = app (rest.fill Δ) R we need rest.fill Δ to be
        -- a value too. The prophecy on rest doesn't guarantee this directly.
        -- Gap: requires knowing the prophecy corresponds to a compute (silent) step.
        rw [evalCtx_fill_append_singleton] at *
        simp only [Network.Frame.fill] at *
        sorry
    | appR v =>
      -- P = app (val v) (rest.fill Δ), P1 = app (val v) (rest.fill Δ').
      simp only [Network.Frame.fill] at hStep ⊢
      generalize hQ : Proc.app (Proc.val v) (rest.fill Δ') = Q at hStep
      rcases hStep with ⟨δ, δ', E, l, hRed⟩
      rcases fill_app_inv E δ (Proc.val v) (rest.fill Δ') hQ.symm with
        ⟨rfl, rfl⟩ | ⟨E', rfl, hP⟩ | ⟨E', v', rfl, hInner, hPval⟩
      · -- E = []: top-level step on app (val v) (rest.fill Δ').
        -- Requires rest.fill Δ' to be a value. Same gap as in DegenerateCtx.appR.
        -- Gap: requires knowing the prophecy step on rest is a compute step.
        simp only [Network.EvalCtx.fill, List.foldl] at *
        sorry
      · -- E = E' ++ [appL (rest.fill Δ')]: step inside val v. Impossible (val is a value).
        obtain ⟨rfl, rfl⟩ := evalCtx_fill_ne_val E' δ v hP
        cases hRed
      · -- E = E' ++ [appR v']: step inside rest.fill Δ' with val v = val v' so v' = v.
        rw [evalCtx_fill_append_singleton] at *
        simp only [Network.Frame.fill] at *
        have hveq := Proc.val.inj hPval
        subst hveq
        have hInnerStep : ProcStep F D (rest.fill Δ') lbl (Network.EvalCtx.fill E' δ') :=
          hInner ▸ ProcStep.step δ δ' E' lbl hRed
        rcases lem_prophecy_completeness_proc_aux rest hPropRed hInnerStep with
          ⟨P3', hStep3, hProp3⟩
        refine ⟨Proc.app (Proc.val v) P3', ?_, ?_⟩
        · rcases hStep3 with hDirect | ⟨Pmid, hSilent, hLabeled⟩
          · exact Or.inl (procStep_wrap_appR v hDirect)
          · exact Or.inr ⟨Proc.app (Proc.val v) Pmid,
              procStep_wrap_appR v hSilent, procStep_wrap_appR v hLabeled⟩
        · exact prophecyProcRed_star_appR (Proc.val v) hProp3
    | ite R1 R2 =>
      -- P = ite (rest.fill Δ) R1 R2, P1 = ite (rest.fill Δ') R1 R2.
      simp only [Network.Frame.fill] at hStep ⊢
      generalize hQ : Proc.ite (rest.fill Δ') R1 R2 = Q at hStep
      rcases hStep with ⟨δ, δ', E, l, hRed⟩
      rcases fill_ite_inv E δ (rest.fill Δ') R1 R2 hQ.symm with
        ⟨rfl, rfl⟩ | ⟨E', rfl, hR⟩
      · -- E = []: top-level step (pIfTrue or pIfFalse); rest.fill Δ' is a bool value.
        -- Same gap as appL: the prophecy might not be a compute step.
        -- Gap: requires knowing the prophecy on rest is a compute step.
        simp only [Network.EvalCtx.fill, List.foldl] at *
        sorry
      · -- E = E' ++ [ite R1 R2]: step inside condition rest.fill Δ'. Apply IH.
        rw [evalCtx_fill_append_singleton] at *
        simp only [Network.Frame.fill] at *
        have hInnerStep : ProcStep F D (rest.fill Δ') lbl (Network.EvalCtx.fill E' δ') :=
          hR ▸ ProcStep.step δ δ' E' lbl hRed
        rcases lem_prophecy_completeness_proc_aux rest hPropRed hInnerStep with
          ⟨P3', hStep3, hProp3⟩
        refine ⟨Proc.ite P3' R1 R2, ?_, ?_⟩
        · rcases hStep3 with hDirect | ⟨Pmid, hSilent, hLabeled⟩
          · exact Or.inl (procStep_wrap_ite R1 R2 hDirect)
          · exact Or.inr ⟨Proc.ite Pmid R1 R2,
              procStep_wrap_ite R1 R2 hSilent, procStep_wrap_ite R1 R2 hLabeled⟩
        · exact prophecyProcRed_star_ite R1 R2 hProp3
    | handle h =>
      -- P = handle (rest.fill Δ) h, P1 = handle (rest.fill Δ') h.
      -- E = [], step = pReturn: rest.fill Δ' is a value → compute gap.
      -- E = [], step = pHandle: rest.fill Δ' = E'[raise eff v] → compute gap or direct step.
      -- E = [handle h] ++ E': IH + wrap. Requires handle inversion lemma (not yet available).
      -- Gap: handle-frame inversion and the top-level cases need auxiliary lemmas.
      simp only [Network.Frame.fill] at hStep ⊢
      sorry

  -- ─── Case O = degFrame B rest ────────────────────────────────────────────
  -- (degFrame B rest).fill Δ = rest.fill (B.fill Δ)
  -- P = rest.fill (B.fill Δ), P1 = rest.fill (B.fill Δ')
  -- IH: apply lem_prophecy_completeness_proc to rest with a lifted ProphecyRed for B.fill Δ ~> B.fill Δ'
  | degFrame B rest =>
    simp only [DegenerateCtx.fill, DegenerateFrame.fill] at hStep ⊢
    cases B with
    | select p l =>
      -- B.fill Δ = select p l Δ, B.fill Δ' = select p l Δ'.
      -- Build ProphecyRed D (select p l Δ) (select p l Δ') via ProphecyRed.commute,
      -- then apply IH for rest.
      -- TODO: construct the lifted ProphecyProcRed witness and apply IH
      sorry
    | offer p l =>
      -- B.fill Δ = offer p [(l, Δ)], B.fill Δ' = offer p [(l, Δ')].
      -- Build ProphecyRed via ProphecyRed.prune (single-branch sub-list), apply IH for rest.
      -- TODO: construct lifted witness and apply IH
      sorry
    | lamapp τ L =>
      -- B.fill Δ = app (val (lam τ Δ)) L, B.fill Δ' = app (val (lam τ Δ')) L.
      -- This is the paper's case O = B[O'] with B = (λx:τ. •) L.
      -- Build ProphecyRed for the lamapp-wrapped terms (via ProphecyRed.commute applied to the
      -- lam frame and the underlying hPropRed), then apply IH for rest.
      -- TODO: construct lifted ProphecyProcRed and apply IH
      sorry

  -- ─── Case O = offer p l rest branches ────────────────────────────────────
  -- P = offer p ([(l, rest.fill Δ)] ++ branches), P1 = offer p ([(l, rest.fill Δ')] ++ branches)
  -- Step from P1 selects branch l' from the list.
  --   l' = l: step enters rest.fill Δ'. Apply IH to rest; result gives step from rest.fill Δ, wrap.
  --   l' ≠ l: step enters branches, which P shares unchanged.  P --μ--> P3 = P2.
  -- TODO: decompose hStep; case-split on which branch is selected.
  | offer p l rest branches =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    sorry

  -- ─── Case O = lam τ rest ─────────────────────────────────────────────────
  -- P1 = val (lam τ (rest.fill Δ')) is a value; no eval context reaches inside a λ-body.
  -- hStep : ProcStep D (val (lam τ ...)) lbl P2 is vacuously false.
  -- TODO: prove ProcStep on a val is impossible (no matching ProcRed rule whose EvalCtx.fill
  --       produces a val) and derive contradiction.
  | lam τ rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    exact absurd hStep (fun h => ProcStep_val_false F D _ lbl P2 h)

  -- ─── Case O = ifThen R rest R2 ───────────────────────────────────────────
  -- P  = ite R (rest.fill Δ)  R2
  -- P1 = ite R (rest.fill Δ') R2
  -- Split on whether the step reduces the whole ite (pIfTrue/pIfFalse on R)
  -- or steps inside R via a trailing Frame.ite eval-context.
  | ifThen R rest R2 =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    generalize hQ : Proc.ite R (rest.fill Δ') R2 = Q at hStep
    rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
    -- hQ : ite R (rest.fill Δ') R2 = E.fill δ
    rcases fill_ite_inv E δ R (rest.fill Δ') R2 hQ.symm with ⟨rfl, rfl⟩ | ⟨E', rfl, hR⟩
    · -- E = [], δ = ite R (rest.fill Δ') R2
      -- hRed : ProcRed D (ite R (rest.fill Δ') R2) lbl' δ'
      -- P2 (in goal) = δ'
      simp only [Network.EvalCtx.fill, List.foldl] at *
      cases hRed with
      | pIfTrue =>
        -- R = val true, δ' = rest.fill Δ', lbl' = silent
        exact ⟨rest.fill Δ,
          Or.inl (ProcStep.step _ _ [] .silent (Network.ProcRed.pIfTrue (rest.fill Δ) R2)),
          ProphecyProcRed_Star.step _ _ _
            (ProphecyProcRed.step Δ Δ' rest hPropRed) (ProphecyProcRed_Star.refl _)⟩
      | pIfFalse =>
        -- R = val false, δ' = R2, lbl' = silent
        exact ⟨R2,
          Or.inl (ProcStep.step _ _ [] .silent (Network.ProcRed.pIfFalse (rest.fill Δ) R2)),
          ProphecyProcRed_Star.refl _⟩
    · -- E = E' ++ [Frame.ite (rest.fill Δ') R2], E'.fill δ = R
      -- hRed : ProcRed D δ lbl' δ'
      -- P2 (in goal) = ite (E'.fill δ') (rest.fill Δ') R2
      -- Take P3 = ite (E'.fill δ') (rest.fill Δ) R2
      refine ⟨Proc.ite (Network.EvalCtx.fill E' δ') (rest.fill Δ) R2, Or.inl ?_, ?_⟩
      · -- ProcStep D (ite R (rest.fill Δ) R2) lbl (ite (E'.fill δ') (rest.fill Δ) R2)
        rw [show Proc.ite R (rest.fill Δ) R2 =
              Network.EvalCtx.fill (E' ++ [Network.Frame.ite (rest.fill Δ) R2]) δ from by
              rw [evalCtx_fill_append_singleton]; simp only [Network.Frame.fill]; rw [hR],
            show Proc.ite (Network.EvalCtx.fill E' δ') (rest.fill Δ) R2 =
              Network.EvalCtx.fill (E' ++ [Network.Frame.ite (rest.fill Δ) R2]) δ' from by
              rw [evalCtx_fill_append_singleton]; simp only [Network.Frame.fill]]
        exact ProcStep.step δ δ' _ lbl hRed
      · -- ProphecyProcRed_Star D P3 P2
        -- P2 = (E' ++ [Frame.ite (rest.fill Δ') R2]).fill δ' = ite (E'.fill δ') (rest.fill Δ') R2
        have hP2 : Network.EvalCtx.fill (E' ++ [Network.Frame.ite (rest.fill Δ') R2]) δ' =
            Proc.ite (Network.EvalCtx.fill E' δ') (rest.fill Δ') R2 := by
          simp [Network.EvalCtx.fill, List.foldl_append, Network.Frame.fill]
        simp only [hP2]
        exact ProphecyProcRed_Star.step _ _ _
          (ProphecyProcRed.step Δ Δ' (DegenerateCtx.ifThen (Network.EvalCtx.fill E' δ') rest R2) hPropRed)
          (ProphecyProcRed_Star.refl _)

  -- ─── Case O = ifElse R R1 rest ───────────────────────────────────────────
  -- P  = ite R R1 (rest.fill Δ)
  -- P1 = ite R R1 (rest.fill Δ')
  -- Symmetric to ifThen: fill_ite_inv decomposes the step on P1 the same way.
  | ifElse R R1 rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    generalize hQ : Proc.ite R R1 (rest.fill Δ') = Q at hStep
    rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
    rcases fill_ite_inv E δ R R1 (rest.fill Δ') hQ.symm with ⟨rfl, rfl⟩ | ⟨E', rfl, hR⟩
    · -- E = [], δ = ite R R1 (rest.fill Δ')
      simp only [Network.EvalCtx.fill, List.foldl] at *
      cases hRed with
      | pIfTrue =>
        -- R = val true, δ' = R1, P2 = R1
        exact ⟨R1,
          Or.inl (ProcStep.step _ _ [] .silent (Network.ProcRed.pIfTrue R1 (rest.fill Δ))),
          ProphecyProcRed_Star.refl _⟩
      | pIfFalse =>
        -- R = val false, δ' = rest.fill Δ', P2 = rest.fill Δ'
        exact ⟨rest.fill Δ,
          Or.inl (ProcStep.step _ _ [] .silent (Network.ProcRed.pIfFalse R1 (rest.fill Δ))),
          ProphecyProcRed_Star.step _ _ _
            (ProphecyProcRed.step Δ Δ' rest hPropRed) (ProphecyProcRed_Star.refl _)⟩
    · -- E = E' ++ [Frame.ite R1 (rest.fill Δ')], E'.fill δ = R
      -- P2 = ite (E'.fill δ') R1 (rest.fill Δ')
      -- Take P3 = ite (E'.fill δ') R1 (rest.fill Δ)
      refine ⟨Proc.ite (Network.EvalCtx.fill E' δ') R1 (rest.fill Δ), Or.inl ?_, ?_⟩
      · rw [show Proc.ite R R1 (rest.fill Δ) =
              Network.EvalCtx.fill (E' ++ [Network.Frame.ite R1 (rest.fill Δ)]) δ from by
              rw [evalCtx_fill_append_singleton]; simp only [Network.Frame.fill]; rw [hR],
            show Proc.ite (Network.EvalCtx.fill E' δ') R1 (rest.fill Δ) =
              Network.EvalCtx.fill (E' ++ [Network.Frame.ite R1 (rest.fill Δ)]) δ' from by
              rw [evalCtx_fill_append_singleton]; simp only [Network.Frame.fill]]
        exact ProcStep.step δ δ' _ lbl hRed
      · have hP2 : Network.EvalCtx.fill (E' ++ [Network.Frame.ite R1 (rest.fill Δ')]) δ' =
            Proc.ite (Network.EvalCtx.fill E' δ') R1 (rest.fill Δ') := by
          simp [Network.EvalCtx.fill, List.foldl_append, Network.Frame.fill]
        simp only [hP2]
        exact ProphecyProcRed_Star.step _ _ _
          (ProphecyProcRed.step Δ Δ' (DegenerateCtx.ifElse (Network.EvalCtx.fill E' δ') R1 rest) hPropRed)
          (ProphecyProcRed_Star.refl _)

  -- ─── Case O = app R rest ───────────────────────────────────────────
  -- P = app R (rest.fill Δ), P1 = app R (rest.fill Δ').
  | appR R rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    generalize hQ : Proc.app R (rest.fill Δ') = Q at hStep
    rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
    rcases fill_app_inv E δ R (rest.fill Δ') hQ.symm with
      ⟨rfl, rfl⟩ | ⟨E', rfl, hP⟩ | ⟨E', v, rfl, hInner, hRval⟩

    · -- E = []: top-level step on app R (rest.fill Δ').
      -- This fires when rest.fill Δ' is a value and R has the right shape (e.g. lam, fix).
      -- Handling requires knowing whether the prophecy step on rest corresponds to a silent
      -- step (compute case) or purely structural rewriting (prune/commute/bottom).
      -- Leave as sorry: a full proof would case-split on hPropRed and show that
      -- rest.fill Δ can silent-step to rest.fill Δ' (compute) or take the same top-level
      -- step directly (if Δ = Δ', i.e. no change in the relevant part).
      sorry

    · -- E = E' ++ [appL (rest.fill Δ')]: step inside R (the function position).
      -- R = E'.fill δ, and the step does not touch rest.fill Δ' at all.
      -- Take the same step in P = app R (rest.fill Δ) via E' ++ [appL (rest.fill Δ)].
      -- P3 = app (E'.fill δ') (rest.fill Δ).
      -- ProphecyProcRed_Star: app (E'.fill δ') (rest.fill Δ) ~> app (E'.fill δ') (rest.fill Δ')
      --   via one prophecy step at DegenerateCtx.appR (E'.fill δ') rest.
      rw [evalCtx_fill_append_singleton] at *
      simp only [Network.Frame.fill] at *
      -- hP : E'.fill δ = R
      refine ⟨Proc.app (Network.EvalCtx.fill E' δ') (rest.fill Δ), Or.inl ?_, ?_⟩
      · rw [show Proc.app R (rest.fill Δ) =
              Network.EvalCtx.fill (E' ++ [Network.Frame.appL (rest.fill Δ)]) δ from by
              rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill, hP],
            show Proc.app (Network.EvalCtx.fill E' δ') (rest.fill Δ) =
              Network.EvalCtx.fill (E' ++ [Network.Frame.appL (rest.fill Δ)]) δ' from by
              rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill]]
        exact ProcStep.step δ δ' _ lbl hRed
      · -- P2 = app (E'.fill δ') (rest.fill Δ') after the simp above; one prophecy step suffices.
        exact ProphecyProcRed_Star.step _ _ _
          (ProphecyProcRed.step Δ Δ' (DegenerateCtx.appR (Network.EvalCtx.fill E' δ') rest) hPropRed)
          (ProphecyProcRed_Star.refl _)

    · -- E = E' ++ [appR v]: step inside rest.fill Δ' with R = val v.
      -- Apply IH (recursive call) to rest with the inner ProcStep.
      rw [evalCtx_fill_append_singleton] at *
      simp only [Network.Frame.fill] at *
      -- hRval : R = Proc.val v, hInner : E'.fill δ = rest.fill Δ'
      subst hRval
      -- Inner step: ProcStep D (rest.fill Δ') lbl (E'.fill δ')
      have hInnerStep : ProcStep F D (rest.fill Δ') lbl (Network.EvalCtx.fill E' δ') :=
        hInner ▸ ProcStep.step δ δ' E' lbl hRed
      -- IH applied to rest
      rcases lem_prophecy_completeness_proc_aux rest hPropRed hInnerStep with
        ⟨P3', hStep3, hProp3⟩
      -- Wrap result: P3_out = app (val v) P3'
      refine ⟨Proc.app (Proc.val v) P3', ?_, ?_⟩
      · rcases hStep3 with hDirect | ⟨Pmid, hSilent, hLabeled⟩
        · exact Or.inl (procStep_wrap_appR v hDirect)
        · exact Or.inr ⟨Proc.app (Proc.val v) Pmid,
            procStep_wrap_appR v hSilent, procStep_wrap_appR v hLabeled⟩
      · -- P2 = app (val v) (E'.fill δ'), lift hProp3 under app (val v) –
        exact prophecyProcRed_star_appR (Proc.val v) hProp3

  -- ─── Case O = handle R hdlCtx ────────────────────────────────────────────
  -- (handle R hdlCtx).fill Δ = handle R (hdlCtx.fill Δ)
  -- The prophecy modifies the handler body.
  | handle R hdlCtx =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    cases hdlCtx with
    | handler eff tx tk rest tr P_ret =>
      -- P = handle R (Handler.mk eff tx tk (rest.fill Δ) tr P_ret)
      -- P1 = handle R (Handler.mk eff tx tk (rest.fill Δ') tr P_ret)
      -- Step from P1: p-return (R is a value, fires ret body, unrelated to rest) → P3 = P2.
      -- Step from P1: p-handle (raise in R fires eff body = rest.fill Δ', then subst).
      --   By lem_prophecy-sub, we get a corresponding step from eff body = rest.fill Δ with ~>.
      -- TODO: case-split on step rule; apply lem_prophecy-sub for the subst case.
      sorry
    | return_ eff tx tk P_eff tr rest =>
      -- P = handle R (Handler.mk eff tx tk P_eff tr (rest.fill Δ))
      -- P1 = handle R (Handler.mk eff tx tk P_eff tr (rest.fill Δ'))
      -- Step from P1: p-return fires ret body = rest.fill Δ', then subst.
      -- By lem_prophecy-sub, step from ret body = rest.fill Δ gives the same result with ~>.
      -- TODO: apply lem_prophecy-sub for the subst case.
      sorry

  -- ─── Case O = fix τ rest ─────────────────────────────────────────────────
  -- P1 = val (fix τ (rest.fill Δ')) is a value; impossible for hStep, same as lam.
  -- TODO: same impossibility argument as lam case.
  | fix τ rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    exact absurd hStep (fun h => ProcStep_val_false F D _ lbl P2 h)

termination_by sizeOf O

theorem lem_prophecy_completeness_proc
    (hProphecy : ProphecyProcRed F D P P1)
    (hStep : ProcStep F D P1 lbl P2) :
    ∃ P3,
      (ProcStep F D P lbl P3 ∨ (∃ P', ProcStep F D P .silent P' ∧ ProcStep F D P' lbl P3))
      ∧ ProphecyProcRed_Star F D P3 P2 := by
  rcases hProphecy with ⟨Δ, Δ', O, hPropRed⟩
  exact lem_prophecy_completeness_proc_aux O hPropRed hStep

theorem lem_prophecy_completeness
    (M : Choreo) (N : Network.Network)
    (hProj : Projection F D_c hWFF hWFD ps M PM)
    (hProphecy : ProphecyStep_Star (projCEffSigs F) D N PM)
    (hStep : NetStep (projCEffSigs F) D PM μ Ñ') :
    ∃ N' N'', NetStepSilent_Star (projCEffSigs F) D N N'' ∧ NetStep (projCEffSigs F) D N'' μ N' ∧ ProphecyStep_Star (projCEffSigs F) D N' Ñ' := by
  cases μ with
  | silent => sorry
  | com => sorry
  | sel => sorry

-- Prophecy Theorem (Soundness)

theorem lem_prophecy_soundness_proc
    (hStep : ProcStep (projCEffSigs F) D P μ P1 ) (hProphecy : ProphecyProcRed (projCEffSigs F) D P P2):
    ∃ P3, ProphecyProcRed_Star (projCEffSigs F) D P1 P3 ∧ (P3 = P2 ∨ ProcStep (projCEffSigs F) D P2 μ P3) := by
  sorry

theorem lem_prophecy_soundness_silent
    (M : Choreo) (N : Network.Network)
    (hProj : Projection F D_c hWFF hWFD ps M PM)
    (hProphecy : ProphecyStep_Star (projCEffSigs F) D N PM)
    (hStep : NetStep (projCEffSigs F) D N .silent N') :
    ProphecyStep_Star (projCEffSigs F) D N' PM ∨ ∃ Ñ', NetStep (projCEffSigs F) D PM .silent Ñ' ∧ ProphecyStep_Star (projCEffSigs F) D N' Ñ' := by
  sorry

theorem lem_prophecy_soundness_nonsilent
    (M : Choreo) (N : Network.Network)
    (hProj : Projection F D_c hWFF hWFD ps M PM)
    (hProphecy : ProphecyStep_Star (projCEffSigs F) D N PM)
    (hStep : NetStep (projCEffSigs F) D N μ N')
    (hμ : μ ≠ .silent) :
    ∃ Ñ', NetStep (projCEffSigs F) D PM μ Ñ' ∧ ProphecyStep_Star (projCEffSigs F) D N' Ñ' := by
  sorry

-- Projection Theorem (Completeness)

theorem projection_completeness
    (hTyped : TypedC F D_c Θ [] M₁ T [])
    (hStep : ChoreoRed F D_c [] M₁ μ M₂)
    (hμ : μ ≠ .norm)
    (hProjM1 : Projection F D_c hWFF hWFD (pnChoreo [] M₁) M₁ PM₁)
    (hProjM2 : Projection F D_c hWFF hWFD (pnChoreo [] M₂) M₂ PM₂) :
    -- TODO: μ' is the projection of μ, and D is the projection of D_c
    ∃ N, NetStep (projCEffSigs F) D PM₁ μ' N ∧ ProphecyStep_Star (projCEffSigs F) D N PM₂ := by
  sorry

-- Projection Theorem (Soundness)

theorem projection_soundness
    (hTyped : TypedC F D_c Θ [] M₁ T [])
    (hProjM1 : Projection F D_c hWFF hWFD (pnChoreo [] M₁) M₁ PM₁)
    (hStep : NetStep (projCEffSigs F) D PM₁ μ N₂) :
    -- TODO: μ is the projectin of μ', and D is the projection of D_c
    ∃ M₂ PM₂ M',
      Projection F D_c hWFF hWFD (pnChoreo [] M₂) M₂ PM₂ ∧
      ProphecyStep_Star (projCEffSigs F) D N₂ PM₂ ∧
      ChoreoNormRed F D_c [] M₁ M' ∧
      ChoreoRed F D_c [] M' μ' M₂ := by
  sorry

-- Bisimulation

-- theorem bisimulation_completeness
--     (M : Choreo) (N : Network.Network)
--     (hTypedM : TypedC F D_c Θ [] M T [])
--     (hTypedN : TypedN )
--     (hProj : Projection F D_c hWFF hWFD ps M PM)
--     (hProphecy : ProphecyStep_Star D N PM)
--     (hStep : ChoreoRed F D_c [] M μ M') :
--     ∃ N', NetStep D N μ N' ∧ ProphecyStep_Star D N' PM := by
--   sorry

end Choreff
