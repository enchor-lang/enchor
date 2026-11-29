import Choreff.Choreo.Typing.EvalCtxBasic

/-!
# Normal forms

Every choreography reduces to a commute normal form (`exists_commuteNF`) and to a normal form (`exists_normalForm`); `RedexAt`.
-/

namespace Choreff

open Choreo (pnTy pnCExp pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val CExp CHandler ChoreoRed ChoreoNormStar ChoreoCommuteStar IsChoreoCommuteStep ChoreoStep Steppable SteppableAll CAction shiftFrame shiftAnsCtx shiftEvalCtx shiftCHandler shiftCExp shiftVal)

-- ─── Definitions ─────────────────────────────────────────────────────────────

def pnLbl : CAction → Finset PName
  | .ε => ∅
  | .com p q => {p, q}
  | .select p q _ => {p, q}
  | .parts ps => ps

def NormalForm (𝔽 : List CEffSig) (𝔻 : List CProcDef) (Γ : TyCtx) (M : CExp) : Prop :=
  ∀ (ℰ: EvalCtx) (Δ: CExp),
    M = ℰ.fill Δ →
    -- Δ is not a (commute) or (app) redex
    ¬ (∃ M', Choreo.ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) Δ .ε M')

-- Global commute-normal form (process-independent):
-- M is in CommuteNF Γ if no commute step fires anywhere in M, under any eval context.
-- Unlike commuteNormalForm, this makes no reference to a specific process p.
def CommuteNF (Γ : TyCtx) (M : CExp) : Prop :=
  ¬ ∃ (ℰ : EvalCtx) (m M' : CExp),
    M = ℰ.fill m ∧ IsChoreoCommuteStep (ℰ.boundVariables ++ Γ) m M'

inductive RedexAt (𝔽: List CEffSig) (𝔻: List CProcDef) (Γ : TyCtx) (p : PName) : CExp → Prop where
  | norm (Δ : CExp) (Δ' : CExp) (hRed : ChoreoRed 𝔽 𝔻 Γ Δ .ε Δ')
    : RedexAt 𝔽 𝔻 Γ p Δ
  | step (Δ : CExp) (Δ' : CExp) (a: CAction) (hRed : ChoreoRed 𝔽 𝔻 Γ Δ a Δ') (hp : p ∈ pnLbl a)
    : RedexAt 𝔽 𝔻 Γ p Δ
  | ite (p' : PName) (M M1 M2: CExp) (hp : p ∈ (pnCExp Γ M1 ∪ pnCExp Γ M2) \ pnCExp Γ M)
    : RedexAt 𝔽 𝔻 Γ p (.ite p' M M1 M2)
  | handle (M: CExp) (H: CHandler) (hp : p ∈ pnCHandler Γ H \ pnCExp Γ M)
    : RedexAt 𝔽 𝔻 Γ p (.handle M H)
  | app_com_recv (q : PName) (M₂ : CExp) (hp : p ∉ pnCExp Γ M₂)
    : RedexAt 𝔽 𝔻 Γ p (.app (.com q p) M₂)



-- ─── Commute potential ────────────────────────────────────────────────────────
--
-- commutePotentialAux n M counts weighted AnsCtx occurrences in M:
-- each AnsCtx found while recursing into Frame holes at depth n contributes n to the total,
-- where n = number of Frame layers strictly above the current subterm.
-- A commute step (Frame f past AnsCtx a) removes exactly one (Frame, AnsCtx) pair,
-- strictly decreasing this measure by 1.
--
-- Note on `ite p cond M₁ M₂`: only `cond` is in eval position (inside Frame.ite); the
-- branches M₁/M₂ are frozen inside the frame data, so they are excluded from the potential.
def commutePotentialAux (n : Nat) : CExp → Nat
  | .val _           => 0
  | .app _ M         => commutePotentialAux (n + 1) M
  | .letIn _ M₁ M₂   => n + commutePotentialAux (n + 1) M₁ + commutePotentialAux n M₂
  | .ite _ M _ _     => commutePotentialAux (n + 1) M   -- branches are not in eval position
  | .select _ _ _ M  => n + commutePotentialAux n M
  | .handle M _      => commutePotentialAux (n + 1) M
  | .raise _ _       => 0
  | .call _ _        => 0

def commutePotential (M : CExp) : Nat := commutePotentialAux 0 M

-- ─── Auxiliary lemmas for commutePotential_decreases ─────────────────────────

-- shiftCExp does not change commutePotentialAux (potential ignores term content).
-- Uses def + equation-style structural recursion to work around mutual inductive restriction.
theorem commutePotentialAux_shift : ∀ (n c d : Nat) (M : CExp),
    commutePotentialAux n (shiftCExp c d M) = commutePotentialAux n M
  | n, c, d, .val _            => rfl
  | n, c, d, .app V m          => by
      simp only [shiftCExp, commutePotentialAux,
                --  commutePotentialAux_shift (n + 1) c d M₁,
                 commutePotentialAux_shift (n + 1) c d m]
  | n, c, d, .letIn _ M₁ M₂   => by
      simp only [shiftCExp, commutePotentialAux,
                 commutePotentialAux_shift (n + 1) c d M₁,
                 commutePotentialAux_shift n (c + 1) d M₂]
  | n, c, d, .ite _ m _ _     => by
      simp only [shiftCExp, commutePotentialAux,
                 commutePotentialAux_shift (n + 1) c d m]
  | n, c, d, .select _ _ _ m  => by
      simp only [shiftCExp, commutePotentialAux,
                 commutePotentialAux_shift n c d m]
  | n, c, d, .handle m _      => by
      simp only [shiftCExp, commutePotentialAux,
                 commutePotentialAux_shift (n + 1) c d m]
  | _, _, _, .raise _ _        => rfl
  | _, _, _, .call _ _         => rfl

-- commutePotentialAux is monotone in the depth parameter.
theorem commutePotentialAux_mono : ∀ (n : Nat) (M : CExp),
    commutePotentialAux n M ≤ commutePotentialAux (n + 1) M
  | _, .val _           => le_refl _
  | n, .app V m       => by
      simp only [commutePotentialAux]
      exact commutePotentialAux_mono (n + 1) m
  | n, .letIn _ M₁ M₂  => by
      simp only [commutePotentialAux]
      have h1 := commutePotentialAux_mono (n + 1) M₁
      have h2 := commutePotentialAux_mono n M₂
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
private lemma commutePotentialAux_lt_frame (n : Nat) (ℱ : Frame) (x y : CExp)
    (h : commutePotentialAux (n + 1) x < commutePotentialAux (n + 1) y) :
    commutePotentialAux n (ℱ.fill x) < commutePotentialAux n (ℱ.fill y) := by
  cases ℱ <;> simp only [commutePotentialAux] <;> omega

-- Strict < is preserved when filling an AnsCtx hole (AnsCtx leaves depth unchanged).
private lemma commutePotentialAux_lt_ans (n : Nat) (𝒜 : AnsCtx) (x y : CExp)
    (h : commutePotentialAux n x < commutePotentialAux n y) :
    commutePotentialAux n (𝒜.fill x) < commutePotentialAux n (𝒜.fill y) := by
  cases 𝒜 <;> simp only [commutePotentialAux] <;> omega

-- A top-level commute step (frame f bubbled past answering context a) decreases potential by ≥ 1.
private lemma commutePotentialAux_commute_top (n : Nat) (ℱ : Frame) (𝒜 : AnsCtx) (M : CExp) :
    commutePotentialAux n (𝒜.fill ((shiftFrame 0 𝒜.binderCount ℱ).fill M)) + 1 ≤
    commutePotentialAux n (ℱ.fill (𝒜.fill M)) := by
  rcases 𝒜 with ⟨τ', M₁⟩ | ⟨p, q, l⟩
  · -- letA case: frame sits at depth n+1 before the swap, n after
    rcases ℱ with m2 | v | ⟨fp, mt, me⟩ | ⟨fty, fm2⟩ | fh <;>
      simp only [commutePotentialAux, AnsCtx.binderCount, shiftFrame,
                 commutePotentialAux_shift] <;>
      (have hm := commutePotentialAux_mono (n + 1) M₁; omega)
  · -- selA case: potential drops by exactly 1
    rcases ℱ with m2 | v | ⟨fp, mt, me⟩ | ⟨fty, fm2⟩ | fh <;>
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
    (ℰ : EvalCtx) (n : Nat) (x y : CExp)
    (h : commutePotentialAux (n + evalCtxFrameDepth ℰ) x <
         commutePotentialAux (n + evalCtxFrameDepth ℰ) y) :
    commutePotentialAux n (ℰ.fill x) < commutePotentialAux n (ℰ.fill y) := by
  induction ℰ generalizing n with
  | nil => simpa using h
  | frame ℱ rest ih =>
      simp only [EvalCtx.fill]
      apply commutePotentialAux_lt_frame
      apply ih (n + 1)
      simp only [evalCtxFrameDepth] at h
      have heq : n + 1 + evalCtxFrameDepth rest = n + (evalCtxFrameDepth rest + 1) := by omega
      rwa [heq]
  | ans 𝒜 rest ih =>
      simp only [EvalCtx.fill]
      apply commutePotentialAux_lt_ans
      apply ih
      simp only [evalCtxFrameDepth] at h
      exact h

-- ─── commutePotential_decreases ──────────────────────────────────────────────
lemma commutePotential_decreases
    {Γ : TyCtx} {M M' : CExp} (ℰ : EvalCtx)
    (hStep : IsChoreoCommuteStep (ℰ.boundVariables ++ Γ) M M') :
    commutePotential (ℰ.fill M') < commutePotential (ℰ.fill M) := by
  obtain ⟨ℱ, 𝒜, inner, hm, hm', _⟩ := hStep
  subst hm hm'
  unfold commutePotential
  apply commutePotentialAux_ctx_lt
  simp only [Nat.zero_add]
  exact Nat.lt_of_succ_le (commutePotentialAux_commute_top (evalCtxFrameDepth ℰ) ℱ 𝒜 inner)

-- ─── exists_commuteNF ───────────────────────────────────────────────────
--
-- Every choreography can be reduced (by commute steps only) to a term in CommuteNF.
-- Proof: well-founded induction on commutePotential M (a natural-number measure).
-- - Base (n = 0): if no commute step fires, M is in CommuteNF.
--     Contrapositive: if a step fired at (ℰ, m → m'), then commutePotential (ℰ.fill m') < 0
--     (by commutePotential_decreases and commutePotential M = 0), which is impossible.
-- - Step (n = k+1): by classical case split:
--     (a) No step available → M is in CommuteNF. Done.
--     (b) Step (ℰ, m, m') available → commutePotential (ℰ.fill m') ≤ k (by decreases + hN).
--         Apply IH to get M'' ∈ CommuteNF reachable from ℰ.fill m'.
--         Chain: M → ℰ.fill m' →* M''.
lemma exists_commuteNF (Γ : TyCtx) (M : CExp) :
    ∃ M', CommuteNF Γ M' ∧ Choreo.ChoreoCommuteStar Γ M M' := by
  suffices aux : ∀ n (N : CExp), commutePotential N ≤ n →
      ∃ M', CommuteNF Γ M' ∧ Choreo.ChoreoCommuteStar Γ N M' from
    aux (commutePotential M) M (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro N hN
    refine ⟨N, ?_, .refl⟩
    intro ⟨ℰ, m, m', hNeq, hStep⟩
    have hLt : commutePotential (ℰ.fill m') < commutePotential (ℰ.fill m) :=
      commutePotential_decreases ℰ hStep
    rw [← hNeq] at hLt
    exact absurd (Nat.lt_of_lt_of_le hLt hN) (Nat.not_lt_zero _)
  | succ k ih =>
    intro N hN
    by_cases hStep : ∃ (ℰ : EvalCtx) (m m' : CExp), N = ℰ.fill m ∧ IsChoreoCommuteStep (ℰ.boundVariables ++ Γ) m m'
    · obtain ⟨ℰ, m, m', hNeq, hCommute⟩ := hStep
      have hLt : commutePotential (ℰ.fill m') < commutePotential N := hNeq ▸ commutePotential_decreases ℰ hCommute
      have hLeq : commutePotential (ℰ.fill m') ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hLt hN)
      obtain ⟨M'', hNF, hRed⟩ := ih (ℰ.fill m') hLeq
      have hOneStep : Choreo.ChoreoCommuteStar Γ N (ℰ.fill m') := hNeq ▸ .single (.mk ℰ m m' hCommute)
      exact ⟨M'', hNF, hOneStep.trans hRed⟩
    · exact ⟨N, hStep, .refl⟩

-- ─── Auxiliary definitions and lemmas for exists_normalForm ────────────
--
-- Measure: count Val.lam constructors. App beta removes one lam; commute preserves all.

mutual
  def lambdaCount : CExp → Nat
    | .val V          => lambdaCountVal V
    | .app V m        => lambdaCountVal V + lambdaCount m
    | .letIn _ M₁ M₂  => lambdaCount M₁ + lambdaCount M₂
    | .ite _ m M₁ M₂  => lambdaCount m + lambdaCount M₁ + lambdaCount M₂
    | .select _ _ _ m => lambdaCount m
    | .handle m H     => lambdaCount m + lambdaCountHandler H
    | .raise _ V      => lambdaCountVal V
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
  -- | .appL M      => lambdaCount M
  | .appR V      => lambdaCountVal V
  | .ite _ mt me => lambdaCount mt + lambdaCount me
  | .letL _ M    => lambdaCount M
  | .handle H    => lambdaCountHandler H

private def lambdaCountAns : AnsCtx → Nat
  | .letA _ M   => lambdaCount M
  | .selA _ _ _ => 0

private def lambdaCountCtx : EvalCtx → Nat
  | .nil       => 0
  | .frame ℱ r => lambdaCountFrame ℱ + lambdaCountCtx r
  | .ans 𝒜 r   => lambdaCountAns 𝒜 + lambdaCountCtx r

-- Shift doesn't create or destroy lam constructors.
mutual
  private def lambdaCount_shift_eq_cexp : ∀ (c d : Nat) (M : CExp),
      lambdaCount (shiftCExp c d M) = lambdaCount M
    | c, d, .val v          => by
        simp only [shiftCExp, lambdaCount]
        exact lambdaCount_shift_eq_val c d v
    | c, d, .app v m        => by
        simp only [shiftCExp, lambdaCount,
                   lambdaCount_shift_eq_val c d v, lambdaCount_shift_eq_cexp c d m]
    | c, d, .letIn _ M₁ M₂  => by
        simp only [shiftCExp, lambdaCount,
                   lambdaCount_shift_eq_cexp c d M₁, lambdaCount_shift_eq_cexp (c + 1) d M₂]
    | c, d, .ite _ m M₁ M₂  => by
        simp only [shiftCExp, lambdaCount,
                   lambdaCount_shift_eq_cexp c d m, lambdaCount_shift_eq_cexp c d M₁,
                   lambdaCount_shift_eq_cexp c d M₂]
    | c, d, .select _ _ _ m => by
        simp only [shiftCExp, lambdaCount, lambdaCount_shift_eq_cexp c d m]
    | c, d, .handle m h     => by
        simp only [shiftCExp, lambdaCount,
                   lambdaCount_shift_eq_cexp c d m, lambdaCount_shift_eq_handler c d h]
    | c, d, .raise _ v      => by
        simp only [shiftCExp, lambdaCount, lambdaCount_shift_eq_val c d v]
    | _, _, .call _ _       => rfl

  private def lambdaCount_shift_eq_val : ∀ (c d : Nat) (V : Val),
      lambdaCountVal (shiftVal c d V) = lambdaCountVal V
    | _, _, .var _     => rfl
    | c, d, .lam _ b   => by
        simp only [shiftVal, lambdaCountVal, lambdaCount_shift_eq_cexp (c + 1) d b]
    | _, _, .com _ _   => rfl
    | _, _, .const _ _ => rfl

  private def lambdaCount_shift_eq_handler : ∀ (c d : Nat) (H : CHandler),
      lambdaCountHandler (shiftCHandler c d H) = lambdaCountHandler H
    | c, d, .mk _ _ _ effBody _ retBody => by
        simp only [shiftCHandler, lambdaCountHandler,
                   lambdaCount_shift_eq_cexp (c + 2) d effBody,
                   lambdaCount_shift_eq_cexp (c + 1) d retBody]
end

-- Fill of a shifted frame has the same lambda count as fill of the original.
private lemma lambdaCountFrame_shiftFrame (c k : Nat) (ℱ : Frame) :
    lambdaCountFrame (shiftFrame c k ℱ) = lambdaCountFrame ℱ := by
  cases ℱ <;>
    simp [shiftFrame, lambdaCountFrame, lambdaCount_shift_eq_cexp,
          lambdaCount_shift_eq_val, lambdaCount_shift_eq_handler]

-- lambda count decomposes additively through fill.
private lemma lambdaCount_frame_fill (ℱ : Frame) (M : CExp) :
    lambdaCount (ℱ.fill M) = lambdaCountFrame ℱ + lambdaCount M := by
  cases ℱ <;> simp [lambdaCount, lambdaCountFrame] <;> omega

private lemma lambdaCount_ans_fill (𝒜 : AnsCtx) (M : CExp) :
    lambdaCount (𝒜.fill M) = lambdaCountAns 𝒜 + lambdaCount M := by
  cases 𝒜 <;> simp [lambdaCount, lambdaCountAns]

private lemma lambdaCount_ctx_fill (ℰ : EvalCtx) (M : CExp) :
    lambdaCount (ℰ.fill M) = lambdaCountCtx ℰ + lambdaCount M := by
  induction ℰ with
  | nil          => simp [EvalCtx.fill, lambdaCountCtx]
  | frame ℱ r ih =>
      simp only [EvalCtx.fill, lambdaCountCtx, lambdaCount_frame_fill, ih]; omega
  | ans 𝒜 r ih   =>
      simp only [EvalCtx.fill, lambdaCountCtx, lambdaCount_ans_fill, ih]; omega

-- A single commute step at the top level preserves lambda count.
private lemma lambdaCount_commute_top_eq (ℱ : Frame) (𝒜 : AnsCtx) (inner : CExp) :
    lambdaCount (𝒜.fill ((shiftFrame 0 𝒜.binderCount ℱ).fill inner)) =
    lambdaCount (ℱ.fill (𝒜.fill inner)) := by
  rw [lambdaCount_frame_fill, lambdaCount_ans_fill,
      lambdaCount_ans_fill, lambdaCount_frame_fill,
      lambdaCountFrame_shiftFrame]
  omega

-- Commute steps preserve lambda count.
lemma lambdaCount_commuteStar_eq {Γ M M' : _}
    (h : Choreo.ChoreoCommuteStar Γ M M') : lambdaCount M = lambdaCount M' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨ℰ, _, _, ℱ, 𝒜, inner, hm, hm', _⟩ := hstep
    subst hm hm'
    rw [ih, lambdaCount_ctx_fill, lambdaCount_ctx_fill, ← lambdaCount_commute_top_eq]

-- App beta step strictly decreases lambda count (in any context).
lemma lambdaCount_app_step_lt (ℰ : EvalCtx) (τ : Ty) (body M' : CExp) :
    lambdaCount (ℰ.fill (.letIn τ M' body)) < lambdaCount (ℰ.fill (.app (.lam τ body) M')) := by
  rw [lambdaCount_ctx_fill, lambdaCount_ctx_fill]
  simp [lambdaCount, lambdaCountVal]
  omega

-- Commute steps are normalizing steps.
private lemma normStar_of_commuteStar {𝔽} {𝔻 : List CProcDef} {Γ M M'}
    (h : Choreo.ChoreoCommuteStar Γ M M') : ChoreoNormStar 𝔽 𝔻 Γ M M' := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨ℰ, _, _, ℱ, 𝒜, inner, hm, hm', hCond⟩ := hstep
    subst hm hm'
    exact ih.tail (.mk ℰ _ _ (ChoreoRed.commute ℱ 𝒜 inner hCond))

-- In CommuteNF, a failing NormalForm means there's an app beta redex somewhere.
-- (All .ε redexes are either app or commute; CommuteNF rules out commute.)
private lemma commuteNF_not_normalForm_has_app (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    {M : CExp} (hCNF : CommuteNF [] M) (hNF : ¬ NormalForm 𝔽 𝔻 [] M) :
    ∃ (ℰ : EvalCtx) (τ : Ty) (body M' : CExp),
      M = ℰ.fill (.app (.lam τ body) M') := by
  -- Unfold NormalForm: there exist ℰ, Δ with M = ℰ.fill Δ and ChoreoRed 𝔽 𝔻 [] Δ .ε Δ'
  simp only [NormalForm, not_forall, not_not, exists_prop] at hNF
  obtain ⟨ℰ, Δ, hDecomp, Δ', hRed⟩ := hNF
  -- The .ε rule is either app or commute
  cases hRed with
  | app τ body M' =>
    exact ⟨ℰ, τ, body, M', hDecomp⟩
  | commute ℱ 𝒜 inner hCond =>
    exfalso
    exact hCNF ⟨ℰ, ℱ.fill (𝒜.fill inner), 𝒜.fill ((shiftFrame 0 𝒜.binderCount ℱ).fill inner),
                hDecomp, ℱ, 𝒜, inner, rfl, rfl, hCond⟩

-- ─── exists_normalForm ─────────────────────────────────────────────────
--
-- Every choreography reduces to normal form via only (commute) and (app) steps.
-- Proof: strong induction on lambdaCount (number of Val.lam constructors).
-- - Commute steps preserve lambdaCount (they only rearrange frames/contexts).
-- - Each app beta step strictly decreases lambdaCount by 1.
-- Strategy each iteration: reduce to CommuteNF (no lambda count change), then
-- fire one app beta step (decrement), repeat until NormalForm is reached.
/-- Every choreography reduces, via `ChoreoNormStar` (commute steps plus
`.ε`/app-beta steps), to a `NormalForm` — one with no `.ε`-reducible
redex left. Proved by strong induction on a decreasing `lambdaCount`
measure, alternating with `exists_commuteNF`. -/
lemma exists_normalForm:
    ∃ (M_r : CExp), NormalForm 𝔽 𝔻 [] M_r ∧ ChoreoNormStar 𝔽 𝔻 [] M M_r := by
  suffices aux : ∀ n (N : CExp), lambdaCount N ≤ n →
      ∃ M_r, NormalForm 𝔽 𝔻 [] M_r ∧ ChoreoNormStar 𝔽 𝔻 [] N M_r from
    aux _ M (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro N hN
    obtain ⟨N₁, hCNF, hCRed⟩ := exists_commuteNF [] N
    have hLC : lambdaCount N = lambdaCount N₁ := lambdaCount_commuteStar_eq hCRed
    refine ⟨N₁, ?_, normStar_of_commuteStar hCRed⟩
    -- NormalForm: no .ε redex anywhere in N₁
    intro ℰ Δ hDecomp ⟨Δ', hRed⟩
    cases hRed with
    | app τ body M' =>
      -- lambdaCount N₁ ≥ 1 (contains a lam), but lambdaCount N = 0 = lambdaCount N₁
      have hPos : 1 ≤ lambdaCount N₁ := by
        rw [hDecomp, lambdaCount_ctx_fill]; simp [lambdaCount, lambdaCountVal]; omega
      omega
    | commute ℱ 𝒜 inner hCond =>
      exact hCNF ⟨ℰ, ℱ.fill (𝒜.fill inner), 𝒜.fill ((shiftFrame 0 𝒜.binderCount ℱ).fill inner),
                  hDecomp, ℱ, 𝒜, inner, rfl, rfl, hCond⟩
  | succ k ih =>
    intro N hN
    obtain ⟨N₁, hCNF, hCRed⟩ := exists_commuteNF [] N
    have hLC : lambdaCount N = lambdaCount N₁ := lambdaCount_commuteStar_eq hCRed
    by_cases hNF : NormalForm 𝔽 𝔻 [] N₁
    · exact ⟨N₁, hNF, normStar_of_commuteStar hCRed⟩
    · obtain ⟨ℰ, τ, body, M', hDecomp⟩ := commuteNF_not_normalForm_has_app 𝔽 𝔻 hCNF hNF
      let N₂ := ℰ.fill (.letIn τ M' body)
      have hDecr : lambdaCount N₂ < lambdaCount N₁ :=
        hDecomp ▸ lambdaCount_app_step_lt ℰ τ body M'
      have hLeq : lambdaCount N₂ ≤ k := by omega
      obtain ⟨M_r, hNFr, hRedN₂⟩ := ih N₂ hLeq
      refine ⟨M_r, hNFr, ?_⟩
      -- Chain: N →*_commute N₁ →_app N₂ →*_norm M_r
      have hN₁_N₂ : ChoreoNormStar 𝔽 𝔻 [] N₁ N₂ := hDecomp ▸
        ChoreoNormStar.lift _ ℰ _ _ (ChoreoNormStar.normRed _ _ _ _
          (ChoreoRed.app τ body M') (Relation.ReflTransGen.refl))
      exact Relation.ReflTransGen.trans
              (Relation.ReflTransGen.trans (normStar_of_commuteStar hCRed) hN₁_N₂) hRedN₂

end Choreff
