import Choreff.Choreo.Semantics

/-!
# Shifting through evaluation contexts

Shifting a filled frame or evaluation context.  The network-level analogues are
`shiftExp_evalCtx_fill` (`Network/Subst/Shift.lean`) and `substExp_evalCtx_fill`
(`Network/Subst/Comp.lean`).
-/

namespace Choreff.Choreo

theorem shiftCExp_frame_fill (c d : Nat) (ℱ : Frame) (N : CExp) :
    shiftCExp c d (ℱ.fill N) = (shiftFrame c d ℱ).fill (shiftCExp c d N) := by
  cases ℱ <;> rfl

theorem shiftEvalCtx_boundVariables :
    ∀ (ℰ : EvalCtx) (c d : Nat),
      (shiftEvalCtx c d ℰ).boundVariables = ℰ.boundVariables
  | .nil, _, _ => rfl
  | .frame _ rest, c, d => by
      simp only [shiftEvalCtx, EvalCtx.boundVariables]
      exact shiftEvalCtx_boundVariables rest c d
  | .ans (.letA τ M) rest, c, d => by
      simp only [shiftEvalCtx, shiftAnsCtx, EvalCtx.boundVariables]
      rw [shiftEvalCtx_boundVariables rest]
  | .ans (.selA q r l) rest, c, d => by
      simp only [shiftEvalCtx, shiftAnsCtx, EvalCtx.boundVariables]
      exact shiftEvalCtx_boundVariables rest _ d

/-- Shifting a filled context shifts the context and the filler, the filler at
a cutoff raised past the context's own binders. -/
theorem shiftCExp_evalCtx_fill :
    ∀ (ℰ : EvalCtx) (c d : Nat) (N : CExp),
      shiftCExp c d (ℰ.fill N)
        = (shiftEvalCtx c d ℰ).fill (shiftCExp (c + ℰ.boundVariables.length) d N)
  | .nil, c, d, N => by simp [EvalCtx.fill, shiftEvalCtx, EvalCtx.boundVariables]
  | .frame ℱ rest, c, d, N => by
      simp only [EvalCtx.fill, shiftEvalCtx, EvalCtx.boundVariables]
      rw [← shiftCExp_evalCtx_fill rest c d N]
      cases ℱ <;> rfl
  | .ans (.letA τ M) rest, c, d, N => by
      simp only [EvalCtx.fill, shiftEvalCtx, shiftAnsCtx, AnsCtx.fill, AnsCtx.binderCount,
        EvalCtx.boundVariables, List.length_append, List.length_singleton]
      rw [show c + (rest.boundVariables.length + 1) = (c + 1) + rest.boundVariables.length
        from by omega, ← shiftCExp_evalCtx_fill rest (c + 1) d N]
      rfl
  | .ans (.selA q r l) rest, c, d, N => by
      simp only [EvalCtx.fill, shiftEvalCtx, shiftAnsCtx, AnsCtx.fill, AnsCtx.binderCount,
        EvalCtx.boundVariables, Nat.add_zero]
      rw [← shiftCExp_evalCtx_fill rest c d N]
      rfl

end Choreff.Choreo
