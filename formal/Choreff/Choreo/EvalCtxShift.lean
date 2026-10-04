import Choreff.Choreo.Semantics

-- Shifting through evaluation contexts.
--
-- Note for a later reorganization: related lemmas currently live elsewhere —
--   * `Choreo.shiftChoreo_frame_fill` (one frame) in `Projection/Preservation.lean`;
--   * a local `hCtxbv` in `ChoreoRed.preservation` (`Choreo/Preservation.lean`) that
--     re-proves `shiftEvalCtx_boundVariables` below;
--   * the Network-level analogues `substProc_evalCtx_fill` / `shiftEvalCtx_*` in
--     `Prophecy/Ctx.lean`.

namespace Choreff.Choreo

theorem shiftEvalCtx_boundVariables :
    ∀ (ctx : EvalCtx) (c d : Nat),
      (shiftEvalCtx c d ctx).boundVariables = ctx.boundVariables
  | .nil, _, _ => rfl
  | .frame _ rest, c, d => by
      simp only [shiftEvalCtx, EvalCtx.boundVariables]
      exact shiftEvalCtx_boundVariables rest c d
  | .ans (.letA t m) rest, c, d => by
      simp only [shiftEvalCtx, shiftAnsCtx, EvalCtx.boundVariables]
      rw [shiftEvalCtx_boundVariables rest]
  | .ans (.selA q r l) rest, c, d => by
      simp only [shiftEvalCtx, shiftAnsCtx, EvalCtx.boundVariables]
      exact shiftEvalCtx_boundVariables rest _ d

/-- Shifting a filled context shifts the context and the filler, the filler at
a cutoff raised past the context's own binders. -/
theorem shiftChoreo_evalCtx_fill :
    ∀ (ctx : EvalCtx) (c d : Nat) (N : Choreo),
      shiftChoreo c d (ctx.fill N)
        = (shiftEvalCtx c d ctx).fill (shiftChoreo (c + ctx.boundVariables.length) d N)
  | .nil, c, d, N => by simp [EvalCtx.fill, shiftEvalCtx, EvalCtx.boundVariables]
  | .frame f rest, c, d, N => by
      simp only [EvalCtx.fill, shiftEvalCtx, EvalCtx.boundVariables]
      rw [← shiftChoreo_evalCtx_fill rest c d N]
      cases f <;> rfl
  | .ans (.letA t m) rest, c, d, N => by
      simp only [EvalCtx.fill, shiftEvalCtx, shiftAnsCtx, AnsCtx.fill, AnsCtx.binderCount,
        EvalCtx.boundVariables, List.length_append, List.length_singleton]
      rw [show c + (rest.boundVariables.length + 1) = (c + 1) + rest.boundVariables.length
        from by omega, ← shiftChoreo_evalCtx_fill rest (c + 1) d N]
      rfl
  | .ans (.selA q r l) rest, c, d, N => by
      simp only [EvalCtx.fill, shiftEvalCtx, shiftAnsCtx, AnsCtx.fill, AnsCtx.binderCount,
        EvalCtx.boundVariables, Nat.add_zero]
      rw [← shiftChoreo_evalCtx_fill rest c d N]
      rfl

end Choreff.Choreo
