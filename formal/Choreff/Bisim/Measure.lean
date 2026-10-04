import Choreff.Choreo.NormalForm

/-!
# A measure for the `.norm` steps

`.norm` steps (app-β and commute) are invisible to the network, so the deadlock
freedom argument cannot count network steps for them.  It counts
`(lambdaCount, commutePotential)` instead: β decreases the first, commute keeps it
and decreases the second.
-/

namespace Choreff

open Choreo (Choreo ChoreoRed EvalCtx TyCtx)

/-- A `.norm` step decreases `(lambdaCount, commutePotential)` lexicographically. -/
theorem norm_step_measure {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {Γ : TyCtx} {ctx : EvalCtx} {m m' : Choreo}
    (hRed : ChoreoRed F D (ctx.boundVariables ++ Γ) m .norm m') :
    lambdaCount (ctx.fill m') < lambdaCount (ctx.fill m) ∨
      (lambdaCount (ctx.fill m') = lambdaCount (ctx.fill m) ∧
        commutePotential (ctx.fill m') < commutePotential (ctx.fill m)) := by
  cases hRed with
  | app ty body m0 => exact Or.inl (lambdaCount_app_step_lt ctx ty body m0)
  | commute f a inner hCond =>
      refine Or.inr ⟨?_, commutePotential_decreases ctx ⟨f, a, inner, rfl, rfl, hCond⟩⟩
      exact (lambdaCount_commuteRed_eq (D := D)
        (Choreo.ChoreoCommuteRed.lift Γ ctx _ _
          (.step _ _ _ _ ⟨f, a, inner, rfl, rfl, hCond⟩ (.base _ _)))).symm

end Choreff
