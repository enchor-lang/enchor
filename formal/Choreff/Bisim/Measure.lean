import Choreff.Choreo.NormalForm

/-!
# A measure for the `.ε` steps

`.ε` steps (app-β and commute) are invisible to the network, so the deadlock
freedom argument cannot count network steps for them.  It counts
`(lambdaCount, commutePotential)` instead: β decreases the first, commute keeps it
and decreases the second.
-/

namespace Choreff

open Choreo (CExp ChoreoRed EvalCtx TyCtx)

/-- A `.ε` step decreases `(lambdaCount, commutePotential)` lexicographically. -/
theorem norm_step_measure {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    {Γ : TyCtx} {ℰ : EvalCtx} {M M' : CExp}
    (hRed : ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M .ε M') :
    lambdaCount (ℰ.fill M') < lambdaCount (ℰ.fill M) ∨
      (lambdaCount (ℰ.fill M') = lambdaCount (ℰ.fill M) ∧
        commutePotential (ℰ.fill M') < commutePotential (ℰ.fill M)) := by
  cases hRed with
  | app ty body M₀ => exact Or.inl (lambdaCount_app_step_lt ℰ ty body M₀)
  | commute ℱ 𝒜 inner hCond =>
      refine Or.inr ⟨?_, commutePotential_decreases ℰ ⟨ℱ, 𝒜, inner, rfl, rfl, hCond⟩⟩
      exact (lambdaCount_commuteStar_eq
        (.single (.mk ℰ _ _ ⟨ℱ, 𝒜, inner, rfl, rfl, hCond⟩))).symm

end Choreff
