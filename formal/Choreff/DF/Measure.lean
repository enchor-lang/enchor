import Choreff.Steps
import Choreff.Bisim.Collapse

/-!
# A measure for the `.norm` steps

`.norm` steps (app-β and commute) are invisible to the network, so the deadlock
freedom argument cannot count network steps for them.  It counts
`(lambdaCount, commutePotential)` instead: β decreases the first, commute keeps it
and decreases the second.  Both measures ignore type annotations, so *retightening*
— which is how the official choreography is kept tight — leaves them alone.
-/

namespace Choreff

open Choreo (Choreo ChoreoRed EvalCtx TyCtx Same eraseAnn)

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

-- ─── the measures ignore annotations ────────────────────────────────────────

mutual
  theorem lambdaCountVal_eraseAnn : ∀ (v : Choreo.Val),
      lambdaCountVal (Choreo.eraseAnnV v) = lambdaCountVal v
    | .var _ => rfl
    | .lam _ b => by simp only [Choreo.eraseAnnV, lambdaCountVal]; rw [lambdaCount_eraseAnn b]
    | .com _ _ => rfl
    | .const _ _ => rfl

  theorem lambdaCount_eraseAnn : ∀ (M : Choreo), lambdaCount (eraseAnn M) = lambdaCount M
    | .val v => by simp only [eraseAnn, lambdaCount]; exact lambdaCountVal_eraseAnn v
    | .app v m => by
        simp only [eraseAnn, lambdaCount]
        rw [lambdaCountVal_eraseAnn v, lambdaCount_eraseAnn m]
    | .letIn _ m1 m2 => by
        simp only [eraseAnn, lambdaCount]
        rw [lambdaCount_eraseAnn m1, lambdaCount_eraseAnn m2]
    | .ite _ m m1 m2 => by
        simp only [eraseAnn, lambdaCount]
        rw [lambdaCount_eraseAnn m, lambdaCount_eraseAnn m1, lambdaCount_eraseAnn m2]
    | .select _ _ _ m => by simp only [eraseAnn, lambdaCount]; rw [lambdaCount_eraseAnn m]
    | .handle m h => by
        simp only [eraseAnn, lambdaCount]
        rw [lambdaCount_eraseAnn m, lambdaCountHandler_eraseAnn h]
    | .raise _ v => by simp only [eraseAnn, lambdaCount]; exact lambdaCountVal_eraseAnn v
    | .call _ _ => rfl

  theorem lambdaCountHandler_eraseAnn : ∀ (h : Choreo.CHandler),
      lambdaCountHandler (Choreo.eraseAnnH h) = lambdaCountHandler h
    | .mk _ _ _ be _ br => by
        simp only [Choreo.eraseAnnH, lambdaCountHandler]
        rw [lambdaCount_eraseAnn be, lambdaCount_eraseAnn br]
end

theorem commutePotentialAux_eraseAnn : ∀ (n : Nat) (M : Choreo),
    commutePotentialAux n (eraseAnn M) = commutePotentialAux n M
  | _, .val _ => rfl
  | n, .app _ m => by
      simp only [eraseAnn, commutePotentialAux]; exact commutePotentialAux_eraseAnn (n + 1) m
  | n, .letIn _ m1 m2 => by
      simp only [eraseAnn, commutePotentialAux]
      rw [commutePotentialAux_eraseAnn (n + 1) m1, commutePotentialAux_eraseAnn n m2]
  | n, .ite _ m _ _ => by
      simp only [eraseAnn, commutePotentialAux]; exact commutePotentialAux_eraseAnn (n + 1) m
  | n, .select _ _ _ m => by
      simp only [eraseAnn, commutePotentialAux]; rw [commutePotentialAux_eraseAnn n m]
  | n, .handle m _ => by
      simp only [eraseAnn, commutePotentialAux]; exact commutePotentialAux_eraseAnn (n + 1) m
  | _, .raise _ _ => rfl
  | _, .call _ _ => rfl

theorem lambdaCount_same {M M' : Choreo} (h : Same M M') : lambdaCount M = lambdaCount M' := by
  rw [← lambdaCount_eraseAnn M, ← lambdaCount_eraseAnn M', h]

theorem commutePotential_same {M M' : Choreo} (h : Same M M') :
    commutePotential M = commutePotential M' := by
  simp only [commutePotential]
  rw [← commutePotentialAux_eraseAnn 0 M, ← commutePotentialAux_eraseAnn 0 M', h]

end Choreff
