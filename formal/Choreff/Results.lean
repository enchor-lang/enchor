import Choreff.Choreo.NormalForm
import Choreff.Network.Preservation
import Choreff.Projection.TypePreservation
import Choreff.Prophecy.Completeness
import Choreff.Prophecy.Soundness
import Choreff.Projection.Completeness
import Choreff.Bisim.DeadlockFreedom

/-!
# Main results

The paper's results in the order the paper states them (§7), followed by results the
paper does not state.  Each is checked to depend on the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace Choreff

/-! ## §7.1 Choreographies -/

-- Lemma 1: an evaluation context typed `Θ | τ | ē → Θ' | τ' | ē'` with a hole of type
-- `τ | ē` gives a term of type `τ' | ē'`.
#check @Choreo.TypedEC.fill_typed
-- Lemma 2: a typed `ℰ[M]` decomposes into a typed context and a typed hole.
#check @Choreo.TypedC.decompose_fill
-- Theorem 1 (Preservation).
#check @Choreo.ChoreoStep.preservation
-- Theorem 2 (Progress with Effects).
#check @Choreo.TypedC.progress_eff
-- Corollary 1 (Progress).
#check @Choreo.TypedC.progress
-- Lemma 3: every closed choreography reaches a normal form by normalizing steps.
#check @exists_normalForm

/-! ## §7.2 Endpoint projection -/

-- Theorem 3 (Modularity of EPP).
#check @ProjCExp.modularity
-- Theorem 4: projection preserves typing.
#check @proj_type_preservation
-- Corollary 2: `⟦𝔻⟧` is well-typed.
#check @proj_wfProcDefs
-- Lemma 4: `⟦𝔽⟧` is well-typed.
#check @proj_wfEffSigs

/-! ## §7.3 Weak bisimulation -/

-- Lemma 5: normalizing steps are matched by prophecy steps, `⟦M₁⟧ ⇝* ⟦M₂⟧`.
#check @projection_normal
-- Theorem 5 (Prophecy Theorem), for `𝒩 ⇝* ⟦M⟧`: completeness, and soundness at a normal
-- form.
#check @Prophecy.completeness
#check @Prophecy.soundness
-- Theorem 6 (Projection Theorem): completeness, and soundness at a normal form.
#check @projection_completeness
#check @projection_soundness
-- Theorem 7: `𝒩 ⇝* ⟦M⟧` is a weak bisimulation.
#check @weak_bisim_complete
#check @weak_bisim_sound
-- Theorem 8 (Deadlock Freedom).
#check @deadlock_freedom

/-! ## Not stated in the paper -/

-- Subject reduction for the network language, for silent steps.
#check @Network.ProcRed.preservation
#check @Network.ProcStep.preservation

/-! ## Axiom check -/

#print axioms Choreo.TypedEC.fill_typed
#print axioms Choreo.TypedC.decompose_fill
#print axioms Choreo.ChoreoStep.preservation
#print axioms Choreo.TypedC.progress_eff
#print axioms Choreo.TypedC.progress
#print axioms exists_normalForm
#print axioms ProjCExp.modularity
#print axioms proj_type_preservation
#print axioms proj_wfProcDefs
#print axioms proj_wfEffSigs
#print axioms projection_normal
#print axioms Prophecy.completeness
#print axioms Prophecy.soundness
#print axioms projection_completeness
#print axioms projection_soundness
#print axioms weak_bisim_complete
#print axioms weak_bisim_sound
#print axioms deadlock_freedom
#print axioms Network.ProcRed.preservation
#print axioms Network.ProcStep.preservation

end Choreff
