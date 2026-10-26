import Choreff.Choreo.PnTight
import Choreff.Network.Preservation
import Choreff.Projection.TypePreservation
import Choreff.Prophecy.Completeness
import Choreff.Prophecy.Soundness
import Choreff.Projection.Completeness
import Choreff.Projection.CompletenessTyped
import Choreff.Bisim.DeadlockFreedom
import Choreff.Bisim.ProphecyProj

/-!
# Main results

The headline theorems of the development, in one place.  Each is checked to depend on the
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

This list is also the set of *roots* for dead-code analysis: a declaration that none of
these reaches is a candidate for deletion (`scripts/Reach.lean`, which keeps its own
copy of the list).
-/

namespace Choreff

/-! ## Choreographies: subject reduction and progress -/

#check @Choreo.ChoreoStep.preservation
#check @Choreo.TypedC.progress
#check @Choreo.TypedC.progress_eff

/-! ## Networks: subject reduction (silent steps) -/

#check @Network.ProcRed.preservation
#check @Network.ProcStep.preservation

/-! ## Endpoint projection -/

-- Modularity (§5.2 Lemma 4).
#check @ProjChoreo.modularity
-- Projection preserves well-formedness of effect signatures: `⟦𝔽⟧` is well-formed.
#check @proj_wfEffSigs
-- Projection completeness (`thm:projection-completeness`).
#check @projection_completeness
#check @projection_completeness_typed
-- Projection soundness (`thm:projection-soundness`), at a normal form.
#check @projection_soundness

/-! ## Prophecy reduction -/

-- `thm:prophecy-completeness`.
#check @Prophecy.completeness
-- `thm:prophecy-soundness`.
#check @Prophecy.soundness
-- The same, for `𝒩₀ = ⟦M⟧` (the paper's form): the premises discharged.
#check @Prophecy.completeness_proj
#check @Prophecy.soundness_proj

/-! ## Weak bisimulation and deadlock freedom (with handlers) -/

#check @weak_bisim_complete
#check @weak_bisim_sound
#check @deadlock_freedom

/-! ## Axiom check -/

#print axioms Choreo.ChoreoStep.preservation
#print axioms Choreo.TypedC.progress
#print axioms Choreo.TypedC.progress_eff
#print axioms Network.ProcRed.preservation
#print axioms Network.ProcStep.preservation
#print axioms ProjChoreo.modularity
#print axioms proj_wfEffSigs
#print axioms projection_completeness
#print axioms projection_completeness_typed
#print axioms projection_soundness
#print axioms Prophecy.completeness
#print axioms Prophecy.soundness
#print axioms Prophecy.completeness_proj
#print axioms Prophecy.soundness_proj
#print axioms weak_bisim_complete
#print axioms weak_bisim_sound
#print axioms deadlock_freedom

end Choreff
