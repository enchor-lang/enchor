import EnChor.Choreo.NormalForm
import EnChor.Network.Preservation
import EnChor.Projection.TypePreservation
import EnChor.Prophecy.Completeness
import EnChor.Prophecy.Soundness
import EnChor.Projection.Completeness
import EnChor.Bisim.DeadlockFreedom

/-!
# Main results

The paper's results in the order the paper states them (§7, then Appendix A), followed by
results the paper does not state.  Each is checked to depend on the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace EnChor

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

/-! ## Appendix A: completeness of the Prophecy Theorem -/

-- Lemma 6: `⇝*` and `⇒*` coincide.
#check @Prophecy.ParStar.ofProphecyStar
#check @Prophecy.ParStar.toStar
-- Lemma 7 (Substitution).
#check @Prophecy.ParRed.subst
-- Lemma 8: an administrative step at the root commutes with a real step, for any action
-- (`_label`), and its version for silent steps.
#check @Prophecy.ncStep_postpone_label
#check @Prophecy.ncStep_postpone
-- Lemma 9 (Main Lemma).
#check @Prophecy.ParRed.toStrong
-- Lemma 10 (Postponement), for any action (`_label`), and its version for silent steps.
#check @Prophecy.ParRedInt.postpone_label
#check @Prophecy.ParRedInt.postpone
-- Lemma 11 (Raise Inversion).
#check @Prophecy.ParRedInt.raise_inv
-- Corollary 3.
#check @Prophecy.ParRedInt.postpone_star
-- Lemma 12 (Bifurcation).
#check @Prophecy.ParStar.bifurcate
-- Lemma 13: an internal chain is pushed past a real step.
#check @Prophecy.ParIntStar.push
-- Theorem 9 (Single-Process Completeness).
#check @Prophecy.proc_completeness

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
#print axioms Prophecy.ParStar.ofProphecyStar
#print axioms Prophecy.ParStar.toStar
#print axioms Prophecy.ParRed.subst
#print axioms Prophecy.ncStep_postpone_label
#print axioms Prophecy.ncStep_postpone
#print axioms Prophecy.ParRed.toStrong
#print axioms Prophecy.ParRedInt.postpone_label
#print axioms Prophecy.ParRedInt.postpone
#print axioms Prophecy.ParRedInt.raise_inv
#print axioms Prophecy.ParRedInt.postpone_star
#print axioms Prophecy.ParStar.bifurcate
#print axioms Prophecy.ParIntStar.push
#print axioms Prophecy.proc_completeness
#print axioms Network.ProcRed.preservation
#print axioms Network.ProcStep.preservation

end EnChor
