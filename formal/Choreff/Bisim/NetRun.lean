import Choreff.Bisim.Nodup

/-!
# Deadlock freedom: network-side facts

Helpers for `deadlock_freedom` (`Bisim/DeadlockFreedom.lean`): single network steps (`NetStepAny`),
all-values networks (`NetValues`, terminal), distinct offer labels as a network invariant
(`NetNd`), and silently reaching values (`silent_to_value`).
-/

namespace Choreff.Bisim

open Network (Exp Network)
open Prophecy (IsVal NetProphecyStar ProphecyProcRedStar)

/-- One network step, any label. -/
def NetStepAny (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef) (A B : Network) : Prop :=
  ∃ μ, Network.NetStep 𝔽 𝔻 A μ B

def NetValues (𝒩 : Network) : Prop := ∀ p, IsVal (𝒩 p)

def NetNd (𝒩 : Network) : Prop := ∀ p, NdP (𝒩 p)

section Net

variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef}

theorem NetNd.insert {𝒩 : Network} (h : NetNd 𝒩) {p : PName} {X : Exp} (hX : NdP X) :
    NetNd (Function.update 𝒩 p X) := by
  intro q
  by_cases hqp : q = p
  · subst hqp; simpa using hX
  · rw [Function.update_of_ne hqp]; exact h q

theorem NetNd.step (hD : ∀ d ∈ 𝔻, NdP d.body) {𝒩 𝒩' : Network} (h : NetNd 𝒩)
    (hs : NetStepAny 𝔽 𝔻 𝒩 𝒩') : NetNd 𝒩' := by
  obtain ⟨μ, hs⟩ := hs
  cases hs with
  | tau p ℰ P P' _ hLk hRed =>
      exact h.insert (NdP.procStep hD (.step P P' ℰ _ hRed) (hLk ▸ h p))
  | com p q ℰ₁ ℰ₂ P1 P1' P2 P2' _ c h1 h2 hR1 hR2 =>
      exact (h.insert (NdP.procStep hD (.step _ _ ℰ₁ _ hR1) (h1 ▸ h p))).insert
        (NdP.procStep hD (.step _ _ ℰ₂ _ hR2) (h2 ▸ h q))
  | select p q ℰ₁ ℰ₂ P1 P1' P2 P2' _ l h1 h2 hR1 hR2 =>
      exact (h.insert (NdP.procStep hD (.step _ _ ℰ₁ _ hR1) (h1 ▸ h p))).insert
        (NdP.procStep hD (.step _ _ ℰ₂ _ hR2) (h2 ▸ h q))

/-- A process related by `⇝*` to a value silently reaches a value. -/
theorem silent_to_value (hWFF : Network.WFEffSigs 𝔽) (hWFD : Network.WFProcDefs 𝔽 𝔻)
    {Θ : Network.PCtx} {τ : Network.Ty} {ē : EffSet} {P : Exp} {w : Network.Val}
    (h : ProphecyProcRedStar 𝔽 𝔻 Θ [] τ ē P (.val w)) :
    ∃ S, Network.ProcEpsStar 𝔽 𝔻 P S ∧ IsVal S := by
  obtain ⟨S, hPS, hSw⟩ := Prophecy.ParStar.bifurcate hWFF hWFD (Prophecy.ParStar.ofProphecyStar hWFF hWFD h)
  refine ⟨S, hPS, ?_⟩
  have key : ∀ {A B}, Prophecy.ParIntStar 𝔽 𝔻 Θ [] τ ē A B → (IsVal A ↔ IsVal B) := by
    intro A B hAB
    induction hAB with
    | refl => exact Iff.rfl
    | tail _ hstep ih => exact ih.trans hstep.isVal_iff
  exact (key hSw).mpr (by simp [IsVal])

end Net

end Choreff.Bisim
