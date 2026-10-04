import Choreff.Bisim.Nodup
import Choreff.Projection.Completeness.Lift

/-!
# Deadlock freedom: network-side facts

Helpers for `deadlock_freedom` (`Bisim/DeadlockFreedom.lean`): single network steps (`NStep`),
all-values networks (`AllVal`, terminal), distinct offer labels as a network invariant
(`NetNd`), silently reaching values (`silent_to_value`), and the typing of a projection
network (`Projection.typed`).

(The earlier handler-free `deadlock_freedom`, by per-process views and random descent,
branch `derivation-epp`, is superseded by `deadlock_freedom` and was removed with the
views machinery; see `docs/history/PN_TIGHT_PORT.md`.)
-/

namespace Choreff.Bisim

open Network (Proc Network)
open Prophecy (IsVal NetProphecyStar ProphecyProcRedStar SilentStar)

/-- One network step, any label. -/
def NStep (FSig : List Network.EffSig) (D : List Network.ProcDef) (A B : Network) : Prop :=
  ∃ l, Network.NetStep FSig D A l B

def AllVal (N : Network) : Prop := ∀ p P, N.lookup p = some P → IsVal P

def NetNd (N : Network) : Prop := ∀ p P, N.lookup p = some P → NdP P

section Net

variable {FSig : List Network.EffSig} {D : List Network.ProcDef}

theorem NetNd.insert {N : Network} (h : NetNd N) {p : PName} {X : Proc} (hX : NdP X) :
    NetNd (N.insert p X) := by
  intro q Q hq
  by_cases hqp : q = p
  · subst hqp; rw [Finmap.lookup_insert] at hq; cases hq; exact hX
  · rw [Finmap.lookup_insert_of_ne _ hqp] at hq; exact h q Q hq

theorem NetNd.step (hD : ∀ d ∈ D, NdP d.body) {N N' : Network} (h : NetNd N)
    (hs : NStep FSig D N N') : NetNd N' := by
  obtain ⟨l, hs⟩ := hs
  cases hs with
  | tau p ctx P P' _ hLk hRed =>
      exact h.insert (NdP.procStep hD (.step P P' ctx _ hRed) (h p _ hLk))
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hR1 hR2 =>
      exact (h.insert (NdP.procStep hD (.step _ _ ctx1 _ hR1) (h p _ h1))).insert
        (NdP.procStep hD (.step _ _ ctx2 _ hR2) (h q _ h2))
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hR1 hR2 =>
      exact (h.insert (NdP.procStep hD (.step _ _ ctx1 _ hR1) (h p _ h1))).insert
        (NdP.procStep hD (.step _ _ ctx2 _ hR2) (h q _ h2))

/-- A process related by `⇝*` to a value silently reaches a value. -/
theorem silent_to_value (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Θ : Network.PCtx} {τ : Network.Ty} {ē : List Effect} {P : Proc} {w : Network.Val}
    (h : ProphecyProcRedStar FSig D Θ [] τ ē P (.val w)) :
    ∃ S, SilentStar FSig D P S ∧ IsVal S := by
  obtain ⟨S, hPS, hSw⟩ := Prophecy.ParStar.bifurcate hWFF hWFD (Prophecy.ParStar.ofProphecyStar hWFF hWFD h)
  refine ⟨S, hPS, ?_⟩
  have key : ∀ {A B}, Prophecy.ParIntStar FSig D Θ [] τ ē A B → (IsVal A ↔ IsVal B) := by
    intro A B hAB
    induction hAB with
    | refl => exact Iff.rfl
    | tail _ hstep ih => exact ih.trans hstep.isVal_iff
  exact (key hSw).mpr (by simp [IsVal])

end Net

section Main

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List Network.ProcDef}

theorem Projection.typed (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo} {N : Network}
    (hT : Choreo.TypedC F D Θ [] M T ē) (h : Projection F D hWFF hWFD Θ M N) :
    ∀ p P, N.lookup p = some P →
      Network.TypedN (projCEffSigs F) D_n ((fun r => Θ \ {r}) p) []
        P ((fun r => (projTy T r, projEffRow ē r)) p).1 ((fun r => (projTy T r, projEffRow ē r)) p).2 := by
  intro p P hP
  exact proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT p P (h.lookup_some hP).2

end Main

end Choreff.Bisim
