import Choreff.DF.Diamond
import Choreff.DF.RandomDescent
import Choreff.Prophecy.ProjCompleteness
import Choreff.Steps
import Choreff.DF.Measure

/-!
# Deadlock freedom: network-side facts

Helpers for `deadlock_freedom_h` (`Bisim/HandlerGDF.lean`): single network steps (`NStep`),
all-values networks (`AllVal`, terminal), distinct offer labels as a network invariant
(`NetNd`), silently reaching values (`silent_to_value`), and the typing of a projection
network (`Projection.typed`).

(The earlier handler-free `deadlock_freedom`, by per-process views and random descent,
branch `derivation-epp`, is superseded by `deadlock_freedom_h` and was removed with the
views machinery; see `PN_TIGHT_PORT.md`.)
-/

namespace Choreff.DF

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
      exact h.insert (NdP_procStep hD (.step P P' ctx _ hRed) (h p _ hLk))
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hR1 hR2 =>
      exact (h.insert (NdP_procStep hD (.step _ _ ctx1 _ hR1) (h p _ h1))).insert
        (NdP_procStep hD (.step _ _ ctx2 _ hR2) (h q _ h2))
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hR1 hR2 =>
      exact (h.insert (NdP_procStep hD (.step _ _ ctx1 _ hR1) (h p _ h1))).insert
        (NdP_procStep hD (.step _ _ ctx2 _ hR2) (h q _ h2))

theorem AllVal.terminal {N N' : Network} (h : AllVal N) : ¬ NStep FSig D N N' := by
  rintro ⟨l, hs⟩
  have bad : ∀ {p ctx R R' l}, N.lookup p = some (Network.EvalCtx.fill ctx R) →
      Network.ProcRed FSig D R l R' → False := fun hLk hRed =>
    Prophecy.EvalCtx.fill_not_isVal (Prophecy.ProcRed.not_isVal hRed) (h _ _ hLk)
  cases hs with
  | tau _ _ _ _ _ hLk hRed => exact bad hLk hRed
  | com _ _ _ _ _ _ _ _ _ _ h1 _ hR1 _ => exact bad h1 hR1
  | select _ _ _ _ _ _ _ _ _ _ h1 _ hR1 _ => exact bad h1 hR1

theorem silentStar_rtg {N N' : Network} (h : Network.NetStepSilent_Star FSig D N N') :
    Relation.ReflTransGen (NStep FSig D) N N' := by
  induction h with
  | refl => exact .refl
  | step A B C hAB _ ih => exact .head ⟨_, hAB⟩ ih

/-- If every process can silently reach a value, the network can reach an
all-values state. -/
theorem to_values : ∀ (L : List PName) (N : Network),
    (∀ p ∈ L, ∀ P, N.lookup p = some P → ∃ S, SilentStar FSig D P S ∧ IsVal S) →
    ∃ W, Relation.ReflTransGen (NStep FSig D) N W ∧
      (∀ p ∈ L, ∀ P, W.lookup p = some P → IsVal P) ∧ (∀ p, p ∉ L → W.lookup p = N.lookup p)
  | [], N, _ => ⟨N, .refl, by simp, fun _ _ => rfl⟩
  | p :: rest, N, h => by
      cases hp : N.lookup p with
      | none =>
          obtain ⟨W, hW, hval, hsame⟩ := to_values rest N (fun q hq => h q (by simp [hq]))
          refine ⟨W, hW, ?_, fun q hq => hsame q (fun h' => hq (by simp [h']))⟩
          intro q hq Q hQ
          rcases List.mem_cons.mp hq with rfl | hq
          · by_cases hr : q ∈ rest
            · exact hval q hr Q hQ
            · rw [hsame q hr, hp] at hQ; cases hQ
          · exact hval q hq Q hQ
      | some P =>
          obtain ⟨S, hPS, hS⟩ := h p (by simp) P hp
          obtain ⟨N₁, hN₁, hN₁p, hN₁q⟩ := Prophecy.silentStar_net hPS hp
          have h' : ∀ q ∈ rest, ∀ Q, N₁.lookup q = some Q →
              ∃ S, SilentStar FSig D Q S ∧ IsVal S := by
            intro q hq Q hQ
            by_cases hqp : q = p
            · subst hqp; rw [hN₁p] at hQ; cases hQ; exact ⟨_, .refl, hS⟩
            · rw [hN₁q q hqp] at hQ; exact h q (by simp [hq]) Q hQ
          obtain ⟨W, hW, hval, hsame⟩ := to_values rest N₁ h'
          refine ⟨W, (silentStar_rtg hN₁).trans hW, ?_, ?_⟩
          · intro q hq Q hQ
            by_cases hr : q ∈ rest
            · exact hval q hr Q hQ
            · have hqp : q = p := by
                rcases List.mem_cons.mp hq with h | h
                · exact h
                · exact absurd h hr
              subst hqp
              rw [hsame q hr, hN₁p] at hQ; cases hQ; exact hS
          · intro q hq
            have hqp : q ≠ p := fun h' => hq (by simp [h'])
            rw [hsame q (fun h' => hq (by simp [h'])), hN₁q q hqp]

theorem to_values_net (N : Network)
    (h : ∀ p P, N.lookup p = some P → ∃ S, SilentStar FSig D P S ∧ IsVal S) :
    ∃ W, Relation.ReflTransGen (NStep FSig D) N W ∧ AllVal W := by
  obtain ⟨W, hW, hval, hsame⟩ := to_values N.keys.toList N (fun p _ P hP => h p P hP)
  refine ⟨W, hW, fun p P hP => ?_⟩
  by_cases hk : p ∈ N.keys.toList
  · exact hval p hk P hP
  · rw [hsame p hk] at hP
    exact absurd (Finmap.mem_of_lookup_eq_some hP)
      (by simpa [Finmap.mem_keys] using hk)

theorem NetProphecyStar.refl {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    (N : Network) : NetProphecyStar FSig D Θn T N N := by
  intro p
  cases h : N.lookup p with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some P => exact Or.inr ⟨P, P, rfl, rfl, .refl _⟩

theorem NetProphecyStar.trans {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N₁ N₂ N₃ : Network} (h₁ : NetProphecyStar FSig D Θn T N₁ N₂)
    (h₂ : NetProphecyStar FSig D Θn T N₂ N₃) : NetProphecyStar FSig D Θn T N₁ N₃ := by
  intro p
  rcases h₁ p with ⟨a, b⟩ | ⟨P, P', hP, hP', hc⟩ <;> rcases h₂ p with ⟨c, d⟩ | ⟨Q, Q', hQ, hQ', hc'⟩
  · exact Or.inl ⟨a, d⟩
  · rw [b] at hQ; cases hQ
  · rw [hP'] at c; cases c
  · rw [hP'] at hQ; cases hQ
    exact Or.inr ⟨P, Q', hP, hQ', hc.append hc'⟩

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

theorem normRed_typed (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    (hR : Choreo.ChoreoNormRed F D Γ M M') (hT : Choreo.TypedC F D Θ Γ M T ē) :
    Choreo.TypedC F D Θ Γ M' T ē := by
  induction hR with
  | base => exact hT
  | step ctx m m' m'' hRed _ ih =>
      exact ih (Choreo.thm_preservation hWFF hWFD hΓ _ _ _ hT (.tau_norm "" ctx m m' hRed))

theorem normRed_proj (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    (hR : Choreo.ChoreoNormRed F D Γ M M') (hT : Choreo.TypedC F D Θ Γ M T ē)
    {r : PName} {P : Proc} (hP : ProjChoreo F D hWFF hWFD r Γ M P) :
    ∃ P', ProjChoreo F D hWFF hWFD r Γ M' P' := by
  induction hR generalizing P with
  | base => exact ⟨P, hP⟩
  | step ctx m m' m'' hRed _ ih =>
      have hs : Choreo.ChoreoStep F D _ (ctx.fill m) .tau (ctx.fill m') :=
        .tau_norm "" ctx m m' hRed
      obtain ⟨P₁, hP₁⟩ := proj_step_preserves hΓ hDn.2.1 hT hs hP
      exact ih (Choreo.thm_preservation hWFF hWFD hΓ _ _ _ hT hs) hP₁

/-- A choreography typed at `Θ` whose every process projects has a projected
network on `Θ`. -/
theorem proj_net_of {Θ : Choreo.PCtx} {M : Choreo.Choreo}
    (h : ∀ r ∈ Θ, ∃ P, ProjChoreo F D hWFF hWFD r [] M P) :
    ∃ N, Projection F D hWFF hWFD Θ M N := Projection.exists Θ h

theorem Projection.all {Θ : Choreo.PCtx} {M : Choreo.Choreo} {N : Network}
    (h : Projection F D hWFF hWFD Θ M N) : ∀ r ∈ Θ, ∃ P, ProjChoreo F D hWFF hWFD r [] M P := by
  intro r hr
  obtain ⟨P, hP⟩ := h.exists_lookup hr
  exact ⟨P, (h.lookup_some hP).2⟩

theorem Projection.typed (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo} {N : Network}
    (hT : Choreo.TypedC F D Θ [] M T ē) (h : Projection F D hWFF hWFD Θ M N) :
    ∀ p P, N.lookup p = some P →
      Network.TypedN (projCEffSigs F) D_n ((fun r => Θ \ {r}) p) []
        P ((fun r => (projTy T r, projEffRow ē r)) p).1 ((fun r => (projTy T r, projEffRow ē r)) p).2 := by
  intro p P hP
  exact proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT p P (h.lookup_some hP).2

end Main

end Choreff.DF
