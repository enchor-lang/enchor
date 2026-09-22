import Mathlib.Logic.Relation

/-!
# Random descent

For a relation with the diamond property (`b = c ∨ ∃ d, b → d ∧ c → d` whenever
`a → b` and `a → c`) on a forward-closed invariant: if `a` reaches a *terminal*
`z` in `n` steps, then every `m`-step reduction from `a` has `m ≤ n` and can still
reach `z` in the remaining `n - m` steps.  In particular all maximal reductions
from `a` end in `z`, and none is infinite.
-/

namespace Choreff.DF

inductive NSteps {α : Type*} (R : α → α → Prop) : Nat → α → α → Prop where
  | zero (a : α) : NSteps R 0 a a
  | succ {n : Nat} {a b c : α} : R a b → NSteps R n b c → NSteps R (n + 1) a c

variable {α : Type*} {R : α → α → Prop}

theorem NSteps.append {n m : Nat} {a b c : α} (h₁ : NSteps R n a b) (h₂ : NSteps R m b c) :
    NSteps R (n + m) a c := by
  induction h₁ with
  | zero => simpa using h₂
  | succ hab _ ih =>
      have := NSteps.succ hab (ih h₂)
      rwa [Nat.add_right_comm] at this

theorem NSteps.of_rtg {a b : α} (h : Relation.ReflTransGen R a b) : ∃ n, NSteps R n a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero _⟩
  | head hab _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .succ hab h⟩

theorem NSteps.terminal_eq {n : Nat} {a b : α} (h : NSteps R n a b) (ht : ∀ c, ¬ R a c) :
    n = 0 ∧ a = b := by
  cases h with
  | zero => exact ⟨rfl, rfl⟩
  | succ hab _ => exact absurd hab (ht _)

theorem random_descent {I : α → Prop} (hI : ∀ a b, I a → R a b → I b)
    (hD : ∀ a b c, I a → R a b → R a c → b = c ∨ ∃ d, R b d ∧ R c d) :
    ∀ (n : Nat) (a z : α), NSteps R n a z → (∀ w, ¬ R z w) → I a →
      ∀ (m : Nat) (b : α), NSteps R m a b → m ≤ n ∧ NSteps R (n - m) b z := by
  intro n
  induction n with
  | zero =>
      intro a z hz ht _ m b hb
      obtain ⟨-, rfl⟩ := hz.terminal_eq (fun _ h => by cases hz; exact ht _ h)
      obtain ⟨rfl, rfl⟩ := hb.terminal_eq ht
      exact ⟨Nat.le_refl _, .zero _⟩
  | succ n ih =>
      intro a z hz ht hIa m b hb
      cases hz with
      | succ haa₁ ha₁z =>
      rename_i a₁
      cases hb with
      | zero => exact ⟨Nat.zero_le _, .succ haa₁ ha₁z⟩
      | @succ m' _ b₁ _ hab₁ hb₁b =>
          have hIa₁ := hI _ _ hIa haa₁
          rcases hD _ _ _ hIa haa₁ hab₁ with rfl | ⟨d, ha₁d, hb₁d⟩
          · obtain ⟨hle, hrest⟩ := ih a₁ z ha₁z ht hIa₁ m' b hb₁b
            exact ⟨by omega, by simpa using hrest⟩
          · obtain ⟨h1, hdz⟩ := ih a₁ z ha₁z ht hIa₁ 1 d (.succ ha₁d (.zero _))
            have hb₁z : NSteps R n b₁ z := by
              have := NSteps.succ hb₁d hdz
              rwa [Nat.sub_add_cancel h1] at this
            obtain ⟨hle, hrest⟩ := ih b₁ z hb₁z ht (hI _ _ hIa hab₁) m' b hb₁b
            exact ⟨by omega, by simpa using hrest⟩

end Choreff.DF
