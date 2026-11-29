import Mathlib.Data.Finmap
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.TakeWhile

-- Shared primitive sorts for both the network and choreography languages.
-- Term variables are represented by de Bruijn indices (Nat), so there is
-- no named-variable sort here.  Process names, labels, and procedure/effect
-- names remain as strings because they have no binding structure.
namespace Choreff

abbrev PName    := String   -- process names:  p, q, r, ...
abbrev BrLabel  := String   -- branch labels:   l, l₁, l₂, ...
abbrev ProcName := String   -- procedure names: f, g, ...
abbrev EffName  := String   -- effect names:    F, G, ...

/-- An observable `μ`: what an outside observer sees of a step, the same in both languages
(the paper's §3.1.1): a communication, a selection, or the silent `τ`.  The languages'
actions (`Choreo.CAction`, `Network.Action`) differ; the evaluation strategies turn them
into observables. -/
inductive Observable : Type where
  | tau    : Observable
  | com    : PName → PName → Observable
  | select : PName → PName → BrLabel → Observable

-- An effect instantiation F(p̄): effect name applied to concrete process names.
structure Effect where
  name   : EffName
  params : List PName
  deriving Repr, DecidableEq

/-- An effect row ē: a finite set of effect instantiations. -/
abbrev EffSet := Finset Effect

/-! ### The effect-row API

Short names for the `Finset` lemmas used most on effect rows.  `Finset` lemmas and
operations (`Finset.image`, `Finset.filterMap`, …) apply directly as well. -/

namespace EffSet

variable {a b e : Effect} {ē ē₁ ē₂ ē₃ : EffSet}

theorem ext_iff' : ē₁ = ē₂ ↔ ∀ a, a ∈ ē₁ ↔ a ∈ ē₂ := Finset.ext_iff

@[simp] theorem mem_insert : a ∈ (insert b ē : EffSet) ↔ a = b ∨ a ∈ ē := Finset.mem_insert

@[simp] theorem mem_insert_self {a : Effect} {ē : EffSet} : a ∈ (insert a ē : EffSet) :=
  Finset.mem_insert_self a ē

theorem mem_insert_of_mem (h : a ∈ ē) : a ∈ (insert b ē : EffSet) := Finset.mem_insert_of_mem h

@[simp] theorem not_mem_empty (a : Effect) : a ∉ (∅ : EffSet) := Finset.notMem_empty a

theorem eq_empty_iff : ē = ∅ ↔ ∀ a, a ∉ ē := Finset.eq_empty_iff_forall_notMem

@[simp] theorem insert_ne_empty (a : Effect) (ē : EffSet) : (insert a ē : EffSet) ≠ ∅ :=
  Finset.insert_ne_empty a ē

@[simp] theorem empty_subset (ē : EffSet) : (∅ : EffSet) ⊆ ē := Finset.empty_subset ē

@[refl, simp] theorem subset_refl (ē : EffSet) : ē ⊆ ē := Finset.Subset.refl ē

@[simp] theorem mem_singleton : a ∈ ({b} : EffSet) ↔ a = b := Finset.mem_singleton

theorem mem_singleton_self (a : Effect) : a ∈ ({a} : EffSet) := Finset.mem_singleton_self a

theorem singleton_subset_iff : ({a} : EffSet) ⊆ ē ↔ a ∈ ē := Finset.singleton_subset_iff

theorem subset_trans (h₁ : ē₁ ⊆ ē₂) (h₂ : ē₂ ⊆ ē₃) : ē₁ ⊆ ē₃ := Finset.Subset.trans h₁ h₂

theorem subset_iff : ē₁ ⊆ ē₂ ↔ ∀ ⦃a⦄, a ∈ ē₁ → a ∈ ē₂ := Iff.rfl

theorem subset_empty_iff : ē ⊆ ∅ ↔ ē = ∅ := Finset.subset_empty

@[simp] theorem subset_insert (a : Effect) (ē : EffSet) : ē ⊆ (insert a ē : EffSet) :=
  Finset.subset_insert a ē

theorem insert_subset_iff : (insert a ē₁ : EffSet) ⊆ ē₂ ↔ a ∈ ē₂ ∧ ē₁ ⊆ ē₂ :=
  Finset.insert_subset_iff

theorem insert_subset_insert (a : Effect) (h : ē₁ ⊆ ē₂) :
    (insert a ē₁ : EffSet) ⊆ insert a ē₂ := Finset.insert_subset_insert a h

end EffSet

end Choreff
