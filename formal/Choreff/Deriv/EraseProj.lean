import Choreff.Projection.Defs
import Choreff.Choreo.Properties
import Choreff.Deriv.Obstruction

/-!
# When does re-tightening at `q` change another process's annotation?

`derivation-bisim` re-tightens a `let` at `q` by `eraseP q` (`Bisim/Tighten.lean`;
the definitions are copied here, that branch is not an ancestor of this one).
`projTy_eraseP`: for `r ≠ q`, `⟦eraseP q T⟧_r = ⟦T⟧_r` unless some effect in a row
that `eraseP` touches mentions **both** `q` and `r`.  So a globally tight derivation
needs a network-side change of annotation (the narrowing rule of `Narrow.lean`) only
because of *multiparty* effects shared between the leaving process and one that stays.
-/

namespace Choreff.Deriv.EraseProj

open Choreo (Ty pnTy)

def eraseRow (p : PName) (ē : List Effect) : List Effect := ē.filter (fun e => p ∉ e.params)

def lostNames (p : PName) (ē : List Effect) : List PName :=
  (ē.filter (fun e => p ∈ e.params)).flatMap (·.params)

def eraseP (p : PName) : Ty → Ty
  | .baseat α q        => .baseat α q
  | .arrow t ps ē t'   =>
      .arrow t ((ps ++ lostNames p ē).filter (· ≠ p)) (eraseRow p ē) (eraseP p t')

/-- No effect on `T`'s codomain spine (the rows `eraseP` acts on) mentions both `q`
and `r`. -/
def NoShared (q r : PName) : Ty → Prop
  | .baseat _ _      => True
  | .arrow _ _ ē t'  => (∀ e ∈ ē, q ∈ e.params → r ∉ e.params) ∧ NoShared q r t'

theorem mem_pnEffRow {ē : List Effect} {r : PName} :
    r ∈ Choreo.pnEffRow ē ↔ ∃ e ∈ ē, r ∈ e.params := by
  rw [Choreo.pnEffRow_mem_iff']; simp [Choreo.pnEff]

/-- `eraseP q` keeps every other name (the lost ones move to the participant list). -/
theorem mem_pnTy_eraseP {q r : PName} (hqr : q ≠ r) :
    ∀ (T : Ty), r ∈ pnTy (eraseP q T) ↔ r ∈ pnTy T
  | .baseat _ _ => by simp [eraseP]
  | .arrow t ps ē t' => by
      have ih := mem_pnTy_eraseP hqr t'
      simp only [eraseP, pnTy, Finset.mem_union, List.mem_toFinset, List.mem_filter,
        List.mem_append, mem_pnEffRow, eraseRow, lostNames, List.mem_flatMap,
        decide_eq_true_eq, ne_eq, ih, Ne.symm hqr, not_false_eq_true, and_true]
      constructor
      · rintro ((((h | ⟨e, ⟨he, -⟩, hr⟩) | h) | h) | ⟨e, ⟨he, -⟩, hr⟩)
        · exact .inl (.inl (.inl h))
        · exact .inr ⟨e, he, hr⟩
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
        · exact .inr ⟨e, he, hr⟩
      · rintro (((h | h) | h) | ⟨e, he, hr⟩)
        · exact .inl (.inl (.inl (.inl h)))
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
        · by_cases hq : q ∈ e.params
          · exact .inl (.inl (.inl (.inr ⟨e, ⟨he, hq⟩, hr⟩)))
          · exact .inr ⟨e, ⟨he, hq⟩, hr⟩

theorem projEffRow_eraseRow {q r : PName} {ē : List Effect}
    (h : ∀ e ∈ ē, q ∈ e.params → r ∉ e.params) :
    projEffRow (eraseRow q ē) r = projEffRow ē r := by
  rw [projEffRow_eq_filterMap, projEffRow_eq_filterMap]
  induction ē with
  | nil => rfl
  | cons e rest ih =>
      have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
      simp only [eraseRow] at ih' ⊢
      by_cases hq : q ∈ e.params
      · have hn : projEffect e r = none := by
          rw [projEffect_eq_none_iff, List.findIdx?_eq_none_iff]
          intro x hx
          simp only [beq_eq_false_iff_ne, ne_eq]
          rintro rfl
          exact h e (by simp) hq hx
        rw [List.filter_cons_of_neg (by simpa using hq), List.filterMap_cons, hn]
        exact ih'
      · rw [List.filter_cons_of_pos (by simpa using hq), List.filterMap_cons,
          List.filterMap_cons, ih']

/-- **Re-tightening at `q` is invisible at `r`** unless an effect mentions both. -/
theorem projTy_eraseP {q r : PName} (hqr : q ≠ r) :
    ∀ (T : Ty), NoShared q r T → projTy (eraseP q T) r = projTy T r
  | .baseat _ _, _ => by simp [eraseP]
  | .arrow t ps ē t', ⟨h, hs⟩ => by
      have ih := projTy_eraseP hqr t' hs
      have hrow := projEffRow_eraseRow h
      have hps : r ∈ (ps ++ lostNames q ē).filter (· ≠ q) ↔ r ∈ ps := by
        simp only [List.mem_filter, List.mem_append, lostNames, List.mem_flatMap,
          decide_eq_true_eq, ne_eq, Ne.symm hqr, not_false_eq_true, and_true]
        constructor
        · rintro (h' | ⟨e, ⟨he, hq⟩, hr⟩)
          · exact h'
          · exact absurd hr (h e he (by simpa using hq))
        · exact .inl
      have hany : (eraseRow q ē).any (fun e => r ∈ e.params) = ē.any (fun e => r ∈ e.params) := by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        simp only [eraseRow, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨e, ⟨he, -⟩, hr⟩; exact ⟨e, he, hr⟩
        · rintro ⟨e, he, hr⟩
          exact ⟨e, ⟨he, fun hq => h e he hq hr⟩, hr⟩
      simp only [eraseP, projTy, hps, mem_pnTy_eraseP hqr t', hany, hrow, ih]

/-- The condition is needed: on `Obstruction`'s `T₁ = Bool@q →^{E(p,q)} Bool@q`,
erasing `p` changes `q`'s projection (it loses `E₁(p)`). -/
theorem shared_changes :
    projTy (eraseP "p" Obstruction.T₁) "q" ≠ projTy Obstruction.T₁ "q" := by
  simp [eraseP, eraseRow, lostNames, projTy, Choreo.pnTy, projEffRow_eq_filterMap, projEffect]
  decide
