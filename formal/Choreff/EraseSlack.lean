import Choreff.Projection.Properties

/-!
# When can `p` be erased from a `let` annotation?

Proposed step:  `let x:T = M₁ in M₂  ↦  let x:erase(T,p) = M₁ in M₂`  if `p ∉ pn(M₁)`,
with (1) `p ∉ pnTy (erase T p)` and (2) `projTy (erase T p) q = projTy T q` for `q ≠ p`.

(1) and (2) are *jointly unsatisfiable* as soon as some other participant's projected
type mentions `p`: a projected effect keeps the other participants of its source
effect as parameters, so `pnTy (projTy T q) ⊆ pnTy T` (`pnTy_projTy_sub`), and
(2) then forces `p` back into `erase T p` (`no_erase`).

This is reachable with `p ∉ pn(M₁)`: a slack effect row `[E(p,q)]` on `M₁`'s type
(`Instance` below).  `q` owns `M₁`, so `⟦let⟧_q` uses `letIn_in`, whose λ carries
`projTy T q` — condition (2) is really needed there.
-/

namespace Choreff.EraseSlack

open Choreo (TypedC)

theorem netPnEffRow_eq (ē : List Effect) : Network.pnEffRow ē = Choreo.pnEffRow ē := rfl

/-- A projected effect only keeps parameters of its source effect. -/
theorem projEffect_params_sub {e e' : Effect} {q : PName} (h : projEffect e q = some e') :
    e'.params.toFinset ⊆ e.params.toFinset := by
  obtain ⟨i, -, rfl⟩ := projEffect_eq_some_iff.mp h
  intro x hx
  simp only [List.mem_toFinset] at hx ⊢
  exact List.mem_of_mem_eraseIdx hx

theorem pnEffRow_proj_sub (ē : List Effect) (q : PName) :
    Network.pnEffRow (projEffRow ē q) ⊆ Choreo.pnEffRow ē := by
  intro x hx
  rw [netPnEffRow_eq, Choreo.pnEffRow_mem_iff'] at hx
  obtain ⟨e', he', hx⟩ := hx
  obtain ⟨e, he, hpe⟩ := mem_projEffRow_iff.mp he'
  rw [Choreo.pnEffRow_mem_iff']
  exact ⟨e, he, projEffect_params_sub hpe hx⟩

/-- Every process a projected type mentions is mentioned by the source type. -/
theorem pnTy_projTy_sub (T : Choreo.Ty) (q : PName) :
    Network.pnTy (projTy T q) ⊆ Choreo.pnTy T := by
  induction T with
  | baseat α r =>
    simp only [projTy]; split <;> simp [Network.pnTy]
  | arrow t1 ps ē t2 ih1 ih2 =>
    simp only [projTy]
    split
    · intro x hx
      simp only [Network.pnTy, Choreo.pnTy, Finset.mem_union] at hx ⊢
      rcases hx with (h | h) | h
      · exact Or.inl (Or.inl (Or.inr (ih1 h)))
      · exact Or.inl (Or.inr (ih2 h))
      · exact Or.inr (pnEffRow_proj_sub ē q h)
    · simp [Network.pnTy]

/-- **(1) and (2) are incompatible** whenever `q`'s projection of `T` mentions `p`. -/
theorem no_erase {T T' : Choreo.Ty} {p q : PName}
    (hp : p ∈ Network.pnTy (projTy T q)) (hproj : projTy T' q = projTy T q) :
    p ∈ Choreo.pnTy T' :=
  pnTy_projTy_sub T' q (hproj ▸ hp)

-- ─── A well-typed instance with `p ∉ pn(M₁)` ───────────────────────────────────

namespace Instance

abbrev p : PName := "p"
abbrev q : PName := "q"
abbrev r : PName := "r"

abbrev E : Effect := ⟨"E", [p, q]⟩
abbrev Bq : Choreo.Ty := .baseat "Bool" q
/-- `M₁`'s annotation: `E(p,q)` is pure slack in the row. -/
abbrev T : Choreo.Ty := .arrow Bq [] [E] Bq
abbrev lamQ : Choreo.Val := .lam Bq (.val (.var 0))
abbrev cond : Choreo.Choreo := .app (.com r q) (.val (.const (.bool true) r))
abbrev M₁ : Choreo.Choreo := .ite q cond (.val lamQ) (.val lamQ)
abbrev M : Choreo.Choreo := .letIn T M₁ (.val (.const (.bool true) p))

abbrev sig : Choreo.CEffSig := ⟨"E", ["a", "b"], .baseat "Bool" "a", .baseat "Bool" "a"⟩
abbrev F : List Choreo.CEffSig := [sig]
abbrev D : List Choreo.CProcDef := []
abbrev Θ : Choreo.PCtx := {p, q, r}

theorem hWFF : Choreo.WFEffSigs F := by
  simp [Choreo.WFEffSigs, Choreo.WFEffSig, Choreo.pnTy, Choreo.TyEffNodup]

theorem typed_lamQ : TypedC F D Θ [] (.val lamQ) T [] :=
  .abs Θ [] Bq Bq [] [E] _
    (.sub _ _ _ Bq Bq [] [E]
      (.var _ _ 0 Bq rfl (by simp [Choreo.pnTy]))
      (.baseat "Bool" q (by simp [Choreo.pnTy]))
      ⟨by simp [Choreo.pnTy, Choreo.pnEffRow, Choreo.pnEff], by simp,
       by simp [Choreo.EffRowNodup]; decide⟩)
    (by simp [Choreo.TyEffNodup])
    (by simp [Choreo.pnTy, Choreo.pnEffRow, Choreo.pnEff])

theorem typed_M₁ : TypedC F D Θ [] M₁ T [] :=
  .ite Θ [] cond _ _ q T [] (by decide)
    (.app Θ [] _ _ (.baseat "Bool" r) Bq [] []
      (.com Θ [] r q "Bool" (by decide) (by decide))
      (.const Θ [] (.bool true) r (by decide)))
    typed_lamQ typed_lamQ

theorem typed_M : TypedC F D Θ [] M (.baseat "Bool" p) [] :=
  .letIn Θ [] T _ M₁ _ [] (by simp [Choreo.pnTy, Choreo.pnEffRow, Choreo.pnEff])
    typed_M₁ (.const Θ [T] (.bool true) p (by decide))

/-- `p` has no part in `M₁` … -/
theorem p_notin_M₁ : p ∉ Choreo.pnChoreo [] M₁ := by
  simp [Choreo.pnChoreo, Choreo.pnVal, Choreo.pnTy]; decide

/-- … but `q` (who owns `M₁`, so `⟦let⟧_q` carries `projTy T q`) sees `p` in `T`. -/
theorem q_in_M₁ : q ∈ Choreo.pnChoreo [] M₁ := by
  simp [Choreo.pnChoreo]

theorem p_in_proj_q : p ∈ Network.pnTy (projTy T q) := by
  simp [projTy, Choreo.pnTy, projEffRow, projEffect, Network.pnTy, Network.pnEffRow,
    Network.pnEff, List.findIdx?]; decide

/-- **No `erase` works here**: any `T'` projecting at `q` like `T` still mentions `p`. -/
theorem no_erase_here (T' : Choreo.Ty) (h : projTy T' q = projTy T q) :
    p ∈ Choreo.pnTy T' :=
  no_erase p_in_proj_q h

end Instance

end Choreff.EraseSlack
