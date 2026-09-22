import Choreff.Deriv.Projection
import Choreff.Deriv.Semantics
import Choreff.Deriv.Annots
import Choreff.Choreo.Properties

/-!
# A single derivation cannot follow a shrinking `let`

The proposal: drop the `let` annotation and project a typing derivation.  With
*one* derivation for all processes, the bound variable `x` has one type `t₁`, and:

* an observer `p ∉ part(M₁)` needs `p ∉ pn(t₁)`, else its projection of the body
  mentions `x`, which it never binds (`obs_needs_x`) — keeping it would need the
  ghosting the proposal wants to avoid;
* a participant `q` projects the `let` to `(λ x:⟦t₁⟧_q. …) …`.

`pn(M₁)` shrinks as `M₁` runs, so `t₁` must shrink with it; and when `t₁` loses
`p`, `⟦t₁⟧_q` changes too if `t₁`'s row has an effect of `p` and `q` (`EraseSlack`'s
observation).  The network cannot follow: no real or prophecy step changes an
annotation (`Annots.lean`).  Here it is on one program, open in
`f : Bool@q →^{E(p,q)} Bool@q`:

    M   = let x = if_p false@p then select_{p,q} L (λy:Bool@q. f y)
                               else select_{p,q} R (λy:Bool@q. y)
          in x (true@q)
    M'  = let x = select_{p,q} R (λy:Bool@q. y) in x (true@q)      -- M →τ M'   (p's `if`)
    M'' = let x = λy:Bool@q. y in x (true@q)                         -- M' →sel M''

* every derivation of `M` gives `x` a type whose row contains `E(p,q)` (`forced`),
  so `⟦M⟧_q`'s `let`-λ is annotated with a row containing `E₁(p)`;
* in `M''`, `p ∉ part(M₁)`, so a derivation usable by `p` has `p ∉ pn(t₁)`, whose
  projection at `q` has no `E₁(p)`;
* **`no_move`**: nothing the network can reach from `⟦d⟧_q`, for any derivation `d`
  of `M`, is `⟦d''⟧_q` for such a `d''`.

With *per-process* derivations the problem disappears (`per_process`): `q` keeps the
derivation with `E`, `p` takes one without — which is ghosting, expressed as a
choice of derivation.
-/

namespace Choreff.Deriv.Obstruction

open Choreo (Ty pnTy PCtx TyCtx TySub)
open Annot (OkP OkV OkB Move)

abbrev p : PName := "p"
abbrev q : PName := "q"

abbrev E : Effect := ⟨"E", [p, q]⟩
abbrev Bq : Ty := .baseat "Bool" q
abbrev Tf : Ty := .arrow Bq [] [E] Bq          -- f's type
abbrev T₁ : Ty := .arrow Bq [] [E] Bq          -- the type every derivation of M gives x
abbrev Γ₀ : TyCtx := [Tf]
abbrev Θ₀ : PCtx := {p, q}

abbrev body₁ : Tm := .app (.var 1) (.val (.var 0))           -- f y
abbrev V₁ : Val := .lam Bq body₁
abbrev V₂ : Val := .lam Bq (.val (.var 0))
abbrev condF : Tm := .val (.const (.bool false) p)
abbrev M₁ : Tm := .ite p condF (.select p q "L" (.val V₁)) (.select p q "R" (.val V₂))
abbrev M₂ : Tm := .app (.var 0) (.val (.const (.bool true) q))
abbrev M : Tm := .letIn M₁ M₂
abbrev M' : Tm := .letIn (.select p q "R" (.val V₂)) M₂
abbrev M'' : Tm := .letIn (.val V₂) M₂

-- ─── M is well typed, and M →τ M' →sel M'' ──────────────────────────────────

theorem pnT₁ : pnTy T₁ = Θ₀ := by
  simp [pnTy, Choreo.pnEffRow, Choreo.pnEff] <;> decide

theorem hE_of {Θ : PCtx} (hp : p ∈ Θ) (hq : q ∈ Θ) : Choreo.EffRow.sub Θ [] [E] := by
  refine ⟨?_, by simp, by simp [Choreo.EffRowNodup] <;> decide⟩
  intro x hx; simp [Choreo.pnEffRow, Choreo.pnEff] at hx; rcases hx with rfl | rfl <;> assumption

theorem sub_of {Θ : PCtx} (hp : p ∈ Θ) (hq : q ∈ Θ) (t : Ty) (ht : pnTy t ⊆ Θ₀)
    (hn : Choreo.TyEffNodup t) : TySub Θ t t :=
  Choreo.TySub.refl t (fun x hx => by
    have := ht hx; simp at this; rcases this with rfl | rfl <;> assumption) hn

theorem hp₁ : p ∈ pnTy T₁ := by rw [pnT₁]; simp
theorem hq₁ : q ∈ pnTy T₁ := by rw [pnT₁]; simp

abbrev hE := hE_of (Θ := Θ₀) (by simp) (by simp)
theorem nodupT₁ : Choreo.TyEffNodup T₁ := by
  simp [Choreo.TyEffNodup, Choreo.EffRowNodup] <;> decide
abbrev subT₁ : TySub Θ₀ T₁ T₁ := sub_of (by simp) (by simp) T₁ (by rw [pnT₁]) nodupT₁

def dV₁ : Der Θ₀ Γ₀ (.val V₁) T₁ [] :=
  .abs _ _ Bq Bq [] [E] body₁
    (.app _ _ (.var 1) (.val (.var 0)) Bq Bq [] [E]
      (.sub _ _ _ Tf Tf [] [E] (.var _ _ 1 Tf rfl (fun _ h => h))
        (sub_of hp₁ hq₁ Tf (by rw [pnT₁]) nodupT₁) (hE_of hp₁ hq₁))
      (.sub _ _ _ Bq Bq [] [E] (.var _ _ 0 Bq rfl (fun x hx => by simp [pnTy] at hx; subst hx; exact hq₁))
        (.baseat _ _ hq₁) (hE_of hp₁ hq₁)))
    (by simp [Choreo.TyEffNodup]) (by rw [pnT₁])

def dV₂ : Der Θ₀ Γ₀ (.val V₂) T₁ [] :=
  .sub _ _ _ (.arrow Bq [] [] Bq) T₁ [] []
    (.abs _ _ Bq Bq [] [] _ (.var _ _ 0 Bq rfl (by simp [pnTy]))
      (by simp [Choreo.TyEffNodup]) (by simp [pnTy, Choreo.pnEffRow]))
    (.arrow _ _ _ _ _ _ _ _ (.baseat _ _ (by simp)) (.baseat _ _ (by simp))
      (by simp [pnTy, Choreo.pnEffRow, Choreo.pnEff])
      (by rw [pnT₁]) hE)
    ⟨by simp [Choreo.pnEffRow], by simp, by simp [Choreo.EffRowNodup]⟩

/-- The derivation of `x (true@q)` under `x : T₁`. -/
def dM₂ : Der Θ₀ (T₁ :: Γ₀) M₂ Bq [E] :=
  .app _ _ (.var 0) _ Bq Bq [] [E]
    (.sub _ _ _ T₁ T₁ [] [E] (.var _ _ 0 T₁ rfl (by rw [pnT₁])) subT₁ hE)
    (.sub _ _ _ Bq Bq [] [E] (.const _ _ (.bool true) q (by simp))
      (.baseat _ _ (by simp)) hE)

def dM : Der Θ₀ Γ₀ M Bq [E] :=
  .letIn _ _ T₁ Bq M₁ M₂ [E] (by rw [pnT₁])
    (.ite _ _ p condF _ _ T₁ [E] (by simp)
      (.sub _ _ _ _ _ [] [E] (.const _ _ (.bool false) p (by simp))
        (.baseat _ _ (by simp)) hE)
      (.sel _ _ p q "L" _ T₁ [E] (by simp) (by simp) (.sub _ _ _ _ _ _ _ dV₁ subT₁ hE))
      (.sel _ _ p q "R" _ T₁ [E] (by simp) (by simp) (.sub _ _ _ _ _ _ _ dV₂ subT₁ hE)))
    dM₂

/-- The preservation image at `M''`: `x` keeps the type `T₁`. -/
def dM''E : Der Θ₀ Γ₀ M'' Bq [E] :=
  .letIn _ _ T₁ Bq _ M₂ [E] (by rw [pnT₁]) (.sub _ _ _ _ _ _ _ dV₂ subT₁ hE) dM₂

abbrev Φ₀ : Footprint := [pnTy Tf]

theorem step₁ : Step Φ₀ M .tau M' :=
  .tau p {p} (.frame (.letL M₂) .nil) _ _ (.ifFalse p _ _) (by simp)
    (.frame _ _ _ _ (.hole _ _))

theorem step₂ : Step Φ₀ M' (.sel p q "R") M'' :=
  .sel p q "R" (.frame (.letL M₂) .nil) _ _ (.select p q "R" _)
    (.frame _ _ _ _ (.hole _ _)) (.frame _ _ _ _ (.hole _ _))

/-- …and in `M''` the let blocks nobody but `q`: `p` has left `M₁`. -/
theorem p_left : p ∉ pnTm Φ₀ (.val V₂) := by
  simp [pnTm, pnVal, pnTy]; decide


@[local simp] theorem ne_qp : (q : PName) ≠ p := by decide
@[local simp] theorem ne_pq : (p : PName) ≠ q := by decide

-- ═══ 1. Every derivation of `M` puts `E(p,q)` in `x`'s type ═══════════════════

/-- `T` is an arrow whose row contains `E(p,q)`. -/
def RowHasE (T : Ty) : Prop := ∃ a ps e b, T = .arrow a ps e b ∧ E ∈ e

theorem RowHasE.sub {Θ : PCtx} {T T' : Ty} (h : RowHasE T) (hs : TySub Θ T T') : RowHasE T' := by
  obtain ⟨a, ps, e, b, rfl, hE⟩ := h
  cases hs with
  | arrow _ _ _ _ _ _ _ _ _ _ _ _ hEff => exact ⟨_, _, _, _, rfl, hEff.2.1 hE⟩

theorem var_row {Θ : PCtx} {Γ : TyCtx} {x : Nat} {T Tx : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val (.var x)) T ē) (hx : Γ[x]? = some Tx) (h : RowHasE Tx) : RowHasE T := by
  generalize hm : Tm.val (.var x) = m at d
  induction d with
  | var _ _ x' t hl _ => cases hm; rw [hx] at hl; cases hl; exact h
  | sub _ _ _ _ _ _ _ _ hs _ ih => exact (ih hx hm).sub hs
  | _ => cases hm

theorem body_row {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ body₁ T ē) (hΓ : Γ[1]? = some Tf) : E ∈ ē := by
  generalize hm : body₁ = m at d
  induction d with
  | app _ _ v m t t' ps ē dv _ _ _ =>
      cases hm
      obtain ⟨_, _, _, _, h, hE⟩ := var_row dv hΓ ⟨_, _, _, _, rfl, by simp⟩
      cases h; exact hE
  | sub _ _ _ _ _ _ _ _ _ hr ih => exact hr.2.1 (ih hΓ hm)
  | _ => cases hm

theorem V₁_row {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val V₁) T ē) (hΓ : Γ[0]? = some Tf) : RowHasE T := by
  generalize hm : Tm.val V₁ = m at d
  induction d with
  | abs _ Γ' t t' ps ē' b db _ _ _ =>
      cases hm; exact ⟨_, _, _, _, rfl, body_row db (by simpa using hΓ)⟩
  | sub _ _ _ _ _ _ _ _ hs _ ih => exact (ih hΓ hm).sub hs
  | _ => cases hm

theorem selL_row {Θ : PCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ₀ (.select p q "L" (.val V₁)) T ē) : RowHasE T := by
  generalize hm : Tm.select p q "L" (.val V₁) = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | sel _ _ _ _ _ _ _ _ _ _ di _ => cases hm; subst hG; exact V₁_row di rfl
  | sub _ _ _ _ _ _ _ _ hs _ ih => exact (ih hm hG).sub hs
  | _ => cases hm

/-- **Forced**: whatever derivation types `M₁`, the type has `E(p,q)` in its row. -/
theorem forced {Θ : PCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ₀ M₁ T ē) : RowHasE T := by
  generalize hm : M₁ = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | ite _ _ _ _ _ _ _ _ _ _ d1 _ _ _ _ => cases hm; subst hG; exact selL_row d1
  | sub _ _ _ _ _ _ _ _ hs _ ih => exact (ih hm hG).sub hs
  | _ => cases hm

-- ═══ 2. Which annotations a projection can contain ════════════════════════════

/-- The projected effect `⟦E(p,q)⟧_q = E₁(p)`. -/
abbrev Eq₁ : Effect := ⟨"E" ++ "_" ++ toString 1, [p]⟩

theorem projE_q : projEffect E q = some Eq₁ := by decide

/-- Annotations allowed in `⟦M⟧_q`: `⊥`, `Bool`, or an arrow whose row has `E₁(p)`. -/
def OE (τ : Network.Ty) : Prop :=
  τ = .bot ∨ τ = .base "Bool" ∨ ∃ a e b, τ = .arrow a e b ∧ Eq₁ ∈ e

theorem OE_proj_of_rowHasE {T : Ty} (h : RowHasE T) : OE (projTy T q) := by
  obtain ⟨a, ps, e, b, rfl, hE⟩ := h
  have hany : e.any (fun e => q ∈ e.params) = true :=
    List.any_eq_true.mpr ⟨E, hE, by simp⟩
  refine Or.inr (Or.inr ⟨projTy a q, projEffRow e q, projTy b q, ?_, ?_⟩)
  · simp [projTy, hany]
  · exact mem_projEffRow_iff.mpr ⟨E, hE, projE_q⟩

-- A term with no `let`, whose λ-domains all project to `O`-annotations.
mutual
  def CleanV (r : PName) (O : Network.Ty → Prop) : Val → Prop
    | .var _     => True
    | .lam A b   => O (projTy A r) ∧ CleanT r O b
    | .com _ _   => True
    | .const _ _ => True

  def CleanT (r : PName) (O : Network.Ty → Prop) : Tm → Prop
    | .val v          => CleanV r O v
    | .app v m        => CleanV r O v ∧ CleanT r O m
    | .letIn _ _      => False
    | .ite _ a b c    => CleanT r O a ∧ CleanT r O b ∧ CleanT r O c
    | .select _ _ _ m => CleanT r O m
end

theorem merge_ok {O : Network.Ty → Prop} {P1 P2 Pm : Network.Proc}
    (h : merge P1 P2 = some Pm) (h1 : OkP O P1) (h2 : OkP O P2) : OkP O Pm := by
  unfold merge at h
  split at h
  · cases h; trivial
  · split at h
    · cases h
      simp only [OkP] at h1 h2 ⊢
      rw [Annot.OkB_iff] at h1 h2 ⊢
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h1 x hx
      · exact h2 x hx
    · cases h
  · cases h

theorem clean_proj {O : Network.Ty → Prop} (hbot : O .bot) (r : PName) :
    ∀ {Θ : PCtx} {Γ : TyCtx} {m : Tm} {t : Ty} {ē : List Effect} (d : Der Θ Γ m t ē),
      CleanT r O m → ∀ X, d.proj r = some X → OkP O X := by
  intro Θ Γ m t ē d
  induction d with
  | var _ _ x t _ _ =>
      intro _ X h; simp only [Der.proj, Option.some.injEq] at h; subst h; split <;> trivial
  | const _ _ c q _ =>
      intro _ X h; simp only [Der.proj, Option.some.injEq] at h; subst h; split <;> trivial
  | com _ _ q' r' _ _ _ =>
      intro _ X h; simp only [Der.proj, Option.some.injEq] at h; subst h
      split
      · trivial
      · split <;> trivial
  | abs _ _ t _ _ _ _ d _ _ ih =>
      intro hc X h
      simp only [CleanT, CleanV] at hc
      simp only [Der.proj] at h
      cases hB : d.proj r with
      | none => simp [hB] at h
      | some B =>
          rw [hB] at h
          dsimp only [bind, Option.bind] at h
          split at h
          · cases h; exact ⟨hc.1, ih hc.2 B hB⟩
          · cases h; trivial
  | app _ _ _ _ _ _ _ _ dv dm ihv ihm =>
      intro hc X h
      simp only [CleanT] at hc
      simp only [Der.proj] at h
      cases hV : dv.proj r with
      | none => simp [hV] at h
      | some V =>
        cases hP : dm.proj r with
        | none => simp [hV, hP] at h
        | some P =>
            rw [hV, hP] at h
            dsimp only [bind, Option.bind] at h
            split at h
            · cases h; exact ⟨ihv hc.1 V hV, ihm hc.2 P hP⟩
            · cases h; trivial
  | ite _ _ q' _ _ _ _ _ _ d d1 d2 ih ih1 ih2 =>
      intro hc X h
      simp only [CleanT] at hc
      simp only [Der.proj] at h
      cases hP : d.proj r with
      | none => simp [hP] at h
      | some P =>
        cases hP1 : d1.proj r with
        | none => simp [hP, hP1] at h
        | some P1 =>
          cases hP2 : d2.proj r with
          | none => simp [hP, hP1, hP2] at h
          | some P2 =>
            rw [hP, hP1, hP2] at h
            dsimp only [bind, Option.bind] at h
            have ok := ih hc.1 P hP
            have ok1 := ih1 hc.2.1 P1 hP1
            have ok2 := ih2 hc.2.2 P2 hP2
            split at h
            · cases h; exact ⟨ok, ok1, ok2⟩
            · cases hm : merge P1 P2 with
              | none => simp [hm] at h
              | some Pm =>
                  rw [hm] at h
                  dsimp only [bind, Option.bind] at h
                  have okm := merge_ok hm ok1 ok2
                  split at h
                  · cases h; exact ⟨⟨hbot, Annot.OkP_shift O 0 1 Pm okm⟩, ok⟩
                  · cases h; exact okm
  | sel _ _ q' r' _ _ _ _ _ _ d ih =>
      intro hc X h
      simp only [CleanT] at hc
      simp only [Der.proj] at h
      cases hP : d.proj r with
      | none => simp [hP] at h
      | some P =>
          rw [hP] at h
          dsimp only [bind, Option.bind] at h
          have ok := ih hc P hP
          split at h
          · cases h; exact ok
          · split at h
            · cases h; exact ⟨ok, trivial⟩
            · cases h; exact ok
  | letIn => intro hc; simp [CleanT] at hc
  | sub _ _ _ _ _ _ _ d _ _ ih => exact ih



-- ═══ 3. The obstruction ══════════════════════════════════════════════════════

/-- The derivation's `let` (under any `sub`s) gives its variable a type without `r`. -/
def LetAvoids (r : PName) : {Θ : PCtx} → {Γ : TyCtx} → {m : Tm} → {t : Ty} → {ē : List Effect} →
    Der Θ Γ m t ē → Prop
  | _, _, _, _, _, .letIn _ _ t1 _ _ _ _ _ _ _ => r ∉ pnTy t1
  | _, _, _, _, _, .sub _ _ _ _ _ _ _ d _ _     => LetAvoids r d
  | _, _, _, _, _, _                           => True

theorem clean_M₁ : CleanT q OE M₁ := by
  simp [CleanT, CleanV, OE, projTy]

theorem clean_M₂ : CleanT r O M₂ := by simp [CleanT, CleanV]

theorem OE_bot : OE .bot := Or.inl rfl

/-- Every projection of every derivation of `M` at `q` only has `OE` annotations. -/
theorem M_ok {Θ : PCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ₀ M T ē) :
    ∀ X, d.proj q = some X → OkP OE X := by
  generalize hm : M = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | letIn _ _ t1 _ _ _ _ _ d1 d2 _ _ =>
      cases hm; subst hG
      intro X h
      simp only [Der.proj] at h
      cases hP1 : d1.proj q with
      | none => simp [hP1] at h
      | some P1 =>
        cases hP2 : d2.proj q with
        | none => simp [hP1, hP2] at h
        | some P2 =>
          rw [hP1, hP2] at h
          dsimp only [bind, Option.bind] at h
          have ok1 := clean_proj OE_bot q d1 clean_M₁ P1 hP1
          have ok2 := clean_proj OE_bot q d2 clean_M₂ P2 hP2
          split at h
          · cases h; exact ⟨⟨OE_proj_of_rowHasE (forced d1), ok2⟩, ok1⟩
          · cases h; exact Annot.OkP_subst OE 0 _ _ trivial ok2
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm hG
  | _ => cases hm

theorem lam_dom {Θ : PCtx} {Γ : TyCtx} {b : Tm} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val (.lam Bq b)) T ē) : ∃ ps e b', T = .arrow Bq ps e b' := by
  generalize hm : Tm.val (.lam Bq b) = m at d
  induction d with
  | abs => cases hm; exact ⟨_, _, _, rfl⟩
  | sub _ _ _ _ _ _ _ _ hs _ ih =>
      obtain ⟨ps, e, b', rfl⟩ := ih hm
      cases hs with
      | arrow _ _ _ _ _ _ _ _ hd _ _ _ _ => cases hd; exact ⟨_, _, _, rfl⟩
  | _ => cases hm

theorem lam_part {Θ : PCtx} {Γ : TyCtx} {A : Ty} {b : Tm} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val (.lam A b)) T ē) : pnTy A ⊆ d.part := by
  generalize hm : Tm.val (.lam A b) = m at d
  induction d with
  | abs => cases hm; simp [Der.part]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

/-- A type of `λy:Bool@q. y` that avoids `p` projects at `q` without `E₁(p)`. -/
theorem not_OE {ps : List PName} {e : List Effect} {b : Ty}
    (hav : p ∉ pnTy (.arrow Bq ps e b)) : ¬ OE (projTy (.arrow Bq ps e b) q) := by
  have hq : projTy (.arrow Bq ps e b) q = .arrow (.base "Bool") (projEffRow e q) (projTy b q) := by
    simp [projTy, pnTy]
  rw [hq]
  rintro (h | h | ⟨a, e', b', h, hmem⟩)
  · cases h
  · cases h
  · cases h
    obtain ⟨e₀, he₀, hpe⟩ := mem_projEffRow_iff.mp hmem
    have : e₀ = E := projEffect_injective hpe projE_q
    subst this
    apply hav
    simp only [pnTy, Finset.mem_union]
    exact Or.inr ((Choreo.pnEffRow_mem_iff' e p).mpr ⟨E, he₀, by simp [Choreo.pnEff]⟩)

/-- …so the projection at `q` of a `p`-avoiding derivation of `M''` is not `OE`. -/
theorem M''_not_ok {Θ : PCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ₀ M'' T ē)
    (hav : LetAvoids p d) : ∀ Y, d.proj q = some Y → ¬ OkP OE Y := by
  generalize hm : M'' = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | letIn _ _ t1 _ _ _ _ _ d1 d2 _ _ =>
      cases hm; subst hG
      intro Y h hok
      simp only [LetAvoids] at hav
      obtain ⟨ps, e, b, rfl⟩ := lam_dom d1
      have hin : q ∈ d1.part := lam_part d1 (by simp [pnTy])
      simp only [Der.proj] at h
      cases hP1 : d1.proj q with
      | none => simp [hP1] at h
      | some P1 =>
        cases hP2 : d2.proj q with
        | none => simp [hP1, hP2] at h
        | some P2 =>
          rw [hP1, hP2] at h
          dsimp only [bind, Option.bind] at h
          rw [if_pos hin] at h
          cases h
          exact not_OE hav hok.1.1
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm hG (by simpa only [LetAvoids] using hav)
  | _ => cases hm

/-- **The obstruction.**  Take any derivation `d` of `M` and any derivation `d''` of
`M''` usable by the observer `p` (its `let` type avoids `p`).  No sequence of real
network steps and prophecy steps takes `q`'s projection of `d` to `q`'s projection
of `d''`: the latter carries a `let` annotation without `E₁(p)`, and the network
never invents annotations. -/
theorem no_move {Θ Θ'' : PCtx} {T T'' : Ty} {ē ē'' : List Effect}
    (d : Der Θ Γ₀ M T ē) (d'' : Der Θ'' Γ₀ M'' T'' ē'') (hav : LetAvoids p d'')
    {X Y : Network.Proc} (hX : d.proj q = some X) (hY : d''.proj q = some Y) :
    ¬ Relation.ReflTransGen Move X Y := fun hXY =>
  M''_not_ok d'' hav Y hY (Annot.OkP_evolve OE OE_bot hXY (M_ok d X hX))



-- ═══ 4. Why the observer needs `p ∉ pn(t₁)` ═══════════════════════════════════

theorem var_proj {Θ : PCtx} {Γ : TyCtx} {x : Nat} {T Tx : Ty} {ē : List Effect} {r : PName}
    (d : Der Θ Γ (.val (.var x)) T ē) (hx : Γ[x]? = some Tx) (hr : r ∈ pnTy Tx) :
    d.proj r = some (.val (.var x)) ∧ r ∈ d.part := by
  generalize hm : Tm.val (.var x) = m at d
  induction d with
  | var _ _ x' t hl _ =>
      cases hm; rw [hx] at hl; cases hl
      simp [Der.proj, Der.part, hr]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hx hm
  | _ => cases hm

theorem const_proj {Θ : PCtx} {Γ : TyCtx} {c : Const} {q' : PName} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val (.const c q')) T ē) (r : PName) : ∃ P, d.proj r = some P := by
  generalize hm : Tm.val (.const c q') = m at d
  induction d with
  | const => exact ⟨_, rfl⟩
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

/-- If the derivation keeps `p` in `x`'s type, `p`'s projection of the body `x (true@q)`
uses `x` — so the observer case `substProc 0 ⊥ (…)` of `Der.proj` is a real
substitution of `⊥` for `x`: ghosting, reintroduced. -/
theorem obs_needs_x {Θ : PCtx} {t₁ T : Ty} {ē : List Effect}
    (d : Der Θ (t₁ :: Γ₀) M₂ T ē) (hp : p ∈ pnTy t₁) :
    ∃ P, d.proj p = some (.app (.val (.var 0)) P) := by
  generalize hm : M₂ = m at d
  generalize hG : t₁ :: Γ₀ = G at d
  induction d with
  | app _ _ _ _ _ _ _ _ dv dm _ _ =>
      cases hm; subst hG
      obtain ⟨hv, hin⟩ := var_proj dv (Tx := t₁) rfl hp
      obtain ⟨P, hP⟩ := const_proj dm p
      refine ⟨P, ?_⟩
      simp only [Der.proj]
      rw [hv, hP]
      dsimp only [bind, Option.bind]
      rw [if_pos (Finset.mem_union_left _ hin)]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm hG
  | _ => cases hm

-- ═══ 5. Non-vacuity, and the per-process escape ═══════════════════════════════

/-- A derivation of `M''` the observer `p` can use: `x : Bool@q → Bool@q`. -/
def dM''T : Der Θ₀ Γ₀ M'' Bq [] :=
  .letIn _ _ (.arrow Bq [] [] Bq) Bq _ M₂ [] (by simp [pnTy, Choreo.pnEffRow])
    (.abs _ _ Bq Bq [] [] _ (.var _ _ 0 Bq rfl (by simp [pnTy]))
      (by simp [Choreo.TyEffNodup]) (by simp [pnTy, Choreo.pnEffRow]))
    (.app _ _ (.var 0) _ Bq Bq [] []
      (.var _ _ 0 _ rfl (by simp [pnTy, Choreo.pnEffRow]))
      (.const _ _ (.bool true) q (by simp)))

theorem dM''T_avoids : LetAvoids p dM''T := by
  show p ∉ pnTy (.arrow Bq [] [] Bq)
  simp [pnTy, Choreo.pnEffRow]

theorem dM''E_not_avoids : ¬ LetAvoids p dM''E := fun h => absurd hp₁ h

abbrev P2q : Network.Proc := .app (.val (.var 0)) (.val (.const (.bool true)))
abbrev P2p : Network.Proc := .app (.val (.var 0)) (.val .bot)
abbrev lamL : Network.Val := .lam (.base "Bool") (.app (.val (.var 1)) (.val (.var 0)))
abbrev lamR : Network.Val := .lam (.base "Bool") (.val (.var 0))

theorem proj_dM_q : dM.proj q =
    some (.app (.val (.lam (projTy T₁ q) P2q)) (.offer p [("L", .val lamL), ("R", .val lamR)])) := by
  simp [Der.proj, Der.part, dM, dM₂, dV₁, dV₂, pnTy, Choreo.pnEffRow, Choreo.pnEff, merge,
    labelsDisjoint, projTy]

theorem proj_dM''E_q : dM''E.proj q = some (.app (.val (.lam (projTy T₁ q) P2q)) (.val lamR)) := by
  simp [Der.proj, Der.part, dM''E, dM₂, dV₂, pnTy, Choreo.pnEffRow, Choreo.pnEff, projTy]

theorem proj_dM''T_q :
    dM''T.proj q = some (.app (.val (.lam (projTy (.arrow Bq [] [] Bq) q) P2q)) (.val lamR)) := by
  simp [Der.proj, Der.part, dM''T, pnTy, Choreo.pnEffRow, projTy]

/-- `no_move` is not vacuous: both sides project. -/
theorem no_move_nonvacuous :
    (∃ X, dM.proj q = some X) ∧ (∃ Y, dM''T.proj q = some Y) :=
  ⟨⟨_, proj_dM_q⟩, ⟨_, proj_dM''T_q⟩⟩

abbrev selL_p : Network.Proc :=
  .select q "L" (.val (.lam .bot (.app (.val (.var 1)) (.val .bot))))

theorem proj_dM_p : dM.proj p =
    some (.app (.val (.lam (projTy T₁ p) P2p))
      (.ite (.val (.const (.bool false))) selL_p (.select q "R" (.val .bot)))) := by
  simp [Der.proj, Der.part, dM, dM₂, dV₁, dV₂, pnTy, Choreo.pnEffRow, Choreo.pnEff, projTy]

theorem proj_dM''T_p : dM''T.proj p = some (.val .bot) := by
  simp [Der.proj, Der.part, dM''T, pnTy, Choreo.pnEffRow, Network.substProc, Network.substVal]

/-- **Per-process derivations escape.**  Along `M →τ M' →sel M''`, `q`'s network
state moves (by the `offer` it takes) to `q`'s projection of the derivation that
keeps `x : T₁`, and `p`'s moves (its `if`, its `select`, a β and a `⊥ ⊥`) to `p`'s
projection of the derivation that gives `x` a `p`-free type.  No single derivation
of `M''` does both (`no_move`): the two processes must be allowed different ones —
i.e. `p` must see `x` "ghosted". -/
theorem per_process :
    (Relation.ReflTransGen Move
      (.app (.val (.lam (projTy T₁ q) P2q)) (.offer p [("L", .val lamL), ("R", .val lamR)]))
      (.app (.val (.lam (projTy T₁ q) P2q)) (.val lamR))) ∧
    (Relation.ReflTransGen Move
      (.app (.val (.lam (projTy T₁ p) P2p))
        (.ite (.val (.const (.bool false))) selL_p (.select q "R" (.val .bot))))
      (.val .bot)) := by
  constructor
  · refine .single (Or.inl ⟨.offerL p "R", ?_⟩)
    exact .step (.offer p [("L", .val lamL), ("R", .val lamR)]) (.val lamR)
      [.appR (.lam (projTy T₁ q) P2q)] _ (.offer p "R" _ _ (by simp))
  · have m1 : Move
        (.app (.val (.lam (projTy T₁ p) P2p))
          (.ite (.val (.const (.bool false))) selL_p (.select q "R" (.val .bot))))
        (.app (.val (.lam (projTy T₁ p) P2p)) (.select q "R" (.val .bot))) :=
      Or.inl ⟨_, .step _ _ [.appR (.lam (projTy T₁ p) P2p)] _ (.pIfFalse _ _)⟩
    have m2 : Move (.app (.val (.lam (projTy T₁ p) P2p)) (.select q "R" (.val .bot)))
        (.app (.val (.lam (projTy T₁ p) P2p)) (.val .bot)) :=
      Or.inl ⟨_, .step _ _ [.appR (.lam (projTy T₁ p) P2p)] _ (.choice q "R" _)⟩
    have m3 : Move (.app (.val (.lam (projTy T₁ p) P2p)) (.val .bot))
        (.app (.val .bot) (.val .bot)) := by
      refine Or.inl ⟨.silent, ?_⟩
      have := Network.ProcStep.step (F := []) (D := []) _ _ [] _
        (Network.ProcRed.pApp (projTy T₁ p) P2p .bot)
      simpa [Network.EvalCtx.fill, Network.substProc, Network.substVal, Network.shiftVal]
        using this
    have m4 : Move (.app (.val .bot) (.val .bot)) (.val .bot) :=
      Or.inl ⟨.silent, .step _ _ [] _ .pBot⟩
    exact .tail (.tail (.tail (.single m1) m2) m3) m4

end Choreff.Deriv.Obstruction
