import Choreff.Choreo.Typing

/-!
# Subtyping

`TySub` is a preorder (`TySub.refl`, `TySub.trans`), monotone in the process context; effect erasure on types (`eraseEffSet`, `eraseEffTy`).
-/

namespace Choreff.Choreo

-- ─── Effect erasure ──────────────────────────────────────────────────────────

def eraseEffSet (eff : Effect) (ē : EffSet) : EffSet :=
  ē.filter (· ≠ eff)

-- erase_{F(p̄)}(τ): remove effect F(p̄) from all effect sets in τ.
-- When F(p̄) ∈ ē for an arrow type, we compensate the pnTy loss by migrating
-- eff.params into the ps field, so that pnTy (eraseEffTy eff τ) = pnTy τ always.
def eraseEffTy (eff : Effect) : Ty → Ty
  | .boolAt p       => .boolAt p
  | .arrow τ₁ ps ē τ₂ =>
      .arrow (eraseEffTy eff τ₁)
             (if eff ∈ ē then ps ∪ eff.params.toFinset else ps)
             (eraseEffSet eff ē)
             (eraseEffTy eff τ₂)

-- ─── TySub reflexivity ───────────────────────────────────────────────────────

theorem TySub.refl {Θ : PCtx} : ∀ (τ : Ty), pnTy τ ⊆ Θ → TyEffNodup τ → TySub Θ τ τ := by
  intro τ hPn hNodup
  induction τ with
  | boolAt p =>
    simp only [pnTy, Finset.singleton_subset_iff] at hPn
    exact TySub.boolAt p hPn
  | arrow τ₁ ps ē τ₂ ih1 ih2 =>
    have hPn' := hPn
    simp only [pnTy, Finset.union_subset_iff] at hPn
    obtain ⟨⟨⟨hPs, hT1⟩, hT2⟩, hE⟩ := hPn
    simp [TyEffNodup] at hNodup
    exact TySub.arrow τ₁ τ₂ τ₁ τ₂ ps ps ē ē (ih1 hT1 hNodup.2.1) (ih2 hT2 hNodup.2.2)
      (Finset.Subset.refl _) hPn' ⟨hE, EffSet.subset_refl _, hNodup.1⟩ (Finset.Subset.refl _)

-- ─── TySub transitivity ───────────────────────────────────────────────────────

def Ty.depth : Ty → Nat
  | .boolAt _ => 0
  | .arrow τ₁ _ _ τ₂ => 1 + τ₁.depth + τ₂.depth

theorem TySub.trans {Θ : PCtx} : ∀ (t₁ t₂ t₃ : Ty), TySub Θ t₁ t₂ → TySub Θ t₂ t₃ → TySub Θ t₁ t₃ := by
  suffices h : ∀ n (t₁ t₂ t₃ : Ty), t₁.depth + t₂.depth + t₃.depth ≤ n →
      TySub Θ t₁ t₂ → TySub Θ t₂ t₃ → TySub Θ t₁ t₃ from
    fun t₁ t₂ t₃ h12 h23 => h _ t₁ t₂ t₃ (Nat.le_refl _) h12 h23
  intro n
  induction n with
  | zero =>
    intro t₁ t₂ t₃ hd h12 _
    cases h12 with
    | boolAt => assumption
    | arrow => simp [Ty.depth] at hd
  | succ n ih =>
    intro t₁ t₂ t₃ hd h12 h23
    cases h12 with
    | boolAt => exact h23
    | arrow t1 τ₁' t2 τ₂' ps12 ps12' e12 e12' hd12 ho12 hps12 hTheta12 he12 hpt12 =>
      cases h23 with
      | arrow _ _ t3 τ₃' _ ps3 _ e3 hd23 ho23 hps23 hTheta23 he23 hpt23 =>
        have hd1 : t3.depth + t2.depth + t1.depth ≤ n := by simp [Ty.depth] at hd; omega
        have hd2 : τ₁'.depth + τ₂'.depth + τ₃'.depth ≤ n := by simp [Ty.depth] at hd; omega
        exact .arrow t1 τ₁' t3 τ₃' ps12 ps3 e12 e3
          (ih t3 t2 t1 hd1 hd23 hd12)
          (ih τ₁' τ₂' τ₃' hd2 ho12 ho23)
          (Finset.Subset.trans hps12 hps23)
          hTheta23
          ⟨he23.1, EffSet.subset_trans he12.2.1 he23.2.1, he23.2.2⟩
          (hpt23.trans hpt12)

-- ─── pnEffSet membership ─────────────────────────────────────────────────────

-- (public: also used by `Projection/Completeness/Normal.lean`)
lemma pnEffSet_mem_iff' (ē : EffSet) (p : PName) :
    p ∈ pnEffSet ē ↔ ∃ e ∈ ē, p ∈ pnEff e := Finset.mem_biUnion

-- ─── TySub: extract right-side process-name bound ────────────────────────────

theorem TySub.pnTy_right_subset {Θ : PCtx} {τ₁ τ₂ : Ty} (h : TySub Θ τ₁ τ₂) : pnTy τ₂ ⊆ Θ := by
  cases h with
  | boolAt p hp => simp only [pnTy, Finset.singleton_subset_iff]; exact hp
  | arrow _ _ _ _ _ _ _ _ _ _ _ hTheta _ _ => exact hTheta

-- Subtyping preserves the participants of a type.
theorem TySub.pnTy_eq {Θ : PCtx} {τ₁ τ₂ : Ty} (h : TySub Θ τ₁ τ₂) : pnTy τ₁ = pnTy τ₂ := by
  cases h with
  | boolAt => rfl
  | arrow _ _ _ _ _ _ _ _ _ _ hpn _ _ hpt => exact Finset.Subset.antisymm hpn hpt

theorem EffSet.Sub.pnEffSet_right {Θ : PCtx} {ē1 ē2 : EffSet} (h : EffSet.Sub Θ ē1 ē2) :
    pnEffSet ē2 ⊆ Θ := h.1

theorem EffSet.Sub.mono {Θ Θ' : PCtx} (hSub : Θ ⊆ Θ') {ē1 ē2 : EffSet}
    (h : EffSet.Sub Θ ē1 ē2) : EffSet.Sub Θ' ē1 ē2 :=
  ⟨Finset.Subset.trans h.1 hSub, h.2⟩

theorem TySub.mono {Θ Θ' : PCtx} (hSub : Θ ⊆ Θ') {τ₁ τ₂ : Ty}
    (h : TySub Θ τ₁ τ₂) : TySub Θ' τ₁ τ₂ := by
  induction h with
  | boolAt p hp => exact TySub.boolAt p (hSub hp)
  | arrow τ₁ τ₁' τ₂ τ₂' ps ps' e1 e2 _ _ hpn hTheta he hpt ih1 ih2 =>
    exact TySub.arrow τ₁ τ₁' τ₂ τ₂' ps ps' e1 e2 ih1 ih2 hpn
      (Finset.Subset.trans hTheta hSub) (EffSet.Sub.mono hSub he) hpt

-- Given TySub Θ τ₁ τ₂, we can retract the context to pnTy τ₂ (the minimal context for τ₂).
theorem TySub.self_ctx {Θ : PCtx} {τ₁ τ₂ : Ty} (h : TySub Θ τ₁ τ₂) :
    TySub (pnTy τ₂) τ₁ τ₂ := by
  induction h with
  | boolAt p _ => exact TySub.boolAt p (by simp [pnTy])
  | arrow τ₁ τ₁' τ₂ τ₂' ps ps' e1 e2 _ _ hpn _ he hpt ih_d ih_o =>
    apply TySub.arrow
    · -- need TySub (pnTy (.arrow τ₂ ps' e2 τ₂')) τ₂ τ₁; have ih_d : TySub (pnTy τ₁) τ₂ τ₁
      -- pnTy τ₁ ⊆ pnTy (.arrow τ₁ ps e1 τ₁') ⊆ pnTy (.arrow τ₂ ps' e2 τ₂')
      apply TySub.mono _ ih_d
      exact Finset.Subset.trans
        (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
          Finset.subset_union_left)
        hpn
    · -- need TySub (pnTy (.arrow τ₂ ps' e2 τ₂')) τ₁' τ₂'; have ih_o : TySub (pnTy τ₂') τ₁' τ₂'
      -- pnTy τ₂' ⊆ pnTy (.arrow τ₂ ps' e2 τ₂')
      apply TySub.mono _ ih_o
      simp only [pnTy]
      exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    · exact hpn
    · exact Finset.Subset.refl _
    · exact ⟨Finset.subset_union_right, he.2⟩
    · exact hpt

end Choreff.Choreo
