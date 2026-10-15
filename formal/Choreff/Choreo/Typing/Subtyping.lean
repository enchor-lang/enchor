import Choreff.Choreo.Typing

/-!
# Subtyping

`TySub` is a preorder (`TySub.refl`, `TySub.trans`), monotone in the process context; effect erasure on types (`eraseEffSet`, `eraseEffTy`).
-/

-- Properties of Choreography (Section 5.1)
--
-- Evaluation context typing judgment:
--   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
--
-- Convention: EvalCtx list head = OUTERMOST frame/ctx.
-- Lemmas that connect to EvalCtx.fill use ctx.reverse.fill.
--
-- Parameters:
--   Θ, Γ  — outer process/term context (whole expression)
--   Θ'    — inner process context (hole)
--   τ₁    — hole type
--   τ₂    — result type

namespace Choreff.Choreo

-- ─── Effect erasure ──────────────────────────────────────────────────────────

def eraseEffSet (eff : Effect) (ē : List Effect) : List Effect :=
  ē.filter (· ≠ eff)

-- erase_{F(p̄)}(T): remove effect F(p̄) from all effect sets in T.
-- When F(p̄) ∈ ē for an arrow type, we compensate the pnTy loss by migrating
-- eff.params into the ps field, so that pnTy (eraseEffTy eff τ) = pnTy τ always.
def eraseEffTy (eff : Effect) : Ty → Ty
  | .baseat α p       => .baseat α p
  | .arrow t1 ps ē t2 =>
      .arrow (eraseEffTy eff t1)
             (if eff ∈ ē then ps ++ eff.params else ps)
             (eraseEffSet eff ē)
             (eraseEffTy eff t2)

-- ─── TySub reflexivity ───────────────────────────────────────────────────────

theorem TySub.refl {Θ : PCtx} : ∀ (t : Ty), pnTy t ⊆ Θ → TyEffNodup t → TySub Θ t t := by
  intro t hPn hNodup
  induction t with
  | baseat α p =>
    simp only [pnTy, Finset.singleton_subset_iff] at hPn
    exact TySub.baseat α p hPn
  | arrow t1 ps ē t2 ih1 ih2 =>
    have hPn' := hPn
    simp only [pnTy, Finset.union_subset_iff] at hPn
    obtain ⟨⟨⟨hPs, hT1⟩, hT2⟩, hE⟩ := hPn
    simp [TyEffNodup] at hNodup
    exact TySub.arrow t1 t2 t1 t2 ps ps ē ē (ih1 hT1 hNodup.2.1) (ih2 hT2 hNodup.2.2)
      (Finset.Subset.refl _) hPn' ⟨hE, List.Subset.refl _, hNodup.1⟩ (Finset.Subset.refl _)

-- ─── TySub transitivity ───────────────────────────────────────────────────────

def Ty.depth : Ty → Nat
  | .baseat _ _ => 0
  | .arrow t1 _ _ t2 => 1 + t1.depth + t2.depth

theorem TySub.trans {Θ : PCtx} : ∀ (t₁ t₂ t₃ : Ty), TySub Θ t₁ t₂ → TySub Θ t₂ t₃ → TySub Θ t₁ t₃ := by
  suffices h : ∀ n (t₁ t₂ t₃ : Ty), t₁.depth + t₂.depth + t₃.depth ≤ n →
      TySub Θ t₁ t₂ → TySub Θ t₂ t₃ → TySub Θ t₁ t₃ from
    fun t₁ t₂ t₃ h12 h23 => h _ t₁ t₂ t₃ (Nat.le_refl _) h12 h23
  intro n
  induction n with
  | zero =>
    intro t₁ t₂ t₃ hd h12 _
    cases h12 with
    | baseat => assumption
    | arrow => simp [Ty.depth] at hd
  | succ n ih =>
    intro t₁ t₂ t₃ hd h12 h23
    cases h12 with
    | baseat => exact h23
    | arrow t1 t1' t2 t2' ps12 ps12' e12 e12' hd12 ho12 hps12 hTheta12 he12 hpt12 =>
      cases h23 with
      | arrow _ _ t3 t3' _ ps3 _ e3 hd23 ho23 hps23 hTheta23 he23 hpt23 =>
        have hd1 : t3.depth + t2.depth + t1.depth ≤ n := by simp [Ty.depth] at hd; omega
        have hd2 : t1'.depth + t2'.depth + t3'.depth ≤ n := by simp [Ty.depth] at hd; omega
        exact .arrow t1 t1' t3 t3' ps12 ps3 e12 e3
          (ih t3 t2 t1 hd1 hd23 hd12)
          (ih t1' t2' t3' hd2 ho12 ho23)
          (Finset.Subset.trans hps12 hps23)
          hTheta23
          ⟨he23.1, List.Subset.trans he12.2.1 he23.2.1, he23.2.2⟩
          (hpt23.trans hpt12)

-- ─── pnEffSet membership ─────────────────────────────────────────────────────

private lemma foldl_union_mem' {α β : Type*} [DecidableEq α]
    (init : Finset α) (l : List β) (f : β → Finset α) (p : α) :
    p ∈ l.foldl (fun acc e => acc ∪ f e) init ↔ p ∈ init ∨ ∃ e ∈ l, p ∈ f e := by
  induction l generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨e', he', hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl rfl, h⟩
      · exact Or.inr ⟨e', Or.inr he', hp⟩
    · rintro (h | ⟨e', (rfl | he'), hp⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨e', he', hp⟩

-- (public: also used by `Projection/Completeness/Normal.lean`)
lemma pnEffSet_mem_iff' (ē : List Effect) (p : PName) :
    p ∈ pnEffSet ē ↔ ∃ e ∈ ē, p ∈ pnEff e := by
  unfold pnEffSet; rw [foldl_union_mem']; simp

-- ─── TySub: extract right-side process-name bound ────────────────────────────

theorem TySub.pnTy_right_subset {Θ : PCtx} {t1 t2 : Ty} (h : TySub Θ t1 t2) : pnTy t2 ⊆ Θ := by
  cases h with
  | baseat α p hp => simp only [pnTy, Finset.singleton_subset_iff]; exact hp
  | arrow _ _ _ _ _ _ _ _ _ _ _ hTheta _ _ => exact hTheta

-- pn-tight: subtyping preserves the participants of a type.
theorem TySub.pnTy_eq {Θ : PCtx} {t1 t2 : Ty} (h : TySub Θ t1 t2) : pnTy t1 = pnTy t2 := by
  cases h with
  | baseat => rfl
  | arrow _ _ _ _ _ _ _ _ _ _ hpn _ _ hpt => exact Finset.Subset.antisymm hpn hpt

theorem EffSet.Sub.pnEffSet_right {Θ : PCtx} {ē1 ē2 : List Effect} (h : EffSet.Sub Θ ē1 ē2) :
    pnEffSet ē2 ⊆ Θ := h.1

theorem EffSet.Sub.mono {Θ Θ' : PCtx} (hSub : Θ ⊆ Θ') {ē1 ē2 : List Effect}
    (h : EffSet.Sub Θ ē1 ē2) : EffSet.Sub Θ' ē1 ē2 :=
  ⟨Finset.Subset.trans h.1 hSub, h.2⟩

theorem TySub.mono {Θ Θ' : PCtx} (hSub : Θ ⊆ Θ') {t1 t2 : Ty}
    (h : TySub Θ t1 t2) : TySub Θ' t1 t2 := by
  induction h with
  | baseat α p hp => exact TySub.baseat α p (hSub hp)
  | arrow t1 t1' t2 t2' ps ps' e1 e2 _ _ hpn hTheta he hpt ih1 ih2 =>
    exact TySub.arrow t1 t1' t2 t2' ps ps' e1 e2 ih1 ih2 hpn
      (Finset.Subset.trans hTheta hSub) (EffSet.Sub.mono hSub he) hpt

-- Given TySub Θ t1 t2, we can retract the context to pnTy t2 (the minimal context for t2).
theorem TySub.self_ctx {Θ : PCtx} {t1 t2 : Ty} (h : TySub Θ t1 t2) :
    TySub (pnTy t2) t1 t2 := by
  induction h with
  | baseat α p _ => exact TySub.baseat α p (by simp [pnTy])
  | arrow t1 t1' t2 t2' ps ps' e1 e2 _ _ hpn _ he hpt ih_d ih_o =>
    apply TySub.arrow
    · -- need TySub (pnTy (.arrow t2 ps' e2 t2')) t2 t1; have ih_d : TySub (pnTy t1) t2 t1
      -- pnTy t1 ⊆ pnTy (.arrow t1 ps e1 t1') ⊆ pnTy (.arrow t2 ps' e2 t2')
      apply TySub.mono _ ih_d
      exact Finset.Subset.trans
        (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
          Finset.subset_union_left)
        hpn
    · -- need TySub (pnTy (.arrow t2 ps' e2 t2')) t1' t2'; have ih_o : TySub (pnTy t2') t1' t2'
      -- pnTy t2' ⊆ pnTy (.arrow t2 ps' e2 t2')
      apply TySub.mono _ ih_o
      simp only [pnTy]
      exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    · exact hpn
    · exact Finset.Subset.refl _
    · exact ⟨Finset.subset_union_right, he.2⟩
    · exact hpt

end Choreff.Choreo
