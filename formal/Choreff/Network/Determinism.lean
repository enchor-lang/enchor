import Choreff.Prophecy.Soundness.RootStrip

/-!
# Every network process has at most one action

`ProcStep.det`: two steps of the same process are the *same action* (`SameAct`:
equal labels, except that the value received by a `recv` and the label accepted
by an `offer` are chosen by the partner), and equal labels give equal results —
for an `offer`, provided its labels are distinct (`OfferNodup`).

This is what makes the network step relation confluent (`Diamond.lean`).
-/

namespace Choreff.Network

open Network (Exp)
open Prophecy (IsVal OfferNodup)

variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef}

/-- Two labels denote the same action of a process: equal, except for the value a
`recv` receives and the label an `offer` accepts (both chosen by the partner). -/
def SameAct : Network.Action → Network.Action → Prop
  | .ε,       .ε        => True
  | .send p c,    .send p' c'   => p = p' ∧ c = c'
  | .recv p _,    .recv p' _    => p = p'
  | .select p l,  .select p' l' => p = p' ∧ l = l'
  | .offer p _,   .offer p' _   => p = p'
  | _,             _              => False

theorem branch_unique {brs : List (BrLabel × Exp)} (hnd : (brs.map Prod.fst).Nodup)
    {l : BrLabel} {b₁ b₂ : Exp} (h₁ : (l, b₁) ∈ brs) (h₂ : (l, b₂) ∈ brs) : b₁ = b₂ := by
  induction brs with
  | nil => cases h₁
  | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h₁ with e₁ | h₁ <;> rcases List.mem_cons.mp h₂ with e₂ | h₂
      · have := e₁.trans e₂.symm; simp only [Prod.mk.injEq] at this; exact this.2
      · have hx : x.1 = l := by rw [← e₁]
        exact (hnd.1 (by rw [hx]; exact List.mem_map.mpr ⟨_, h₂, rfl⟩)).elim
      · have hx : x.1 = l := by rw [← e₂]
        exact (hnd.1 (by rw [hx]; exact List.mem_map.mpr ⟨_, h₁, rfl⟩)).elim
      · exact ih hnd.2 h₁ h₂

/-- Determinism at a root redex. -/
theorem root_det (hWFF : Network.WFEffSigs 𝔽) (hWFD : Network.WFProcDefs 𝔽 𝔻)
    {R R' X : Exp} {a₁ a₂ : Network.Action}
    (hRed : Network.ProcRed 𝔽 𝔻 R a₁ R') (hStep : Network.ProcStep 𝔽 𝔻 R a₂ X)
    (hN : OfferNodup R) : SameAct a₁ a₂ ∧ (a₁ = a₂ → X = R') := by
  have silent : a₁ = .ε → SameAct a₁ a₂ ∧ (a₁ = a₂ → X = R') := by
    intro h; subst h
    obtain ⟨rfl, rfl⟩ := Prophecy.ProcStep.root_silent_det hWFF hWFD hRed hStep
    exact ⟨trivial, fun _ => rfl⟩
  cases hRed with
  | send p c =>
      have h := Prophecy.ProcStep.app_val_val hStep
      cases h; exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩
  | recv p c =>
      have h := Prophecy.ProcStep.app_val_val hStep
      cases h; exact ⟨rfl, fun h => by cases h; rfl⟩
  | choice p l body =>
      have h := Prophecy.ProcStep.select_red hStep
      cases h; exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩
  | offer p l brs body hmem =>
      have h := Prophecy.ProcStep.offer_red hStep
      cases h with
      | offer _ l' _ body' hmem' =>
          refine ⟨rfl, fun hl => ?_⟩
          cases hl
          exact branch_unique (hN.1 [] p brs rfl) hmem' hmem
  | fixOffer t p l brs body hmem =>
      have h := Prophecy.ProcStep.fix_red hStep
      cases h with
      | fixOffer _ _ l' _ body' hmem' =>
          refine ⟨rfl, fun hl => ?_⟩
          cases hl
          rw [branch_unique (hN.2 [] t p brs rfl) hmem' hmem]
  | pApp => exact silent rfl
  | pIfTrue => exact silent rfl
  | pIfFalse => exact silent rfl
  | pBot => exact silent rfl
  | pDef => exact silent rfl
  | pHandle => exact silent rfl
  | pReturn => exact silent rfl

theorem det_aux (hWFF : Network.WFEffSigs 𝔽) (hWFD : Network.WFProcDefs 𝔽 𝔻) :
    ∀ (ℰ : Network.EvalCtx) {R R' : Exp} {a₁ : Network.Action},
      Network.ProcRed 𝔽 𝔻 R a₁ R' →
      ∀ {a₂ : Network.Action} {X : Exp}, Network.ProcStep 𝔽 𝔻 (ℰ.fill R) a₂ X →
        OfferNodup (ℰ.fill R) → SameAct a₁ a₂ ∧ (a₁ = a₂ → X = ℰ.fill R') := by
  intro ℰ
  induction ℰ using List.reverseRecOn with
  | nil =>
      intro R R' a₁ hRed a₂ X hStep hN
      simp only [Network.EvalCtx.fill_nil] at hStep hN ⊢
      exact root_det hWFF hWFD hRed hStep hN
  | append_singleton rest ℱ ih =>
      intro R R' a₁ hRed a₂ X hStep hN
      rw [Network.EvalCtx.fill_snoc] at hStep hN ⊢
      have hNV : ¬ IsVal (Network.EvalCtx.fill rest R) :=
        Prophecy.EvalCtx.fill_not_isVal (Prophecy.ProcRed.not_isVal hRed)
      rcases Prophecy.ProcStep.frame_decomp hStep hNV with ⟨X₁, rfl, hX₁⟩ | hRoot
      · obtain ⟨hs, he⟩ := ih hRed hX₁ (OfferNodup.frame_inv ℱ hN)
        exact ⟨hs, fun h => by rw [he h]⟩
      · obtain ⟨hd, ℰ', v, rfl, hX, hNB⟩ := Prophecy.ProcRed.frame_root hRoot hNV
        have hs : Network.ProcStep 𝔽 𝔻 (Network.EvalCtx.fill rest R) a₁
            (Network.EvalCtx.fill rest R') := .step R R' rest a₁ hRed
        rw [hX] at hs
        exact absurd hs (Prophecy.ProcStep.raise_stuck ℰ' hNB)

/-- **A process has at most one action.** -/
theorem ProcStep.det (hWFF : Network.WFEffSigs 𝔽) (hWFD : Network.WFProcDefs 𝔽 𝔻)
    {P P₁ P₂ : Exp} {a₁ a₂ : Network.Action}
    (h₁ : Network.ProcStep 𝔽 𝔻 P a₁ P₁) (h₂ : Network.ProcStep 𝔽 𝔻 P a₂ P₂)
    (hN : OfferNodup P) : SameAct a₁ a₂ ∧ (a₁ = a₂ → P₂ = P₁) := by
  cases h₁ with
  | step R R' ℰ _ hRed => exact det_aux hWFF hWFD ℰ hRed h₂ hN

end Choreff.Network
