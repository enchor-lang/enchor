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

open Network (Proc)
open Prophecy (IsVal OfferNodup)

variable {FSig : List Network.EffSig} {D : List Network.ProcDef}

/-- Two labels denote the same action of a process: equal, except for the value a
`recv` receives and the label an `offer` accepts (both chosen by the partner). -/
def SameAct : Network.PLabel → Network.PLabel → Prop
  | .silent,       .silent        => True
  | .sendL p c,    .sendL p' c'   => p = p' ∧ c = c'
  | .recvL p _,    .recvL p' _    => p = p'
  | .selectL p l,  .selectL p' l' => p = p' ∧ l = l'
  | .offerL p _,   .offerL p' _   => p = p'
  | _,             _              => False

theorem branch_unique {brs : List (BrLabel × Proc)} (hnd : (brs.map Prod.fst).Nodup)
    {l : BrLabel} {b₁ b₂ : Proc} (h₁ : (l, b₁) ∈ brs) (h₂ : (l, b₂) ∈ brs) : b₁ = b₂ := by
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
theorem root_det (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {R R' X : Proc} {l₁ l₂ : Network.PLabel}
    (hRed : Network.ProcRed FSig D R l₁ R') (hStep : Network.ProcStep FSig D R l₂ X)
    (hN : OfferNodup R) : SameAct l₁ l₂ ∧ (l₁ = l₂ → X = R') := by
  have silent : l₁ = .silent → SameAct l₁ l₂ ∧ (l₁ = l₂ → X = R') := by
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
  | muOffer t p l brs body hmem =>
      have h := Prophecy.ProcStep.mu_red hStep
      cases h with
      | muOffer _ _ l' _ body' hmem' =>
          refine ⟨rfl, fun hl => ?_⟩
          cases hl
          rw [branch_unique (hN.2 [] t p brs rfl) hmem' hmem]
  | muBot => exact silent rfl
  | pApp => exact silent rfl
  | pIfTrue => exact silent rfl
  | pIfFalse => exact silent rfl
  | pBot => exact silent rfl
  | pFix => exact silent rfl
  | pDef => exact silent rfl
  | pHandle => exact silent rfl
  | pReturn => exact silent rfl

theorem det_aux (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D) :
    ∀ (ctx : Network.EvalCtx) {R R' : Proc} {l₁ : Network.PLabel},
      Network.ProcRed FSig D R l₁ R' →
      ∀ {l₂ : Network.PLabel} {X : Proc}, Network.ProcStep FSig D (ctx.fill R) l₂ X →
        OfferNodup (ctx.fill R) → SameAct l₁ l₂ ∧ (l₁ = l₂ → X = ctx.fill R') := by
  intro ctx
  induction ctx using List.reverseRecOn with
  | nil =>
      intro R R' l₁ hRed l₂ X hStep hN
      simp only [Network.EvalCtx.fill_nil] at hStep hN ⊢
      exact root_det hWFF hWFD hRed hStep hN
  | append_singleton rest f ih =>
      intro R R' l₁ hRed l₂ X hStep hN
      rw [Network.EvalCtx.fill_snoc] at hStep hN ⊢
      have hNV : ¬ IsVal (Network.EvalCtx.fill rest R) :=
        Prophecy.EvalCtx.fill_not_isVal (Prophecy.ProcRed.not_isVal hRed)
      rcases Prophecy.ProcStep.frame_decomp hStep hNV with ⟨X₁, rfl, hX₁⟩ | hRoot
      · obtain ⟨hs, he⟩ := ih hRed hX₁ (OfferNodup.frame_inv f hN)
        exact ⟨hs, fun h => by rw [he h]⟩
      · obtain ⟨hd, ctx', v, rfl, hX, hNB⟩ := Prophecy.ProcRed.frame_root hRoot hNV
        have hs : Network.ProcStep FSig D (Network.EvalCtx.fill rest R) l₁
            (Network.EvalCtx.fill rest R') := .step R R' rest l₁ hRed
        rw [hX] at hs
        exact absurd hs (Prophecy.ProcStep.raise_stuck ctx' hNB)

/-- **A process has at most one action.** -/
theorem ProcStep.det (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {P P₁ P₂ : Proc} {l₁ l₂ : Network.PLabel}
    (h₁ : Network.ProcStep FSig D P l₁ P₁) (h₂ : Network.ProcStep FSig D P l₂ P₂)
    (hN : OfferNodup P) : SameAct l₁ l₂ ∧ (l₁ = l₂ → P₂ = P₁) := by
  cases h₁ with
  | step R R' ctx _ hRed => exact det_aux hWFF hWFD ctx hRed h₂ hN

end Choreff.Network
