import EnChor.Prophecy.Soundness.RaiseFwd
import EnChor.Prophecy.Soundness.RootStrip

/-!
# Prophecy soundness, for any network

`ParRed.strip` (the strip lemma), `proc_soundness` (one process) and `net_soundness`
(a network related pointwise to any target, with explicit premises).  The paper's form, for
`𝒩 ⇝* ⟦M⟧`, is `Prophecy.soundness` (`Prophecy/Soundness.lean`).
-/

namespace EnChor
open Network (Exp Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : Network.PCtx}

/-- One root rule, as a prophecy step at the empty network context. -/
theorem ProphecyProcRed.root {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    (hP : TypedN 𝔽 𝔻 Θ Γ P τ ē) (h : ProphecyRed 𝔽 𝔻 Θ Γ ē P P') :
    ProphecyProcRed 𝔽 𝔻 Θ Γ τ ē P P' :=
  .step P P' .hole τ ē (.hole _ _ _) (by simpa [Network.Context.tyCtx] using hP)
    (by simpa [Network.Context.tyCtx] using h)

-- ═══ The strip lemma ════════════════════════════════════════════════════════

/-- What pushing a (parallel) prophecy step `P ⇛ P₂` past a real step `P →a P₁`
leaves: the real step was absorbed (`a = τ`, and `P₁ ⇝* P₂`), or it is replayed
from `P₂` with the prophecy residue on the result side, or the prophecy step
pruned the offered label. -/
def StripConcl (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef) (Θ : Network.PCtx)
    (τ : Ty) (ē : EffSet) (a : Network.Action) (P₁ P₂ : Exp) : Prop :=
  (a = .ε ∧ ProphecyProcRedStar 𝔽 𝔻 Θ [] τ ē P₁ P₂) ∨
  (∃ P₃, Network.ProcStep 𝔽 𝔻 P₂ a P₃ ∧ ProphecyProcRedStar 𝔽 𝔻 Θ [] τ ē P₁ P₃) ∨
  OfferFail a P₂

theorem StripConcl.lift {τ₁ τ : Ty} {ē₁ ē : EffSet} {a : Network.Action} {A₁ A₂ : Exp}
    (ℱ₁ ℱ₂ : Network.Frame) (h : StripConcl 𝔽 𝔻 Θ τ₁ ē₁ a A₁ A₂)
    (hLift : ∀ X, ProphecyProcRedStar 𝔽 𝔻 Θ [] τ₁ ē₁ A₁ X →
      ProphecyProcRedStar 𝔽 𝔻 Θ [] τ ē (ℱ₁.fill A₁) (ℱ₂.fill X)) :
    StripConcl 𝔽 𝔻 Θ τ ē a (ℱ₁.fill A₁) (ℱ₂.fill A₂) := by
  rcases h with ⟨ha, hS⟩ | ⟨A₃, hStep, hS⟩ | hF
  · exact Or.inl ⟨ha, hLift _ hS⟩
  · exact Or.inr (Or.inl ⟨ℱ₂.fill A₃, Network.ProcStep.under_frame ℱ₂ hStep, hLift _ hS⟩)
  · exact Or.inr (Or.inr (hF.frame ℱ₂))

theorem StripConcl.sub (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ₁ τ₂ : Ty} {ē₁ ē₂ : EffSet} {a : Network.Action} {A₁ A₂ : Exp}
    (h : StripConcl 𝔽 𝔻 Θ τ₁ ē₁ a A₁ A₂)
    (hT : Network.TySub Θ τ₁ τ₂) (hE : Network.EffSet.Sub Θ ē₁ ē₂) :
    StripConcl 𝔽 𝔻 Θ τ₂ ē₂ a A₁ A₂ := by
  rcases h with ⟨ha, hS⟩ | ⟨A₃, hStep, hS⟩ | hF
  · exact Or.inl ⟨ha, hS.sub hWFF hWFD hT hE⟩
  · exact Or.inr (Or.inl ⟨A₃, hStep, hS.sub hWFF hWFD hT hE⟩)
  · exact Or.inr (Or.inr hF)

theorem StripConcl.prepend {τ : Ty} {ē : EffSet} {a : Network.Action} {X A₁ A₂ : Exp}
    (h : StripConcl 𝔽 𝔻 Θ τ ē a A₁ A₂) (hX : ProphecyProcRedStar 𝔽 𝔻 Θ [] τ ē X A₁) :
    StripConcl 𝔽 𝔻 Θ τ ē a X A₂ := by
  rcases h with ⟨ha, hS⟩ | ⟨A₃, hStep, hS⟩ | hF
  · exact Or.inl ⟨ha, hX.trans hS⟩
  · exact Or.inr (Or.inl ⟨A₃, hStep, hX.trans hS⟩)
  · exact Or.inr (Or.inr hF)

/-- A step that fires an offer has one in evaluation position. -/
theorem ProcStep.offer_shape {P P₁ : Exp} {q : PName} {l : BrLabel}
    (h : Network.ProcStep 𝔽 𝔻 P (.offer q l) P₁) :
    (∃ ℰ brs, P = Network.EvalCtx.fill ℰ (.offer q brs)) ∨
      ∃ ℰ t brs, P = Network.EvalCtx.fill ℰ (.fix t q brs) := by
  cases h with
  | step R R' ℰ _ hRed =>
      cases hRed with
      | offer _ _ brs _ _ => exact Or.inl ⟨ℰ, brs, rfl⟩
      | fixOffer t _ _ brs _ _ => exact Or.inr ⟨ℰ, t, brs, rfl⟩

theorem OfferNodup.root {Γ : Network.TyCtx} {ē : EffSet} {P P' : Exp}
    {ℰ : Network.EvalCtx} {q : PName} {brs : List (BrLabel × Exp)}
    (hN : OfferNodup P) (hP : P = Network.EvalCtx.fill ℰ (.offer q brs))
    (h : ProphecyRed 𝔽 𝔻 Θ Γ ē P P') : OfferNodup P' := by
  obtain ⟨ℰ', brs', rfl, hs⟩ := h.offer_track ℰ q brs hP
  exact OfferNodup.of_offer (hs.nodup (hN.1 ℰ q brs hP))

/-- **The strip lemma**, for a parallel step.  A prophecy
step `P ⇛ P₂` and a real step `P →a P₁` of a closed process can be completed to
a square: `P₂ →a? P₃` with `P₁ ⇝* P₃` — or the prophecy step pruned the label an
offer fires (`OfferFail`), which only the network level can rule out.

`hP₁` is the repair for `recv` (the received constant need not fit); `hNodup`
the repair for repeated labels.  Stated at `Γ = []` because the root rules need
closedness (`⊥ v` steps only when `v` is literally `⊥`); every recursive call is
at an evaluation position, which never binds. -/
theorem ParRed.strip (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P₂ : Exp}
    (hΓ : Γ = []) (h : ParRed 𝔽 𝔻 Θ Γ τ ē P P₂) :
    ∀ {a : Network.Action} {P₁ : Exp}, Network.ProcStep 𝔽 𝔻 P a P₁ →
      TypedN 𝔽 𝔻 Θ [] P₁ τ ē →
      (∀ q l, a = .offer q l → OfferNodup P) →
      StripConcl 𝔽 𝔻 Θ τ ē a P₁ P₂ := by
  induction h with
  | bot | var | const | send | recv | abs =>
      intro a P₁ hStep _ _
      exact absurd hStep (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
  | call =>
      subst hΓ
      intro a P₁ hStep _ _
      exact Or.inr (Or.inl ⟨P₁, hStep, .refl⟩)
  | fix Γ' τk t' ē' q brs brs' hk hPn hq hNe hLbl hBrs _ =>
      -- the same branch fires on both sides; the unrolled continuations are related by
      -- the `fix`'s own parallel step
      subst hΓ
      intro a P₁ hStep _ _
      have hRed := ProcStep.fix_red hStep
      cases hRed with
      | fixOffer _ _ l _ b hmem =>
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
          have hL := hLbl i
          rw [hi] at hL
          cases hb' : brs'[i]? with
          | none => rw [hb'] at hL; simp at hL
          | some b' =>
              rw [hb'] at hL
              have hb1 : b'.1 = l := by simpa using hL.symm
              have hbi : brs'[i]? = some (l, b'.2) := by rw [hb', ← hb1]
              refine Or.inr (Or.inl ⟨_, .step _ _ [] _
                (.fixOffer τk q l brs' b'.2 (List.mem_of_getElem? hbi)), ?_⟩)
              exact (ParRed.fix_unfold hWFD (.fix [] τk t' ē' q brs brs' hk hPn hq hNe hLbl hBrs)
                hk hPn (hBrs i l b b'.2 hi hbi)).toStar hWFF hWFD
  | sub Γ' A A' τ₁ τ₂ ē₁ ē₂ hPar hT hE ih =>
      subst hΓ
      intro a P₁ hStep hP₁ hNd
      rcases step_result_typed hWFF hWFD (hPar.typed_left) hStep hP₁ with
        hOk | ⟨q, c, rfl, rfl⟩
      · exact (ih rfl hStep hOk hNd).sub hWFF hWFD hT hE
      · rw [hPar.recv_redex_target]
        exact Or.inr (Or.inl ⟨_, hStep, .refl⟩)
  | step Γ' τ' ē' A A₁ A' hA hRed hRest ih =>
      subst hΓ
      intro a P₁ hStep hP₁ hNd
      rcases root_strip hWFF hWFD hA hRed hStep hP₁ hNd with
        ⟨rfl, rfl⟩ | ⟨P₁', hStep', hcase⟩ | hFail
      · exact Or.inl ⟨rfl, hRest.toStar hWFF hWFD⟩
      · have hP₁' : TypedN 𝔽 𝔻 Θ [] P₁' τ' ē' := by
          rcases hcase with rfl | hR'
          · exact hP₁
          · exact prophecyRed_preservation hWFF hWFD hP₁ hR'
        have hNd' : ∀ q l, a = .offer q l → OfferNodup A₁ := by
          intro q l ha
          subst ha
          rcases ProcStep.offer_shape hStep with ⟨ℰ, brs, hAeq⟩ | ⟨ℰ, t, brs, hAeq⟩
          · exact OfferNodup.root (hNd q l rfl) hAeq hRed
          · exact (hNd q l rfl).of_track hAeq (ProphecyRed.fix_track hRed ℰ t q brs hAeq)
        have hIH := ih rfl hStep' hP₁' hNd'
        rcases hcase with rfl | hR'
        · exact hIH
        · exact hIH.prepend (Relation.ReflTransGen.single (ProphecyProcRed.root hP₁ hR'))
      · exact Or.inr (Or.inr (hFail.par hRest))
  | app Γ' P1 P1' P2 P2' t τ' ē' h1 h2 ih1 ih2 =>
      subst hΓ
      intro a P₁ hStep hP₁ hNd
      have hT1 := h1.typed_left
      have hT2 := h2.typed_left
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hV⟩ |
        ⟨hR, hV1, hV2⟩
      · -- the step is in the function
        obtain ⟨σ, hFunR, hσ⟩ := inv_app_fun hWFF hWFD hP₁
        rcases step_result_typed hWFF hWFD hT1 hA₁ hFunR with hOk | ⟨q, c, rfl, rfl⟩
        · exact (ih1 rfl hA₁ hOk (fun q l ha => (hNd q l ha).frame_inv (.appL P2))).lift
            (.appL P2) (.appL P2')
            (fun X hX => star_app hWFF hWFD hX (h2.toStar hWFF hWFD) hOk hT2)
        · rcases hσ with rfl | ⟨_, _, _, rfl⟩ <;>
            exact absurd (TySub.bool_left (inv_const hFunR) rfl) (by simp)
      · -- the step is in the argument, the function being a value
        match P1, hV with
        | .val u, _ =>
          obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
          obtain ⟨t'', hFunR, hArgR⟩ :=
            (Network.TypedN.inv_app 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hP₁).resolve_right
              (fun ⟨_, h, _⟩ => closed_val_bot_not_arrow h hT1)
          rcases step_result_typed hWFF hWFD hT2 hB₁ hArgR with hOk | ⟨q, c, rfl, rfl⟩
          · exact (ih2 rfl hB₁ hOk (fun q l ha => (hNd q l ha).frame_inv (.appR u))).lift
              (.appR u) (.appR u')
              (fun X hX => star_app hWFF hWFD (h1.toStar hWFF hWFD) hX hT1 hOk)
          · -- the argument is the `recv` redex itself: it is left alone, and the
            -- function's step is re-indexed at the domain the constant fixes
            rw [h2.recv_redex_target]
            refine Or.inr (Or.inl ⟨.app (.val u') (.val (.const c)), ?_, ?_⟩)
            · simpa [Network.Frame.fill] using
                Network.ProcStep.under_frame (Network.Frame.appR u') hB₁
            · have hPnē := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hP₁).2
              have hFunNil := Network.TypedN.val_effectFree 𝔽 𝔻 Θ [] u _ _ hFunR
              have hSw := ParRed.val_domain_swap_src hWFF hWFD
                (ParRed.effSet_nil_of_isVal h1 (by simp [IsVal])) hFunNil
              have hPnArr := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hFunNil).1
              have hSw' : ParRed 𝔽 𝔻 Θ [] (.arrow t'' ē' τ') ē' (.val u) (.val u') :=
                .sub _ _ _ _ _ ∅ ē' hSw (Network.TySub.refl Θ _ hPnArr)
                  ⟨EffSet.empty_subset _, hPnē⟩
              exact star_app hWFF hWFD (hSw'.toStar hWFF hWFD) (.refl) hFunR hArgR
      · -- a root contraction
        match P1, hV1, P2, hV2 with
        | .val u, _, .val w, _ =>
          cases hR with
          | pApp ty body w =>
              obtain ⟨body', τb, ēb, rfl, hBody, hSub⟩ := ParRed.val_source_lam h1
              obtain ⟨w', rfl⟩ := ParRed.val_to_val h2
              obtain ⟨_a, _b, _c, hEq, hDom, hCod, hEff⟩ :=
                Network.TySub.inv_arrow_left hSub
              obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
              have hww : ParRed 𝔽 𝔻 Θ [] ty ∅ (.val w) (.val w') :=
                .sub _ _ _ _ _ ∅ ∅ (ParRed.effSet_nil_of_isVal h2 (by simp [IsVal]))
                  hDom ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩
              have hS := ParRed.subst (Γ₁ := []) hWFD (hww.typed_left) hww hBody
              refine Or.inr (Or.inl ⟨Network.substExp 0 w' body',
                .step _ _ [] _ (.pApp ty body' w'), ?_⟩)
              exact (ParRed.sub _ _ _ _ _ _ _ hS hCod hEff).toStar hWFF hWFD
          | pBot =>
              rw [h1.val_source_bot, h2.val_source_bot]
              exact Or.inr (Or.inl ⟨_, .step _ _ [] _ .pBot, .refl⟩)
          | send p c =>
              rw [h1.val_source_rigid (by simp) (by simp), h2.val_source_rigid (by simp) (by simp)]
              exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.send p c), .refl⟩)
          | recv p c =>
              rw [h1.val_source_rigid (by simp) (by simp), h2.val_source_bot]
              exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.recv p c), .refl⟩)
  | appBot Γ' P1 P1' P2 P2' ē' h1 h2 ih1 ih2 =>
      subst hΓ
      intro a P₁ hStep hP₁ hNd
      have hT1 := h1.typed_left
      have hT2 := h2.typed_left
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hV⟩ |
        ⟨hR, hV1, hV2⟩
      · -- the step is in the function
        obtain ⟨σ, hFunR, hσ⟩ := inv_app_fun hWFF hWFD hP₁
        rcases step_result_typed hWFF hWFD hT1 hA₁ hFunR with hOk | ⟨q, c, rfl, rfl⟩
        · exact (ih1 rfl hA₁ hOk (fun q l ha => (hNd q l ha).frame_inv (.appL P2))).lift
            (.appL P2) (.appL P2')
            (fun X hX => star_appBot hWFF hWFD hX (h2.toStar hWFF hWFD) hOk hT2)
        · rcases hσ with rfl | ⟨_, _, _, rfl⟩ <;>
            exact absurd (TySub.bool_left (inv_const hFunR) rfl) (by simp)
      · -- the step is in the argument, the function being `⊥`
        match P1, hV with
        | .val u, _ =>
          obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
          obtain ⟨-, -, hArgR⟩ :=
            (Network.TypedN.inv_app 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hP₁).resolve_left
              (fun ⟨_, h, _⟩ => closed_val_bot_not_arrow hT1 h)
          rcases step_result_typed hWFF hWFD hT2 hB₁ hArgR with hOk | ⟨q, c, rfl, rfl⟩
          · exact (ih2 rfl hB₁ hOk (fun q l ha => (hNd q l ha).frame_inv (.appR u))).lift
              (.appR u) (.appR u')
              (fun X hX => star_appBot hWFF hWFD (h1.toStar hWFF hWFD) hX hT1 hOk)
          · -- a constant has no type `⊥`
            have := Network.val_bot hArgR
            simp at this
      · -- a root contraction: the function is `⊥`, so only (p-bot)
        match P1, hV1, P2, hV2 with
        | .val u, _, .val w, _ =>
          obtain rfl := closed_val_bot hT1
          obtain rfl := closed_val_bot hT2
          cases hR with
          | pBot =>
              rw [h1.val_source_bot, h2.val_source_bot]
              exact Or.inr (Or.inl ⟨_, .step _ _ [] _ .pBot, .refl⟩)
  | ite Γ' Pc Pc' P1 P1' P2 P2' t ē' hc h1 h2 ihc =>
      subst hΓ
      intro a P₁ hStep hP₁ hNd
      rcases ProcStep.ite_decomp hStep with ⟨C₁, rfl, hC⟩ | ⟨hR, hV⟩
      · obtain ⟨hCR, -, -⟩ := Network.TypedN.inv_ite 𝔽 𝔻 Θ [] _ _ _ _ _ hP₁
        exact (ihc rfl hC hCR (fun q l ha => (hNd q l ha).frame_inv (.ite P1 P2))).lift
          (.ite P1 P2) (.ite P1' P2')
          (fun X hX => star_ite hWFF hWFD hX (h1.toStar hWFF hWFD) (h2.toStar hWFF hWFD)
            hCR (h1.typed_left) (h2.typed_left))
      · match Pc, hV with
        | .val u, _ =>
          cases hR with
          | pIfTrue =>
              rw [hc.val_source_rigid (by simp) (by simp)]
              exact Or.inr (Or.inl ⟨P1', .step _ _ [] _ (.pIfTrue _ _), h1.toStar hWFF hWFD⟩)
          | pIfFalse =>
              rw [hc.val_source_rigid (by simp) (by simp)]
              exact Or.inr (Or.inl ⟨P2', .step _ _ [] _ (.pIfFalse _ _), h2.toStar hWFF hWFD⟩)
  | choose Γ' p l A A' t ē' hp hA ih =>
      subst hΓ
      intro a P₁ hStep _ _
      have hR := ProcStep.select_red hStep
      cases hR
      exact Or.inr (Or.inl ⟨A', .step _ _ [] _ (.choice p l A'), hA.toStar hWFF hWFD⟩)
  | offer Γ' p brs brs' t ē' hp hNe hLbl hBrs ih =>
      subst hΓ
      intro a P₁ hStep _ _
      have hR := ProcStep.offer_red hStep
      cases hR with
      | offer _ l _ _ hmem =>
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
          have hL := hLbl i
          rw [hi] at hL
          cases hb : brs'[i]? with
          | none => rw [hb] at hL; simp at hL
          | some b =>
              rw [hb] at hL
              have hb1 : b.1 = l := by simpa using hL.symm
              have hbi : brs'[i]? = some (l, b.2) := by rw [hb, ← hb1]
              exact Or.inr (Or.inl ⟨b.2,
                .step _ _ [] _ (.offer p l brs' b.2 (List.mem_of_getElem? hbi)),
                (hBrs i l P₁ b.2 hi hbi).toStar hWFF hWFD⟩)
  | raise Γ' sig eff A A' ē0 hSig hName hLen hNodup hPs hA ih =>
      subst hΓ
      intro a P₁ hStep hP₁ hNd
      obtain ⟨A₁, rfl, hA₁⟩ := ProcStep.raise_decomp hStep
      obtain ⟨sig', hSig', hName', -, -, -, -, ⟨ēa, -, hArgR⟩, -⟩ :=
        Network.TypedN.inv_raise 𝔽 𝔻 hWFF Θ [] eff _ _ _ hP₁
      have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
      subst hsig
      -- the argument's result keeps the argument's row (a received constant is a value)
      have hA₁T : TypedN 𝔽 𝔻 Θ [] A₁
          (Network.substPNamesTy sig'.params eff.params sig'.argType) ē0 := by
        rcases step_result_typed hWFF hWFD hA.typed_left hA₁ hArgR with hOk | ⟨q, c, -, rfl⟩
        · exact hOk
        · have hPnA := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hArgR
          have hPn0 := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hA.typed_left
          exact .sub _ _ _ _ _ ∅ _ (Network.TypedN.val_effectFree _ _ _ _ _ _ _ hArgR)
            (Network.TySub.refl Θ _ hPnA.1) ⟨EffSet.empty_subset _, hPn0.2⟩
      exact (ih rfl hA₁ hA₁T (fun q l ha => (hNd q l ha).frame_inv (.raise eff))).lift
        (.raise eff) (.raise eff)
        (fun X hX => star_raise hWFF hWFD hSig' hName hLen hNodup hPs hX hA₁T)
  | handle Γ' Pb Pb' eff tx tk tr eb eb' rb rb' t ē' sig hSig hName hLen hNodup hTx hTk hEff hRet hBody _ _ ihBody =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      subst hΓ
      have hΘ := Network.TypedN.handle_params_subset hWFF hWFD hBody.typed_left
      intro a P₁ hStep hP₁ hNd
      rcases ProcStep.handle_decomp hStep with ⟨A₁, rfl, hA₁⟩ | hR
      · obtain ⟨τ0, ē0, qs0, sig0, -, hSubE, -, -, -, -, -, -, -, -, -, -, hBodyR⟩ :=
          Network.TypedN.inv_handle 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hP₁
        have hPnBody := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _
          (hBody.typed_left)).2
        have hBodyR' : TypedN 𝔽 𝔻 Θ [] A₁ tr (insert eff ē') :=
          .sub Θ [] _ _ _ _ _ hBodyR
            (Network.TySub.refl Θ _ (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hBodyR).1)
            ⟨fun x hx => by
              rcases EffSet.mem_insert.mp hx with rfl | hx'
              · exact EffSet.mem_insert_self
              · exact EffSet.mem_insert_of_mem (hSubE.1 hx'), hPnBody⟩
        exact (ihBody rfl hA₁ hBodyR'
            (fun q l ha => (hNd q l ha).frame_inv (.handle (.mk eff tx tk eb tr rb)))).lift
          (.handle (.mk eff tx tk eb tr rb)) (.handle (.mk eff tx tk eb' tr rb'))
          (fun X hX => star_handle hWFF hWFD hSig hName hPs hLen hNodup hTx hTk
            hX (hEff.toStar hWFF hWFD) (hRet.toStar hWFF hWFD)
            hBodyR' (hEff.typed_left) (hRet.typed_left))
      · cases hR with
        | pReturn hd v =>
            obtain ⟨v', rfl⟩ := ParRed.val_to_val hBody
            have hvv : ParRed 𝔽 𝔻 Θ [] tr ∅ (.val v) (.val v') :=
              ParRed.effSet_nil_of_isVal hBody (by simp [IsVal])
            refine Or.inr (Or.inl ⟨Network.substExp 0 v' rb', .step _ _ [] _ (.pReturn _ v'), ?_⟩)
            exact (ParRed.subst (Γ₁ := []) hWFD (hvv.typed_left) hvv hRet).toStar hWFF hWFD
        | pHandle ℰ hd v sigR hNB hSigR hNameR =>
            -- (p-handle): track the raise configuration forward through `⇛`, then
            -- substitute the related values (as `ParRedInt.postpone_eps` does)
            obtain ⟨ℰ', v', rfl, hNB', hval, hcont⟩ :=
              ParRed.raise_fwd hWFF hWFD hSigR hNameR rfl hBody rfl hNB
            have hsig : sigR = sig := effSig_unique hWFF hSigR hSig (hNameR.trans hName.symm)
            subst hsig
            subst hPs; subst hTx; subst hTk
            have hFill : ∀ (τh : Ty) (ēh : EffSet),
                Network.TypedN 𝔽 𝔻 Θ [] (.raise eff (.val v)) τh ēh →
                Network.TypedN 𝔽 𝔻 Θ
                  [Network.substPNamesTy sigR.params eff.params sigR.retType]
                  (.val (.var 0)) τh ∅ := by
              intro τh ēh hTy
              obtain ⟨sig'', hSig'', hName'', hLen'', hNodup'', hPs'', -, -, hSubRet⟩ :=
                Network.TypedN.inv_raise_val 𝔽 𝔻 hWFF Θ [] eff v τh ēh hTy
              have hsig'' : sig'' = sigR :=
                effSig_unique hWFF hSig'' hSigR (hName''.trans hNameR.symm)
              rw [hsig''] at hSubRet hLen''
              refine .sub Θ _ _ _ τh ∅ ∅ (.var Θ _ 0 _ rfl ?_) hSubRet
                ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩
              have hWFsig := hWFF.2 sigR hSigR
              exact (Network.procsub_in_ty sigR.params eff.params sigR.retType
                hLen''.symm hWFsig.2.2).trans hPs''
            refine Or.inr (Or.inl ⟨_, .step _ _ [] .ε
              (Network.ProcRed.pHandle ℰ'
                (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                  (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t)
                  eb' tr rb') v' sigR hNB' hSigR hNameR), ?_⟩)
            -- substitute the raised value, then the continuation
            have hInner := ParRed.subst
              (Γ₁ := [.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t])
              hWFD (hval.typed_left) hval hEff
            simp only [List.length_cons, List.length_nil] at hInner
            have hPnArrow : Network.pnTy
                (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t) ⊆ Θ := by
              have hb := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ _ eb t ē'
                (hEff.typed_left)
              have hWFsig := hWFF.2 sigR hSigR
              have hret : Network.pnTy
                  (Network.substPNamesTy sigR.params eff.params sigR.retType) ⊆ Θ :=
                (Network.procsub_in_ty sigR.params eff.params sigR.retType hLen
                  hWFsig.2.2).trans hΘ
              exact Finset.union_subset (Finset.union_subset hret hb.1) hb.2
            have hvvCont : ParRed 𝔽 𝔻 Θ []
                (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t) ∅
                (.val (.lam (Network.substPNamesTy sigR.params eff.params sigR.retType)
                  (.handle ((Network.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
                    (Network.shiftHandler 0 1
                      (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                        (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t)
                        eb tr rb)))))
                (.val (.lam (Network.substPNamesTy sigR.params eff.params sigR.retType)
                  (.handle ((Network.shiftEvalCtx 0 1 ℰ').fill (.val (.var 0)))
                    (Network.shiftHandler 0 1
                      (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                        (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t)
                        eb' tr rb'))))) := by
              refine .abs _ _ t ē' _ _ ?_ hPnArrow
              simp only [Network.shiftHandler]
              refine .handle_qs _ sigR.params _ _ eff _ _ tr _ _ _ _ t ē' sigR
                hSigR hNameR rfl hLen hNodup rfl rfl ?_ ?_ (hcont _ hFill)
              · have := ParRed.shift (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ)
                  (Γ₁ := [.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t,
                    Network.substPNamesTy sigR.params eff.params sigR.argType])
                  (Δ := [Network.substPNamesTy sigR.params eff.params sigR.retType])
                  (Γ := []) hWFD hEff
                simpa using this
              · have := ParRed.shift (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ) (Γ₁ := [tr])
                  (Δ := [Network.substPNamesTy sigR.params eff.params sigR.retType])
                  (Γ := []) hWFD hRet
                simpa using this
            exact (ParRed.subst (Γ₁ := []) hWFD (hvvCont.typed_left) hvvCont
              hInner).toStar hWFF hWFD

theorem OfferFail.star (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {a : Network.Action} {P P' : Exp}
    (hF : OfferFail a P) (h : ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ ē P P') : OfferFail a P' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hF
  | @head A B hAB _ ih => exact ih (hF.par (ParRed.ofProphecy hWFF hWFD hAB))

-- ═══ Soundness, single process ══════════════════════════════════════════════

/-- **Soundness, single process**, over a whole `⇝*` chain.  A strip-lemma
induction: each prophecy step of the chain turns the real step into at most one
real step further along, and the `⇝*` residue lands on the result side, where it
is only composed. -/
theorem proc_soundness (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P P₀ : Exp}
    (hChain : ProphecyProcRedStar 𝔽 𝔻 Θ [] τ ē P P₀) :
    ∀ {a : Network.Action} {P₁ : Exp}, Network.ProcStep 𝔽 𝔻 P a P₁ →
      TypedN 𝔽 𝔻 Θ [] P₁ τ ē →
      (∀ q l, a = .offer q l → OfferNodup P) →
      StripConcl 𝔽 𝔻 Θ τ ē a P₁ P₀ := by
  induction hChain using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro a P₁ hStep _ _
      exact Or.inr (Or.inl ⟨P₁, hStep, .refl⟩)
  | @head A B hAB hBC ih =>
      intro a P₁ hStep hP₁ hNd
      have hPar := ParRed.ofProphecy hWFF hWFD hAB
      rcases ParRed.strip hWFF hWFD rfl hPar hStep hP₁ hNd with
        ⟨ha, hS⟩ | ⟨P₃, hStep₃, hS⟩ | hF
      · exact Or.inl ⟨ha, hS.trans hBC⟩
      · have hP₃ := preservation_prophecy_star hWFF hWFD hS hP₁
        have hNd' : ∀ q l, a = .offer q l → OfferNodup B := by
          intro q l ha
          subst ha
          rcases ProcStep.offer_shape hStep with ⟨ℰ, brs, hAeq⟩ | ⟨ℰ, t, brs, hAeq⟩
          · exact OfferNodup.par (hNd q l rfl) hAeq hPar
          · exact (hNd q l rfl).of_track hAeq (ParRed.fix_track hPar ℰ t q brs hAeq)
        exact (ih hStep₃ hP₃ hNd').prepend hS
      · exact Or.inr (Or.inr (hF.star hWFF hWFD hBC))

-- ═══ Soundness, network level ═══════════════════════════════════════════════

/-- The coherence the target network must have for a prune to be harmless: when
`p` can select `l` towards `q` and `q` offers from `p` in evaluation position, the
offer contains `l`.  It is a hypothesis here; `proj_selectCoherent` proves it for `⟦M⟧`
with `M` in normal form. -/
def SelectCoherent (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef)
    (𝒩₀ : Network.Network) : Prop :=
  ∀ (p q : PName) (l : BrLabel) (Y : Exp) (ℰ : Network.EvalCtx)
    (brs : List (BrLabel × Exp)),
    Network.ProcStep 𝔽 𝔻 (𝒩₀ p) (.select q l) Y →
    𝒩₀ q = Network.EvalCtx.fill ℰ (.offer p brs) → l ∈ brs.map Prod.fst

/-- Updating one process on both sides of a pointwise chain. -/
theorem NetProphecyStar.insert {Θn : PName → Network.PCtx}
    {T : PName → Ty × EffSet} {𝒩 𝒩₀ : Network.Network}
    (h : NetProphecyStar 𝔽 𝔻 Θn T 𝒩 𝒩₀) (p : PName) {X X₀ : Exp}
    (hX : ProphecyProcRedStar 𝔽 𝔻 (Θn p) [] (T p).1 (T p).2 X X₀) :
    NetProphecyStar 𝔽 𝔻 Θn T (Function.update 𝒩 p X) (Function.update 𝒩₀ p X₀) := by
  intro r
  by_cases hr : r = p
  · subst hr; simpa using hX
  · rw [Function.update_of_ne hr, Function.update_of_ne hr]
    exact h r

/-- Updating one process on the source side only. -/
theorem NetProphecyStar.update {Θn : PName → Network.PCtx}
    {T : PName → Ty × EffSet} {𝒩 𝒩₀ : Network.Network}
    (h : NetProphecyStar 𝔽 𝔻 Θn T 𝒩 𝒩₀) (p : PName) {X : Exp}
    (hX : ProphecyProcRedStar 𝔽 𝔻 (Θn p) [] (T p).1 (T p).2 X (𝒩₀ p)) :
    NetProphecyStar 𝔽 𝔻 Θn T (Function.update 𝒩 p X) 𝒩₀ := by
  intro r
  by_cases hr : r = p
  · subst hr; simpa using hX
  · rw [Function.update_of_ne hr]
    exact h r

/-- **Prophecy soundness, for any network.**  If `𝒩 ⇝* 𝒩₀` (pointwise at `T`) and `𝒩 →μ 𝒩'`,
then `𝒩₀` matches the step and `𝒩'` catches up by `⇝*` — or, for a silent step,
the step was absorbed and `𝒩' ⇝* 𝒩₀` already.

Stated for any `𝒩₀`; what the proof needs of `⟦M⟧` is `SelectCoherent`, `hTy` (the
result is typed at `T`, since `recv` returns any constant) and `hNodup` (offers in
evaluation position have distinct labels).  `Prophecy.soundness` is the paper's form, for `𝒩₀ = ⟦M⟧`. -/
theorem net_soundness (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Θn : PName → Network.PCtx}
    {T : PName → Ty × EffSet} {𝒩 𝒩₀ 𝒩' : Network.Network} {μ : Observable}
    (hRel : NetProphecyStar 𝔽 𝔻 Θn T 𝒩 𝒩₀)
    (hStep : Network.NetStep 𝔽 𝔻 𝒩 μ 𝒩')
    (hTy : ∀ p, TypedN 𝔽 𝔻 (Θn p) [] (𝒩' p) (T p).1 (T p).2)
    (hNodup : ∀ p, OfferNodup (𝒩 p))
    (hCoh : SelectCoherent 𝔽 𝔻 𝒩₀) :
    (μ = .tau ∧ NetProphecyStar 𝔽 𝔻 Θn T 𝒩' 𝒩₀) ∨
      ∃ Ñ, Network.NetStep 𝔽 𝔻 𝒩₀ μ Ñ ∧ NetProphecyStar 𝔽 𝔻 Θn T 𝒩' Ñ := by
  cases hStep with
  | tau p ℰ P P' _ hLk hRed =>
      have hChain := hRel p
      rw [hLk] at hChain
      generalize hP₀ : 𝒩₀ p = P₀ at hChain
      rcases proc_soundness hWFF hWFD hChain (.step P P' ℰ .ε hRed)
          (by simpa using hTy p) (fun q l h => by cases h) with
        ⟨-, hS⟩ | ⟨P₃, hS₃, hS⟩ | ⟨q, l, -, -, h, -, -⟩
      · exact Or.inl ⟨rfl, hRel.update p (hP₀ ▸ hS)⟩
      · cases hS₃ with
        | step R R' ℰ' _ hRed' =>
            exact Or.inr ⟨_, .tau p ℰ' R R' 𝒩₀ hP₀ hRed', hRel.insert p hS⟩
      · cases h
  | com p q ℰ₁ ℰ₂ P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      by_cases hpq : p = q
      · -- a process cannot expose both a `send` and a `recv` redex
        subst hpq
        have heq : ℰ₁.fill P1 = ℰ₂.fill P2 := by rw [← h1, ← h2]
        obtain ⟨hL1, hNV1⟩ := ProcRed.labelled_leaf (by simp) hRed1
        obtain ⟨hL2, hNV2⟩ := ProcRed.labelled_leaf (by simp) hRed2
        have hP := EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ℰ₁ heq
        subst hP
        cases hRed1; cases hRed2
      · have hChainP := hRel p
        have hChainQ := hRel q
        rw [h1] at hChainP; rw [h2] at hChainQ
        generalize hPp : 𝒩₀ p = Pp at hChainP
        generalize hPq : 𝒩₀ q = Pq at hChainQ
        rcases proc_soundness hWFF hWFD hChainP (.step P1 P1' ℰ₁ _ hRed1)
            (by simpa [Function.update_of_ne hpq] using hTy p)
            (fun q l h => by cases h) with
          ⟨h, -⟩ | ⟨Sp, hSp, hSP⟩ | ⟨_, _, _, _, h, -, -⟩
        · cases h
        · rcases proc_soundness hWFF hWFD hChainQ (.step P2 P2' ℰ₂ _ hRed2)
              (by simpa using hTy q) (fun q l h => by cases h) with
            ⟨h, -⟩ | ⟨Sq, hSq, hSQ⟩ | ⟨_, _, _, _, h, -, -⟩
          · cases h
          · cases hSp with
            | step R1 R1' c1 _ hR1 =>
            cases hSq with
            | step R2 R2' c2 _ hR2 =>
              refine Or.inr ⟨_, .com p q c1 c2 R1 R1' R2 R2' 𝒩₀ c hPp hPq hR1 hR2, ?_⟩
              exact (hRel.insert p hSP).insert q hSQ
          · cases h
        · cases h
  | select p q ℰ₁ ℰ₂ P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      by_cases hpq : p = q
      · subst hpq
        have heq : ℰ₁.fill P1 = ℰ₂.fill P2 := by rw [← h1, ← h2]
        obtain ⟨hL1, hNV1⟩ := ProcRed.labelled_leaf (by simp) hRed1
        obtain ⟨hL2, hNV2⟩ := ProcRed.labelled_leaf (by simp) hRed2
        have hP := EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ℰ₁ heq
        subst hP
        cases hRed1; cases hRed2
      · have hChainP := hRel p
        have hChainQ := hRel q
        rw [h1] at hChainP; rw [h2] at hChainQ
        generalize hPp : 𝒩₀ p = Pp at hChainP
        generalize hPq : 𝒩₀ q = Pq at hChainQ
        rcases proc_soundness hWFF hWFD hChainP (.step P1 P1' ℰ₁ _ hRed1)
            (by simpa [Function.update_of_ne hpq] using hTy p)
            (fun q l h => by cases h) with
          ⟨h, -⟩ | ⟨Sp, hSp, hSP⟩ | ⟨_, _, _, _, h, -, -⟩
        · cases h
        · rcases proc_soundness hWFF hWFD hChainQ (.step P2 P2' ℰ₂ _ hRed2)
              (by simpa using hTy q)
              (fun _ _ _ => by simpa [h2] using hNodup q) with
            ⟨h, -⟩ | ⟨Sq, hSq, hSQ⟩ | ⟨q', l', ℰ₀, brs₀, ha, hPq₀, hl⟩
          · cases h
          · cases hSp with
            | step R1 R1' c1 _ hR1 =>
            cases hSq with
            | step R2 R2' c2 _ hR2 =>
              refine Or.inr ⟨_, .select p q c1 c2 R1 R1' R2 R2' 𝒩₀ l hPp hPq hR1 hR2, ?_⟩
              exact (hRel.insert p hSP).insert q hSQ
          · -- the prophecy chain pruned `l` from `q`'s offer, but `p` still selects it
            simp only [Network.Action.offer.injEq] at ha
            obtain ⟨rfl, rfl⟩ := ha
            exact absurd (hCoh p q l Sp ℰ₀ brs₀ (hPp ▸ hSp) (hPq.trans hPq₀)) hl
        · cases h

end Prophecy

end EnChor
