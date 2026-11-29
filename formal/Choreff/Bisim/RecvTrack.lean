import Choreff.Prophecy.Soundness.RaiseFwd

/-!
# A pending receive persists along `⇝*`

`recv p ⊥` in evaluation position survives every prophecy step (`ProphecyRed.recv_track`,
`ParRed.recv_track`, `ProphecyProcRedStar.recv_track`): no root rule can produce or consume
it, and the congruences keep it where it is.  This is what the soundness half needs to
discharge its typed-result premise for a receiver (`Bisim/Typed.lean`): the choreography's
projection receives from the same sender, which pins down the choreography's `com` redex.
-/

namespace Choreff

open Network (Exp Ty TypedN WFEffSigs WFProcDefs)

namespace Prophecy

variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : Network.PCtx}

/-- The receive redex. -/
abbrev recvRedex (q : PName) : Exp := .app (.val (.recv q)) (.val .bot)

theorem recv_leaf {q : PName} :
    (∀ (ℱ : Network.Frame) (Z : Exp), recvRedex q = ℱ.fill Z → IsVal Z) ∧
      ¬ IsVal (recvRedex q) :=
  ProcRed.labelled_leaf (𝔽 := []) (𝔻 := []) (a := .recv q true) (by simp)
    (.recv q true)

theorem EvalCtx.fill_recv_not_isVal {ℰ : Network.EvalCtx} {q : PName} :
    ¬ IsVal (ℰ.fill (recvRedex q)) := EvalCtx.fill_not_isVal recv_leaf.2

/-- Peeling one non-value frame off an evaluation context around a receive. -/
theorem EvalCtx.fill_recv_frame {ℰ : Network.EvalCtx} {q : PName} {ℱ : Network.Frame}
    {Z : Exp} (h : ℰ.fill (recvRedex q) = ℱ.fill Z) (hZ : ∀ w, Z ≠ .val w) :
    ∃ rest, ℰ = rest ++ [ℱ] ∧ Z = Network.EvalCtx.fill rest (recvRedex q) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
  · rw [Network.EvalCtx.fill_nil] at h
    have := recv_leaf.1 ℱ Z h
    match Z, this with
    | .val w, _ => exact absurd rfl (hZ w)
  · rw [Network.EvalCtx.fill_snoc] at h
    have hX : ∀ w, Network.EvalCtx.fill rest (recvRedex q) ≠ .val w := fun w hw =>
      EvalCtx.fill_recv_not_isVal (by rw [hw]; simp [IsVal])
    obtain ⟨rfl, hEq⟩ := Network.Frame.fill_inj_of_ne_val hX hZ h
    exact ⟨rest, rfl, hEq.symm⟩

/-- A receive in evaluation position under `u •`, `u` not a `recv`, sits in the argument. -/
theorem EvalCtx.fill_recv_appR {ℰ : Network.EvalCtx} {q : PName} {u : Network.Val} {Z : Exp}
    (h : ℰ.fill (recvRedex q) = .app (.val u) Z) (hu : ∀ q', u ≠ .recv q') :
    ∃ rest, ℰ = rest ++ [.appR u] ∧ Z = Network.EvalCtx.fill rest (recvRedex q) := by
  by_cases hZ : ∃ w, Z = .val w
  · obtain ⟨w, rfl⟩ := hZ
    exfalso
    rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
    · rw [Network.EvalCtx.fill_nil] at h
      simp only [recvRedex, Exp.app.injEq, Exp.val.injEq] at h
      exact hu q h.1.symm
    · rw [Network.EvalCtx.fill_snoc] at h
      cases ℱ' <;> simp only [Network.Frame.fill, Exp.app.injEq, reduceCtorEq] at h
      · exact EvalCtx.fill_recv_not_isVal (by rw [h.1]; simp [IsVal])
      · exact EvalCtx.fill_recv_not_isVal (by rw [h.2]; simp [IsVal])
  · exact EvalCtx.fill_recv_frame (ℱ := .appR u) h (fun w hw => hZ ⟨w, hw⟩)

/-- One root prophecy rule keeps a receive in evaluation position. -/
theorem ProphecyRed.recv_track (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {ē : EffSet} {P P' : Exp} {q : PName}
    (h : ProphecyRed 𝔽 𝔻 Θ Γ ē P P') :
    ∀ ℰ, P = Network.EvalCtx.fill ℰ (recvRedex q) →
      ∃ ℰ', P' = Network.EvalCtx.fill ℰ' (recvRedex q) := by
  intro ℰ hP
  cases h with
  | compute _ _ hRed =>
      have hs : Network.ProcStep 𝔽 𝔻 (Network.EvalCtx.fill ℰ (recvRedex q)) (.recv q true)
          (Network.EvalCtx.fill ℰ (.val (.const true))) := .step _ _ ℰ _ (.recv q true)
      rw [← hP] at hs
      exact absurd (ProcStep.root_silent_det hWFF hWFD hRed hs).1 (by simp)
  | prune q' b b' _ _ =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | fixUnfold t q' b =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | botVar _ _ => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_recv_not_isVal
  | bottom P0 =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_recv_appR hP.symm (by simp)
      exact ⟨rest ++ [.appR (.lam .bot (.val .bot))], by rw [Network.EvalCtx.fill_snoc]; rfl⟩
  | handleRet Q hd hSide =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP; simp [recvRedex] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' <;> simp only [Network.Frame.fill, Exp.handle.injEq, reduceCtorEq] at hP
        obtain ⟨hQ, rfl⟩ := hP
        exact ⟨rest ++ [.appR (.lam hd.retVarTy hd.retBody)],
          by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl⟩
  | commute ℱ B R hSide =>
      have hBnv : ∀ w, B.fill R ≠ .val w := by cases B <;> simp [Network.DegenerateFrame.fill]
      obtain ⟨rest, rfl, hR⟩ := EvalCtx.fill_recv_frame hP.symm hBnv
      cases B with
      | select p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', ℱ', rfl⟩
          · simp [recvRedex, Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases ℱ' <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | offer p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', ℱ', rfl⟩
          · simp [recvRedex, Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases ℱ' <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | lamapp t' Q =>
          simp only [Network.DegenerateFrame.fill] at hR
          obtain ⟨rest', rfl, rfl⟩ := EvalCtx.fill_recv_appR hR.symm (by simp)
          refine ⟨rest' ++ [.appR (.lam t' ((Network.shiftFrame 0 1 ℱ).fill R))], ?_⟩
          simp [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount, Network.EvalCtx.fill_snoc,
            Network.Frame.fill]

/-- A parallel step keeps a receive in evaluation position. -/
theorem ParRed.recv_track (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp} {q : PName}
    (h : ParRed 𝔽 𝔻 Θ Γ τ ē P P') :
    ∀ ℰ, P = Network.EvalCtx.fill ℰ (recvRedex q) →
      ∃ ℰ', P' = Network.EvalCtx.fill ℰ' (recvRedex q) := by
  induction h with
  | bot | var | const | send | recv | abs =>
      intro ℰ hP
      exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_recv_not_isVal
  | call | choose | offer | fix =>
      intro ℰ hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | step Γ' τ' ē' A A₁ A' hA hRed hRest ih =>
      intro ℰ hP
      obtain ⟨ℰ₁, hA₁⟩ := ProphecyRed.recv_track hWFF hWFD hRed ℰ hP
      exact ih ℰ₁ hA₁
  | app Γ' P1 P1' P2 P2' t τ' ē' h1 h2 ih1 ih2 =>
      intro ℰ hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP
        simp only [recvRedex] at hP
        have := ParRed.recv_redex_target (by rw [← hP]; exact .app Γ' _ _ _ _ t τ' ē' h1 h2)
        exact ⟨[], by simpa [recvRedex, Network.EvalCtx.fill_nil] using this⟩
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | appL Q =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ℰ', h'⟩ := ih1 rest rfl
            exact ⟨ℰ' ++ [.appL P2'], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | appR u =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            obtain ⟨ℰ', h'⟩ := ih2 rest rfl
            exact ⟨ℰ' ++ [.appR u'], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | _ => simp [Network.Frame.fill] at hP
  | appBot Γ' P1 P1' P2 P2' ē' h1 h2 ih1 ih2 =>
      intro ℰ hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP
        simp only [recvRedex] at hP
        have := ParRed.recv_redex_target (by rw [← hP]; exact .appBot Γ' _ _ _ _ ē' h1 h2)
        exact ⟨[], by simpa [recvRedex, Network.EvalCtx.fill_nil] using this⟩
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | appL Q =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ℰ', h'⟩ := ih1 rest rfl
            exact ⟨ℰ' ++ [.appL P2'], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | appR u =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            obtain ⟨ℰ', h'⟩ := ih2 rest rfl
            exact ⟨ℰ' ++ [.appR u'], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | _ => simp [Network.Frame.fill] at hP
  | ite Γ' Pc Pc' P1 P1' P2 P2' t ē' hc h1 h2 ihc =>
      intro ℰ hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | ite A B =>
            simp only [Network.Frame.fill, Exp.ite.injEq] at hP
            obtain ⟨rfl, rfl, rfl⟩ := hP
            obtain ⟨ℰ', h'⟩ := ihc rest rfl
            exact ⟨ℰ' ++ [.ite P1' P2'], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | _ => simp [Network.Frame.fill] at hP
  | handle Γ' Pb Pb' eff tx tk tr eb eb' rb rb' t ē' sig _ _ _ _ _ _ _ _ _ _ _ ihBody =>
      intro ℰ hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | handle hd =>
            simp only [Network.Frame.fill, Exp.handle.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ℰ', h'⟩ := ihBody rest rfl
            exact ⟨ℰ' ++ [.handle (.mk eff tx tk eb' tr rb')],
              by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | _ => simp [Network.Frame.fill] at hP
  | raise Γ' sig eff A A' _ _ _ _ _ _ _ ih =>
      intro ℰ hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | raise e =>
            simp only [Network.Frame.fill, Exp.raise.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ℰ', h'⟩ := ih rest rfl
            exact ⟨ℰ' ++ [.raise eff], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | _ => simp [Network.Frame.fill] at hP

/-- A whole prophecy chain keeps a receive in evaluation position. -/
theorem ProphecyProcRedStar.recv_track (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp} {q : PName}
    (h : ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ ē P P') :
    ∀ ℰ, P = Network.EvalCtx.fill ℰ (recvRedex q) →
      ∃ ℰ', P' = Network.EvalCtx.fill ℰ' (recvRedex q) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro ℰ hP; exact ⟨ℰ, hP⟩
  | @head A B hAB _ ih =>
      intro ℰ hP
      obtain ⟨ℰ₁, hB⟩ := ParRed.recv_track hWFF hWFD (ParRed.ofProphecy hWFF hWFD hAB) ℰ hP
      exact ih ℰ₁ hB

/-- A process waiting at a receive has no plain or recursive offer in evaluation position,
so it satisfies `OfferNodup` vacuously. -/
theorem recv_offerNodup {ℰ : Network.EvalCtx} {q : PName} :
    OfferNodup (Network.EvalCtx.fill ℰ (recvRedex q)) := by
  refine ⟨fun c q' brs h => ?_, fun c t q' brs h => ?_⟩
  · have := EvalCtx.leaf_unique recv_leaf.1 offer_leaf.1 recv_leaf.2 offer_leaf.2 ℰ h
    simp at this
  · have := EvalCtx.leaf_unique recv_leaf.1 fix_leaf.1 recv_leaf.2 fix_leaf.2 ℰ h
    simp at this

end Prophecy

end Choreff
