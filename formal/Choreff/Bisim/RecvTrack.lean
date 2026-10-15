import Choreff.Prophecy.Soundness.RaiseFwd

/-!
# A pending receive persists along `⇝*` (branch `handler-muoffer`)

`recv p ⊥` in evaluation position survives every prophecy step (`ProphecyRed.recv_track`,
`ParRed.recv_track`, `ProphecyProcRedStar.recv_track`): no root rule can produce or consume
it, and the congruences keep it where it is.  This is what the soundness half needs to
discharge its typed-result premise for a receiver (`Bisim/Typed.lean`): the official
projection receives from the same sender, which pins down the choreography's `com` redex.
-/

namespace Choreff

open Network (Proc Ty TypedN WFEffSigs WFProcDefs)

namespace Prophecy

variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

/-- The receive redex. -/
abbrev recvRedex (q : PName) : Proc := .app (.val (.recv q)) (.val .bot)

theorem recv_leaf {q : PName} :
    (∀ (f : Network.Frame) (Z : Proc), recvRedex q = f.fill Z → IsVal Z) ∧
      ¬ IsVal (recvRedex q) :=
  ProcRed.labelled_leaf (FSig := []) (D := []) (μ := .recvL q .unit) (by simp)
    (.recv q .unit)

theorem EvalCtx.fill_recv_not_isVal {ctx : Network.EvalCtx} {q : PName} :
    ¬ IsVal (ctx.fill (recvRedex q)) := EvalCtx.fill_not_isVal recv_leaf.2

/-- Peeling one non-value frame off an evaluation context around a receive. -/
theorem EvalCtx.fill_recv_frame {ctx : Network.EvalCtx} {q : PName} {f : Network.Frame}
    {Z : Proc} (h : ctx.fill (recvRedex q) = f.fill Z) (hZ : ∀ w, Z ≠ .val w) :
    ∃ rest, ctx = rest ++ [f] ∧ Z = Network.EvalCtx.fill rest (recvRedex q) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
  · rw [Network.EvalCtx.fill_nil] at h
    have := recv_leaf.1 f Z h
    match Z, this with
    | .val w, _ => exact absurd rfl (hZ w)
  · rw [Network.EvalCtx.fill_snoc] at h
    have hX : ∀ w, Network.EvalCtx.fill rest (recvRedex q) ≠ .val w := fun w hw =>
      EvalCtx.fill_recv_not_isVal (by rw [hw]; simp [IsVal])
    obtain ⟨rfl, hEq⟩ := Network.Frame.fill_inj_of_ne_val hX hZ h
    exact ⟨rest, rfl, hEq.symm⟩

/-- A receive in evaluation position under `u •`, `u` not a `recv`, sits in the argument. -/
theorem EvalCtx.fill_recv_appR {ctx : Network.EvalCtx} {q : PName} {u : Network.Val} {Z : Proc}
    (h : ctx.fill (recvRedex q) = .app (.val u) Z) (hu : ∀ q', u ≠ .recv q') :
    ∃ rest, ctx = rest ++ [.appR u] ∧ Z = Network.EvalCtx.fill rest (recvRedex q) := by
  by_cases hZ : ∃ w, Z = .val w
  · obtain ⟨w, rfl⟩ := hZ
    exfalso
    rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
    · rw [Network.EvalCtx.fill_nil] at h
      simp only [recvRedex, Proc.app.injEq, Proc.val.injEq] at h
      exact hu q h.1.symm
    · rw [Network.EvalCtx.fill_snoc] at h
      cases g <;> simp only [Network.Frame.fill, Proc.app.injEq, reduceCtorEq] at h
      · exact EvalCtx.fill_recv_not_isVal (by rw [h.1]; simp [IsVal])
      · exact EvalCtx.fill_recv_not_isVal (by rw [h.2]; simp [IsVal])
  · exact EvalCtx.fill_recv_frame (f := .appR u) h (fun w hw => hZ ⟨w, hw⟩)

/-- One root prophecy rule keeps a receive in evaluation position. -/
theorem ProphecyRed.recv_track (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {ē : List Effect} {P P' : Proc} {q : PName}
    (h : ProphecyRed FSig D Θ Γ ē P P') :
    ∀ ctx, P = Network.EvalCtx.fill ctx (recvRedex q) →
      ∃ ctx', P' = Network.EvalCtx.fill ctx' (recvRedex q) := by
  intro ctx hP
  cases h with
  | compute _ _ hRed =>
      have hs : Network.ProcStep FSig D (Network.EvalCtx.fill ctx (recvRedex q)) (.recvL q .unit)
          (Network.EvalCtx.fill ctx (.val (.const .unit))) := .step _ _ ctx _ (.recv q .unit)
      rw [← hP] at hs
      exact absurd (ProcStep.root_silent_det hWFF hWFD hRed hs).1 (by simp)
  | prune q' b b' _ _ =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | muUnfold t q' b =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | botVar _ _ => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_recv_not_isVal
  | bottom P0 =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_recv_appR hP.symm (by simp)
      exact ⟨rest ++ [.appR (.lam .bot (.val .bot))], by rw [Network.EvalCtx.fill_snoc]; rfl⟩
  | handleRet Q hd hSide =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP; simp [recvRedex] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g <;> simp only [Network.Frame.fill, Proc.handle.injEq, reduceCtorEq] at hP
        obtain ⟨hQ, rfl⟩ := hP
        exact ⟨rest ++ [.appR (.lam hd.retVarTy hd.retBody)],
          by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl⟩
  | commute F B R hSide =>
      have hBnv : ∀ w, B.fill R ≠ .val w := by cases B <;> simp [Network.DegenerateFrame.fill]
      obtain ⟨rest, rfl, hR⟩ := EvalCtx.fill_recv_frame hP.symm hBnv
      cases B with
      | select p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', g, rfl⟩
          · simp [recvRedex, Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases g <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | offer p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', g, rfl⟩
          · simp [recvRedex, Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases g <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | lamapp t' Q =>
          simp only [Network.DegenerateFrame.fill] at hR
          obtain ⟨rest', rfl, rfl⟩ := EvalCtx.fill_recv_appR hR.symm (by simp)
          refine ⟨rest' ++ [.appR (.lam t' ((Network.shiftFrame 0 1 F).fill R))], ?_⟩
          simp [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount, Network.EvalCtx.fill_snoc,
            Network.Frame.fill]

/-- A parallel step keeps a receive in evaluation position. -/
theorem ParRed.recv_track (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc} {q : PName}
    (h : ParRed FSig D Θ Γ τ ē P P') :
    ∀ ctx, P = Network.EvalCtx.fill ctx (recvRedex q) →
      ∃ ctx', P' = Network.EvalCtx.fill ctx' (recvRedex q) := by
  induction h with
  | bot | var | const | send | recv | abs | fix =>
      intro ctx hP
      exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_recv_not_isVal
  | call | choose | offer | mu | muBot =>
      intro ctx hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | step Γ' τ' ē' A A₁ A' hA hRed hRest ih =>
      intro ctx hP
      obtain ⟨ctx₁, hA₁⟩ := ProphecyRed.recv_track hWFF hWFD hRed ctx hP
      exact ih ctx₁ hA₁
  | app Γ' P1 P1' P2 P2' t τ' ē' h1 h2 ih1 ih2 =>
      intro ctx hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP
        simp only [recvRedex] at hP
        have := ParRed.recv_redex_target (by rw [← hP]; exact .app Γ' _ _ _ _ t τ' ē' h1 h2)
        exact ⟨[], by simpa [recvRedex, Network.EvalCtx.fill_nil] using this⟩
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | appL Q =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ctx', h'⟩ := ih1 rest rfl
            exact ⟨ctx' ++ [.appL P2'], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | appR u =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            obtain ⟨ctx', h'⟩ := ih2 rest rfl
            exact ⟨ctx' ++ [.appR u'], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | _ => simp [Network.Frame.fill] at hP
  | appBot Γ' P1 P1' P2 P2' ē' h1 h2 ih1 ih2 =>
      intro ctx hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP
        simp only [recvRedex] at hP
        have := ParRed.recv_redex_target (by rw [← hP]; exact .appBot Γ' _ _ _ _ ē' h1 h2)
        exact ⟨[], by simpa [recvRedex, Network.EvalCtx.fill_nil] using this⟩
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | appL Q =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ctx', h'⟩ := ih1 rest rfl
            exact ⟨ctx' ++ [.appL P2'], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | appR u =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            obtain ⟨ctx', h'⟩ := ih2 rest rfl
            exact ⟨ctx' ++ [.appR u'], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | _ => simp [Network.Frame.fill] at hP
  | ite Γ' Pc Pc' P1 P1' P2 P2' t ē' hc h1 h2 ihc =>
      intro ctx hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | ite A B =>
            simp only [Network.Frame.fill, Proc.ite.injEq] at hP
            obtain ⟨rfl, rfl, rfl⟩ := hP
            obtain ⟨ctx', h'⟩ := ihc rest rfl
            exact ⟨ctx' ++ [.ite P1' P2'], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | _ => simp [Network.Frame.fill] at hP
  | handle Γ' qs Pb Pb' eff tx tk tr eb eb' rb rb' t ē' sig
      _ _ _ _ _ _ _ _ _ _ _ _ _ ihBody =>
      intro ctx hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | handle hd =>
            simp only [Network.Frame.fill, Proc.handle.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ctx', h'⟩ := ihBody rest rfl
            exact ⟨ctx' ++ [.handle (.mk eff tx tk eb' tr rb')],
              by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | _ => simp [Network.Frame.fill] at hP
  | raise Γ' sig eff A A' _ _ _ _ _ _ ih =>
      intro ctx hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [recvRedex, Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | raise e =>
            simp only [Network.Frame.fill, Proc.raise.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ctx', h'⟩ := ih rest rfl
            exact ⟨ctx' ++ [.raise eff], by rw [Network.EvalCtx.fill_snoc, h']; rfl⟩
        | _ => simp [Network.Frame.fill] at hP

/-- A whole prophecy chain keeps a receive in evaluation position. -/
theorem ProphecyProcRedStar.recv_track (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc} {q : PName}
    (h : ProphecyProcRedStar FSig D Θ Γ τ ē P P') :
    ∀ ctx, P = Network.EvalCtx.fill ctx (recvRedex q) →
      ∃ ctx', P' = Network.EvalCtx.fill ctx' (recvRedex q) := by
  induction h with
  | refl => intro ctx hP; exact ⟨ctx, hP⟩
  | trans A B C hAB _ ih =>
      intro ctx hP
      obtain ⟨ctx₁, hB⟩ := ParRed.recv_track hWFF hWFD (ParRed.ofProphecy hWFF hWFD hAB) ctx hP
      exact ih ctx₁ hB

/-- A process waiting at a receive has no plain or recursive offer in evaluation position,
so it satisfies `OfferNodup` vacuously. -/
theorem recv_offerNodup {ctx : Network.EvalCtx} {q : PName} :
    OfferNodup (Network.EvalCtx.fill ctx (recvRedex q)) := by
  refine ⟨fun c q' brs h => ?_, fun c t q' brs h => ?_⟩
  · have := EvalCtx.leaf_unique recv_leaf.1 offer_leaf.1 recv_leaf.2 offer_leaf.2 ctx h
    simp at this
  · have := EvalCtx.leaf_unique recv_leaf.1 mu_leaf.1 recv_leaf.2 mu_leaf.2 ctx h
    simp at this

end Prophecy

end Choreff
