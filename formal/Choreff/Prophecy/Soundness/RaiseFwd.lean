import Choreff.Prophecy.Soundness.OfferTrack

/-!
# Value sources and raises

Inversions of `ParRed` out of values, `ParRed.raise_fwd`, and congruence of `⇝*`.
-/

namespace Choreff
open Network (Exp Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : Network.PCtx}

/-- Out of a value other than an abstraction or a variable, a parallel step is
the identity. -/
theorem ParRed.val_source_rigid {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet}
    {u : Network.Val} {P' : Exp} (h : ParRed 𝔽 𝔻 Θ Γ τ ē (.val u) P')
    (hLam : ∀ t b, u ≠ .lam t b)
    (hVar : ∀ i, u ≠ .var i) : P' = .val u := by
  generalize hS : (Exp.val u) = S at h
  induction h generalizing u with
  | bot => cases hS; rfl
  | var => cases hS; exact absurd rfl (hVar _)
  | const => cases hS; rfl
  | send => cases hS; rfl
  | recv => cases hS; rfl
  | abs => cases hS; exact absurd rfl (hLam _ _)
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hLam hVar hS
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨⟨i, rfl, -⟩, -⟩ := ProphecyRed.from_val hRed
      exact absurd rfl (hVar _)
  | _ => simp at hS

theorem ParRed.val_source_bot {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P' : Exp}
    (h : ParRed 𝔽 𝔻 Θ Γ τ ē (.val .bot) P') : P' = .val .bot :=
  h.val_source_rigid (by simp) (by simp)

/-- Out of an abstraction: only the body steps. -/
theorem ParRed.val_source_lam {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet}
    {t : Ty} {body : Exp} {P' : Exp}
    (h : ParRed 𝔽 𝔻 Θ Γ τ ē (.val (.lam t body)) P') :
    ∃ body' τb ēb, P' = .val (.lam t body') ∧
      ParRed 𝔽 𝔻 Θ (t :: Γ) τb ēb body body' ∧ Network.TySub Θ (.arrow t ēb τb) τ := by
  generalize hS : (Exp.val (.lam t body)) = S at h
  induction h generalizing t body with
  | abs Γ' t' τ' ē' b b' hb hPn _ =>
      cases hS
      exact ⟨b', τ', ē', rfl, hb, Network.TySub.refl Θ _ hPn⟩
  | sub Γ' A A' τ₁ τ₂ ē₁ ē₂ _ hT2 hE ih =>
      obtain ⟨body', τb, ēb, rfl, hBody, hSub⟩ := ih hS
      exact ⟨body', τb, ēb, rfl, hBody, Network.TySub.trans _ _ _ hSub hT2⟩
  | step Γ' τ' ē' A A₁ A' hA hRed hRest ih =>
      subst hS
      obtain ⟨⟨i, hu, -⟩, -⟩ := ProphecyRed.from_val hRed
      cases hu
  | _ => simp at hS

/-- `recv` has no type `⊥`, so no parallel step starts from it there. -/
theorem ParRed.recv_not_bot {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {q : PName}
    {X : Exp} (h : ParRed 𝔽 𝔻 Θ Γ τ ē (.val (.recv q)) X) : τ ≠ .bot := by
  generalize hS : (Exp.val (Network.Val.recv q)) = S at h
  induction h with
  | recv => simp
  | sub Γ' A A' τ₁ τ₂ ē₁ ē₂ _ hT _ ih =>
      exact fun h2 => ih hS (Network.TySub.bot_right hT h2)
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨⟨i, hu, -⟩, -⟩ := ProphecyRed.from_val hRed
      simp at hu
  | _ => simp at hS

/-- A bare `recv` redex is left alone by a parallel step: no root rule applies to
it, and its argument is `⊥`. -/
theorem ParRed.recv_redex_target {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {q : PName}
    {P' : Exp} (h : ParRed 𝔽 𝔻 Θ Γ τ ē (.app (.val (.recv q)) (.val .bot)) P') :
    P' = .app (.val (.recv q)) (.val .bot) := by
  generalize hS : (Exp.app (.val (.recv q)) (.val .bot)) = S at h
  induction h with
  | app Γ' P1 P1' P2 P2' t τ' ē' h1 h2 _ _ =>
      simp only [Exp.app.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      rw [h1.val_source_rigid (by simp) (by simp), h2.val_source_bot]
  | appBot Γ' P1 P1' P2 P2' ē' h1 _ _ _ =>
      simp only [Exp.app.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      exact absurd rfl h1.recv_not_bot
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hS
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      exfalso
      subst hS
      generalize hX : Exp.app (.val (.recv q)) (.val .bot) = X at hRed
      cases hRed with
      | compute _ _ hR => subst hX; cases hR
      | commute ℱ B R _ =>
          cases ℱ <;> cases B <;> simp [Network.Frame.fill, Network.DegenerateFrame.fill] at hX
      | _ => simp at hX
  | _ => simp at hS

-- ═══ Forward parallel raise tracking ════════════════════════════════════════
--
-- `raise_prophecy` run at `⇛`, in the direction soundness needs: the SOURCE is
-- a raise configuration.  It must be a single parallel step (not `raise_prophecy`
-- iterated) because the (p-handle) case substitutes the raised value into the
-- handler at the handler's own argument type, which `ParRed.subst` supports and
-- the `⇝*` clause of `raise_prophecy` (stated at an arbitrary `τarg`) does not.
-- Mirror image of `ParRedInt.raise_inv`.

def RaiseFwdConcl (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef) (Θ : Network.PCtx)
    (sig : Network.EffSig) (eff : Effect) (τ : Ty) (ē : EffSet)
    (B : Exp) (ℰ : Network.EvalCtx) (v : Network.Val) : Prop :=
  ∃ (ℰ' : Network.EvalCtx) (v' : Network.Val),
    B = ℰ'.fill (.raise eff (.val v')) ∧
    eff ∉ ℰ'.boundHandlers ∧
    ParRed 𝔽 𝔻 Θ [] (Network.substPNamesTy sig.params eff.params sig.argType) ∅
      (.val v) (.val v') ∧
    ∀ (τret : Ty),
      (∀ (τh : Ty) (ēh : EffSet),
        Network.TypedN 𝔽 𝔻 Θ [] (.raise eff (.val v)) τh ēh →
        Network.TypedN 𝔽 𝔻 Θ (τret :: ∅) (.val (.var 0)) τh ∅) →
      ParRed 𝔽 𝔻 Θ (τret :: []) τ ē
        ((Network.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
        ((Network.shiftEvalCtx 0 1 ℰ').fill (.val (.var 0)))

theorem ParRed.raise_fwd (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {sig : Network.EffSig} (hSig : sig ∈ 𝔽) {eff : Effect} (hName : sig.name = eff.name)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {A B : Exp}
    (hΓ : Γ = []) (h : ParRed 𝔽 𝔻 Θ Γ τ ē A B) :
    ∀ {ℰ : Network.EvalCtx} {v : Network.Val},
      A = ℰ.fill (.raise eff (.val v)) →
      eff ∉ ℰ.boundHandlers →
      RaiseFwdConcl 𝔽 𝔻 Θ sig eff τ ē B ℰ v := by
  induction h with
  | bot | var | const | send | recv | abs =>
      intro ℰ v hEq _
      exact absurd hEq.symm (Network.EvalCtx.fill_raise_ne_val ℰ _ _ _)
  | choose =>
      intro ℰ v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_select
  | offer =>
      intro ℰ v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_offer
  | fix =>
      intro ℰ v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_fix
  | call =>
      intro ℰ v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_call
  | sub Γ' A' B' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      intro ℰ v hEq hNB
      obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ := ih hΓ hEq hNB
      exact ⟨ℰ', v', hB, hNB', hval,
        fun τret hFill => .sub _ _ _ τ₁ τ₂ ē₁ ē₂ (hcont τret hFill) hT hE⟩
  | app Γ' P1 P1' P2 P2' τ' τ'' ē' h1 h2 ih1 ih2 =>
      subst hΓ
      intro ℰ v hEq hNB
      by_cases hV : IsVal P1
      · match P1, hV with
        | .val u, _ =>
            obtain ⟨ℰ₁, rfl, hP2⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
            have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ := ih2 rfl hP2 hNB₁
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            refine ⟨ℰ' ++ [.appR u'], v', by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl,
              ?_, hval, ?_⟩
            · intro hm
              rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
              · exact hNB' h1
              · simp [Network.EvalCtx.boundHandlers] at h2
            · intro τret hFill
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.Frame.fill]
              exact .app _ _ _ _ _ τ' τ'' ē'
                (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD h1)
                (hcont τret hFill)
      · obtain ⟨ℰ₁, rfl, hP1⟩ := Network.EvalCtx.fill_raise_frame_shape
          (ℱ := Network.Frame.appL P2) (X := P1)
          (fun w hw => hV (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
        have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ := ih1 rfl hP1 hNB₁
        refine ⟨ℰ' ++ [.appL P2'], v', by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl,
          ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB' h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · intro τret hFill
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .app _ _ _ _ _ τ' τ'' ē' (hcont τret hFill)
            (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD h2)
  | appBot Γ' P1 P1' P2 P2' ē' h1 h2 ih1 ih2 =>
      subst hΓ
      intro ℰ v hEq hNB
      by_cases hV : IsVal P1
      · match P1, hV with
        | .val u, _ =>
            obtain ⟨ℰ₁, rfl, hP2⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
            have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ := ih2 rfl hP2 hNB₁
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            refine ⟨ℰ' ++ [.appR u'], v', by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl,
              ?_, hval, ?_⟩
            · intro hm
              rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
              · exact hNB' h1
              · simp [Network.EvalCtx.boundHandlers] at h2
            · intro τret hFill
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.Frame.fill]
              exact .appBot _ _ _ _ _ ē'
                (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD h1)
                (hcont τret hFill)
      · obtain ⟨ℰ₁, rfl, hP1⟩ := Network.EvalCtx.fill_raise_frame_shape
          (ℱ := Network.Frame.appL P2) (X := P1)
          (fun w hw => hV (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
        have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ := ih1 rfl hP1 hNB₁
        refine ⟨ℰ' ++ [.appL P2'], v', by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl,
          ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB' h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · intro τret hFill
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .appBot _ _ _ _ _ ē' (hcont τret hFill)
            (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD h2)
  | ite Γ' Pc Pc' P1 P1' P2 P2' τ' ē' hc h1 h2 ihc =>
      subst hΓ
      intro ℰ v hEq hNB
      obtain ⟨ℰ₁, rfl, hPc⟩ := EvalCtx.fill_raise_ite_shape hEq.symm
      have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ := ihc rfl hPc hNB₁
      refine ⟨ℰ' ++ [.ite P1' P2'], v', by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl,
        ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB' h1
        · simp [Network.EvalCtx.boundHandlers] at h2
      · intro τret hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        exact .ite _ _ _ _ _ _ _ τ' ē' (hcont τret hFill)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD h1)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD h2)
  | handle Γ' Pb Pb' eff' tx tk tr eb eb' rb rb' τ' ē' sig' hSig' hName' hLen hNodup hTx hTk hEff hRet hBody _ _ ihBody =>
      generalize hPs : sig'.params = qs at hLen hTx hTk
      subst hΓ
      intro ℰ v hEq hNB
      obtain ⟨ℰ₁, rfl, hPb⟩ := Network.EvalCtx.fill_raise_handle_shape hEq.symm
      have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ := ihBody rfl hPb hNB₁
      refine ⟨ℰ' ++ [.handle (.mk eff' tx tk eb' tr rb')], v',
        by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB' h1
        · -- the handler's own effect is not `eff`, since it is not caught in `ℰ`
          refine hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inr ?_))
          simpa [Network.EvalCtx.boundHandlers, Network.Handler.eff] using h2
      · intro τret hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill, Network.shiftHandler]
        exact .handle_qs _ qs _ _ eff' tx tk tr _ _ _ _ τ' ē' sig'
          hSig' hName' hPs hLen hNodup hTx hTk
          (by simpa using ParRed.shift (Γ₁ := [tk, tx]) (Δ := [τret]) hWFD hEff)
          (by simpa using ParRed.shift (Γ₁ := [tr]) (Δ := [τret]) hWFD hRet)
          (hcont τret hFill)
  | raise Γ' sig' eff' P P' ē0 hSig' hName' hLen hNodup hPs hP ih =>
      subst hΓ
      intro ℰ v hEq hNB
      rcases Network.EvalCtx.fill_raise_raise_shape hEq.symm with ⟨rfl, rfl, rfl⟩ | ⟨ℰ₁, rfl, hP1⟩
      · -- the tracked raise IS this one
        obtain ⟨v', rfl⟩ := ParRed.val_to_val hP
        have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
        subst hsig
        refine ⟨[], v', rfl, by simp [Network.EvalCtx.boundHandlers],
          ParRed.effSet_nil_of_isVal hP (by simp [IsVal]), ?_⟩
        intro τret hFill
        have hParA := ParRed.raise (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ) []
          sig' _ (.val v) (.val v') _ hSig' hName' hLen hNodup hPs hP
        have hVar := hFill _ _ (hParA.typed_left)
        simp only [Network.shiftEvalCtx, List.map_nil, Network.EvalCtx.fill_nil]
        refine .sub _ _ _ _ _ ∅ _ (ParRed.refl hVar)
          (Network.TySub.refl Θ _ ?_) ⟨EffSet.empty_subset _, ?_⟩
        · exact (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ _ _ _ _ hVar).1
        · rw [Network.pnEffSet_insert]
          exact Finset.union_subset hPs
            (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ _ _ _ _ hP.typed_left).2
      · have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ := ih rfl hP1 hNB₁
        refine ⟨ℰ' ++ [.raise eff'], v', by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl,
          ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB' h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · intro τret hFill
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .raise _ sig' eff' _ _ _ hSig' hName' hLen hNodup hPs (hcont τret hFill)
  | step Γ' τ' ē' X X₁ X' hX hRed hRest ih =>
      subst hΓ
      intro ℰ v hEq hNB
      cases hRed with
      | compute _ _ hR => exact absurd (hEq ▸ hR) (Network.raise_not_redex hNB)
      | prune q brs brs' _ _ => exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_offer
      | fixUnfold _ _ _ => exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_fix
      | botVar _ _ => exact absurd hEq.symm (Network.EvalCtx.fill_raise_ne_val ℰ _ _ _)
      | handleRet Q hd hSide =>
          obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide
          obtain ⟨ℰ₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_handle_shape hEq.symm
          have hNB₂ : eff ∉ ℰ₂.boundHandlers := fun hm =>
            hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
          obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ :=
            ih rfl (ℰ := ℰ₂ ++ [.appR (.lam hd.retVarTy hd.retBody)])
              (by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl)
              (fun hm => by
                rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                · exact hNB₂ h1
                · simp [Network.EvalCtx.boundHandlers] at h2)
          refine ⟨ℰ', v', hB, hNB', hval, fun τret hFill => ?_⟩
          have hT : Network.TypedN 𝔽 𝔻 Θ (τret :: ∅)
              ((Network.shiftEvalCtx 0 1 (ℰ₂ ++ [Network.Frame.handle hd])).fill
                (.val (.var 0))) τ' ē' := by
            refine raise_fill_typed hWFF hWFD ?_ hFill
            rw [Network.EvalCtx.fill_snoc, ← hQ]
            exact hX
          have hTside : Network.TypedN 𝔽 𝔻 Θ (τret :: ∅)
              ((Network.shiftEvalCtx 0 1 ℰ₂).fill (Exp.val (Network.Val.var 0)))
              hd.retVarTy ē'' :=
            raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
          refine .step _ τ' ē' _ _ _ hT ?_ (hcont τret hFill)
          rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc,
            Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
          have := ProphecyRed.handleRet (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ) (Γ := [τret])
            (ē := ē') ((Network.shiftEvalCtx 0 1 ℰ₂).fill (Exp.val (Network.Val.var 0)))
            (Network.shiftHandler 0 1 hd)
            ⟨ē'', hSub'', by
                cases hd with
                | mk e tx tk be tr br =>
                    simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn,
              by
                cases hd with
                | mk e tx tk be tr br =>
                    simpa [Network.shiftHandler, Network.Handler.retVarTy] using hTside⟩
          cases hd with
          | mk e tx tk be tr br =>
              simpa [Network.shiftHandler, Network.Handler.retVarTy, Network.Handler.retBody]
                using this
      | bottom Q =>
          obtain ⟨ℰ₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
          have hNB₂ : eff ∉ ℰ₂.boundHandlers := fun hm =>
            hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
          obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ :=
            ih rfl (ℰ := ℰ₂ ++ [.appR (.lam .bot (.val .bot))])
              (by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl)
              (fun hm => by
                rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                · exact hNB₂ h1
                · simp [Network.EvalCtx.boundHandlers] at h2)
          refine ⟨ℰ', v', hB, hNB', hval, fun τret hFill => ?_⟩
          have hT : Network.TypedN 𝔽 𝔻 Θ (τret :: ∅)
              ((Network.shiftEvalCtx 0 1 (ℰ₂ ++ [Network.Frame.appR .bot])).fill
                (.val (.var 0))) τ' ē' := by
            refine raise_fill_typed hWFF hWFD ?_ hFill
            rw [Network.EvalCtx.fill_snoc, ← hQ]
            exact hX
          refine .step _ τ' ē' _ _ _ hT ?_ (hcont τret hFill)
          rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc,
            Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
          exact .bottom _
      | commute ℱ B0 R hSide =>
          cases B0 with
          | select p l =>
              exact absurd hEq.symm (by
                intro h'
                obtain ⟨ℰ₃, -, h3⟩ := Network.EvalCtx.fill_raise_frame_shape
                  (ℱ := ℱ) (X := .select p l R) (by simp) (by simpa [Network.DegenerateFrame.fill] using h')
                exact Network.EvalCtx.fill_raise_ne_select h3.symm)
          | offer p l =>
              exact absurd hEq.symm (by
                intro h'
                obtain ⟨ℰ₃, -, h3⟩ := Network.EvalCtx.fill_raise_frame_shape
                  (ℱ := ℱ) (X := .offer p [(l, R)]) (by simp)
                  (by simpa [Network.DegenerateFrame.fill] using h')
                exact Network.EvalCtx.fill_raise_ne_offer h3.symm)
          | lamapp t Q =>
              simp only [Network.DegenerateFrame.fill] at hEq ⊢
              obtain ⟨ℰ₃, rfl, h3⟩ := Network.EvalCtx.fill_raise_frame_shape
                (ℱ := ℱ) (X := .app (.val (.lam t R)) Q) (by simp) hEq.symm
              obtain ⟨ℰ₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape h3.symm
              have hNB₂ : eff ∉ ℰ₂.boundHandlers := fun hm =>
                hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl
                  ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))))
              obtain ⟨ℰ', v', hB, hNB', hval, hcont⟩ :=
                ih rfl (ℰ := ℰ₂ ++ [.appR (.lam t ((Network.shiftFrame 0 1 ℱ).fill R))])
                  (by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl)
                  (fun hm => by
                    rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                    · exact hNB₂ h1
                    · simp [Network.EvalCtx.boundHandlers] at h2)
              refine ⟨ℰ', v', hB, hNB', hval, fun τret hFill => ?_⟩
              -- the same `commute`, one binder deeper (as in `ParRedInt.raise_inv`)
              have hT : Network.TypedN 𝔽 𝔻 Θ (τret :: ∅)
                  ((Network.shiftEvalCtx 0 1
                    (ℰ₂ ++ [Network.Frame.appR (.lam t R)] ++ [ℱ])).fill
                      (.val (.var 0))) τ' ē' := by
                refine raise_fill_typed hWFF hWFD ?_ hFill
                rw [Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc, ← hQ]
                exact hX
              have hSC : Network.shiftExp 1 1 ((Network.shiftFrame 0 1 ℱ).fill R)
                  = (Network.shiftFrame 0 1 (Network.shiftFrame 0 1 ℱ)).fill
                      (Network.shiftExp 1 1 R) := by
                rw [Network.shiftExp_frame_fill]
                have hC := Network.shift_comm_frame 0 1 1 0 ℱ
                simp only [Nat.zero_add, Nat.add_zero] at hC
                rw [hC]
              have hCom : ProphecyRed 𝔽 𝔻 Θ [τret] ē'
                  ((Network.shiftFrame 0 1 ℱ).fill
                    ((Network.DegenerateFrame.lamapp t
                      ((Network.shiftEvalCtx 0 1 ℰ₂).fill (.val (.var 0)))).fill
                        (Network.shiftExp 1 1 R)))
                  ((Network.DegenerateFrame.lamapp t
                    ((Network.shiftEvalCtx 0 1 ℰ₂).fill (.val (.var 0)))).fill
                      ((Network.shiftFrame 0 1 (Network.shiftFrame 0 1 ℱ)).fill
                        (Network.shiftExp 1 1 R))) := by
                refine ProphecyRed.commute (Network.shiftFrame 0 1 ℱ)
                  (Network.DegenerateFrame.lamapp t
                    ((Network.shiftEvalCtx 0 1 ℰ₂).fill (.val (.var 0))))
                  (Network.shiftExp 1 1 R) ?_
                rintro H hFrEq t' Q' hBEq
                simp only [Network.DegenerateFrame.lamapp.injEq] at hBEq
                obtain ⟨rfl, rfl⟩ := hBEq
                cases ℱ with
                | handle H₀ =>
                    simp only [Network.shiftFrame, Network.Frame.handle.injEq] at hFrEq
                    subst hFrEq
                    obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide H₀ rfl t Q rfl
                    refine ⟨ē'', hSub'', ?_, ?_⟩
                    · cases H₀ with
                      | mk e tx tk be tr br =>
                          simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn
                    · exact raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
                | appL _ => simp [Network.shiftFrame] at hFrEq
                | appR _ => simp [Network.shiftFrame] at hFrEq
                | ite _ _ => simp [Network.shiftFrame] at hFrEq
                | raise _ => simp [Network.shiftFrame] at hFrEq
              refine .step _ τ' ē' _ _ _ hT ?_ (hcont τret hFill)
              simp only [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
              show ProphecyRed 𝔽 𝔻 Θ [τret] ē'
                  ((Network.shiftFrame 0 1 ℱ).fill
                    (Exp.app (Exp.val (Network.Val.lam t (Network.shiftExp 1 1 R)))
                      ((Network.shiftEvalCtx 0 1 ℰ₂).fill (Exp.val (Network.Val.var 0)))))
                  (Exp.app (Exp.val (Network.Val.lam t
                      (Network.shiftExp 1 1 ((Network.shiftFrame 0 1 ℱ).fill R))))
                    ((Network.shiftEvalCtx 0 1 ℰ₂).fill (Exp.val (Network.Val.var 0))))
              rw [hSC]
              exact hCom

/-- `ParRed.val_domain_swap` with the second typing on the SOURCE: re-index a
value's parallel step at a domain the source can take.  Needed when the argument
of an application is the `recv` redex itself, and the received constant fixes the
domain of the function the source applies. -/
theorem ParRed.val_domain_swap_src (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {v v' : Network.Val} {A A' B B' : Ty} {ē ē' : EffSet}
    (h : ParRed 𝔽 𝔻 Θ [] (.arrow A ē B) ∅ (.val v) (.val v'))
    (h2 : TypedN 𝔽 𝔻 Θ [] (.val v) (.arrow A' ē' B') ∅) :
    ParRed 𝔽 𝔻 Θ [] (.arrow A' ē B) ∅ (.val v) (.val v') := by
  have h1 := h.typed_left
  cases v with
  | var i => exact absurd h2 (fun hv => var_not_typed hv (by simp))
  | const c => exact absurd (TySub.bool_left (inv_const h2) rfl) (by simp)
  | lam t b =>
      obtain ⟨b', τb, ēb, hv', hBody, hSub1⟩ := ParRed.val_source_lam h
      simp only [Exp.val.injEq] at hv'
      subst hv'
      obtain ⟨_τ2, _ē2, hPn2, -, hSub2⟩ := inv_lam_pn h2
      obtain ⟨_a1, _b1, _c1, hEq1, -, hCod1, hEff1⟩ := Network.TySub.inv_arrow_left hSub1
      obtain ⟨_a2, _b2, _c2, hEq2, hDom2, -, -⟩ := Network.TySub.inv_arrow_left hSub2
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq2
      have hPnB := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ _ _ _ _ (hBody.typed_left)
      have hPnT : Network.pnTy t ⊆ Θ := fun x hx => hPn2 (by
        simp only [Network.pnTy, Finset.mem_union]; tauto)
      have hPn : Network.pnTy (.arrow t ēb τb) ⊆ Θ :=
        Finset.union_subset (Finset.union_subset hPnT hPnB.1) hPnB.2
      exact .sub _ _ _ (.arrow t ēb τb) _ ∅ ∅ (.abs [] t τb ēb b b' hBody hPn)
        (.arrow A' t τb B ēb ē hDom2 hCod1 hEff1) ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩
  | send p =>
      have e := h.val_source_rigid (by simp) (by simp)
      simp only [Exp.val.injEq] at e
      subst e
      exact ParRed.refl (val_arrow_domain_swap hWFF hWFD h1 h2)
  | recv p =>
      have e := h.val_source_rigid (by simp) (by simp)
      simp only [Exp.val.injEq] at e
      subst e
      exact ParRed.refl (val_arrow_domain_swap hWFF hWFD h1 h2)
  | bot =>
      have e := h.val_source_rigid (by simp) (by simp)
      simp only [Exp.val.injEq] at e
      subst e
      exact ParRed.refl (val_arrow_domain_swap hWFF hWFD h1 h2)

-- ═══ Congruence of `⇝*` through evaluation frames ═══════════════════════════
-- (the frame cases of `ParRed.toStar`, with the pieces supplied separately)

theorem star_app (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {A A' B B' : Exp} {t τ' : Ty} {ē : EffSet}
    (hA : ProphecyProcRedStar 𝔽 𝔻 Θ Γ (.arrow t ē τ') ē A A')
    (hB : ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē B B')
    (hTA : TypedN 𝔽 𝔻 Θ Γ A (.arrow t ē τ') ē) (hTB : TypedN 𝔽 𝔻 Θ Γ B t ē) :
    ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ' ē (.app A B) (.app A' B') := by
  have hTA' := preservation_prophecy_star hWFF hWFD hA hTA
  have hPn := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ τ' ē
    (Network.TypedN.app Θ Γ A B t τ' ē hTA hTB)
  have s1 := ProphecyProcRedStar.under hWFF hWFD (.frame (.appL B) .hole)
    (.frame Γ (Network.Frame.appL B) .hole _ _ _ _ _ _ (.hole _ _ _)
      (Network.TypedEC.appL [] B t τ' τ' ē ē hTB (.empty _ _ hPn.1 hPn.2)))
    (by simpa [Network.Context.tyCtx] using hA)
  have s2 := ProphecyProcRedStar.under hWFF hWFD (.appR A' .hole)
    (.appR Γ A' .hole t t τ' ē ē hTA' (.hole _ _ _))
    (by simpa [Network.Context.tyCtx] using hB)
  have s1' : ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ' ē (.app A B) (.app A' B) := by
    simpa [Network.Context.fill, Network.Frame.fill] using s1
  have s2' : ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ' ē (.app A' B) (.app A' B') := by
    simpa [Network.Context.fill] using s2
  exact s1'.trans s2'

theorem star_appBot (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {A A' B B' : Exp} {ē : EffSet}
    (hA : ProphecyProcRedStar 𝔽 𝔻 Θ Γ .bot ē A A')
    (hB : ProphecyProcRedStar 𝔽 𝔻 Θ Γ .bot ē B B')
    (hTA : TypedN 𝔽 𝔻 Θ Γ A .bot ē) (hTB : TypedN 𝔽 𝔻 Θ Γ B .bot ē) :
    ProphecyProcRedStar 𝔽 𝔻 Θ Γ .bot ē (.app A B) (.app A' B') := by
  have hTA' := preservation_prophecy_star hWFF hWFD hA hTA
  have hPn := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ .bot ē
    (Network.TypedN.appBot Θ Γ A B ē hTA hTB)
  have s1 := ProphecyProcRedStar.under hWFF hWFD (.frame (.appL B) .hole)
    (.frame Γ (Network.Frame.appL B) .hole _ _ _ _ _ _ (.hole _ _ _)
      (Network.TypedEC.appLBot [] B .bot ē ē hTB (.empty _ _ hPn.1 hPn.2)))
    (by simpa [Network.Context.tyCtx] using hA)
  have s2 := ProphecyProcRedStar.under hWFF hWFD (.appR A' .hole)
    (.appRBot Γ A' .hole .bot ē ē hTA' (.hole _ _ _))
    (by simpa [Network.Context.tyCtx] using hB)
  have s1' : ProphecyProcRedStar 𝔽 𝔻 Θ Γ .bot ē (.app A B) (.app A' B) := by
    simpa [Network.Context.fill, Network.Frame.fill] using s1
  have s2' : ProphecyProcRedStar 𝔽 𝔻 Θ Γ .bot ē (.app A' B) (.app A' B') := by
    simpa [Network.Context.fill] using s2
  exact s1'.trans s2'

theorem star_ite (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {C C' A A' B B' : Exp} {t : Ty} {ē : EffSet}
    (hC : ProphecyProcRedStar 𝔽 𝔻 Θ Γ .bool ē C C')
    (hA : ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē A A')
    (hB : ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē B B')
    (hTC : TypedN 𝔽 𝔻 Θ Γ C .bool ē)
    (hTA : TypedN 𝔽 𝔻 Θ Γ A t ē) (hTB : TypedN 𝔽 𝔻 Θ Γ B t ē) :
    ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē (.ite C A B) (.ite C' A' B') := by
  have hTC' := preservation_prophecy_star hWFF hWFD hC hTC
  have hTA' := preservation_prophecy_star hWFF hWFD hA hTA
  have hPn := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ t ē
    (Network.TypedN.ite Θ Γ C A B t ē hTC hTA hTB)
  have s1 := ProphecyProcRedStar.under hWFF hWFD (.frame (.ite A B) .hole)
    (.frame Γ (Network.Frame.ite A B) .hole _ _ _ _ _ _ (.hole _ _ _)
      (Network.TypedEC.ite [] A B t t ē ē hTA hTB (.empty _ _ hPn.1 hPn.2)))
    (by simpa [Network.Context.tyCtx] using hC)
  have s2 := ProphecyProcRedStar.under hWFF hWFD (.ifThen C' .hole B)
    (.ifThen Γ C' B .hole t t ē ē hTC' hTB (.hole _ _ _))
    (by simpa [Network.Context.tyCtx] using hA)
  have s3 := ProphecyProcRedStar.under hWFF hWFD (.ifElse C' A' .hole)
    (.ifElse Γ C' A' .hole t t ē ē hTC' hTA' (.hole _ _ _))
    (by simpa [Network.Context.tyCtx] using hB)
  have s1' : ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē (.ite C A B) (.ite C' A B) := by
    simpa [Network.Context.fill, Network.Frame.fill] using s1
  have s2' : ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē (.ite C' A B) (.ite C' A' B) := by
    simpa [Network.Context.fill] using s2
  have s3' : ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē (.ite C' A' B) (.ite C' A' B') := by
    simpa [Network.Context.fill] using s3
  exact (s1'.trans s2').trans s3'

theorem star_raise (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {sig : Network.EffSig} {eff : Effect} {A A' : Exp}
    (hSig : sig ∈ 𝔽) (hName : sig.name = eff.name)
    (hLen : sig.params.length = eff.params.length) (hNodup : eff.params.Nodup)
    (hPs : eff.params.toFinset ⊆ Θ)
    {ē : EffSet}
    (hA : ProphecyProcRedStar 𝔽 𝔻 Θ Γ
      (Network.substPNamesTy sig.params eff.params sig.argType) ē A A')
    (hT : TypedN 𝔽 𝔻 Θ Γ A (Network.substPNamesTy sig.params eff.params sig.argType) ē) :
    ProphecyProcRedStar 𝔽 𝔻 Θ Γ (Network.substPNamesTy sig.params eff.params sig.retType)
      (insert eff ē) (.raise eff A) (.raise eff A') := by
  have hPn := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ _ _
    (Network.TypedN.raise Θ Γ sig eff A _ hSig hName hLen hNodup hPs hT)
  have hU := ProphecyProcRedStar.under hWFF hWFD (.frame (.raise eff) .hole)
    (.frame Γ (Network.Frame.raise eff) .hole _ _ _ _ _ _ (.hole _ _ _)
      (Network.TypedEC.raise [] _ _ _ sig eff hSig hName hLen hNodup hPs
        (.empty _ _ hPn.1 hPn.2)))
    (by simpa [Network.Context.tyCtx] using hA)
  simpa [Network.Context.fill, Network.Frame.fill] using hU

theorem star_handle (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {qs : List PName} {Pb Pb' : Exp}
    {eff : Effect} {tx tk tr : Ty} {eb eb' rb rb' : Exp}
    {t : Ty} {ē : EffSet} {sig : Network.EffSig}
    (hSig : sig ∈ 𝔽) (hName : sig.name = eff.name) (hPs : sig.params = qs)
    (hLen : eff.params.length = qs.length) (hNodup : eff.params.Nodup)
    (hTx : tx = Network.substPNamesTy qs eff.params sig.argType)
    (hTk : tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ē t)
    (hB : ProphecyProcRedStar 𝔽 𝔻 Θ Γ tr (insert eff ē) Pb Pb')
    (hE : ProphecyProcRedStar 𝔽 𝔻 Θ (tk :: tx :: Γ) t ē eb eb')
    (hR : ProphecyProcRedStar 𝔽 𝔻 Θ (tr :: Γ) t ē rb rb')
    (hTb : TypedN 𝔽 𝔻 Θ Γ Pb tr (insert eff ē))
    (hTeb : TypedN 𝔽 𝔻 Θ (tk :: tx :: Γ) eb t ē)
    (hTrb : TypedN 𝔽 𝔻 Θ (tr :: Γ) rb t ē) :
    ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē
      (.handle Pb (.mk eff tx tk eb tr rb)) (.handle Pb' (.mk eff tx tk eb' tr rb')) := by
  have hΘ := Network.TypedN.handle_params_subset hWFF hWFD hTb
  have hTb' := preservation_prophecy_star hWFF hWFD hB hTb
  have hTeb' := preservation_prophecy_star hWFF hWFD hE hTeb
  have hPn := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ t ē
    (Network.TypedN.handle_qs Θ Γ qs Pb (.mk eff tx tk eb tr rb) t ē sig
      hSig hName hPs hLen hNodup hTx hTk hTeb hTrb hTb)
  have hPnRet : Network.pnTy tr ⊆ Θ :=
    (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ tr (insert eff ē) hTb).1
  have s1 := ProphecyProcRedStar.under hWFF hWFD
    (.frame (.handle (.mk eff tx tk eb tr rb)) .hole)
    (.frame Γ (Network.Frame.handle (.mk eff tx tk eb tr rb)) .hole _ _ _ _ _ _
      (.hole _ _ _)
      (Network.TypedEC.handle_qs [] (.mk eff tx tk eb tr rb) t t ē ē qs sig
        hSig hName hPs hLen hNodup hTx hTk hΘ hPnRet hTeb hTrb (.empty _ _ hPn.1 hPn.2)))
    (by simpa [Network.Context.tyCtx] using hB)
  have s2 := ProphecyProcRedStar.under hWFF hWFD
    (.handle Pb' (.handler eff tx tk .hole tr rb))
    (.handleEff_qs Γ Pb' eff tx tk tr .hole rb t t ē ē qs sig
      hSig hName hPs hLen hNodup hTx hTk (.hole _ _ _) hTrb hTb')
    (by simpa [Network.Context.tyCtx] using hE)
  have s3 := ProphecyProcRedStar.under hWFF hWFD
    (.handle Pb' (.return_ eff tx tk eb' tr .hole))
    (.handleRet_qs Γ Pb' eff tx tk tr eb' .hole t t ē ē qs sig
      hSig hName hPs hLen hNodup hTx hTk hTeb' (.hole _ _ _) hTb')
    (by simpa [Network.Context.tyCtx] using hR)
  have s1' : ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē
      (.handle Pb (.mk eff tx tk eb tr rb)) (.handle Pb' (.mk eff tx tk eb tr rb)) := by
    simpa [Network.Context.fill, Network.Frame.fill] using s1
  have s2' : ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē
      (.handle Pb' (.mk eff tx tk eb tr rb)) (.handle Pb' (.mk eff tx tk eb' tr rb)) := by
    simpa [Network.Context.fill, Network.HdlContext.fill] using s2
  have s3' : ProphecyProcRedStar 𝔽 𝔻 Θ Γ t ē
      (.handle Pb' (.mk eff tx tk eb' tr rb)) (.handle Pb' (.mk eff tx tk eb' tr rb')) := by
    simpa [Network.Context.fill, Network.HdlContext.fill] using s3
  exact (s1'.trans s2').trans s3'

end Prophecy
end Choreff
