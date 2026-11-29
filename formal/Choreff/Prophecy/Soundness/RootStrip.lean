import Choreff.Prophecy.Soundness.OfferTrack

/-!
# Root rules against real steps

Recursive offers (`FixTrack`) and `root_strip` (forward Lemma R).
-/

namespace Choreff
open Network (Exp Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : Network.PCtx}

/-- Where a recursive offer in evaluation position goes: it stays (same labels), or it
has been unrolled into a plain offer (labels only dropped, by later prunes). -/
def FixTrack (P : Exp) (q : PName) (brs : List (BrLabel × Exp)) : Prop :=
  (∃ ℰ t brs', P = Network.EvalCtx.fill ℰ (.fix t q brs') ∧
    brs'.map Prod.fst = brs.map Prod.fst) ∨
  (∃ ℰ brs', P = Network.EvalCtx.fill ℰ (.offer q brs') ∧
    (brs'.map Prod.fst).Sublist (brs.map Prod.fst))

theorem FixTrack.frame {P : Exp} {q : PName} {brs : List (BrLabel × Exp)} (ℱ : Network.Frame)
    (h : FixTrack P q brs) : FixTrack (ℱ.fill P) q brs := by
  rcases h with ⟨ℰ, t, brs', rfl, hl⟩ | ⟨ℰ, brs', rfl, hl⟩
  · exact Or.inl ⟨ℰ ++ [ℱ], t, brs', (Network.EvalCtx.fill_snoc _ _ _).symm, hl⟩
  · exact Or.inr ⟨ℰ ++ [ℱ], brs', (Network.EvalCtx.fill_snoc _ _ _).symm, hl⟩

theorem substBrs_labels (i : Nat) (v : Network.Val) (brs : List (BrLabel × Exp)) :
    (Network.substBrs i v brs).map Prod.fst = brs.map Prod.fst := by
  rw [Network.substBrs_eq_map, List.map_map]; rfl

/-- One root rule on a term with a recursive offer in evaluation position. -/
theorem ProphecyRed.fix_track {Γ : Network.TyCtx} {ē : EffSet} {P P' : Exp}
    (h : ProphecyRed 𝔽 𝔻 Θ Γ ē P P') :
    ∀ ℰ t q brs, P = Network.EvalCtx.fill ℰ (.fix t q brs) → FixTrack P' q brs := by
  intro ℰ t q brs hP
  cases h with
  | compute R R' hRed => exact absurd hP (ProcRed.silent_ne_fix_fill hRed)
  | prune q' b b' _ _ =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | fixUnfold t' q' b =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp only [Network.EvalCtx.fill_nil, Exp.fix.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        refine Or.inr ⟨[], Network.substBrs 0
          (.lam .bot (Network.shiftExp 0 1 (.fix t' q' b))) b,
          by simp [Network.substExp, Network.EvalCtx.fill_nil], ?_⟩
        rw [substBrs_labels]
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | botVar _ _ => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_fix_not_isVal
  | bottom P0 =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_fix_appR hP.symm
      exact Or.inl ⟨rest ++ [.appR (.lam .bot (.val .bot))], t, brs,
        by rw [Network.EvalCtx.fill_snoc]; rfl, rfl⟩
  | handleRet Q hd hSide =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP; simp at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' <;> simp only [Network.Frame.fill, Exp.handle.injEq, reduceCtorEq] at hP
        obtain ⟨hQ, rfl⟩ := hP
        exact Or.inl ⟨rest ++ [.appR (.lam hd.retVarTy hd.retBody)], t, brs,
          by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, rfl⟩
  | commute ℱ B R hSide =>
      have hBnv : ∀ w, B.fill R ≠ .val w := by cases B <;> simp [Network.DegenerateFrame.fill]
      obtain ⟨rest, rfl, hR⟩ := EvalCtx.fill_fix_frame hP.symm hBnv
      cases B with
      | select p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', ℱ', rfl⟩
          · simp [Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases ℱ' <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | offer p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', ℱ', rfl⟩
          · simp [Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases ℱ' <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | lamapp t' Q =>
          simp only [Network.DegenerateFrame.fill] at hR
          obtain ⟨rest', rfl, rfl⟩ := EvalCtx.fill_fix_appR hR.symm
          refine Or.inl ⟨rest' ++ [.appR (.lam t' ((Network.shiftFrame 0 1 ℱ).fill R))], t, brs,
            ?_, rfl⟩
          simp [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount, Network.EvalCtx.fill_snoc,
            Network.Frame.fill]

/-- A parallel step on a term with a recursive offer in evaluation position. -/
theorem ParRed.fix_track {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    (h : ParRed 𝔽 𝔻 Θ Γ τ ē P P') :
    ∀ ℰ t q brs, P = Network.EvalCtx.fill ℰ (.fix t q brs) → FixTrack P' q brs := by
  induction h with
  | bot | var | const | send | recv | abs =>
      intro ℰ t q brs hP
      exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_fix_not_isVal
  | call | choose | offer =>
      intro ℰ t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | fix Γ' τk t' ē' p b b' hk hPn hp hNe hLbl _ _ =>
      intro ℰ t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp only [Network.EvalCtx.fill_nil, Exp.fix.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        exact Or.inl ⟨[], τk, b', rfl, (labels_eq_of_pointwise hLbl).symm⟩
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | step Γ' τ' ē' A A₁ A' hA hRed hRest ih =>
      intro ℰ t q brs hP
      rcases ProphecyRed.fix_track hRed ℰ t q brs hP with
        ⟨ℰ₁, t₁, brs₁, hA₁, hl₁⟩ | ⟨ℰ₁, brs₁, hA₁, hl₁⟩
      · rcases ih ℰ₁ t₁ q brs₁ hA₁ with ⟨ℰ₂, t₂, brs₂, hA', hl₂⟩ | ⟨ℰ₂, brs₂, hA', hl₂⟩
        · exact Or.inl ⟨ℰ₂, t₂, brs₂, hA', hl₂.trans hl₁⟩
        · exact Or.inr ⟨ℰ₂, brs₂, hA', hl₁ ▸ hl₂⟩
      · obtain ⟨ℰ₂, brs₂, hA', hl₂⟩ := hRest.offer_track ℰ₁ q brs₁ hA₁
        exact Or.inr ⟨ℰ₂, brs₂, hA', hl₂.trans hl₁⟩
  | app Γ' P1 P1' P2 P2' _ _ ē' h1 h2 ih1 ih2
  | appBot Γ' P1 P1' P2 P2' ē' h1 h2 ih1 ih2 =>
      intro ℰ t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | appL Q =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            exact (ih1 rest t q brs rfl).frame (.appL P2')
        | appR u =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            exact (ih2 rest t q brs rfl).frame (.appR u')
        | _ => simp [Network.Frame.fill] at hP
  | ite Γ' Pc Pc' P1 P1' P2 P2' t' ē' hc h1 h2 ihc =>
      intro ℰ t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | ite A B =>
            simp only [Network.Frame.fill, Exp.ite.injEq] at hP
            obtain ⟨rfl, rfl, rfl⟩ := hP
            exact (ihc rest t q brs rfl).frame (.ite P1' P2')
        | _ => simp [Network.Frame.fill] at hP
  | handle Γ' Pb Pb' eff tx tk tr eb eb' rb rb' t' ē' sig _ _ _ _ _ _ _ _ _ _ _ ihBody =>
      intro ℰ t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | handle hd =>
            simp only [Network.Frame.fill, Exp.handle.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            exact (ihBody rest t q brs rfl).frame (.handle (.mk eff tx tk eb' tr rb'))
        | _ => simp [Network.Frame.fill] at hP
  | raise Γ' sig eff A A' _ _ _ _ _ _ _ ih =>
      intro ℰ t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | raise e =>
            simp only [Network.Frame.fill, Exp.raise.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            exact (ih rest t q brs rfl).frame (.raise eff)
        | _ => simp [Network.Frame.fill] at hP

/-- A failure persists along a parallel step. -/
theorem OfferFail.par {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {a : Network.Action}
    {P P' : Exp} (hF : OfferFail a P) (h : ParRed 𝔽 𝔻 Θ Γ τ ē P P') : OfferFail a P' := by
  obtain ⟨q, l, ℰ, brs, rfl, rfl, hl⟩ := hF
  obtain ⟨ℰ', brs', rfl, hs⟩ := h.offer_track ℰ q brs rfl
  exact ⟨q, l, ℰ', brs', rfl, rfl, fun hm => hl (hs.subset hm)⟩

/-- A term whose fireable offer is a plain offer with distinct labels. -/
theorem OfferNodup.of_offer {ℰ : Network.EvalCtx} {q : PName} {brs : List (BrLabel × Exp)}
    (h : (brs.map Prod.fst).Nodup) : OfferNodup (Network.EvalCtx.fill ℰ (.offer q brs)) :=
  ⟨fun ℰ' q' brs' hEq => by
    obtain ⟨-, rfl⟩ := EvalCtx.offer_decomp_unique hEq.symm; exact h,
   fun ℰ' t q' brs' hEq => absurd hEq EvalCtx.fill_offer_ne_fill_fix⟩

/-- Distinct labels follow a tracked recursive offer. -/
theorem OfferNodup.of_track {P P' : Exp} {ℰ : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Exp)}
    (hN : OfferNodup P) (hP : P = Network.EvalCtx.fill ℰ (.fix t q brs))
    (hT : FixTrack P' q brs) : OfferNodup P' := by
  have hnd := hN.2 ℰ t q brs hP
  rcases hT with ⟨ℰ', t', brs', rfl, hl⟩ | ⟨ℰ', brs', rfl, hl⟩
  · refine ⟨fun c q' b hEq => absurd hEq.symm EvalCtx.fill_offer_ne_fill_fix, ?_⟩
    intro c t'' q' b hEq
    obtain ⟨-, rfl⟩ := EvalCtx.fix_decomp_unique hEq.symm
    rw [hl]; exact hnd
  · exact OfferNodup.of_offer (hl.nodup hnd)

/-- Distinct labels persist along a parallel step — for the offer the real step
fires, which is the only one `ParRed.strip` asks about. -/
theorem OfferNodup.par {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    {ℰ : Network.EvalCtx} {q : PName} {brs : List (BrLabel × Exp)}
    (hN : OfferNodup P) (hP : P = Network.EvalCtx.fill ℰ (.offer q brs))
    (h : ParRed 𝔽 𝔻 Θ Γ τ ē P P') : OfferNodup P' := by
  obtain ⟨ℰ', brs', rfl, hs⟩ := h.offer_track ℰ q brs hP
  exact OfferNodup.of_offer (hs.nodup (hN.1 ℰ q brs hP))

-- ═══ Root rules against a real step ═════════════════════════════════════════

/-- A step of `f[X]`, `X` not a value: inside `X`, or a root contraction. -/
theorem ProcStep.frame_decomp {ℱ : Network.Frame} {X Y : Exp} {a : Network.Action}
    (h : Network.ProcStep 𝔽 𝔻 (ℱ.fill X) a Y) (hX : ¬ IsVal X) :
    (∃ X₁, Y = ℱ.fill X₁ ∧ Network.ProcStep 𝔽 𝔻 X a X₁) ∨
      Network.ProcRed 𝔽 𝔻 (ℱ.fill X) a Y := by
  cases ℱ with
  | appL Q =>
      rcases ProcStep.app_decomp h with ⟨A₁, rfl, hA⟩ | ⟨-, -, -, hV⟩ | ⟨-, hV, -⟩
      · exact Or.inl ⟨A₁, rfl, hA⟩
      · exact absurd hV hX
      · exact absurd hV hX
  | appR u =>
      rcases ProcStep.app_decomp h with ⟨A₁, -, hA⟩ | ⟨B₁, rfl, hB, -⟩ | ⟨-, -, hV⟩
      · exact absurd hA (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · exact Or.inl ⟨B₁, rfl, hB⟩
      · exact absurd hV hX
  | ite Pt Pe =>
      rcases ProcStep.ite_decomp h with ⟨C₁, rfl, hC⟩ | ⟨-, hV⟩
      · exact Or.inl ⟨C₁, rfl, hC⟩
      · exact absurd hV hX
  | handle hd =>
      rcases ProcStep.handle_decomp h with ⟨A₁, rfl, hA⟩ | hRed
      · exact Or.inl ⟨A₁, rfl, hA⟩
      · exact Or.inr hRed
  | raise e =>
      obtain ⟨A₁, rfl, hA⟩ := ProcStep.raise_decomp h
      exact Or.inl ⟨A₁, rfl, hA⟩

/-- A root contraction of `f[X]`, `X` not a value, is a `p-handle` catching a raise
in `X`. -/
theorem ProcRed.frame_root {ℱ : Network.Frame} {X Y : Exp} {a : Network.Action}
    (h : Network.ProcRed 𝔽 𝔻 (ℱ.fill X) a Y) (hX : ¬ IsVal X) :
    ∃ hd ℰ v, ℱ = .handle hd ∧ X = Network.EvalCtx.fill ℰ (.raise hd.eff (.val v)) ∧
      hd.eff ∉ Network.EvalCtx.boundHandlers ℰ := by
  generalize hS : ℱ.fill X = S at h
  cases h with
  | pHandle ℰ hd v sig hNB _ _ =>
      cases ℱ <;> simp only [Network.Frame.fill, Exp.handle.injEq, reduceCtorEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      exact ⟨_, ℰ, v, rfl, rfl, hNB⟩
  | _ =>
      exfalso
      cases ℱ <;> simp only [Network.Frame.fill, Exp.app.injEq, Exp.ite.injEq,
        Exp.handle.injEq, reduceCtorEq] at hS
      all_goals first
        | exact hX (by rw [hS.1]; simp [IsVal])
        | exact hX (by rw [hS.2]; simp [IsVal])

/-- The typing of a stepped argument, recovered at any type the original had below
the `λ`'s domain — the retyping `ncStep_postpone_label` does inline. -/
theorem arg_step_typed (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {t σ : Ty} {ρ : EffSet} {R Q Q₁ : Exp} {a : Network.Action}
    (hApp : TypedN 𝔽 𝔻 Θ [] (.app (.val (.lam t R)) Q₁) σ ρ)
    (hQ₁ : Network.ProcStep 𝔽 𝔻 Q a Q₁) :
    ∀ (ρ' : EffSet) (s : Ty), Network.TySub Θ s t →
      TypedN 𝔽 𝔻 Θ [] Q s ρ' → TypedN 𝔽 𝔻 Θ [] Q₁ s ρ' := by
  obtain ⟨t'', hFun'', hArg''⟩ := Network.TypedN.inv_app_val 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hApp
  obtain ⟨_ē3, _τ3, hSubL, -⟩ := Network.TypedN.inv_lam 𝔽 𝔻 Θ [] _ _ _ _ hFun''
  obtain ⟨_a, _b, _c, hEq, hDomT, -, -⟩ := Network.TySub.inv_arrow_left hSubL
  obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
  intro ρ' s hst hQs
  rcases step_result_typed hWFF hWFD hQs hQ₁ hArg'' with hOk | ⟨q, c, rfl, rfl⟩
  · exact hOk
  · have hc := TySub.bool_left (inv_const hArg'') rfl
    subst hc
    have htb := TySub.bool_left hDomT rfl
    subst htb
    have hsb := TySub.bool_right hst rfl
    subst hsb
    have hPnρ := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hQs).2
    exact .sub Θ [] _ _ _ ∅ ρ' (.const Θ [] c) (Network.TySub.bool)
      ⟨EffSet.empty_subset _, hPnρ⟩

/-- Forward Lemma R: a root prophecy rule against a real step anywhere in the
term.  Either the rule *was* the real step (a root `compute`), or after the real
step the rule fires again (or has become a no-op), or the rule pruned the label
the real step fires. -/
theorem root_strip (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P P' P₁ : Exp} {a : Network.Action}
    (hP : TypedN 𝔽 𝔻 Θ [] P τ ē)
    (hRed : ProphecyRed 𝔽 𝔻 Θ [] ē P P')
    (hStep : Network.ProcStep 𝔽 𝔻 P a P₁)
    (hP₁ : TypedN 𝔽 𝔻 Θ [] P₁ τ ē)
    (hNodup : ∀ q l, a = .offer q l → OfferNodup P) :
    (a = .ε ∧ P₁ = P') ∨
    (∃ P₁', Network.ProcStep 𝔽 𝔻 P' a P₁' ∧
      (P₁' = P₁ ∨ ProphecyRed 𝔽 𝔻 Θ [] ē P₁ P₁')) ∨
    OfferFail a P' := by
  cases hRed with
  | compute R R' hRed => exact Or.inl (ProcStep.root_silent_det hWFF hWFD hRed hStep)
  | botVar _ _ => exact absurd hStep (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
  | fixUnfold t q brs =>
      -- the unrolled offer fires the same branch to the same term
      have hR := ProcStep.fix_red hStep
      cases hR with
      | fixOffer _ _ l _ b hmem =>
          refine Or.inr (Or.inl ⟨_, .step _ _ [] _ (.offer q l _ _ ?_), Or.inl rfl⟩)
          simp only [Network.substBrs_eq_map]
          exact List.mem_map.mpr ⟨(l, b), hmem, rfl⟩
  | prune q brs brs' hSub hNe =>
      have hR := ProcStep.offer_red hStep
      cases hR with
      | offer _ l _ _ hmem =>
          by_cases hmem' : (l, P₁) ∈ brs'
          · exact Or.inr (Or.inl ⟨P₁, .step _ _ [] _ (.offer q l brs' P₁ hmem'), Or.inl rfl⟩)
          · refine Or.inr (Or.inr ⟨q, l, [], brs', rfl, rfl, fun hl => ?_⟩)
            obtain ⟨⟨l', X⟩, hX, hl'⟩ := List.mem_map.mp hl
            simp only at hl'
            subst hl'
            have hNd := (hNodup q l' rfl).1 [] q brs rfl
            have := List.inj_on_of_nodup_map hNd (hSub.subset hX) hmem rfl
            exact hmem' (this ▸ hX)
  | handleRet Q hd hSide =>
      obtain ⟨ē', hSub', hNotIn, hQty⟩ := hSide
      rcases ProcStep.handle_decomp hStep with ⟨A₁, rfl, hA₁⟩ | hR
      · -- the step is inside the handled body: the prophecy side steps in its
        -- argument, and the rule fires again
        refine Or.inr (Or.inl ⟨.app (.val (.lam hd.retVarTy hd.retBody)) A₁, ?_, Or.inr ?_⟩)
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame
              (Network.Frame.appR (.lam hd.retVarTy hd.retBody)) hA₁
        · obtain ⟨τ0, ē0, qs, sig, -, -, -, -, -, -, -, -, -, -, -, -, hBody₁⟩ :=
            Network.TypedN.inv_handle 𝔽 𝔻 hWFF hWFD Θ [] A₁ hd τ ē hP₁
          refine .handleRet A₁ hd ⟨ē', hSub', hNotIn, ?_⟩
          rcases step_result_typed hWFF hWFD hQty hA₁ hBody₁ with hOk | ⟨q, c, rfl, hA⟩
          · exact hOk
          · -- the body was a bare `recv` redex: its result is a constant, and the
            -- handled body's type is `Bool`
            have hc := TySub.bool_left (inv_const (hA ▸ hBody₁)) rfl
            have hPnρ := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hQty).2
            rw [hc, hA]
            exact .sub Θ [] _ _ _ ∅ ē' (.const Θ [] c) (Network.TySub.bool)
              ⟨EffSet.empty_subset _, hPnρ⟩
      · cases hR with
        | pReturn hd' w =>
            -- both sides contract to `retBody[w]`
            exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.pApp hd.retVarTy hd.retBody w), Or.inl rfl⟩)
        | pHandle ℰ hd' v sig hNB hSigMem hSigName =>
            -- the body raises the handled effect, which the side condition forbids
            exact absurd (raise_in_effSet hWFF hWFD ℰ hd.eff v hNB hQty) hNotIn
  | bottom Q =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hR, -, hVQ⟩
      · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · refine Or.inr (Or.inl ⟨.app (.val (.lam .bot (.val .bot))) Q₁, ?_, Or.inr (.bottom Q₁)⟩)
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.appR (.lam .bot (.val .bot))) hQ₁
      · match Q, hVQ with
        | .val w, _ =>
            cases hR with
            | pBot =>
                exact Or.inr (Or.inl ⟨.val .bot, .step _ _ [] _ (.pApp .bot (.val .bot) .bot),
                  Or.inl (by simp)⟩)
  | commute ℱ B R hSide =>
      cases B with
      | select p l =>
          simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
            Network.shiftFrame_zero] at hStep ⊢
          rcases ProcStep.frame_decomp hStep (by simp [IsVal]) with ⟨X₁, rfl, hX⟩ | hR
          · have hR := ProcStep.select_red hX
            cases hR
            exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.choice p l _), Or.inl rfl⟩)
          · obtain ⟨hd, ℰ, v, -, hX, -⟩ := ProcRed.frame_root hR (by simp [IsVal])
            exact absurd hX.symm Network.EvalCtx.fill_raise_ne_select
      | offer p l =>
          simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
            Network.shiftFrame_zero] at hStep ⊢
          rcases ProcStep.frame_decomp hStep (by simp [IsVal]) with ⟨X₁, rfl, hX⟩ | hR
          · have hR := ProcStep.offer_red hX
            cases hR with
            | offer _ l' _ _ hmem =>
                simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                obtain ⟨rfl, rfl⟩ := hmem
                exact Or.inr (Or.inl ⟨ℱ.fill X₁,
                  .step _ _ [] _ (.offer p l' [(l', ℱ.fill X₁)] (ℱ.fill X₁) (by simp)),
                  Or.inl rfl⟩)
          · obtain ⟨hd, ℰ, v, -, hX, -⟩ := ProcRed.frame_root hR (by simp [IsVal])
            exact absurd hX.symm Network.EvalCtx.fill_raise_ne_offer
      | lamapp t Q =>
          simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount] at hStep ⊢
          rcases ProcStep.frame_decomp hStep (by simp [IsVal]) with ⟨X₁, rfl, hX⟩ | hR
          · rcases ProcStep.app_decomp hX with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hRX, -, hVQ⟩
            · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
            · -- the step is in the argument; `commute` fires again after it
              refine Or.inr (Or.inl
                ⟨.app (.val (.lam t ((Network.shiftFrame 0 1 ℱ).fill R))) Q₁, ?_, Or.inr ?_⟩)
              · simpa [Network.Frame.fill] using
                  Network.ProcStep.under_frame
                    (Network.Frame.appR (.lam t ((Network.shiftFrame 0 1 ℱ).fill R))) hQ₁
              · refine .commute ℱ (.lamapp t Q₁) R ?_
                rintro H hF t' Q' hB
                simp only [Network.DegenerateFrame.lamapp.injEq] at hB
                obtain ⟨rfl, rfl⟩ := hB
                obtain ⟨ē', hSub', hNotIn, hQty⟩ := hSide H hF t Q rfl
                obtain ⟨σ, ρ, -, hIn⟩ :=
                  Network.TypedN.decompose_fill 𝔽 𝔻 hWFF hWFD Θ [] [ℱ] τ ē _
                    (by simpa [Network.EvalCtx.fill] using hP₁)
                have hPnt := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hQty).1
                exact ⟨ē', hSub', hNotIn,
                  arg_step_typed hWFF hWFD hIn hQ₁ ē' t (Network.TySub.refl Θ t hPnt) hQty⟩
            · -- the argument is a value: both sides β-reduce to the same term
              match Q, hVQ with
              | .val w, _ =>
                  cases hRX with
                  | pApp =>
                      refine Or.inr (Or.inl ⟨_, .step _ _ [] _ (.pApp t _ w), Or.inl ?_⟩)
                      rw [Network.substExp_frame_fill, Network.Frame.subst_shift_self]; rfl
          · -- a handler catching a raise in `(λ x:t. R) Q`: the raise is in `Q`,
            -- which the side condition types without the handled effect
            obtain ⟨hd, ℰ, v, rfl, hX, hNB⟩ := ProcRed.frame_root hR (by simp [IsVal])
            obtain ⟨ℰ₀, rfl, rfl⟩ := Network.EvalCtx.fill_raise_appR_shape hX.symm
            obtain ⟨ē', -, hNotIn, hQty⟩ := hSide hd rfl t _ rfl
            have hNB₀ : hd.eff ∉ Network.EvalCtx.boundHandlers ℰ₀ := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            exact absurd (raise_in_effSet hWFF hWFD ℰ₀ hd.eff v hNB₀ hQty) hNotIn

end Prophecy
end Choreff
