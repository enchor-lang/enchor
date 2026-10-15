import Choreff.Prophecy.Soundness.OfferTrack

/-!
# Root rules against real steps

Recursive offers (`MuTrack`) and `root_strip` (forward Lemma R).
-/

namespace Choreff
open Network (Proc Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

/-- Where a recursive offer in evaluation position goes: it stays (same labels), or it
has been unrolled into a plain offer (labels only dropped, by later prunes). -/
def MuTrack (P : Proc) (q : PName) (brs : List (BrLabel × Proc)) : Prop :=
  (∃ ctx t brs', P = Network.EvalCtx.fill ctx (.mu t (.offer q brs')) ∧
    brs'.map Prod.fst = brs.map Prod.fst) ∨
  (∃ ctx brs', P = Network.EvalCtx.fill ctx (.offer q brs') ∧
    (brs'.map Prod.fst).Sublist (brs.map Prod.fst))

theorem MuTrack.frame {P : Proc} {q : PName} {brs : List (BrLabel × Proc)} (f : Network.Frame)
    (h : MuTrack P q brs) : MuTrack (f.fill P) q brs := by
  rcases h with ⟨ctx, t, brs', rfl, hl⟩ | ⟨ctx, brs', rfl, hl⟩
  · exact Or.inl ⟨ctx ++ [f], t, brs', (Network.EvalCtx.fill_snoc _ _ _).symm, hl⟩
  · exact Or.inr ⟨ctx ++ [f], brs', (Network.EvalCtx.fill_snoc _ _ _).symm, hl⟩

theorem substBrs_labels (i : Nat) (v : Network.Val) (brs : List (BrLabel × Proc)) :
    (Network.substBrs i v brs).map Prod.fst = brs.map Prod.fst := by
  rw [Network.substBrs_eq_map, List.map_map]; rfl

/-- One root rule on a term with a recursive offer in evaluation position. -/
theorem ProphecyRed.mu_track {Γ : Network.TyCtx} {ē : List Effect} {P P' : Proc}
    (h : ProphecyRed FSig D Θ Γ ē P P') :
    ∀ ctx t q brs, P = Network.EvalCtx.fill ctx (.mu t (.offer q brs)) → MuTrack P' q brs := by
  intro ctx t q brs hP
  cases h with
  | compute R R' hRed => exact absurd hP (ProcRed.silent_ne_mu_fill hRed)
  | prune q' b b' _ _ =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | muUnfold t' q' b =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp only [Network.EvalCtx.fill_nil, Proc.mu.injEq, Proc.offer.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        refine Or.inr ⟨[], Network.substBrs 0
          (.lam .bot (Network.shiftProc 0 1 (.mu t' (.offer q' b)))) (Network.substBrs 1 .bot b),
          by simp [Network.substProc, Network.EvalCtx.fill_nil], ?_⟩
        rw [substBrs_labels, substBrs_labels]
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | botVar _ _ => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_mu_not_isVal
  | bottom P0 =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_mu_appR hP.symm
      exact Or.inl ⟨rest ++ [.appR (.lam .bot (.val .bot))], t, brs,
        by rw [Network.EvalCtx.fill_snoc]; rfl, rfl⟩
  | handleRet Q hd hSide =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP; simp at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g <;> simp only [Network.Frame.fill, Proc.handle.injEq, reduceCtorEq] at hP
        obtain ⟨hQ, rfl⟩ := hP
        exact Or.inl ⟨rest ++ [.appR (.lam hd.retVarTy hd.retBody)], t, brs,
          by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, rfl⟩
  | commute F B R hSide =>
      have hBnv : ∀ w, B.fill R ≠ .val w := by cases B <;> simp [Network.DegenerateFrame.fill]
      obtain ⟨rest, rfl, hR⟩ := EvalCtx.fill_mu_frame hP.symm hBnv
      cases B with
      | select p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', g, rfl⟩
          · simp [Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases g <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | offer p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', g, rfl⟩
          · simp [Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases g <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | lamapp t' Q =>
          simp only [Network.DegenerateFrame.fill] at hR
          obtain ⟨rest', rfl, rfl⟩ := EvalCtx.fill_mu_appR hR.symm
          refine Or.inl ⟨rest' ++ [.appR (.lam t' ((Network.shiftFrame 0 1 F).fill R))], t, brs,
            ?_, rfl⟩
          simp [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount, Network.EvalCtx.fill_snoc,
            Network.Frame.fill]

/-- A parallel step on a term with a recursive offer in evaluation position. -/
theorem ParRed.mu_track {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē P P') :
    ∀ ctx t q brs, P = Network.EvalCtx.fill ctx (.mu t (.offer q brs)) → MuTrack P' q brs := by
  induction h with
  | bot | var | const | send | recv | abs | fix =>
      intro ctx t q brs hP
      exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_mu_not_isVal
  | call | choose | offer | muBot =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | mu Γ' τk t' ē' p b b' hk hPn hp hNe hLbl _ _ =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp only [Network.EvalCtx.fill_nil, Proc.mu.injEq, Proc.offer.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        exact Or.inl ⟨[], τk, b', rfl, (labels_eq_of_pointwise hLbl).symm⟩
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | step Γ' τ' ē' A A₁ A' hA hRed hRest ih =>
      intro ctx t q brs hP
      rcases ProphecyRed.mu_track hRed ctx t q brs hP with
        ⟨ctx₁, t₁, brs₁, hA₁, hl₁⟩ | ⟨ctx₁, brs₁, hA₁, hl₁⟩
      · rcases ih ctx₁ t₁ q brs₁ hA₁ with ⟨ctx₂, t₂, brs₂, hA', hl₂⟩ | ⟨ctx₂, brs₂, hA', hl₂⟩
        · exact Or.inl ⟨ctx₂, t₂, brs₂, hA', hl₂.trans hl₁⟩
        · exact Or.inr ⟨ctx₂, brs₂, hA', hl₁ ▸ hl₂⟩
      · obtain ⟨ctx₂, brs₂, hA', hl₂⟩ := hRest.offer_track ctx₁ q brs₁ hA₁
        exact Or.inr ⟨ctx₂, brs₂, hA', hl₂.trans hl₁⟩
  | app Γ' P1 P1' P2 P2' _ _ ē' h1 h2 ih1 ih2
  | appBot Γ' P1 P1' P2 P2' ē' h1 h2 ih1 ih2 =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | appL Q =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            exact (ih1 rest t q brs rfl).frame (.appL P2')
        | appR u =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            exact (ih2 rest t q brs rfl).frame (.appR u')
        | _ => simp [Network.Frame.fill] at hP
  | ite Γ' Pc Pc' P1 P1' P2 P2' t' ē' hc h1 h2 ihc =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | ite A B =>
            simp only [Network.Frame.fill, Proc.ite.injEq] at hP
            obtain ⟨rfl, rfl, rfl⟩ := hP
            exact (ihc rest t q brs rfl).frame (.ite P1' P2')
        | _ => simp [Network.Frame.fill] at hP
  | handle Γ' qs Pb Pb' eff tx tk tr eb eb' rb rb' t' ē' sig
      _ _ _ _ _ _ _ _ _ _ _ _ _ ihBody =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | handle hd =>
            simp only [Network.Frame.fill, Proc.handle.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            exact (ihBody rest t q brs rfl).frame (.handle (.mk eff tx tk eb' tr rb'))
        | _ => simp [Network.Frame.fill] at hP
  | raise Γ' sig eff A A' _ _ _ _ _ _ ih =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | raise e =>
            simp only [Network.Frame.fill, Proc.raise.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            exact (ih rest t q brs rfl).frame (.raise eff)
        | _ => simp [Network.Frame.fill] at hP

/-- A failure persists along a parallel step. -/
theorem OfferFail.par {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {μ : Network.PLabel}
    {P P' : Proc} (hF : OfferFail μ P) (h : ParRed FSig D Θ Γ τ ē P P') : OfferFail μ P' := by
  obtain ⟨q, l, ctx, brs, rfl, rfl, hl⟩ := hF
  obtain ⟨ctx', brs', rfl, hs⟩ := h.offer_track ctx q brs rfl
  exact ⟨q, l, ctx', brs', rfl, rfl, fun hm => hl (hs.subset hm)⟩

/-- A term whose fireable offer is a plain offer with distinct labels. -/
theorem OfferNodup.of_offer {ctx : Network.EvalCtx} {q : PName} {brs : List (BrLabel × Proc)}
    (h : (brs.map Prod.fst).Nodup) : OfferNodup (Network.EvalCtx.fill ctx (.offer q brs)) :=
  ⟨fun ctx' q' brs' hEq => by
    obtain ⟨-, rfl⟩ := EvalCtx.offer_decomp_unique hEq.symm; exact h,
   fun ctx' t q' brs' hEq => absurd hEq EvalCtx.fill_offer_ne_fill_mu⟩

/-- Distinct labels follow a tracked recursive offer. -/
theorem OfferNodup.of_track {P P' : Proc} {ctx : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Proc)}
    (hN : OfferNodup P) (hP : P = Network.EvalCtx.fill ctx (.mu t (.offer q brs)))
    (hT : MuTrack P' q brs) : OfferNodup P' := by
  have hnd := hN.2 ctx t q brs hP
  rcases hT with ⟨ctx', t', brs', rfl, hl⟩ | ⟨ctx', brs', rfl, hl⟩
  · refine ⟨fun c q' b hEq => absurd hEq.symm EvalCtx.fill_offer_ne_fill_mu, ?_⟩
    intro c t'' q' b hEq
    obtain ⟨-, rfl⟩ := EvalCtx.mu_decomp_unique hEq.symm
    rw [hl]; exact hnd
  · exact OfferNodup.of_offer (hl.nodup hnd)

/-- Distinct labels persist along a parallel step — for the offer the real step
fires, which is the only one `ParRed.strip` asks about. -/
theorem OfferNodup.par {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    {ctx : Network.EvalCtx} {q : PName} {brs : List (BrLabel × Proc)}
    (hN : OfferNodup P) (hP : P = Network.EvalCtx.fill ctx (.offer q brs))
    (h : ParRed FSig D Θ Γ τ ē P P') : OfferNodup P' := by
  obtain ⟨ctx', brs', rfl, hs⟩ := h.offer_track ctx q brs hP
  exact OfferNodup.of_offer (hs.nodup (hN.1 ctx q brs hP))

-- ═══ Root rules against a real step ═════════════════════════════════════════

/-- A step of `f[X]`, `X` not a value: inside `X`, or a root contraction. -/
theorem ProcStep.frame_decomp {f : Network.Frame} {X Y : Proc} {μ : Network.PLabel}
    (h : Network.ProcStep FSig D (f.fill X) μ Y) (hX : ¬ IsVal X) :
    (∃ X₁, Y = f.fill X₁ ∧ Network.ProcStep FSig D X μ X₁) ∨
      Network.ProcRed FSig D (f.fill X) μ Y := by
  cases f with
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
theorem ProcRed.frame_root {f : Network.Frame} {X Y : Proc} {μ : Network.PLabel}
    (h : Network.ProcRed FSig D (f.fill X) μ Y) (hX : ¬ IsVal X) :
    ∃ hd ctx v, f = .handle hd ∧ X = Network.EvalCtx.fill ctx (.raise hd.eff (.val v)) ∧
      hd.eff ∉ Network.EvalCtx.boundHandlers ctx := by
  generalize hS : f.fill X = S at h
  cases h with
  | pHandle ctx hd v sig hNB _ _ =>
      cases f <;> simp only [Network.Frame.fill, Proc.handle.injEq, reduceCtorEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      exact ⟨_, ctx, v, rfl, rfl, hNB⟩
  | _ =>
      exfalso
      cases f <;> simp only [Network.Frame.fill, Proc.app.injEq, Proc.ite.injEq,
        Proc.handle.injEq, reduceCtorEq] at hS
      all_goals first
        | exact hX (by rw [hS.1]; simp [IsVal])
        | exact hX (by rw [hS.2]; simp [IsVal])

/-- The typing of a stepped argument, recovered at any type the original had below
the `λ`'s domain — the retyping `ncStep_postpone_label` does inline. -/
theorem arg_step_typed (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {t σ : Ty} {ρ : List Effect} {R Q Q₁ : Proc} {μ : Network.PLabel}
    (hApp : TypedN FSig D Θ [] (.app (.val (.lam t R)) Q₁) σ ρ)
    (hQ₁ : Network.ProcStep FSig D Q μ Q₁) :
    ∀ (ρ' : List Effect) (s : Ty), Network.TySub Θ s t →
      TypedN FSig D Θ [] Q s ρ' → TypedN FSig D Θ [] Q₁ s ρ' := by
  obtain ⟨t'', hFun'', hArg''⟩ := Network.TypedN.inv_app_val FSig D hWFF hWFD Θ [] _ _ _ _ hApp
  obtain ⟨_ē3, _τ3, hSubL, -⟩ := Network.TypedN.inv_lam FSig D Θ [] _ _ _ _ hFun''
  obtain ⟨_a, _b, _c, hEq, hDomT, -, -⟩ := Network.TySub.inv_arrow_left hSubL
  obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
  intro ρ' s hst hQs
  rcases step_result_typed hWFF hWFD hQs hQ₁ hArg'' with hOk | ⟨q, c, rfl, rfl⟩
  · exact hOk
  · have hc := TySub.base_left (inv_const hArg'') rfl
    subst hc
    have htb := TySub.base_left hDomT rfl
    subst htb
    have hsb := TySub.base_right hst rfl
    subst hsb
    have hPnρ := (Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ [] _ _ _ hQs).2
    exact .sub Θ [] _ _ _ [] ρ' (.const Θ [] c) (Network.TySub.base _)
      ⟨List.nil_subset _, hPnρ⟩

/-- Forward Lemma R: a root prophecy rule against a real step anywhere in the
term.  Either the rule *was* the real step (a root `compute`), or after the real
step the rule fires again (or has become a no-op), or the rule pruned the label
the real step fires. -/
theorem root_strip (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P P' P₁ : Proc} {μ : Network.PLabel}
    (hP : TypedN FSig D Θ [] P τ ē)
    (hRed : ProphecyRed FSig D Θ [] ē P P')
    (hStep : Network.ProcStep FSig D P μ P₁)
    (hP₁ : TypedN FSig D Θ [] P₁ τ ē)
    (hNodup : ∀ q l, μ = .offerL q l → OfferNodup P) :
    (μ = .silent ∧ P₁ = P') ∨
    (∃ P₁', Network.ProcStep FSig D P' μ P₁' ∧
      (P₁' = P₁ ∨ ProphecyRed FSig D Θ [] ē P₁ P₁')) ∨
    OfferFail μ P' := by
  cases hRed with
  | compute R R' hRed => exact Or.inl (ProcStep.root_silent_det hWFF hWFD hRed hStep)
  | botVar _ _ => exact absurd hStep (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
  | muUnfold t q brs =>
      -- the unrolled offer fires the same branch to the same term
      have hR := ProcStep.mu_red hStep
      cases hR with
      | muOffer _ _ l _ b hmem =>
          refine Or.inr (Or.inl ⟨_, .step _ _ [] _ (.offer q l _ _ ?_), Or.inl rfl⟩)
          simp only [Network.substBrs_eq_map, List.map_map]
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
            Network.TypedN.inv_handle FSig D hWFF hWFD Θ [] A₁ hd τ ē hP₁
          refine .handleRet A₁ hd ⟨ē', hSub', hNotIn, ?_⟩
          rcases step_result_typed hWFF hWFD hQty hA₁ hBody₁ with hOk | ⟨q, c, rfl, hA⟩
          · exact hOk
          · -- the body was a bare `recv` redex: its result is a constant, and the
            -- handled body's type is that constant's base type
            have hc := TySub.base_left (inv_const (hA ▸ hBody₁)) rfl
            have hPnρ := (Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ [] _ _ _ hQty).2
            rw [hc, hA]
            exact .sub Θ [] _ _ _ [] ē' (.const Θ [] c) (Network.TySub.base _)
              ⟨List.nil_subset _, hPnρ⟩
      · cases hR with
        | pReturn hd' w =>
            -- both sides contract to `retBody[w]`
            exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.pApp hd.retVarTy hd.retBody w), Or.inl rfl⟩)
        | pHandle ctx hd' v sig hNB hSigMem hSigName =>
            -- the body raises the handled effect, which the side condition forbids
            exact absurd (raise_in_effSet hWFF hWFD ctx hd.eff v hNB hQty) hNotIn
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
  | commute F B R hSide =>
      cases B with
      | select p l =>
          simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
            Network.shiftFrame_zero] at hStep ⊢
          rcases ProcStep.frame_decomp hStep (by simp [IsVal]) with ⟨X₁, rfl, hX⟩ | hR
          · have hR := ProcStep.select_red hX
            cases hR
            exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.choice p l _), Or.inl rfl⟩)
          · obtain ⟨hd, ctx, v, -, hX, -⟩ := ProcRed.frame_root hR (by simp [IsVal])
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
                exact Or.inr (Or.inl ⟨F.fill X₁,
                  .step _ _ [] _ (.offer p l' [(l', F.fill X₁)] (F.fill X₁) (by simp)),
                  Or.inl rfl⟩)
          · obtain ⟨hd, ctx, v, -, hX, -⟩ := ProcRed.frame_root hR (by simp [IsVal])
            exact absurd hX.symm Network.EvalCtx.fill_raise_ne_offer
      | lamapp t Q =>
          simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount] at hStep ⊢
          rcases ProcStep.frame_decomp hStep (by simp [IsVal]) with ⟨X₁, rfl, hX⟩ | hR
          · rcases ProcStep.app_decomp hX with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hRX, -, hVQ⟩
            · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
            · -- the step is in the argument; `commute` fires again after it
              refine Or.inr (Or.inl
                ⟨.app (.val (.lam t ((Network.shiftFrame 0 1 F).fill R))) Q₁, ?_, Or.inr ?_⟩)
              · simpa [Network.Frame.fill] using
                  Network.ProcStep.under_frame
                    (Network.Frame.appR (.lam t ((Network.shiftFrame 0 1 F).fill R))) hQ₁
              · refine .commute F (.lamapp t Q₁) R ?_
                rintro h hF t' Q' hB
                simp only [Network.DegenerateFrame.lamapp.injEq] at hB
                obtain ⟨rfl, rfl⟩ := hB
                obtain ⟨ē', hSub', hNotIn, hQty⟩ := hSide h hF t Q rfl
                obtain ⟨σ, ρ, -, hIn⟩ :=
                  Network.TypedN.decompose_fill FSig D hWFF hWFD Θ [] [F] τ ē _
                    (by simpa [Network.EvalCtx.fill] using hP₁)
                have hPnt := (Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ [] _ _ _ hQty).1
                exact ⟨ē', hSub', hNotIn,
                  arg_step_typed hWFF hWFD hIn hQ₁ ē' t (Network.TySub.refl Θ t hPnt) hQty⟩
            · -- the argument is a value: both sides β-reduce to the same term
              match Q, hVQ with
              | .val w, _ =>
                  cases hRX with
                  | pApp =>
                      refine Or.inr (Or.inl ⟨_, .step _ _ [] _ (.pApp t _ w), Or.inl ?_⟩)
                      rw [Network.substProc_frame_fill, Network.Frame.subst_shift_self]; rfl
          · -- a handler catching a raise in `(λ x:t. R) Q`: the raise is in `Q`,
            -- which the side condition types without the handled effect
            obtain ⟨hd, ctx, v, rfl, hX, hNB⟩ := ProcRed.frame_root hR (by simp [IsVal])
            obtain ⟨ctx₀, rfl, rfl⟩ := Network.EvalCtx.fill_raise_appR_shape hX.symm
            obtain ⟨ē', -, hNotIn, hQty⟩ := hSide hd rfl t _ rfl
            have hNB₀ : hd.eff ∉ Network.EvalCtx.boundHandlers ctx₀ := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            exact absurd (raise_in_effSet hWFF hWFD ctx₀ hd.eff v hNB₀ hQty) hNotIn

-- ═══ Inversions of `⇛` out of a value ═══════════════════════════════════════

end Prophecy
end Choreff
