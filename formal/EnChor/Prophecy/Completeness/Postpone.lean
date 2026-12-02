import EnChor.Prophecy.Completeness.Retype

/-!
# Postponement past labelled steps

Typing of step results; `ncStep_postpone_label` / `ParRedInt.postpone_label` (Lemmas 8 and 10 of the appendix
for actions other than `ε`); and `ncStep_postpone` / `ParRedInt.postpone`, Lemmas 8 and 10 for any action.
-/

namespace EnChor
open Network (Exp Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : Network.PCtx}

/-- After a real step, a result that types at all types at the source's own type —
with one exception: a bare `recv` redex (nothing around it), whose result is a
constant the source's type need not admit.  Callers handle that case from the
enclosing frame. -/
theorem step_result_typed_of (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Q R : Exp} {a : Network.Action} {τ : Ty} {ē : EffSet}
    (hQ : TypedN 𝔽 𝔻 Θ [] Q τ ē) (hStep : Network.ProcStep 𝔽 𝔻 Q a R)
    (hRecvStp : ∀ (ℱ : Network.Frame) (rest : Network.EvalCtx) (q : PName) (c : Bool),
      Q = Network.EvalCtx.fill (ℱ :: rest) (.app (.val (.recv q)) (.val .bot)) →
      R = Network.EvalCtx.fill (ℱ :: rest) (.val (.const c)) →
      TypedN 𝔽 𝔻 Θ [] R τ ē) :
    TypedN 𝔽 𝔻 Θ [] R τ ē ∨
      ∃ q c, Q = .app (.val (.recv q)) (.val .bot) ∧ R = .val (.const c) := by
  by_cases hl : a = .ε
  · subst hl
    exact Or.inl (Network.ProcStep.preservation 𝔽 𝔻 hWFF hWFD Θ [] Q R τ ē hQ hStep)
  cases hStep with
  | step X X' ℰ l hRed =>
      obtain ⟨σ, ρ, hEC, hX⟩ :=
        Network.TypedN.decompose_fill 𝔽 𝔻 hWFF hWFD Θ [] ℰ τ ē X hQ
      have hPnX := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ σ ρ hX
      cases hRed with
      | send p c =>
          -- `send` returns `⊥`, which sits below every type `send p c` can have
          refine Or.inl (Network.TypedEC.fill_typed 𝔽 𝔻 hWFF hWFD Θ [] ℰ σ τ ρ ē hEC _ ?_)
          obtain ⟨t, hFun, -⟩ := Network.TypedN.inv_app_val 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hX
          obtain ⟨t', -, -, hSub⟩ := inv_send hFun
          obtain ⟨_a, _b, _c, hEq, -, hCod, -⟩ := Network.TySub.inv_arrow_left hSub
          obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
          exact .sub Θ [] _ _ _ ∅ ρ (.bot Θ []) hCod ⟨EffSet.empty_subset _, hPnX.2⟩
      | recv p c =>
          rcases ℰ with _ | ⟨ℱ, rest⟩
          · exact Or.inr ⟨p, c, rfl, rfl⟩
          · exact Or.inl (hRecvStp ℱ rest p c rfl rfl)
      | choice =>
          exact Or.inl (Network.TypedEC.fill_typed 𝔽 𝔻 hWFF hWFD Θ [] ℰ σ τ ρ ē hEC _
            (Network.TypedN.inv_choose Θ [] _ _ _ σ ρ hX).2)
      | offer =>
          rename_i hmem
          exact Or.inl (Network.TypedEC.fill_typed 𝔽 𝔻 hWFF hWFD Θ [] ℰ σ τ ρ ē hEC _
            ((Network.TypedN.inv_offer 𝔽 𝔻 Θ [] _ _ σ ρ hX).2.2 _ _ hmem))
      | fixOffer =>
          rename_i hmem
          exact Or.inl (Network.TypedEC.fill_typed 𝔽 𝔻 hWFF hWFD Θ [] ℰ σ τ ρ ē hEC _
            (Network.fixOffer_typed 𝔽 𝔻 hWFF hWFD hX hmem))
      | _ => exact absurd rfl hl

theorem step_result_typed (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Q R : Exp} {a : Network.Action} {τ τ' : Ty} {ē ē' : EffSet}
    (hQ : TypedN 𝔽 𝔻 Θ [] Q τ ē) (hStep : Network.ProcStep 𝔽 𝔻 Q a R)
    (hR : TypedN 𝔽 𝔻 Θ [] R τ' ē') :
    TypedN 𝔽 𝔻 Θ [] R τ ē ∨
      ∃ q c, Q = .app (.val (.recv q)) (.val .bot) ∧ R = .val (.const c) :=
  step_result_typed_of hWFF hWFD hQ hStep fun _ _ _ _ hQe hRe => by
    subst hQe; subst hRe; exact recv_retype hWFF hWFD hQ hR

-- ─── Inversions into `send` / `recv`, and the domain swap at `ParRed` ───────

theorem ParRed.val_target_send {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet}
    {u : Network.Val} {p : PName}
    (h : ParRed 𝔽 𝔻 Θ Γ τ ē (.val u) (.val (.send p))) : u = .send p := by
  generalize hS : (Exp.val u) = S at h
  generalize hT : (Exp.val (Network.Val.send p)) = T at h
  induction h generalizing u with
  | send Γ' p' t' _ _ => cases hS; cases hT; rfl
  | sub Γ' A B τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hS hT
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      exact absurd (ih rfl hT) (by simp)
  | _ => exfalso; simp at hT

theorem ParRed.val_target_recv {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet}
    {u : Network.Val} {p : PName}
    (h : ParRed 𝔽 𝔻 Θ Γ τ ē (.val u) (.val (.recv p))) : u = .recv p := by
  generalize hS : (Exp.val u) = S at h
  generalize hT : (Exp.val (Network.Val.recv p)) = T at h
  induction h generalizing u with
  | recv Γ' p' t' _ _ => cases hS; cases hT; rfl
  | sub Γ' A B τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hS hT
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      exact absurd (ih rfl hT) (by simp)
  | _ => exfalso; simp at hT

/-- `val_arrow_domain_swap` across a parallel step: re-index a value's parallel
step at the domain its *target* can take.  Needed when the argument of an
application is the `recv` redex itself and the received constant fixes the
domain. -/
theorem ParRed.val_domain_swap (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {v v' : Network.Val} {A A' B B' : Ty} {ē ē' : EffSet}
    (h : ParRed 𝔽 𝔻 Θ [] (.arrow A ē B) ∅ (.val v) (.val v'))
    (h2 : TypedN 𝔽 𝔻 Θ [] (.val v') (.arrow A' ē' B') ∅) :
    ParRed 𝔽 𝔻 Θ [] (.arrow A' ē B) ∅ (.val v) (.val v') := by
  have h1 := h.typed_left
  cases v' with
  | var i => exact absurd h2 (fun hv => var_not_typed hv (by simp))
  | const c => exact absurd (TySub.bool_left (inv_const h2) rfl) (by simp)
  | lam t b' =>
      obtain ⟨b, τb, ēb, rfl, hBody, hSub1⟩ := ParRed.val_target_lam h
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
      obtain rfl := ParRed.val_target_send h
      exact ParRed.refl (val_arrow_domain_swap hWFF hWFD h1 h2)
  | recv p =>
      obtain rfl := ParRed.val_target_recv h
      exact ParRed.refl (val_arrow_domain_swap hWFF hWFD h1 h2)
  | bot => cases Network.TySub.bot_left (Network.TypedN.inv_bot 𝔽 𝔻 Θ [] _ _ h2) rfl

-- ─── Lemma 8, labelled ──────────────────────────────────────────────────────

theorem ProcStep.select_red {p : PName} {l : BrLabel} {A X : Exp} {a : Network.Action}
    (h : Network.ProcStep 𝔽 𝔻 (.select p l A) a X) :
    Network.ProcRed 𝔽 𝔻 (.select p l A) a X := by
  generalize hS : (Exp.select p l A) = S at h
  cases h with
  | step R R' ℰ lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢; subst hS; exact hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases ℱ <;> simp [Network.Frame.fill] at hS

theorem ProcStep.offer_red {p : PName} {brs : List (BrLabel × Exp)} {X : Exp}
    {a : Network.Action} (h : Network.ProcStep 𝔽 𝔻 (.offer p brs) a X) :
    Network.ProcRed 𝔽 𝔻 (.offer p brs) a X := by
  generalize hS : (Exp.offer p brs) = S at h
  cases h with
  | step R R' ℰ lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢; subst hS; exact hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases ℱ <;> simp [Network.Frame.fill] at hS

theorem ProcStep.fix_red {t : Ty} {q : PName} {brs : List (BrLabel × Exp)} {X : Exp}
    {a : Network.Action} (h : Network.ProcStep 𝔽 𝔻 (.fix t q brs) a X) :
    Network.ProcRed 𝔽 𝔻 (.fix t q brs) a X := by
  generalize hS : (Exp.fix t q brs) = S at h
  cases h with
  | step R R' ℰ lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢; subst hS; exact hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases ℱ <;> simp [Network.Frame.fill] at hS

/-- Lemma 8 for an action other than `ε` (see `ncStep_postpone`): a root prophecy rule followed by a labelled real step;
the real step can go first.  Unlike `ncStep_postpone_eps` the result must be *typed* by hand, since
typing is not preserved by a `recv` step; `hY₁` supplies what is needed. -/
theorem ncStep_postpone_label (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P P₁ Y₁ : Exp} {a : Network.Action}
    (ha : a ≠ .ε)
    (hP : TypedN 𝔽 𝔻 Θ [] P τ ē)
    (hNC : ProphecyRedNC 𝔽 𝔻 Θ [] ē P P₁)
    (hStep : Network.ProcStep 𝔽 𝔻 P₁ a Y₁)
    (hY₁ : TypedN 𝔽 𝔻 Θ [] Y₁ τ ē) :
    ∃ Y, Network.ProcStep 𝔽 𝔻 P a Y ∧ TypedN 𝔽 𝔻 Θ [] Y τ ē ∧
      (Y = Y₁ ∨ ProphecyRedNC 𝔽 𝔻 Θ [] ē Y Y₁) := by
  cases hNC with
  | prune q brs brs' hSub hNe =>
      have hRed := ProcStep.offer_red hStep
      cases hRed
      rename_i l hmem
      exact ⟨Y₁, .step _ _ [] _ (.offer q l brs Y₁ (hSub.subset hmem)), hY₁, Or.inl rfl⟩
  | fixUnfold t q brs =>
      -- the unrolled offer fires a branch; the `fix` fires the same one (`fixOffer`)
      simp only [Network.substExp] at hStep
      have hRed := ProcStep.offer_red hStep
      cases hRed
      rename_i l hmem
      rw [Network.substBrs_eq_map, List.mem_map] at hmem
      obtain ⟨⟨l0, b0⟩, hb0, hEq0⟩ := hmem
      simp only [Prod.mk.injEq] at hEq0
      obtain ⟨rfl, rfl⟩ := hEq0
      exact ⟨_, .step _ _ [] _ (.fixOffer t q l0 brs b0 hb0), hY₁, Or.inl rfl⟩
  | botVar i hΓ => simp at hΓ
  | bottom Q =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hRed, -, -⟩
      · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · refine ⟨.app (.val .bot) Q₁, ?_, ?_, Or.inr (.bottom Q₁)⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appR .bot) hQ₁
        · -- `⊥` keeps its typing from the source; the argument's from `Y₁`
          obtain ⟨rfl, hFun, -⟩ := (Network.TypedN.inv_app 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hP).resolve_left
            (fun ⟨_, h, _⟩ => nomatch
              Network.TySub.bot_left (Network.TypedN.inv_bot 𝔽 𝔻 Θ [] _ _ h) rfl)
          obtain ⟨t', hFun', hArg'⟩ := Network.TypedN.inv_app_val 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hY₁
          obtain ⟨_ē1, _τ1, hSubL, -⟩ := Network.TypedN.inv_lam 𝔽 𝔻 Θ [] _ _ _ _ hFun'
          obtain ⟨_a, _b, _c, hEq, hDom, -, -⟩ := Network.TySub.inv_arrow_left hSubL
          obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
          have ht' : t' = .bot := TySub.bot_right hDom rfl
          subst ht'
          exact .appBot Θ [] _ _ ē hFun hArg'
      · cases hRed; exact absurd rfl ha
  | handleRet Q hd hSide =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hRed, -, -⟩
      · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · -- the labelled step is inside the handled body; fire it under the `handle`
        obtain ⟨t'', hFun'', hArg''⟩ := Network.TypedN.inv_app_val 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hY₁
        obtain ⟨_ē3, _τ3, hSubL, -⟩ := Network.TypedN.inv_lam 𝔽 𝔻 Θ [] _ _ _ _ hFun''
        obtain ⟨_a, _b, _c, hEq3, hDomT, -, -⟩ := Network.TySub.inv_arrow_left hSubL
        obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq3
        have hQ₁t : ∀ (ρ : EffSet) (s : Ty), Network.TySub Θ s hd.retVarTy →
            TypedN 𝔽 𝔻 Θ [] Q s ρ → TypedN 𝔽 𝔻 Θ [] Q₁ s ρ := by
          intro ρ s hst hQs
          rcases step_result_typed hWFF hWFD hQs hQ₁ hArg'' with hOk | ⟨q, c, rfl, rfl⟩
          · exact hOk
          · have hc := TySub.bool_left (inv_const hArg'') rfl
            subst hc
            have htb := TySub.bool_left hDomT rfl
            rw [htb] at hst
            have hsb := TySub.bool_right hst rfl
            subst hsb
            have hPnρ := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hQs).2
            exact .sub Θ [] _ _ _ ∅ ρ (.const Θ [] c) (Network.TySub.bool)
              ⟨EffSet.empty_subset _, hPnρ⟩
        obtain ⟨τ0, ē0, qs, sig, hτ0, hē0, hSig, hName, hSigPs, hLen, hNodup, hTx, hTk,
          hΘ, hEff, hRet, hBody⟩ := Network.TypedN.inv_handle 𝔽 𝔻 hWFF hWFD Θ [] Q hd τ ē hP
        have hPnBody := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hBody).1
        have hRefl : Network.TySub Θ hd.retVarTy hd.retVarTy :=
          Network.TySub.refl Θ _ hPnBody
        have hPnR := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ τ ē hP).2
        refine ⟨.handle Q₁ hd, ?_, ?_, Or.inr ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.handle hd) hQ₁
        · refine .sub Θ [] _ τ0 τ ē0 ē ?_ hτ0 hē0
          exact .handle_qs Θ [] qs Q₁ hd τ0 ē0 sig hSig hName hSigPs hLen hNodup hTx hTk
            hEff hRet (hQ₁t _ _ hRefl hBody)
        · obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide
          exact .handleRet Q₁ hd ⟨ē'', hSub'', hNotIn, hQ₁t _ _ hRefl hQty⟩
      · cases hRed; exact absurd rfl ha
  | commute ℱ B R₀ hSide =>
      cases B with
      | select q l =>
          simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
            Network.shiftFrame_zero] at hStep ⊢
          have hRed := ProcStep.select_red hStep
          cases hRed
          exact ⟨_, Network.ProcStep.under_frame ℱ (.step _ _ [] _ (.choice q l R₀)), hY₁,
            Or.inl rfl⟩
      | offer q l =>
          simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
            Network.shiftFrame_zero] at hStep ⊢
          have hRed := ProcStep.offer_red hStep
          cases hRed
          rename_i l' hmem
          simp only [List.mem_singleton, Prod.mk.injEq] at hmem
          obtain ⟨rfl, rfl⟩ := hmem
          exact ⟨_, Network.ProcStep.under_frame ℱ
            (.step _ _ [] _ (.offer q l' [(l', R₀)] R₀ (by simp))), hY₁, Or.inl rfl⟩
      | lamapp t Q =>
          simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount] at hStep ⊢
          rcases ProcStep.app_decomp hStep with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hRed, -, -⟩
          · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
          · -- the step is in the argument: fire it under `ℱ[(λ x:t. R₀) •]`
            -- first, then `commute` again
            -- typing facts about `Q₁`, from `Y₁`
            obtain ⟨t'', hFun'', hArg''⟩ := Network.TypedN.inv_app_val 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hY₁
            obtain ⟨_ē3, _τ3, hSubL, -⟩ := Network.TypedN.inv_lam 𝔽 𝔻 Θ [] _ _ _ _ hFun''
            obtain ⟨_a, _b, _c, hEq, hDomT, -, -⟩ := Network.TySub.inv_arrow_left hSubL
            obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
            -- `Q₁` at `t` and any row covering its own
            have hQ₁t : ∀ (ρ : EffSet) (s : Ty), Network.TySub Θ s t →
                TypedN 𝔽 𝔻 Θ [] Q s ρ → TypedN 𝔽 𝔻 Θ [] Q₁ s ρ := by
              intro ρ s hst hQs
              rcases step_result_typed hWFF hWFD hQs hQ₁ hArg'' with hOk | ⟨q, c, rfl, rfl⟩
              · exact hOk
              · -- `Q` is the `recv` redex itself: the constant fixes the domain
                have hc := TySub.bool_left (inv_const hArg'') rfl
                subst hc
                have htb := TySub.bool_left hDomT rfl
                subst htb
                have hsb := TySub.bool_right hst rfl
                subst hsb
                have hPnρ := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hQs).2
                exact .sub Θ [] _ _ _ ∅ ρ (.const Θ [] c) (Network.TySub.bool)
                  ⟨EffSet.empty_subset _, hPnρ⟩
            refine ⟨ℱ.fill (.app (.val (.lam t R₀)) Q₁), ?_, ?_, Or.inr ?_⟩
            · exact Network.ProcStep.under_frame ℱ
                (by simpa [Network.Frame.fill] using
                  Network.ProcStep.under_frame (Network.Frame.appR (.lam t R₀)) hQ₁)
            · -- retype the source with the new argument, through `ℱ`
              obtain ⟨σ, ρ, hEC, hIn⟩ :=
                Network.TypedN.decompose_fill 𝔽 𝔻 hWFF hWFD Θ [] [ℱ] τ ē _
                  (by simpa [Network.EvalCtx.fill] using hP)
              obtain ⟨s, hLam, hArg⟩ := Network.TypedN.inv_app_val 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hIn
              obtain ⟨_ē4, _τ4, hSubL', -⟩ := Network.TypedN.inv_lam 𝔽 𝔻 Θ [] _ _ _ _ hLam
              obtain ⟨_a', _b', _c', hEq', hDomS, -, -⟩ := Network.TySub.inv_arrow_left hSubL'
              obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq'
              have hT := Network.TypedEC.fill_typed 𝔽 𝔻 hWFF hWFD Θ [] [ℱ] σ τ ρ ē hEC _
                (.app Θ [] _ _ s σ ρ hLam (hQ₁t ρ s hDomS hArg))
              simpa [Network.EvalCtx.fill] using hT
            · refine .commute ℱ (.lamapp t Q₁) R₀ ?_
              rintro H hF t' Q' hB
              simp only [Network.DegenerateFrame.lamapp.injEq] at hB
              obtain ⟨rfl, rfl⟩ := hB
              obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide H hF t Q rfl
              exact ⟨ē'', hSub'', hNotIn,
                hQ₁t ē'' t (Network.TySub.refl Θ t (by
                  have := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hQty).1
                  exact this)) hQty⟩
          · cases hRed; exact absurd rfl ha

-- ─── Lemma 10, labelled ─────────────────────────────────────────────────────

/-- The function of a typed application is typed, at an arrow type or at `⊥`. -/
lemma inv_app_fun (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {P1 P2 : Exp} {τ : Ty} {ē : EffSet}
    (h : TypedN 𝔽 𝔻 Θ [] (.app P1 P2) τ ē) :
    ∃ σ, TypedN 𝔽 𝔻 Θ [] P1 σ ē ∧ (σ = .bot ∨ ∃ a e b, σ = .arrow a e b) := by
  rcases Network.TypedN.inv_app 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ h with ⟨t, h1, -⟩ | ⟨-, h1, -⟩
  · exact ⟨_, h1, Or.inr ⟨_, _, _, rfl⟩⟩
  · exact ⟨_, h1, Or.inl rfl⟩

/-- A closed value of type `⊥` is `⊥` itself. -/
theorem closed_val_bot {v : Network.Val} {ē : EffSet}
    (h : TypedN 𝔽 𝔻 Θ [] (.val v) .bot ē) : v = .bot := by
  rcases Network.val_bot h with ⟨i, rfl⟩ | rfl
  · exact absurd h (fun hv => var_not_typed hv (by simp))
  · rfl

/-- …so it has no arrow type. -/
theorem closed_val_bot_not_arrow {v : Network.Val} {ē ē' : EffSet} {a b : Ty}
    {e : EffSet}
    (h : TypedN 𝔽 𝔻 Θ [] (.val v) .bot ē) (h' : TypedN 𝔽 𝔻 Θ [] (.val v) (.arrow a e b) ē') :
    False := by
  obtain rfl := closed_val_bot h
  cases Network.TySub.bot_left (Network.TypedN.inv_bot 𝔽 𝔻 Θ [] _ _ h') rfl

/-- An internal step into a bare `recv` redex starts from that same redex: no
root rule produces one, and the argument cannot have been `λ x:⊥. ⊥` (it must
type at `⊥`). -/
theorem ParRedInt.recv_redex_source
    {σ : Ty} {ρ : EffSet} {A B : Exp} {q : PName}
    (h : ParRedInt 𝔽 𝔻 Θ [] σ ρ A B) (hB : B = .app (.val (.recv q)) (.val .bot)) :
    A = .app (.val (.recv q)) (.val .bot) := by
  induction h with
  | step τ' ē' X X₁ X' hX hNC _ ih =>
      -- no root rule produces a `recv` redex
      have hX₁ := ih hB
      cases hNC with
      | commute ℱ B0 R hSide => cases B0 <;> simp [Network.DegenerateFrame.fill] at hX₁
      | fixUnfold t q brs => simp [Network.substExp] at hX₁
      | _ => simp at hX₁
  | val τ' ē' v v' _ => simp at hB
  | appL P1 P1' P2 P2' τ' τ'' ē' hNV hInt _ _ =>
      simp only [Exp.app.injEq] at hB
      exact absurd (hInt.isVal_iff.mpr (by rw [hB.1]; simp [IsVal])) hNV
  | appR P1 P1' P2 P2' τ' τ'' ē' hInt1 hInt2 _ _ =>
      simp only [Exp.app.injEq] at hB
      obtain ⟨rfl, rfl⟩ := hB
      have hV1 : IsVal P1 := hInt1.isVal_iff.mpr (by simp [IsVal])
      have hV2 : IsVal P2 := hInt2.isVal_iff.mpr (by simp [IsVal])
      match P1, hV1, P2, hV2 with
      | .val u, _, .val w, _ =>
          obtain rfl := ParRed.val_target_recv hInt1.toPar
          rcases ParRed.val_target_bot hInt2.toPar with rfl | ⟨i, -, hi⟩
          · rfl
          · simp at hi
  | appLBot P1 P1' P2 P2' ē' hNV hInt _ _ =>
      simp only [Exp.app.injEq] at hB
      exact absurd (hInt.isVal_iff.mpr (by rw [hB.1]; simp [IsVal])) hNV
  | appRBot P1 P1' P2 P2' ē' hInt1 hInt2 _ _ =>
      -- `recv` has no type `⊥`
      simp only [Exp.app.injEq] at hB
      obtain ⟨rfl, rfl⟩ := hB
      have := Network.val_bot (hInt1.toPar.typed_right)
      simp at this
  | sub A' B' τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hB
  | _ => simp at hB


/-- Unrolling both sides of a parallel step on a recursive offer, at corresponding
branches: the continuation `λ_:⊥. fix k. …` is related by the `fix`'s own parallel step. -/
theorem ParRed.fix_unfold (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τk τ : Ty} {ē : EffSet} {q : PName}
    {brs brs' : List (BrLabel × Exp)} {b b' : Exp}
    (hMu : ParRed 𝔽 𝔻 Θ Γ τ ē (.fix τk q brs) (.fix τk q brs'))
    (hk : τk = .arrow .bot ē τ) (hPn : Network.pnTy τk ⊆ Θ)
    (hb : ParRed 𝔽 𝔻 Θ (τk :: Γ) τ ē b b') :
    ParRed 𝔽 𝔻 Θ Γ τ ē
      (Network.substExp 0 (.lam .bot (Network.shiftExp 0 1 (.fix τk q brs))) b)
      (Network.substExp 0 (.lam .bot (Network.shiftExp 0 1 (.fix τk q brs'))) b') := by
  -- k := λ_:⊥. fix …, one parallel step
  have hK : ParRed 𝔽 𝔻 Θ Γ τk ∅
      (.val (.lam .bot (Network.shiftExp 0 1 (.fix τk q brs))))
      (.val (.lam .bot (Network.shiftExp 0 1 (.fix τk q brs')))) := by
    have hS := ParRed.shift (Γ₁ := []) (Δ := [.bot]) (Γ := Γ) hWFD hMu
    have hA := ParRed.abs (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ) Γ .bot τ ē _ _
      (by simpa using hS) (by rw [← hk]; exact hPn)
    rwa [← hk] at hA
  have h2 := ParRed.subst (Γ₁ := []) (Γ := Γ) hWFD (hK.typed_left) hK
    (by simpa using hb)
  simpa using h2

/-- Lemma 10 for an action other than `ε` (see `ParRedInt.postpone`). -/
theorem ParRedInt.postpone_label (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P Q R : Exp} {a : Network.Action} (ha : a ≠ .ε)
    (h : ParRedInt 𝔽 𝔻 Θ [] τ ē P Q)
    (hStep : Network.ProcStep 𝔽 𝔻 Q a R)
    (hR : TypedN 𝔽 𝔻 Θ [] R τ ē) :
    ∃ Y, Network.ProcStep 𝔽 𝔻 P a Y ∧ ParRed 𝔽 𝔻 Θ [] τ ē Y R := by
  induction h generalizing R with
  | step τ' ē' A A₁ A' hA hNC _ ih =>
      obtain ⟨Y₁, hA₁Y₁, hPar⟩ := ih hStep hR
      obtain ⟨Y, hAY, hY, hcase⟩ :=
        ncStep_postpone_label hWFF hWFD ha hA hNC hA₁Y₁ (hPar.typed_left)
      refine ⟨Y, hAY, ?_⟩
      rcases hcase with rfl | hNC'
      · exact hPar
      · exact .step [] τ' ē' Y Y₁ R hY hNC'.toRed hPar
  | val τ' ē' v v' _ =>
      exact absurd hStep (fun hs => ProcStep.source_not_isVal hs (by simp [IsVal]))
  | appL P1 P1' P2 P2' τ' τ'' ē' hNV hInt hPar2 ih =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, -, hVal⟩ |
        ⟨-, hVal, -⟩
      · obtain ⟨σ, hFunR, hσ⟩ := inv_app_fun hWFF hWFD hR
        rcases step_result_typed hWFF hWFD (hInt.toPar.typed_right) hA₁ hFunR with
          hOk | ⟨q, c, rfl, rfl⟩
        · obtain ⟨Y1, hY1, hParY⟩ := ih hA₁ hOk
          refine ⟨.app Y1 P2, ?_, .app [] Y1 A₁ P2 P2' τ' τ'' ē' hParY hPar2⟩
          simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
        · rcases hσ with rfl | ⟨_, _, _, rfl⟩ <;>
            exact absurd (TySub.bool_left (inv_const hFunR) rfl) (by simp)
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
  | appR P1 P1' P2 P2' τ' τ'' ē' hInt1 hInt2 ih1 ih2 =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hVal⟩ |
        ⟨hRed, hVal1, hVal2⟩
      · obtain ⟨σ, hFunR, hσ⟩ := inv_app_fun hWFF hWFD hR
        rcases step_result_typed hWFF hWFD (hInt1.toPar.typed_right) hA₁ hFunR with
          hOk | ⟨q, c, rfl, rfl⟩
        · obtain ⟨Y1, hY1, hParY⟩ := ih1 hA₁ hOk
          refine ⟨.app Y1 P2, ?_, .app [] Y1 A₁ P2 P2' τ' τ'' ē' hParY hInt2.toPar⟩
          simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
        · rcases hσ with rfl | ⟨_, _, _, rfl⟩ <;>
            exact absurd (TySub.bool_left (inv_const hFunR) rfl) (by simp)
      · -- the step is in the argument
        have hP1val : IsVal P1 := hInt1.isVal_iff.mpr hVal
        match P1, hP1val, P1', hVal with
        | .val u, _, .val u', _ =>
          -- `u'` has an arrow type, so the result is typed by `NTApp`
          obtain ⟨t, hFunR, hArgR⟩ :=
            (Network.TypedN.inv_app 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hR).resolve_right
              (fun ⟨_, h1, _⟩ => closed_val_bot_not_arrow h1
                (hInt1.toPar.typed_right))
          rcases step_result_typed hWFF hWFD (hInt2.toPar.typed_right) hB₁ hArgR with
            hOk | ⟨q, c, rfl, rfl⟩
          · obtain ⟨Y2, hY2, hParY⟩ := ih2 hB₁ hOk
            refine ⟨.app (.val u) Y2, ?_, .app [] _ _ Y2 B₁ τ' τ'' ē' hInt1.toPar hParY⟩
            simpa [Network.Frame.fill] using
              Network.ProcStep.under_frame (Network.Frame.appR u) hY2
          · -- the argument is the `recv` redex itself: the received constant fixes
            -- the domain, so re-index the function's step there
            obtain rfl := ParRedInt.recv_redex_source hInt2 rfl
            have hRecvStep : Network.ProcStep 𝔽 𝔻
                (.app (.val u) (.app (.val (.recv q)) (.val .bot))) a (.app (.val u) (.val (.const c))) := by
              have hr := Network.ProcStep.under_frame (𝔽 := 𝔽) (𝔻 := 𝔻)
                (Network.Frame.appR u) hB₁
              simpa [Network.Frame.fill] using hr
            refine ⟨_, hRecvStep, ?_⟩
            have hPnē := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hR).2
            have hFunNil := Network.TypedN.val_effectFree 𝔽 𝔻 Θ [] u' _ _ hFunR
            have hSwap := ParRed.val_domain_swap hWFF hWFD
              (ParRed.effSet_nil_of_isVal hInt1.toPar (by simp [IsVal])) hFunNil
            have hPnArr := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hFunNil).1
            exact .app [] _ _ _ _ t τ'' ē'
              (.sub [] _ _ _ _ ∅ ē' hSwap (Network.TySub.refl Θ _ hPnArr)
                ⟨EffSet.empty_subset _, hPnē⟩)
              (ParRed.refl hArgR)
      · -- a root labelled contraction: `send` or `recv`, with nothing to postpone
        have hV1 : IsVal P1 := hInt1.isVal_iff.mpr hVal1
        have hV2 : IsVal P2 := hInt2.isVal_iff.mpr hVal2
        match P1, hV1, P2, hV2, P1', hVal1, P2', hVal2 with
        | .val u, _, .val w, _, .val u', _, .val w', _ =>
          cases hRed with
          | send p c =>
              obtain rfl := ParRed.val_target_send hInt1.toPar
              obtain rfl := ParRed.val_target_const hInt2.toPar
              exact ⟨_, .step _ _ [] _ (.send p c), ParRed.refl hR⟩
          | recv p c =>
              have hsrc := ParRedInt.recv_redex_source
                (.appR [] _ _ _ _ τ' τ'' ē' hInt1 hInt2) rfl
              simp only [Exp.app.injEq, Exp.val.injEq] at hsrc
              obtain ⟨rfl, rfl⟩ := hsrc
              exact ⟨_, .step _ _ [] _ (.recv p c), ParRed.refl hR⟩
          | _ => exact absurd rfl ha
  | appLBot P1 P1' P2 P2' ē' hNV hInt hPar2 ih =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, -, hVal⟩ |
        ⟨-, hVal, -⟩
      · obtain ⟨σ, hFunR, hσ⟩ := inv_app_fun hWFF hWFD hR
        rcases step_result_typed hWFF hWFD (hInt.toPar.typed_right) hA₁ hFunR with
          hOk | ⟨q, c, rfl, rfl⟩
        · obtain ⟨Y1, hY1, hParY⟩ := ih hA₁ hOk
          refine ⟨.app Y1 P2, ?_, .appBot [] Y1 A₁ P2 P2' ē' hParY hPar2⟩
          simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
        · rcases hσ with rfl | ⟨_, _, _, rfl⟩ <;>
            exact absurd (TySub.bool_left (inv_const hFunR) rfl) (by simp)
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
  | appRBot P1 P1' P2 P2' ē' hInt1 hInt2 ih1 ih2 =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hVal⟩ |
        ⟨hRed, hVal1, hVal2⟩
      · obtain ⟨σ, hFunR, hσ⟩ := inv_app_fun hWFF hWFD hR
        rcases step_result_typed hWFF hWFD (hInt1.toPar.typed_right) hA₁ hFunR with
          hOk | ⟨q, c, rfl, rfl⟩
        · obtain ⟨Y1, hY1, hParY⟩ := ih1 hA₁ hOk
          refine ⟨.app Y1 P2, ?_, .appBot [] Y1 A₁ P2 P2' ē' hParY hInt2.toPar⟩
          simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
        · rcases hσ with rfl | ⟨_, _, _, rfl⟩ <;>
            exact absurd (TySub.bool_left (inv_const hFunR) rfl) (by simp)
      · -- the step is in the argument
        have hP1val : IsVal P1 := hInt1.isVal_iff.mpr hVal
        match P1, hP1val, P1', hVal with
        | .val u, _, .val u', _ =>
          -- `u'` has type `⊥`, so the result is typed by `NTAppBot`
          obtain ⟨-, -, hArgR⟩ :=
            (Network.TypedN.inv_app 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hR).resolve_left
              (fun ⟨_, h1, _⟩ => closed_val_bot_not_arrow
                (hInt1.toPar.typed_right) h1)
          rcases step_result_typed hWFF hWFD (hInt2.toPar.typed_right) hB₁ hArgR with
            hOk | ⟨q, c, rfl, rfl⟩
          · obtain ⟨Y2, hY2, hParY⟩ := ih2 hB₁ hOk
            refine ⟨.app (.val u) Y2, ?_, .appBot [] _ _ Y2 B₁ ē' hInt1.toPar hParY⟩
            simpa [Network.Frame.fill] using
              Network.ProcStep.under_frame (Network.Frame.appR u) hY2
          · -- a constant has no type `⊥`
            have := Network.val_bot hArgR
            simp at this
      · -- a labelled root contraction needs `send`/`recv`, which have no type `⊥`
        have hV1 : IsVal P1 := hInt1.isVal_iff.mpr hVal1
        match P1, hV1, P1', hVal1 with
        | .val u, _, .val u', _ =>
          have hu' := closed_val_bot (hInt1.toPar.typed_right)
          subst hu'
          cases hRed; exact absurd rfl ha
  | ite Pc Pc' P1 P1' P2 P2' τ' ē' hIntC hPar1 hPar2 ihc =>
      rcases ProcStep.ite_decomp hStep with ⟨C₁, rfl, hC₁⟩ | ⟨hRed, -⟩
      · obtain ⟨hCR, -, -⟩ := Network.TypedN.inv_ite 𝔽 𝔻 Θ [] _ _ _ _ _ hR
        obtain ⟨Yc, hYc, hParY⟩ := ihc hC₁ hCR
        refine ⟨.ite Yc P1 P2, ?_, .ite [] Yc C₁ P1 P1' P2 P2' τ' ē' hParY hPar1 hPar2⟩
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.ite P1 P2) hYc
      · cases hRed <;> exact absurd rfl ha
  | choose p l A A' τ' ē' hp hPar =>
      have hRed := ProcStep.select_red hStep
      cases hRed
      exact ⟨A, .step _ _ [] _ (.choice p l A), hPar⟩
  | offer p brs brs' τ' ē' hp hNe hLbl hBrs =>
      have hRed := ProcStep.offer_red hStep
      cases hRed
      rename_i l hmem
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
      have hL := hLbl i
      rw [hi] at hL
      cases hb : brs[i]? with
      | none => rw [hb] at hL; simp at hL
      | some b =>
          rw [hb] at hL
          have hb1 : b.1 = l := by simpa using hL
          have hbi : brs[i]? = some (l, b.2) := by rw [hb, ← hb1]
          exact ⟨b.2, .step _ _ [] _ (.offer p l brs b.2 (List.mem_of_getElem? hbi)),
            hBrs i l b.2 R hbi hi⟩
  | fix τk τ' ē' q brs brs' hk hPn hq hNe hLbl hBrs =>
      -- the source fires the same branch; the continuations are related through the
      -- `fix`'s own parallel step
      have hRed := ProcStep.fix_red hStep
      cases hRed with
      | fixOffer _ _ l _ b' hmem =>
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
          have hL := hLbl i
          rw [hi] at hL
          cases hb : brs[i]? with
          | none => rw [hb] at hL; simp at hL
          | some b =>
              rw [hb] at hL
              have hb1 : b.1 = l := by simpa using hL
              have hbi : brs[i]? = some (l, b.2) := by rw [hb, ← hb1]
              refine ⟨_, .step _ _ [] _ (.fixOffer τk q l brs b.2 (List.mem_of_getElem? hbi)), ?_⟩
              exact ParRed.fix_unfold hWFD (.fix [] τk τ' ē' q brs brs' hk hPn hq hNe hLbl hBrs)
                hk hPn (hBrs i l b.2 b' hbi hi)
  | call f ps qs τ' ē' body hD hLen hNodup hΘ =>
      have hRed := ProcStep.call_decomp hStep
      cases hRed; exact absurd rfl ha
  | handle A A' eff tx tk tr eb eb' rb rb' τ' ē' sig hSig hName hLen hNodup hTx hTk hEff hRet hIntBody ihBody =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      rcases ProcStep.handle_decomp hStep with ⟨A₁, rfl, hA₁⟩ | hRed
      · obtain ⟨τ0, ē0, qs0, sig0, -, hSubE, -, -, -, -, -, -, -, -, -, -, hBodyR⟩ :=
          Network.TypedN.inv_handle 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hR
        have hPnBody := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _
          (hIntBody.toPar.typed_right)).2
        have hBodyR' : TypedN 𝔽 𝔻 Θ [] A₁ tr (insert eff ē') :=
          .sub Θ [] _ _ _ _ _ hBodyR
            (Network.TySub.refl Θ _ (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hBodyR).1)
            ⟨fun x hx => by
              rcases EffSet.mem_insert.mp hx with rfl | hx'
              · exact EffSet.mem_insert_self
              · exact EffSet.mem_insert_of_mem (hSubE.1 hx'), hPnBody⟩
        obtain ⟨Y, hY, hParY⟩ := ihBody hA₁ hBodyR'
        refine ⟨.handle Y (.mk eff tx tk eb tr rb), ?_, ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.handle (.mk eff tx tk eb tr rb)) hY
        · exact .handle_qs [] qs Y A₁ eff tx tk tr eb eb' rb rb' τ' ē' sig
            hSig hName hPs hLen hNodup hTx hTk hEff hRet hParY
      · cases hRed <;> exact absurd rfl ha
  | raise sig eff A A' ē0 hSig hName hLen hNodup hPs hInt ih =>
      obtain ⟨A₁, rfl, hA₁⟩ := ProcStep.raise_decomp hStep
      obtain ⟨sig', hSig', hName', -, -, -, -, ⟨ēa, -, hArgR⟩, -⟩ :=
        Network.TypedN.inv_raise 𝔽 𝔻 hWFF Θ [] eff _ _ _ hR
      have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
      subst hsig
      -- the argument's result keeps the argument's row (a received constant is a value)
      have hA₁T : TypedN 𝔽 𝔻 Θ [] A₁
          (Network.substPNamesTy sig'.params eff.params sig'.argType) ē0 := by
        rcases step_result_typed hWFF hWFD hInt.toPar.typed_right hA₁ hArgR with
          hOk | ⟨q, c, -, rfl⟩
        · exact hOk
        · have hPnA := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hArgR
          have hPn0 := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _
            hInt.toPar.typed_right
          exact .sub _ _ _ _ _ ∅ _ (Network.TypedN.val_effectFree _ _ _ _ _ _ _ hArgR)
            (Network.TySub.refl Θ _ hPnA.1) ⟨EffSet.empty_subset _, hPn0.2⟩
      obtain ⟨Y, hY, hParY⟩ := ih hA₁ hA₁T
      refine ⟨.raise eff Y, ?_, .raise [] sig' eff Y A₁ _ hSig hName hLen hNodup hPs hParY⟩
      simpa [Network.Frame.fill] using
        Network.ProcStep.under_frame (Network.Frame.raise eff) hY
  | sub A A' τ₁ τ₂ ē₁ ē₂ hInt hT hE ih =>
      rcases step_result_typed hWFF hWFD (hInt.toPar.typed_right) hStep hR with
        hOk | ⟨q, c, rfl, rfl⟩
      · obtain ⟨Y, hY, hParY⟩ := ih hStep hOk
        exact ⟨Y, hY, .sub [] Y R τ₁ τ₂ ē₁ ē₂ hParY hT hE⟩
      · obtain rfl := ParRedInt.recv_redex_source hInt rfl
        exact ⟨_, hStep, ParRed.refl hR⟩

-- ─── Lemmas 8 and 10, for any action ────────────────────────────────────────

/-- **Lemma 8.**  An administrative prophecy step at the root (`⇝n`) followed by a real step
`a` (typed, as in the paper: `recv` can be typed at any result type) can be reordered: the
real step goes first, leaving the administrative step or nothing.  A silent step needs no
typing of its result (`ncStep_postpone_eps`); any other action uses
`ncStep_postpone_label`. -/
theorem ncStep_postpone (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {M N P : Exp} {a : Network.Action}
    (hM : TypedN 𝔽 𝔻 Θ [] M τ ē)
    (hNC : ProphecyRedNC 𝔽 𝔻 Θ [] ē M N)
    (hStep : Network.ProcStep 𝔽 𝔻 N a P)
    (hP : TypedN 𝔽 𝔻 Θ [] P τ ē) :
    ∃ Q, Network.ProcStep 𝔽 𝔻 M a Q ∧ (Q = P ∨ ProphecyRedNC 𝔽 𝔻 Θ [] ē Q P) := by
  by_cases ha : a = .ε
  · subst ha; exact ncStep_postpone_eps hWFF hWFD hM hNC hStep
  · obtain ⟨Q, hMQ, -, hQ⟩ := ncStep_postpone_label hWFF hWFD ha hM hNC hStep hP
    exact ⟨Q, hMQ, hQ⟩

/-- **Lemma 10 (Postponement).**  An internal parallel step followed by a real step `a`
(typed, as in the paper) can be reordered: the real step goes first, followed by a
(not necessarily internal) parallel step.  A silent step needs no typing of its result
(`ParRedInt.postpone_eps`); any other action uses `ParRedInt.postpone_label`. -/
theorem ParRedInt.postpone (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {M N P : Exp} {a : Network.Action}
    (h : ParRedInt 𝔽 𝔻 Θ [] τ ē M N)
    (hStep : Network.ProcStep 𝔽 𝔻 N a P)
    (hP : TypedN 𝔽 𝔻 Θ [] P τ ē) :
    ∃ N', Network.ProcStep 𝔽 𝔻 M a N' ∧ ParRed 𝔽 𝔻 Θ [] τ ē N' P := by
  by_cases ha : a = .ε
  · subst ha; exact h.postpone_eps hWFF hWFD hStep
  · exact h.postpone_label hWFF hWFD ha hStep hP

end Prophecy
end EnChor
