import Choreff.Network.Subst.Comp
import Choreff.Network.Typing.Substitution

/-!
# Evaluation contexts

Typing facts for `TypedEC` (`TypedEC.effSet`, `TypedEC.weaken_general`, `TypedEC.subst`) and how an evaluation context can decompose a `raise`.
-/

namespace Choreff.Network

-- Inversion for `⊕_p l P` (the `TypedN.inv_offer` of `select`).
lemma TypedN.inv_choose {𝔽 : List EffSig} {𝔻 : List ProcDef}
    (Θ : PCtx) (Γ : TyCtx) (p : PName) (l : BrLabel) (P : Exp) (τ : Ty) (ē : EffSet)
    (hM : TypedN 𝔽 𝔻 Θ Γ (.select p l P) τ ē) :
    p ∈ Θ ∧ TypedN 𝔽 𝔻 Θ Γ P τ ē := by
  generalize h : (Exp.select p l P) = M at hM
  induction hM generalizing P with
  | choose Γ p' l' P' τ' ē' hp hP =>
      simp only [Exp.select.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hp, hP⟩
  | sub Γ Q τ1 τ2 ē1 ē2 hInner hTySub hEffSub ih =>
      obtain ⟨hp, hP⟩ := ih P h
      exact ⟨hp, .sub Θ Γ P τ1 τ2 ē1 ē2 hP hTySub hEffSub⟩
  | _ => simp at h

-- An evaluation context can only add effects at its `handle` frames, so the
-- hole's row is contained in the result's row together with the bound handlers.
-- Used both by `prophecyRed_preservation`'s `commute` case and (for the
-- unhandled-raise argument) by `raise_prophecy_converse`.
lemma TypedEC.effSet {𝔽 : List EffSig} {𝔻 : List ProcDef} {Θ : PCtx} {Γ : TyCtx}
    {ℰ : EvalCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : EffSet}
    (h : TypedEC 𝔽 𝔻 Θ Γ ℰ τ₁ τ₂ ē₁ ē₂) :
    ∀ e ∈ ē₁, e ∈ ē₂ ∨ e ∈ ℰ.boundHandlers := by
  induction h with
  | empty τ ē _ _ => intro e he; exact Or.inl he
  | appL rest P2 _ _ _ _ _ _ _ ih =>
      intro e he
      rcases ih e he with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [EvalCtx.boundHandlers] using h2)
  | appR rest w _ _ _ _ _ _ _ ih =>
      intro e he
      rcases ih e he with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [EvalCtx.boundHandlers] using h2)
  | appLBot rest P2 _ _ _ _ _ ih =>
      intro e he
      rcases ih e he with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [EvalCtx.boundHandlers] using h2)
  | appRBot rest w _ _ _ _ _ ih =>
      intro e he
      rcases ih e he with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [EvalCtx.boundHandlers] using h2)
  | ite rest Pt Pe _ _ _ _ _ _ _ ih =>
      intro e he
      rcases ih e he with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [EvalCtx.boundHandlers] using h2)
  | handle rest hd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      intro e he
      rcases EffSet.mem_insert.mp he with rfl | he'
      · exact Or.inr (by simp [EvalCtx.boundHandlers])
      · rcases ih e he' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simp [EvalCtx.boundHandlers]; exact Or.inr h2)
  | raise rest _ _ _ _ eff _ _ _ _ _ _ ih =>
      -- the frame only adds `eff` going outward
      intro e he
      rcases ih e (EffSet.mem_insert_of_mem he) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [EvalCtx.boundHandlers] using h2)
  | sub ℰ' _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 _ ih =>
      intro e he
      rcases ih e (hE1.1 he) with h1 | h2
      · exact Or.inl (hE2.1 h1)
      · exact Or.inr h2

-- Weakening for `TypedEC` in the general position `Γ₁ ++ Δ ++ Γ`
-- (`TypedEC.weaken` only covers the outermost prefix, but a
-- `Network.Context` grows the context under its binders).
lemma TypedEC.weaken_general {𝔽 : List EffSig} {𝔻 : List ProcDef} {Θ : PCtx}
    (Γ₁ Δ Γ : TyCtx) {ℰ : EvalCtx} {τ1 τ2 : Ty} {ē1 ē2 : EffSet}
    (h : TypedEC 𝔽 𝔻 Θ (Γ₁ ++ Γ) ℰ τ1 τ2 ē1 ē2) :
    TypedEC 𝔽 𝔻 Θ (Γ₁ ++ Δ ++ Γ) (shiftEvalCtx Γ₁.length Δ.length ℰ) τ1 τ2 ē1 ē2 := by
  generalize hΓ : Γ₁ ++ Γ = Γ' at h
  induction h generalizing Γ₁ with
  | empty τ ē hPnτ hPnē => exact .empty τ ē hPnτ hPnē
  | appL rest P2 τ2' τ3 τr ē ēr hP2 hRest ih =>
      subst hΓ
      exact .appL _ _ τ2' τ3 τr ē ēr
        (TypedN.weaken_general 𝔽 𝔻 Θ Γ Δ Γ₁ P2 τ2' ē hP2) (ih Γ₁ rfl)
  | raise rest τr ē0 ēr sig eff hSig hName hLen hNodup hPs hRest ih =>
      subst hΓ
      exact .raise _ τr ē0 ēr sig eff hSig hName hLen hNodup hPs (ih Γ₁ rfl)
  | appR rest w τ2' τ3 τr ē ēr hV hRest ih =>
      subst hΓ
      refine .appR _ _ τ2' τ3 τr ē ēr ?_ (ih Γ₁ rfl)
      have := TypedN.weaken_general 𝔽 𝔻 Θ Γ Δ Γ₁ (.val w) (.arrow τ2' ē τ3) ∅ hV
      simpa [shiftExp] using this
  | appLBot rest P2 τr ē ēr hP2 hRest ih =>
      subst hΓ
      exact .appLBot _ _ τr ē ēr
        (TypedN.weaken_general 𝔽 𝔻 Θ Γ Δ Γ₁ P2 .bot ē hP2) (ih Γ₁ rfl)
  | appRBot rest w τr ē ēr hV hRest ih =>
      subst hΓ
      refine .appRBot _ _ τr ē ēr ?_ (ih Γ₁ rfl)
      have := TypedN.weaken_general 𝔽 𝔻 Θ Γ Δ Γ₁ (.val w) .bot ∅ hV
      simpa [shiftExp] using this
  | ite rest Pt Pe τ2' τr ē ēr hPt hPe hRest ih =>
      subst hΓ
      exact .ite _ _ _ τ2' τr ē ēr
        (TypedN.weaken_general 𝔽 𝔻 Θ Γ Δ Γ₁ Pt τ2' ē hPt)
        (TypedN.weaken_general 𝔽 𝔻 Θ Γ Δ Γ₁ Pe τ2' ē hPe) (ih Γ₁ rfl)
  | handle rest hd τ2' τr ē ēr sig hSig hName hLen hNodup hEffTy hContTy hSubΘ hPnRet hEffBody hRetBody hRest ih =>
      generalize hSigPs : sig.params = qs at hLen hEffTy hContTy
      subst hΓ
      cases hd with
      | mk eff tx tk be tr br =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at *
        refine .handle_qs _ (Handler.mk eff tx tk (shiftExp (Γ₁.length + 2) Δ.length be) tr
            (shiftExp (Γ₁.length + 1) Δ.length br)) τ2' τr ē ēr qs sig
          hSig hName hSigPs hLen hNodup ?_ ?_ hSubΘ (by simpa [Handler.retVarTy] using hPnRet) ?_ ?_ (ih Γ₁ rfl)
        · simpa [Handler.effVarTy] using hEffTy
        · simpa [Handler.contVarTy] using hContTy
        · simp only [Handler.contVarTy, Handler.effVarTy, Handler.effBody]
          have := TypedN.weaken_general 𝔽 𝔻 Θ Γ Δ (tk :: tx :: Γ₁) be τ2' ē
            (by simpa using hEffBody)
          simpa using this
        · simp only [Handler.retVarTy, Handler.retBody]
          have := TypedN.weaken_general 𝔽 𝔻 Θ Γ Δ (tr :: Γ₁) br τ2' ē
            (by simpa using hRetBody)
          simpa using this
  | sub ℰ' τ1' τ2' τ1'' τ2'' ē1' ē2' ē1'' ē2'' hT1 hT2 hE1 hE2 hInner ih =>
      exact .sub _ _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 (ih Γ₁ hΓ)

-- With `TypedEC.empty`/`TypedEC.handle` carrying their pn side conditions, a
-- context typing pins down that all four of its indices are well scoped.  This
-- is what makes `TySub.refl` available when inverting a `Network.TypedContext`
-- through its `sub` wrappers.

-- Replacing the argument of a singleton `appL` context.  Stated as a swap
-- rather than an inversion because a `sub` wrapper can make the hole type
-- something other than a syntactic arrow (`.bot`, say), so there is no usable
-- equation to invert to — but the *argument's* typing can still be transported.

-- ─── Looking at an `EvalCtx` from the outside ────────────────────────────────
--
-- `EvalCtx.fill` folds from the left, so the *last* frame is the outermost one.
-- The `raise_prophecy` case analysis is outside-in (it has to match a
-- `Network.Context`, whose `frame` constructor puts its frame outermost), so it
-- needs the snoc view.

theorem EvalCtx.fill_snoc (ℰ : EvalCtx) (ℱ : Frame) (P : Exp) :
    (ℰ ++ [ℱ]).fill P = ℱ.fill (ℰ.fill P) := by
  simp [EvalCtx.fill, List.foldl_append]

theorem EvalCtx.eq_nil_or_snoc (ℰ : EvalCtx) :
    ℰ = [] ∨ ∃ (ℰ₀ : EvalCtx) (ℱ : Frame), ℰ = ℰ₀ ++ [ℱ] := by
  rcases ℰ.eq_nil_or_concat with h | ⟨ℰ₀, ℱ, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨ℰ₀, ℱ, by simpa [List.concat_eq_append] using h⟩

theorem EvalCtx.mem_boundHandlers_snoc (ℰ : EvalCtx) (ℱ : Frame) (e : Effect) :
    e ∈ (ℰ ++ [ℱ]).boundHandlers ↔
      e ∈ ℰ.boundHandlers ∨ e ∈ EvalCtx.boundHandlers [ℱ] := by
  induction ℰ with
  | nil => simp [EvalCtx.boundHandlers]
  | cons ℱ' rest ih =>
      cases ℱ' <;> simp [EvalCtx.boundHandlers, ih, or_assoc]

theorem shiftEvalCtx_snoc (c d : Nat) (ℰ : EvalCtx) (ℱ : Frame) :
    shiftEvalCtx c d (ℰ ++ [ℱ]) = shiftEvalCtx c d ℰ ++ [shiftFrame c d ℱ] := by
  simp [shiftEvalCtx]

theorem EvalCtx.fill_nil (P : Exp) : EvalCtx.fill [] P = P := rfl

-- An evaluation context around an *application* never yields a value.
-- Ordinary silent steps compose with a frame.  Needed by
-- `raise_prophecy_converse`, whose left disjunct has to be rebuilt as the
-- recursion returns through each layer.
theorem ProcStep.under_frame {𝔽 : List EffSig} {𝔻 : List ProcDef} (ℱ : Frame)
    {X Y : Exp} {a : Action} (h : ProcStep 𝔽 𝔻 X a Y) :
    ProcStep 𝔽 𝔻 (ℱ.fill X) a (ℱ.fill Y) := by
  cases h with
  | step P P' ℰn a hRed =>
      have hs := ProcStep.step P P' (ℰn ++ [ℱ]) a hRed
      rwa [EvalCtx.fill_snoc, EvalCtx.fill_snoc] at hs

theorem ProcEpsStar.under_frame {𝔽 : List EffSig} {𝔻 : List ProcDef} (ℱ : Frame) {X Y : Exp}
    (h : ProcEpsStar 𝔽 𝔻 X Y) : ProcEpsStar 𝔽 𝔻 (ℱ.fill X) (ℱ.fill Y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (ProcStep.under_frame ℱ hstep)

-- Frames are injective on non-value holes.  `appL`/`appR` is the only genuine
-- ambiguity (`V P` can be read either way), and it needs the function position
-- to be a value — which is exactly what the hypotheses exclude.
theorem Frame.fill_inj_of_ne_val {ℱ' ℱ'' : Frame} {X Y : Exp}
    (hX : ∀ w, X ≠ .val w) (hY : ∀ w, Y ≠ .val w)
    (hEq : ℱ'.fill X = ℱ''.fill Y) : ℱ' = ℱ'' ∧ X = Y := by
  cases ℱ' <;> cases ℱ'' <;>
    simp only [Frame.fill, Exp.app.injEq, Exp.ite.injEq, Exp.handle.injEq,
      Exp.raise.injEq, Exp.val.injEq, Frame.appL.injEq, Frame.appR.injEq, Frame.ite.injEq,
      Frame.handle.injEq, Frame.raise.injEq, reduceCtorEq] at hEq ⊢
  · exact ⟨hEq.2, hEq.1⟩                 -- appL / appL
  · exact absurd hEq.1 (hX _)            -- appL / appR
  · exact absurd hEq.1.symm (hY _)       -- appR / appL
  · exact ⟨hEq.1, hEq.2⟩                 -- appR / appR
  · exact ⟨⟨hEq.2.1, hEq.2.2⟩, hEq.1⟩    -- ite  / ite
  · exact ⟨hEq.2, hEq.1⟩                 -- handle / handle
  · exact ⟨hEq.1, hEq.2⟩                 -- raise / raise

-- An evaluation context around a `raise` never yields a value.
theorem EvalCtx.fill_raise_ne_val (ℰ : EvalCtx) (e : Effect) (P : Exp) (w : Val) :
    ℰ.fill (.raise e P) ≠ .val w := by
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · simp [EvalCtx.fill_nil]
  · rw [EvalCtx.fill_snoc]; cases ℱ' <;> simp [Frame.fill]

-- Decomposing a term as "evaluation context around a raise" is unique.
-- This is what rules out a `p-handle` step catching a *different* effect than
-- the one sitting in the evaluation position.
theorem EvalCtx.raise_decomp_unique :
    ∀ (ℰ₁ ℰ₂ : EvalCtx) (e₁ e₂ : Effect) (u₁ u₂ : Val),
      ℰ₁.fill (.raise e₁ (.val u₁)) = ℰ₂.fill (.raise e₂ (.val u₂)) →
      ℰ₁ = ℰ₂ ∧ e₁ = e₂ ∧ u₁ = u₂ := by
  intro ℰ₁
  induction ℰ₁ using List.reverseRecOn with
  | nil =>
      intro ℰ₂ e₁ e₂ u₁ u₂ hEq
      rw [EvalCtx.fill_nil] at hEq
      rcases EvalCtx.eq_nil_or_snoc ℰ₂ with rfl | ⟨ℰ₀, ℱ', rfl⟩
      · rw [EvalCtx.fill_nil] at hEq
        simp only [Exp.raise.injEq, Exp.val.injEq] at hEq
        exact ⟨rfl, hEq.1, hEq.2⟩
      · exfalso
        rw [EvalCtx.fill_snoc] at hEq
        cases ℱ' <;> simp only [Frame.fill, Exp.raise.injEq, reduceCtorEq] at hEq
        exact absurd hEq.2.symm (EvalCtx.fill_raise_ne_val ℰ₀ _ _ _)
  | append_singleton ℰ₀ ℱ' ih =>
      intro ℰ₂ e₁ e₂ u₁ u₂ hEq
      rw [EvalCtx.fill_snoc] at hEq
      rcases EvalCtx.eq_nil_or_snoc ℰ₂ with rfl | ⟨ℰ₀', ℱ'', rfl⟩
      · exfalso
        rw [EvalCtx.fill_nil] at hEq
        cases ℱ' <;> simp only [Frame.fill, Exp.raise.injEq, reduceCtorEq] at hEq
        exact absurd hEq.2 (EvalCtx.fill_raise_ne_val ℰ₀ _ _ _)
      · rw [EvalCtx.fill_snoc] at hEq
        obtain ⟨rfl, hInner⟩ := Frame.fill_inj_of_ne_val
          (fun w => EvalCtx.fill_raise_ne_val ℰ₀ _ _ w)
          (fun w => EvalCtx.fill_raise_ne_val ℰ₀' _ _ w) hEq
        obtain ⟨rfl, rfl, rfl⟩ := ih ℰ₀' e₁ e₂ u₁ u₂ hInner
        exact ⟨rfl, rfl, rfl⟩

-- Shape facts about `ℰ.fill` of a raise, used to show it is stuck.
-- A raise-in-context is never a fully applied redex: with an empty context it is
-- a `raise`, and otherwise the hole sits in a non-value argument position.
theorem EvalCtx.fill_raise_ne_app_val {ℰ : EvalCtx} {eff : Effect} {v w u : Val} :
    ℰ.fill (.raise eff (.val v)) ≠ .app (.val w) (.val u) := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases ℱ' <;> simp only [Frame.fill, Exp.app.injEq, Exp.val.injEq, reduceCtorEq] at hEq
    · exact absurd hEq.1 (EvalCtx.fill_raise_ne_val ℰ₀ _ _ _)
    · exact absurd hEq.2 (EvalCtx.fill_raise_ne_val ℰ₀ _ _ _)

theorem EvalCtx.fill_raise_ne_ite {ℰ : EvalCtx} {eff : Effect} {v w : Val} {pt pe : Exp} :
    ℰ.fill (.raise eff (.val v)) ≠ .ite (.val w) pt pe := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases ℱ' <;> simp only [Frame.fill, Exp.ite.injEq, reduceCtorEq] at hEq
    exact absurd hEq.1 (EvalCtx.fill_raise_ne_val ℰ₀ _ _ _)

theorem EvalCtx.fill_raise_ne_call {ℰ : EvalCtx} {eff : Effect} {v : Val}
    {f : ProcName} {ps : List PName} :
    ℰ.fill (.raise eff (.val v)) ≠ .call f ps := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases ℱ' <;> simp [Frame.fill] at hEq

theorem EvalCtx.fill_raise_ne_fix {ℰ : EvalCtx} {eff : Effect} {v : Val}
    {t : Ty} {q : PName} {brs : List (BrLabel × Exp)} :
    ℰ.fill (.raise eff (.val v)) ≠ .fix t q brs := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases ℱ' <;> simp [Frame.fill] at hEq

theorem EvalCtx.fill_raise_ne_offer {ℰ : EvalCtx} {eff : Effect} {v : Val}
    {p : PName} {brs : List (BrLabel × Exp)} :
    ℰ.fill (.raise eff (.val v)) ≠ .offer p brs := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases ℱ' <;> simp [Frame.fill] at hEq

theorem EvalCtx.fill_raise_ne_select {ℰ : EvalCtx} {eff : Effect} {v : Val}
    {p : PName} {l : BrLabel} {P : Exp} :
    ℰ.fill (.raise eff (.val v)) ≠ .select p l P := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases ℱ' <;> simp [Frame.fill] at hEq

-- The general frame-shape fact: if the term is `ℱ[X]` with `X` not a value,
-- then `ℱ` *is* the outermost frame of `ℰ`.  Subsumes the individual shape
-- lemmas above for the `raise_prophecy` case analysis.
theorem EvalCtx.fill_raise_frame_shape {ℰ : EvalCtx} {eff : Effect} {v : Val}
    {ℱ : Frame} {X : Exp} (hX : ∀ w, X ≠ .val w)
    (hEq : ℰ.fill (.raise eff (.val v)) = ℱ.fill X) :
    ∃ ℰ₀ : EvalCtx, ℰ = ℰ₀ ++ [ℱ] ∧
      X = ℰ₀.fill (.raise eff (.val v)) := by
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · exfalso
    rw [EvalCtx.fill_nil] at hEq
    cases ℱ <;> simp only [Frame.fill, Exp.raise.injEq, reduceCtorEq] at hEq
    exact absurd hEq.2.symm (hX _)
  · rw [EvalCtx.fill_snoc] at hEq
    obtain ⟨rfl, hInner⟩ := Frame.fill_inj_of_ne_val
      (fun w => EvalCtx.fill_raise_ne_val ℰ₀ _ _ w) hX hEq
    exact ⟨ℰ₀, rfl, hInner.symm⟩

-- `v X` at the root: the raise necessarily sits in `X` under an `appR` frame.
-- (Unlike the old applied-raise form, the empty-context reading is impossible:
-- `raise e v` is not an application.  The `appL` reading would need
-- `ℰ₀.fill …` to be a value.)
theorem EvalCtx.fill_raise_appR_shape {ℰ : EvalCtx} {eff : Effect} {v w : Val} {X : Exp}
    (hEq : ℰ.fill (.raise eff (.val v)) = .app (.val w) X) :
    ∃ ℰ₀ : EvalCtx, ℰ = ℰ₀ ++ [.appR w] ∧
      X = ℰ₀.fill (.raise eff (.val v)) := by
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases ℱ' <;> simp only [Frame.fill, Exp.app.injEq, Exp.val.injEq, reduceCtorEq] at hEq
    · exact absurd hEq.1 (EvalCtx.fill_raise_ne_val ℰ₀ _ _ _)
    · exact ⟨ℰ₀, by rw [hEq.1], hEq.2.symm⟩

-- A `raise` at the root: either the whole term *is* the raise redex (empty
-- context), or the raise sits inside `X` under a `raise` frame.  This is the
-- decomposition that exposes the "step inside the raise's argument" case.
theorem EvalCtx.fill_raise_raise_shape {ℰ : EvalCtx} {eff e : Effect} {v : Val} {X : Exp}
    (hEq : ℰ.fill (.raise eff (.val v)) = .raise e X) :
    (ℰ = [] ∧ e = eff ∧ X = .val v) ∨
    (∃ ℰ₀ : EvalCtx, ℰ = ℰ₀ ++ [.raise e] ∧
      X = ℰ₀.fill (.raise eff (.val v))) := by
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · rw [EvalCtx.fill_nil] at hEq
    simp only [Exp.raise.injEq] at hEq
    exact Or.inl ⟨rfl, hEq.1.symm, hEq.2.symm⟩
  · rw [EvalCtx.fill_snoc] at hEq
    cases ℱ' <;> simp only [Frame.fill, Exp.raise.injEq, reduceCtorEq] at hEq
    exact Or.inr ⟨ℰ₀, by rw [hEq.1], hEq.2.symm⟩

-- A `handle` at the root can only come from a `handle` frame at the outside.
theorem EvalCtx.fill_raise_handle_shape {ℰ : EvalCtx} {eff : Effect} {v : Val}
    {X : Exp} {H : Handler}
    (hEq : ℰ.fill (.raise eff (.val v)) = .handle X H) :
    ∃ ℰ₀ : EvalCtx, ℰ = ℰ₀ ++ [.handle H] ∧
      X = ℰ₀.fill (.raise eff (.val v)) := by
  rcases EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨ℰ₀, ℱ', rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases ℱ' <;> simp only [Frame.fill, Exp.handle.injEq, reduceCtorEq] at hEq
    exact ⟨ℰ₀, by rw [hEq.2], hEq.1.symm⟩

-- `ℰ[raise_eff v]` is stuck, provided `eff` is not caught inside `ℰ`.  The only
-- rule that could fire is `pHandle`, and `raise_decomp_unique` forces it to
-- catch `eff` itself — which `hNB` forbids.
theorem raise_not_redex {𝔽 : List EffSig} {𝔻 : List ProcDef}
    {ℰ : EvalCtx} {eff : Effect} {v : Val} {Q : Exp}
    (hNB : eff ∉ ℰ.boundHandlers) :
    ¬ ProcRed 𝔽 𝔻 (ℰ.fill (.raise eff (.val v))) .ε Q := by
  intro h
  generalize hS : ℰ.fill (.raise eff (.val v)) = S at h
  cases h with
  | pApp ty body v0 => exact EvalCtx.fill_raise_ne_app_val hS
  | pBot => exact EvalCtx.fill_raise_ne_app_val hS
  | pIfTrue pt pe => exact EvalCtx.fill_raise_ne_ite hS
  | pIfFalse pt pe => exact EvalCtx.fill_raise_ne_ite hS
  | pDef f ps qs ty ē body _ _ => exact EvalCtx.fill_raise_ne_call hS
  | pReturn hd v0 =>
      obtain ⟨ℰ₀, rfl, hX⟩ := EvalCtx.fill_raise_handle_shape hS
      exact absurd hX.symm (EvalCtx.fill_raise_ne_val ℰ₀ _ _ _)
  | pHandle ℰ'' hd v0 sig hbh hsig hname =>
      obtain ⟨ℰ₀, rfl, hX⟩ := EvalCtx.fill_raise_handle_shape hS
      obtain ⟨rfl, rfl, -⟩ := EvalCtx.raise_decomp_unique ℰ₀ ℰ'' eff hd.eff v v0 hX.symm
      exact hNB ((EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
        (Or.inr (by simp [EvalCtx.boundHandlers])))

-- Substitution for `TypedEC` — the `TypedN.subst_general` of evaluation
-- contexts.
lemma TypedEC.subst {𝔽 : List EffSig} {𝔻 : List ProcDef} {Θ : PCtx}
    {Γ₁ Γ : TyCtx} {v : Val} {τ₂ : Ty} {ē₂ : EffSet}
    (hv : TypedN 𝔽 𝔻 Θ Γ (.val v) τ₂ ē₂)
    {ℰ : EvalCtx} {τ1 τ2 : Ty} {ē1 ē2 : EffSet}
    (h : TypedEC 𝔽 𝔻 Θ (Γ₁ ++ τ₂ :: Γ) ℰ τ1 τ2 ē1 ē2) :
    TypedEC 𝔽 𝔻 Θ (Γ₁ ++ Γ) (substEvalCtx Γ₁.length v ℰ) τ1 τ2 ē1 ē2 := by
  generalize hΓ : Γ₁ ++ τ₂ :: Γ = Γ' at h
  induction h generalizing Γ₁ with
  | empty τ ē hPnτ hPnē => exact .empty τ ē hPnτ hPnē
  | appL rest P2 τ2' τ3 τr ē ēr hP2 hRest ih =>
      subst hΓ
      exact .appL _ _ τ2' τ3 τr ē ēr
        (TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P2 v τ2' τ₂ ē ē₂ hP2 hv) (ih rfl)
  | raise rest τr ē0 ēr sig eff hSig hName hLen hNodup hPs hRest ih =>
      subst hΓ
      exact .raise _ τr ē0 ēr sig eff hSig hName hLen hNodup hPs (ih rfl)
  | appR rest w τ2' τ3 τr ē ēr hV hRest ih =>
      subst hΓ
      refine .appR _ _ τ2' τ3 τr ē ēr ?_ (ih rfl)
      have := TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ (.val w) v (.arrow τ2' ē τ3) τ₂ ∅ ē₂ hV hv
      simpa [substExp] using this
  | appLBot rest P2 τr ē ēr hP2 hRest ih =>
      subst hΓ
      exact .appLBot _ _ τr ē ēr
        (TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P2 v .bot τ₂ ē ē₂ hP2 hv) (ih rfl)
  | appRBot rest w τr ē ēr hV hRest ih =>
      subst hΓ
      refine .appRBot _ _ τr ē ēr ?_ (ih rfl)
      have := TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ (.val w) v .bot τ₂ ∅ ē₂ hV hv
      simpa [substExp] using this
  | ite rest Pt Pe τ2' τr ē ēr hPt hPe hRest ih =>
      subst hΓ
      exact .ite _ _ _ τ2' τr ē ēr
        (TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ Pt v τ2' τ₂ ē ē₂ hPt hv)
        (TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ Pe v τ2' τ₂ ē ē₂ hPe hv) (ih rfl)
  | handle rest hd τ2' τr ē ēr sig hSig hName hLen hNodup hEffTy hContTy hSubΘ hPnRet hEffBody hRetBody hRest ih =>
      generalize hSigPs : sig.params = qs at hLen hEffTy hContTy
      subst hΓ
      cases hd with
      | mk eff tx tk be tr br =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at *
        refine .handle_qs _ (Handler.mk eff tx tk (substExp (Γ₁.length + 2) v be) tr
            (substExp (Γ₁.length + 1) v br)) τ2' τr ē ēr qs sig
          hSig hName hSigPs hLen hNodup ?_ ?_ hSubΘ (by simpa [Handler.retVarTy] using hPnRet) ?_ ?_ (ih rfl)
        · simpa [Handler.effVarTy] using hEffTy
        · simpa [Handler.contVarTy] using hContTy
        · simp only [Handler.contVarTy, Handler.effVarTy, Handler.effBody]
          have := TypedN.subst_general 𝔽 𝔻 Θ (tk :: tx :: Γ₁) Γ be v τ2' τ₂ ē ē₂
            (by simpa using hEffBody) hv
          simpa using this
        · simp only [Handler.retVarTy, Handler.retBody]
          have := TypedN.subst_general 𝔽 𝔻 Θ (tr :: Γ₁) Γ br v τ2' τ₂ ē ē₂
            (by simpa using hRetBody) hv
          simpa using this
  | sub ℰ' τ1' τ2' τ1'' τ2'' ē1' ē2' ē1'' ē2'' hT1 hT2 hE1 hE2 hInner ih =>
      exact .sub _ _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 (ih hΓ)

end Choreff.Network
