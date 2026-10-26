import Choreff.Network.Subst.Comp
import Choreff.Network.Typing.Substitution

/-!
# Evaluation contexts

Typing facts for `TypedEC` (`TypedEC.effSet`, `TypedEC.weaken_general`, `TypedEC.subst`) and how an evaluation context can decompose a `raise`.
-/

namespace Choreff.Network

-- Inversion for `⊕_p l P` (the `TypedN.inv_offer` of `select`).
lemma TypedN.inv_choose {F : List EffSig} {D : List ProcDef}
    (Θ : PCtx) (Γ : TyCtx) (p : PName) (l : BrLabel) (P : Proc) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.select p l P) τ ē) :
    p ∈ Θ ∧ TypedN F D Θ Γ P τ ē := by
  generalize h : (Proc.select p l P) = M at hM
  induction hM generalizing P with
  | choose Γ p' l' P' τ' ē' hp hP =>
      simp only [Proc.select.injEq] at h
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
lemma TypedEC.effSet {F : List EffSig} {D : List ProcDef} {Θ : PCtx} {Γ : TyCtx}
    {ctx : EvalCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (h : TypedEC F D Θ Γ ctx τ₁ τ₂ ē₁ ē₂) :
    ∀ e ∈ ē₁, e ∈ ē₂ ∨ e ∈ ctx.boundHandlers := by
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
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [EvalCtx.boundHandlers])
      · rcases ih e he' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simp [EvalCtx.boundHandlers]; exact Or.inr h2)
  | raise rest _ _ _ _ eff _ _ _ _ _ _ ih =>
      -- the frame only adds `eff` going outward
      intro e he
      rcases ih e (List.mem_cons_of_mem _ he) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [EvalCtx.boundHandlers] using h2)
  | sub ctx' _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 _ ih =>
      intro e he
      rcases ih e (hE1.1 he) with h1 | h2
      · exact Or.inl (hE2.1 h1)
      · exact Or.inr h2

-- Weakening for `TypedEC` in the general position `Γ₁ ++ Δ ++ Γ`
-- (`TypedEC.weaken` only covers the outermost prefix, but a
-- `Network.Context` grows the context under its binders).
lemma TypedEC.weaken_general {F : List EffSig} {D : List ProcDef} {Θ : PCtx}
    (Γ₁ Δ Γ : TyCtx) {ctx : EvalCtx} {τ1 τ2 : Ty} {ē1 ē2 : List Effect}
    (h : TypedEC F D Θ (Γ₁ ++ Γ) ctx τ1 τ2 ē1 ē2) :
    TypedEC F D Θ (Γ₁ ++ Δ ++ Γ) (shiftEvalCtx Γ₁.length Δ.length ctx) τ1 τ2 ē1 ē2 := by
  generalize hΓ : Γ₁ ++ Γ = Γ' at h
  induction h generalizing Γ₁ with
  | empty τ ē hPnτ hPnē => exact .empty τ ē hPnτ hPnē
  | appL rest P2 τ2' τ3 τr ē ēr hP2 hRest ih =>
      subst hΓ
      exact .appL _ _ τ2' τ3 τr ē ēr
        (TypedN.weaken_general F D Θ Γ Δ Γ₁ P2 τ2' ē hP2) (ih Γ₁ rfl)
  | raise rest τr ē0 ēr sig eff hSig hName hLen hNodup hPs hRest ih =>
      subst hΓ
      exact .raise _ τr ē0 ēr sig eff hSig hName hLen hNodup hPs (ih Γ₁ rfl)
  | appR rest w τ2' τ3 τr ē ēr hV hRest ih =>
      subst hΓ
      refine .appR _ _ τ2' τ3 τr ē ēr ?_ (ih Γ₁ rfl)
      have := TypedN.weaken_general F D Θ Γ Δ Γ₁ (.val w) (.arrow τ2' ē τ3) [] hV
      simpa [shiftProc] using this
  | appLBot rest P2 τr ē ēr hP2 hRest ih =>
      subst hΓ
      exact .appLBot _ _ τr ē ēr
        (TypedN.weaken_general F D Θ Γ Δ Γ₁ P2 .bot ē hP2) (ih Γ₁ rfl)
  | appRBot rest w τr ē ēr hV hRest ih =>
      subst hΓ
      refine .appRBot _ _ τr ē ēr ?_ (ih Γ₁ rfl)
      have := TypedN.weaken_general F D Θ Γ Δ Γ₁ (.val w) .bot [] hV
      simpa [shiftProc] using this
  | ite rest Pt Pe τ2' τr ē ēr hPt hPe hRest ih =>
      subst hΓ
      exact .ite _ _ _ τ2' τr ē ēr
        (TypedN.weaken_general F D Θ Γ Δ Γ₁ Pt τ2' ē hPt)
        (TypedN.weaken_general F D Θ Γ Δ Γ₁ Pe τ2' ē hPe) (ih Γ₁ rfl)
  | handle rest hd τ2' τr ē ēr sig hSig hName hLen hNodup hEffTy hContTy hSubΘ hPnRet hEffBody hRetBody hRest ih =>
      generalize hSigPs : sig.params = qs at hLen hEffTy hContTy
      subst hΓ
      cases hd with
      | mk eff tx tk be tr br =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at *
        refine .handle_qs _ (Handler.mk eff tx tk (shiftProc (Γ₁.length + 2) Δ.length be) tr
            (shiftProc (Γ₁.length + 1) Δ.length br)) τ2' τr ē ēr qs sig
          hSig hName hSigPs hLen hNodup ?_ ?_ hSubΘ (by simpa [Handler.retVarTy] using hPnRet) ?_ ?_ (ih Γ₁ rfl)
        · simpa [Handler.effVarTy] using hEffTy
        · simpa [Handler.contVarTy] using hContTy
        · simp only [Handler.contVarTy, Handler.effVarTy, Handler.effBody]
          have := TypedN.weaken_general F D Θ Γ Δ (tk :: tx :: Γ₁) be τ2' ē
            (by simpa using hEffBody)
          simpa using this
        · simp only [Handler.retVarTy, Handler.retBody]
          have := TypedN.weaken_general F D Θ Γ Δ (tr :: Γ₁) br τ2' ē
            (by simpa using hRetBody)
          simpa using this
  | sub ctx' τ1' τ2' τ1'' τ2'' ē1' ē2' ē1'' ē2'' hT1 hT2 hE1 hE2 hInner ih =>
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

theorem EvalCtx.fill_snoc (ctx : EvalCtx) (f : Frame) (P : Proc) :
    (ctx ++ [f]).fill P = f.fill (ctx.fill P) := by
  simp [EvalCtx.fill, List.foldl_append]

theorem EvalCtx.eq_nil_or_snoc (ctx : EvalCtx) :
    ctx = [] ∨ ∃ (ctx₀ : EvalCtx) (f : Frame), ctx = ctx₀ ++ [f] := by
  rcases ctx.eq_nil_or_concat with h | ⟨ctx₀, f, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨ctx₀, f, by simpa [List.concat_eq_append] using h⟩

theorem EvalCtx.mem_boundHandlers_snoc (ctx : EvalCtx) (f : Frame) (e : Effect) :
    e ∈ (ctx ++ [f]).boundHandlers ↔
      e ∈ ctx.boundHandlers ∨ e ∈ EvalCtx.boundHandlers [f] := by
  induction ctx with
  | nil => simp [EvalCtx.boundHandlers]
  | cons g rest ih =>
      cases g <;> simp [EvalCtx.boundHandlers, ih, or_assoc]

theorem shiftEvalCtx_snoc (c d : Nat) (ctx : EvalCtx) (f : Frame) :
    shiftEvalCtx c d (ctx ++ [f]) = shiftEvalCtx c d ctx ++ [shiftFrame c d f] := by
  simp [shiftEvalCtx]

theorem EvalCtx.fill_nil (P : Proc) : EvalCtx.fill [] P = P := rfl

-- An evaluation context around an *application* never yields a value.
-- Ordinary silent steps compose with a frame.  Needed by
-- `raise_prophecy_converse`, whose left disjunct has to be rebuilt as the
-- recursion returns through each layer.
theorem ProcStep.under_frame {F : List EffSig} {D : List ProcDef} (f : Frame)
    {X Y : Proc} {l : PLabel} (h : ProcStep F D X l Y) :
    ProcStep F D (f.fill X) l (f.fill Y) := by
  cases h with
  | step P P' ectx l hRed =>
      have hs := ProcStep.step P P' (ectx ++ [f]) l hRed
      rwa [EvalCtx.fill_snoc, EvalCtx.fill_snoc] at hs

-- Frames are injective on non-value holes.  `appL`/`appR` is the only genuine
-- ambiguity (`v P` can be read either way), and it needs the function position
-- to be a value — which is exactly what the hypotheses exclude.
theorem Frame.fill_inj_of_ne_val {g g' : Frame} {X Y : Proc}
    (hX : ∀ w, X ≠ .val w) (hY : ∀ w, Y ≠ .val w)
    (hEq : g.fill X = g'.fill Y) : g = g' ∧ X = Y := by
  cases g <;> cases g' <;>
    simp only [Frame.fill, Proc.app.injEq, Proc.ite.injEq, Proc.handle.injEq,
      Proc.raise.injEq, Proc.val.injEq, Frame.appL.injEq, Frame.appR.injEq, Frame.ite.injEq,
      Frame.handle.injEq, Frame.raise.injEq, reduceCtorEq] at hEq ⊢
  · exact ⟨hEq.2, hEq.1⟩                 -- appL / appL
  · exact absurd hEq.1 (hX _)            -- appL / appR
  · exact absurd hEq.1.symm (hY _)       -- appR / appL
  · exact ⟨hEq.1, hEq.2⟩                 -- appR / appR
  · exact ⟨⟨hEq.2.1, hEq.2.2⟩, hEq.1⟩    -- ite  / ite
  · exact ⟨hEq.2, hEq.1⟩                 -- handle / handle
  · exact ⟨hEq.1, hEq.2⟩                 -- raise / raise

-- An evaluation context around a `raise` never yields a value.
theorem EvalCtx.fill_raise_ne_val (ctx : EvalCtx) (e : Effect) (P : Proc) (w : Val) :
    ctx.fill (.raise e P) ≠ .val w := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · simp [EvalCtx.fill_nil]
  · rw [EvalCtx.fill_snoc]; cases g <;> simp [Frame.fill]

-- Decomposing a term as "evaluation context around a raise" is unique.
-- This is what rules out a `p-handle` step catching a *different* effect than
-- the one sitting in the evaluation position.
theorem EvalCtx.raise_decomp_unique :
    ∀ (ctx₁ ctx₂ : EvalCtx) (e₁ e₂ : Effect) (u₁ u₂ : Val),
      ctx₁.fill (.raise e₁ (.val u₁)) = ctx₂.fill (.raise e₂ (.val u₂)) →
      ctx₁ = ctx₂ ∧ e₁ = e₂ ∧ u₁ = u₂ := by
  intro ctx₁
  induction ctx₁ using List.reverseRecOn with
  | nil =>
      intro ctx₂ e₁ e₂ u₁ u₂ hEq
      rw [EvalCtx.fill_nil] at hEq
      rcases EvalCtx.eq_nil_or_snoc ctx₂ with rfl | ⟨ctx₀, g, rfl⟩
      · rw [EvalCtx.fill_nil] at hEq
        simp only [Proc.raise.injEq, Proc.val.injEq] at hEq
        exact ⟨rfl, hEq.1, hEq.2⟩
      · exfalso
        rw [EvalCtx.fill_snoc] at hEq
        cases g <;> simp only [Frame.fill, Proc.raise.injEq, reduceCtorEq] at hEq
        exact absurd hEq.2.symm (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
  | append_singleton ctx₀ g ih =>
      intro ctx₂ e₁ e₂ u₁ u₂ hEq
      rw [EvalCtx.fill_snoc] at hEq
      rcases EvalCtx.eq_nil_or_snoc ctx₂ with rfl | ⟨ctx₀', g', rfl⟩
      · exfalso
        rw [EvalCtx.fill_nil] at hEq
        cases g <;> simp only [Frame.fill, Proc.raise.injEq, reduceCtorEq] at hEq
        exact absurd hEq.2 (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
      · rw [EvalCtx.fill_snoc] at hEq
        obtain ⟨rfl, hInner⟩ := Frame.fill_inj_of_ne_val
          (fun w => EvalCtx.fill_raise_ne_val ctx₀ _ _ w)
          (fun w => EvalCtx.fill_raise_ne_val ctx₀' _ _ w) hEq
        obtain ⟨rfl, rfl, rfl⟩ := ih ctx₀' e₁ e₂ u₁ u₂ hInner
        exact ⟨rfl, rfl, rfl⟩

-- Shape facts about `ctx.fill` of a raise, used to show it is stuck.
-- A raise-in-context is never a fully applied redex: with an empty context it is
-- a `raise`, and otherwise the hole sits in a non-value argument position.
theorem EvalCtx.fill_raise_ne_app_val {ctx : EvalCtx} {eff : Effect} {v w u : Val} :
    ctx.fill (.raise eff (.val v)) ≠ .app (.val w) (.val u) := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Frame.fill, Proc.app.injEq, Proc.val.injEq, reduceCtorEq] at hEq
    · exact absurd hEq.1 (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
    · exact absurd hEq.2 (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)

theorem EvalCtx.fill_raise_ne_ite {ctx : EvalCtx} {eff : Effect} {v w : Val} {pt pe : Proc} :
    ctx.fill (.raise eff (.val v)) ≠ .ite (.val w) pt pe := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Frame.fill, Proc.ite.injEq, reduceCtorEq] at hEq
    exact absurd hEq.1 (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)

theorem EvalCtx.fill_raise_ne_call {ctx : EvalCtx} {eff : Effect} {v : Val}
    {f : ProcName} {ps : List PName} :
    ctx.fill (.raise eff (.val v)) ≠ .call f ps := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp [Frame.fill] at hEq

theorem EvalCtx.fill_raise_ne_mu {ctx : EvalCtx} {eff : Effect} {v : Val}
    {t : Ty} {B : Proc} :
    ctx.fill (.raise eff (.val v)) ≠ .mu t B := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp [Frame.fill] at hEq

theorem EvalCtx.fill_raise_ne_offer {ctx : EvalCtx} {eff : Effect} {v : Val}
    {p : PName} {brs : List (BrLabel × Proc)} :
    ctx.fill (.raise eff (.val v)) ≠ .offer p brs := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp [Frame.fill] at hEq

theorem EvalCtx.fill_raise_ne_select {ctx : EvalCtx} {eff : Effect} {v : Val}
    {p : PName} {l : BrLabel} {P : Proc} :
    ctx.fill (.raise eff (.val v)) ≠ .select p l P := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp [Frame.fill] at hEq

-- The general frame-shape fact: if the term is `Fr[X]` with `X` not a value,
-- then `Fr` *is* the outermost frame of `ctx`.  Subsumes the individual shape
-- lemmas above for the `raise_prophecy` case analysis.
theorem EvalCtx.fill_raise_frame_shape {ctx : EvalCtx} {eff : Effect} {v : Val}
    {Fr : Frame} {X : Proc} (hX : ∀ w, X ≠ .val w)
    (hEq : ctx.fill (.raise eff (.val v)) = Fr.fill X) :
    ∃ ctx₀ : EvalCtx, ctx = ctx₀ ++ [Fr] ∧
      X = ctx₀.fill (.raise eff (.val v)) := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · exfalso
    rw [EvalCtx.fill_nil] at hEq
    cases Fr <;> simp only [Frame.fill, Proc.raise.injEq, reduceCtorEq] at hEq
    exact absurd hEq.2.symm (hX _)
  · rw [EvalCtx.fill_snoc] at hEq
    obtain ⟨rfl, hInner⟩ := Frame.fill_inj_of_ne_val
      (fun w => EvalCtx.fill_raise_ne_val ctx₀ _ _ w) hX hEq
    exact ⟨ctx₀, rfl, hInner.symm⟩

-- `v X` at the root: the raise necessarily sits in `X` under an `appR` frame.
-- (Unlike the old applied-raise form, the empty-context reading is impossible:
-- `raise e v` is not an application.  The `appL` reading would need
-- `ctx₀.fill …` to be a value.)
theorem EvalCtx.fill_raise_appR_shape {ctx : EvalCtx} {eff : Effect} {v w : Val} {X : Proc}
    (hEq : ctx.fill (.raise eff (.val v)) = .app (.val w) X) :
    ∃ ctx₀ : EvalCtx, ctx = ctx₀ ++ [.appR w] ∧
      X = ctx₀.fill (.raise eff (.val v)) := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Frame.fill, Proc.app.injEq, Proc.val.injEq, reduceCtorEq] at hEq
    · exact absurd hEq.1 (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
    · exact ⟨ctx₀, by rw [hEq.1], hEq.2.symm⟩

-- A `raise` at the root: either the whole term *is* the raise redex (empty
-- context), or the raise sits inside `X` under a `raise` frame.  This is the
-- decomposition that exposes the "step inside the raise's argument" case.
theorem EvalCtx.fill_raise_raise_shape {ctx : EvalCtx} {eff e : Effect} {v : Val} {X : Proc}
    (hEq : ctx.fill (.raise eff (.val v)) = .raise e X) :
    (ctx = [] ∧ e = eff ∧ X = .val v) ∨
    (∃ ctx₀ : EvalCtx, ctx = ctx₀ ++ [.raise e] ∧
      X = ctx₀.fill (.raise eff (.val v))) := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq
    simp only [Proc.raise.injEq] at hEq
    exact Or.inl ⟨rfl, hEq.1.symm, hEq.2.symm⟩
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Frame.fill, Proc.raise.injEq, reduceCtorEq] at hEq
    exact Or.inr ⟨ctx₀, by rw [hEq.1], hEq.2.symm⟩

-- A `handle` at the root can only come from a `handle` frame at the outside.
theorem EvalCtx.fill_raise_handle_shape {ctx : EvalCtx} {eff : Effect} {v : Val}
    {X : Proc} {h : Handler}
    (hEq : ctx.fill (.raise eff (.val v)) = .handle X h) :
    ∃ ctx₀ : EvalCtx, ctx = ctx₀ ++ [.handle h] ∧
      X = ctx₀.fill (.raise eff (.val v)) := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Frame.fill, Proc.handle.injEq, reduceCtorEq] at hEq
    exact ⟨ctx₀, by rw [hEq.2], hEq.1.symm⟩

-- `ℰ[raise_eff v]` is stuck, provided `eff` is not caught inside `ℰ`.  The only
-- rule that could fire is `pHandle`, and `raise_decomp_unique` forces it to
-- catch `eff` itself — which `hNB` forbids.
theorem raise_not_redex {F : List EffSig} {D : List ProcDef}
    {ctx : EvalCtx} {eff : Effect} {v : Val} {Q : Proc}
    (hNB : eff ∉ ctx.boundHandlers) :
    ¬ ProcRed F D (ctx.fill (.raise eff (.val v))) .silent Q := by
  intro h
  generalize hS : ctx.fill (.raise eff (.val v)) = S at h
  cases h with
  | pApp ty body v0 => exact EvalCtx.fill_raise_ne_app_val hS
  | pBot => exact EvalCtx.fill_raise_ne_app_val hS
  | pFix tf ty body v0 => exact EvalCtx.fill_raise_ne_app_val hS
  | pIfTrue pt pe => exact EvalCtx.fill_raise_ne_ite hS
  | pIfFalse pt pe => exact EvalCtx.fill_raise_ne_ite hS
  | pDef f ps qs ty ē body _ _ => exact EvalCtx.fill_raise_ne_call hS
  | pReturn hd v0 =>
      obtain ⟨ctx₀, rfl, hX⟩ := EvalCtx.fill_raise_handle_shape hS
      exact absurd hX.symm (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
  | pHandle ctx'' hd v0 sig hbh hsig hname =>
      obtain ⟨ctx₀, rfl, hX⟩ := EvalCtx.fill_raise_handle_shape hS
      obtain ⟨rfl, rfl, -⟩ := EvalCtx.raise_decomp_unique ctx₀ ctx'' eff hd.eff v v0 hX.symm
      exact hNB ((EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
        (Or.inr (by simp [EvalCtx.boundHandlers])))

-- Substitution for `TypedEC` — the `TypedN.subst_general` of evaluation
-- contexts.
lemma TypedEC.subst {F : List EffSig} {D : List ProcDef} {Θ : PCtx}
    {Γ₁ Γ : TyCtx} {v : Val} {τ₂ : Ty} {ē₂ : List Effect}
    (hv : TypedN F D Θ Γ (.val v) τ₂ ē₂)
    {ctx : EvalCtx} {τ1 τ2 : Ty} {ē1 ē2 : List Effect}
    (h : TypedEC F D Θ (Γ₁ ++ τ₂ :: Γ) ctx τ1 τ2 ē1 ē2) :
    TypedEC F D Θ (Γ₁ ++ Γ) (substEvalCtx Γ₁.length v ctx) τ1 τ2 ē1 ē2 := by
  generalize hΓ : Γ₁ ++ τ₂ :: Γ = Γ' at h
  induction h generalizing Γ₁ with
  | empty τ ē hPnτ hPnē => exact .empty τ ē hPnτ hPnē
  | appL rest P2 τ2' τ3 τr ē ēr hP2 hRest ih =>
      subst hΓ
      exact .appL _ _ τ2' τ3 τr ē ēr
        (TypedN.subst_general F D Θ Γ₁ Γ P2 v τ2' τ₂ ē ē₂ hP2 hv) (ih rfl)
  | raise rest τr ē0 ēr sig eff hSig hName hLen hNodup hPs hRest ih =>
      subst hΓ
      exact .raise _ τr ē0 ēr sig eff hSig hName hLen hNodup hPs (ih rfl)
  | appR rest w τ2' τ3 τr ē ēr hV hRest ih =>
      subst hΓ
      refine .appR _ _ τ2' τ3 τr ē ēr ?_ (ih rfl)
      have := TypedN.subst_general F D Θ Γ₁ Γ (.val w) v (.arrow τ2' ē τ3) τ₂ [] ē₂ hV hv
      simpa [substProc] using this
  | appLBot rest P2 τr ē ēr hP2 hRest ih =>
      subst hΓ
      exact .appLBot _ _ τr ē ēr
        (TypedN.subst_general F D Θ Γ₁ Γ P2 v .bot τ₂ ē ē₂ hP2 hv) (ih rfl)
  | appRBot rest w τr ē ēr hV hRest ih =>
      subst hΓ
      refine .appRBot _ _ τr ē ēr ?_ (ih rfl)
      have := TypedN.subst_general F D Θ Γ₁ Γ (.val w) v .bot τ₂ [] ē₂ hV hv
      simpa [substProc] using this
  | ite rest Pt Pe τ2' τr ē ēr hPt hPe hRest ih =>
      subst hΓ
      exact .ite _ _ _ τ2' τr ē ēr
        (TypedN.subst_general F D Θ Γ₁ Γ Pt v τ2' τ₂ ē ē₂ hPt hv)
        (TypedN.subst_general F D Θ Γ₁ Γ Pe v τ2' τ₂ ē ē₂ hPe hv) (ih rfl)
  | handle rest hd τ2' τr ē ēr sig hSig hName hLen hNodup hEffTy hContTy hSubΘ hPnRet hEffBody hRetBody hRest ih =>
      generalize hSigPs : sig.params = qs at hLen hEffTy hContTy
      subst hΓ
      cases hd with
      | mk eff tx tk be tr br =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at *
        refine .handle_qs _ (Handler.mk eff tx tk (substProc (Γ₁.length + 2) v be) tr
            (substProc (Γ₁.length + 1) v br)) τ2' τr ē ēr qs sig
          hSig hName hSigPs hLen hNodup ?_ ?_ hSubΘ (by simpa [Handler.retVarTy] using hPnRet) ?_ ?_ (ih rfl)
        · simpa [Handler.effVarTy] using hEffTy
        · simpa [Handler.contVarTy] using hContTy
        · simp only [Handler.contVarTy, Handler.effVarTy, Handler.effBody]
          have := TypedN.subst_general F D Θ (tk :: tx :: Γ₁) Γ be v τ2' τ₂ ē ē₂
            (by simpa using hEffBody) hv
          simpa using this
        · simp only [Handler.retVarTy, Handler.retBody]
          have := TypedN.subst_general F D Θ (tr :: Γ₁) Γ br v τ2' τ₂ ē ē₂
            (by simpa using hRetBody) hv
          simpa using this
  | sub ctx' τ1' τ2' τ1'' τ2'' ē1' ē2' ē1'' ē2'' hT1 hT2 hE1 hE2 hInner ih =>
      exact .sub _ _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 (ih hΓ)

end Choreff.Network
