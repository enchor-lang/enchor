import Choreff.Choreo.NormalForm
import Choreff.Choreo.Preservation

/-!
# What can a choreography do next

`Choreo.TypedC.next_step_eff` / `Choreo.TypedC.next_step`: a case-complete analysis of the next step involving a process.
-/

namespace Choreff
open Choreo (pnTy pnCExp pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val CExp CHandler ChoreoRed ChoreoNormStar ChoreoCommuteStar IsChoreoCommuteStep ChoreoStep Steppable SteppableAll CAction shiftFrame shiftAnsCtx shiftEvalCtx shiftCHandler shiftCExp shiftVal)

-- pn of raise eff is a subset of pn of any ℰ[raise eff V]
lemma pn_raise_sub_pnCExp
    (Γ : TyCtx) (ℰ : EvalCtx) (eff : Effect) (V' : Val) :
    eff.params.toFinset ⊆ pnCExp Γ (ℰ.fill (.raise eff V')) := by
  apply Finset.Subset.trans _ (Choreo.evalCtx_fill_pn Γ ℰ _).2.2
  simp only [pnCExp, Choreo.pnEff]
  exact Finset.subset_union_left

-- If TypedC (.handle body H) and h.eff.params ⊆ pnCExp body, then h.eff.params ⊆ H.eff.params
private lemma inner_handle_pctx_sub {h : CHandler}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hΓ : Choreo.WFTyCtx Γ)
    (hTy : TypedC 𝔽 𝔻 Θ Γ (.handle body H) τ ē)
    (hSub : h.eff.params.toFinset ⊆ pnCExp Γ body) :
    h.eff.params.toFinset ⊆ H.eff.params.toFinset := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBody, _⟩ :=
    Choreo.TypedC.inv_handle hWFF hWFD hΓ hTy
  exact Finset.Subset.trans hSub (Choreo.TypedC.pn_subset_pctx hWFF hWFD hBody).1

-- Contexts built entirely of Frame layers (no AnsCtx)
private inductive OnlyFrames : EvalCtx → Prop where
  | nil  : OnlyFrames .nil
  | frame : OnlyFrames rest → OnlyFrames (.frame ℱ rest)

private lemma steppable_onlyFrames {ℰ : EvalCtx} (hOF : OnlyFrames ℰ) (p : PName) (Γ : TyCtx) :
    Steppable p Γ ℰ := by
  induction hOF with
  | nil => exact Steppable.hole p Γ
  | frame _ ih => exact Steppable.frame p Γ _ _ ih

private lemma onlyFrames_boundVariables {ℰ : EvalCtx} (hOF : OnlyFrames ℰ) :
    ℰ.boundVariables = [] := by
  induction hOF with
  | nil => rfl
  | frame _ ih => simp [EvalCtx.boundVariables, ih]

-- Structural decomposition for the raise-in-handle case:
-- Given ℰ[raise h.eff v] with Steppable p and h.eff ∉ boundHandlers, one of:
--   A. SteppableAll h.eff.params [] ℰ  (handle rule can fire)
--   B. ℰ = .ans a rest  (outer commute with Frame.handle h fires on the whole term)
--   C. outer[f[a[inner]]] = ℰ[raise_v]  with OnlyFrames outer  (inner commute fires)
private lemma raise_ctx_decomp
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    (h : CHandler) (w : Val) (p : PName) (hp : p ∈ h.eff.params.toFinset) :
    ∀ (ℰ : EvalCtx) (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : EffSet),
      (Choreo.WFTyCtx Γ) →
      TypedC 𝔽 𝔻 Θ Γ (ℰ.fill (.raise h.eff w)) τ ē →
      Steppable p Γ ℰ →
      h.eff ∉ ℰ.boundHandlers →
      SteppableAll h.eff.params Γ ℰ ∨
      (∃ (𝒜 : AnsCtx) (rest : EvalCtx),
        ℰ = .ans 𝒜 rest ∧ ¬(h.eff.params.toFinset ⊆ 𝒜.pn Γ)) ∨
      (∃ (outer : EvalCtx) (ℱ : Frame) (𝒜 : AnsCtx) (inner : CExp),
        OnlyFrames outer ∧
        outer.fill (ℱ.fill (𝒜.fill inner)) =
          ℰ.fill (.raise h.eff w) ∧
        ¬(∃ H, ℱ = Frame.handle H ∧ H.eff.params.toFinset ⊆ 𝒜.pn Γ)) := by
  intro ℰ
  induction ℰ with
  | nil =>
    intro _ _ _ _ _ _ _ _
    left; intro q _; exact Steppable.hole q _
  | frame ℱ rest ih =>
    intro Θ Γ τ ē hΓ hTy hSteppable hBh
    have hSteppableRest : Steppable p Γ rest := by
      cases hSteppable with | frame => assumption
    have hBhRest : h.eff ∉ rest.boundHandlers := by
      cases ℱ with
      | handle H =>
        simp only [EvalCtx.boundHandlers, Finset.mem_union, Finset.mem_singleton, not_or] at hBh
        exact fun hmem => hBh.1 hmem
      | appR _ | ite _ _ _ | letL _ _ => exact hBh
    obtain ⟨Θ', τ', ē', hTyRest⟩ : ∃ Θ' τ' ē',
        TypedC 𝔽 𝔻 Θ' Γ (rest.fill (.raise h.eff w)) τ' ē' := by
      cases ℱ with
      | appR V' =>
        obtain ⟨_, _, _, _, _, hm2⟩ := Choreo.TypedC.inv_app hWFF hWFD hΓ hTy
        exact ⟨Θ, _, _, hm2⟩
      | ite p' mt me =>
        obtain ⟨_, hm, _, _⟩ := Choreo.TypedC.inv_ite hTy
        exact ⟨Θ, _, _, hm⟩
      | letL t' M₂ =>
        obtain ⟨_, _, hm, _⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hTy
        exact ⟨Θ, _, _, hm⟩
      | handle H =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩ :=
          Choreo.TypedC.inv_handle hWFF hWFD hΓ hTy
        exact ⟨H.eff.params.toFinset, _, _, hm⟩
    rcases ih Θ' Γ τ' ē' hΓ hTyRest hSteppableRest hBhRest with
      hSAC | ⟨𝒜, rest_inner, hrfl, hNotSub⟩ | ⟨outer, ℱ', 𝒜, inner, hOF, hDecomp', hCond'⟩
    · -- Case A: SteppableAll rest → SteppableAll (.frame f rest)
      left; intro q hq; exact Steppable.frame q Γ ℱ rest (hSAC q hq)
    · -- Case B (from IH): rest = .ans a rest_inner → produce Case C
      subst hrfl
      right; right
      refine ⟨.nil, ℱ, 𝒜, rest_inner.fill (.raise h.eff w),
              OnlyFrames.nil, ?_, ?_⟩
      · simp [EvalCtx.fill, AnsCtx.fill]
      · rintro ⟨H, hfH, hHSub⟩
        apply hNotSub
        apply Finset.Subset.trans _ hHSub
        apply inner_handle_pctx_sub hWFF hWFD hΓ
        · rw [hfH] at hTy; exact hTy
        · exact pn_raise_sub_pnCExp Γ (.ans 𝒜 rest_inner) h.eff w
    · -- Case C (from IH): prepend f to outer
      right; right
      exact ⟨.frame ℱ outer, ℱ', 𝒜, inner, OnlyFrames.frame hOF,
             by simp [EvalCtx.fill, hDecomp'], hCond'⟩
  | ans 𝒜 rest _ =>
    intro _ Γ _ _ _ _ hSteppable _
    have hPnA : p ∉ 𝒜.pn Γ := by
      cases hSteppable with | ans _ _ _ hPn => exact hPn
    right; left
    exact ⟨𝒜, rest, rfl, fun hSub => hPnA (hSub hp)⟩

-- Condition for a stack of answering contexts: each a.pn is checked at the context
-- accumulated by outer letA binders, going outermost-first.
def AnsCtxsSteppable (p : PName) (Γ : TyCtx) : List AnsCtx → Prop
  | []         => True
  | 𝒜 :: rest  => p ∉ 𝒜.pn Γ ∧ AnsCtxsSteppable p (𝒜.binders ++ Γ) rest

/-- For a typed choreography `M` in which participant `p` occurs, exactly
one of four shapes holds: `M` decomposes as a `p`-steppable context around a
`p`-redex; `M` is a stack of answering contexts around a value with `p` not
in any of them; `M` is stuck as a context around `raise eff M'` for an
unhandled `eff ∈ ē`; or `M` is stuck at a free variable `p`-relevant
position. The effect-aware progress lemma feeding `Choreo.TypedC.next_step` and the
projection simulation argument. -/
lemma Choreo.TypedC.next_step_eff
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hΓ :Choreo.WFTyCtx Γ)
    (Θ : PCtx) (M : CExp) (τ : Ty) (ē : EffSet) (p: PName)
    (hM : TypedC 𝔽 𝔻 Θ Γ M τ ē)
    (hp : p ∈ pnCExp Γ M) (hTight : Choreo.SpineTight p Γ M) :
    -- Case 1: M decomposes as ℰ[Δ] where Δ is a redex at p
    (∃ (ℰ : EvalCtx) (Δ : CExp),
        Steppable p Γ ℰ ∧
        RedexAt 𝔽 𝔻 (ℰ.boundVariables ++ Γ) p Δ ∧
        ℰ.fill Δ = M) ∨
    -- Case 2: M is a handled value (stack of answering contexts around a value)
    (∃ (𝒜s : List AnsCtx) (V : Val),
        AnsCtxsSteppable p Γ 𝒜s ∧
        𝒜s.foldr (fun 𝒜 acc => 𝒜.fill acc) (.val V) = M) ∨
    -- Case 3: M decomposes as ℰ[raise eff V']
    -- The raise's argument is a value by construction, so there is nothing left to
    -- evaluate inside it; this is what lets the `handle` case below conclude without
    -- recursing into the argument.
    (∃ (ℰ : EvalCtx) (eff : Effect) (V' : Val),
        Steppable p Γ ℰ ∧
        eff ∈ ē ∧
        eff ∉ ℰ.boundHandlers ∧
        ℰ.fill (.raise eff V') = M) ∨
    -- Case 4: M = ℰ[.var i] for some steppable ℰ (stuck at a free variable with p ∈ pnTy(Γ[j]))
    (∃ (ℰ : EvalCtx) (j : Nat),
        Steppable p Γ ℰ ∧
        j < Γ.length ∧
        p ∈ pnVal (ℰ.boundVariables ++ Γ) (.var (ℰ.boundVariables.length + j)) ∧
        (ℰ.fill (.val (.var (ℰ.boundVariables.length + j))) = M ∨
        ∃ M', ℰ.fill (.app (.var (ℰ.boundVariables.length + j)) M') = M))
        := by
    -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
  cases M with
  | val V => exact Or.inr (Or.inl ⟨[], V, trivial, rfl⟩)
  | raise eff V' =>
    -- `raise eff V'` is itself the Case-3 decomposition, with an empty context.
    obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffMem, hv, hSub⟩ :=
      Choreo.TypedC.inv_raise 𝔽 𝔻 hWFF Θ Γ eff V' τ ē hM
    exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.nil, eff, V', Steppable.hole _ _, hEffMem,
      by simp [EvalCtx.boundHandlers], by simp [EvalCtx.fill]⟩))
  | call f ps =>
    -- Notice p ∈ ps because we assumed p ∈ pn(M).
    -- Hence M = ℰ [Δ] where ℰ = • and Δ = M.
    have hPinPs : p ∈ ps := by
      simp [pnCExp] at hp
      exact hp
    rcases Choreo.TypedC.inv_call hWFD hM with ⟨qs, M, τ', ē', hDef, hLen, hNodup, hTySub, hEffSub⟩
    exact Or.inl ⟨EvalCtx.nil, .call f ps, by simp [Steppable.hole], RedexAt.step _ _ _ (ChoreoRed.def_ f _ _ _ _ _ hDef hLen hNodup) (by simp [pnLbl, hPinPs]), by simp [EvalCtx.fill]⟩
  | select q r l m =>
    -- 1. If p is q or r, then M = ℰ [Δ] where ℰ = • and Δ = M.
    -- 2. Otherwise, by the inductive hypothesis, we have three cases:
    --   (a) m = ℰ [Δ] where Δ is a redex at p, so M = sel q r l (ℰ [Δ]) = (sel q r l ℰ) [Δ].
    --   (b) m = 𝒜₁[𝒜₂[…[V]…]] where p ∉ pn(𝒜⋆), so M = sel q r l (𝒜₁[𝒜₂[…[V]…]]).
    --   (c) m = ℰ [raise V] where p is steppable in ℰ, F(p̄) ∈ ē, and F(p̄) ∉ ℰ.boundHandlers,
    --       so M = sel q r l (ℰ [raise V]) = (sel q r l ℰ) [raise V].
    by_cases hpr : p = q ∨ p = r
    · -- Case 1: p is q or r, so M = ℰ [Δ] where ℰ = • and Δ = M.
      exact Or.inl ⟨EvalCtx.nil, .select q r l m, by simp [Steppable.hole], RedexAt.step _ _ _ (ChoreoRed.select q r l m) (by simp [pnLbl, hpr]), by simp [EvalCtx.fill]⟩
    · -- Case 2: p is not q or r, so we apply the inductive hypothesis to m.
      simp [pnCExp] at hp
      have hpn := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hM).1
      simp [pnCExp] at hpn
      obtain ⟨hq, hr, hm⟩ := Choreo.TypedC.inv_sel hM
      rw [not_or] at hpr
      simp [hpr] at hp
      have hInd := Choreo.TypedC.next_step_eff 𝔽 𝔻 hWFF hWFD hΓ Θ m τ ē p hm hp (by simp only [Choreo.SpineTight] at hTight; exact hTight)
      match hInd with
      | .inl ⟨ℰ, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.ans (AnsCtx.selA q r l) ℰ, Δ, Steppable.ans _ _ _ _ (by simp [AnsCtx.pn, hpr]) hSteppable, hRedex, by simp [EvalCtx.fill, hDecomp]⟩
      | .inr (.inl ⟨𝒜s, V, hPn, hDecomp⟩) =>
        exact Or.inr (Or.inl ⟨(AnsCtx.selA q r l) :: 𝒜s, V, ⟨by simp [AnsCtx.pn, hpr], hPn⟩, by simp [hDecomp]⟩)
      | .inr (.inr (.inl ⟨ℰ, eff, V, hSteppable, hEff, hBh, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.ans (AnsCtx.selA q r l) ℰ, eff, V, Steppable.ans _ _ _ _ (by simp [AnsCtx.pn, hpr]) hSteppable, hEff, hBh,
          by simp [EvalCtx.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ℰ, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.ans (AnsCtx.selA q r l) ℰ, i,
          Steppable.ans _ _ _ _ (by simp [AnsCtx.pn, hpr]) hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, EvalCtx.boundVariables, hDecomp]⟩))
  | letIn t M₁ M₂ =>
    obtain ⟨_, hWFt, hm1ty, hm2ty⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hM
    by_cases hpm1 : p ∈ pnCExp Γ M₁
    · have hInd := Choreo.TypedC.next_step_eff 𝔽 𝔻 hWFF hWFD hΓ Θ M₁ t ē p hm1ty hpm1 (by simp only [Choreo.SpineTight] at hTight; exact hTight.2.1)
      match hInd with
      | .inl ⟨ℰ, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.letL t M₂) ℰ, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                      by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
      | .inr (.inl ⟨𝒜s, V, hPn, hDecomp⟩) =>
        by_cases ha : 𝒜s = []
        · simp only [ha, List.foldr] at hDecomp
          have hpInV : p ∈ pnVal Γ V := by rw [← hDecomp] at hpm1; simpa [pnCExp] using hpm1
          exact Or.inl ⟨EvalCtx.nil, .letIn t M₁ M₂, Steppable.hole _ _,
                        hDecomp ▸ RedexAt.step _ _ _ (ChoreoRed.letVal t V M₂) (by simp [pnLbl, hpInV, EvalCtx.boundVariables]),
                        by simp [EvalCtx.fill]⟩
        · obtain ⟨𝒜, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ 𝒜.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.letL t M₂ = Frame.handle H ∧ H.eff.params.toFinset ⊆ 𝒜.pn Γ) :=
            fun ⟨H, hh, _⟩ => by simp at hh
          exact Or.inl ⟨EvalCtx.nil, .letIn t M₁ M₂, Steppable.hole _ _,
                        hDecomp ▸ RedexAt.norm _ _ (ChoreoRed.commute (Frame.letL t M₂) 𝒜 _ hNonHandle),
                        by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ℰ, eff, V, hSteppable, hEff, hBh, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.letL t M₂) ℰ, eff, V,
                               Steppable.frame _ _ _ _ hSteppable, hEff,
                               by simp [EvalCtx.boundHandlers]; exact hBh,
                               by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ℰ, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.letL t M₂) ℰ, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables, hDecomp]⟩))
    · simp [pnCExp, hpm1] at hp
      have hT2 : Choreo.SpineTight p (t :: Γ) M₂ := by
        simp only [Choreo.SpineTight] at hTight; exact hTight.2.2
      have hInd := fun h => Choreo.TypedC.next_step_eff 𝔽 𝔻 hWFF hWFD (by simp; exact ⟨hWFt, hΓ⟩) Θ M₂ τ ē p hm2ty h hT2
      -- hp : p ∈ pnTy t ∪ pnCExp (t :: Γ) M₂
      -- hInd : p ∈ pnCExp (t :: Γ) M₂ → (4 IH cases for M₂ at context t :: Γ)
      have hpt : p ∉ pnTy t := by
        simp only [Choreo.SpineTight] at hTight; exact hTight.1 hpm1
      -- p ∉ pnTy t (tightness) → p ∈ pnCExp (t :: Γ) M₂ (from hp)
      simp only [hpt, false_or] at hp
      match hInd hp with
      | .inl ⟨ℰ, Δ, hSteppable, hRedex, hDecomp⟩ =>
        -- simp [EvalCtx.boundVariables] at hSteppable
        exact Or.inl ⟨EvalCtx.ans (AnsCtx.letA t M₁) ℰ, Δ,
          Steppable.ans _ _ _ _ (by simp [AnsCtx.pn, hpm1, hpt]) hSteppable,
          by simp [EvalCtx.boundVariables]; exact hRedex,
          by simp [EvalCtx.fill, hDecomp]⟩
      | .inr (.inl ⟨𝒜s, V, hPn, hDecomp⟩) =>
        -- M₂ = foldr fill (val V) 𝒜s with AnsCtxsSteppable p (t :: Γ) 𝒜s
        -- p ∉ pnTy t ✓ and p ∉ pnCExp Γ M₁ ✓ → p ∉ (letA t M₁).pn Γ → AnsCtxsSteppable p Γ (letA t M₁ :: 𝒜s)
        exact Or.inr (Or.inl ⟨(AnsCtx.letA t M₁) :: 𝒜s, V,
          ⟨by simp only [AnsCtx.pn, Finset.mem_union, not_or]; exact ⟨hpt, hpm1⟩, hPn⟩,
          by simp [AnsCtx.fill, hDecomp]⟩)
      | .inr (.inr (.inl ⟨ℰ, eff, V, hStep, hEff, hBH, hFill⟩)) =>
        -- M₂ = ℰ.fill (raise eff V); wrap with (.ans (.letA t M₁) ℰ)
        -- p ∉ pnTy t ✓ and p ∉ pnCExp Γ M₁ ✓ → p ∉ (letA t M₁).pn Γ → Steppable.ans OK
        exact Or.inr (Or.inr (Or.inl ⟨.ans (.letA t M₁) ℰ, eff, V,
          Steppable.ans _ _ _ _ (by simp only [AnsCtx.pn, Finset.mem_union, not_or]; exact ⟨hpt, hpm1⟩)
            hStep,
          hEff,
          by simp only [EvalCtx.boundHandlers]; exact hBH,
          by simp [EvalCtx.fill, AnsCtx.fill, hFill]⟩))
      | .inr (.inr (.inr ⟨ℰ, j, hStep, hj, hPnVal, hFill⟩)) =>
        cases j with
        | zero =>
          -- j = 0: var at ℰ.bv.length in (t :: Γ) has type t, so hPnVal : p ∈ pnTy t
          -- contradicts hpt : p ∉ pnTy t
          simp only [Nat.add_zero, pnVal,
            show (ℰ.boundVariables ++ t :: Γ)[ℰ.boundVariables.length]? = some t from by simp] at hPnVal
          exact absurd hPnVal hpt
        | succ j' =>
          -- j = j'+1 < (t :: Γ).length = Γ.length+1, so j' < Γ.length ✓
          have hj' : j' < Γ.length := by simp only [List.length_cons] at hj; omega
          -- Convert inner pnVal at (t :: Γ, j'+1) to outer pnVal at (Γ, j')
          have hPnVal' : p ∈ pnVal ((EvalCtx.ans (.letA t M₁) ℰ).boundVariables ++ Γ)
                                    (.var ((EvalCtx.ans (.letA t M₁) ℰ).boundVariables.length + j')) := by
            simp only [EvalCtx.boundVariables, List.singleton_append,
                       List.append_assoc, List.length_append, List.length_singleton]
            rwa [show ℰ.boundVariables.length + 1 + j' = ℰ.boundVariables.length + (j' + 1) from by omega]
          exact Or.inr (Or.inr (Or.inr ⟨.ans (.letA t M₁) ℰ, j',
            Steppable.ans _ _ _ _ (by simp only [AnsCtx.pn, Finset.mem_union, not_or]; exact ⟨hpt, hpm1⟩)
              hStep,
            hj', hPnVal',
            by simp only [EvalCtx.fill, AnsCtx.fill, EvalCtx.boundVariables,
                           List.length_append, List.length_singleton]
               have heq : ℰ.boundVariables.length + 1 + j' =
                           ℰ.boundVariables.length + (j' + 1) := by omega
               rw [heq]
               match hFill with | .inl h | .inr h => simp [h]⟩))
  | ite q M₁ M₂ m_else =>
    obtain ⟨_, hcond, _, _⟩ := Choreo.TypedC.inv_ite hM
    -- simp only [semiANF] at hSANF
    by_cases hpm1 : p ∈ pnCExp Γ M₁
    · -- p ∈ pn(condition): apply IH to condition
      have hInd := Choreo.TypedC.next_step_eff 𝔽 𝔻 hWFF hWFD hΓ Θ M₁ (.boolAt q) ē p hcond hpm1 (by simp only [Choreo.SpineTight] at hTight; exact hTight)
      match hInd with
      | .inl ⟨ℰ, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.ite q M₂ m_else) ℰ, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                      by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
      | .inr (.inl ⟨𝒜s, V, hPn, hDecomp⟩) =>
        by_cases ha : 𝒜s = []
        · -- M₁ = val V; cannot determine if true/false without inversion on val typing
          subst ha
          subst hDecomp
          by_cases hvar : ∃ i, V = Val.var i
          · obtain ⟨i, rfl⟩ := hvar
            simp at hcond
            -- i < Γ.length: since p ∈ pnVal Γ (var i), Γ[i]? must be some t (else pnVal = ∅)
            have hLen : i < Γ.length := by
              simp only [List.foldr, pnCExp, pnVal] at hpm1
              by_contra hLen
              simp only [Nat.not_lt] at hLen
              simp [List.getElem?_eq_none_iff.mpr hLen] at hpm1
            exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.ite q M₂ m_else) EvalCtx.nil, i,
              Steppable.frame _ _ _ _ (Steppable.hole _ _), hLen,
              by simpa [EvalCtx.boundVariables, pnCExp] using hpm1,
              by simp [EvalCtx.fill, EvalCtx.boundVariables]⟩))
          · have hBool : ∃ b, V = Val.const b q :=
              Choreo.val_bool_const_non_var V q hvar (Choreo.TypedC.val_effectFree 𝔽 𝔻 _ _ _ _ _ hcond)
            rcases hBool with ⟨b, hb⟩
            subst hb
            simp [pnCExp, pnVal] at hpm1
            subst hpm1
            cases b with
            | true => exact Or.inl ⟨EvalCtx.nil, _, Steppable.hole _ _, RedexAt.step _ _ (.parts {p}) (ChoreoRed.ifTrue p M₂ m_else) (by simp [pnLbl]), by simp [EvalCtx.fill]⟩
            | false => exact Or.inl ⟨EvalCtx.nil, _, Steppable.hole _ _, RedexAt.step _ _ (.parts {p}) (ChoreoRed.ifFalse p M₂ m_else) (by simp [pnLbl]), by simp [EvalCtx.fill]⟩
        · obtain ⟨𝒜, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ 𝒜.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.ite q M₂ m_else = Frame.handle H ∧ H.eff.params.toFinset ⊆ 𝒜.pn Γ) :=
            fun ⟨H, hh, _⟩ => by simp at hh
          exact Or.inl ⟨EvalCtx.nil, .ite q M₁ M₂ m_else, Steppable.hole _ _,
                        hDecomp ▸ RedexAt.norm _ _ (ChoreoRed.commute (Frame.ite q M₂ m_else) 𝒜 _ hNonHandle),
                        by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ℰ, eff, V, hSteppable, hEff, hBh, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.ite q M₂ m_else) ℰ, eff, V,
                               Steppable.frame _ _ _ _ hSteppable, hEff,
                               by simp [EvalCtx.boundHandlers]; exact hBh,
                               by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ℰ, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.ite q M₂ m_else) ℰ, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables, hDecomp]⟩))
    · -- p ∉ pn(condition): p ∈ pn(branches), use RedexAt.ite
      have hmm1 : q ∈ pnCExp Γ M₁ := by
        have h := Choreo.pnTy_inner_sub_pnCExp 𝔽 𝔻 hWFF hWFD Θ Γ M₁ (.boolAt q) ē hcond
        simp only [Choreo.pnTyInner, Finset.singleton_subset_iff] at h; exact h
      have hpBranch : p ∈ pnCExp Γ M₂ ∪ pnCExp Γ m_else := by
        simp only [pnCExp, Finset.mem_union, Finset.mem_singleton] at hp ⊢
        have hpne : p ≠ q := fun heq => hpm1 (heq ▸ hmm1)
        tauto
      exact Or.inl ⟨EvalCtx.nil, .ite q M₁ M₂ m_else, Steppable.hole _ _,
                    RedexAt.ite q M₁ M₂ m_else (Finset.mem_sdiff.mpr ⟨hpBranch, hpm1⟩),
                    by simp [EvalCtx.fill]⟩
  | app V m =>
    obtain ⟨t, ps, _, hv, _, hm⟩ := Choreo.TypedC.inv_app hWFF hWFD hΓ hM
    simp [pnCExp] at hp
    by_cases hpm1 : p ∈ pnCExp Γ (.val V)
    · cases V with
      | var i =>
        rcases Choreo.TypedC.inv_var hv hΓ with ⟨_, hLookup, _⟩
        have hIdx : i < Γ.length := by
          simp only [List.getElem?_eq_some_iff] at hLookup
          exact hLookup.1
        simp [pnCExp] at hpm1
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.nil, i, Steppable.hole _ _, hIdx,
          by simpa [pnCExp, pnVal, EvalCtx.boundVariables] using hpm1,
          by simp [EvalCtx.fill, EvalCtx.boundVariables]⟩))
      | lam t' m' =>
        exact Or.inl ⟨EvalCtx.nil, .app (.lam t' m') m, Steppable.hole _ _,
                      RedexAt.norm _ _ (ChoreoRed.app t' m' m),
                      by simp [EvalCtx.fill]⟩
      | const c q =>
        rcases Choreo.TypedC.inv_const hv with ⟨_, _⟩
        contradiction
      | com p' q =>
        simp [pnCExp, pnVal] at hp hpm1
        by_cases hpm2 : p ∈ pnCExp Γ m
        · have hInd2 := Choreo.TypedC.next_step_eff 𝔽 𝔻 hWFF hWFD hΓ Θ m _ _ _ hm hpm2 (by simp only [Choreo.SpineTight] at hTight; exact hTight)
          match hInd2 with
          | .inl ⟨ℰ, Δ, hSteppable, hRedex, hDecomp⟩ =>
            exact Or.inl ⟨EvalCtx.frame (Frame.appR (.com p' q)) ℰ, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                          by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
          | .inr (.inl ⟨𝒜s, V', hPn, hDecomp⟩) =>
            by_cases ha : 𝒜s = []
            · subst ha
              subst hDecomp
              rcases Choreo.TypedC.inv_com hv with ⟨_, _, _, _, hτ⟩
              obtain ⟨rfl⟩ := hτ
              simp only [List.foldr] at hpm2 hm ⊢
              rcases Choreo.val_boolAt hm with ⟨c, rfl⟩ | ⟨i, rfl⟩
              · -- V' = c@p' : a genuine (com) redex, and p ∈ {p', q} = pn(com_{p',q})
                exact Or.inl ⟨EvalCtx.nil, _, Steppable.hole _ _,
                  RedexAt.step _ _ (.com p' q) (ChoreoRed.com p' q c) (by simpa [pnLbl] using hpm1),
                  by simp [EvalCtx.fill]⟩
              · -- V' = #i : stuck at a free variable, Case 4
                rcases Choreo.TypedC.inv_var hm hΓ with ⟨_, hLookup, _⟩
                have hIdx : i < Γ.length := by
                  simp only [List.getElem?_eq_some_iff] at hLookup
                  exact hLookup.1
                exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR (.com p' q)) EvalCtx.nil, i,
                  Steppable.frame _ _ _ _ (Steppable.hole _ _), hIdx,
                  by simpa [pnCExp, pnVal, EvalCtx.boundVariables] using hpm2,
                  by simp [EvalCtx.fill, EvalCtx.boundVariables]⟩))
            · obtain ⟨𝒜, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
              simp only [List.foldr] at hDecomp
              exact Or.inl ⟨EvalCtx.nil, .app (.com p' q) m, Steppable.hole _ _,
                            hDecomp ▸ RedexAt.norm _ _ (ChoreoRed.commute (Frame.appR (.com p' q)) 𝒜 _ (by simp)),
                            by simp [EvalCtx.fill]⟩
          | .inr (.inr (.inl ⟨ℰ, eff', V'', hSteppable, hEff, hBh, hDecomp⟩)) =>
            exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.appR (.com p' q)) ℰ, eff', V'',
                         Steppable.frame _ _ _ _ hSteppable, hEff,
                         by simp [EvalCtx.boundHandlers]; exact hBh,
                         by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩))
          | .inr (.inr (.inr ⟨ℰ, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
            exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR (.com p' q)) ℰ, i,
              Steppable.frame _ _ _ _ hSteppable,
              hIdx,
              by simp [EvalCtx.boundVariables]; exact hPnVal,
              by simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables, hDecomp]⟩))
        · rcases Choreo.TypedC.inv_com hv with ⟨_, _, _, _, hτ⟩
          obtain ⟨rfl⟩ := hτ
          have hp' := Choreo.boolAt_pname_in_pnCExp 𝔽 𝔻 hWFF hWFD _ _ _ _ _ hm
          by_cases hq : p = q
          · -- p is the receiver and p ∉ pn(M₂): the [app_com_recv] redex applies
            -- uniformly, whether or not M₂ is already a value.
            subst hq
            exact Or.inl ⟨EvalCtx.nil, .app (.com p' p) m, Steppable.hole _ _,
                          RedexAt.app_com_recv p' m hpm2,
                          by simp [EvalCtx.fill]⟩
          · simp [hq] at hpm1
            subst hpm1
            contradiction
    · simp only [pnCExp] at hpm1
      simp [hpm1] at hp
      have hInd := Choreo.TypedC.next_step_eff 𝔽 𝔻 hWFF hWFD hΓ Θ m _ _ _ hm hp (by simp only [Choreo.SpineTight] at hTight; exact hTight)
      match hInd with
      | .inl ⟨ℰ, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.appR V) ℰ, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                      by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
      | .inr (.inl ⟨𝒜s, V', hPn, hDecomp⟩) =>
        by_cases ha : 𝒜s = []
        · subst ha
          subst hDecomp
          simp [pnCExp] at hp hpm1
          have hPnSub := Choreo.pnVal_arg_sub_pnCExp_fun 𝔽 𝔻 hWFF hWFD _ _ _ _ _ _ _ _ _ hv hm
          simp [pnCExp] at hPnSub
          absurd hpm1
          exact hPnSub hp
        · obtain ⟨𝒜, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ 𝒜.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.appR V = Frame.handle H ∧ H.eff.params.toFinset ⊆ 𝒜.pn Γ) :=
            fun ⟨H, hh, _⟩ => by simp at hh
          exact Or.inl ⟨EvalCtx.nil, .app V m, Steppable.hole _ _,
                        hDecomp ▸ RedexAt.norm _ _ (ChoreoRed.commute (Frame.appR V) 𝒜 _ hNonHandle),
                        by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ℰ, eff, V'', hSteppable, hEff, hBh, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.appR V) ℰ, eff, V'',
                             Steppable.frame _ _ _ _ hSteppable,
                             hEff,
                             by simp [EvalCtx.boundHandlers]; exact hBh,
                             by simp [EvalCtx.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ℰ, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR V) ℰ, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx,
          by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, EvalCtx.boundVariables, hDecomp]⟩))
  | handle m h =>
    by_cases hPnM : p ∈ pnCExp Γ m
    · obtain ⟨t, ē', qs, rs, sig, hTySub, hEffSub, _, _, _, hSigF, hSigName, _, _, _, _, _, _, _, _, _, hMInner, _⟩ := Choreo.TypedC.inv_handle hWFF hWFD hΓ hM
      have hInd := Choreo.TypedC.next_step_eff 𝔽 𝔻 hWFF hWFD hΓ _ m _ _ p hMInner hPnM (by simp only [Choreo.SpineTight] at hTight; exact hTight.1)
      match hInd with
      | .inl ⟨ℰ, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.handle h) ℰ, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex, by simp [EvalCtx.fill, hDecomp]⟩
      | .inr (.inl ⟨𝒜s, V, hPn, hDecomp⟩) =>
        have hpEffPs := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hMInner).1 hPnM
        by_cases ha : 𝒜s = []
        · simp [ha] at hDecomp
          exact Or.inl ⟨EvalCtx.nil, .handle (.val V) h, Steppable.hole _ _, RedexAt.step _ _ _ (ChoreoRed.return_ h V) hpEffPs, by simp [EvalCtx.fill]; exact hDecomp⟩
        · obtain ⟨𝒜, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ 𝒜.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.handle h = Frame.handle H ∧ H.eff.params.toFinset ⊆ 𝒜.pn Γ) := by
            intro ⟨H, hhH, hSub⟩
            simp only [Frame.handle.injEq] at hhH
            exact hPnA ((hSub (hhH ▸ hpEffPs)))
          exact Or.inl ⟨EvalCtx.nil, .handle m h, Steppable.hole _ _,
            hDecomp ▸ RedexAt.norm _ _ (ChoreoRed.commute (Frame.handle h) 𝒜 _ hNonHandle),
            by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ℰ, eff, m', hSteppable, hEff, hBh, hDecomp⟩)) =>
        by_cases hne : eff = h.eff
        · subst hne
          have hpEffPs' : p ∈ h.eff.params.toFinset :=
            (Choreo.TypedC.pn_subset_pctx hWFF hWFD hMInner).1 hPnM
          have hTyCtx : TypedC 𝔽 𝔻 h.eff.params.toFinset Γ
              (ℰ.fill (.raise h.eff m')) h.retVarTy (insert h.eff ē') :=
            hDecomp ▸ hMInner
          rcases raise_ctx_decomp 𝔽 𝔻 hWFF hWFD h m' p hpEffPs' ℰ h.eff.params.toFinset
              Γ h.retVarTy (insert h.eff ē') hΓ hTyCtx hSteppable hBh with
              hSAC | ⟨𝒜, rest_ctx, rfl, hNotSub⟩ | ⟨outer, ℱ, 𝒜, inner, hOF, hFillEq, hCond⟩
          · -- Case A: SteppableAll → ChoreoRed.handle fires.  The raise's argument is
            -- a value by construction, so there is no "still evaluating" sub-case.
            exact Or.inl ⟨.nil, .handle m h, Steppable.hole _ _,
              RedexAt.step _ _ (.parts h.eff.params.toFinset)
                (hDecomp ▸ ChoreoRed.handle sig ℰ h m' hSAC hSigF hSigName hBh)
                (show p ∈ pnLbl (.parts h.eff.params.toFinset) from hpEffPs'),
              by simp [EvalCtx.fill]⟩
          · -- Case B: ℰ = .ans a rest_ctx → commute Frame.handle h past a fires on M
            have hNH : ¬(∃ H, Frame.handle h = Frame.handle H ∧ H.eff.params.toFinset ⊆ 𝒜.pn Γ) := by
              rintro ⟨H, hhH, hHSub⟩
              simp only [Frame.handle.injEq] at hhH
              exact hNotSub (hhH ▸ hHSub)
            have hMeq : m = 𝒜.fill (rest_ctx.fill (.raise h.eff m')) := by
              rw [← hDecomp]; simp [EvalCtx.fill]
            exact Or.inl ⟨.nil, .handle m h, Steppable.hole _ _,
              RedexAt.norm _ _ (hMeq ▸ ChoreoRed.commute (Frame.handle h) 𝒜 _ hNH),
              by simp [EvalCtx.fill]⟩
          · -- Case C: inner frame-AnsCtx commute fires; ℰ' = frame (handle h) outer
            have hΔeq : outer.fill (ℱ.fill (𝒜.fill inner)) = m := by
              rw [← hDecomp]; exact hFillEq
            exact Or.inl ⟨EvalCtx.frame (Frame.handle h) outer, ℱ.fill (𝒜.fill inner),
              Steppable.frame _ _ _ _ (steppable_onlyFrames hOF p Γ),
              RedexAt.norm _ _ (ChoreoRed.commute ℱ 𝒜 inner (by simp only [EvalCtx.boundVariables, onlyFrames_boundVariables hOF]; exact hCond)),
              by simp [EvalCtx.fill, hΔeq]⟩
        · -- eff ≠ H.eff: pass through; eff propagates to the outer effect set via hEffSub
          have hEffInOuter : eff ∈ ē := hEffSub.2.1 ((EffSet.mem_insert.mp hEff).resolve_left hne)
          have hBhOuter : eff ∉ (EvalCtx.frame (Frame.handle h) ℰ).boundHandlers := by
            simp only [EvalCtx.boundHandlers, Finset.mem_union, Finset.mem_singleton]
            rintro (h | h)
            · exact hBh h
            · exact hne h
          exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.handle h) ℰ, eff, m',
            Steppable.frame _ _ _ _ hSteppable, hEffInOuter, hBhOuter,
            by simp [EvalCtx.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ℰ, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.handle h) ℰ, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, EvalCtx.boundVariables, hDecomp]⟩))
    · simp [pnCExp, hPnM] at hp
      exact Or.inl ⟨EvalCtx.nil, .handle m h, by simp [Steppable.hole], RedexAt.handle _ _ (by simp [hp, hPnM, EvalCtx.boundVariables]), by simp [EvalCtx.fill]⟩

-- Choreo.TypedC.next_step (Next Step, effect-free)
-- Let M be a closed choreography with θ ; [] ⊢ M : τ | [] and p ∈ pnCExp [] M.
-- Then one of the following holds:
--   (1) M = ℰ[Δ] for some ℰ, Δ where Δ is a redex at p and ℰ is steppable at p, or
--   (2) M = 𝒜₁[𝒜₂[…[V]…]] for a stack of answering contexts where V is a value and p ∉ pn(𝒜⋆).
/-- Effect-free specialization of `Choreo.TypedC.next_step_eff` for a closed program
(`Γ = []`, `ē = ∅`): the stuck-on-`raise` case is impossible, leaving just
the redex-decomposition and value-stack cases. -/
lemma Choreo.TypedC.next_step
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (M : CExp) (τ : Ty) (p: PName)
    (hM : TypedC 𝔽 𝔻 Θ [] M τ ∅)
    (hp : p ∈ pnCExp [] M) (hTight : Choreo.SpineTight p [] M) :
    -- Case 1: M decomposes as ℰ[Δ] where Δ is a redex at p
     (∃ (ℰ : EvalCtx) (Δ : CExp),
        Steppable p [] ℰ ∧
        RedexAt 𝔽 𝔻 ℰ.boundVariables p Δ ∧
        ℰ.fill Δ = M) ∨
    -- Case 2: M is a stack of answering contexts around a value
    (∃ (𝒜s : List AnsCtx) (V : Val),
        AnsCtxsSteppable p [] 𝒜s ∧
        𝒜s.foldr (fun 𝒜 acc => 𝒜.fill acc) (.val V) = M) := by
    -- Apply Choreo.TypedC.next_step_eff and rule out the third case since ē = ∅.
  have h := Choreo.TypedC.next_step_eff 𝔽 𝔻 hWFF hWFD (by simp) Θ M τ ∅ p hM hp hTight
  rcases h with h1 | h2 | ⟨_, eff, _, _, hEffMem, _, _⟩ | ⟨_, _, _, hIdx, _, _⟩
  · simp only [List.append_nil] at h1; exact Or.inl h1
  · exact Or.inr h2
  · simp at hEffMem
  · simp at hIdx

end Choreff
