import Choreff.Choreo.NormalForm
import Choreff.Choreo.Preservation

/-!
# What can a choreography do next

`Choreo.TypedC.next_step_eff` / `Choreo.TypedC.next_step`: a case-complete analysis of the next step involving a process.
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val Choreo CHandler ChoreoRed ChoreoNormRed ChoreoCommuteRed IsChoreoCommuteStep ChoreoStep Steppable SteppableAll CLabel shiftFrame shiftAnsCtx shiftEvalCtx shiftCHandler shiftChoreo shiftVal)

-- pn of raise eff is a subset of pn of any ctx[raise eff v]
lemma pn_raise_sub_pnChoreo
    (Γ : TyCtx) (ctx : EvalCtx) (eff : Effect) (v' : Val) :
    eff.params.toFinset ⊆ pnChoreo Γ (ctx.fill (.raise eff v')) := by
  apply Finset.Subset.trans _ (Choreo.evalCtx_fill_pn Γ ctx _).2.2
  simp only [pnChoreo, Choreo.pnEff]
  exact Finset.subset_union_left

-- If TypedC (.handle body H) and h.eff.params ⊆ pnChoreo body, then h.eff.params ⊆ H.eff.params
private lemma inner_handle_pctx_sub {h : CHandler}
    -- (F : List CEffSig) (D : List CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hΓ : Choreo.WFTyCtx Γ)
    -- (h H : CHandler) (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect) (body : Choreo)
    (hTy : TypedC F D Θ Γ (.handle body H) τ ē)
    (hSub : h.eff.params.toFinset ⊆ pnChoreo Γ body) :
    h.eff.params.toFinset ⊆ H.eff.params.toFinset := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBody, _⟩ :=
    Choreo.TypedC.inv_handle hWFF hWFD hΓ hTy
  exact Finset.Subset.trans hSub (Choreo.TypedC.pn_subset_pctx hWFF hWFD hBody).1

-- Contexts built entirely of Frame layers (no AnsCtx)
private inductive OnlyFrames : EvalCtx → Prop where
  | nil  : OnlyFrames .nil
  | frame : OnlyFrames rest → OnlyFrames (.frame f rest)

private lemma steppable_onlyFrames {ctx : EvalCtx} (hOF : OnlyFrames ctx) (p : PName) (Γ : TyCtx) :
    Steppable p Γ ctx := by
  induction hOF with
  | nil => exact Steppable.hole p Γ
  | frame _ ih => exact Steppable.frame p Γ _ _ ih

private lemma onlyFrames_boundVariables {ctx : EvalCtx} (hOF : OnlyFrames ctx) :
    ctx.boundVariables = [] := by
  induction hOF with
  | nil => rfl
  | frame _ ih => simp [EvalCtx.boundVariables, ih]

-- Structural decomposition for the raise-in-handle case:
-- Given ctx[raise h.eff v] with Steppable p and h.eff ∉ boundHandlers, one of:
--   A. SteppableAll h.eff.params [] ctx  (handle rule can fire)
--   B. ctx = .ans a rest  (outer commute with Frame.handle h fires on the whole term)
--   C. outer[f[a[inner]]] = ctx[raise_v]  with OnlyFrames outer  (inner commute fires)
private lemma raise_ctx_decomp
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (h : CHandler) (w : Val) (p : PName) (hp : p ∈ h.eff.params.toFinset) :
    ∀ (ctx : EvalCtx) (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect),
      (Choreo.WFTyCtx Γ) →
      TypedC F D Θ Γ (ctx.fill (.raise h.eff w)) τ ē →
      Steppable p Γ ctx →
      h.eff ∉ ctx.boundHandlers →
      SteppableAll h.eff.params Γ ctx ∨
      (∃ (a : AnsCtx) (rest : EvalCtx),
        ctx = .ans a rest ∧ ¬(h.eff.params.toFinset ⊆ a.blk Γ)) ∨
      (∃ (outer : EvalCtx) (f : Frame) (a : AnsCtx) (inner : Choreo),
        OnlyFrames outer ∧
        outer.fill (f.fill (a.fill inner)) =
          ctx.fill (.raise h.eff w) ∧
        ¬(∃ H, f = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.blk Γ)) := by
  intro ctx
  induction ctx with
  | nil =>
    intro _ _ _ _ _ _ _ _
    left; intro q _; exact Steppable.hole q _
  | frame f rest ih =>
    intro Θ Γ τ ē hΓ hTy hSteppable hBh
    have hSteppableRest : Steppable p Γ rest := by
      cases hSteppable with | frame => assumption
    have hBhRest : h.eff ∉ rest.boundHandlers := by
      cases f with
      | handle H =>
        simp only [EvalCtx.boundHandlers, List.mem_append, List.mem_singleton, not_or] at hBh
        exact fun hmem => hBh.1 hmem
      -- | appL _
      | appR _ | ite _ _ _ | letL _ _ => exact hBh
    obtain ⟨Θ', τ', ē', hTyRest⟩ : ∃ Θ' τ' ē',
        TypedC F D Θ' Γ (rest.fill (.raise h.eff w)) τ' ē' := by
      cases f with
      -- | appL m2 =>
      --   obtain ⟨_, _, hm1, _⟩ := Choreo.TypedC.inv_app hWFF hWFD hΓ hTy
      --   exact ⟨Θ, _, _, hm1⟩
      | appR v' =>
        obtain ⟨_, _, _, _, _, hm2⟩ := Choreo.TypedC.inv_app hWFF hWFD hΓ hTy
        exact ⟨Θ, _, _, hm2⟩
      | ite p' mt me =>
        obtain ⟨_, hm, _, _⟩ := Choreo.TypedC.inv_ite hTy
        exact ⟨Θ, _, _, hm⟩
      | letL t' m2 =>
        obtain ⟨_, _, hm, _⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hTy
        exact ⟨Θ, _, _, hm⟩
      | handle H =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩ :=
          Choreo.TypedC.inv_handle hWFF hWFD hΓ hTy
        exact ⟨H.eff.params.toFinset, _, _, hm⟩
    rcases ih Θ' Γ τ' ē' hΓ hTyRest hSteppableRest hBhRest with
      hSAC | ⟨a, rest_inner, hrfl, hNotSub⟩ | ⟨outer, f', a, inner, hOF, hDecomp', hCond'⟩
    · -- Case A: SteppableAll rest → SteppableAll (.frame f rest)
      left; intro q hq; exact Steppable.frame q Γ f rest (hSAC q hq)
    · -- Case B (from IH): rest = .ans a rest_inner → produce Case C
      subst hrfl
      right; right
      refine ⟨.nil, f, a, rest_inner.fill (.raise h.eff w),
              OnlyFrames.nil, ?_, ?_⟩
      · simp [EvalCtx.fill, AnsCtx.fill]
      · rintro ⟨H, hfH, hHSub⟩
        apply hNotSub
        apply Finset.Subset.trans _ hHSub
        apply inner_handle_pctx_sub hWFF hWFD hΓ
        · rw [hfH] at hTy; exact hTy
        · exact pn_raise_sub_pnChoreo Γ (.ans a rest_inner) h.eff w
    · -- Case C (from IH): prepend f to outer
      right; right
      exact ⟨.frame f outer, f', a, inner, OnlyFrames.frame hOF,
             by simp [EvalCtx.fill, hDecomp'], hCond'⟩
  | ans a rest _ =>
    intro _ Γ _ _ _ _ hSteppable _
    have hPnA : p ∉ a.blk Γ := by
      cases hSteppable with | ans _ _ _ hPn => exact hPn
    right; left
    exact ⟨a, rest, rfl, fun hSub => hPnA (hSub hp)⟩

-- Condition for a stack of answering contexts: each a.pn is checked at the context
-- accumulated by outer letA binders, going outermost-first.
def AnsCtxsOK (p : PName) (Γ : TyCtx) : List AnsCtx → Prop
  | []         => True
  | a :: rest  => p ∉ a.pn Γ ∧ AnsCtxsOK p (a.binders ++ Γ) rest

-- -- Choreo.TypedC.next_step_eff (Next Step with Effects)
/-- For a typed choreography `M` in which participant `p` occurs, exactly
one of four shapes holds: `M` decomposes as a `p`-steppable context around a
`p`-redex; `M` is a stack of answering contexts around a value with `p` not
in any of them; `M` is stuck as a context around `raise eff M'` for an
unhandled `eff ∈ ē`; or `M` is stuck at a free variable `p`-relevant
position. The effect-aware progress lemma feeding `Choreo.TypedC.next_step` and the
projection simulation argument. -/
lemma Choreo.TypedC.next_step_eff
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hΓ :Choreo.WFTyCtx Γ)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (ē : List Effect) (p: PName)
    (hM : TypedC F D Θ Γ M τ ē)
    (hp : p ∈ pnChoreo Γ M) (hTight : Choreo.SpineTight p Γ M) :
    -- Case 1: M decomposes as ℰ[Δ] where Δ is a redex at p
    (∃ (ctx : EvalCtx) (Δ : Choreo),
        Steppable p Γ ctx ∧
        RedexAt F D (ctx.boundVariables ++ Γ) p Δ ∧
        ctx.fill Δ = M) ∨
    -- Case 2: M is a handled value (stack of answering contexts around a value)
    (∃ (ansCtxs : List AnsCtx) (v : Val),
        AnsCtxsOK p Γ ansCtxs ∧
        ansCtxs.foldr (fun a acc => a.fill acc) (.val v) = M) ∨
    -- Case 3: M decomposes as ℰ[raise eff v']
    -- The raise's argument is a value by construction, so there is nothing left to
    -- evaluate inside it; this is what lets the `handle` case below conclude without
    -- recursing into the argument.
    (∃ (ctx : EvalCtx) (eff : Effect) (v' : Val),
        Steppable p Γ ctx ∧
        eff ∈ ē ∧
        eff ∉ ctx.boundHandlers ∧
        ctx.fill (.raise eff v') = M) ∨
    -- Case 4: M = ℰ[.var i] for some steppable ℰ (stuck at a free variable with p ∈ pnTy(Γ[j]))
    (∃ (ctx : EvalCtx) (j : Nat),
        Steppable p Γ ctx ∧
        j < Γ.length ∧
        p ∈ pnVal (ctx.boundVariables ++ Γ) (.var (ctx.boundVariables.length + j)) ∧
        (ctx.fill (.val (.var (ctx.boundVariables.length + j))) = M ∨
        ∃ M', ctx.fill (.app (.var (ctx.boundVariables.length + j)) M') = M))
        := by
    -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
  cases M with
  | val v => exact Or.inr (Or.inl ⟨[], v, trivial, rfl⟩)
  | raise eff v' =>
    -- `raise eff v'` is itself the Case-3 decomposition, with an empty context.
    obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffMem, hv, hSub⟩ :=
      Choreo.TypedC.inv_raise F D hWFF Θ Γ eff v' τ ē hM
    exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.nil, eff, v', Steppable.hole _ _, hEffMem,
      by simp [EvalCtx.boundHandlers], by simp [EvalCtx.fill]⟩))
  | call f ps =>
    -- Notice p ∈ ps because we assumed p ∈ pn(M).
    -- Hence M = ctx [Δ] where ctx = • and Δ = M.
    have hPinPs : p ∈ ps := by
      simp [pnChoreo] at hp
      exact hp
    rcases Choreo.TypedC.inv_call hWFD hM with ⟨qs, M, τ', ē', hDef, hLen, hNodup, hTySub, hEffSub⟩
    exact Or.inl ⟨EvalCtx.nil, .call f ps, by simp [Steppable.hole], RedexAt.step _ _ _ (ChoreoRed.def_ f _ _ _ _ _ hDef hLen hNodup) (by simp [pnLbl, hPinPs]), by simp [EvalCtx.fill]⟩
  | select q r l m =>
    -- 1. If p is q or r, then M = ctx [Δ] where ctx = • and Δ = M.
    -- 2. Otherwise, by the inductive hypothesis, we have three cases:
    --   (a) m = ctx [Δ] where Δ is a redex at p, so M = sel q r l (ctx [Δ]) = (sel q r l ctx) [Δ].
    --   (b) m = 𝒜₁[𝒜₂[…[v]…]] where p ∉ pn(𝒜⋆), so M = sel q r l (𝒜₁[𝒜₂[…[v]…]]).
    --   (c) m = ctx [raise V] where p is steppable in ctx, F(p̄) ∈ ē, and F(p̄) ∉ ctx.boundHandlers,
    --       so M = sel q r l (ctx [raise V]) = (sel q r l ctx) [raise V].
    by_cases hpr : p = q ∨ p = r
    · -- Case 1: p is q or r, so M = ctx [Δ] where ctx = • and Δ = M.
      exact Or.inl ⟨EvalCtx.nil, .select q r l m, by simp [Steppable.hole], RedexAt.step _ _ _ (ChoreoRed.select q r l m) (by simp [pnLbl, hpr]), by simp [EvalCtx.fill]⟩
    · -- Case 2: p is not q or r, so we apply the inductive hypothesis to m.
      simp [pnChoreo] at hp
      have hpn := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hM).1
      simp [pnChoreo] at hpn
      obtain ⟨hq, hr, hm⟩ := Choreo.TypedC.inv_sel hM
      rw [not_or] at hpr
      simp [hpr] at hp
      have hInd := Choreo.TypedC.next_step_eff F D hWFF hWFD hΓ Θ m τ ē p hm hp (by simp only [Choreo.SpineTight] at hTight; exact hTight)
      match hInd with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.ans (AnsCtx.selA q r l) ctx, Δ, Steppable.ans _ _ _ _ (by simp [AnsCtx.blk, hpr]) hSteppable, hRedex, by simp [EvalCtx.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v, hPn, hDecomp⟩) =>
        exact Or.inr (Or.inl ⟨(AnsCtx.selA q r l) :: ansCtxs, v, ⟨by simp [AnsCtx.pn, hpr], hPn⟩, by simp [hDecomp]⟩)
      | .inr (.inr (.inl ⟨ctx, eff, v, hSteppable, hEff, hBh, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.ans (AnsCtx.selA q r l) ctx, eff, v, Steppable.ans _ _ _ _ (by simp [AnsCtx.blk, hpr]) hSteppable, hEff, hBh,
          by simp [EvalCtx.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.ans (AnsCtx.selA q r l) ctx, i,
          Steppable.ans _ _ _ _ (by simp [AnsCtx.blk, hpr]) hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, EvalCtx.boundVariables, hDecomp]⟩))
  | letIn t m1 m2 =>
    obtain ⟨_, hWFt, hm1ty, hm2ty⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hM
    -- simp only [semiANF] at hSANF
    by_cases hpm1 : p ∈ pnChoreo Γ m1
    · have hInd := Choreo.TypedC.next_step_eff F D hWFF hWFD hΓ Θ m1 t ē p hm1ty hpm1 (by simp only [Choreo.SpineTight] at hTight; exact hTight.2.1)
      match hInd with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.letL t m2) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                      by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v, hPn, hDecomp⟩) =>
        by_cases ha : ansCtxs = []
        · simp only [ha, List.foldr] at hDecomp
          have hpInV : p ∈ pnVal Γ v := by rw [← hDecomp] at hpm1; simpa [pnChoreo] using hpm1
          exact Or.inl ⟨EvalCtx.nil, .letIn t m1 m2, Steppable.hole _ _,
                        hDecomp ▸ RedexAt.step _ _ _ (ChoreoRed.letVal t v m2) (by simp [pnLbl, hpInV, EvalCtx.boundVariables]),
                        by simp [EvalCtx.fill]⟩
        · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ a.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.letL t m2 = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.blk Γ) :=
            fun ⟨H, hh, _⟩ => by simp at hh
          exact Or.inl ⟨EvalCtx.nil, .letIn t m1 m2, Steppable.hole _ _,
                        hDecomp ▸ RedexAt.norm _ _ (ChoreoRed.commute (Frame.letL t m2) a _ hNonHandle),
                        by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ctx, eff, v, hSteppable, hEff, hBh, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.letL t m2) ctx, eff, v,
                               Steppable.frame _ _ _ _ hSteppable, hEff,
                               by simp [EvalCtx.boundHandlers]; exact hBh,
                               by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.letL t m2) ctx, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables, hDecomp]⟩))
    · simp [pnChoreo, hpm1] at hp
      have hT2 : Choreo.SpineTight p (t :: Γ) m2 := by
        simp only [Choreo.SpineTight] at hTight; exact hTight.2.2
      have hInd := fun h => Choreo.TypedC.next_step_eff F D hWFF hWFD (by simp; exact ⟨hWFt, hΓ⟩) Θ m2 τ ē p hm2ty h hT2
      -- hp : p ∈ pnTy t ∪ pnChoreo (t :: Γ) m2
      -- hInd : p ∈ pnChoreo (t :: Γ) m2 → (4 IH cases for m2 at context t :: Γ)
      have hpt : p ∉ pnTy t := by
        simp only [Choreo.SpineTight] at hTight; exact hTight.1 hpm1
      -- p ∉ pnTy t (tightness) → p ∈ pnChoreo (t :: Γ) m2 (from hp)
      simp only [hpt, false_or] at hp
      match hInd hp with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        -- simp [EvalCtx.boundVariables] at hSteppable
        exact Or.inl ⟨EvalCtx.ans (AnsCtx.letA t m1) ctx, Δ,
          Steppable.ans _ _ _ _ (by simp [AnsCtx.blk, hpm1, hpt]) hSteppable,
          by simp [EvalCtx.boundVariables]; exact hRedex,
          by simp [EvalCtx.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v, hPn, hDecomp⟩) =>
        -- m2 = foldr fill (val v) ansCtxs with AnsCtxsOK p (t :: Γ) ansCtxs
        -- p ∉ pnTy t ✓ and p ∉ pnChoreo Γ m1 ✓ → p ∉ (letA t m1).pn Γ → AnsCtxsOK p Γ (letA t m1 :: ansCtxs)
        exact Or.inr (Or.inl ⟨(AnsCtx.letA t m1) :: ansCtxs, v,
          ⟨by simp only [AnsCtx.pn, Finset.mem_union, not_or]; exact ⟨hpt, hpm1⟩, hPn⟩,
          by simp [AnsCtx.fill, hDecomp]⟩)
      | .inr (.inr (.inl ⟨ctx, eff, v, hStep, hEff, hBH, hFill⟩)) =>
        -- m2 = ctx.fill (raise eff v); wrap with (.ans (.letA t m1) ctx)
        -- p ∉ pnTy t ✓ and p ∉ pnChoreo Γ m1 ✓ → p ∉ (letA t m1).pn Γ → Steppable.ans OK
        exact Or.inr (Or.inr (Or.inl ⟨.ans (.letA t m1) ctx, eff, v,
          Steppable.ans _ _ _ _ (by simp only [AnsCtx.blk, Finset.mem_union, not_or]; exact ⟨hpt, hpm1⟩)
            hStep,
          hEff,
          by simp only [EvalCtx.boundHandlers]; exact hBH,
          by simp [EvalCtx.fill, AnsCtx.fill, hFill]⟩))
      | .inr (.inr (.inr ⟨ctx, j, hStep, hj, hPnVal, hFill⟩)) =>
        cases j with
        | zero =>
          -- j = 0: var at ctx.bv.length in (t :: Γ) has type t, so hPnVal : p ∈ pnTy t
          -- contradicts hpt : p ∉ pnTy t
          simp only [Nat.add_zero, pnVal,
            show (ctx.boundVariables ++ t :: Γ)[ctx.boundVariables.length]? = some t from by simp] at hPnVal
          exact absurd hPnVal hpt
        | succ j' =>
          -- j = j'+1 < (t :: Γ).length = Γ.length+1, so j' < Γ.length ✓
          have hj' : j' < Γ.length := by simp only [List.length_cons] at hj; omega
          -- Convert inner pnVal at (t :: Γ, j'+1) to outer pnVal at (Γ, j')
          have hPnVal' : p ∈ pnVal ((EvalCtx.ans (.letA t m1) ctx).boundVariables ++ Γ)
                                    (.var ((EvalCtx.ans (.letA t m1) ctx).boundVariables.length + j')) := by
            simp only [EvalCtx.boundVariables, List.singleton_append,
                       List.append_assoc, List.length_append, List.length_singleton]
            rwa [show ctx.boundVariables.length + 1 + j' = ctx.boundVariables.length + (j' + 1) from by omega]
          exact Or.inr (Or.inr (Or.inr ⟨.ans (.letA t m1) ctx, j',
            Steppable.ans _ _ _ _ (by simp only [AnsCtx.blk, Finset.mem_union, not_or]; exact ⟨hpt, hpm1⟩)
              hStep,
            hj', hPnVal',
            by simp only [EvalCtx.fill, AnsCtx.fill, EvalCtx.boundVariables,
                           List.length_append, List.length_singleton]
               have heq : ctx.boundVariables.length + 1 + j' =
                           ctx.boundVariables.length + (j' + 1) := by omega
               rw [heq]
               match hFill with | .inl h | .inr h => simp [h]⟩))
  | ite q m1 m2 m_else =>
    obtain ⟨_, hcond, _, _⟩ := Choreo.TypedC.inv_ite hM
    -- simp only [semiANF] at hSANF
    by_cases hpm1 : p ∈ pnChoreo Γ m1
    · -- p ∈ pn(condition): apply IH to condition
      have hInd := Choreo.TypedC.next_step_eff F D hWFF hWFD hΓ Θ m1 (.baseat "Bool" q) ē p hcond hpm1 (by simp only [Choreo.SpineTight] at hTight; exact hTight)
      match hInd with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.ite q m2 m_else) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                      by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v, hPn, hDecomp⟩) =>
        by_cases ha : ansCtxs = []
        · -- m1 = val v; cannot determine if true/false without inversion on val typing
          subst ha
          subst hDecomp
          by_cases hvar : ∃ i, v = Val.var i
          · obtain ⟨i, rfl⟩ := hvar
            simp at hcond
            -- i < Γ.length: since p ∈ pnVal Γ (var i), Γ[i]? must be some t (else pnVal = ∅)
            have hLen : i < Γ.length := by
              simp only [List.foldr, pnChoreo, pnVal] at hpm1
              by_contra hLen
              simp only [Nat.not_lt] at hLen
              simp [List.getElem?_eq_none_iff.mpr hLen] at hpm1
            exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.ite q m2 m_else) EvalCtx.nil, i,
              Steppable.frame _ _ _ _ (Steppable.hole _ _), hLen,
              by simpa [EvalCtx.boundVariables, pnChoreo] using hpm1,
              by simp [EvalCtx.fill, EvalCtx.boundVariables]⟩))
          · have hBool : ∃ b, v = Val.const (.bool b) q :=
              Choreo.val_bool_const_non_var v q hvar (Choreo.TypedC.val_effectFree F D _ _ _ _ _ hcond)
            rcases hBool with ⟨b, hb⟩
            subst hb
            simp [pnChoreo, pnVal] at hpm1
            subst hpm1
            cases b with
            | true => exact Or.inl ⟨EvalCtx.nil, _, Steppable.hole _ _, RedexAt.step _ _ (.parts {p}) (ChoreoRed.ifTrue p m2 m_else) (by simp [pnLbl]), by simp [EvalCtx.fill]⟩
            | false => exact Or.inl ⟨EvalCtx.nil, _, Steppable.hole _ _, RedexAt.step _ _ (.parts {p}) (ChoreoRed.ifFalse p m2 m_else) (by simp [pnLbl]), by simp [EvalCtx.fill]⟩
        · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ a.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.ite q m2 m_else = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.blk Γ) :=
            fun ⟨H, hh, _⟩ => by simp at hh
          exact Or.inl ⟨EvalCtx.nil, .ite q m1 m2 m_else, Steppable.hole _ _,
                        hDecomp ▸ RedexAt.norm _ _ (ChoreoRed.commute (Frame.ite q m2 m_else) a _ hNonHandle),
                        by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ctx, eff, v, hSteppable, hEff, hBh, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.ite q m2 m_else) ctx, eff, v,
                               Steppable.frame _ _ _ _ hSteppable, hEff,
                               by simp [EvalCtx.boundHandlers]; exact hBh,
                               by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.ite q m2 m_else) ctx, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables, hDecomp]⟩))
    · -- p ∉ pn(condition): p ∈ pn(branches), use RedexAt.ite
      have hmm1 : q ∈ pnChoreo Γ m1 := by
        have h := Choreo.pnTy_inner_sub_pnChoreo F D hWFF hWFD Θ Γ m1 (.baseat "Bool" q) ē hcond
        simp only [Choreo.pnTyInner, Finset.singleton_subset_iff] at h; exact h
      have hpBranch : p ∈ pnChoreo Γ m2 ∪ pnChoreo Γ m_else := by
        simp only [pnChoreo, Finset.mem_union, Finset.mem_singleton] at hp ⊢
        have hpne : p ≠ q := fun heq => hpm1 (heq ▸ hmm1)
        tauto
      exact Or.inl ⟨EvalCtx.nil, .ite q m1 m2 m_else, Steppable.hole _ _,
                    RedexAt.ite q m1 m2 m_else (Finset.mem_sdiff.mpr ⟨hpBranch, hpm1⟩),
                    by simp [EvalCtx.fill]⟩
  | app v m =>
    obtain ⟨t, ps, _, hv, _, hm⟩ := Choreo.TypedC.inv_app hWFF hWFD hΓ hM
    -- simp only [semiANF] at hSANF
    -- obtain ⟨v, rfl⟩ := hSANF.1
    simp [pnChoreo] at hp
    by_cases hpm1 : p ∈ pnChoreo Γ (.val v)
    · cases v with
      | var i =>
        rcases Choreo.TypedC.inv_var hv hΓ with ⟨_, hLookup, _⟩
        -- sorry
        have hIdx : i < Γ.length := by
          simp only [List.getElem?_eq_some_iff] at hLookup
          exact hLookup.1
        simp [pnChoreo] at hpm1
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.nil, i, Steppable.hole _ _, hIdx,
          by simpa [pnChoreo, pnVal, EvalCtx.boundVariables] using hpm1,
          by simp [EvalCtx.fill, EvalCtx.boundVariables]⟩))
      | lam t' m' =>
        exact Or.inl ⟨EvalCtx.nil, .app (.lam t' m') m, Steppable.hole _ _,
                      RedexAt.norm _ _ (ChoreoRed.app t' m' m),
                      by simp [EvalCtx.fill]⟩
      | const c q =>
        rcases Choreo.TypedC.inv_const hv with ⟨_, _⟩
        contradiction
      | com p' q =>
        simp [pnChoreo, pnVal] at hp hpm1
        by_cases hpm2 : p ∈ pnChoreo Γ m
        · have hInd2 := Choreo.TypedC.next_step_eff F D hWFF hWFD hΓ Θ m _ _ _ hm hpm2 (by simp only [Choreo.SpineTight] at hTight; exact hTight)
          match hInd2 with
          | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
            exact Or.inl ⟨EvalCtx.frame (Frame.appR (.com p' q)) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                          by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
          | .inr (.inl ⟨ansCtxs, v', hPn, hDecomp⟩) =>
            by_cases ha : ansCtxs = []
            · subst ha
              subst hDecomp
              rcases Choreo.TypedC.inv_com hv with ⟨_, _, _, _, _, hτ⟩
              obtain ⟨rfl⟩ := hτ
              simp only [List.foldr] at hpm2 hm ⊢
              rcases Choreo.val_baseat hm with ⟨c, rfl⟩ | ⟨i, rfl⟩
              · -- v' = c@p' : a genuine (com) redex, and p ∈ {p', q} = pn(com_{p',q})
                exact Or.inl ⟨EvalCtx.nil, _, Steppable.hole _ _,
                  RedexAt.step _ _ (.com p' q) (ChoreoRed.com p' q c) (by simpa [pnLbl] using hpm1),
                  by simp [EvalCtx.fill]⟩
              · -- v' = #i : stuck at a free variable, Case 4
                rcases Choreo.TypedC.inv_var hm hΓ with ⟨_, hLookup, _⟩
                have hIdx : i < Γ.length := by
                  simp only [List.getElem?_eq_some_iff] at hLookup
                  exact hLookup.1
                exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR (.com p' q)) EvalCtx.nil, i,
                  Steppable.frame _ _ _ _ (Steppable.hole _ _), hIdx,
                  by simpa [pnChoreo, pnVal, EvalCtx.boundVariables] using hpm2,
                  by simp [EvalCtx.fill, EvalCtx.boundVariables]⟩))
            · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
              simp only [List.foldr] at hDecomp
              exact Or.inl ⟨EvalCtx.nil, .app (.com p' q) m, Steppable.hole _ _,
                            hDecomp ▸ RedexAt.norm _ _ (ChoreoRed.commute (Frame.appR (.com p' q)) a _ (by simp)),
                            by simp [EvalCtx.fill]⟩
          | .inr (.inr (.inl ⟨ctx, eff', v'', hSteppable, hEff, hBh, hDecomp⟩)) =>
            exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.appR (.com p' q)) ctx, eff', v'',
                         Steppable.frame _ _ _ _ hSteppable, hEff,
                         by simp [EvalCtx.boundHandlers]; exact hBh,
                         by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩))
          | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
            exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR (.com p' q)) ctx, i,
              Steppable.frame _ _ _ _ hSteppable,
              hIdx,
              by simp [EvalCtx.boundVariables]; exact hPnVal,
              by simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables, hDecomp]⟩))
        · rcases Choreo.TypedC.inv_com hv with ⟨_, _, _, _, _, hτ⟩
          obtain ⟨rfl⟩ := hτ
          have hp' := Choreo.baseat_pname_in_pnChoreo F D hWFF hWFD _ _ _ _ _ _ hm
          by_cases hq : p = q
          · -- p is the receiver and p ∉ pn(m2): the [app_com_recv] redex applies
            -- uniformly, whether or not m2 is already a value.
            subst hq
            exact Or.inl ⟨EvalCtx.nil, .app (.com p' p) m, Steppable.hole _ _,
                          RedexAt.app_com_recv p' m hpm2,
                          by simp [EvalCtx.fill]⟩
          · simp [hq] at hpm1
            subst hpm1
            contradiction
    · simp only [pnChoreo] at hpm1
      simp [hpm1] at hp
      have hInd := Choreo.TypedC.next_step_eff F D hWFF hWFD hΓ Θ m _ _ _ hm hp (by simp only [Choreo.SpineTight] at hTight; exact hTight)
      match hInd with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.appR v) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex,
                      by simp [EvalCtx.fill, Frame.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v', hPn, hDecomp⟩) =>
        by_cases ha : ansCtxs = []
        · subst ha
          subst hDecomp
          simp [pnChoreo] at hp hpm1
          have hPnSub := Choreo.pnVal_arg_sub_pnChoreo_fun F D hWFF hWFD _ _ _ _ _ _ _ _ _ hv hm
          simp [pnChoreo] at hPnSub
          absurd hpm1
          exact hPnSub hp
        · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ a.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.appR v = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.blk Γ) :=
            fun ⟨H, hh, _⟩ => by simp at hh
          exact Or.inl ⟨EvalCtx.nil, .app v m, Steppable.hole _ _,
                        hDecomp ▸ RedexAt.norm _ _ (ChoreoRed.commute (Frame.appR v) a _ hNonHandle),
                        by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ctx, eff, v'', hSteppable, hEff, hBh, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.appR v) ctx, eff, v'',
                             Steppable.frame _ _ _ _ hSteppable,
                             hEff,
                             by simp [EvalCtx.boundHandlers]; exact hBh,
                             by simp [EvalCtx.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR v) ctx, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx,
          by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, EvalCtx.boundVariables, hDecomp]⟩))
  | handle m h =>
    by_cases hPnM : p ∈ pnChoreo Γ m
    · obtain ⟨t, ē', qs, rs, sig, hTySub, hEffSub, _, _, _, hSigF, hSigName, _, _, _, _, _, _, _, _, _, hMInner, _⟩ := Choreo.TypedC.inv_handle hWFF hWFD hΓ hM
      have hInd := Choreo.TypedC.next_step_eff F D hWFF hWFD hΓ _ m _ _ p hMInner hPnM (by simp only [Choreo.SpineTight] at hTight; exact hTight.1)
      match hInd with
      | .inl ⟨ctx, Δ, hSteppable, hRedex, hDecomp⟩ =>
        exact Or.inl ⟨EvalCtx.frame (Frame.handle h) ctx, Δ, Steppable.frame _ _ _ _ hSteppable, hRedex, by simp [EvalCtx.fill, hDecomp]⟩
      | .inr (.inl ⟨ansCtxs, v, hPn, hDecomp⟩) =>
        have hpEffPs := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hMInner).1 hPnM
        by_cases ha : ansCtxs = []
        · simp [ha] at hDecomp
          exact Or.inl ⟨EvalCtx.nil, .handle (.val v) h, Steppable.hole _ _, RedexAt.step _ _ _ (ChoreoRed.return_ h v) hpEffPs, by simp [EvalCtx.fill]; exact hDecomp⟩
        · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ha
          simp only [List.foldr] at hDecomp
          have hPnA : p ∉ a.pn Γ := hPn.1
          have hNonHandle : ¬(∃ H, Frame.handle h = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.blk Γ) := by
            intro ⟨H, hhH, hSub⟩
            simp only [Frame.handle.injEq] at hhH
            exact hPnA (AnsCtx.blk_sub_pn _ a (hSub (hhH ▸ hpEffPs)))
          exact Or.inl ⟨EvalCtx.nil, .handle m h, Steppable.hole _ _,
            hDecomp ▸ RedexAt.norm _ _ (ChoreoRed.commute (Frame.handle h) a _ hNonHandle),
            by simp [EvalCtx.fill]⟩
      | .inr (.inr (.inl ⟨ctx, eff, m', hSteppable, hEff, hBh, hDecomp⟩)) =>
        by_cases hne : eff = h.eff
        · subst hne
          have hpEffPs' : p ∈ h.eff.params.toFinset :=
            (Choreo.TypedC.pn_subset_pctx hWFF hWFD hMInner).1 hPnM
          have hTyCtx : TypedC F D h.eff.params.toFinset Γ
              (ctx.fill (.raise h.eff m')) h.retVarTy (h.eff :: ē') :=
            hDecomp ▸ hMInner
          rcases raise_ctx_decomp F D hWFF hWFD h m' p hpEffPs' ctx h.eff.params.toFinset
              Γ h.retVarTy (h.eff :: ē') hΓ hTyCtx hSteppable hBh with
              hSAC | ⟨a, rest_ctx, rfl, hNotSub⟩ | ⟨outer, f, a, inner, hOF, hFillEq, hCond⟩
          · -- Case A: SteppableAll → ChoreoRed.handle fires.  The raise's argument is
            -- a value by construction, so there is no "still evaluating" sub-case.
            exact Or.inl ⟨.nil, .handle m h, Steppable.hole _ _,
              RedexAt.step _ _ (.parts h.eff.params.toFinset)
                (hDecomp ▸ ChoreoRed.handle sig ctx h m' hSAC hSigF hSigName hBh)
                (show p ∈ pnLbl (.parts h.eff.params.toFinset) from hpEffPs'),
              by simp [EvalCtx.fill]⟩
          · -- Case B: ctx = .ans a rest_ctx → commute Frame.handle h past a fires on M
            have hNH : ¬(∃ H, Frame.handle h = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.blk Γ) := by
              rintro ⟨H, hhH, hHSub⟩
              simp only [Frame.handle.injEq] at hhH
              exact hNotSub (hhH ▸ hHSub)
            have hMeq : m = a.fill (rest_ctx.fill (.raise h.eff m')) := by
              rw [← hDecomp]; simp [EvalCtx.fill]
            exact Or.inl ⟨.nil, .handle m h, Steppable.hole _ _,
              RedexAt.norm _ _ (hMeq ▸ ChoreoRed.commute (Frame.handle h) a _ hNH),
              by simp [EvalCtx.fill]⟩
          · -- Case C: inner frame-AnsCtx commute fires; ctx' = frame (handle h) outer
            have hΔeq : outer.fill (f.fill (a.fill inner)) = m := by
              rw [← hDecomp]; exact hFillEq
            -- simp [EvalCtx.boundVariables] at hCond
            exact Or.inl ⟨EvalCtx.frame (Frame.handle h) outer, f.fill (a.fill inner),
              Steppable.frame _ _ _ _ (steppable_onlyFrames hOF p Γ),
              RedexAt.norm _ _ (ChoreoRed.commute f a inner (by simp only [EvalCtx.boundVariables, onlyFrames_boundVariables hOF]; exact hCond)),
              by simp [EvalCtx.fill, hΔeq]⟩
        · -- eff ≠ h.eff: pass through; eff propagates to the outer effect set via hEffSub
          have hEffInOuter : eff ∈ ē := hEffSub.2.1 ((List.mem_cons.mp hEff).resolve_left hne)
          have hBhOuter : eff ∉ (EvalCtx.frame (Frame.handle h) ctx).boundHandlers := by
            simp only [EvalCtx.boundHandlers, List.mem_append, List.mem_singleton]
            rintro (h | h)
            · exact hBh h
            · exact hne h
          exact Or.inr (Or.inr (Or.inl ⟨EvalCtx.frame (Frame.handle h) ctx, eff, m',
            Steppable.frame _ _ _ _ hSteppable, hEffInOuter, hBhOuter,
            by simp [EvalCtx.fill, hDecomp]⟩))
      | .inr (.inr (.inr ⟨ctx, i, hSteppable, hIdx, hPnVal, hDecomp⟩)) =>
        exact Or.inr (Or.inr (Or.inr ⟨EvalCtx.frame (Frame.handle h) ctx, i,
          Steppable.frame _ _ _ _ hSteppable,
          hIdx, by simp [EvalCtx.boundVariables]; exact hPnVal,
          by simp [EvalCtx.fill, EvalCtx.boundVariables, hDecomp]⟩))
    · simp [pnChoreo, hPnM] at hp
      exact Or.inl ⟨EvalCtx.nil, .handle m h, by simp [Steppable.hole], RedexAt.handle _ _ (by simp [hp, hPnM, EvalCtx.boundVariables]), by simp [EvalCtx.fill]⟩
    -- 1. If p ∉ pn(m), then p ∈ pn(h). Hence, M is a redex at p with ctx = • and Δ = M.
    -- 2. Otherwise, by the inductive hypothesis for m, we have three cases:
    --   (a) m = ctx [Δ] where Δ is a redex at p, so M = (handle ctx h) [Δ].
    --   (b) m = 𝒜₁[𝒜₂[…[v]…]] where p ∉ pn(𝒜⋆). We split into two cases.
    --      i. If 𝒜⋆ = •, then m = v. Then M = is a redex for (return).
    --     ii.
    --   (c) m = ctx [raise eff V] where eff.params are steppable in ctx, eff ∈ ē, and eff ∉ ctx.boundHandlers.
    --       If h is a handler for eff, then M is a redex for (handle).
    --       Otherwise, M = (handle ctx h) [raise eff V] with eff.params steppable in (handle ctx h), eff ∈ ē, and eff ∉ (handle ctx h).boundHandlers.

-- Choreo.TypedC.next_step (Next Step, effect-free)
-- Let M be a closed choreography with θ ; [] ⊢ M : τ | [] and p ∈ pnChoreo [] M.
-- Then one of the following holds:
--   (1) M = ℰ[Δ] for some ℰ, Δ where Δ is a redex at p and ℰ is steppable at p, or
--   (2) M = 𝒜₁[𝒜₂[…[V]…]] for a stack of answering contexts where V is a value and p ∉ pn(𝒜⋆).
/-- Effect-free specialization of `Choreo.TypedC.next_step_eff` for a closed program
(`Γ = []`, `ē = []`): the stuck-on-`raise` case is impossible, leaving just
the redex-decomposition and value-stack cases. -/
lemma Choreo.TypedC.next_step
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (p: PName)
    (hM : TypedC F D Θ [] M τ [])
    (hp : p ∈ pnChoreo [] M) (hTight : Choreo.SpineTight p [] M) :
    -- Case 1: M decomposes as ℰ[Δ] where Δ is a redex at p
     (∃ (ctx : EvalCtx) (Δ : Choreo),
        Steppable p [] ctx ∧
        RedexAt F D ctx.boundVariables p Δ ∧
        ctx.fill Δ = M) ∨
    -- Case 2: M is a stack of answering contexts around a value
    (∃ (ansCtxs : List AnsCtx) (v : Val),
        AnsCtxsOK p [] ansCtxs ∧
        ansCtxs.foldr (fun a acc => a.fill acc) (.val v) = M) := by
    -- Apply Choreo.TypedC.next_step_eff and rule out the third case since ē = [].
  have h := Choreo.TypedC.next_step_eff F D hWFF hWFD (by simp) Θ M τ [] p hM hp hTight
  rcases h with h1 | h2 | ⟨_, eff, _, _, hEffMem, _, _⟩ | ⟨_, _, _, hIdx, _, _⟩
  · simp only [List.append_nil] at h1; exact Or.inl h1
  · exact Or.inr h2
  · simp at hEffMem
  · simp at hIdx

end Choreff
