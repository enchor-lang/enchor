import Choreff.Choreo.Progress
import Choreff.Choreo.Typing.EffectErase
import Choreff.Choreo.Typing.Substitution

/-!
# Preservation

Subject reduction: `ChoreoRed.preservation` (one `ChoreoRed` step) and `ChoreoStep.preservation` (any `ChoreoStep`).
-/

namespace Choreff.Choreo

-- A2: pnTyInner τ ⊆ pnTy τ.
theorem pnTy_inner_sub_pnTy (τ : Ty) : pnTyInner τ ⊆ pnTy τ := by
  induction τ with
  | boolAt p => simp [pnTyInner, pnTy]
  | arrow τ₁ ps ē τ₂ _ ih2 =>
    simp only [pnTyInner, pnTy]
    exact Finset.Subset.trans ih2
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)

-- C1: pnTyInner τ ⊆ pnCExp Γ M whenever Θ ; Γ ⊢ M : τ | ē.
-- Key: pnTyInner strips arrow wrappers, so the abs case works even though
-- the ps/ē annotations of the arrow type need not appear in the body.
lemma pnTy_inner_sub_pnCExp
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (Γ : TyCtx) (M : CExp) (τ : Ty) (ē : EffSet)
    (hM : TypedC 𝔽 𝔻 Θ Γ M τ ē) :
    pnTyInner τ ⊆ pnCExp Γ M := by
  -- A corollary of pnTy_sub_pnCExp.
  exact (pnTy_inner_sub_pnTy τ).trans (pnTy_sub_pnCExp hWFF hWFD hM)

-- C2: If Θ ; Γ ⊢ M : boolAt p | ē then p ∈ pnCExp Γ M.
lemma boolAt_pname_in_pnCExp
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (Γ : TyCtx) (M : CExp) (p : PName) (ē : EffSet)
    (hM : TypedC 𝔽 𝔻 Θ Γ M (.boolAt p) ē) :
    p ∈ pnCExp Γ M := by
  have h := pnTy_inner_sub_pnCExp 𝔽 𝔻 hWFF hWFD Θ Γ M (.boolAt p) ē hM
  simp only [pnTyInner] at h
  exact Finset.singleton_subset_iff.mp h

-- ─── pnTyDom: mirror of pnTyInner for domain (contravariant) positions ─────
--
-- pnTyInner (above) tracks the covariant/final-result part of a type.
-- pnTyDom is its mirror image: it collects the pn of *every* domain along the
-- currying spine, i.e. every contravariant position. Together with
-- pnTy_inner_sub_pnCExp this shows that the only part of pnTy τ that can
-- "outrun" pnCExp Γ M is the decorative `ps` annotation directly on τ itself
-- (subtyping can freely widen that), not any domain or the innermost `Bool`.

-- D1: pnTyDom τ ⊆ pnTy τ.
theorem pnTy_dom_sub_pnTy (τ : Ty) : pnTyDom τ ⊆ pnTy τ := by
  induction τ with
  | boolAt p => simp [pnTyDom]
  | arrow τ₁ ps ē τ₂ _ ih2 =>
    simp only [pnTyDom, pnTy]
    apply Finset.union_subset
    · exact Finset.Subset.trans
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
        Finset.subset_union_left
    · exact Finset.Subset.trans ih2
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)

-- D2: TySub is antitone on pnTyDom — widening a type (τ <: τ') can only shrink
-- the domain-positions pn, dually to how TySub_pnTy_inner keeps the covariant
-- inner type fixed and pn_subset_ty_sub grows the whole-type pn.

-- D3: pnTyDom τ ⊆ pnCExp Γ M whenever Θ ; Γ ⊢ M : τ | ē.
-- Mirror of pnTy_inner_sub_pnCExp, using antitonicity in the `sub` case
-- instead of the equality TySub_pnTy_inner.
lemma pnTy_dom_sub_pnCExp
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (Γ : TyCtx) (M : CExp) (τ : Ty) (ē : EffSet)
    (hM : TypedC 𝔽 𝔻 Θ Γ M τ ē) :
    pnTyDom τ ⊆ pnCExp Γ M := by
  -- A corollary of pnTy_sub_pnCExp.
  exact (pnTy_dom_sub_pnTy τ).trans (pnTy_sub_pnCExp hWFF hWFD hM)

-- Answer to: in a well-typed application (app M (val V)), can a process
-- mentioned by the argument V be absent from pnCExp Γ M? No — every process
-- name in a value's pn is already accounted for by the function it is applied to.
lemma pnVal_arg_sub_pnCExp_fun
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (Θ : PCtx) (Γ : TyCtx) (M : CExp) (V : Val) (τ τ' : Ty) (ps : Finset PName) (ē₁ ē : EffSet)
    (hM : TypedC 𝔽 𝔻 Θ Γ M (.arrow τ ps ē₁ τ') ē)
    (hV : TypedC 𝔽 𝔻 Θ Γ (.val V) τ ē) :
    pnVal Γ V ⊆ pnCExp Γ M := by
  have hV' := pn_subset_val 𝔽 𝔻 hWFF hWFD Θ Γ V τ ē hV
  have hDom : pnTy τ ⊆ pnTyDom (.arrow τ ps ē₁ τ') := by
    simp only [pnTyDom]; exact Finset.subset_union_left
  have hM' := pnTy_dom_sub_pnCExp 𝔽 𝔻 hWFF hWFD Θ Γ M _ ē hM
  exact Finset.Subset.trans hV' (Finset.Subset.trans hDom hM')

-- ─── Private helpers for D0 ──────────────────────────────────────────────────

-- Uniqueness of CEffSig by name (from WFEffSigs nodup constraint).
-- Needed for the raise case: two raise derivations for the same eff must use the same sig.

-- Uniqueness of CProcDef by name (from WFProcDefs nodup constraint).
-- Needed for the call case: two call derivations for the same f must use the same def.

-- pnTyInner of a var-typed term equals pnTyInner of the looked-up context type.
-- (The type may be wrapped in TySub layers by the sub rule.)

-- pnTyInner of a const-typed term is {p} (the constant's location).

-- pnTyInner of a call-typed term equals pnTyInner of the canonical substPNamesTy result.
-- Uses WFProcDefs name uniqueness: both derivations must reference the same def.

-- D0: Two typing derivations for the same M under the same Γ yield equal pnTyInner.
-- Proof: induction on the first derivation hM; for each constructor, use the appropriate
-- TypedC.inv_* to extract the matching structure from hM', then apply the IH.

-- D1: If M can be typed as both boolAt p and boolAt q under the same Γ, then p = q.

lemma evalCtx_fill_pnCExp:
    pnCExp Γ (EvalCtx.fill ℰ M) = pnCExp (ℰ.boundVariables ++ Γ) M ∪ ℰ.pn Γ := by
  induction ℰ generalizing Γ with
  | nil => simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables]
  | frame ℱ rest ih =>
    cases ℱ with
    | appR V =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnCExp, Frame.pn, ih, EvalCtx.pn]
      rw [←Finset.union_assoc]
      nth_rewrite 2 [Finset.union_comm]
      rw [Finset.union_assoc]
    | ite p M1 M2 =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnCExp, Frame.pn, ih, EvalCtx.pn]
      nth_rewrite 2 [Finset.union_comm]
      rw [Finset.union_assoc]
    | letL τ M2 =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnCExp, Frame.pn, ih, EvalCtx.pn]
      rw [←Finset.union_assoc]
      nth_rewrite 2 [Finset.union_comm]
      nth_rewrite 3 [Finset.union_comm]
      rw [Finset.union_assoc]
    | handle H =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnCExp, Frame.pn, ih, EvalCtx.pn]
      nth_rewrite 2 [Finset.union_comm]
      rfl
  | ans 𝒜 rest ih =>
    cases 𝒜 with
    | letA τ M1 =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, AnsCtx.fill, AnsCtx.binders, pnCExp, AnsCtx.pn, ih, EvalCtx.pn]
      rw [←Finset.union_assoc]
      rw [←Finset.union_assoc]
      nth_rewrite 2 [Finset.union_comm]
      rw [Finset.union_assoc]
      rw [Finset.union_assoc]
    | selA p q l =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, AnsCtx.fill, AnsCtx.binders, pnCExp, AnsCtx.pn, ih, EvalCtx.pn]

-- A value typed at `Bool@p` is either a constant located at `p`, or a variable
-- (whose type in Γ is `Bool@p`).  Generalises `val_bool_const` to an arbitrary term
-- context and an arbitrary effect set.
lemma val_boolAt
    (h : TypedC 𝔽 𝔻 Θ Γ (.val V) (.boolAt p) ē) :
    (∃ c, V = .const c p) ∨ (∃ i, V = .var i) := by
  generalize hmv : (.val V : CExp) = mv at h
  generalize hτ  : (Ty.boolAt p)   = τ  at h
  induction h generalizing V p with
  | const _ _ c p' _ =>
    simp only [CExp.val.injEq] at hmv
    simp only [Ty.boolAt.injEq] at hτ
    exact Or.inl ⟨c, hmv ▸ hτ ▸ rfl⟩
  | var _ _ x _ _ _ =>
    simp only [CExp.val.injEq] at hmv
    exact Or.inr ⟨x, hmv⟩
  | com _ _ _ _ _ _ | abs _ _ _ _ _ _ _ _ _ =>
    simp at hτ
  | raise _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv
  | sub _ _ _ _ _ _ _ hInner hTySub hEffSub ih =>
    subst hτ
    cases hTySub with
    | boolAt => exact ih hmv rfl
  | sel _ _ _ _ _ _ _ _ _ _ _ _ | app _ _ _ _ _ _ _ _ _ _ _ _
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | letIn _ _ _ _ _ _ _ _ _ _ _
  | call _ _ _ _ _ _ _ _ _ _ _ _ | handle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv

-- ─── Sharp effect erasure: erase from the row only, keeping the type ─────────
--
-- `TypedC.effectErase_strong` erases `eff` from the type as well as from the row,
-- so its users pay an extra `pnTy τ ⊊ eff.params` hypothesis to rewrite
-- `eraseEffTy eff τ` back to `τ` (`typeEffectErase`).  That hypothesis is
-- not available where it matters (a handler whose body type has slack at a
-- participant absent from the body).
--
-- It is not needed.  `eff` can only occur in *covariant* positions of `τ`: a
-- contravariant position is a domain, and `pnTy_dom_sub_pnCExp` bounds
-- the domains by `pn(M) ⊊ eff.params`, so erasure is the identity there
-- (`typeEffectErase`) and the erased type is a *subtype* of the original.
-- One `TypedC.sub` then recovers `τ`.

-- `eraseEffTy eff τ ≤ τ` whenever erasure leaves every domain of `τ` alone.
lemma eraseEffTy_sub {Θ : PCtx} (eff : Effect) :
    ∀ (τ : Ty), pnTyDom τ ⊆ eff.params.toFinset → pnTyDom τ ≠ eff.params.toFinset →
      pnTy τ ⊆ Θ → TyEffNodup τ → TySub Θ (eraseEffTy eff τ) τ := by
  intro τ
  induction τ with
  | boolAt p =>
    intro _ _ hΘ _
    exact TySub.boolAt p (hΘ (by simp [pnTy]))
  | arrow τ₁ ps ē τ₂ _ ih2 =>
    intro hSub hNe hΘ hNd
    simp only [pnTyDom] at hSub hNe
    have hΘ' := hΘ
    simp only [pnTy, Finset.union_subset_iff] at hΘ'
    obtain ⟨⟨⟨hPs, hPn1⟩, hPn2⟩, hPnē⟩ := hΘ'
    obtain ⟨hNdē, hNd1, hNd2⟩ := hNd
    -- every subset of `pnTyDom (arrow …)` sits strictly inside `eff.params`
    have hStrict : ∀ S : Finset PName, S ⊆ pnTy τ₁ ∪ pnTyDom τ₂ →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset := fun S hS =>
      ⟨Finset.Subset.trans hS hSub,
       fun hEq => hNe (Finset.Subset.antisymm hSub (hEq ▸ hS))⟩
    have hId1 : eraseEffTy eff τ₁ = τ₁ :=
      typeEffectErase eff τ₁ (hStrict _ Finset.subset_union_left)
    have hdom2 := hStrict (pnTyDom τ₂) Finset.subset_union_right
    have hEq := pnTy_eraseEffTy_eq eff (Ty.arrow τ₁ ps ē τ₂)
    simp only [eraseEffTy] at hEq
    simp only [eraseEffTy]
    refine TySub.arrow _ _ _ _ _ _ _ _ ?_ (ih2 hdom2.1 hdom2.2 hPn2 hNd2) ?_ hΘ ?_ ?_
    · rw [hId1]; exact TySub.refl τ₁ hPn1 hNd1
    · exact le_of_eq hEq
    · exact ⟨hPnē, fun x hx => (Finset.mem_filter.mp hx).1, hNdē⟩
    · exact ge_of_eq hEq

-- The sharp version of `TypedC.effectErase_strong`: the type is unchanged.
lemma TypedC.effectErase_row
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    (hM : TypedC 𝔽 𝔻 Θ Γ M τ ē)
    (hPn : pnCExp Γ M ⊆ eff.params.toFinset ∧ pnCExp Γ M ≠ eff.params.toFinset) :
    TypedC 𝔽 𝔻 Θ Γ M τ (eraseEffSet eff ē) := by
  have hErased := TypedC.effectErase_strong hWFF hWFD hΓ hM hPn
  have hdom : pnTyDom τ ⊆ pnCExp Γ M :=
    pnTy_dom_sub_pnCExp 𝔽 𝔻 hWFF hWFD Θ Γ M τ ē hM
  have hdomSub : pnTyDom τ ⊆ eff.params.toFinset := Finset.Subset.trans hdom hPn.1
  have hdomNe : pnTyDom τ ≠ eff.params.toFinset := fun hEq =>
    hPn.2 (Finset.Subset.antisymm hPn.1 (hEq ▸ hdom))
  obtain ⟨-, hPnτ, hPnē⟩ := TypedC.pn_subset_pctx hWFF hWFD hM
  obtain ⟨hNdτ, hNdē⟩ := well_typed_tyEffNodup_effSetNodup hWFF hWFD hM hΓ
  exact TypedC.sub Θ Γ M _ τ _ _ hErased
    (eraseEffTy_sub eff τ hdomSub hdomNe hPnτ hNdτ)
    ⟨Finset.Subset.trans (pnEffSet_eraseEffSet_subset eff ē) hPnē,
     EffSet.subset_refl _, effSetNodup_eraseEffSet eff hNdē⟩

-- ChoreoRed.preservation (Small Step Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  M →^a M',
-- then Θ ; Γ ⊢ M' : τ | ē.
/-- Preservation for a single unlabeled `ChoreoRed` step (no evaluation
context involved yet): typing is preserved across the step. -/
lemma ChoreoRed.preservation
    (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    (M M' : CExp) (a : CAction)
    (hM  : TypedC 𝔽 𝔻 Θ Γ M τ ē)
    (hRed : ChoreoRed 𝔽 𝔻 Γ M a M') :
    TypedC 𝔽 𝔻 Θ Γ M' τ ē := by
  revert M' a hRed
  induction hM with
  | sub Θ Γ m t τ' ē1 ē2 hInner hTySub hEffSub ih =>
    -- KEY CASE: The IH on hInner gives
    --   ih : ∀ M' a, ChoreoRed 𝔻 Γ m a M' → TypedC 𝔽 𝔻 Θ Γ M' t ē1
    -- Apply it and wrap with TypedC.sub.
    intro M' a hRed
    exact TypedC.sub Θ Γ M' t τ' ē1 ē2 (ih hΓ M' a hRed) hTySub hEffSub
  -- ── Generalize helper macro ───────────────────────────────────────────────────
  -- To case-split on hRed when M is a concrete term, we generalize M to a free
  -- variable M_gen, record the equation h : concrete_M = M_gen, intro hRed, then
  -- cases hRed works because M_gen is free. In each branch M_gen is substituted
  -- with the constructor's LHS, turning h into a contradiction or equality.
  --
  -- For commute: h : concrete_M = f.fill (a.fill m). Cases on f; each branch
  -- makes f.fill concrete (.app/.ite/.letIn/.handle), and simp_all [Frame.fill]
  -- closes impossible branches.
  -- ── Value cases ──────────────────────────────────────────────────────────────
  -- Values .val V cannot head-reduce: Frame.fill always produces app/ite/letIn/handle,
  -- never .val, so both direct constructors and commute are impossible.
  | com Θ Γ p q hpΘ hqΘ =>
    generalize h : CExp.val (Val.com p q) = M_gen
    intro M' a hRed
    cases hRed with
    | commute ℱ 𝒜 m _ => cases ℱ <;> simp_all [Frame.fill]
    | _ => simp_all
  | var Θ Γ x t hLookup hPn =>
    generalize h : CExp.val (Val.var x) = M_gen
    intro M' a hRed
    cases hRed with
    | commute ℱ 𝒜 m _ => cases ℱ <;> simp_all [Frame.fill]
    | _ => simp_all
  | const Θ Γ c p hpΘ =>
    generalize h : CExp.val (Val.const c p) = M_gen
    intro M' a hRed
    cases hRed with
    | commute ℱ 𝒜 m _ => cases ℱ <;> simp_all [Frame.fill]
    | _ => simp_all
  | abs Θ Γ t τ' ps ē body hBody hPn hPnEq =>
    generalize h : CExp.val (Val.lam t body) = M_gen
    intro M' a hRed
    cases hRed with
    | commute ℱ 𝒜 m _ => cases ℱ <;> simp_all [Frame.fill]
    | _ => simp_all
  | raise Θ Γ sig eff V hSig hName hLen hNodup hPs hV ihV =>
    generalize h : CExp.raise eff V = M_gen
    intro M' a hRed
    cases hRed with
    | commute ℱ 𝒜 m _ => cases ℱ <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── sel case ─────────────────────────────────────────────────────────────────
  -- Only ChoreoRed.select applies; commute is impossible since Frame.fill never
  -- produces .select. The reduction is .select p q l m → m; return hm.
  | sel Θ Γ p q l m τ ē hp hq hm ih =>
    generalize h : CExp.select p q l m = M_gen
    intro M' a hRed
    cases hRed with
    | select p' q' l' m' =>
      -- h : .select p q l m = .select p' q' l' m', so m = m', return hm
      simp only [CExp.select.injEq] at h
      exact h.2.2.2 ▸ hm
    | commute ℱ 𝒜 m' _ => cases ℱ <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── app case ─────────────────────────────────────────────────────────────────
  -- Applicable ChoreoRed rules: app (β-reduction), com (communication), commute.
  -- commute with f = .appL or .appR is possible
  | app Θ Γ V₁ M₂ t τ' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    generalize h : CExp.app V₁ M₂ = M_gen
    intro M' a hRed
    cases hRed with
    | app ty body m' =>
      simp only [CExp.app.injEq] at h
      have hm1_eq := h.1; have hm2_eq := h.2
      subst hm1_eq; subst hm2_eq
      -- hm1 : TypedC ... (.val (.lam ty body)) (.arrow t ps ē τ') ē
      -- TypedC.inv_lam gives: TySub t ty, body typed under ty :: Γ at τ' | ē
      obtain ⟨t_a, t'_a, ps_a, ē_a, hτ, hNdTy, hPn, hSub, hBody⟩ :=
        TypedC.inv_lam hm1
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
      -- Now: hSub : TySub t ty, hBody : TypedC ... (ty :: Γ) body τ' ē
      -- subst hm2_eq substituted m' := M₂, so use M₂ here
      have hPn' : pnTy ty ⊆ Θ ∧ pnEffSet ē ⊆ Θ:= by
        have hPnChoreoM1 := (TypedC.pn_subset_pctx hWFF hWFD hm1).1
        have hPnEffM1 := (TypedC.pn_subset_pctx hWFF hWFD hm1).2.2
        simp [pnCExp, pnVal] at hPnChoreoM1
        exact ⟨Finset.Subset.trans (Finset.subset_union_left) hPnChoreoM1, hPnEffM1⟩
      have hWFm2 := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm2 hΓ
      have hm2' := TypedC.sub Θ Γ M₂ t ty ē ē hm2 hSub ⟨hPn'.2, EffSet.subset_refl _, hWFm2.2⟩
      -- the body is typed at the function's latent row ē₁ ⊆ ē; widen it here.
      have hBodyΘ := TypedC.mono_pctx 𝔽 𝔻 _ _ _ _ _ _ hBody hPn
      have hWFbody := well_typed_tyEffNodup_effSetNodup hWFF hWFD hBodyΘ
        (by intro x hx; simp at hx; rcases hx with rfl | hx; exact hNdTy; exact hΓ x hx)
      have hBody' := TypedC.sub _ _ _ τ' τ' ē₁ ē hBodyΘ
        (TySub.refl τ' (TypedC.pn_subset_pctx hWFF hWFD hBodyΘ).2.1 hWFbody.1)
        ⟨hPn'.2, hē₁, hWFm2.2⟩
      exact TypedC.letIn Θ Γ ty τ' M₂ body ē hm2' hBody'
    | com p q c =>
      -- h : .app M₁ M₂ = .app (.val (.com p q)) (.val (.const c p))
      -- Reduction: (.app (.val (.com p q)) (.val (.const c p))) → (.val (.const c q))
      simp only [CExp.app.injEq] at h
      have hm1_eq := h.1; have hm2_eq := h.2
      subst hm1_eq; subst hm2_eq
      -- hm1 : TypedC ... (.val (.com p q)) (.arrow t ps ē τ') ē
      -- TypedC.inv_com gives: t = .boolAt p, τ' = .boolAt q, q ∈ Θ
      obtain ⟨ps_c, ē_c, hpΘ, hqΘ, hτ⟩ :=
        TypedC.inv_com hm1
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨ht, _, _, ht'⟩ := hτ
      -- ht : t = .boolAt p; ht' : τ' = .boolAt q; goal is TypedC ... (.val (.const c q)) τ' ē
      subst ht'
      subst ht
      have hm1Pn := TypedC.pn_subset_pctx hWFF hWFD hm1
      have hWF := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm1 hΓ
      simp [pnTy] at hm1Pn
      exact TypedC.sub Θ Γ _ (.boolAt q) (.boolAt q) ∅ ē
        (TypedC.const Θ Γ c q hqΘ)
        (TySub.boolAt q hqΘ)
        ⟨hm1Pn.2.2, EffSet.empty_subset _, hWF.2⟩
    | commute ℱ 𝒜 m' _ =>
      cases ℱ with
      | appR V  =>
        obtain ⟨rfl⟩ := h
        -- .app (val V) (a.fill m') -> a.fill (.app (val V) m')
        cases 𝒜 with
        | letA t_a m2_a =>
          -- .app (val V) (letIn t_a m2_a m') -> letIn t_a m2_a (.app (val V) m')
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, _, hm_a, hm'⟩ := TypedC.inv_letIn hWFF hWFD hΓ hm2
          have hApp := TypedC.app Θ (t_a :: Γ) (shiftVal 0 1 V₁) m' t τ' ps ē₁ ē (TypedC.weaken_val 𝔽 𝔻 Θ Γ [t_a] V₁ (t.arrow ps ē₁ τ') ē hm1) hē₁ hm'
          exact TypedC.letIn Θ Γ t_a τ' m2_a (.app (shiftVal 0 1 V₁) m') ē hm_a hApp
        | selA p q l =>
          -- .app (val V) (selA p q l m') -> selA p q l (.app (val V) m')
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftVal_zero]
          obtain ⟨hp, hq, hm'⟩ := TypedC.inv_sel hm2
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq (TypedC.app Θ Γ V₁ m' t τ' ps ē₁ ē hm1 hē₁ hm')
      | _ => simp_all [Frame.fill]
    | _ => simp_all
  -- ── ite case ─────────────────────────────────────────────────────────────────
  -- Applicable rules: ifTrue (→ mt), ifFalse (→ me), commute (with .ite frame).
  | ite Θ Γ m mt me p τ ē hp hm hmt hme ihm ihmt ihme =>
    generalize h : CExp.ite p m mt me = M_gen
    intro M' a hRed
    cases hRed with
    | ifTrue p' mt' me' =>
      -- h : .ite p m mt me = .ite p' (.val (.const true p')) mt' me'
      -- → p = p', mt = mt', M' = mt
      simp only [CExp.ite.injEq] at h
      exact h.2.2.1 ▸ hmt
    | ifFalse p' mt' me' =>
      -- → p = p', me = me', M' = me
      simp only [CExp.ite.injEq] at h
      exact h.2.2.2 ▸ hme
    | commute ℱ 𝒜 m' _ =>
      cases ℱ with
      | ite p_f mt_f me_f =>
        -- .ite p_f (a.fill m') mt_f me_f -> a.fill (.ite p_f m' mt_f me_f)
        obtain ⟨rfl⟩ := h
        cases 𝒜 with
        | letA t_a m2_a =>
          -- .ite p (letIn t_a m2_a m') mt me -> letIn t_a m2_a (.ite p m' mt me)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, _, hm_a, hm'⟩ := TypedC.inv_letIn hWFF hWFD hΓ hm
          have hIte := TypedC.ite Θ (t_a :: Γ) m' (shiftCExp 0 1 mt) (shiftCExp 0 1 me) p τ ē hp hm'
            (TypedC.weaken 𝔽 𝔻 Θ Γ [t_a] mt τ ē hmt) (TypedC.weaken 𝔽 𝔻 Θ Γ [t_a] me τ ē hme)
          exact TypedC.letIn Θ Γ t_a τ m2_a (CExp.ite p m' (shiftCExp 0 1 mt) (shiftCExp 0 1 me)) ē hm_a hIte
        | selA p' q l =>
          -- .ite p (selA p' q l m') mt me -> selA p' q l (.ite p m' mt me)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftCExp_zero]
          obtain ⟨hp', hq, hm'⟩ := TypedC.inv_sel hm
          have hIte := TypedC.ite Θ Γ m' mt me p τ ē hp hm' hmt hme
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp' hq hIte
      | _ => simp_all [Frame.fill]
    | _ => simp_all
  -- ── letIn case ───────────────────────────────────────────────────────────────
  -- Applicable rules: letVal (substitution), commute (with .letL frame).
  | letIn Θ Γ τ₁ τ₂ M₁ M₂ ē hm1 hm2 ihm1 ihm2 =>
    generalize h : CExp.letIn τ₁ M₁ M₂ = M_gen
    intro M' a hRed
    cases hRed with
    | letVal ty V m_body =>
      -- h : .letIn τ₁ M₁ M₂ = .letIn ty (.val V) m_body
      -- → τ₁ = ty, M₁ = .val V, M₂ = m_body
      simp only [CExp.letIn.injEq] at h
      have ht_eq := h.1; have hm1_eq := h.2.1; have hm2_eq := h.2.2
      subst ht_eq; subst hm1_eq; subst hm2_eq
      exact TypedC.subst 𝔽 𝔻 hWFF hWFD Θ Θ Γ M₂ V τ₂ τ₁ ē hm2 (TypedC.val_effectFree 𝔽 𝔻 Θ Γ V τ₁ ē hm1)
    | commute ℱ 𝒜 m' _ =>
      cases ℱ with
      | letL _ m2_f =>
        -- .letIn τ₁ (a.fill m') M₂ -> a.fill (.letIn τ₁ m' M₂)
        obtain ⟨rfl⟩ := h
        cases 𝒜 with
        | letA t_a m2_a =>
          -- .letIn τ₁ (letIn t_a m2_a m') M₂ -> letIn t_a m2_a (.letIn τ₁ m' M₂)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, _, hm_a, hm'⟩ := TypedC.inv_letIn hWFF hWFD hΓ hm1
          have hLet := TypedC.letIn Θ (t_a :: Γ) τ₁ τ₂ m' (shiftCExp 1 1 M₂) ē
            hm' (TypedC.weaken_general 𝔽 𝔻 Θ Γ [t_a] [τ₁] M₂ τ₂ ē hm2)
          exact TypedC.letIn Θ Γ t_a τ₂ m2_a (.letIn τ₁ m' (shiftCExp 1 1 M₂)) ē hm_a hLet
        | selA p q l =>
          -- .letIn τ₁ (selA p q l m') M₂ -> selA p q l (.letIn τ₁ m' M₂)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftCExp_zero]
          obtain ⟨hp, hq, hm'⟩ := TypedC.inv_sel hm1
          have hLet := TypedC.letIn Θ Γ τ₁ τ₂ m' M₂ ē hm' hm2
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq hLet
      | _ => simp_all [Frame.fill]
    | _ => simp_all
  -- ── call case ────────────────────────────────────────────────────────────────
  -- Only ChoreoRed.def_ applies; commute is impossible (.call ∉ Frame.fill range).
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPs =>
    generalize h : CExp.call f ps = M_gen
    intro M' a hRed
    cases hRed with
    | def_ f' ps' qs' τ' ē' body' hDef' hLen' hNodup' =>
      -- Use hWFD and hDef, hDef' to show f = f', ps = ps', qs = qs', t = τ', ē = ē', body = body'.
      -- Then, hWFD also implies TypedC 𝔽 𝔻 ps.toFinset ... body t ē.
      -- Finish using TypedC.substPNames.

      -- Use call.injEq for f and ps; nodup names in 𝔻 for the rest.
      have h_inj := List.inj_on_of_nodup_map hWFD.1 hDef hDef'
      have hDefEq : f = f' := by simp only [CExp.call.injEq] at h; exact h.1
      have hPsEq : ps = ps' := by simp only [CExp.call.injEq] at h; exact h.2
      have hRecEq := h_inj (by simp [hDefEq])
      have hQsEq : qs = qs' := congr_arg CProcDef.params hRecEq
      have hTEq : t = τ' := congr_arg CProcDef.ty hRecEq
      have hEffSetEq : ē = ē' := congr_arg CProcDef.effs hRecEq
      have hBodyEq : body = body' := congr_arg CProcDef.body hRecEq
      subst hDefEq hPsEq hQsEq hTEq hEffSetEq hBodyEq

      have hProcSub := TypedC.substPNames 𝔽 𝔻 hWFF hWFD _ _ _ _ _ qs ps hLen hNodup (hWFD.2 _ hDef).2.1 (by simp) (hWFD.2 _ hDef).2.2.1
      simp at hProcSub
      have hImage : Finset.image (substPName qs ps) qs.toFinset = ps.toFinset := by
        have hQsNodup : qs.Nodup := (hWFD.2 _ hDef).2.1
        apply Finset.ext; intro x
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨A, ha, rfl⟩; exact procsub_in_p qs ps A ha hLen
        · intro hx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          have hi' : i < qs.length := by omega
          exact ⟨qs[i]'hi', List.getElem_mem hi', by
            simp only [substPName]
            have hIdx : List.findIdx (fun x => x == qs[i]) qs = i := by
              have h := hQsNodup.idxOf_getElem i hi'
              unfold List.idxOf at h; exact h
            rw [hIdx]; grind⟩
      have hExtended := TypedC.mono_pctx 𝔽 𝔻 _ Θ _ _ _ _ hProcSub (by rw [hImage]; exact hPs)
      exact TypedC.closed_any_ctx Γ hExtended
    | commute ℱ' 𝒜 m' _ => cases ℱ' <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── handle case ──────────────────────────────────────────────────────────────
  -- Applicable rules: handle (effect firing), return_ (return), commute (with .handle frame).
  | handle Θ Γ m H t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm hTT ihm ihEff ihRet =>
    obtain ⟨hIn, hTkPn⟩ := hScope
    generalize hSigPs : sig.params = qs at hLen hT1 hTk
    generalize hEq : CExp.handle m H = M_gen
    intro M' a hRed
    cases hRed with
    | handle sig' ℰ h_eff V hStep hSig' hSigName hNotBound =>
      simp only [CExp.handle.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨rfl, hk, hv'⟩ := TypedC.handle_continuation hWFF hWFD hΓ hSig hName hSigPs
        hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT hSig' hSigName hStep
      have hSubv : TypedC 𝔽 𝔻 Θ (H.contVarTy :: Γ) (substCExp 1 V H.effBody) t ē :=
        TypedC.subst_general 𝔽 𝔻 hWFF hWFD Θ Θ [H.contVarTy] Γ _ _ _ _ _ _
          (TypedC.mono_pctx 𝔽 𝔻 _ _ _ _ _ _ hEff hTkPn) hv'
      exact TypedC.subst 𝔽 𝔻 hWFF hWFD Θ Θ Γ _ _ t _ ē hSubv hk

    | return_ h_ret V =>
      -- hEq : .handle m h = .handle (.val V) h_ret → m = .val V, h = h_ret
      -- M' = substCExp 0 V h_ret.retBody
      -- hm  : TypedC 𝔽 𝔻 Θ Γ m        τ' (insert H.eff ē)
      -- hRet: TypedC 𝔽 𝔻 Θ (τ' :: Γ)  H.retBody t ē
      simp only [CExp.handle.injEq] at hEq
      have hm_eq : m = .val V := hEq.1
      subst hm_eq
      rw [← hEq.2]
      have h' := TypedC.subst 𝔽 𝔻 hWFF hWFD (pnTy H.contVarTy) _ Γ H.retBody V t H.retVarTy ē hRet (TypedC.val_effectFree 𝔽 𝔻 _ _ _ _ _ hm)
      exact TypedC.mono_pctx 𝔽 𝔻 _ _ _ _ _ _ h' hTkPn
    | retEarly h_e m_e hCond =>
      -- (return-early): the handler is inert, so it becomes a `let`
      simp only [CExp.handle.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hmPn := TypedC.pn_subset_pctx hWFF hWFD hm
      have hNeq : pnCExp Γ m ≠ H.eff.params.toFinset := by
        intro heq; exact hCond (heq ▸ Finset.Subset.refl _)
      have hErased := TypedC.effectErase_row hWFF hWFD hΓ hm ⟨hmPn.1, hNeq⟩
      have hEffPn : pnEffSet ē ⊆ H.eff.params.toFinset := by
        intro p hp
        apply hmPn.2.2
        rw [pnEffSet_mem_iff] at hp ⊢
        obtain ⟨e', he', hpe'⟩ := hp
        exact ⟨e', EffSet.mem_insert_of_mem he', hpe'⟩
      have hEraseSubē : eraseEffSet H.eff (insert H.eff ē) ⊆ ē := by
        intro x hx
        unfold eraseEffSet at hx
        rw [Finset.mem_filter, EffSet.mem_insert, ne_eq] at hx
        exact hx.1.resolve_left hx.2
      have hWFm := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm hΓ
      simp only [EffSetNodup, EffSet.mem_insert] at hWFm
      have hmRow : TypedC 𝔽 𝔻 H.eff.params.toFinset Γ m H.retVarTy ē :=
        TypedC.sub _ _ _ _ _ _ _ hErased (TySub.refl _ hmPn.2.1 hWFm.1)
          ⟨hEffPn, hEraseSubē, fun e he => hWFm.2 e (Or.inr he)⟩
      have hΘsub : H.eff.params.toFinset ⊆ Θ := Finset.Subset.trans hIn hTkPn
      exact TypedC.letIn Θ Γ H.retVarTy t m H.retBody ē
        (TypedC.mono_pctx 𝔽 𝔻 _ _ _ _ _ _ hmRow hΘsub)
        (TypedC.mono_pctx 𝔽 𝔻 _ _ _ _ _ _ hRet hTkPn)

    | commute ℱ 𝒜 m' hPnCommute =>
      cases ℱ with
      | handle h_f =>
        -- .handle (a.fill m') h_f -> a.fill (.handle m' h_f)
        obtain ⟨rfl⟩ := hEq
        cases 𝒜 with
        | letA t_a m2_a =>
          -- .handle (letIn t_a m2_a m') h -> letIn t_a m2_a (.handle m' h)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, _, hm_a, hm'⟩ := TypedC.inv_letIn hWFF hWFD hΓ hm
          have hSameEff : H.eff = (shiftCHandler 0 1 H).eff := by cases H with | mk eff => simp [shiftCHandler, CHandler.eff]
          have hSameEffVarTy : H.effVarTy = (shiftCHandler 0 1 H).effVarTy := by cases H with | mk eff => simp [shiftCHandler, CHandler.effVarTy]
          have hSameContVarTy : H.contVarTy = (shiftCHandler 0 1 H).contVarTy := by cases H with | mk eff => simp [shiftCHandler, CHandler.contVarTy]
          have hSameRetVarTy : H.retVarTy = (shiftCHandler 0 1 H).retVarTy := by cases H with | mk eff retBody => simp [shiftCHandler, CHandler.retVarTy]

          have hEff' : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.contVarTy :: H.effVarTy :: t_a :: Γ) (shiftCHandler 0 1 H).effBody t ē := by
            have hEffBody : (shiftCHandler 0 1 H).effBody = (shiftCExp 2 1 H.effBody) := by
              cases H with | mk eff effBody => simp [shiftCHandler, CHandler.effBody]
            rw [hEffBody]
            exact TypedC.weaken_general 𝔽 𝔻 (pnTy H.contVarTy) Γ [t_a] [H.contVarTy, H.effVarTy] H.effBody t ē hEff

          have hRet' : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.retVarTy :: t_a :: Γ) (shiftCHandler 0 1 H).retBody t ē := by
            have hRetBody : (shiftCHandler 0 1 H).retBody = (shiftCExp 1 1 H.retBody) := by
              cases H with | mk eff retBody => simp [shiftCHandler, CHandler.retBody]
            rw [hRetBody]
            exact TypedC.weaken_general 𝔽 𝔻 (pnTy H.contVarTy) Γ [t_a] [H.retVarTy] H.retBody t ē hRet

          simp only [AnsCtx.pn] at hPnCommute
          have hm_a' : TypedC 𝔽 𝔻 Θ Γ m2_a t_a ē := by
            have hM2aPn := TypedC.pn_subset_pctx hWFF hWFD hm_a
            have hM2aNeq : pnCExp Γ m2_a ≠ H.eff.params.toFinset := by
              intro heq
              exact hPnCommute ⟨H, rfl, fun x hx => Finset.mem_union_right _ (heq ▸ hx)⟩
            -- sharp erasure: only the row loses `H.eff`, the type is kept
            have hErased := TypedC.effectErase_row hWFF hWFD hΓ hm_a ⟨hM2aPn.1, hM2aNeq⟩
            have hEffPn : pnEffSet ē ⊆ H.eff.params.toFinset := by
              intro p hp
              apply hM2aPn.2.2
              rw [pnEffSet_mem_iff] at hp ⊢
              obtain ⟨e', he', hpe'⟩ := hp
              exact ⟨e', EffSet.mem_insert_of_mem he', hpe'⟩
            have hEraseSubē : eraseEffSet H.eff (insert H.eff ē) ⊆ ē := by
              intro x hx
              unfold eraseEffSet at hx
              rw [Finset.mem_filter, EffSet.mem_insert, ne_eq] at hx
              exact hx.1.resolve_left hx.2
            have hWFm_a := well_typed_tyEffNodup_effSetNodup hWFF hWFD hm_a hΓ
            simp [EffSetNodup] at hWFm_a
            have hM2aEffSet : TypedC 𝔽 𝔻 H.eff.params.toFinset Γ m2_a t_a ē :=
              TypedC.sub _ _ _ _ _ _ _ hErased (TySub.refl _ ht_a hWFm_a.1)
                ⟨hEffPn, hEraseSubē, hWFm_a.2.2⟩
            exact TypedC.mono_pctx 𝔽 𝔻 _ Θ _ _ _ _ hM2aEffSet (Finset.Subset.trans hIn hTkPn)

          have hTT' : TkTight (t_a :: Γ) (shiftCHandler 0 1 H) := by
            simpa using TkTight.shift (Γ := Γ) (Δ := [t_a]) (Γ' := []) 𝔽 𝔻 ∅ hTT
          rw [hSameEff] at hName hLen hNodup hT1 hTk hm'
          rw [hSameEffVarTy] at hT1 hEff'
          rw [hSameRetVarTy] at hRet' hm'
          rw [hSameContVarTy] at hTk hEff' hRet'
          have hHandle := TypedC.handle_qs Θ (t_a :: Γ) m' (shiftCHandler 0 1 H) t ē qs rs sig
            hSig hName hSigPs hLen hNodup hT1 hTk (by rw [←hSameEff, ←hSameContVarTy]; exact hIn) (by rw [←hSameContVarTy]; exact hTkPn) hEff' hRet' hm' hTT'
          exact TypedC.letIn (𝔽 := 𝔽) (𝔻 := 𝔻) Θ Γ t_a t m2_a (.handle m' (shiftCHandler 0 1 H)) ē hm_a' hHandle
        | selA p q l =>
          -- .handle (selA p q l m') h -> selA p q l (.handle m' h)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftCHandler_zero]
          obtain ⟨hp, hq, hm'⟩ := TypedC.inv_sel hm
          have hHandle := TypedC.handle_qs Θ Γ m' H t ē qs rs sig
            hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm' hTT
          exact TypedC.sel Θ Γ _ _ _ _ _ _ ((Finset.Subset.trans hIn hTkPn) hp) ((Finset.Subset.trans hIn hTkPn) hq) hHandle
      | _ => simp_all [Frame.fill]
    | _ => simp_all [WFTyCtx]

-- ChoreoStep.preservation (Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  𝔽 𝔻 ⊢ M --a--> M',
-- then Θ ; Γ ⊢ M' : τ | ē.
/-- Main Choreo-level subject reduction theorem: a `ChoreoStep` (a
`ChoreoRed` step taken under any steppable evaluation context, any label)
preserves the type and effect set. -/
theorem ChoreoStep.preservation
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    (M M' : CExp) (μ : Observable)
    (hM   : TypedC 𝔽 𝔻 Θ Γ M τ ē)
    (hStep : ChoreoStep 𝔽 𝔻 Γ M μ M') :
    TypedC 𝔽 𝔻 Θ Γ M' τ ē := by
    -- Proof: Case analysis on the observable μ.
    -- Case com p q:
    -- 1. In this case, M = ℰ[M1] and M' = ℰ[M2] for some ℰ, M1, M2
    --   where M1 -com p q-> M2 and ℰ is steppable at p and q.
    -- 2. Use TypedC.decompose_fill to get the context typing for ℰ and the typing for M1 w.r.t. the inner context.
    -- 3. Use ChoreoRed.preservation to get the typing for M2 w.r.t. the inner context.
    -- 4. Use TypedEC.fill_typed to get the typing for ℰ[M2].
    -- Other cases are similar, using the appropriate inversion and typing rules for each label.
  -- Each case: decompose with TypedC.decompose_fill, apply ChoreoRed.preservation to the
  -- inner redex (note: hRed is in Γ but ChoreoRed.preservation needs ℰ.boundVariables ++ Γ),
  -- then reassemble with TypedEC.fill_typed.
  cases μ with
  | com p q =>
    cases hStep with
    | com p q ℰ M1 M2 hRed hPStep hQStep =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
      have hWFTys : WFTyCtx (ℰ.boundVariables ++ Γ) := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := ChoreoRed.preservation 𝔽 𝔻 hWFF hWFD hWFTys M1 M2 (.com p q) hHole hRed
      exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx hM2
  | select p q l =>
    cases hStep with
    | sel p q l ℰ M1 M2 hRed =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
      have hWFTys : WFTyCtx (ℰ.boundVariables ++ Γ) := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := ChoreoRed.preservation 𝔽 𝔻 hWFF hWFD hWFTys M1 M2 (.select p q l) hHole hRed
      exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx hM2
  | tau =>
    cases hStep with
    | tau p ps ℰ M1 M2 hRed hP hPStep =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
      have hWFTys : WFTyCtx (ℰ.boundVariables ++ Γ) := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := ChoreoRed.preservation 𝔽 𝔻 hWFF hWFD hWFTys M1 M2 (.parts ps) hHole hRed
      exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx hM2
    | tau_norm ℰ M1 M2 hRed =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
      have hWFTys : WFTyCtx (ℰ.boundVariables ++ Γ) := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := ChoreoRed.preservation 𝔽 𝔻 hWFF hWFD hWFTys M1 M2 (.ε) hHole hRed
      exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx hM2

/-- Preservation for a notion of reduction under *any* evaluation context: typing
never needed the steppability premises of `ChoreoStep`. -/
theorem ChoreoRed.preservation_fill
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    (ℰ : EvalCtx) {M M' : CExp} {a : CAction}
    (hM : TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M) τ ē)
    (hRed : ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M a M') :
    TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M') τ ē := by
  obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
  have hWFTys : WFTyCtx (ℰ.boundVariables ++ Γ) := by
    intro t ht
    cases List.mem_append.mp ht with
    | inl hBound => exact hBv t hBound
    | inr hΓ' => exact hΓ _ hΓ'
  have hM2 := ChoreoRed.preservation 𝔽 𝔻 hWFF hWFD hWFTys M M' a hHole hRed
  exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx hM2

/-- Any typing of `M` (in a well-formed context `G`) also types `M'`: what a hole
replacement needs for its context to stay typed.  A reduction gives it
(`HoleTyped.ofRed`). -/
def HoleTyped (𝔽 : List CEffSig) (𝔻 : List CProcDef) (G : TyCtx) (M M' : CExp) : Prop :=
  (WFTyCtx G) → ∀ {Θ' : PCtx} {τ' : Ty} {ē' : EffSet},
    TypedC 𝔽 𝔻 Θ' G M τ' ē' → TypedC 𝔽 𝔻 Θ' G M' τ' ē'

theorem HoleTyped.ofRed (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {G : TyCtx} {M M' : CExp} {a : CAction} (hRed : ChoreoRed 𝔽 𝔻 G M a M') :
    HoleTyped 𝔽 𝔻 G M M' :=
  fun hG _ _ _ hT => ChoreoRed.preservation 𝔽 𝔻 hWFF hWFD hG M M' a hT hRed

/-- `ChoreoRed.preservation_fill` for any typed hole replacement. -/
theorem fill_holeTyped
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (hΓ : WFTyCtx Γ)
    (ℰ : EvalCtx) {M M' : CExp}
    (hM : TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M) τ ē)
    (hH : HoleTyped 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M M') :
    TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M') τ ē := by
  obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
  have hWFTys : WFTyCtx (ℰ.boundVariables ++ Γ) := by
    intro t ht
    cases List.mem_append.mp ht with
    | inl hBound => exact hBv t hBound
    | inr hΓ' => exact hΓ _ hΓ'
  exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx (hH hWFTys hHole)

end Choreff.Choreo
