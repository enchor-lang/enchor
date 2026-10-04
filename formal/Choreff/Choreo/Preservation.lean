import Choreff.Choreo.Progress
import Choreff.Choreo.Typing.EffectErase
import Choreff.Choreo.Typing.Substitution

/-!
# Preservation

Subject reduction: `ChoreoRed.preservation` (one `ChoreoRed` step) and `ChoreoStep.preservation` (any `ChoreoStep`).
-/

namespace Choreff.Choreo

-- A2: pnTyInner t ⊆ pnTy t.
theorem pnTy_inner_sub_pnTy (t : Ty) : pnTyInner t ⊆ pnTy t := by
  induction t with
  | baseat α p => simp [pnTyInner, pnTy]
  | arrow t1 ps ē t2 _ ih2 =>
    simp only [pnTyInner, pnTy]
    exact Finset.Subset.trans ih2
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)

-- C1: pnTyInner t ⊆ pnChoreo Γ M whenever Θ ; Γ ⊢ M : t | ē.
-- Key: pnTyInner strips arrow wrappers, so the abs case works even though
-- the ps/ē annotations of the arrow type need not appear in the body.
lemma pnTy_inner_sub_pnChoreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (t : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ M t ē) :
    pnTyInner t ⊆ pnChoreo Γ M := by
  -- pn-tight: a corollary of pnTy_sub_pnChoreo.
  exact (pnTy_inner_sub_pnTy t).trans (pnTy_sub_pnChoreo hWFF hWFD hM)

-- C2: If Θ ; Γ ⊢ M : baseat α p | ē then p ∈ pnChoreo Γ M.
lemma baseat_pname_in_pnChoreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (α : BaseTy) (p : PName) (ē : List Effect)
    (hM : TypedC F D Θ Γ M (.baseat α p) ē) :
    p ∈ pnChoreo Γ M := by
  have h := pnTy_inner_sub_pnChoreo F D hWFF hWFD Θ Γ M (.baseat α p) ē hM
  simp only [pnTyInner] at h
  exact Finset.singleton_subset_iff.mp h

-- ─── pnTyDom: mirror of pnTyInner for domain (contravariant) positions ─────
--
-- pnTyInner (above) tracks the covariant/final-result part of a type.
-- pnTyDom is its mirror image: it collects the pn of *every* domain along the
-- currying spine, i.e. every contravariant position. Together with
-- pnTy_inner_sub_pnChoreo this shows that the only part of pnTy T that can
-- "outrun" pnChoreo Γ M is the decorative `ps` annotation directly on T itself
-- (subtyping can freely widen that), not any domain or the innermost base type.

-- D1: pnTyDom t ⊆ pnTy t.
theorem pnTy_dom_sub_pnTy (t : Ty) : pnTyDom t ⊆ pnTy t := by
  induction t with
  | baseat α p => simp [pnTyDom]
  | arrow t1 ps ē t2 _ ih2 =>
    simp only [pnTyDom, pnTy]
    apply Finset.union_subset
    · exact Finset.Subset.trans
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
        Finset.subset_union_left
    · exact Finset.Subset.trans ih2
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)

-- D2: TySub is antitone on pnTyDom — widening a type (t <: t') can only shrink
-- the domain-positions pn, dually to how TySub_pnTy_inner keeps the covariant
-- inner type fixed and pn_subset_ty_sub grows the whole-type pn.

-- D3: pnTyDom t ⊆ pnChoreo Γ M whenever Θ ; Γ ⊢ M : t | ē.
-- Mirror of pnTy_inner_sub_pnChoreo, using antitonicity in the `sub` case
-- instead of the equality TySub_pnTy_inner.
lemma pnTy_dom_sub_pnChoreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (t : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ M t ē) :
    pnTyDom t ⊆ pnChoreo Γ M := by
  -- pn-tight: a corollary of pnTy_sub_pnChoreo.
  exact (pnTy_dom_sub_pnTy t).trans (pnTy_sub_pnChoreo hWFF hWFD hM)

-- Answer to: in a well-typed application (app M (val V)), can a process
-- mentioned by the argument V be absent from pnChoreo Γ M? No — every process
-- name in a value's pn is already accounted for by the function it is applied to.
lemma pnVal_arg_sub_pnChoreo_fun
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (V : Val) (t t' : Ty) (ps : List PName) (ē₁ ē : List Effect)
    (hM : TypedC F D Θ Γ M (.arrow t ps ē₁ t') ē)
    (hV : TypedC F D Θ Γ (.val V) t ē) :
    pnVal Γ V ⊆ pnChoreo Γ M := by
  have hV' := pn_subset_val F D hWFF hWFD Θ Γ V t ē hV
  have hDom : pnTy t ⊆ pnTyDom (.arrow t ps ē₁ t') := by
    simp only [pnTyDom]; exact Finset.subset_union_left
  have hM' := pnTy_dom_sub_pnChoreo F D hWFF hWFD Θ Γ M _ ē hM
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

-- D1: If M can be typed as both baseat α p and baseat β q under the same Γ, then p = q.

lemma evalCtx_fill_pnChoreo:
    pnChoreo Γ (EvalCtx.fill ctx M) = pnChoreo (ctx.boundVariables ++ Γ) M ∪ ctx.pn Γ := by
  induction ctx generalizing Γ with
  | nil => simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables]
  | frame f rest ih =>
    cases f with
    -- | appL M2 =>
    --   simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnChoreo, Frame.pn, ih, EvalCtx.pn]
    --   nth_rewrite 2 [Finset.union_comm]
    --   rfl
    | appR V =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnChoreo, Frame.pn, ih, EvalCtx.pn]
      rw [←Finset.union_assoc]
      nth_rewrite 2 [Finset.union_comm]
      rw [Finset.union_assoc]
    | ite p M1 M2 =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnChoreo, Frame.pn, ih, EvalCtx.pn]
      nth_rewrite 2 [Finset.union_comm]
      rw [Finset.union_assoc]
    | letL t M2 =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnChoreo, Frame.pn, ih, EvalCtx.pn]
      rw [←Finset.union_assoc]
      nth_rewrite 2 [Finset.union_comm]
      nth_rewrite 3 [Finset.union_comm]
      rw [Finset.union_assoc]
    | handle h =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnChoreo, Frame.pn, ih, EvalCtx.pn]
      nth_rewrite 2 [Finset.union_comm]
      rfl
  | ans a rest ih =>
    cases a with
    | letA t M1 =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, AnsCtx.fill, AnsCtx.binders, pnChoreo, AnsCtx.pn, ih, EvalCtx.pn]
      rw [←Finset.union_assoc]
      rw [←Finset.union_assoc]
      nth_rewrite 2 [Finset.union_comm]
      rw [Finset.union_assoc]
      rw [Finset.union_assoc]
    | selA p q l =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, AnsCtx.fill, AnsCtx.binders, pnChoreo, AnsCtx.pn, ih, EvalCtx.pn]

-- A value typed at a base type `α@p` is either a constant located at `p`,
-- or a variable (whose type in Γ is `α@p`).  Generalises `val_baseat_inv`
-- to an arbitrary term context and an arbitrary effect row.
lemma val_baseat
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (v : Val) (α : BaseTy) (p : PName) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val v) (.baseat α p) ē) :
    (∃ c, v = .const c p) ∨ (∃ i, v = .var i) := by
  generalize hmv : (.val v : Choreo) = mv at h
  generalize hτ  : (Ty.baseat α p)   = τ  at h
  induction h generalizing v α p with
  | const _ _ c p' _ =>
    simp only [Choreo.val.injEq] at hmv
    simp only [Ty.baseat.injEq] at hτ
    exact Or.inl ⟨c, hmv ▸ hτ.2 ▸ rfl⟩
  | var _ _ x _ _ _ =>
    simp only [Choreo.val.injEq] at hmv
    exact Or.inr ⟨x, hmv⟩
  | com _ _ _ _ _ _ _ | abs _ _ _ _ _ _ _ _ _ =>
    simp at hτ
  | raise _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv
  | sub _ _ _ _ _ _ _ hInner hTySub hEffSub ih =>
    subst hτ
    cases hTySub with
    | baseat => exact ih hmv rfl
  | sel _ _ _ _ _ _ _ _ _ _ _ _ | app _ _ _ _ _ _ _ _ _ _ _ _
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | letIn _ _ _ _ _ _ _ _ _ _ _ _
  | call _ _ _ _ _ _ _ _ _ _ _ _ | handle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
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
-- contravariant position is a domain, and `pnTy_dom_sub_pnChoreo` bounds
-- the domains by `pn(M) ⊊ eff.params`, so erasure is the identity there
-- (`typeEffectErase`) and the erased type is a *subtype* of the original.
-- One `TypedC.sub` then recovers `τ`.

-- `eraseEffTy eff τ ≤ τ` whenever erasure leaves every domain of `τ` alone.
lemma eraseEffTy_sub {Θ : PCtx} (eff : Effect) :
    ∀ (τ : Ty), pnTyDom τ ⊆ eff.params.toFinset → pnTyDom τ ≠ eff.params.toFinset →
      pnTy τ ⊆ Θ → TyEffNodup τ → TySub Θ (eraseEffTy eff τ) τ := by
  intro τ
  induction τ with
  | baseat α p =>
    intro _ _ hΘ _
    exact TySub.baseat α p (hΘ (by simp [pnTy]))
  | arrow t1 ps ē t2 _ ih2 =>
    intro hSub hNe hΘ hNd
    simp only [pnTyDom] at hSub hNe
    have hΘ' := hΘ
    simp only [pnTy, Finset.union_subset_iff] at hΘ'
    obtain ⟨⟨⟨hPs, hPn1⟩, hPn2⟩, hPnē⟩ := hΘ'
    obtain ⟨hNdē, hNd1, hNd2⟩ := hNd
    -- every subset of `pnTyDom (arrow …)` sits strictly inside `eff.params`
    have hStrict : ∀ S : Finset PName, S ⊆ pnTy t1 ∪ pnTyDom t2 →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset := fun S hS =>
      ⟨Finset.Subset.trans hS hSub,
       fun hEq => hNe (Finset.Subset.antisymm hSub (hEq ▸ hS))⟩
    have hId1 : eraseEffTy eff t1 = t1 :=
      typeEffectErase eff t1 (hStrict _ Finset.subset_union_left)
    have hdom2 := hStrict (pnTyDom t2) Finset.subset_union_right
    have hEq := pnTy_eraseEffTy_eq eff (Ty.arrow t1 ps ē t2)
    simp only [eraseEffTy] at hEq
    simp only [eraseEffTy]
    refine TySub.arrow _ _ _ _ _ _ _ _ ?_ (ih2 hdom2.1 hdom2.2 hPn2 hNd2) ?_ hΘ ?_ ?_
    · rw [hId1]; exact TySub.refl t1 hPn1 hNd1
    · exact le_of_eq hEq
    · exact ⟨hPnē, fun x hx => (List.mem_filter.mp hx).1, hNdē⟩
    · exact ge_of_eq hEq

-- The sharp version of `TypedC.effectErase_strong`: the type is unchanged.
lemma TypedC.effectErase_row
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (hM : TypedC F D Θ Γ M τ ē)
    (hPn : pnChoreo Γ M ⊆ eff.params.toFinset ∧ pnChoreo Γ M ≠ eff.params.toFinset) :
    TypedC F D Θ Γ M τ (eraseEffRow eff ē) := by
  have hErased := TypedC.effectErase_strong hWFF hWFD hΓ hM hPn
  have hdom : pnTyDom τ ⊆ pnChoreo Γ M :=
    pnTy_dom_sub_pnChoreo F D hWFF hWFD Θ Γ M τ ē hM
  have hdomSub : pnTyDom τ ⊆ eff.params.toFinset := Finset.Subset.trans hdom hPn.1
  have hdomNe : pnTyDom τ ≠ eff.params.toFinset := fun hEq =>
    hPn.2 (Finset.Subset.antisymm hPn.1 (hEq ▸ hdom))
  obtain ⟨-, hPnτ, hPnē⟩ := TypedC.pn_subset_pctx hWFF hWFD hM
  obtain ⟨hNdτ, hNdē⟩ := well_typed_tyEffNodup_effRowNodup hWFF hWFD hM hΓ
  exact TypedC.sub Θ Γ M _ τ _ _ hErased
    (eraseEffTy_sub eff τ hdomSub hdomNe hPnτ hNdτ)
    ⟨Finset.Subset.trans (pnEffRow_eraseEffRow_subset eff ē) hPnē,
     List.Subset.refl _, effRowNodup_eraseEffRow eff hNdē⟩

-- ChoreoRed.preservation (Small Step Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  F D ⊢ M ↦^lbl M',
-- then Θ ; Γ ⊢ M' : τ | ē.
-- Proof: By induction on the typing derivation hM, so that the sub case gets a usable IH.
/-- Preservation for a single unlabeled `ChoreoRed` step (no evaluation
context involved yet): typing is preserved across the step. -/
lemma ChoreoRed.preservation
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (M M' : Choreo) (lbl : CLabel)
    (hM  : TypedC F D Θ Γ M τ ē)
    (hRed : ChoreoRed F D Γ M lbl M') :
    TypedC F D Θ Γ M' τ ē := by
  revert M' lbl hRed
  induction hM with
  | sub Θ Γ m t t' ē1 ē2 hInner hTySub hEffSub ih =>
    -- KEY CASE: The IH on hInner gives
    --   ih : ∀ M' lbl, ChoreoRed D Γ m lbl M' → TypedC F D Θ Γ M' t ē1
    -- Apply it and wrap with TypedC.sub.
    intro M' lbl hRed
    exact TypedC.sub Θ Γ M' t t' ē1 ē2 (ih hΓ M' lbl hRed) hTySub hEffSub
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
  -- Values .val v cannot head-reduce: Frame.fill always produces app/ite/letIn/handle,
  -- never .val, so both direct constructors and commute are impossible.
  | com Θ Γ p q α hpΘ hqΘ =>
    generalize h : Choreo.val (Val.com p q) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | var Θ Γ x t hLookup hPn =>
    generalize h : Choreo.val (Val.var x) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | const Θ Γ c p hpΘ =>
    generalize h : Choreo.val (Val.const c p) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | abs Θ Γ t t' ps ē body hBody hPn hPnEq =>
    generalize h : Choreo.val (Val.lam t body) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    generalize h : Choreo.raise eff v = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── sel case ─────────────────────────────────────────────────────────────────
  -- Only ChoreoRed.select applies; commute is impossible since Frame.fill never
  -- produces .select. The reduction is .select p q l m → m; return hm.
  | sel Θ Γ p q l m τ ē hp hq hm ih =>
    generalize h : Choreo.select p q l m = M_gen
    intro M' lbl hRed
    cases hRed with
    | select p' q' l' m' =>
      -- h : .select p q l m = .select p' q' l' m', so m = m', return hm
      simp only [Choreo.select.injEq] at h
      exact h.2.2.2 ▸ hm
    | commute f a m' _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── app case ─────────────────────────────────────────────────────────────────
  -- Applicable ChoreoRed rules: app (β-reduction), com (communication), commute.
  -- commute with f = .appL or .appR is possible
  | app Θ Γ v1 m2 t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    generalize h : Choreo.app v1 m2 = M_gen
    intro M' lbl hRed
    cases hRed with
    | app ty body m' =>
      simp only [Choreo.app.injEq] at h
      have hm1_eq := h.1; have hm2_eq := h.2
      subst hm1_eq; subst hm2_eq
      -- hm1 : TypedC ... (.val (.lam ty body)) (.arrow t ps ē t') ē
      -- TypedC.inv_lam gives: TySub t ty, body typed under ty :: Γ at t' | ē
      obtain ⟨t_a, t'_a, ps_a, ē_a, hτ, hNdTy, hPn, hSub, hBody⟩ :=
        TypedC.inv_lam hm1
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
      -- Now: hSub : TySub t ty, hBody : TypedC ... (ty :: Γ) body t' ē
      -- subst hm2_eq substituted m' := m2, so use m2 here
      have hPn' : pnTy ty ⊆ Θ ∧ pnEffRow ē ⊆ Θ:= by
        have hPnChoreoM1 := (TypedC.pn_subset_pctx hWFF hWFD hm1).1
        have hPnEffM1 := (TypedC.pn_subset_pctx hWFF hWFD hm1).2.2
        simp [pnChoreo, pnVal] at hPnChoreoM1
        exact ⟨Finset.Subset.trans (Finset.subset_union_left) hPnChoreoM1, hPnEffM1⟩
      have hWFm2 := well_typed_tyEffNodup_effRowNodup hWFF hWFD hm2 hΓ
      have hm2' := TypedC.sub Θ Γ m2 t ty ē ē hm2 hSub ⟨hPn'.2, List.Subset.refl _, hWFm2.2⟩
      -- pn-tight: the body is typed at the function's latent row ē₁ ⊆ ē; widen it here.
      have hBodyΘ := TypedC.mono_pctx F D _ _ _ _ _ _ hBody hPn
      have hWFbody := well_typed_tyEffNodup_effRowNodup hWFF hWFD hBodyΘ
        (by intro x hx; simp at hx; rcases hx with rfl | hx; exact hNdTy; exact hΓ x hx)
      have hBody' := TypedC.sub _ _ _ t' t' ē₁ ē hBodyΘ
        (TySub.refl t' (TypedC.pn_subset_pctx hWFF hWFD hBodyΘ).2.1 hWFbody.1)
        ⟨hPn'.2, hē₁, hWFm2.2⟩
      exact TypedC.letIn Θ Γ ty t' m2 body ē hPn'.1 hm2' hBody'
    | com p q c =>
      -- h : .app m1 m2 = .app (.val (.com p q)) (.val (.const c p))
      -- Reduction: (.app (.val (.com p q)) (.val (.const c p))) → (.val (.const c q))
      simp only [Choreo.app.injEq] at h
      have hm1_eq := h.1; have hm2_eq := h.2
      subst hm1_eq; subst hm2_eq
      -- hm1 : TypedC ... (.val (.com p q)) (.arrow t ps ē t') ē
      -- TypedC.inv_com gives: t = .baseat α p, t' = .baseat α q, q ∈ Θ
      obtain ⟨α, ps_c, ē_c, hpΘ, hqΘ, hτ⟩ :=
        TypedC.inv_com hm1
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨ht, _, _, ht'⟩ := hτ
      -- ht : t = .baseat α p; ht' : t' = .baseat α q; goal is TypedC ... (.val (.const c q)) t' ē
      subst ht'
      subst ht
      have hm1Pn := TypedC.pn_subset_pctx hWFF hWFD hm1
      have hWF := well_typed_tyEffNodup_effRowNodup hWFF hWFD hm1 hΓ
      simp [pnTy] at hm1Pn
      have hα_eq : constTy c = α :=
        (val_const_basety F D Θ Γ c p α ē hm2).symm
      exact TypedC.sub Θ Γ _ (.baseat (constTy c) q) (.baseat α q) [] ē
        (TypedC.const Θ Γ c q hqΘ)
        (hα_eq ▸ TySub.baseat (constTy c) q hqΘ)
        ⟨hm1Pn.2.2, List.nil_subset _, hWF.2⟩
    | commute f a m' _ =>
      cases f with
      -- | appL _ =>
      --   -- .app (a.fill m') m2_f -> a.fill (.app m' m2_f)
      --   obtain ⟨rfl⟩ := h
      --   cases a with
      --   | letA t_a m2_a =>
      --     -- .app (letIn t_a m2_a m') m2 -> letIn t_a m2_a (.app m' m2)
      --     simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
      --     obtain ⟨ht_a, _, hm_a, hm'⟩ := TypedC.inv_letIn hWFF hWFD hΓ hm1
      --     have hApp := TypedC.app Θ (t_a :: Γ) m' (shiftChoreo 0 1 m2) t t' ps ē hm' (TypedC.weaken F D Θ Γ [t_a] m2 t ē hm2)
      --     exact TypedC.letIn Θ Γ t_a t' m2_a (.app m' (shiftChoreo 0 1 m2)) ē ht_a hm_a hApp
      --   | selA p q l =>
      --     -- .app (selA p q l m') m2 -> selA p q l (.app m' m2)
      --     simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftChoreo_zero]
      --     obtain ⟨hp, hq, hm'⟩ := TypedC.inv_sel hm1
      --     have hApp := TypedC.app Θ Γ m' m2 t t' ps ē hm' hm2
      --     exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq hApp
      | appR v  =>
        obtain ⟨rfl⟩ := h
        -- .app (val v) (a.fill m') -> a.fill (.app (val v) m')
        cases a with
        | letA t_a m2_a =>
          -- .app (val v) (letIn t_a m2_a m') -> letIn t_a m2_a (.app (val v) m')
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, _, hm_a, hm'⟩ := TypedC.inv_letIn hWFF hWFD hΓ hm2
          have hApp := TypedC.app Θ (t_a :: Γ) (shiftVal 0 1 v1) m' t t' ps ē₁ ē (TypedC.weaken_val F D Θ Γ [t_a] v1 (t.arrow ps ē₁ t') ē hm1) hē₁ hm'
          exact TypedC.letIn Θ Γ t_a t' m2_a (.app (shiftVal 0 1 v1) m') ē ht_a hm_a hApp
        | selA p q l =>
          -- .app (val v) (selA p q l m') -> selA p q l (.app (val v) m')
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftVal_zero]
          obtain ⟨hp, hq, hm'⟩ := TypedC.inv_sel hm2
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq (TypedC.app Θ Γ v1 m' t t' ps ē₁ ē hm1 hē₁ hm')
      | _ => simp_all [Frame.fill]
    | _ => simp_all
  -- ── ite case ─────────────────────────────────────────────────────────────────
  -- Applicable rules: ifTrue (→ mt), ifFalse (→ me), commute (with .ite frame).
  | ite Θ Γ m mt me p τ ē hp hm hmt hme ihm ihmt ihme =>
    generalize h : Choreo.ite p m mt me = M_gen
    intro M' lbl hRed
    cases hRed with
    | ifTrue p' mt' me' =>
      -- h : .ite p m mt me = .ite p' (.val (.const (.bool true) p')) mt' me'
      -- → p = p', mt = mt', M' = mt
      simp only [Choreo.ite.injEq] at h
      exact h.2.2.1 ▸ hmt
    | ifFalse p' mt' me' =>
      -- → p = p', me = me', M' = me
      simp only [Choreo.ite.injEq] at h
      exact h.2.2.2 ▸ hme
    | commute f a m' _ =>
      cases f with
      | ite p_f mt_f me_f =>
        -- .ite p_f (a.fill m') mt_f me_f -> a.fill (.ite p_f m' mt_f me_f)
        obtain ⟨rfl⟩ := h
        cases a with
        | letA t_a m2_a =>
          -- .ite p (letIn t_a m2_a m') mt me -> letIn t_a m2_a (.ite p m' mt me)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, _, hm_a, hm'⟩ := TypedC.inv_letIn hWFF hWFD hΓ hm
          have hIte := TypedC.ite Θ (t_a :: Γ) m' (shiftChoreo 0 1 mt) (shiftChoreo 0 1 me) p τ ē hp hm'
            (TypedC.weaken F D Θ Γ [t_a] mt τ ē hmt) (TypedC.weaken F D Θ Γ [t_a] me τ ē hme)
          exact TypedC.letIn Θ Γ t_a τ m2_a (Choreo.ite p m' (shiftChoreo 0 1 mt) (shiftChoreo 0 1 me)) ē ht_a hm_a hIte
        | selA p' q l =>
          -- .ite p (selA p' q l m') mt me -> selA p' q l (.ite p m' mt me)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftChoreo_zero]
          obtain ⟨hp', hq, hm'⟩ := TypedC.inv_sel hm
          have hIte := TypedC.ite Θ Γ m' mt me p τ ē hp hm' hmt hme
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp' hq hIte
      | _ => simp_all [Frame.fill]
    | _ => simp_all
  -- ── letIn case ───────────────────────────────────────────────────────────────
  -- Applicable rules: letVal (substitution), commute (with .letL frame).
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    generalize h : Choreo.letIn t1 m1 m2 = M_gen
    intro M' lbl hRed
    cases hRed with
    | letVal ty v m_body =>
      -- h : .letIn t1 m1 m2 = .letIn ty (.val v) m_body
      -- → t1 = ty, m1 = .val v, m2 = m_body
      simp only [Choreo.letIn.injEq] at h
      have ht_eq := h.1; have hm1_eq := h.2.1; have hm2_eq := h.2.2
      subst ht_eq; subst hm1_eq; subst hm2_eq
      exact TypedC.subst F D hWFF hWFD Θ Θ Γ m2 v t2 t1 ē hm2 (TypedC.val_effectFree F D Θ Γ v t1 ē hm1)
    | commute f a m' _ =>
      cases f with
      | letL _ m2_f =>
        -- .letIn t1 (a.fill m') m2 -> a.fill (.letIn t1 m' m2)
        obtain ⟨rfl⟩ := h
        cases a with
        | letA t_a m2_a =>
          -- .letIn t1 (letIn t_a m2_a m') m2 -> letIn t_a m2_a (.letIn t1 m' m2)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, _, hm_a, hm'⟩ := TypedC.inv_letIn hWFF hWFD hΓ hm1
          have hLet := TypedC.letIn Θ (t_a :: Γ) t1 t2 m' (shiftChoreo 1 1 m2) ē ht
            hm' (TypedC.weaken_general F D Θ Γ [t_a] [t1] m2 t2 ē hm2)
          exact TypedC.letIn Θ Γ t_a t2 m2_a (.letIn t1 m' (shiftChoreo 1 1 m2)) ē ht_a hm_a hLet
        | selA p q l =>
          -- .letIn t1 (selA p q l m') m2 -> selA p q l (.letIn t1 m' m2)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftChoreo_zero]
          obtain ⟨hp, hq, hm'⟩ := TypedC.inv_sel hm1
          have hLet := TypedC.letIn Θ Γ t1 t2 m' m2 ē ht hm' hm2
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq hLet
      | _ => simp_all [Frame.fill]
    | _ => simp_all
  -- ── call case ────────────────────────────────────────────────────────────────
  -- Only ChoreoRed.def_ applies; commute is impossible (.call ∉ Frame.fill range).
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPs =>
    generalize h : Choreo.call f ps = M_gen
    intro M' lbl hRed
    cases hRed with
    | def_ f' ps' qs' t' ē' body' hDef' hLen' hNodup' =>
      -- Use hWFD and hDef, hDef' to show f = f', ps = ps', qs = qs', t = t', ē = ē', body = body'.
      -- Then, hWFD also implies TypedC F D ps.toFinset ... body t ē.
      -- Finish using TypedC.substPNames.

      -- Use call.injEq for f and ps; nodup names in D for the rest.
      have h_inj := List.inj_on_of_nodup_map hWFD.1 hDef hDef'
      have hDefEq : f = f' := by simp only [Choreo.call.injEq] at h; exact h.1
      have hPsEq : ps = ps' := by simp only [Choreo.call.injEq] at h; exact h.2
      have hRecEq := h_inj (by simp [hDefEq])
      have hQsEq : qs = qs' := congr_arg CProcDef.params hRecEq
      have hTEq : t = t' := congr_arg CProcDef.ty hRecEq
      have hEffRowEq : ē = ē' := congr_arg CProcDef.effs hRecEq
      have hBodyEq : body = body' := congr_arg CProcDef.body hRecEq
      subst hDefEq hPsEq hQsEq hTEq hEffRowEq hBodyEq

      have hProcSub := TypedC.substPNames F D hWFF hWFD _ _ _ _ _ qs ps hLen hNodup (hWFD.2 _ hDef).2.1 (by simp) (hWFD.2 _ hDef).2.2.1
      simp at hProcSub
      have hImage : Finset.image (substPName qs ps) qs.toFinset = ps.toFinset := by
        have hQsNodup : qs.Nodup := (hWFD.2 _ hDef).2.1
        apply Finset.ext; intro x
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact procsub_in_p qs ps a ha hLen
        · intro hx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          have hi' : i < qs.length := by omega
          exact ⟨qs[i]'hi', List.getElem_mem hi', by
            simp only [substPName]
            have hIdx : List.findIdx (fun x => x == qs[i]) qs = i := by
              have h := hQsNodup.idxOf_getElem i hi'
              unfold List.idxOf at h; exact h
            rw [hIdx]; grind⟩
      have hExtended := TypedC.mono_pctx F D _ Θ _ _ _ _ hProcSub (by rw [hImage]; exact hPs)
      exact TypedC.closed_any_ctx Γ hExtended
    | commute f' a m' _ => cases f' <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── handle case ──────────────────────────────────────────────────────────────
  -- Applicable rules: handle (effect firing), return_ (return), commute (with .handle frame).
  | handle Θ Γ m h t ē qs rs sig
      hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihm ihEff ihRet =>
    generalize hEq : Choreo.handle m h = M_gen
    intro M' lbl hRed
    cases hRed with
    | handle sig' ctx h_eff v hStep hSig' hSigName hNotBound =>
      simp only [Choreo.handle.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨rfl, hk, hv'⟩ := TypedC.handle_continuation hWFF hWFD hΓ hSig hName hSigPs
        hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT hSig' hSigName hStep
      have hSubv : TypedC F D Θ (h.contVarTy :: Γ) (substChoreo 1 v h.effBody) t ē :=
        TypedC.subst_general F D hWFF hWFD Θ Θ [h.contVarTy] Γ _ _ _ _ _ _
          (TypedC.mono_pctx F D _ _ _ _ _ _ hEff hTkPn) hv'
      exact TypedC.subst F D hWFF hWFD Θ Θ Γ _ _ t _ ē hSubv hk

    | return_ h_ret v =>
      -- hEq : .handle m h = .handle (.val v) h_ret → m = .val v, h = h_ret
      -- M' = substChoreo 0 v h_ret.retBody
      -- hm  : TypedC F D Θ Γ m        t' (h.eff :: ē)
      -- hRet: TypedC F D Θ (t' :: Γ)  h.retBody t ē
      simp only [Choreo.handle.injEq] at hEq
      have hm_eq : m = .val v := hEq.1
      subst hm_eq
      -- Rewrite h_ret → h in goal so it aligns with hRet/hm which mention h
      rw [← hEq.2]
      -- Goal: TypedC F D Θ Γ (substChoreo 0 v h.retBody) t ē
      have h' := TypedC.subst F D hWFF hWFD (pnTy h.contVarTy) _ Γ h.retBody v t h.retVarTy ē hRet (TypedC.val_effectFree F D _ _ _ _ _ hm)
      exact TypedC.mono_pctx F D _ _ _ _ _ _ h' hTkPn
    | retEarly h_e m_e hCond =>
      -- (return-early): the handler is inert, so it becomes a `let`
      simp only [Choreo.handle.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hmPn := TypedC.pn_subset_pctx hWFF hWFD hm
      have hNeq : pnChoreo Γ m ≠ h.eff.params.toFinset := by
        intro heq; exact hCond (heq ▸ Finset.Subset.refl _)
      have hErased := TypedC.effectErase_row hWFF hWFD hΓ hm ⟨hmPn.1, hNeq⟩
      have hEffPn : pnEffRow ē ⊆ h.eff.params.toFinset := by
        intro p hp
        apply hmPn.2.2
        rw [pnEffRow_mem_iff] at hp ⊢
        obtain ⟨e', he', hpe'⟩ := hp
        exact ⟨e', List.mem_cons_of_mem _ he', hpe'⟩
      have hEraseSubē : eraseEffRow h.eff (h.eff :: ē) ⊆ ē := by
        intro x hx
        unfold eraseEffRow at hx
        rw [List.mem_filter, List.mem_cons, decide_eq_true_eq, ne_eq] at hx
        exact hx.1.resolve_left hx.2
      have hWFm := well_typed_tyEffNodup_effRowNodup hWFF hWFD hm hΓ
      simp only [EffRowNodup, List.mem_cons] at hWFm
      have hmRow : TypedC F D h.eff.params.toFinset Γ m h.retVarTy ē :=
        TypedC.sub _ _ _ _ _ _ _ hErased (TySub.refl _ hmPn.2.1 hWFm.1)
          ⟨hEffPn, hEraseSubē, fun e he => hWFm.2 e (Or.inr he)⟩
      have hΘsub : h.eff.params.toFinset ⊆ Θ := Finset.Subset.trans hIn hTkPn
      exact TypedC.letIn Θ Γ h.retVarTy t m h.retBody ē
        (Finset.Subset.trans hmPn.2.1 hΘsub)
        (TypedC.mono_pctx F D _ _ _ _ _ _ hmRow hΘsub)
        (TypedC.mono_pctx F D _ _ _ _ _ _ hRet hTkPn)

    | commute f a m' hPnCommute =>
      cases f with
      | handle h_f =>
        -- .handle (a.fill m') h_f -> a.fill (.handle m' h_f)
        obtain ⟨rfl⟩ := hEq
        cases a with
        | letA t_a m2_a =>
          -- .handle (letIn t_a m2_a m') h -> letIn t_a m2_a (.handle m' h)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          -- simp [pnChoreo] at hPn
          obtain ⟨ht_a, _, hm_a, hm'⟩ := TypedC.inv_letIn hWFF hWFD hΓ hm
          have hSameEff : h.eff = (shiftCHandler 0 1 h).eff := by cases h with | mk eff => simp [shiftCHandler, CHandler.eff]
          have hSameEffVarTy : h.effVarTy = (shiftCHandler 0 1 h).effVarTy := by cases h with | mk eff => simp [shiftCHandler, CHandler.effVarTy]
          have hSameContVarTy : h.contVarTy = (shiftCHandler 0 1 h).contVarTy := by cases h with | mk eff => simp [shiftCHandler, CHandler.contVarTy]
          have hSameRetVarTy : h.retVarTy = (shiftCHandler 0 1 h).retVarTy := by cases h with | mk eff retBody => simp [shiftCHandler, CHandler.retVarTy]

          have hEff' : TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: t_a :: Γ) (shiftCHandler 0 1 h).effBody t ē := by
            have hEffBody : (shiftCHandler 0 1 h).effBody = (shiftChoreo 2 1 h.effBody) := by
              cases h with | mk eff effBody => simp [shiftCHandler, CHandler.effBody]
            rw [hEffBody]
            exact TypedC.weaken_general F D (pnTy h.contVarTy) Γ [t_a] [h.contVarTy, h.effVarTy] h.effBody t ē hEff

          have hRet' : TypedC F D (pnTy h.contVarTy) (h.retVarTy :: t_a :: Γ) (shiftCHandler 0 1 h).retBody t ē := by
            have hRetBody : (shiftCHandler 0 1 h).retBody = (shiftChoreo 1 1 h.retBody) := by
              cases h with | mk eff retBody => simp [shiftCHandler, CHandler.retBody]
            rw [hRetBody]
            exact TypedC.weaken_general F D (pnTy h.contVarTy) Γ [t_a] [h.retVarTy] h.retBody t ē hRet

          simp only [AnsCtx.blk] at hPnCommute
          have hm_a' : TypedC F D Θ Γ m2_a t_a ē := by
            have hM2aPn := TypedC.pn_subset_pctx hWFF hWFD hm_a
            have hM2aNeq : pnChoreo Γ m2_a ≠ h.eff.params.toFinset := by
              intro heq; exact hPnCommute ⟨h, rfl, heq ▸ Finset.Subset.refl _⟩
            -- sharp erasure: only the row loses `h.eff`, the type is kept
            have hErased := TypedC.effectErase_row hWFF hWFD hΓ hm_a ⟨hM2aPn.1, hM2aNeq⟩
            have hEffPn : pnEffRow ē ⊆ h.eff.params.toFinset := by
              intro p hp
              apply hM2aPn.2.2
              rw [pnEffRow_mem_iff] at hp ⊢
              obtain ⟨e', he', hpe'⟩ := hp
              exact ⟨e', List.mem_cons_of_mem _ he', hpe'⟩
            have hEraseSubē : eraseEffRow h.eff (h.eff :: ē) ⊆ ē := by
              intro x hx
              unfold eraseEffRow at hx
              rw [List.mem_filter, List.mem_cons, decide_eq_true_eq, ne_eq] at hx
              exact hx.1.resolve_left hx.2
            have hWFm_a := well_typed_tyEffNodup_effRowNodup hWFF hWFD hm_a hΓ
            simp [EffRowNodup] at hWFm_a
            have hM2aEffRow : TypedC F D h.eff.params.toFinset Γ m2_a t_a ē :=
              TypedC.sub _ _ _ _ _ _ _ hErased (TySub.refl _ ht_a hWFm_a.1)
                ⟨hEffPn, hEraseSubē, hWFm_a.2.2⟩
            exact TypedC.mono_pctx F D _ Θ _ _ _ _ hM2aEffRow (Finset.Subset.trans hIn hTkPn)

          have hTT' : TkTight (t_a :: Γ) (shiftCHandler 0 1 h) := by
            simpa using TkTight.shift (Γ := Γ) (Δ := [t_a]) (Γ' := []) F D ∅ hTT
          rw [hSameEff] at hName hLen hNodup hT1 hTk hm'
          rw [hSameEffVarTy] at hT1 hEff'
          rw [hSameRetVarTy] at hRet' hm'
          rw [hSameContVarTy] at hTk hEff' hRet'
          have hHandle := TypedC.handle Θ (t_a :: Γ) m' (shiftCHandler 0 1 h) t ē qs rs sig
            hSig hName hSigPs hLen hNodup hT1 hTk (by rw [←hSameEff, ←hSameContVarTy]; exact hIn) (by rw [←hSameContVarTy]; exact hTkPn) hEff' hRet' hm' hTT'
            -- (TypedC.weaken_general F D Θ Γ [t'] t_a m2 t1 (h.eff :: ē) hm_a)
          exact TypedC.letIn (F := F) (D := D) Θ Γ t_a t m2_a (.handle m' (shiftCHandler 0 1 h)) ē (Finset.Subset.trans ht_a (Finset.Subset.trans hIn hTkPn)) hm_a' hHandle
        | selA p q l =>
          -- .handle (selA p q l m') h -> selA p q l (.handle m' h)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftCHandler_zero]
          -- simp [pnChoreo] at hPn
          obtain ⟨hp, hq, hm'⟩ := TypedC.inv_sel hm
          have hHandle := TypedC.handle Θ Γ m' h t ē qs rs sig
            hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm' hTT
          exact TypedC.sel Θ Γ _ _ _ _ _ _ ((Finset.Subset.trans hIn hTkPn) hp) ((Finset.Subset.trans hIn hTkPn) hq) hHandle
      | _ => simp_all [Frame.fill]
    | _ => simp_all

-- ChoreoStep.preservation (Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  F D ⊢ M --lbl--> M',
-- then Θ ; Γ ⊢ M' : τ | ē.
/-- Main Choreo-level subject reduction theorem: a `ChoreoStep` (a
`ChoreoRed` step taken under any steppable evaluation context, any label)
preserves the type and effect row. -/
theorem ChoreoStep.preservation
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (M M' : Choreo) (lbl : EvalLabel)
    (hM   : TypedC F D Θ Γ M τ ē)
    (hStep : ChoreoStep F D Γ M lbl M') :
    TypedC F D Θ Γ M' τ ē := by
    -- Proof: Case analysis on the label lbl.
    -- Case com p q:
    -- 1. In this case, M = ctx[M1] and M' = ctx[M2] for some ctx, M1, M2
    --   where M1 -com p q-> M2 and ctx is steppable at p and q.
    -- 2. Use TypedC.decompose_fill to get the context typing for ctx and the typing for M1 w.r.t. the inner context.
    -- 3. Use ChoreoRed.preservation to get the typing for M2 w.r.t. the inner context.
    -- 4. Use TypedEC.fill_typed to get the typing for ctx[M2].
    -- Other cases are similar, using the appropriate inversion and typing rules for each label.
  -- Each case: decompose with TypedC.decompose_fill, apply ChoreoRed.preservation to the
  -- inner redex (note: hRed is in Γ but ChoreoRed.preservation needs ctx.boundVariables ++ Γ),
  -- then reassemble with TypedEC.fill_typed.
  cases lbl with
  | com p q =>
    cases hStep with
    | com p q ctx M1 M2 hRed hPStep hQStep =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
      have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := ChoreoRed.preservation F D hWFF hWFD hWFTys M1 M2 (.com p q) hHole hRed
      exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx hM2
  | sel p q l =>
    cases hStep with
    | sel p q l ctx M1 M2 hRed =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
      have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := ChoreoRed.preservation F D hWFF hWFD hWFTys M1 M2 (.sel p q l) hHole hRed
      exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx hM2
  | tau =>
    cases hStep with
    | tau p ps ctx M1 M2 hRed hP hPStep =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
      have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := ChoreoRed.preservation F D hWFF hWFD hWFTys M1 M2 (.parts ps) hHole hRed
      exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx hM2
    | tau_norm p ctx M1 M2 hRed =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
      have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := ChoreoRed.preservation F D hWFF hWFD hWFTys M1 M2 (.norm) hHole hRed
      exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx hM2

/-- Preservation for a notion of reduction under *any* evaluation context: typing
never needed the steppability premises of `ChoreoStep`. -/
theorem ChoreoRed.preservation_fill
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (ctx : EvalCtx) {m m' : Choreo} {lbl : CLabel}
    (hM : TypedC F D Θ Γ (ctx.fill m) τ ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ Γ) m lbl m') :
    TypedC F D Θ Γ (ctx.fill m') τ ē := by
  obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
  have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
    intro t ht
    cases List.mem_append.mp ht with
    | inl hBound => exact hBv t hBound
    | inr hΓ' => exact hΓ _ hΓ'
  have hM2 := ChoreoRed.preservation F D hWFF hWFD hWFTys m m' lbl hHole hRed
  exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx hM2

/-- Any typing of `m` (in a well-formed context `G`) also types `m'`: what a hole
replacement needs for its context to stay typed.  A reduction gives it
(`HoleTyped.ofRed`); so does a re-annotation of a `let` (branch `global-tight`). -/
def HoleTyped (F : List CEffSig) (D : List CProcDef) (G : TyCtx) (m m' : Choreo) : Prop :=
  (∀ t ∈ G, TyEffNodup t) → ∀ {Θ' : PCtx} {τ' : Ty} {ē' : List Effect},
    TypedC F D Θ' G m τ' ē' → TypedC F D Θ' G m' τ' ē'

theorem HoleTyped.ofRed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {G : TyCtx} {m m' : Choreo} {lbl : CLabel} (hRed : ChoreoRed F D G m lbl m') :
    HoleTyped F D G m m' :=
  fun hG _ _ _ hT => ChoreoRed.preservation F D hWFF hWFD hG m m' lbl hT hRed

/-- `ChoreoRed.preservation_fill` for any typed hole replacement. -/
theorem fill_holeTyped
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (ctx : EvalCtx) {m m' : Choreo}
    (hM : TypedC F D Θ Γ (ctx.fill m) τ ē)
    (hH : HoleTyped F D (ctx.boundVariables ++ Γ) m m') :
    TypedC F D Θ Γ (ctx.fill m') τ ē := by
  obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := TypedC.decompose_fill hWFF hWFD hΓ hM
  have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
    intro t ht
    cases List.mem_append.mp ht with
    | inl hBound => exact hBv t hBound
    | inr hΓ' => exact hΓ _ hΓ'
  exact TypedEC.fill_typed hWFF hWFD hWFTys hCtx (hH hWFTys hHole)

-- ─── Progress ────────────────────────────────────────────────────────────────

-- ─── The proposed `return` normalizing step preserves typing ────────────────
--
--   handle M with H  ↦  let x : H.retVarTy = M in H.retBody      (`.norm`)
--     when  ¬(H.eff.params ⊆ pn(M))
--
-- The side condition is `commute`'s, stated against `pn(M)` alone (no type
-- annotation): `THandle` types the body at `Θ = H.eff.params`, so it says
-- `pn(M) ⊊ H.eff.params`, which is exactly `TypedC.effectErase_row`'s hypothesis.
-- Dropping the handler is therefore sound: `M` cannot raise the handled effect,
-- so it can be re-typed without it.

-- ─── Changing one context entry's type ───────────────────────────────────────

end Choreff.Choreo
