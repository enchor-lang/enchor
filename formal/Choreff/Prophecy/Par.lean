import Choreff.Prophecy.ProjSubst

-- PROTOTYPE (see ../CLAUDE.md, "Proof Status"): parallel prophecy reduction.
--
-- Purpose: the network-level completeness theorem (thm:prophecy-completeness)
-- pushes a `⇝*` chain through a sequence of real steps.  That induction is not
-- well-founded on (chain length, sequence length): absorbing one `⇝` step into a
-- real `τ` step lengthens the sequence, while pushing one through lengthens the
-- chain.  Crary's proof of call-by-value standardization (CMU-CS-09-137, after
-- Takahashi) fixes exactly this by bifurcating a parallel-reduction sequence as
-- `↦* · int⇛*`; the point is that pushing ONE parallel step past a real step
-- yields ONE parallel step, so the induction on chain length closes.
--
-- Design note.  Crary's `⇛` has a parallel version of every notion of
-- reduction.  Here that would mean re-stating `commute` (whose side condition is
-- typed), `prune`, `bottom` and `botLam` with parallel-reducing subterms — and
-- for `commute` also a parallel reduction on `Frame`s.  Instead `ParRed` has ONE
-- contraction constructor, `step`: a top-level `ProphecyRed` followed by a
-- parallel step.  Every rule is then reused as-is, and the pairs Crary's rules
-- generate are still related (e.g. `(λx.M) v ⇛ M'[v']` holds via `step` on the
-- β-redex plus `ParRed.subst`).
--
-- `ParRed` is typed, for the same reason `ProphecyRed` is: `commute`'s side
-- condition needs the ambient row, and under a `lam`/`fix` that row is not
-- syntactic.  So the congruence constructors mirror `TypedN`'s rules.

namespace Choreff

open Network (Proc Ty TyCtx PCtx TypedN pnProc EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx TypedDegenerateCtx
  ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy

variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

inductive ParRed (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx) :
    Network.TyCtx → Ty → List Effect → Proc → Proc → Prop where

  -- ── congruences (one per `TypedN` rule) ───────────────────────────────────

  | bot (Γ : Network.TyCtx) :
      ParRed FSig D Θ Γ .bot [] (.val .bot) (.val .bot)

  | var (Γ : Network.TyCtx) (x : Nat) (τ : Ty) :
      Γ[x]? = some τ → Network.pnTy τ ⊆ Θ →
      ParRed FSig D Θ Γ τ [] (.val (.var x)) (.val (.var x))

  | const (Γ : Network.TyCtx) (c : Const) :
      ParRed FSig D Θ Γ (.base (Network.constTy c)) [] (.val (.const c)) (.val (.const c))

  | send (Γ : Network.TyCtx) (p : PName) (τ : Ty) :
      p ∈ Θ → Network.pnTy τ ⊆ Θ →
      ParRed FSig D Θ Γ (.arrow τ [] .bot) [] (.val (.send p)) (.val (.send p))

  | recv (Γ : Network.TyCtx) (p : PName) (τ : Ty) :
      p ∈ Θ → Network.pnTy τ ⊆ Θ →
      ParRed FSig D Θ Γ (.arrow .bot [] τ) [] (.val (.recv p)) (.val (.recv p))

  | abs (Γ : Network.TyCtx) (τ τ' : Ty) (ē : List Effect) (body body' : Proc) :
      ParRed FSig D Θ (τ :: Γ) τ' ē body body' →
      Network.pnTy (.arrow τ ē τ') ⊆ Θ →
      ParRed FSig D Θ Γ (.arrow τ ē τ') [] (.val (.lam τ body)) (.val (.lam τ body'))

  | app (Γ : Network.TyCtx) (P1 P1' P2 P2' : Proc) (τ τ' : Ty) (ē : List Effect) :
      ParRed FSig D Θ Γ (.arrow τ ē τ') ē P1 P1' →
      ParRed FSig D Θ Γ τ ē P2 P2' →
      ParRed FSig D Θ Γ τ' ē (.app P1 P2) (.app P1' P2')

  | ite (Γ : Network.TyCtx) (P P' P1 P1' P2 P2' : Proc) (τ : Ty) (ē : List Effect) :
      ParRed FSig D Θ Γ (.base "Bool") ē P P' →
      ParRed FSig D Θ Γ τ ē P1 P1' →
      ParRed FSig D Θ Γ τ ē P2 P2' →
      ParRed FSig D Θ Γ τ ē (.ite P P1 P2) (.ite P' P1' P2')

  | choose (Γ : Network.TyCtx) (p : PName) (l : BrLabel) (P P' : Proc)
           (τ : Ty) (ē : List Effect) :
      p ∈ Θ →
      ParRed FSig D Θ Γ τ ē P P' →
      ParRed FSig D Θ Γ τ ē (.select p l P) (.select p l P')

  | offer (Γ : Network.TyCtx) (p : PName) (brs brs' : List (BrLabel × Proc))
          (τ : Ty) (ē : List Effect) :
      -- Pointwise, by index: `List.Forall₂` is a nested inductive and cannot be
      -- used with a local relation here.
      p ∈ Θ → brs ≠ [] →
      (∀ i : Nat, (brs[i]?).map Prod.fst = (brs'[i]?).map Prod.fst) →
      (∀ (i : Nat) (l : BrLabel) (P P' : Proc),
        brs[i]? = some (l, P) → brs'[i]? = some (l, P') → ParRed FSig D Θ Γ τ ē P P') →
      ParRed FSig D Θ Γ τ ē (.offer p brs) (.offer p brs')

  | fix (Γ : Network.TyCtx) (τ τ' : Ty) (ē : List Effect) (body body' : Proc) :
      ParRed FSig D Θ (τ :: .arrow τ ē τ' :: Γ) τ' ē body body' →
      Network.pnTy (.arrow τ ē τ') ⊆ Θ →
      ParRed FSig D Θ Γ (.arrow τ ē τ') []
        (.val (.fix (.arrow τ ē τ') τ body)) (.val (.fix (.arrow τ ē τ') τ body'))

  | call (Γ : Network.TyCtx) (f : ProcName) (ps qs : List PName) (τ : Ty)
         (ē : List Effect) (body : Proc) :
      ⟨f, qs, τ, ē, body⟩ ∈ D →
      ps.length = qs.length →
      ps.Nodup →
      (∀ p, p ∈ ps → p ∈ Θ) →
      ParRed FSig D Θ Γ (Network.substPNamesTy qs ps τ) (Network.substPNamesEffRow qs ps ē)
        (.call f ps) (.call f ps)

  | handle (Γ : Network.TyCtx) (qs : List PName) (P P' : Proc)
           (eff : Effect) (tx tk tr : Ty) (eb eb' rb rb' : Proc)
           (τ : Ty) (ē : List Effect) (sig : Network.EffSig) :
      sig ∈ FSig →
      sig.name = eff.name →
      sig.params = qs →
      eff.params.length = qs.length →
      eff.params.Nodup →
      tx = Network.substPNamesTy qs eff.params sig.argType →
      tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ē τ →
      eff.params.toFinset ⊆ Θ →
      ParRed FSig D Θ (tk :: tx :: Γ) τ ē eb eb' →
      ParRed FSig D Θ (tr :: Γ) τ ē rb rb' →
      ParRed FSig D Θ Γ tr (eff :: ē) P P' →
      ParRed FSig D Θ Γ τ ē
        (.handle P (.mk eff tx tk eb tr rb)) (.handle P' (.mk eff tx tk eb' tr rb'))

  | raise (Γ : Network.TyCtx) (sig : Network.EffSig) (eff : Effect) (P P' : Proc) :
      sig ∈ FSig →
      sig.name = eff.name →
      sig.params.length = eff.params.length →
      eff.params.Nodup →
      eff.params.toFinset ⊆ Θ →
      ParRed FSig D Θ Γ (Network.substPNamesTy sig.params eff.params sig.argType) [] P P' →
      ParRed FSig D Θ Γ (Network.substPNamesTy sig.params eff.params sig.retType) [eff]
        (.raise eff P) (.raise eff P')

  | sub (Γ : Network.TyCtx) (P P' : Proc) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect) :
      ParRed FSig D Θ Γ τ₁ ē₁ P P' →
      Network.TySub Θ τ₁ τ₂ →
      Network.EffRow.sub Θ ē₁ ē₂ →
      ParRed FSig D Θ Γ τ₂ ē₂ P P'

  -- ── contraction: one top-level notion of reduction, then a parallel step ──
  --
  -- This single constructor stands in for Crary's parallel versions of every
  -- reduction rule.  `hP` keeps the relation typed at the redex, which is what
  -- `commute`'s side condition is stated against.

  | step (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) (P P₁ P' : Proc) :
      Network.TypedN FSig D Θ Γ P τ ē →
      ProphecyRed FSig D Θ Γ ē P P₁ →
      ParRed FSig D Θ Γ τ ē P₁ P' →
      ParRed FSig D Θ Γ τ ē P P'

-- ─── Sanity: `ParRed` is reflexive on typed terms, and lands inside `⇝*` ─────

theorem ParRed.refl {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P : Proc}
    (h : Network.TypedN FSig D Θ Γ P τ ē) : ParRed FSig D Θ Γ τ ē P P := by
  induction h with
  | bot Γ => exact .bot Γ
  | var Γ x τ hx hPn => exact .var Γ x τ hx hPn
  | const Γ c => exact .const Γ c
  | send Γ p τ hp hPn => exact .send Γ p τ hp hPn
  | recv Γ p τ hp hPn => exact .recv Γ p τ hp hPn
  | abs Γ τ τ' ē body _ hPn ih => exact .abs Γ τ τ' ē body body ih hPn
  | app Γ P1 P2 τ τ' ē _ _ ih1 ih2 => exact .app Γ P1 P1 P2 P2 τ τ' ē ih1 ih2
  | ite Γ P P1 P2 τ ē _ _ _ ih ih1 ih2 => exact .ite Γ P P P1 P1 P2 P2 τ ē ih ih1 ih2
  | choose Γ p l P τ ē hp _ ih => exact .choose Γ p l P P τ ē hp ih
  | offer Γ p brs τ ē hp hNe hBrs ih =>
      refine .offer Γ p brs brs τ ē hp hNe (fun _ => rfl) ?_
      intro i l P P' hP hP'
      rw [hP] at hP'
      cases hP'
      exact ih l P (List.mem_of_getElem? hP)
  | fix Γ τ τ' ē body _ hPn ih => exact .fix Γ τ τ' ē body body ih hPn
  | call Γ f ps qs τ ē body hD hLen hNodup hΘ => exact .call Γ f ps qs τ ē body hD hLen hNodup hΘ
  | handle Γ qs P h τ ē sig hSig hName hPs hLen hNodup hTx hTk hΘ _ _ _ ihEff ihRet ihP =>
      cases h with
      | mk eff tx tk eb tr rb =>
          exact .handle Γ qs P P eff tx tk tr eb eb rb rb τ ē sig hSig hName hPs hLen hNodup
            hTx hTk hΘ ihEff ihRet ihP
  | raise Γ sig eff P hSig hName hLen hNodup hPs _ ih =>
      exact .raise Γ sig eff P P hSig hName hLen hNodup hPs ih
  | sub Γ P τ₁ τ₂ ē₁ ē₂ _ hT hE ih => exact .sub Γ P P τ₁ τ₂ ē₁ ē₂ ih hT hE

theorem ParRed.toStar (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē P P') :
    ProphecyProcRedStar FSig D Θ Γ τ ē P P' := by
  sorry

-- ─── Lemma 1 of Crary: `⇛` is closed under substitution ─────────────────────
--
-- This is the one the `commute` side condition has to survive: the substituted
-- instance's side condition is about the SOURCE argument `Q[v]`, which is what
-- `prophecyRed_subst` already delivers.

-- Weakening.  Mechanical mirror of `prophecyProcRed_shift`; only the `var` case
-- of `subst` needs it, to lift `v` from `Γ` to `Γ₁ ++ Γ`.
theorem ParRed.shift (hWFD : WFProcDefs FSig D)
    {Γ₁ Δ Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRed FSig D Θ (Γ₁ ++ Γ) τ ē P P') :
    ParRed FSig D Θ (Γ₁ ++ Δ ++ Γ) τ ē
      (Network.shiftProc Γ₁.length Δ.length P) (Network.shiftProc Γ₁.length Δ.length P') := by
  sorry

theorem ParRed.subst (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : Network.TyCtx} {v v' : Network.Val} {τ₂ : Ty}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ [])
    (hvv : ParRed FSig D Θ Γ τ₂ [] (.val v) (.val v'))
    {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRed FSig D Θ (Γ₁ ++ τ₂ :: Γ) τ ē P P') :
    ParRed FSig D Θ (Γ₁ ++ Γ) τ ē
      (Network.substProc Γ₁.length v P) (Network.substProc Γ₁.length v' P') := by
  generalize hΓ : Γ₁ ++ τ₂ :: Γ = Γ' at h
  induction h generalizing Γ₁ with
  | bot Γ' => simp only [Network.substProc, Network.substVal]; exact .bot _
  | const Γ' c => simp only [Network.substProc, Network.substVal]; exact .const _ c
  | send Γ' p τ hp hPn => simp only [Network.substProc, Network.substVal]; exact .send _ p τ hp hPn
  | recv Γ' p τ hp hPn => simp only [Network.substProc, Network.substVal]; exact .recv _ p τ hp hPn
  | call Γ' f ps qs τ ē body hD hLen hNodup hΘ =>
      simp only [Network.substProc]; exact .call _ f ps qs τ ē body hD hLen hNodup hΘ
  | var Γ' x t hx hPn =>
      subst hΓ
      simp only [Network.substProc, Network.substVal]
      by_cases hxi : x = Γ₁.length
      · -- the substituted slot: `t = τ₂`, and `v ⇛ v'` lifted to `Γ₁ ++ Γ`
        subst hxi
        have ht : t = τ₂ := by simpa using hx.symm
        subst ht
        simp only [beq_self_eq_true, if_true]
        have := ParRed.shift (Γ₁ := []) (Δ := Γ₁) (Γ := Γ) hWFD (by simpa using hvv)
        simpa [Network.shiftProc] using this
      · -- an untouched variable: the same `var` rule at the shortened context
        have hbeq : (x == Γ₁.length) = false := by simpa using hxi
        rw [hbeq]
        by_cases hlt : x < Γ₁.length
        · simp only [hlt, if_true]
          refine .var _ x t ?_ hPn
          rw [List.getElem?_append_left hlt] at hx
          exact (List.getElem?_append_left hlt).trans hx
        · simp only [hlt, if_false]
          refine .var _ (x - 1) t ?_ hPn
          have hgt : Γ₁.length < x := by omega
          rw [List.getElem?_append_right (by omega)] at hx
          rw [List.getElem?_append_right (by omega)]
          have : x - Γ₁.length = (x - 1 - Γ₁.length) + 1 := by omega
          rw [this] at hx
          simpa using hx
  | abs Γ' t τ' ē body body' _ hPn ih =>
      subst hΓ
      simp only [Network.substProc, Network.substVal]
      exact .abs _ t τ' ē _ _ (by simpa using ih (Γ₁ := t :: Γ₁) rfl) hPn
  | app Γ' P1 P1' P2 P2' t τ' ē _ _ ih1 ih2 =>
      simp only [Network.substProc]
      exact .app _ _ _ _ _ t τ' ē (ih1 hΓ) (ih2 hΓ)
  | ite Γ' P P' P1 P1' P2 P2' t ē _ _ _ ih ih1 ih2 =>
      simp only [Network.substProc]
      exact .ite _ _ _ _ _ _ _ t ē (ih hΓ) (ih1 hΓ) (ih2 hΓ)
  | choose Γ' p l P P' t ē hp _ ih =>
      simp only [Network.substProc]
      exact .choose _ p l _ _ t ē hp (ih hΓ)
  | fix Γ' t τ' ē body body' _ hPn ih =>
      subst hΓ
      simp only [Network.substProc, Network.substVal]
      exact .fix _ t τ' ē _ _
        (by simpa using ih (Γ₁ := t :: .arrow t ē τ' :: Γ₁) rfl) hPn
  | handle Γ' qs P P' eff tx tk tr eb eb' rb rb' t ē sig
      hSig hName hPs hLen hNodup hTx hTk hΘ _ _ _ ihEff ihRet ihP =>
      subst hΓ
      simp only [Network.substProc, Network.substHandler]
      exact .handle _ qs _ _ eff tx tk tr _ _ _ _ t ē sig hSig hName hPs hLen hNodup hTx hTk hΘ
        (by simpa using ihEff (Γ₁ := tk :: tx :: Γ₁) rfl)
        (by simpa using ihRet (Γ₁ := tr :: Γ₁) rfl)
        (ihP rfl)
  | raise Γ' sig eff P P' hSig hName hLen hNodup hPs _ ih =>
      simp only [Network.substProc]
      exact .raise _ sig eff _ _ hSig hName hLen hNodup hPs (ih hΓ)
  | sub Γ' P P' τ₁ τ' ē₁ ē' _ hT hE ih => exact .sub _ _ _ τ₁ τ' ē₁ ē' (ih hΓ) hT hE
  | offer Γ' p brs brs' t ē hp hNe hLbl hBrs ih =>
      subst hΓ
      simp only [Network.substProc]
      refine .offer _ p _ _ t ē hp ?_ ?_ ?_
      · -- substitution maps branches pointwise, so non-emptiness is preserved
        cases brs with
        | nil => exact absurd rfl hNe
        | cons b rest => simp [Network.substBrs]
      · intro i
        rw [Network.substBrs_eq_map, Network.substBrs_eq_map]
        simp only [List.getElem?_map]
        cases hb : brs[i]? with
        | none =>
            have := hLbl i
            rw [hb] at this
            cases hb' : brs'[i]? with
            | none => simp
            | some b' => rw [hb'] at this; simp at this
        | some b =>
            have := hLbl i
            rw [hb] at this
            cases hb' : brs'[i]? with
            | none => rw [hb'] at this; simp at this
            | some b' => rw [hb'] at this; simpa using this
      · intro i l P P' hP hP'
        rw [Network.substBrs_eq_map] at hP hP'
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hP hP'
        obtain ⟨b, hb, hbEq⟩ := hP
        obtain ⟨b', hb', hbEq'⟩ := hP'
        have hbl : b.1 = l := by
          simpa using congrArg Prod.fst hbEq
        have hbl' : b'.1 = l := by
          simpa using congrArg Prod.fst hbEq'
        have hP2 : (Network.substProc Γ₁.length v b.2) = P := by
          simpa using congrArg Prod.snd hbEq
        have hP2' : (Network.substProc Γ₁.length v' b'.2) = P' := by
          simpa using congrArg Prod.snd hbEq'
        rw [← hP2, ← hP2']
        exact ih i l b.2 b'.2 (by rw [hb, ← hbl]) (by rw [hb', ← hbl']) rfl
  | step Γ' t ē P P₁ P' hP hStep _ ih =>
      subst hΓ
      refine .step _ t ē _ _ _ ?_ ?_ (ih rfl)
      · exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P v t τ₂ ē [] hP hv
      · exact prophecyRed_subst hWFD hv hStep

end Prophecy

end Choreff
