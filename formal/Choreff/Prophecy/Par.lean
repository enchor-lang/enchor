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

  -- μk:τk. &_q{…} (branch `handler-muoffer`): the offer at the head is fixed (the μ's own
  -- rules read it), only the branches reduce, under the μ's two binders
  | mu (Γ : Network.TyCtx) (τk τ : Ty) (ē : List Effect) (q : PName)
       (brs brs' : List (BrLabel × Proc)) :
      τk = .arrow .bot ē τ → Network.pnTy τk ⊆ Θ →
      q ∈ Θ → brs ≠ [] →
      (∀ i : Nat, (brs[i]?).map Prod.fst = (brs'[i]?).map Prod.fst) →
      (∀ (i : Nat) (l : BrLabel) (P P' : Proc),
        brs[i]? = some (l, P) → brs'[i]? = some (l, P') →
          ParRed FSig D Θ (τk :: .bot :: Γ) τ ē P P') →
      ParRed FSig D Θ Γ τ ē (.mu τk (.offer q brs)) (.mu τk (.offer q brs'))

  -- μk:τk. ⊥ relates only to itself
  | muBot (Γ : Network.TyCtx) (τk τ : Ty) (ē : List Effect) :
      τk = .arrow .bot ē τ → Network.pnTy τk ⊆ Θ →
      Network.TypedN FSig D Θ (τk :: .bot :: Γ) (.val .bot) τ ē →
      ParRed FSig D Θ Γ τ ē (.mu τk (.val .bot)) (.mu τk (.val .bot))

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

  -- retyping (`ProphecyProcRed.retype`): annotations only, typed on both sides.
  -- A prefix, like `step`, so that substituting a parallel step stays one step.
  | ann (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) (P P₁ P' : Proc) :
      Network.TypedN FSig D Θ Γ P τ ē →
      Network.TypedN FSig D Θ Γ P₁ τ ē →
      Network.eraseProc P = Network.eraseProc P₁ →
      ParRed FSig D Θ Γ τ ē P₁ P' →
      ParRed FSig D Θ Γ τ ē P P'

-- ─── Sanity: `ParRed` is reflexive on typed terms, and lands inside `⇝*` ─────

private theorem ParRed.refl_aux {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P : Proc}
    (h : Network.TypedN FSig D Θ Γ P τ ē) :
    ParRed FSig D Θ Γ τ ē P P ∧
      -- an offer's branches one by one: what the `μ` congruence consumes
      ∀ q brs, P = .offer q brs → ∀ l b, (l, b) ∈ brs → ParRed FSig D Θ Γ τ ē b b := by
  induction h with
  | bot Γ => exact ⟨.bot Γ, fun _ _ h => by cases h⟩
  | var Γ x τ hx hPn => exact ⟨.var Γ x τ hx hPn, fun _ _ h => by cases h⟩
  | const Γ c => exact ⟨.const Γ c, fun _ _ h => by cases h⟩
  | send Γ p τ hp hPn => exact ⟨.send Γ p τ hp hPn, fun _ _ h => by cases h⟩
  | recv Γ p τ hp hPn => exact ⟨.recv Γ p τ hp hPn, fun _ _ h => by cases h⟩
  | abs Γ τ τ' ē body _ hPn ih => exact ⟨.abs Γ τ τ' ē body body ih.1 hPn, fun _ _ h => by cases h⟩
  | app Γ P1 P2 τ τ' ē _ _ ih1 ih2 =>
      exact ⟨.app Γ P1 P1 P2 P2 τ τ' ē ih1.1 ih2.1, fun _ _ h => by cases h⟩
  | ite Γ P P1 P2 τ ē _ _ _ ih ih1 ih2 =>
      exact ⟨.ite Γ P P P1 P1 P2 P2 τ ē ih.1 ih1.1 ih2.1, fun _ _ h => by cases h⟩
  | choose Γ p l P τ ē hp _ ih => exact ⟨.choose Γ p l P P τ ē hp ih.1, fun _ _ h => by cases h⟩
  | offer Γ p brs τ ē hp hNe hBrs ih =>
      refine ⟨.offer Γ p brs brs τ ē hp hNe (fun _ => rfl) ?_, ?_⟩
      · intro i l P P' hP hP'
        rw [hP] at hP'
        cases hP'
        exact (ih l P (List.mem_of_getElem? hP)).1
      · intro q bs hEq l b hmem
        simp only [Network.Proc.offer.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact (ih l b hmem).1
  | fix Γ τ τ' ē body _ hPn ih => exact ⟨.fix Γ τ τ' ē body body ih.1 hPn, fun _ _ h => by cases h⟩
  | call Γ f ps qs τ ē body hD hLen hNodup hΘ =>
      exact ⟨.call Γ f ps qs τ ē body hD hLen hNodup hΘ, fun _ _ h => by cases h⟩
  | handle Γ qs P h τ ē sig hSig hName hPs hLen hNodup hTx hTk hΘ _ _ _ ihEff ihRet ihP =>
      cases h with
      | mk eff tx tk eb tr rb =>
          exact ⟨.handle Γ qs P P eff tx tk tr eb eb rb rb τ ē sig hSig hName hPs hLen hNodup
            hTx hTk hΘ ihEff.1 ihRet.1 ihP.1, fun _ _ h => by cases h⟩
  | raise Γ sig eff P hSig hName hLen hNodup hPs _ ih =>
      exact ⟨.raise Γ sig eff P P hSig hName hLen hNodup hPs ih.1, fun _ _ h => by cases h⟩
  | mu Γ τk τ ē P hk hPn hMB hB ih =>
      refine ⟨?_, fun _ _ h => by cases h⟩
      match P, hMB with
      | .val .bot, _ => exact .muBot Γ τk τ ē hk hPn hB
      | .offer q brs, _ =>
          obtain ⟨hq, hNe, -⟩ := Network.lem_inv_offer FSig D Θ _ q brs τ ē hB
          refine .mu Γ τk τ ē q brs brs hk hPn hq hNe (fun _ => rfl) ?_
          intro i l P P' hP hP'
          rw [hP] at hP'
          cases hP'
          exact ih.2 q brs rfl l P (List.mem_of_getElem? hP)
  | sub Γ P τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      exact ⟨.sub Γ P P τ₁ τ₂ ē₁ ē₂ ih.1 hT hE,
        fun q brs hEq l b hmem => .sub Γ b b τ₁ τ₂ ē₁ ē₂ (ih.2 q brs hEq l b hmem) hT hE⟩

theorem ParRed.refl {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P : Proc}
    (h : Network.TypedN FSig D Θ Γ P τ ē) : ParRed FSig D Θ Γ τ ē P P :=
  (ParRed.refl_aux h).1

-- Both ends of a parallel step are well typed at its indices.  The congruence
-- rules mirror `TypedN`, so each case is the matching typing rule; `step` uses
-- its own `hP` on the left and `prophecyRed_preservation` on the right.

theorem ParRed.typed_left (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē P P') : Network.TypedN FSig D Θ Γ P τ ē := by
  induction h with
  | bot Γ => exact .bot _ _
  | var Γ x τ hx hPn => exact .var _ _ x τ hx hPn
  | const Γ c => exact .const _ _ c
  | send Γ p τ hp hPn => exact .send _ _ p τ hp hPn
  | recv Γ p τ hp hPn => exact .recv _ _ p τ hp hPn
  | abs Γ t τ' ē body body' _ hPn ih => exact .abs _ _ t τ' ē _ ih hPn
  | app Γ P1 P1' P2 P2' t τ' ē _ _ ih1 ih2 => exact .app _ _ _ _ t τ' ē ih1 ih2
  | ite Γ P P' P1 P1' P2 P2' t ē _ _ _ ih ih1 ih2 => exact .ite _ _ _ _ _ t ē ih ih1 ih2
  | choose Γ p l P P' t ē hp _ ih => exact .choose _ _ p l _ t ē hp ih
  | fix Γ t τ' ē body body' _ hPn ih => exact .fix _ _ t τ' ē _ ih hPn
  | call Γ f ps qs t ē body hD hLen hNodup hΘ => exact .call _ _ f ps qs t ē body hD hLen hNodup hΘ
  | handle Γ qs P P' eff tx tk tr eb eb' rb rb' t ē sig
      hSig hName hPs hLen hNodup hTx hTk hΘ _ _ _ ihEff ihRet ihP =>
      exact .handle _ _ qs _ _ t ē sig hSig hName hPs hLen hNodup hTx hTk hΘ ihEff ihRet ihP
  | raise Γ sig eff P P' hSig hName hLen hNodup hPs _ ih =>
      exact .raise _ _ sig eff _ hSig hName hLen hNodup hPs ih
  | sub Γ P P' τ₁ τ' ē₁ ē' _ hT hE ih => exact .sub _ _ _ τ₁ τ' ē₁ ē' ih hT hE
  | offer Γ p brs brs' t ē hp hNe hLbl hBrs ih =>
      refine .offer _ _ p brs t ē hp hNe ?_
      intro l P hMem
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hMem
      -- the label premise turns `brs[i]? = some (l, P)` into a matching `brs'[i]?`
      have hlbl := hLbl i
      rw [hi] at hlbl
      cases hb' : brs'[i]? with
      | none => rw [hb'] at hlbl; simp at hlbl
      | some b' =>
          rw [hb'] at hlbl
          have : b'.1 = l := by simpa using hlbl.symm
          exact ih i l P b'.2 hi (by rw [hb', ← this])
  | mu Γ τk t ē p brs brs' hk hPn hp hNe hLbl hBrs ih =>
      refine .mu _ _ τk t ē _ hk hPn (by simp [Network.MuBody]) (.offer _ _ p brs t ē hp hNe ?_)
      intro l P hMem
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hMem
      have hlbl := hLbl i
      rw [hi] at hlbl
      cases hb' : brs'[i]? with
      | none => rw [hb'] at hlbl; simp at hlbl
      | some b' =>
          rw [hb'] at hlbl
          have : b'.1 = l := by simpa using hlbl.symm
          exact ih i l P b'.2 hi (by rw [hb', ← this])
  | muBot Γ τk t ē hk hPn hB => exact .mu _ _ τk t ē _ hk hPn (by simp [Network.MuBody]) hB
  | step Γ t ē P P₁ P' hP _ _ _ => exact hP
  | ann Γ t ē P P₁ P' hP _ _ _ _ => exact hP

theorem ParRed.typed_right (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē P P') : Network.TypedN FSig D Θ Γ P' τ ē := by
  induction h with
  | bot Γ => exact .bot _ _
  | var Γ x τ hx hPn => exact .var _ _ x τ hx hPn
  | const Γ c => exact .const _ _ c
  | send Γ p τ hp hPn => exact .send _ _ p τ hp hPn
  | recv Γ p τ hp hPn => exact .recv _ _ p τ hp hPn
  | abs Γ t τ' ē body body' _ hPn ih => exact .abs _ _ t τ' ē _ ih hPn
  | app Γ P1 P1' P2 P2' t τ' ē _ _ ih1 ih2 => exact .app _ _ _ _ t τ' ē ih1 ih2
  | ite Γ P P' P1 P1' P2 P2' t ē _ _ _ ih ih1 ih2 => exact .ite _ _ _ _ _ t ē ih ih1 ih2
  | choose Γ p l P P' t ē hp _ ih => exact .choose _ _ p l _ t ē hp ih
  | fix Γ t τ' ē body body' _ hPn ih => exact .fix _ _ t τ' ē _ ih hPn
  | call Γ f ps qs t ē body hD hLen hNodup hΘ => exact .call _ _ f ps qs t ē body hD hLen hNodup hΘ
  | handle Γ qs P P' eff tx tk tr eb eb' rb rb' t ē sig
      hSig hName hPs hLen hNodup hTx hTk hΘ _ _ _ ihEff ihRet ihP =>
      exact .handle _ _ qs _ _ t ē sig hSig hName hPs hLen hNodup hTx hTk hΘ ihEff ihRet ihP
  | raise Γ sig eff P P' hSig hName hLen hNodup hPs _ ih =>
      exact .raise _ _ sig eff _ hSig hName hLen hNodup hPs ih
  | sub Γ P P' τ₁ τ' ē₁ ē' _ hT hE ih => exact .sub _ _ _ τ₁ τ' ē₁ ē' ih hT hE
  | offer Γ p brs brs' t ē hp hNe hLbl hBrs ih =>
      refine .offer _ _ p brs' t ē hp ?_ ?_
      · -- `brs ≠ []` transfers along the pointwise label premise
        intro hNil
        have := hLbl 0
        rw [hNil] at this
        cases hb : brs[0]? with
        | none => cases brs with | nil => exact hNe rfl | cons a b => simp at hb
        | some b0 => rw [hb] at this; simp at this
      · intro l P' hMem
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hMem
        have hlbl := hLbl i
        rw [hi] at hlbl
        cases hb : brs[i]? with
        | none => rw [hb] at hlbl; simp at hlbl
        | some b =>
            rw [hb] at hlbl
            have : b.1 = l := by simpa using hlbl
            exact ih i l b.2 P' (by rw [hb, ← this]) hi
  | mu Γ τk t ē p brs brs' hk hPn hp hNe hLbl hBrs ih =>
      refine .mu _ _ τk t ē _ hk hPn (by simp [Network.MuBody]) (.offer _ _ p brs' t ē hp ?_ ?_)
      · -- `brs ≠ []` transfers along the pointwise label premise
        intro hNil
        have := hLbl 0
        rw [hNil] at this
        cases hb : brs[0]? with
        | none => cases brs with | nil => exact hNe rfl | cons a b => simp at hb
        | some b0 => rw [hb] at this; simp at this
      · intro l P' hMem
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hMem
        have hlbl := hLbl i
        rw [hi] at hlbl
        cases hb : brs[i]? with
        | none => rw [hb] at hlbl; simp at hlbl
        | some b =>
            rw [hb] at hlbl
            have : b.1 = l := by simpa using hlbl
            exact ih i l b.2 P' (by rw [hb, ← this]) hi
  | muBot Γ τk t ē hk hPn hB => exact .mu _ _ τk t ē _ hk hPn (by simp [Network.MuBody]) hB
  | step Γ t ē P P₁ P' _ _ _ ih => exact ih
  | ann Γ t ē P P₁ P' _ _ _ _ ih => exact ih

-- The `offer` congruence, branch by branch: `before` holds the branches already
-- rewritten, the tail still the originals — the walk `sub_prophecy_brs` performs.
private theorem toStar_brs (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {p : PName} (hp : p ∈ Θ) :
    ∀ (brs before brs' : List (BrLabel × Proc)),
      (∀ l P, (l, P) ∈ before → Network.TypedN FSig D Θ Γ P τ ē) →
      (∀ i : Nat, (brs[i]?).map Prod.fst = (brs'[i]?).map Prod.fst) →
      (∀ (i : Nat) (l : BrLabel) (P P' : Proc),
        brs[i]? = some (l, P) → brs'[i]? = some (l, P') →
        ProphecyProcRedStar FSig D Θ Γ τ ē P P' ∧ Network.TypedN FSig D Θ Γ P τ ē) →
      ProphecyProcRedStar FSig D Θ Γ τ ē
        (.offer p (before ++ brs)) (.offer p (before ++ brs'))
  | [], before, brs', _, hLbl, _ => by
      -- no branches left, so `brs'` is empty too
      have h0 := hLbl 0
      simp only [List.getElem?_nil, Option.map_none] at h0
      have : brs' = [] := by
        cases brs' with
        | nil => rfl
        | cons a rest => simp at h0
      subst this
      exact .refl _
  | (l, b) :: rest, before, brs', hBefore, hLbl, hIH => by
      -- peel the head off `brs'` too, with the same label
      cases brs' with
      | nil => have := hLbl 0; simp at this
      | cons b'p rest' =>
          have hlbl0 := hLbl 0
          simp only [List.getElem?_cons_zero, Option.map_some] at hlbl0
          have hb'1 : b'p.1 = l := (Option.some.inj hlbl0).symm
          -- typing of the branches that stay put in this step
          have hTyRest : ∀ l' P', (l', P') ∈ rest →
              Network.TypedN FSig D Θ Γ P' τ ē := by
            intro l' P' hMem
            obtain ⟨i, hi⟩ := List.getElem?_of_mem hMem
            have hLbl' := hLbl (i + 1)
            simp only [List.getElem?_cons_succ, hi, Option.map_some] at hLbl'
            cases hr : rest'[i]? with
            | none => simp [hr] at hLbl'
            | some c =>
                refine (hIH (i + 1) l' P' c.2 (by simpa using hi) ?_).2
                simp only [List.getElem?_cons_succ, hr]
                simp only [hr, Option.map_some] at hLbl'
                have hc1 : c.1 = l' := (Option.some.inj hLbl').symm
                simp [← hc1]
          have hHead := hIH 0 l b b'p.2 rfl (by
            simp only [List.getElem?_cons_zero]
            rw [← hb'1])
          -- the head reduces under `&_p {before} ∪ {l : •} ∪ {rest}`
          have head := ProphecyProcRedStar.under hWFF hWFD
            (O := .offer p before l .hole rest)
            (.offer Γ p before rest l .hole τ τ ē ē hp
              (by
                intro l' P' hMem
                rcases List.mem_append.mp hMem with h1 | h2
                · exact hBefore l' P' h1
                · exact hTyRest l' P' h2)
              (.hole _ _ _))
            (by simpa [DegenerateCtx.tyCtx] using hHead.1)
          have hHeadTy' : Network.TypedN FSig D Θ Γ b'p.2 τ ē :=
            preservation_prophecy_star hWFF hWFD hHead.1 hHead.2
          have tail := toStar_brs hWFF hWFD hp rest (before ++ [(l, b'p.2)]) rest'
            (by
              intro l' P' hMem
              rcases List.mem_append.mp hMem with h1 | h2
              · exact hBefore l' P' h1
              · simp only [List.mem_singleton, Prod.mk.injEq] at h2
                obtain ⟨-, rfl⟩ := h2
                exact hHeadTy')
            (fun i => by simpa using hLbl (i + 1))
            (fun i l' P' Q' h1 h2 => hIH (i + 1) l' P' Q' (by simpa using h1) (by simpa using h2))
          simp only [DegenerateCtx.fill, List.append_assoc, List.singleton_append] at head tail
          have : b'p = (l, b'p.2) := by
            rw [← hb'1]
          rw [this]
          exact head.append tail

private theorem toStar_brs_mu (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {p : PName} (hp : p ∈ Θ)
    {τk : Ty} (hk : τk = .arrow .bot ē τ) (hPnk : Network.pnTy τk ⊆ Θ) :
    ∀ (brs before brs' : List (BrLabel × Proc)),
      (∀ l P, (l, P) ∈ before → Network.TypedN FSig D Θ (τk :: .bot :: Γ) P τ ē) →
      (∀ i : Nat, (brs[i]?).map Prod.fst = (brs'[i]?).map Prod.fst) →
      (∀ (i : Nat) (l : BrLabel) (P P' : Proc),
        brs[i]? = some (l, P) → brs'[i]? = some (l, P') →
        ProphecyProcRedStar FSig D Θ (τk :: .bot :: Γ) τ ē P P' ∧ Network.TypedN FSig D Θ (τk :: .bot :: Γ) P τ ē) →
      ProphecyProcRedStar FSig D Θ Γ τ ē
        (.mu τk (.offer p (before ++ brs))) (.mu τk (.offer p (before ++ brs')))
  | [], before, brs', _, hLbl, _ => by
      -- no branches left, so `brs'` is empty too
      have h0 := hLbl 0
      simp only [List.getElem?_nil, Option.map_none] at h0
      have : brs' = [] := by
        cases brs' with
        | nil => rfl
        | cons a rest => simp at h0
      subst this
      exact .refl _
  | (l, b) :: rest, before, brs', hBefore, hLbl, hIH => by
      -- peel the head off `brs'` too, with the same label
      cases brs' with
      | nil => have := hLbl 0; simp at this
      | cons b'p rest' =>
          have hlbl0 := hLbl 0
          simp only [List.getElem?_cons_zero, Option.map_some] at hlbl0
          have hb'1 : b'p.1 = l := (Option.some.inj hlbl0).symm
          -- typing of the branches that stay put in this step
          have hTyRest : ∀ l' P', (l', P') ∈ rest →
              Network.TypedN FSig D Θ (τk :: .bot :: Γ) P' τ ē := by
            intro l' P' hMem
            obtain ⟨i, hi⟩ := List.getElem?_of_mem hMem
            have hLbl' := hLbl (i + 1)
            simp only [List.getElem?_cons_succ, hi, Option.map_some] at hLbl'
            cases hr : rest'[i]? with
            | none => simp [hr] at hLbl'
            | some c =>
                refine (hIH (i + 1) l' P' c.2 (by simpa using hi) ?_).2
                simp only [List.getElem?_cons_succ, hr]
                simp only [hr, Option.map_some] at hLbl'
                have hc1 : c.1 = l' := (Option.some.inj hLbl').symm
                simp [← hc1]
          have hHead := hIH 0 l b b'p.2 rfl (by
            simp only [List.getElem?_cons_zero]
            rw [← hb'1])
          -- the head reduces under `&_p {before} ∪ {l : •} ∪ {rest}`
          have head := ProphecyProcRedStar.under hWFF hWFD
            (O := .mu τk p before l .hole rest)
            (.mu Γ τk p before rest l .hole τ τ ē ē hk hPnk hp
              (by
                intro l' P' hMem
                rcases List.mem_append.mp hMem with h1 | h2
                · exact hBefore l' P' h1
                · exact hTyRest l' P' h2)
              (.hole _ _ _))
            (by simpa [DegenerateCtx.tyCtx] using hHead.1)
          have hHeadTy' : Network.TypedN FSig D Θ (τk :: .bot :: Γ) b'p.2 τ ē :=
            preservation_prophecy_star hWFF hWFD hHead.1 hHead.2
          have tail := toStar_brs_mu hWFF hWFD hp hk hPnk rest (before ++ [(l, b'p.2)]) rest'
            (by
              intro l' P' hMem
              rcases List.mem_append.mp hMem with h1 | h2
              · exact hBefore l' P' h1
              · simp only [List.mem_singleton, Prod.mk.injEq] at h2
                obtain ⟨-, rfl⟩ := h2
                exact hHeadTy')
            (fun i => by simpa using hLbl (i + 1))
            (fun i l' P' Q' h1 h2 => hIH (i + 1) l' P' Q' (by simpa using h1) (by simpa using h2))
          simp only [DegenerateCtx.fill, List.append_assoc, List.singleton_append] at head tail
          have : b'p = (l, b'p.2) := by
            rw [← hb'1]
          rw [this]
          exact head.append tail

-- `ParRed` is sound for `⇝*`: each congruence is `ProphecyProcRedStar.under` at
-- the matching degenerate context, and `step` prefixes one `⇝` at the hole.
theorem ParRed.toStar (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē P P') :
    ProphecyProcRedStar FSig D Θ Γ τ ē P P' := by
  induction h with
  | bot Γ => exact .refl _
  | var Γ x τ hx hPn => exact .refl _
  | const Γ c => exact .refl _
  | send Γ p τ hp hPn => exact .refl _
  | recv Γ p τ hp hPn => exact .refl _
  | call Γ f ps qs t ē body hD hLen hNodup hΘ => exact .refl _
  | sub Γ P P' τ₁ τ' ē₁ ē' _ hT hE ih => exact ih.sub hWFF hWFD hT hE
  | abs Γ t τ' ē body body' _ hPn ih =>
      have hU := ProphecyProcRedStar.under hWFF hWFD (.lam t .hole)
        (.lam Γ t τ' ē .hole τ' ē (.hole _ _ _) hPn)
        (by simpa [DegenerateCtx.tyCtx] using ih)
      simpa [DegenerateCtx.fill] using hU
  | fix Γ t τ' ē body body' _ hPn ih =>
      have hU := ProphecyProcRedStar.under hWFF hWFD (.fix (.arrow t ē τ') t .hole)
        (.fix Γ t τ' ē .hole τ' ē (.hole _ _ _) hPn)
        (by simpa [DegenerateCtx.tyCtx] using ih)
      simpa [DegenerateCtx.fill] using hU
  | app Γ P1 P1' P2 P2' t τ' ē h1 h2 ih1 ih2 =>
      have hT1 := h1.typed_left hWFF hWFD
      have hT1' := h1.typed_right hWFF hWFD
      have hT2 := h2.typed_left hWFF hWFD
      have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ' ē
        (Network.TypedN.app Θ Γ P1 P2 t τ' ē hT1 hT2)
      have s1 := ProphecyProcRedStar.under hWFF hWFD (.frame (.appL P2) .hole)
        (.frame Γ (Network.Frame.appL P2) .hole _ _ _ _ _ _ (.hole _ _ _)
          (Network.TypedEC.appL [] P2 t τ' τ' ē ē hT2 (.empty _ _ hPn.1 hPn.2)))
        (by simpa [DegenerateCtx.tyCtx] using ih1)
      have s2 := ProphecyProcRedStar.under hWFF hWFD (.appR P1' .hole)
        (.appR Γ P1' .hole t t τ' ē ē hT1' (.hole _ _ _))
        (by simpa [DegenerateCtx.tyCtx] using ih2)
      have s1' : ProphecyProcRedStar FSig D Θ Γ τ' ē (.app P1 P2) (.app P1' P2) := by
        simpa [DegenerateCtx.fill, Network.Frame.fill] using s1
      have s2' : ProphecyProcRedStar FSig D Θ Γ τ' ē (.app P1' P2) (.app P1' P2') := by
        simpa [DegenerateCtx.fill] using s2
      exact s1'.append s2'
  | ite Γ Pc Pc' P1 P1' P2 P2' t ē hc h1 h2 ihc ih1 ih2 =>
      have hTc := hc.typed_left hWFF hWFD
      have hTc' := hc.typed_right hWFF hWFD
      have hT1 := h1.typed_left hWFF hWFD
      have hT1' := h1.typed_right hWFF hWFD
      have hT2 := h2.typed_left hWFF hWFD
      have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ t ē
        (Network.TypedN.ite Θ Γ Pc P1 P2 t ē hTc hT1 hT2)
      have s1 := ProphecyProcRedStar.under hWFF hWFD (.frame (.ite P1 P2) .hole)
        (.frame Γ (Network.Frame.ite P1 P2) .hole _ _ _ _ _ _ (.hole _ _ _)
          (Network.TypedEC.ite [] P1 P2 t t ē ē hT1 hT2 (.empty _ _ hPn.1 hPn.2)))
        (by simpa [DegenerateCtx.tyCtx] using ihc)
      have s2 := ProphecyProcRedStar.under hWFF hWFD (.ifThen Pc' .hole P2)
        (.ifThen Γ Pc' P2 .hole t t ē ē hTc' hT2 (.hole _ _ _))
        (by simpa [DegenerateCtx.tyCtx] using ih1)
      have s3 := ProphecyProcRedStar.under hWFF hWFD (.ifElse Pc' P1' .hole)
        (.ifElse Γ Pc' P1' .hole t t ē ē hTc' hT1' (.hole _ _ _))
        (by simpa [DegenerateCtx.tyCtx] using ih2)
      have s1' : ProphecyProcRedStar FSig D Θ Γ t ē (.ite Pc P1 P2) (.ite Pc' P1 P2) := by
        simpa [DegenerateCtx.fill, Network.Frame.fill] using s1
      have s2' : ProphecyProcRedStar FSig D Θ Γ t ē (.ite Pc' P1 P2) (.ite Pc' P1' P2) := by
        simpa [DegenerateCtx.fill] using s2
      have s3' : ProphecyProcRedStar FSig D Θ Γ t ē (.ite Pc' P1' P2) (.ite Pc' P1' P2') := by
        simpa [DegenerateCtx.fill] using s3
      exact (s1'.append s2').append s3'
  | choose Γ p l P P' t ē hp _ ih =>
      have hU := ProphecyProcRedStar.under hWFF hWFD (.degFrame (.select p l) .hole)
        (.dfSelect Γ p l .hole t t ē ē hp (.hole _ _ _))
        (by simpa [DegenerateCtx.tyCtx] using ih)
      simpa [DegenerateCtx.fill, DegenerateFrame.fill] using hU
  | raise Γ sig eff P P' hSig hName hLen hNodup hPs hp ih =>
      have hT := hp.typed_left hWFF hWFD
      have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ _ _
        (Network.TypedN.raise Θ Γ sig eff P hSig hName hLen hNodup hPs hT)
      have hU := ProphecyProcRedStar.under hWFF hWFD (.frame (.raise eff) .hole)
        (.frame Γ (Network.Frame.raise eff) .hole _ _ _ _ _ _ (.hole _ _ _)
          (Network.TypedEC.raise [] _ _ sig eff hSig hName hLen hNodup hPs
            (.empty _ _ hPn.1 hPn.2)))
        (by simpa [DegenerateCtx.tyCtx] using ih)
      simpa [DegenerateCtx.fill, Network.Frame.fill] using hU
  | handle Γ qs Pb Pb' eff tx tk tr eb eb' rb rb' t ē sig
      hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet hBody ihEff ihRet ihBody =>
      have hTeb := hEff.typed_left hWFF hWFD
      have hTeb' := hEff.typed_right hWFF hWFD
      have hTrb := hRet.typed_left hWFF hWFD
      have hTb := hBody.typed_left hWFF hWFD
      have hTb' := hBody.typed_right hWFF hWFD
      have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ t ē
        (Network.TypedN.handle Θ Γ qs Pb (.mk eff tx tk eb tr rb) t ē sig
          hSig hName hPs hLen hNodup hTx hTk hΘ hTeb hTrb hTb)
      have hPnRet : Network.pnTy tr ⊆ Θ :=
        (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ tr (eff :: ē) hTb).1
      -- the handled body first, then the effect clause, then the return clause
      have s1 := ProphecyProcRedStar.under hWFF hWFD
        (.frame (.handle (.mk eff tx tk eb tr rb)) .hole)
        (.frame Γ (Network.Frame.handle (.mk eff tx tk eb tr rb)) .hole _ _ _ _ _ _
          (.hole _ _ _)
          (Network.TypedEC.handle [] (.mk eff tx tk eb tr rb) t t ē ē qs sig
            hSig hName hPs hLen hNodup hTx hTk hΘ hPnRet hTeb hTrb (.empty _ _ hPn.1 hPn.2)))
        (by simpa [DegenerateCtx.tyCtx] using ihBody)
      have s2 := ProphecyProcRedStar.under hWFF hWFD
        (.handle Pb' (.handler eff tx tk .hole tr rb))
        (.handleEff Γ Pb' eff tx tk tr .hole rb t t ē ē qs sig
          hSig hName hPs hLen hNodup hTx hTk hΘ (.hole _ _ _) hTrb hTb')
        (by simpa [DegenerateCtx.tyCtx] using ihEff)
      have s3 := ProphecyProcRedStar.under hWFF hWFD
        (.handle Pb' (.return_ eff tx tk eb' tr .hole))
        (.handleRet Γ Pb' eff tx tk tr eb' .hole t t ē ē qs sig
          hSig hName hPs hLen hNodup hTx hTk hΘ hTeb' (.hole _ _ _) hTb')
        (by simpa [DegenerateCtx.tyCtx] using ihRet)
      have s1' : ProphecyProcRedStar FSig D Θ Γ t ē
          (.handle Pb (.mk eff tx tk eb tr rb)) (.handle Pb' (.mk eff tx tk eb tr rb)) := by
        simpa [DegenerateCtx.fill, Network.Frame.fill] using s1
      have s2' : ProphecyProcRedStar FSig D Θ Γ t ē
          (.handle Pb' (.mk eff tx tk eb tr rb)) (.handle Pb' (.mk eff tx tk eb' tr rb)) := by
        simpa [DegenerateCtx.fill, DegenerateHdlCtx.fill] using s2
      have s3' : ProphecyProcRedStar FSig D Θ Γ t ē
          (.handle Pb' (.mk eff tx tk eb' tr rb)) (.handle Pb' (.mk eff tx tk eb' tr rb')) := by
        simpa [DegenerateCtx.fill, DegenerateHdlCtx.fill] using s3
      exact (s1'.append s2').append s3'
  | offer Γ p brs brs' t ē hp hNe hLbl hBrs ih =>
      have hWalk := toStar_brs hWFF hWFD hp brs [] brs'
        (by intro l P hMem; simp at hMem)
        hLbl
        (fun i l P P' h1 h2 => ⟨ih i l P P' h1 h2, (hBrs i l P P' h1 h2).typed_left hWFF hWFD⟩)
      simpa using hWalk
  | mu Γ τk t ē p brs brs' hk hPn hp hNe hLbl hBrs ih =>
      have hWalk := toStar_brs_mu hWFF hWFD hp hk hPn brs [] brs'
        (by intro l P hMem; simp at hMem)
        hLbl
        (fun i l P P' h1 h2 => ⟨ih i l P P' h1 h2, (hBrs i l P P' h1 h2).typed_left hWFF hWFD⟩)
      simpa using hWalk
  | muBot Γ τk t ē hk hPn hB => exact .refl _
  | step Γ t ē P P₁ P' hP hStep _ ih =>
      exact .trans _ _ _
        (.step P P₁ .hole t ē (.hole _ _ _)
          (by simpa [DegenerateCtx.tyCtx] using hP)
          (by simpa [DegenerateCtx.tyCtx] using hStep)) ih
  | ann Γ t ē P P₁ P' hP hP₁ hE _ ih => exact .trans _ _ _ (.retype _ _ hP hP₁ hE) ih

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
  generalize hΓ : Γ₁ ++ Γ = Γ' at h
  induction h generalizing Γ₁ with
  | bot Γ' => simp only [Network.shiftProc, Network.shiftVal]; exact .bot _
  | const Γ' c => simp only [Network.shiftProc, Network.shiftVal]; exact .const _ c
  | send Γ' p τ hp hPn => simp only [Network.shiftProc, Network.shiftVal]; exact .send _ p τ hp hPn
  | recv Γ' p τ hp hPn => simp only [Network.shiftProc, Network.shiftVal]; exact .recv _ p τ hp hPn
  | call Γ' f ps qs τ ē body hD hLen hNodup hΘ =>
      simp only [Network.shiftProc]; exact .call _ f ps qs τ ē body hD hLen hNodup hΘ
  | var Γ' x t hx hPn =>
      -- the index bookkeeping of `lem_weakening_general`'s `var` case
      subst hΓ
      simp only [Network.shiftProc, Network.shiftVal]
      by_cases hlt : x < Γ₁.length
      · simp only [hlt, ↓reduceIte]
        refine .var _ x t ?_ hPn
        rw [List.getElem?_append_left hlt] at hx
        rw [List.getElem?_append_left
          (show x < (Γ₁ ++ Δ).length from by simp [List.length_append]; omega),
          List.getElem?_append_left hlt]
        exact hx
      · simp only [hlt, ↓reduceIte]
        refine .var _ (x + Δ.length) t ?_ hPn
        simp only [List.getElem?_append, if_neg hlt] at hx
        simp only [List.getElem?_append, List.length_append,
          show ¬ x + Δ.length < Γ₁.length + Δ.length from by omega, ↓reduceIte]
        rw [show x + Δ.length - (Γ₁.length + Δ.length) = x - Γ₁.length from by omega]
        exact hx
  | abs Γ' t τ' ē body body' _ hPn ih =>
      subst hΓ
      simp only [Network.shiftProc, Network.shiftVal]
      exact .abs _ t τ' ē _ _ (by simpa using ih (Γ₁ := t :: Γ₁) rfl) hPn
  | app Γ' P1 P1' P2 P2' t τ' ē _ _ ih1 ih2 =>
      simp only [Network.shiftProc]
      exact .app _ _ _ _ _ t τ' ē (ih1 hΓ) (ih2 hΓ)
  | ite Γ' Pc Pc' P1 P1' P2 P2' t ē _ _ _ ih ih1 ih2 =>
      simp only [Network.shiftProc]
      exact .ite _ _ _ _ _ _ _ t ē (ih hΓ) (ih1 hΓ) (ih2 hΓ)
  | choose Γ' p l P P' t ē hp _ ih =>
      simp only [Network.shiftProc]
      exact .choose _ p l _ _ t ē hp (ih hΓ)
  | fix Γ' t τ' ē body body' _ hPn ih =>
      subst hΓ
      simp only [Network.shiftProc, Network.shiftVal]
      exact .fix _ t τ' ē _ _
        (by simpa using ih (Γ₁ := t :: .arrow t ē τ' :: Γ₁) rfl) hPn
  | handle Γ' qs P P' eff tx tk tr eb eb' rb rb' t ē sig
      hSig hName hPs hLen hNodup hTx hTk hΘ _ _ _ ihEff ihRet ihP =>
      subst hΓ
      simp only [Network.shiftProc, Network.shiftHandler]
      exact .handle _ qs _ _ eff tx tk tr _ _ _ _ t ē sig hSig hName hPs hLen hNodup hTx hTk hΘ
        (by simpa using ihEff (Γ₁ := tk :: tx :: Γ₁) rfl)
        (by simpa using ihRet (Γ₁ := tr :: Γ₁) rfl)
        (ihP rfl)
  | raise Γ' sig eff P P' hSig hName hLen hNodup hPs _ ih =>
      simp only [Network.shiftProc]
      exact .raise _ sig eff _ _ hSig hName hLen hNodup hPs (ih hΓ)
  | sub Γ' P P' τ₁ τ' ē₁ ē' _ hT hE ih => exact .sub _ _ _ τ₁ τ' ē₁ ē' (ih hΓ) hT hE
  | offer Γ' p brs brs' t ē hp hNe hLbl hBrs ih =>
      subst hΓ
      simp only [Network.shiftProc]
      refine .offer _ p _ _ t ē hp ?_ ?_ ?_
      · cases brs with
        | nil => exact absurd rfl hNe
        | cons b rest => simp [Network.shiftBrs]
      · intro i
        rw [Network.shiftBrs_eq_map, Network.shiftBrs_eq_map]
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
        rw [Network.shiftBrs_eq_map] at hP hP'
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hP hP'
        obtain ⟨b, hb, hbEq⟩ := hP
        obtain ⟨b', hb', hbEq'⟩ := hP'
        have hbl : b.1 = l := by simpa using congrArg Prod.fst hbEq
        have hbl' : b'.1 = l := by simpa using congrArg Prod.fst hbEq'
        have hP2 : (Network.shiftProc Γ₁.length Δ.length b.2) = P := by
          simpa using congrArg Prod.snd hbEq
        have hP2' : (Network.shiftProc Γ₁.length Δ.length b'.2) = P' := by
          simpa using congrArg Prod.snd hbEq'
        rw [← hP2, ← hP2']
        exact ih i l b.2 b'.2 (by rw [hb, ← hbl]) (by rw [hb', ← hbl']) rfl
  | mu Γ' τk t ē p brs brs' hk hPn hp hNe hLbl hBrs ih =>
      subst hΓ
      simp only [Network.shiftProc]
      refine .mu _ τk t ē p _ _ hk hPn hp ?_ ?_ ?_
      · cases brs with
        | nil => exact absurd rfl hNe
        | cons b rest => simp [Network.shiftBrs]
      · intro i
        rw [Network.shiftBrs_eq_map, Network.shiftBrs_eq_map]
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
        rw [Network.shiftBrs_eq_map] at hP hP'
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hP hP'
        obtain ⟨b, hb, hbEq⟩ := hP
        obtain ⟨b', hb', hbEq'⟩ := hP'
        have hbl : b.1 = l := by simpa using congrArg Prod.fst hbEq
        have hbl' : b'.1 = l := by simpa using congrArg Prod.fst hbEq'
        have hP2 : (Network.shiftProc (Γ₁.length + 2) Δ.length b.2) = P := by
          simpa using congrArg Prod.snd hbEq
        have hP2' : (Network.shiftProc (Γ₁.length + 2) Δ.length b'.2) = P' := by
          simpa using congrArg Prod.snd hbEq'
        rw [← hP2, ← hP2']
        simpa using ih i l b.2 b'.2 (by rw [hb, ← hbl]) (by rw [hb', ← hbl'])
          (Γ₁ := τk :: .bot :: Γ₁) rfl
  | muBot Γ' τk t ē hk hPn hB =>
      subst hΓ
      simp only [Network.shiftProc, Network.shiftVal]
      exact .muBot _ τk t ē hk hPn (by
        simpa [Network.shiftProc, Network.shiftVal] using
          Network.lem_weakening_general FSig D Θ Γ Δ (τk :: .bot :: Γ₁) _ t ē hB)
  | step Γ' t ē P P₁ P' hP hStep _ ih =>
      subst hΓ
      refine .step _ t ē _ _ _ ?_ ?_ (ih rfl)
      · exact Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P t ē hP
      · exact prophecyRed_shift hWFD hStep
  | ann Γ' t ē P P₁ P' hP hP₁ hE _ ih =>
      subst hΓ
      exact .ann _ t ē _ _ _ (Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P t ē hP)
        (Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P₁ t ē hP₁)
        (Network.eraseProc_shift_congr hE) (ih rfl)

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
  | mu Γ' τk t ē p brs brs' hk hPn hp hNe hLbl hBrs ih =>
      subst hΓ
      simp only [Network.substProc]
      refine .mu _ τk t ē p _ _ hk hPn hp ?_ ?_ ?_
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
        have hP2 : (Network.substProc (Γ₁.length + 2) v b.2) = P := by
          simpa using congrArg Prod.snd hbEq
        have hP2' : (Network.substProc (Γ₁.length + 2) v' b'.2) = P' := by
          simpa using congrArg Prod.snd hbEq'
        rw [← hP2, ← hP2']
        simpa using ih i l b.2 b'.2 (by rw [hb, ← hbl]) (by rw [hb', ← hbl'])
          (Γ₁ := τk :: .bot :: Γ₁) rfl
  | muBot Γ' τk t ē hk hPn hB =>
      subst hΓ
      simp only [Network.substProc, Network.substVal]
      exact .muBot _ τk t ē hk hPn (by
        simpa [Network.substProc, Network.substVal] using
          Network.lem_varSub_proc_generalized FSig D Θ (τk :: .bot :: Γ₁) Γ _ v t τ₂ ē [] hB hv)
  | step Γ' t ē P P₁ P' hP hStep _ ih =>
      subst hΓ
      -- `botVar` on the substituted slot collapses to an identity (`v = ⊥`)
      rcases prophecyRed_subst hWFD hv hStep with hS | hEq
      · refine .step _ t ē _ _ _ ?_ hS (ih rfl)
        exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P v t τ₂ ē [] hP hv
      · rw [hEq]; exact ih rfl
  | ann Γ' t ē P P₁ P' hP hP₁ hE _ ih =>
      subst hΓ
      exact .ann _ t ē _ _ _ (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P v t τ₂ ē [] hP hv)
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P₁ v t τ₂ ē [] hP₁ hv)
        (Network.eraseProc_subst_congr rfl hE) (ih rfl)


-- ═══ Internal parallel reduction ═════════════════════════════════════════════
--
-- Crary's `int⇛`: a parallel step that does not contract the redex at the
-- *active* (evaluation) position.  The active position is the hole of an
-- `EvalCtx`, so the congruences below take `ParRedInt` on the subterm the
-- evaluation frames point at and full `ParRed` everywhere else (under binders,
-- in handler clauses, in `select`/`offer` bodies, and on the non-active side of
-- an application).
--
-- Difference from Crary.  There, `int⇛` simply omits the β rule, since β is the
-- only notion of reduction.  Here `prune`, `commute`, `bottom`, `botLam`, `botVar` all
-- fire at the root yet are never *real* steps, so they stay available to an
-- internal step: `ProphecyRedNC` collects exactly those (and `botVar`).

inductive ProphecyRedNC (FSig : List Network.EffSig) (D : List Network.ProcDef)
    (Θ : Network.PCtx) (Γ : Network.TyCtx) (ē : List Effect) : Proc → Proc → Prop where
  | prune (q : PName) (branches branches' : List (BrLabel × Proc))
      (hSub : branches'.Sublist branches) (hNonempty : branches' ≠ []) :
      ProphecyRedNC FSig D Θ Γ ē (Proc.offer q branches) (Proc.offer q branches')
  | commute (F : Network.Frame) (B : DegenerateFrame) (P : Proc)
      (hSide : ∀ (h : Network.Handler), F = Network.Frame.handle h →
          ∀ (t : Ty) (Q : Proc), B = DegenerateFrame.lamapp t Q →
            ∃ ē' : List Effect,
              ē' ⊆ ē ∧ h.eff ∉ ē' ∧ Network.TypedN FSig D Θ Γ Q t ē') :
      ProphecyRedNC FSig D Θ Γ ē
        (F.fill (B.fill P))
        (B.fill ((Network.shiftFrame 0 B.binderCount F).fill P))
  | handleRet (P : Proc) (h : Network.Handler)
      (hSide : ∃ ē' : List Effect, ē' ⊆ ē ∧ h.eff ∉ ē' ∧
        Network.TypedN FSig D Θ Γ P h.retVarTy ē') :
      ProphecyRedNC FSig D Θ Γ ē (.handle P h) (.app (.val (.lam h.retVarTy h.retBody)) P)
  | bottom (P : Proc) :
      ProphecyRedNC FSig D Θ Γ ē (.app (.val .bot) P) (.app (.val (.lam .bot (.val .bot))) P)
  | narrow (τ τ' : Ty) (B Q : Proc)
      (hSub : Network.TySub Θ τ' τ) (hPn : Network.pnTy τ' ⊆ Θ)
      (hQ : ∃ ē' : List Effect, ē' ⊆ ē ∧ Network.TypedN FSig D Θ Γ Q τ' ē') :
      ProphecyRedNC FSig D Θ Γ ē (.app (.val (.lam τ B)) Q) (.app (.val (.lam τ' B)) Q)
  | botLam :
      ProphecyRedNC FSig D Θ Γ ē (.val (.lam .bot (.val .bot))) (.val .bot)
  | botVar (i : Nat) (hΓ : Γ[i]? = some .bot) :
      ProphecyRedNC FSig D Θ Γ ē (.val (.var i)) (.val .bot)
  | muUnfold (t : Ty) (q : PName) (brs : List (BrLabel × Proc)) :
      ProphecyRedNC FSig D Θ Γ ē (.mu t (.offer q brs))
        (Network.substProc 0 (.lam .bot (Network.shiftProc 0 1 (.mu t (.offer q brs))))
          (Network.substProc 1 .bot (.offer q brs)))

theorem ProphecyRedNC.toRed {Γ : Network.TyCtx} {ē : List Effect} {P P' : Proc}
    (h : ProphecyRedNC FSig D Θ Γ ē P P') : ProphecyRed FSig D Θ Γ ē P P' := by
  cases h with
  | prune q brs brs' hSub hNe => exact .prune q brs brs' hSub hNe
  | commute F B P hSide => exact .commute F B P hSide
  | handleRet P hd hSide => exact .handleRet P hd hSide
  | bottom P => exact .bottom P
  | narrow τ τ' B Q hs hp hQ => exact .narrow τ τ' B Q hs hp hQ
  | botLam => exact .botLam
  | botVar i hΓ => exact .botVar i hΓ
  | muUnfold t q brs => exact .muUnfold t q brs

/-- Syntactic values, for the "is the left of an application already a value"
side conditions (Crary's `M value` / `M nonvalue`). -/
def IsVal : Proc → Prop
  | .val _ => True
  | _      => False

inductive ParRedInt (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx) :
    Network.TyCtx → Ty → List Effect → Proc → Proc → Prop where

  -- a root rule that is never a real step, then more internal reduction
  | step (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) (P P₁ P' : Proc) :
      Network.TypedN FSig D Θ Γ P τ ē →
      ProphecyRedNC FSig D Θ Γ ē P P₁ →
      ParRedInt FSig D Θ Γ τ ē P₁ P' →
      ParRedInt FSig D Θ Γ τ ē P P'

  -- retyping: never a real step (evaluation ignores annotations)
  | ann (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) (P P₁ P' : Proc) :
      Network.TypedN FSig D Θ Γ P τ ē →
      Network.TypedN FSig D Θ Γ P₁ τ ē →
      Network.eraseProc P = Network.eraseProc P₁ →
      ParRedInt FSig D Θ Γ τ ē P₁ P' →
      ParRedInt FSig D Θ Γ τ ē P P'

  -- a value has no active redex inside it: every reduction is internal
  | val (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) (v v' : Network.Val) :
      ParRed FSig D Θ Γ τ ē (.val v) (.val v') →
      ParRedInt FSig D Θ Γ τ ē (.val v) (.val v')

  -- • P₂ — the active position is the function
  | appL (Γ : Network.TyCtx) (P1 P1' P2 P2' : Proc) (τ τ' : Ty) (ē : List Effect) :
      ¬ IsVal P1 →
      ParRedInt FSig D Θ Γ (.arrow τ ē τ') ē P1 P1' →
      ParRed FSig D Θ Γ τ ē P2 P2' →
      ParRedInt FSig D Θ Γ τ' ē (.app P1 P2) (.app P1' P2')

  -- v • — and the both-values case, where the root redex must not be contracted
  | appR (Γ : Network.TyCtx) (P1 P1' P2 P2' : Proc) (τ τ' : Ty) (ē : List Effect) :
      ParRedInt FSig D Θ Γ (.arrow τ ē τ') ē P1 P1' →
      ParRedInt FSig D Θ Γ τ ē P2 P2' →
      ParRedInt FSig D Θ Γ τ' ē (.app P1 P2) (.app P1' P2')

  | ite (Γ : Network.TyCtx) (P P' P1 P1' P2 P2' : Proc) (τ : Ty) (ē : List Effect) :
      ParRedInt FSig D Θ Γ (.base "Bool") ē P P' →
      ParRed FSig D Θ Γ τ ē P1 P1' →
      ParRed FSig D Θ Γ τ ē P2 P2' →
      ParRedInt FSig D Θ Γ τ ē (.ite P P1 P2) (.ite P' P1' P2')

  -- `select`/`offer` only step with a label, and their bodies are not active
  | choose (Γ : Network.TyCtx) (p : PName) (l : BrLabel) (P P' : Proc)
           (τ : Ty) (ē : List Effect) :
      p ∈ Θ →
      ParRed FSig D Θ Γ τ ē P P' →
      ParRedInt FSig D Θ Γ τ ē (.select p l P) (.select p l P')

  | offer (Γ : Network.TyCtx) (p : PName) (brs brs' : List (BrLabel × Proc))
          (τ : Ty) (ē : List Effect) :
      p ∈ Θ → brs ≠ [] →
      (∀ i : Nat, (brs[i]?).map Prod.fst = (brs'[i]?).map Prod.fst) →
      (∀ (i : Nat) (l : BrLabel) (P P' : Proc),
        brs[i]? = some (l, P) → brs'[i]? = some (l, P') → ParRed FSig D Θ Γ τ ē P P') →
      ParRedInt FSig D Θ Γ τ ē (.offer p brs) (.offer p brs')

  | call (Γ : Network.TyCtx) (f : ProcName) (ps qs : List PName) (τ : Ty)
         (ē : List Effect) (body : Proc) :
      ⟨f, qs, τ, ē, body⟩ ∈ D →
      ps.length = qs.length →
      ps.Nodup →
      (∀ p, p ∈ ps → p ∈ Θ) →
      ParRedInt FSig D Θ Γ (Network.substPNamesTy qs ps τ) (Network.substPNamesEffRow qs ps ē)
        (.call f ps) (.call f ps)

  -- the handled body is active; the clauses are not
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
      ParRedInt FSig D Θ Γ tr (eff :: ē) P P' →
      ParRedInt FSig D Θ Γ τ ē
        (.handle P (.mk eff tx tk eb tr rb)) (.handle P' (.mk eff tx tk eb' tr rb'))

  | raise (Γ : Network.TyCtx) (sig : Network.EffSig) (eff : Effect) (P P' : Proc) :
      sig ∈ FSig →
      sig.name = eff.name →
      sig.params.length = eff.params.length →
      eff.params.Nodup →
      eff.params.toFinset ⊆ Θ →
      ParRedInt FSig D Θ Γ (Network.substPNamesTy sig.params eff.params sig.argType) [] P P' →
      ParRedInt FSig D Θ Γ (Network.substPNamesTy sig.params eff.params sig.retType) [eff]
        (.raise eff P) (.raise eff P')

  -- μk:τk. &_q{…} (branch `handler-muoffer`): the offer at the head is fixed (the μ's own
  -- rules read it), only the branches reduce, under the μ's two binders
  | mu (Γ : Network.TyCtx) (τk τ : Ty) (ē : List Effect) (q : PName)
       (brs brs' : List (BrLabel × Proc)) :
      τk = .arrow .bot ē τ → Network.pnTy τk ⊆ Θ →
      q ∈ Θ → brs ≠ [] →
      (∀ i : Nat, (brs[i]?).map Prod.fst = (brs'[i]?).map Prod.fst) →
      (∀ (i : Nat) (l : BrLabel) (P P' : Proc),
        brs[i]? = some (l, P) → brs'[i]? = some (l, P') →
          ParRed FSig D Θ (τk :: .bot :: Γ) τ ē P P') →
      ParRedInt FSig D Θ Γ τ ē (.mu τk (.offer q brs)) (.mu τk (.offer q brs'))

  -- μk:τk. ⊥ relates only to itself
  | muBot (Γ : Network.TyCtx) (τk τ : Ty) (ē : List Effect) :
      τk = .arrow .bot ē τ → Network.pnTy τk ⊆ Θ →
      Network.TypedN FSig D Θ (τk :: .bot :: Γ) (.val .bot) τ ē →
      ParRedInt FSig D Θ Γ τ ē (.mu τk (.val .bot)) (.mu τk (.val .bot))

  | sub (Γ : Network.TyCtx) (P P' : Proc) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect) :
      ParRedInt FSig D Θ Γ τ₁ ē₁ P P' →
      Network.TySub Θ τ₁ τ₂ →
      Network.EffRow.sub Θ ē₁ ē₂ →
      ParRedInt FSig D Θ Γ τ₂ ē₂ P P'

theorem ParRedInt.toPar {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRedInt FSig D Θ Γ τ ē P P') : ParRed FSig D Θ Γ τ ē P P' := by
  induction h with
  | step τ ē P P₁ P' hP hNC _ ih => exact .step _ τ ē P P₁ P' hP hNC.toRed ih
  | ann τ ē P P₁ P' hP hP₁ hE _ ih => exact .ann _ τ ē P P₁ P' hP hP₁ hE ih
  | val τ ē v v' h => exact h
  | appL P1 P1' P2 P2' τ τ' ē _ _ h2 ih1 => exact .app _ _ _ _ _ τ τ' ē ih1 h2
  | appR P1 P1' P2 P2' τ τ' ē _ _ ih1 ih2 => exact .app _ _ _ _ _ τ τ' ē ih1 ih2
  | ite P P' P1 P1' P2 P2' τ ē _ h1 h2 ih => exact .ite _ _ _ _ _ _ _ τ ē ih h1 h2
  | choose p l P P' τ ē hp h => exact .choose _ p l _ _ τ ē hp h
  | offer p brs brs' τ ē hp hNe hLbl hBrs => exact .offer _ p brs brs' τ ē hp hNe hLbl hBrs
  | mu τk τ ē q brs brs' hk hPn hq hNe hLbl hBrs =>
      exact .mu _ τk τ ē q brs brs' hk hPn hq hNe hLbl hBrs
  | muBot τk τ ē hk hPn hB => exact .muBot _ τk τ ē hk hPn hB
  | call f ps qs τ ē body hD hLen hNodup hΘ => exact .call _ f ps qs τ ē body hD hLen hNodup hΘ
  | handle qs P P' eff tx tk tr eb eb' rb rb' τ ē sig
      hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet _ ih =>
      exact .handle _ qs _ _ eff tx tk tr _ _ _ _ τ ē sig hSig hName hPs hLen hNodup
        hTx hTk hΘ hEff hRet ih
  | raise sig eff P P' hSig hName hLen hNodup hPs _ ih =>
      exact .raise _ sig eff _ _ hSig hName hLen hNodup hPs ih
  | sub P P' τ₁ τ₂ ē₁ ē₂ _ hT hE ih => exact .sub _ _ _ τ₁ τ₂ ē₁ ē₂ ih hT hE

theorem ParRedInt.refl {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P : Proc}
    (h : Network.TypedN FSig D Θ Γ P τ ē) : ParRedInt FSig D Θ Γ τ ē P P := by
  induction h with
  | bot Γ => exact .val _ _ _ _ _ (.bot Γ)
  | var Γ x τ hx hPn => exact .val _ _ _ _ _ (.var Γ x τ hx hPn)
  | const Γ c => exact .val _ _ _ _ _ (.const Γ c)
  | send Γ p τ hp hPn => exact .val _ _ _ _ _ (.send Γ p τ hp hPn)
  | recv Γ p τ hp hPn => exact .val _ _ _ _ _ (.recv Γ p τ hp hPn)
  | abs Γ τ τ' ē body hb hPn ih =>
      exact .val _ _ _ _ _ (.abs Γ τ τ' ē body body (ParRed.refl hb) hPn)
  | fix Γ τ τ' ē body hb hPn ih =>
      exact .val _ _ _ _ _ (.fix Γ τ τ' ē body body (ParRed.refl hb) hPn)
  | app Γ P1 P2 τ τ' ē h1 h2 ih1 ih2 =>
      exact .appR Γ P1 P1 P2 P2 τ τ' ē ih1 ih2
  | ite Γ P P1 P2 τ ē hc h1 h2 ihc ih1 ih2 =>
      exact .ite Γ P P P1 P1 P2 P2 τ ē ihc (ParRed.refl h1) (ParRed.refl h2)
  | choose Γ p l P τ ē hp hP ih => exact .choose Γ p l P P τ ē hp (ParRed.refl hP)
  | offer Γ p brs τ ē hp hNe hBrs ih =>
      refine .offer Γ p brs brs τ ē hp hNe (fun _ => rfl) ?_
      intro i l P P' hP hP'
      rw [hP] at hP'
      cases hP'
      exact ParRed.refl (hBrs l P (List.mem_of_getElem? hP))
  | call Γ f ps qs τ ē body hD hLen hNodup hΘ => exact .call Γ f ps qs τ ē body hD hLen hNodup hΘ
  | handle Γ qs P h τ ē sig hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet hP ihEff ihRet ihP =>
      cases h with
      | mk eff tx tk eb tr rb =>
          exact .handle Γ qs P P eff tx tk tr eb eb rb rb τ ē sig hSig hName hPs hLen hNodup
            hTx hTk hΘ (ParRed.refl hEff) (ParRed.refl hRet) ihP
  | raise Γ sig eff P hSig hName hLen hNodup hPs hP ih =>
      exact .raise Γ sig eff P P hSig hName hLen hNodup hPs ih
  | mu Γ τk τ ē P hk hPn hMB hB ih =>
      match P, hMB with
      | .val .bot, _ => exact .muBot Γ τk τ ē hk hPn hB
      | .offer q brs, _ =>
          obtain ⟨hq, hNe, hBrs⟩ := Network.lem_inv_offer FSig D Θ _ q brs τ ē hB
          refine .mu Γ τk τ ē q brs brs hk hPn hq hNe (fun _ => rfl) ?_
          intro i l P P' hP hP'
          rw [hP] at hP'
          cases hP'
          exact ParRed.refl (hBrs l P (List.mem_of_getElem? hP))
  | sub Γ P τ₁ τ₂ ē₁ ē₂ hP hT hE ih => exact .sub Γ P P τ₁ τ₂ ē₁ ē₂ ih hT hE

-- ═══ Strong parallel reduction ═══════════════════════════════════════════════
--
-- Crary's `M ⇓ N`: real evaluation steps first, then ONE internal parallel step.
-- Lemma 6 below says every parallel step can be arranged this way, and that is
-- what bifurcation (Lemma 9) runs on.

/-- A silent single-process step, and its reflexive-transitive closure. -/
abbrev SilentStep (FSig : List Network.EffSig) (D : List Network.ProcDef) (P P' : Proc) : Prop :=
  Network.ProcStep FSig D P .silent P'

abbrev SilentStar (FSig : List Network.EffSig) (D : List Network.ProcDef) : Proc → Proc → Prop :=
  Relation.ReflTransGen (SilentStep FSig D)

/-- `P ⇓ P'`: a parallel step that can be arranged as real evaluation steps
followed by a single internal parallel step.  The first component is Crary's
`M ⇛ N` conjunct, which the application congruence below consumes. -/
def StrongPar (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx)
    (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) (P P' : Proc) : Prop :=
  ParRed FSig D Θ Γ τ ē P P' ∧
    ∃ S : Proc, SilentStar FSig D P S ∧ ParRedInt FSig D Θ Γ τ ē S P'

-- ─── Step infrastructure ────────────────────────────────────────────────────

theorem SilentStar.under_frame (Fr : Network.Frame) {X Y : Proc}
    (h : SilentStar FSig D X Y) : SilentStar FSig D (Fr.fill X) (Fr.fill Y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (Network.ProcStep.under_frame Fr hstep)

/-- No notion of reduction fires on a value. -/
theorem ProcRed.not_isVal {P P' : Proc} {l : Network.PLabel}
    (h : Network.ProcRed FSig D P l P') : ¬ IsVal P := by
  cases h <;> simp [IsVal]

theorem EvalCtx.fill_not_isVal {ctx : Network.EvalCtx} {X : Proc}
    (hX : ¬ IsVal X) : ¬ IsVal (ctx.fill X) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
  · simpa [Network.EvalCtx.fill] using hX
  · rw [Network.EvalCtx.fill_snoc]
    cases f <;> simp [Network.Frame.fill, IsVal]

theorem ProcStep.source_not_isVal {P P' : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D P l P') : ¬ IsVal P := by
  cases h with
  | step R R' ctx l hRed => exact EvalCtx.fill_not_isVal (ProcRed.not_isVal hRed)

/-- A step of `v w` with both sides values can only be the root contraction. -/
theorem ProcStep.app_val_val {v w : Network.Val} {X : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.app (.val v) (.val w)) l X) :
    Network.ProcRed FSig D (.app (.val v) (.val w)) l X := by
  generalize hS : (Proc.app (Proc.val v) (Proc.val w)) = S at h
  cases h with
  | step R R' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · simp only [Network.EvalCtx.fill_nil] at hS ⊢
        exact hS ▸ hRed
      · -- the outermost frame's hole would have to fill to a value
        exfalso
        rw [Network.EvalCtx.fill_snoc] at hS
        have hNV : ¬ IsVal (rest.fill R) := EvalCtx.fill_not_isVal (ProcRed.not_isVal hRed)
        cases f with
        | appL Q =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hS
            exact hNV (by rw [← hS.1]; simp [IsVal])
        | appR u =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hS
            exact hNV (by rw [← hS.2]; simp [IsVal])
        | ite _ _ => simp [Network.Frame.fill] at hS
        | handle _ => simp [Network.Frame.fill] at hS
        | raise _ => simp [Network.Frame.fill] at hS

-- ─── Internal steps preserve value-hood ─────────────────────────────────────
--
-- Needed by the `⇓` congruence for application (Crary's Lemmas 2 and 3), which
-- splits on whether the function side has already become a value.  It holds
-- because an internal step never contracts the root: the four `ProphecyRedNC`
-- rules each map values to values and non-values to non-values.

theorem IsVal.of_erase {P Q : Proc} (h : Network.eraseProc P = Network.eraseProc Q) :
    IsVal P ↔ IsVal Q := by
  cases P <;> cases Q <;> simp [IsVal, Network.eraseProc] at h ⊢

theorem ParRedInt.isVal_iff {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRedInt FSig D Θ Γ τ ē P P') : IsVal P ↔ IsVal P' := by
  induction h with
  | step τ ē P P₁ P' hP hNC _ ih =>
      refine Iff.trans ?_ ih
      cases hNC with
      | prune q brs brs' _ _ => simp [IsVal]
      | commute Fr B P _ =>
          cases Fr <;> cases B <;>
            simp [IsVal, Network.Frame.fill, DegenerateFrame.fill]
      | handleRet P hd _ => simp [IsVal]
      | bottom P => simp [IsVal]
      | narrow _ _ _ _ _ _ _ => simp [IsVal]
      | botLam => simp [IsVal]
      | botVar _ _ => simp [IsVal]
      | muUnfold t q brs => simp [IsVal, Network.substProc]
  | ann τ ē P P₁ P' _ _ hE _ ih => exact (IsVal.of_erase hE).trans ih
  | val τ ē v v' h => simp [IsVal]
  | appL P1 P1' P2 P2' τ τ' ē _ _ _ _ => simp [IsVal]
  | appR P1 P1' P2 P2' τ τ' ē _ _ _ _ => simp [IsVal]
  | ite P P' P1 P1' P2 P2' τ ē _ _ _ _ => simp [IsVal]
  | choose p l P P' τ ē _ _ => simp [IsVal]
  | offer p brs brs' τ ē _ _ _ _ => simp [IsVal]
  | call f ps qs τ ē body _ _ _ _ => simp [IsVal]
  | mu τk τ ē q brs brs' _ _ _ _ _ _ => simp [IsVal]
  | muBot τk τ ē _ _ _ => simp [IsVal]
  | handle qs P P' eff tx tk tr eb eb' rb rb' τ ē sig => simp [IsVal]
  | raise sig eff P P' _ _ _ _ _ _ _ => simp [IsVal]
  | sub P P' τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih

/-- `select` and `offer` only step with a label, never silently. -/
theorem ProcStep.select_silent_absurd {p : PName} {l : BrLabel} {P X : Proc}
    (h : Network.ProcStep FSig D (.select p l P) .silent X) : False := by
  generalize hS : (Proc.select p l P) = S at h
  cases h with
  | step R R' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS; subst hS; cases hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases f <;> simp [Network.Frame.fill] at hS

theorem ProcStep.offer_silent_absurd {p : PName} {brs : List (BrLabel × Proc)} {X : Proc}
    (h : Network.ProcStep FSig D (.offer p brs) .silent X) : False := by
  generalize hS : (Proc.offer p brs) = S at h
  cases h with
  | step R R' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS; subst hS; cases hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases f <;> simp [Network.Frame.fill] at hS

/-- A recursive offer only steps with a label (`muOffer`). -/
theorem ProcStep.mu_offer_silent_absurd {t : Ty} {p : PName} {brs : List (BrLabel × Proc)}
    {X : Proc} (h : Network.ProcStep FSig D (.mu t (.offer p brs)) .silent X) : False := by
  generalize hS : (Proc.mu t (.offer p brs)) = S at h
  cases h with
  | step R R' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS; subst hS; cases hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases f <;> simp [Network.Frame.fill] at hS

/-- With the function already a value and the argument not, the step is in the
argument. -/
theorem ProcStep.app_val_nonval {v : Network.Val} {Q X : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.app (.val v) Q) l X) (hQ : ¬ IsVal Q) :
    ∃ Q₁, X = .app (.val v) Q₁ ∧ Network.ProcStep FSig D Q l Q₁ := by
  generalize hS : (Proc.app (Proc.val v) Q) = S at h
  cases h with
  | step R R' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · -- a root contraction would need `Q` to be a value
        rw [Network.EvalCtx.fill_nil] at hS ⊢
        subst hS
        exact absurd (by cases hRed <;> simp [IsVal]) hQ
      · rw [Network.EvalCtx.fill_snoc] at hS ⊢
        cases f with
        | appL Q2 =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hS
            exact absurd (by rw [← hS.1]; simp [IsVal])
              (EvalCtx.fill_not_isVal (ProcRed.not_isVal hRed))
        | appR u =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hS
            obtain ⟨hu, hQeq⟩ := hS
            refine ⟨rest.fill R', ?_, ?_⟩
            · simp [Network.Frame.fill, hu]
            · exact hQeq ▸ .step R R' rest l hRed
        | ite _ _ => simp [Network.Frame.fill] at hS
        | handle _ => simp [Network.Frame.fill] at hS
        | raise _ => simp [Network.Frame.fill] at hS

-- ─── `⇓` congruences (Crary's Lemmas 2 and 3) ───────────────────────────────

/-- Lemma 2: the function side is still a non-value after the internal step, so
the whole application is again internal. -/
theorem StrongPar.appL {Γ : Network.TyCtx} {τ τ' : Ty} {ē : List Effect}
    {P1 P1' P2 P2' : Proc}
    (h1 : StrongPar FSig D Θ Γ (.arrow τ ē τ') ē P1 P1')
    (h2 : ParRed FSig D Θ Γ τ ē P2 P2')
    (hNV : ¬ IsVal P1') :
    StrongPar FSig D Θ Γ τ' ē (.app P1 P2) (.app P1' P2') := by
  obtain ⟨hPar, S, hStar, hInt⟩ := h1
  refine ⟨.app Γ _ _ _ _ τ τ' ē hPar h2, .app S P2, ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      SilentStar.under_frame (FSig := FSig) (D := D) (Network.Frame.appL P2) hStar
  · exact .appL Γ S P1' P2 P2' τ τ' ē (fun hv => hNV (hInt.isVal_iff.mp hv)) hInt h2

/-- Lemma 3. -/
theorem StrongPar.app {Γ : Network.TyCtx} {τ τ' : Ty} {ē : List Effect}
    {P1 P1' P2 P2' : Proc}
    (h1 : StrongPar FSig D Θ Γ (.arrow τ ē τ') ē P1 P1')
    (h2 : StrongPar FSig D Θ Γ τ ē P2 P2') :
    StrongPar FSig D Θ Γ τ' ē (.app P1 P2) (.app P1' P2') := by
  by_cases hNV : IsVal P1'
  · -- the function side is already a value: evaluate it, then the argument
    obtain ⟨hPar1, S, hStar1, hInt1⟩ := h1
    obtain ⟨hPar2, T, hStar2, hInt2⟩ := h2
    have hSval : IsVal S := hInt1.isVal_iff.mpr hNV
    -- `S` is a value, so the argument sits under an `appR` frame
    match S, hSval with
    | .val u, _ =>
        have sA : SilentStar FSig D (.app P1 P2) (.app (.val u) P2) := by
          simpa [Network.Frame.fill] using
            SilentStar.under_frame (FSig := FSig) (D := D) (Network.Frame.appL P2) hStar1
        have sB : SilentStar FSig D (.app (.val u) P2) (.app (.val u) T) := by
          simpa [Network.Frame.fill] using
            SilentStar.under_frame (FSig := FSig) (D := D) (Network.Frame.appR u) hStar2
        refine ⟨.app Γ _ _ _ _ τ τ' ē hPar1 hPar2, .app (.val u) T, sA.trans sB, ?_⟩
        · exact .appR Γ (.val u) P1' T P2' τ τ' ē hInt1 hInt2
  · exact h1.appL h2.1 hNV

theorem StrongPar.ite {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {Pc Pc' P1 P1' P2 P2' : Proc}
    (hc : StrongPar FSig D Θ Γ (.base "Bool") ē Pc Pc')
    (h1 : ParRed FSig D Θ Γ τ ē P1 P1')
    (h2 : ParRed FSig D Θ Γ τ ē P2 P2') :
    StrongPar FSig D Θ Γ τ ē (.ite Pc P1 P2) (.ite Pc' P1' P2') := by
  obtain ⟨hPar, S, hStar, hInt⟩ := hc
  refine ⟨.ite Γ _ _ _ _ _ _ τ ē hPar h1 h2, .ite S P1 P2, ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      SilentStar.under_frame (FSig := FSig) (D := D) (Network.Frame.ite P1 P2) hStar
  · exact .ite Γ S Pc' P1 P1' P2 P2' τ ē hInt h1 h2

theorem StrongPar.raise {Γ : Network.TyCtx} {sig : Network.EffSig} {eff : Effect} {P P' : Proc}
    (hSig : sig ∈ FSig) (hName : sig.name = eff.name)
    (hLen : sig.params.length = eff.params.length) (hNodup : eff.params.Nodup)
    (hPs : eff.params.toFinset ⊆ Θ)
    (h : StrongPar FSig D Θ Γ (Network.substPNamesTy sig.params eff.params sig.argType) [] P P') :
    StrongPar FSig D Θ Γ (Network.substPNamesTy sig.params eff.params sig.retType) [eff]
      (.raise eff P) (.raise eff P') := by
  obtain ⟨hPar, S, hStar, hInt⟩ := h
  refine ⟨.raise Γ sig eff _ _ hSig hName hLen hNodup hPs hPar, .raise eff S, ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      SilentStar.under_frame (FSig := FSig) (D := D) (Network.Frame.raise eff) hStar
  · exact .raise Γ sig eff S P' hSig hName hLen hNodup hPs hInt

theorem StrongPar.handle {Γ : Network.TyCtx} {qs : List PName} {P P' : Proc}
    {eff : Effect} {tx tk tr : Ty} {eb eb' rb rb' : Proc} {τ : Ty} {ē : List Effect}
    {sig : Network.EffSig}
    (hSig : sig ∈ FSig) (hName : sig.name = eff.name) (hPs : sig.params = qs)
    (hLen : eff.params.length = qs.length) (hNodup : eff.params.Nodup)
    (hTx : tx = Network.substPNamesTy qs eff.params sig.argType)
    (hTk : tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ē τ)
    (hΘ : eff.params.toFinset ⊆ Θ)
    (hEff : ParRed FSig D Θ (tk :: tx :: Γ) τ ē eb eb')
    (hRet : ParRed FSig D Θ (tr :: Γ) τ ē rb rb')
    (hBody : StrongPar FSig D Θ Γ tr (eff :: ē) P P') :
    StrongPar FSig D Θ Γ τ ē
      (.handle P (.mk eff tx tk eb tr rb)) (.handle P' (.mk eff tx tk eb' tr rb')) := by
  obtain ⟨hPar, S, hStar, hInt⟩ := hBody
  refine ⟨.handle Γ qs _ _ eff tx tk tr _ _ _ _ τ ē sig hSig hName hPs hLen hNodup hTx hTk hΘ
      hEff hRet hPar,
    .handle S (.mk eff tx tk eb tr rb), ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      SilentStar.under_frame (FSig := FSig) (D := D)
        (Network.Frame.handle (.mk eff tx tk eb tr rb)) hStar
  · exact .handle Γ qs S P' eff tx tk tr eb eb' rb rb' τ ē sig hSig hName hPs hLen hNodup
      hTx hTk hΘ hEff hRet hInt

-- ─── Lemma R: postponing one root rule past a real step ─────────────────────
--
-- Crary has no analogue: there `int⇛` cannot contract at the root at all.  Our
-- four `ProphecyRedNC` rules can, so Lemma 6's `step` case needs to know that a
-- root rule commutes with the evaluation steps that follow it — and comes back
-- as a root rule (or disappears), never as a full parallel step.
--
-- Typing is needed, and closedness with it: for `bottom`, `⊥ Q` steps only when
-- `Q` is literally `⊥`, which follows from `Q : ⊥` only for a closed `Q`.

theorem Network.Frame.subst_shift_self (c : Nat) (w : Network.Val) (f : Network.Frame) :
    Network.Frame.subst c w (Network.shiftFrame c 1 f) = f := by
  cases f with
  | appL Q => simp [Network.Frame.subst, Network.shiftFrame, Network.lem_subst_shift_cancel]
  | appR u => simp [Network.Frame.subst, Network.shiftFrame, Network.lem_subst_shift_cancel_val]
  | ite Pt Pe => simp [Network.Frame.subst, Network.shiftFrame, Network.lem_subst_shift_cancel]
  | handle h =>
      cases h with
      | mk e tx tk be tr br =>
          simp [Network.Frame.subst, Network.shiftFrame, Network.shiftHandler,
            Network.substHandler, Network.lem_subst_shift_cancel]
  | raise e => simp [Network.Frame.subst, Network.shiftFrame]

/-- A variable whose slot is absent from the context is not typeable; with
`Γ = []` that rules out every variable. -/
theorem var_not_typed {Γ : Network.TyCtx} {i : Nat} {τ : Ty} {ē : List Effect}
    (h : Network.TypedN FSig D Θ Γ (.val (.var i)) τ ē) (hΓ : Γ[i]? = none) : False := by
  generalize hP : (Proc.val (Network.Val.var i)) = P at h
  induction h with
  | var Γ' x t hx hPn => cases hP; rw [hΓ] at hx; simp at hx
  | sub Γ' P' τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hΓ hP
  | _ => simp at hP

theorem ncStep_postpone (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P P₁ X : Proc}
    (hP : Network.TypedN FSig D Θ [] P τ ē)
    (hNC : ProphecyRedNC FSig D Θ [] ē P P₁)
    (hStep : SilentStep FSig D P₁ X) :
    ∃ Y, SilentStep FSig D P Y ∧ (Y = X ∨ ProphecyRedNC FSig D Θ [] ē Y X) := by
  cases hNC with
  | prune q brs brs' hSub hNe => exact absurd hStep (fun h => ProcStep.offer_silent_absurd h)
  | botLam => exact absurd hStep (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
  | muUnfold t q brs =>
      exact absurd hStep (fun h => ProcStep.offer_silent_absurd (by simpa [Network.substProc] using h))
  | botVar i hΓ => simp at hΓ
  | bottom Q =>
      by_cases hQ : IsVal Q
      · -- `Q` is a value, so the step is the β at the root, giving `⊥`
        match Q, hQ with
        | .val w, _ =>
            have hRed := ProcStep.app_val_val hStep
            -- only (p-app) matches `(λ x:⊥. ⊥) w`
            have hX : X = .val .bot := by
              cases hRed with
              | pApp ty body v => simp [Network.substProc, Network.substVal]
            -- typing forces `w = ⊥`, so the source is a (p-bot) redex
            obtain ⟨t, hFun, hArg⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ τ ē hP
            have hDom : Network.TySub Θ t .bot :=
              Network.lem_TySub_bot_domain t τ ē (Network.lem_inv_bot FSig D Θ [] _ _ hFun) rfl
            have hwBot : Network.TypedN FSig D Θ [] (.val w) .bot [] :=
              Network.lem_val_EffectFree FSig D Θ [] w .bot ē
                (.sub Θ [] _ t .bot ē ē hArg hDom ⟨List.Subset.refl _,
                  (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ τ ē hP).2⟩)
            have hw : w = .bot := by
              rcases Network.lem_val_bot hwBot with ⟨i, rfl⟩ | rfl
              · exact absurd hwBot (fun hv => var_not_typed hv (by simp))
              · rfl
            subst hw
            exact ⟨.val .bot, .step _ _ [] .silent .pBot, Or.inl hX.symm⟩
      · -- the step is inside the argument; the source does the same step
        obtain ⟨Q₁, hXeq, hQstep⟩ := ProcStep.app_val_nonval hStep hQ
        refine ⟨.app (.val .bot) Q₁, ?_, Or.inr ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appR .bot) hQstep
        · exact hXeq ▸ .bottom Q₁
  | narrow τ₀ τ' B Q hs hp hQside =>
      -- the annotation is invisible to evaluation: a β fires identically from both
      -- sides; a step of the argument is matched and the rule fires again after it
      obtain ⟨ē', hSubset, hQty⟩ := hQside
      by_cases hQ : IsVal Q
      · match Q, hQ with
        | .val w, _ =>
            have hRed := ProcStep.app_val_val hStep
            have hX : X = Network.substProc 0 w B := by
              cases hRed with
              | pApp ty body v => rfl
            exact ⟨Network.substProc 0 w B, .step _ _ [] .silent (.pApp τ₀ B w), Or.inl hX.symm⟩
      · obtain ⟨Q₁, hXeq, hQstep⟩ := ProcStep.app_val_nonval hStep hQ
        refine ⟨.app (.val (.lam τ₀ B)) Q₁, ?_, Or.inr ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appR (.lam τ₀ B)) hQstep
        · exact hXeq ▸ ProphecyRedNC.narrow τ₀ τ' B Q₁ hs hp
            ⟨ē', hSubset,
              Network.procStep_preservation FSig D hWFF hWFD Θ [] Q Q₁ _ ē' hQty hQstep⟩
  | handleRet Q hd hSide =>
      -- an inert handler: either the contractum's β fires (then the source's own
      -- `pReturn` lands in the same place), or the step is inside the body and the
      -- rule fires again afterwards
      obtain ⟨ē', hSubset, hNotIn, hQty⟩ := hSide
      by_cases hQ : IsVal Q
      · match Q, hQ with
        | .val w, _ =>
            have hRed := ProcStep.app_val_val hStep
            have hX : X = Network.substProc 0 w hd.retBody := by
              cases hRed with
              | pApp ty body v => rfl
            exact ⟨Network.substProc 0 w hd.retBody,
              .step _ _ [] .silent (.pReturn hd w), Or.inl hX.symm⟩
      · obtain ⟨Q₁, hXeq, hQstep⟩ := ProcStep.app_val_nonval hStep hQ
        refine ⟨.handle Q₁ hd, ?_, Or.inr ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.handle hd) hQstep
        · exact hXeq ▸ ProphecyRedNC.handleRet Q₁ hd
            ⟨ē', hSubset, hNotIn,
              Network.procStep_preservation FSig D hWFF hWFD Θ [] Q Q₁ _ ē' hQty hQstep⟩
  | commute F B R hSide =>
      cases B with
      | select p l =>
          exact absurd hStep (fun h => ProcStep.select_silent_absurd
            (by simpa [DegenerateFrame.fill, DegenerateFrame.binderCount,
              Network.shiftFrame_zero] using h))
      | offer p l =>
          exact absurd hStep (fun h => ProcStep.offer_silent_absurd
            (by simpa [DegenerateFrame.fill, DegenerateFrame.binderCount,
              Network.shiftFrame_zero] using h))
      | lamapp t Q =>
          simp only [DegenerateFrame.fill, DegenerateFrame.binderCount] at hStep ⊢
          by_cases hQ : IsVal Q
          · -- the commuted term is a β-redex; firing it lands where the source's
            -- own β (under `F`) lands, because `subst` undoes the frame's shift
            match Q, hQ with
            | .val w, _ =>
                have hRed := ProcStep.app_val_val hStep
                have hX : X = F.fill (Network.substProc 0 w R) := by
                  cases hRed with
                  | pApp ty body v =>
                      rw [Network.substProc_frame_fill, Network.Frame.subst_shift_self]
                refine ⟨F.fill (Network.substProc 0 w R), ?_, Or.inl hX.symm⟩
                exact Network.ProcStep.under_frame F (.step _ _ [] .silent (.pApp t R w))
          · -- the step is inside the argument, and `commute` fires again after it
            obtain ⟨Q₁, hXeq, hQstep⟩ := ProcStep.app_val_nonval hStep hQ
            refine ⟨F.fill (.app (.val (.lam t R)) Q₁), ?_, Or.inr ?_⟩
            · exact Network.ProcStep.under_frame F
                (by simpa [Network.Frame.fill] using
                  Network.ProcStep.under_frame (Network.Frame.appR (.lam t R)) hQstep)
            · -- the side condition transfers to `Q₁` by preservation
              refine hXeq ▸ ProphecyRedNC.commute F (.lamapp t Q₁) R ?_
              rintro h rfl t' Q' hB
              simp only [DegenerateFrame.lamapp.injEq] at hB
              obtain ⟨rfl, rfl⟩ := hB
              obtain ⟨ē', hSubset, hNotIn, hQty⟩ := hSide h rfl t Q rfl
              exact ⟨ē', hSubset, hNotIn,
                Network.procStep_preservation FSig D hWFF hWFD Θ [] Q Q₁ t ē' hQty hQstep⟩

theorem SilentStar.preservation (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (hStar : SilentStar FSig D P P') (hP : Network.TypedN FSig D Θ Γ P τ ē) :
    Network.TypedN FSig D Θ Γ P' τ ē := by
  induction hStar with
  | refl => exact hP
  | tail _ hstep ih => exact Network.procStep_preservation FSig D hWFF hWFD Θ Γ _ _ τ ē ih hstep

/-- Terms with equal erasures run in lockstep along a whole evaluation sequence. -/
theorem SilentStar.erase_lockstep {P P₁ S : Proc}
    (hE : Network.eraseProc P = Network.eraseProc P₁) (hStar : SilentStar FSig D P₁ S) :
    ∃ Y, SilentStar FSig D P Y ∧ Network.eraseProc Y = Network.eraseProc S := by
  induction hStar with
  | refl => exact ⟨P, .refl, hE⟩
  | tail _ hstep ih =>
      obtain ⟨Y, hPY, hY⟩ := ih
      obtain ⟨Z, hYZ, hZ⟩ := Network.ProcStep.erase_lockstep hY hstep
      exact ⟨Z, hPY.tail hYZ, hZ⟩

/-- Lemma R along a whole evaluation sequence. -/
theorem ncStep_postpone_star (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P P₁ S : Proc}
    (hP : Network.TypedN FSig D Θ [] P τ ē)
    (hNC : ProphecyRedNC FSig D Θ [] ē P P₁)
    (hStar : SilentStar FSig D P₁ S) :
    ∃ Y, SilentStar FSig D P Y ∧ (Y = S ∨ ProphecyRedNC FSig D Θ [] ē Y S) := by
  induction hStar with
  | refl => exact ⟨P, .refl, Or.inr hNC⟩
  | tail hstar hstep ih =>
      obtain ⟨Y, hPY, hYcase⟩ := ih
      rcases hYcase with rfl | hNC'
      · exact ⟨_, hPY.tail hstep, Or.inl rfl⟩
      · obtain ⟨Z, hYZ, hZcase⟩ :=
          ncStep_postpone hWFF hWFD (SilentStar.preservation hWFF hWFD hPY hP) hNC' hstep
        exact ⟨Z, hPY.tail hYZ, hZcase⟩


/-- Gluing step for Lemma 6: whatever `ncStep_postpone_star` left in front of the
internal step is either nothing at all or one more root rule. -/
private theorem ncTail (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P Y S P' : Proc}
    (hP : Network.TypedN FSig D Θ [] P τ ē)
    (hPY : SilentStar FSig D P Y)
    (hcase : Y = S ∨ ProphecyRedNC FSig D Θ [] ē Y S)
    (hInt : ParRedInt FSig D Θ [] τ ē S P') :
    ParRedInt FSig D Θ [] τ ē Y P' := by
  rcases hcase with rfl | hNC
  · exact hInt
  · exact .step [] τ ē Y S P' (SilentStar.preservation hWFF hWFD hPY hP) hNC hInt

-- ─── Lemma 6: every parallel step is a strong parallel step ─────────────────
--
-- Crary's main lemma.  Stated at the empty context because `ncStep_postpone` is
-- (the `bottom` rule needs its argument to be closed); that costs nothing, since
-- every recursive call sits at an evaluation position, which never binds.

theorem ParRed.toStrong (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (hΓ : Γ = []) (h : ParRed FSig D Θ Γ τ ē P P') :
    StrongPar FSig D Θ Γ τ ē P P' := by
  induction h with
  | bot Γ' => exact ⟨.bot _, _, .refl, .val _ _ _ _ _ (.bot _)⟩
  | var Γ' x t hx hPn => exact ⟨.var _ x t hx hPn, _, .refl, .val _ _ _ _ _ (.var _ x t hx hPn)⟩
  | const Γ' c => exact ⟨.const _ c, _, .refl, .val _ _ _ _ _ (.const _ c)⟩
  | send Γ' p t hp hPn => exact ⟨.send _ p t hp hPn, _, .refl, .val _ _ _ _ _ (.send _ p t hp hPn)⟩
  | recv Γ' p t hp hPn => exact ⟨.recv _ p t hp hPn, _, .refl, .val _ _ _ _ _ (.recv _ p t hp hPn)⟩
  | abs Γ' t τ' ē' body body' hb hPn _ =>
      exact ⟨.abs _ t τ' ē' _ _ hb hPn, _, .refl, .val _ _ _ _ _ (.abs _ t τ' ē' _ _ hb hPn)⟩
  | fix Γ' t τ' ē' body body' hb hPn _ =>
      exact ⟨.fix _ t τ' ē' _ _ hb hPn, _, .refl, .val _ _ _ _ _ (.fix _ t τ' ē' _ _ hb hPn)⟩
  | call Γ' f ps qs t ē' body hD hLen hNodup hΘ =>
      exact ⟨.call _ f ps qs t ē' body hD hLen hNodup hΘ, _, .refl,
        .call _ f ps qs t ē' body hD hLen hNodup hΘ⟩
  | choose Γ' p l Q Q' t ē' hp hQ _ =>
      exact ⟨.choose _ p l _ _ t ē' hp hQ, _, .refl, .choose _ p l _ _ t ē' hp hQ⟩
  | offer Γ' p brs brs' t ē' hp hNe hLbl hBrs _ =>
      exact ⟨.offer _ p brs brs' t ē' hp hNe hLbl hBrs, _, .refl,
        .offer _ p brs brs' t ē' hp hNe hLbl hBrs⟩
  | mu Γ' τk t ē' q brs brs' hk hPn hq hNe hLbl hBrs _ =>
      exact ⟨.mu _ τk t ē' q brs brs' hk hPn hq hNe hLbl hBrs, _, .refl,
        .mu _ τk t ē' q brs brs' hk hPn hq hNe hLbl hBrs⟩
  | muBot Γ' τk t ē' hk hPn hB =>
      exact ⟨.muBot _ τk t ē' hk hPn hB, _, .refl, .muBot _ τk t ē' hk hPn hB⟩
  | app Γ' P1 P1' P2 P2' t τ' ē' _ _ ih1 ih2 => exact (ih1 hΓ).app (ih2 hΓ)
  | ite Γ' Pc Pc' P1 P1' P2 P2' t ē' _ h1 h2 ihc _ _ => exact (ihc hΓ).ite h1 h2
  | raise Γ' sig eff Q Q' hSig hName hLen hNodup hPs _ ih =>
      exact StrongPar.raise hSig hName hLen hNodup hPs (ih hΓ)
  | handle Γ' qs Q Q' eff tx tk tr eb eb' rb rb' t ē' sig
      hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet _ _ _ ihBody =>
      exact StrongPar.handle hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet (ihBody hΓ)
  | sub Γ' Q Q' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      obtain ⟨hPar, S, hStar, hInt⟩ := ih hΓ
      exact ⟨.sub _ _ _ τ₁ τ₂ ē₁ ē₂ hPar hT hE, S, hStar, .sub _ _ _ τ₁ τ₂ ē₁ ē₂ hInt hT hE⟩
  | ann Γ' t ē' Q Q₁ Q' hQ hQ₁ hE _ ih =>
      -- retyping commutes with evaluation: run the source in lockstep
      subst hΓ
      obtain ⟨hPar, S, hStar, hInt⟩ := ih rfl
      obtain ⟨Y, hPY, hYS⟩ := SilentStar.erase_lockstep hE hStar
      exact ⟨.ann _ t ē' _ _ _ hQ hQ₁ hE hPar, Y, hPY,
        .ann _ t ē' _ _ _ (SilentStar.preservation hWFF hWFD hPY hQ)
          (SilentStar.preservation hWFF hWFD hStar hQ₁) hYS hInt⟩
  | step Γ' t ē' Q Q₁ Q' hQ hRed hRest ih =>
      subst hΓ
      obtain ⟨hPar, S, hStar, hInt⟩ := ih rfl
      refine ⟨.step _ t ē' _ _ _ hQ hRed hPar, ?_⟩
      cases hRed with
      | compute _ _ hProcRed =>
          -- a root `compute` IS a real step: prefix it
          exact ⟨S, hStar.head (.step Q Q₁ [] .silent hProcRed), hInt⟩
      | prune q brs brs' hSub hNe =>
          obtain ⟨Y, hPY, hYcase⟩ :=
            ncStep_postpone_star hWFF hWFD hQ (.prune q brs brs' hSub hNe) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | handleRet A hd hSide =>
          obtain ⟨Y, hPY, hYcase⟩ :=
            ncStep_postpone_star hWFF hWFD hQ (.handleRet A hd hSide) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | bottom A =>
          obtain ⟨Y, hPY, hYcase⟩ := ncStep_postpone_star hWFF hWFD hQ (.bottom A) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | narrow τ₀ τ' B A hs hp hA =>
          obtain ⟨Y, hPY, hYcase⟩ :=
            ncStep_postpone_star hWFF hWFD hQ (.narrow τ₀ τ' B A hs hp hA) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | botLam =>
          obtain ⟨Y, hPY, hYcase⟩ := ncStep_postpone_star hWFF hWFD hQ .botLam hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | muUnfold tk q brs =>
          obtain ⟨Y, hPY, hYcase⟩ := ncStep_postpone_star hWFF hWFD hQ (.muUnfold tk q brs) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | botVar i hi =>
          obtain ⟨Y, hPY, hYcase⟩ := ncStep_postpone_star hWFF hWFD hQ (.botVar i hi) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | commute Fr B A hSide =>
          obtain ⟨Y, hPY, hYcase⟩ :=
            ncStep_postpone_star hWFF hWFD hQ (.commute Fr B A hSide) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩

/-- Inversion into a constant.  A `ParRed` out of a value can only contract at
the root by `botLam` (`ProphecyRed.from_val`), and that lands on `⊥`, so a
constant target forces the same constant at the source. -/
theorem ParRed.val_target_const {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {u : Network.Val} {c : Const}
    (h : ParRed FSig D Θ Γ τ ē (.val u) (.val (.const c))) : u = .const c := by
  generalize hS : (Proc.val u) = S at h
  generalize hT : (Proc.val (Network.Val.const c)) = T at h
  induction h generalizing u with
  | const Γ' c' => cases hS; cases hT; rfl
  | sub Γ' A A' τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hS hT
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      exact absurd (ih rfl hT) (by simp)
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      subst hS
      obtain ⟨u₁, rfl, hu⟩ := Network.eraseProc_eq_val hE.symm
      exact Network.eraseVal_eq_const (hu.symm.trans (by rw [ih rfl hT]; rfl))
  | _ => exfalso; simp at hT


/-- A `ParRed` out of a value can be re-indexed at the empty row: every value
rule already concludes at `[]`, `sub` only widens, and the one root rule
available on a value (`botLam`) does not touch the row. -/
theorem ParRed.effRow_nil_of_isVal {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {A B : Proc}
    (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (h : ParRed FSig D Θ Γ τ ē A B) (hA : IsVal A) : ParRed FSig D Θ Γ τ [] A B := by
  induction h with
  | bot Γ' => exact .bot _
  | var Γ' x t hx hPn => exact .var _ x t hx hPn
  | const Γ' c => exact .const _ c
  | send Γ' p t hp hPn => exact .send _ p t hp hPn
  | recv Γ' p t hp hPn => exact .recv _ p t hp hPn
  | abs Γ' t τ' ē' b b' hb hPn _ => exact .abs _ t τ' ē' b b' hb hPn
  | fix Γ' t τ' ē' b b' hb hPn _ => exact .fix _ t τ' ē' b b' hb hPn
  | sub Γ' A' B' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      exact .sub _ _ _ τ₁ τ₂ [] [] (ih hA) hT ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
  | step Γ' τ' ē' X X₁ X' hX hRed _ ih =>
      -- `ProphecyRed.from_val`: the only root rule on a value is `botLam`
      match X, hA with
      | .val v, _ =>
          obtain ⟨hv | ⟨i, rfl, hi⟩, rfl⟩ := ProphecyRed.from_val hRed
          · subst hv
            exact .step _ τ' [] _ _ _
              (Network.lem_val_EffectFree FSig D Θ _ _ τ' ē' hX) .botLam (ih (by simp [IsVal]))
          · exact .step _ τ' [] _ _ _
              (Network.lem_val_EffectFree FSig D Θ _ _ τ' ē' hX) (.botVar i hi)
              (ih (by simp [IsVal]))
  | ann Γ' τ' ē' X X₁ X' hX hX₁ hE _ ih =>
      match X, hA with
      | .val v, _ =>
          obtain ⟨u₁, rfl, -⟩ := Network.eraseProc_eq_val hE.symm
          exact .ann _ τ' [] _ _ _ (Network.lem_val_EffectFree FSig D Θ _ _ τ' ē' hX)
            (Network.lem_val_EffectFree FSig D Θ _ _ τ' ē' hX₁) hE (ih (by simp [IsVal]))
  | _ => exact absurd hA (by simp [IsVal])

/-- Inversion into a `λ`.  Up to retyping (`ann`), the source is a `λ` whose body erases
to one that steps in parallel; the target's own domain annotation `t` sits on that
intermediate `λ`, which is typed at the step's indices. -/
theorem ParRed.val_target_lam (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {u : Network.Val} {t : Ty} {body' : Proc}
    (h : ParRed FSig D Θ Γ τ ē (.val u) (.val (.lam t body'))) :
    ∃ (t₀ : Ty) (B₀ body : Proc) (τb : Ty) (ēb : List Effect),
      u = .lam t₀ B₀ ∧ Network.eraseVal (.lam t₀ B₀) = Network.eraseVal (.lam t body) ∧
      Network.TypedN FSig D Θ Γ (.val (.lam t body)) τ ē ∧
      ParRed FSig D Θ (t :: Γ) τb ēb body body' ∧
      Network.TySub Θ (.arrow t ēb τb) τ := by
  generalize hS : (Proc.val u) = S at h
  generalize hT : (Proc.val (Network.Val.lam t body')) = T at h
  induction h generalizing u with
  | abs Γ' t' τ' ē' b b' hb hPn _ =>
      cases hS; cases hT
      exact ⟨_, b, b, τ', ē', rfl, rfl, (ParRed.abs _ _ _ _ _ _ hb hPn).typed_left hWFF hWFD,
        hb, Network.TySub.refl Θ _ hPn⟩
  | sub Γ' A B τ₁ τ₂ ē₁ ē₂ _ hT2 hE ih =>
      obtain ⟨t₀, B₀, body, τb, ēb, rfl, hB₀, hTy, hBody, hSub⟩ := ih hS hT
      exact ⟨t₀, B₀, body, τb, ēb, rfl, hB₀, .sub _ _ _ _ _ _ _ hTy hT2 hE, hBody,
        Network.TySub.trans _ _ _ hSub hT2⟩
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      obtain ⟨_, _, _, _, _, hEq, -⟩ := ih rfl hT
      simp at hEq
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      subst hS
      obtain ⟨u₁, rfl, hu⟩ := Network.eraseProc_eq_val hE.symm
      obtain ⟨t₀, B₀, body, τb, ēb, rfl, hB₀, hTy, hBody, hSub⟩ := ih rfl hT
      have hu0 := hu
      simp only [Network.eraseVal] at hu
      obtain ⟨t₁, B₁, rfl, -, -⟩ := Network.eraseVal_eq_lam hu.symm
      exact ⟨t₁, B₁, body, τb, ēb, rfl, hu0.symm.trans hB₀, hTy, hBody, hSub⟩
  | _ => exfalso; first | simp at hT | simp at hS

/-- Inversion into a `fix`.  Up to retyping, as for `val_target_lam`.  Returns the
reconstructed value-level step too, which is what the (fix) contraction substitutes for
the recursive variable. -/
theorem ParRed.val_target_fix (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {u : Network.Val} {tf t : Ty} {body' : Proc}
    (h : ParRed FSig D Θ Γ τ ē (.val u) (.val (.fix tf t body'))) :
    ∃ (tf₀ t₀ : Ty) (B₀ body : Proc) (τb : Ty) (ēb : List Effect),
      tf = .arrow t ēb τb ∧ u = .fix tf₀ t₀ B₀ ∧
      Network.eraseVal (.fix tf₀ t₀ B₀) = Network.eraseVal (.fix tf t body) ∧
      Network.TypedN FSig D Θ Γ (.val (.fix tf t body)) τ ē ∧
      ParRed FSig D Θ (t :: tf :: Γ) τb ēb body body' ∧
      ParRed FSig D Θ Γ tf [] (.val (.fix tf t body)) (.val (.fix tf t body')) ∧
      Network.TySub Θ tf τ := by
  generalize hS : (Proc.val u) = S at h
  generalize hT : (Proc.val (Network.Val.fix tf t body')) = T at h
  induction h generalizing u with
  | fix Γ' t' τ' ē' b b' hb hPn _ =>
      cases hS; cases hT
      exact ⟨_, _, b, b, τ', ē', rfl, rfl, rfl,
        (ParRed.fix _ _ τ' ē' _ _ hb hPn).typed_left hWFF hWFD, hb, .fix _ _ τ' ē' _ _ hb hPn,
        Network.TySub.refl Θ _ hPn⟩
  | sub Γ' A B τ₁ τ₂ ē₁ ē₂ _ hT2 hE ih =>
      obtain ⟨tf₀, t₀, B₀, body, τb, ēb, rfl, rfl, hB₀, hTy, hBody, hFix, hSub⟩ := ih hS hT
      exact ⟨tf₀, t₀, B₀, body, τb, ēb, rfl, rfl, hB₀, .sub _ _ _ _ _ _ _ hTy hT2 hE, hBody,
        hFix, Network.TySub.trans _ _ _ hSub hT2⟩
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      obtain ⟨_, _, _, _, _, _, -, hEq, -⟩ := ih rfl hT
      simp at hEq
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      subst hS
      obtain ⟨u₁, rfl, hu⟩ := Network.eraseProc_eq_val hE.symm
      obtain ⟨tf₀, t₀, B₀, body, τb, ēb, hTf, rfl, hB₀, hTy, hBody, hFix, hSub⟩ := ih rfl hT
      have hu0 := hu
      simp only [Network.eraseVal] at hu
      obtain ⟨tf₁, t₁, B₁, rfl, -, -, -⟩ := Network.eraseVal_eq_fix hu.symm
      exact ⟨tf₁, t₁, B₁, body, τb, ēb, hTf, rfl, hu0.symm.trans hB₀, hTy, hBody, hFix, hSub⟩
  | _ => exfalso; first | simp at hT | simp at hS

/-- Inversion into `⊥`: either it was `⊥` already, or `botLam`/`botVar` fired.  Retyping
keeps `⊥` annotations, so `botLam`'s `λ x:⊥` is exact. -/
theorem ParRed.val_target_bot {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {u : Network.Val}
    (h : ParRed FSig D Θ Γ τ ē (.val u) (.val .bot)) :
    u = .bot ∨ u = .lam .bot (.val .bot) ∨ ∃ i, u = .var i ∧ Γ[i]? = some .bot := by
  generalize hS : (Proc.val u) = S at h
  generalize hT : (Proc.val Network.Val.bot) = T at h
  induction h generalizing u with
  | bot Γ' => cases hS; exact Or.inl rfl
  | sub Γ' A B τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hS hT
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨hu, -⟩ := ProphecyRed.from_val hRed
      -- the goal still mentions the generalized target; `hT` puts `⊥` back
      rw [← hT]; exact Or.inr hu
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      subst hS
      obtain ⟨u₁, rfl, hu⟩ := Network.eraseProc_eq_val hE.symm
      have hih := ih rfl hT
      subst hT
      rcases hih with rfl | rfl | ⟨i, rfl, hi⟩
      · exact Or.inl (Network.eraseVal_eq_bot hu.symm)
      · simp only [Network.eraseVal, Network.eraseProc, Network.eraseTy] at hu
        obtain ⟨t', B', rfl, ht', hB'⟩ := Network.eraseVal_eq_lam hu.symm
        obtain ⟨w, rfl, hw⟩ := Network.eraseProc_eq_val hB'
        rw [Network.eraseVal_eq_bot hw, Network.eraseTy_eq_bot ht']
        exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨i, Network.eraseVal_inj_var hu.symm, hi⟩)
  | _ => exfalso; first | simp at hT | simp at hS


-- ─── Where a step of a compound term can happen ─────────────────────────────

theorem ProcStep.app_decomp {A B R : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.app A B) l R) :
    (∃ A₁, R = .app A₁ B ∧ Network.ProcStep FSig D A l A₁) ∨
    (∃ B₁, R = .app A B₁ ∧ Network.ProcStep FSig D B l B₁ ∧ IsVal A) ∨
    (Network.ProcRed FSig D (.app A B) l R ∧ IsVal A ∧ IsVal B) := by
  generalize hS : (Proc.app A B) = S at h
  cases h with
  | step X X' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢
        subst hS
        exact Or.inr (Or.inr ⟨hRed, by cases hRed <;> simp [IsVal], by cases hRed <;> simp [IsVal]⟩)
      · rw [Network.EvalCtx.fill_snoc] at hS ⊢
        cases f with
        | appL Q =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hS
            obtain ⟨hA, hB⟩ := hS
            exact Or.inl ⟨rest.fill X', by simp [Network.Frame.fill, hB], hA ▸ .step X X' rest l hRed⟩
        | appR u =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hS
            obtain ⟨hA, hB⟩ := hS
            exact Or.inr (Or.inl ⟨rest.fill X', by simp [Network.Frame.fill, hA],
              hB ▸ .step X X' rest l hRed, by rw [hA]; simp [IsVal]⟩)
        | ite _ _ => simp [Network.Frame.fill] at hS
        | handle _ => simp [Network.Frame.fill] at hS
        | raise _ => simp [Network.Frame.fill] at hS

theorem ProcStep.ite_decomp {C A B R : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.ite C A B) l R) :
    (∃ C₁, R = .ite C₁ A B ∧ Network.ProcStep FSig D C l C₁) ∨
    (Network.ProcRed FSig D (.ite C A B) l R ∧ IsVal C) := by
  generalize hS : (Proc.ite C A B) = S at h
  cases h with
  | step X X' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢
        subst hS
        exact Or.inr ⟨hRed, by cases hRed <;> simp [IsVal]⟩
      · rw [Network.EvalCtx.fill_snoc] at hS ⊢
        cases f with
        | ite Pt Pe =>
            simp only [Network.Frame.fill, Proc.ite.injEq] at hS
            obtain ⟨hC, hA, hB⟩ := hS
            exact Or.inl ⟨rest.fill X', by simp [Network.Frame.fill, hA, hB],
              hC ▸ .step X X' rest l hRed⟩
        | appL _ => simp [Network.Frame.fill] at hS
        | appR _ => simp [Network.Frame.fill] at hS
        | handle _ => simp [Network.Frame.fill] at hS
        | raise _ => simp [Network.Frame.fill] at hS

theorem ProcStep.handle_decomp {A R : Proc} {hd : Network.Handler} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.handle A hd) l R) :
    (∃ A₁, R = .handle A₁ hd ∧ Network.ProcStep FSig D A l A₁) ∨
    Network.ProcRed FSig D (.handle A hd) l R := by
  generalize hS : (Proc.handle A hd) = S at h
  cases h with
  | step X X' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢; subst hS; exact Or.inr hRed
      · rw [Network.EvalCtx.fill_snoc] at hS ⊢
        cases f with
        | handle h' =>
            simp only [Network.Frame.fill, Proc.handle.injEq] at hS
            obtain ⟨hA, hh⟩ := hS
            exact Or.inl ⟨rest.fill X', by simp [Network.Frame.fill, hh],
              hA ▸ .step X X' rest l hRed⟩
        | appL _ => simp [Network.Frame.fill] at hS
        | appR _ => simp [Network.Frame.fill] at hS
        | ite _ _ => simp [Network.Frame.fill] at hS
        | raise _ => simp [Network.Frame.fill] at hS

theorem ProcStep.raise_decomp {e : Effect} {A R : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.raise e A) l R) :
    ∃ A₁, R = .raise e A₁ ∧ Network.ProcStep FSig D A l A₁ := by
  generalize hS : (Proc.raise e A) = S at h
  cases h with
  | step X X' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS; subst hS; cases hRed
      · rw [Network.EvalCtx.fill_snoc] at hS ⊢
        cases f with
        | raise e' =>
            simp only [Network.Frame.fill, Proc.raise.injEq] at hS
            obtain ⟨he, hA⟩ := hS
            exact ⟨rest.fill X', by simp [Network.Frame.fill, he], hA ▸ .step X X' rest l hRed⟩
        | appL _ => simp [Network.Frame.fill] at hS
        | appR _ => simp [Network.Frame.fill] at hS
        | ite _ _ => simp [Network.Frame.fill] at hS
        | handle _ => simp [Network.Frame.fill] at hS

theorem ProcStep.call_decomp {f : ProcName} {ps : List PName} {R : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.call f ps) l R) :
    Network.ProcRed FSig D (.call f ps) l R := by
  generalize hS : (Proc.call f ps) = S at h
  cases h with
  | step X X' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f', rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢; subst hS; exact hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases f' <;> simp [Network.Frame.fill] at hS

-- ─── The parallel raise inversion ───────────────────────────────────────────
--
-- `raise_prophecy_converse` (Prophecy/Substitution) run at `ParRedInt` instead
-- of a single prophecy step.  Postponement needs it in this form because its
-- conclusion must be ONE parallel step: the existing lemma's continuation clause
-- produces `⇝*`, which would reintroduce the unbounded chain bifurcation exists
-- to avoid.
--
-- Reading: if an internal parallel step lands on a raise configuration whose
-- effect is not caught on the way out, the source was already such a
-- configuration, with a parallel step relating the two raised values and another
-- relating the two contexts (stated at the filler `#0` that `ProcRed.pHandle`
-- builds its continuation from).

theorem EvalCtx.fill_raise_ite_shape {ctx : Network.EvalCtx} {eff : Effect}
    {v : Network.Val} {C A B : Proc}
    (hEq : ctx.fill (.raise eff (.val v)) = .ite C A B) :
    ∃ ctx₀ : Network.EvalCtx, ctx = ctx₀ ++ [.ite A B] ∧
      C = ctx₀.fill (.raise eff (.val v)) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [Network.EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [Network.EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Network.Frame.fill, Proc.ite.injEq, reduceCtorEq] at hEq
    exact ⟨ctx₀, by rw [hEq.2.1, hEq.2.2], hEq.1.symm⟩

/-- Signatures are identified by name (`WFEffSigs` keeps the names distinct). -/
theorem effSig_unique (hWFF : WFEffSigs FSig) {s1 s2 : Network.EffSig}
    (h1 : s1 ∈ FSig) (h2 : s2 ∈ FSig) (hn : s1.name = s2.name) : s1 = s2 := by
  obtain ⟨hNodup, -⟩ := hWFF
  have := List.inj_on_of_nodup_map hNodup h1 h2 hn
  exact this

/-- The value of a raise sitting in an evaluation context types at its signature's
argument type. -/
theorem raise_val_typed_sig (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {sig : Network.EffSig} (hSig : sig ∈ FSig) {eff : Effect} (hName : sig.name = eff.name)
    {Γ : Network.TyCtx} {ctx : Network.EvalCtx} {v : Network.Val} {τ : Ty} {ē : List Effect}
    (h : Network.TypedN FSig D Θ Γ (ctx.fill (.raise eff (.val v))) τ ē) :
    Network.TypedN FSig D Θ Γ (.val v) (Network.substPNamesTy sig.params eff.params sig.argType)
      [] := by
  obtain ⟨τh, ēh, -, hA⟩ := Network.lem_effectsToContexts FSig D hWFF hWFD Θ Γ ctx τ ē _ h
  obtain ⟨s, hs, hn, -, -, -, -, hv, -⟩ := Network.lem_inv_raise FSig D hWFF Θ Γ eff _ τh ēh hA
  obtain rfl := effSig_unique hWFF hs hSig (hn.trans hName.symm)
  exact hv

def RaiseInvConcl (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx)
    (sig : Network.EffSig) (eff : Effect) (τ : Ty) (ē : List Effect)
    (A : Proc) (ctx : Network.EvalCtx) (v : Network.Val) : Prop :=
  ∃ (ctx₀ : Network.EvalCtx) (v₀ : Network.Val),
    A = ctx₀.fill (.raise eff (.val v₀)) ∧
    eff ∉ ctx₀.boundHandlers ∧
    ParRed FSig D Θ [] (Network.substPNamesTy sig.params eff.params sig.argType) []
      (.val v₀) (.val v) ∧
    ∀ (τret : Ty),
      (∀ (τh : Ty) (ēh : List Effect),
        Network.TypedN FSig D Θ [] (.raise eff (.val v₀)) τh ēh →
        Network.TypedN FSig D Θ (τret :: []) (.val (.var 0)) τh []) →
      ParRed FSig D Θ (τret :: []) τ ē
        ((Network.shiftEvalCtx 0 1 ctx₀).fill (.val (.var 0)))
        ((Network.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))

theorem ParRedInt.raise_inv (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {sig : Network.EffSig} (hSig : sig ∈ FSig) {eff : Effect} (hName : sig.name = eff.name)
    {τ : Ty} {ē : List Effect} {A B : Proc}
    (h : ParRedInt FSig D Θ [] τ ē A B) :
    ∀ {ctx : Network.EvalCtx} {v : Network.Val},
      B = ctx.fill (.raise eff (.val v)) →
      eff ∉ ctx.boundHandlers →
      RaiseInvConcl FSig D Θ sig eff τ ē A ctx v := by
  induction h with
  | val τ' ē' u u' _ =>
      intro ctx v hEq _
      exact absurd hEq.symm (Network.EvalCtx.fill_raise_ne_val ctx _ _ _)
  | choose p l A A' τ' ē' hp hPar =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_select
  | offer p brs brs' τ' ē' hp hNe hLbl hBrs =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_offer
  | mu τk τ' ē' q brs brs' _ _ _ _ _ _ =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_mu
  | muBot τk τ' ē' _ _ _ =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_mu
  | call f ps qs τ' ē' body hD hLen hNodup hΘ =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_call
  | ann τ' ē' X X₁ X' hX hX₁ hE _ ih =>
      -- retyping on the way in: take the raise apart on the source by erasure
      intro ctx v hEq hNB
      obtain ⟨ctx₁, v₁, rfl, hNB₁, hval, hcont⟩ := ih hEq hNB
      rw [Network.eraseProc_ctx_fill] at hE
      obtain ⟨ctx₀, R, rfl, hctx, hR⟩ := Network.eraseProc_eq_ctx_fill ctx₁ hE
      simp only [Network.eraseProc] at hR
      obtain ⟨B₀, rfl, hB₀⟩ := Network.eraseProc_eq_raise hR
      obtain ⟨v₀, rfl, hv₀⟩ := Network.eraseProc_eq_val hB₀
      obtain ⟨-, -, -, hconv, -⟩ := raise_retype_typed hWFF hWFD hX hX₁
      refine ⟨ctx₀, v₀, rfl, by rw [Network.boundHandlers_of_eraseCtx hctx]; exact hNB₁, ?_, ?_⟩
      · exact .ann _ _ _ _ _ _ (raise_val_typed_sig hWFF hWFD hSig hName hX)
          (raise_val_typed_sig hWFF hWFD hSig hName hX₁)
          (by simp [Network.eraseProc, hv₀]) hval
      · intro τret hFill
        have hFill₁ : ∀ (τh : Ty) (ēh : List Effect),
            Network.TypedN FSig D Θ [] (.raise eff (.val v₁)) τh ēh →
            Network.TypedN FSig D Θ (τret :: []) (.val (.var 0)) τh [] :=
          fun τh ēh h => hFill τh ēh (hconv τh ēh h)
        exact .ann _ _ _ _ _ _ (raise_fill_typed hWFF hWFD hX hFill)
          (raise_fill_typed hWFF hWFD hX₁ hFill₁)
          (by rw [Network.eraseProc_ctx_fill, Network.eraseProc_ctx_fill, Network.eraseCtx_shift,
                Network.eraseCtx_shift, hctx])
          (hcont τret hFill₁)
  | sub A' B' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      intro ctx v hEq hNB
      obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hEq hNB
      exact ⟨ctx₀, v₀, hA, hNB₀, hval,
        fun τret hFill => .sub _ _ _ τ₁ τ₂ ē₁ ē₂ (hcont τret hFill) hT hE⟩
  | appL P1 P1' P2 P2' τ' τ'' ē' hNV hInt hPar2 ih =>
      intro ctx v hEq hNB
      have hNV' : ¬ IsVal P1' := fun hv => hNV (hInt.isVal_iff.mpr hv)
      obtain ⟨ctx₁, rfl, hP1'⟩ := Network.EvalCtx.fill_raise_frame_shape
        (Fr := Network.Frame.appL P2') (X := P1')
        (fun w hw => hNV' (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
      have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hP1' hNB₁
      refine ⟨ctx₀ ++ [.appL P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · simp [Network.EvalCtx.boundHandlers] at h2
      · intro τret hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        exact .app _ _ _ _ _ τ' τ'' ē' (hcont τret hFill)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hPar2)
  | appR P1 P1' P2 P2' τ' τ'' ē' hInt1 hInt2 ih1 ih2 =>
      intro ctx v hEq hNB
      by_cases hV : IsVal P1'
      · -- the function is a value, so the raise sits in the argument
        match P1', hV with
        | .val u', _ =>
            obtain ⟨ctx₁, rfl, hP2'⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
            have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih2 hP2' hNB₁
            have hP1val : IsVal P1 := hInt1.isVal_iff.mpr (by simp [IsVal])
            match P1, hP1val with
            | .val u, _ =>
                refine ⟨ctx₀ ++ [.appR u], v₀,
                  by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
                · intro hm
                  rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                  · exact hNB₀ h1
                  · simp [Network.EvalCtx.boundHandlers] at h2
                · intro τret hFill
                  rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                    Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
                  simp only [Network.shiftFrame, Network.Frame.fill]
                  exact .app _ _ _ _ _ τ' τ'' ē'
                    (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hInt1.toPar)
                    (hcont τret hFill)
      · -- the function is not a value: the raise is there
        obtain ⟨ctx₁, rfl, hP1'⟩ := Network.EvalCtx.fill_raise_frame_shape
          (Fr := Network.Frame.appL P2') (X := P1')
          (fun w hw => hV (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
        have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih1 hP1' hNB₁
        refine ⟨ctx₀ ++ [.appL P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB₀ h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · intro τret hFill
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .app _ _ _ _ _ τ' τ'' ē' (hcont τret hFill)
            (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hInt2.toPar)
  | ite Pc Pc' P1 P1' P2 P2' τ' ē' hIntC hPar1 hPar2 ihc =>
      intro ctx v hEq hNB
      obtain ⟨ctx₁, rfl, hPc'⟩ := EvalCtx.fill_raise_ite_shape hEq.symm
      have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ihc hPc' hNB₁
      refine ⟨ctx₀ ++ [.ite P1 P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · simp [Network.EvalCtx.boundHandlers] at h2
      · intro τret hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        exact .ite _ _ _ _ _ _ _ τ' ē' (hcont τret hFill)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hPar1)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hPar2)
  | handle qs A' B' eff' tx tk tr eb eb' rb rb' τ' ē' sig' hSig' hName' hPs hLen hNodup
      hTx hTk hΘ hEff hRet hIntBody ihBody =>
      intro ctx v hEq hNB
      obtain ⟨ctx₁, rfl, hB'⟩ := Network.EvalCtx.fill_raise_handle_shape hEq.symm
      have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ihBody hB' hNB₁
      refine ⟨ctx₀ ++ [.handle (.mk eff' tx tk eb tr rb)], v₀,
        by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · -- the handler's own effect is not `eff`, since it is not caught in `ctx`
          refine hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inr ?_))
          simpa [Network.EvalCtx.boundHandlers, Network.Handler.eff] using h2
      · intro τret hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill, Network.shiftHandler]
        exact .handle _ qs _ _ eff' tx tk tr _ _ _ _ τ' ē' sig'
          hSig' hName' hPs hLen hNodup hTx hTk hΘ
          (by simpa using ParRed.shift (Γ₁ := [tk, tx]) (Δ := [τret]) hWFD hEff)
          (by simpa using ParRed.shift (Γ₁ := [tr]) (Δ := [τret]) hWFD hRet)
          (hcont τret hFill)
  | raise sig' eff' A' B' hSig' hName' hLen hNodup hPs hInt ih =>
      intro ctx v hEq hNB
      rcases Network.EvalCtx.fill_raise_raise_shape hEq.symm with ⟨rfl, rfl, hB'⟩ | ⟨ctx₁, rfl, hB'⟩
      · -- the tracked raise IS this one
        have hAval : IsVal A' := hInt.isVal_iff.mpr (by rw [hB']; simp [IsVal])
        match A', hAval with
        | .val v₀, _ =>
            have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
            subst hsig
            refine ⟨[], v₀, rfl, by simp [Network.EvalCtx.boundHandlers], ?_, ?_⟩
            · exact hB' ▸ hInt.toPar
            · intro τret hFill
              -- both contexts are empty: the filler relates to itself
              have hParA := ParRed.raise (FSig := FSig) (D := D) (Θ := Θ) []
                sig' eff' (.val v₀) B' hSig' hName' hLen hNodup hPs hInt.toPar
              have hVar := hFill _ _ (hParA.typed_left hWFF hWFD)
              simp only [Network.shiftEvalCtx, List.map_nil, Network.EvalCtx.fill_nil]
              refine .sub _ _ _ _ _ [] _ (ParRed.refl hVar)
                (Network.TySub.refl Θ _ ?_) ⟨List.nil_subset _, ?_⟩
              · exact (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ hVar).1
              · simpa [Network.pnEffRow, Network.pnEff] using hPs
      · -- the tracked raise is inside this raise's argument
        have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hB' hNB₁
        refine ⟨ctx₀ ++ [.raise eff'], v₀,
          by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB₀ h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · intro τret hFill
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .raise _ sig' eff' _ _ hSig' hName' hLen hNodup hPs (hcont τret hFill)
  | step τ' ē' X X₁ X' hX hNC hRest ih =>
      intro ctx v hEq hNB
      obtain ⟨ctx₁, v₁, hX₁, hNB₁, hval, hcont⟩ := ih hEq hNB
      cases hNC with
      | prune q brs brs' hSub hNe => exact absurd hX₁.symm Network.EvalCtx.fill_raise_ne_offer
      | muUnfold tk q brs =>
          simp only [Network.substProc] at hX₁
          exact absurd hX₁.symm Network.EvalCtx.fill_raise_ne_offer
      | botLam => exact absurd hX₁.symm (Network.EvalCtx.fill_raise_ne_val ctx₁ _ _ _)
      | botVar _ _ => exact absurd hX₁.symm (Network.EvalCtx.fill_raise_ne_val ctx₁ _ _ _)
      | bottom Q =>
          obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hX₁.symm
          refine ⟨ctx₂ ++ [.appR .bot], v₁,
            by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, ?_, hval, ?_⟩
          · intro hm
            rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
            · exact hNB₁ ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl h1))
            · simp [Network.EvalCtx.boundHandlers] at h2
          · intro τret hFill
            have hT : Network.TypedN FSig D Θ (τret :: [])
                ((Network.shiftEvalCtx 0 1 (ctx₂ ++ [Network.Frame.appR .bot])).fill
                  (.val (.var 0))) τ' ē' := by
              refine raise_fill_typed hWFF hWFD ?_ hFill
              rw [Network.EvalCtx.fill_snoc, ← hQ]
              exact hX
            refine .step _ τ' ē' _ _ _ hT ?_ (hcont τret hFill)
            rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc,
              Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
            exact .bottom _
      | narrow τ₀ τ'' B Q hs hp hSide =>
          -- the `(λ x:τ''. B) •` frame came from `(λ x:τ₀. B) •`; the raise is untouched
          obtain ⟨ē'', hSub'', hQty⟩ := hSide
          obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hX₁.symm
          refine ⟨ctx₂ ++ [.appR (.lam τ₀ B)], v₁,
            by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, ?_, hval, ?_⟩
          · intro hm
            rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
            · exact hNB₁ ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl h1))
            · simp [Network.EvalCtx.boundHandlers] at h2
          · intro τret hFill
            have hT : Network.TypedN FSig D Θ (τret :: [])
                ((Network.shiftEvalCtx 0 1 (ctx₂ ++ [Network.Frame.appR (.lam τ₀ B)])).fill
                  (.val (.var 0))) τ' ē' := by
              refine raise_fill_typed hWFF hWFD ?_ hFill
              rw [Network.EvalCtx.fill_snoc, ← hQ]
              exact hX
            have hTside : Network.TypedN FSig D Θ (τret :: [])
                ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0))) τ'' ē'' :=
              raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
            refine .step _ τ' ē' _ _ _ hT ?_ (hcont τret hFill)
            rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc,
              Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
            exact .narrow _ _ _ _ hs hp ⟨ē'', hSub'', hTside⟩
      | handleRet Q hd hSide =>
          -- mirror of the `bottom` case: the `(λ x:τ_r. P_ret) •` frame came from a
          -- `handle` frame, and the raise is untouched
          obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide
          obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hX₁.symm
          have hNB₂ : eff ∉ ctx₂.boundHandlers := fun hm =>
            hNB₁ ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
          have hEffNe : eff ≠ hd.eff := fun hEq' =>
            hNotIn (hEq' ▸ raise_in_effRow hWFF hWFD ctx₂ eff v₁ hNB₂ (by rw [hQ] at hQty; exact hQty))
          refine ⟨ctx₂ ++ [.handle hd], v₁,
            by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, ?_, hval, ?_⟩
          · intro hm
            rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
            · exact hNB₂ h1
            · simp only [Network.EvalCtx.boundHandlers, List.mem_singleton] at h2
              exact hEffNe h2
          · intro τret hFill
            have hT : Network.TypedN FSig D Θ (τret :: [])
                ((Network.shiftEvalCtx 0 1 (ctx₂ ++ [Network.Frame.handle hd])).fill
                  (.val (.var 0))) τ' ē' := by
              refine raise_fill_typed hWFF hWFD ?_ hFill
              rw [Network.EvalCtx.fill_snoc, ← hQ]
              exact hX
            have hTside : Network.TypedN FSig D Θ (τret :: [])
                ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0)))
                hd.retVarTy ē'' :=
              raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
            refine .step _ τ' ē' _ _ _ hT ?_ (hcont τret hFill)
            rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc,
              Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
            have := ProphecyRed.handleRet (FSig := FSig) (D := D) (Θ := Θ) (Γ := [τret])
              (ē := ē') ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0)))
              (Network.shiftHandler 0 1 hd)
              ⟨ē'', hSub'', by
                  cases hd with
                  | mk e tx tk be tr br =>
                      simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn,
                by
                  cases hd with
                  | mk e tx tk be tr br =>
                      simpa [Network.shiftHandler, Network.Handler.retVarTy] using hTside⟩
            cases hd with
            | mk e tx tk be tr br =>
                simpa [Network.shiftHandler, Network.Handler.retVarTy, Network.Handler.retBody]
                  using this
      | commute Fr B0 R hSide =>
          cases B0 with
          | select p l =>
              exact absurd hX₁.symm (by
                simpa [DegenerateFrame.fill, DegenerateFrame.binderCount,
                  Network.shiftFrame_zero] using Network.EvalCtx.fill_raise_ne_select)
          | offer p l =>
              exact absurd hX₁.symm (by
                simpa [DegenerateFrame.fill, DegenerateFrame.binderCount,
                  Network.shiftFrame_zero] using Network.EvalCtx.fill_raise_ne_offer)
          | lamapp t Q =>
              simp only [DegenerateFrame.fill, DegenerateFrame.binderCount] at hX₁
              obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hX₁.symm
              have hNB₂ : eff ∉ ctx₂.boundHandlers := fun hm =>
                hNB₁ ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
              refine ⟨ctx₂ ++ [.appR (.lam t R)] ++ [Fr], v₁, ?_, ?_, hval, ?_⟩
              · rw [Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc, ← hQ]; rfl
              · intro hm
                rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                · rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp h1 with h3 | h4
                  · exact hNB₂ h3
                  · simp [Network.EvalCtx.boundHandlers] at h4
                · -- `Fr` cannot be a handler for `eff`: the side condition types
                  -- the argument without it, but the argument raises it
                  cases Fr with
                  | handle h₀ =>
                      obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide h₀ rfl t Q rfl
                      have hIn : eff ∈ ē'' :=
                        raise_in_effRow hWFF hWFD ctx₂ eff v₁ hNB₂ (by rw [hQ] at hQty; exact hQty)
                      simp only [Network.EvalCtx.boundHandlers, List.mem_singleton] at h2
                      exact hNotIn (h2 ▸ hIn)
                  | appL _ => simp [Network.EvalCtx.boundHandlers] at h2
                  | appR _ => simp [Network.EvalCtx.boundHandlers] at h2
                  | ite _ _ => simp [Network.EvalCtx.boundHandlers] at h2
                  | raise _ => simp [Network.EvalCtx.boundHandlers] at h2
              · intro τret hFill
                -- the same `commute`, one binder deeper (cf. raise_prophecy_converse_aux)
                have hT : Network.TypedN FSig D Θ (τret :: [])
                    ((Network.shiftEvalCtx 0 1
                      (ctx₂ ++ [Network.Frame.appR (.lam t R)] ++ [Fr])).fill
                        (.val (.var 0))) τ' ē' := by
                  refine raise_fill_typed hWFF hWFD ?_ hFill
                  rw [Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc, ← hQ]
                  exact hX
                have hSC : Network.shiftProc 1 1 ((Network.shiftFrame 0 1 Fr).fill R)
                    = (Network.shiftFrame 0 1 (Network.shiftFrame 0 1 Fr)).fill
                        (Network.shiftProc 1 1 R) := by
                  rw [Network.shiftProc_frame_fill]
                  have hC := Network.shift_comm_frame 0 1 1 0 Fr
                  simp only [Nat.zero_add, Nat.add_zero] at hC
                  rw [hC]
              -- the same `commute`, one binder deeper
                have hCom : ProphecyRed FSig D Θ [τret] ē'
                    ((Network.shiftFrame 0 1 Fr).fill
                      ((DegenerateFrame.lamapp t
                        ((Network.shiftEvalCtx 0 1 ctx₂).fill (.val (.var 0)))).fill
                          (Network.shiftProc 1 1 R)))
                    ((DegenerateFrame.lamapp t
                      ((Network.shiftEvalCtx 0 1 ctx₂).fill (.val (.var 0)))).fill
                        ((Network.shiftFrame 0 1 (Network.shiftFrame 0 1 Fr)).fill
                          (Network.shiftProc 1 1 R))) := by
                  refine ProphecyRed.commute (Network.shiftFrame 0 1 Fr)
                    (DegenerateFrame.lamapp t
                      ((Network.shiftEvalCtx 0 1 ctx₂).fill (.val (.var 0))))
                    (Network.shiftProc 1 1 R) ?_
                  rintro h hFrEq t' Q' hBEq
                  simp only [DegenerateFrame.lamapp.injEq] at hBEq
                  obtain ⟨rfl, rfl⟩ := hBEq
                  cases Fr with
                  | handle h₀ =>
                      simp only [Network.shiftFrame, Network.Frame.handle.injEq] at hFrEq
                      subst hFrEq
                      obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide h₀ rfl t Q rfl
                      refine ⟨ē'', hSub'', ?_, ?_⟩
                      · cases h₀ with
                        | mk e tx tk be tr br =>
                            simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn
                      · exact raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
                  | appL _ => simp [Network.shiftFrame] at hFrEq
                  | appR _ => simp [Network.shiftFrame] at hFrEq
                  | ite _ _ => simp [Network.shiftFrame] at hFrEq
                  | raise _ => simp [Network.shiftFrame] at hFrEq
                refine .step _ τ' ē' _ _ _ hT ?_ (hcont τret hFill)
                simp only [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
                -- both sides reduce to the `commute` instance once the concrete
                -- frames are unfolded; `hSC` is the only non-definitional step
                show ProphecyRed FSig D Θ [τret] ē'
                    ((Network.shiftFrame 0 1 Fr).fill
                      (Proc.app (Proc.val (Network.Val.lam t (Network.shiftProc 1 1 R)))
                        ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0)))))
                    (Proc.app (Proc.val (Network.Val.lam t
                        (Network.shiftProc 1 1 ((Network.shiftFrame 0 1 Fr).fill R))))
                      ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0))))
                rw [hSC]
                exact hCom

-- ─── Lemma 7: postponement ──────────────────────────────────────────────────
--
-- If an internal parallel step is followed by a real step, the real step can be
-- done FIRST, and what is left is a single parallel step.  "A single one" is the
-- whole point: it is what lets bifurcation (Lemma 9) induct on the length of a
-- `⇛*` chain without the chain growing.
--
-- Stated for silent steps, which is what Corollary 8 and Lemma 9 consume.  The
-- labelled version is what the final completeness argument will push through a
-- `com`/`sel` step; it is the same case analysis, but its conclusion needs the
-- target to be typable (Gap 1 — a `recv` may return a constant of any type), so
-- it belongs with that argument rather than here.
--
-- Every congruence case is proved.  Two root-contraction cases remain, both
-- needing machinery Crary's proof has no analogue of:
--
--  * `appR` with both sides already values — (p-app), (fix) and (p-bot).  Needs
--    inversions for `ParRed` into a value, in the style of `val_target_const`
--    below (if the target is `λ t. body'` the source is `λ t. body` with
--    `body ⇛ body'`; `ProphecyRed.from_val` pins down the only root rule
--    available on a value).  The β and fix sub-cases then close with
--    `ParRed.subst`, which is what Crary's Lemma 5 is for, and (p-bot) with the
--    `⊥`-typing argument `ncStep_postpone` already uses.
--
--  * `handle` whose body is a raise configuration, i.e. the (p-handle) step.
--    Needs a parallel-step version of `raise_prophecy_converse`: from
--    `A ⇛ᵢₙₜ ℰ[raise_F v]` recover `A = ℰ₀[raise_F v₀]` with `v₀ ⇛ v` and
--    `ℰ₀[y] ⇛ ℰ[y]`.  The single-step version is proved (Prophecy/Substitution),
--    but its continuation clause produces `⇝*`, and postponement needs ONE
--    parallel step, so it has to be redone at `ParRed`.  This is the largest
--    remaining piece of the bifurcation argument.  (p-return) in the same case
--    needs only the value inversion.

theorem ParRedInt.postpone (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P Q R : Proc}
    (h : ParRedInt FSig D Θ [] τ ē P Q)
    (hStep : SilentStep FSig D Q R) :
    ∃ Y, SilentStep FSig D P Y ∧ ParRed FSig D Θ [] τ ē Y R := by
  induction h generalizing R with
  | step τ' ē' A A₁ A' hA hNC _ ih =>
      -- the root rule commutes with the real step (Lemma R), and what is left of
      -- it is again a root rule
      obtain ⟨Y₁, hA₁Y₁, hPar⟩ := ih hStep
      obtain ⟨Y, hAY, hcase⟩ := ncStep_postpone hWFF hWFD hA hNC hA₁Y₁
      refine ⟨Y, hAY, ?_⟩
      rcases hcase with rfl | hNC'
      · exact hPar
      · exact .step [] τ' ē' Y Y₁ R
          (Network.procStep_preservation FSig D hWFF hWFD Θ [] A Y τ' ē' hA hAY)
          hNC'.toRed hPar
  | ann τ' ē' A A₁ A' hA hA₁ hE _ ih =>
      -- retyping commutes with the real step: the source runs in lockstep
      obtain ⟨Y₁, hA₁Y₁, hPar⟩ := ih hStep
      obtain ⟨Y, hAY, hYE⟩ := Network.ProcStep.erase_lockstep hE hA₁Y₁
      exact ⟨Y, hAY, .ann [] τ' ē' Y Y₁ R
        (Network.procStep_preservation FSig D hWFF hWFD Θ [] A Y τ' ē' hA hAY)
        (Network.procStep_preservation FSig D hWFF hWFD Θ [] A₁ Y₁ τ' ē' hA₁ hA₁Y₁) hYE hPar⟩
  | val τ' ē' v v' _ =>
      exact absurd hStep (fun hs => ProcStep.source_not_isVal hs (by simp [IsVal]))
  | appL P1 P1' P2 P2' τ' τ'' ē' hNV hInt hPar2 ih =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hVal⟩ |
        ⟨hRed, hVal, -⟩
      · obtain ⟨Y1, hY1, hParY⟩ := ih hA₁
        refine ⟨.app Y1 P2, ?_, .app [] Y1 A₁ P2 P2' τ' τ'' ē' hParY hPar2⟩
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
  | appR P1 P1' P2 P2' τ' τ'' ē' hInt1 hInt2 ih1 ih2 =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hVal⟩ |
        ⟨hRed, hVal1, hVal2⟩
      · obtain ⟨Y1, hY1, hParY⟩ := ih1 hA₁
        refine ⟨.app Y1 P2, ?_, .app [] Y1 A₁ P2 P2' τ' τ'' ē' hParY hInt2.toPar⟩
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
      · -- the function side is a value on both ends, so the step is in the argument
        obtain ⟨Y2, hY2, hParY⟩ := ih2 hB₁
        have hP1val : IsVal P1 := hInt1.isVal_iff.mpr hVal
        match P1, hP1val with
        | .val u, _ =>
            refine ⟨.app (.val u) Y2, ?_, .app [] _ _ Y2 B₁ τ' τ'' ē' hInt1.toPar hParY⟩
            simpa [Network.Frame.fill] using
              Network.ProcStep.under_frame (Network.Frame.appR u) hY2
      · -- the root contraction: (p-app), (fix) or (p-bot)
        have hP1val : IsVal P1 := hInt1.isVal_iff.mpr hVal1
        have hP2val : IsVal P2 := hInt2.isVal_iff.mpr hVal2
        have hTy1 := hInt1.toPar.typed_left hWFF hWFD
        have hTy2 := hInt2.toPar.typed_left hWFF hWFD
        -- the argument's parallel step, re-indexed at the empty row
        have hArgNil : ParRed FSig D Θ [] τ' [] P2 P2' :=
          ParRed.effRow_nil_of_isVal hWFF hWFD hInt2.toPar hP2val
        match P1, hP1val, P2, hP2val with
        | .val u, _, .val w, _ =>
          cases hRed with
          | pApp ty body' v =>
              obtain ⟨t₀, B₀, body, τb, ēb, rfl, hB₀, -, hBody, hSubArr⟩ :=
                ParRed.val_target_lam hWFF hWFD hInt1.toPar
              obtain ⟨_t2, _e2, _t2', hEq, hDom, hCod, hEffSub⟩ :=
                Network.lem_TySub_inv_arrow_left hSubArr
              obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
              -- move the argument to the λ's own domain type
              have hvv : ParRed FSig D Θ [] ty [] (.val w) (.val v) :=
                .sub _ _ _ τ' ty [] [] hArgNil hDom ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
              have hv : Network.TypedN FSig D Θ [] (.val w) ty [] := hvv.typed_left hWFF hWFD
              refine ⟨Network.substProc 0 w B₀, .step _ _ [] .silent (.pApp t₀ B₀ w), ?_⟩
              have hsub : ParRed FSig D Θ [] τ'' ē' (Network.substProc 0 w body)
                  (Network.substProc 0 v body') :=
                .sub _ _ _ τb τ'' ēb ē' (ParRed.subst (Γ₁ := []) hWFD hv hvv hBody) hCod hEffSub
              -- the source's own λ may carry other annotations: retype first
              exact .ann _ τ'' ē' _ _ _
                (Network.procRed_preservation FSig D hWFF hWFD Θ [] _ _ τ'' ē'
                  (.app Θ [] _ _ τ' τ'' ē' hTy1 hTy2) (.pApp t₀ B₀ w))
                (hsub.typed_left hWFF hWFD)
                (Network.eraseProc_subst_congr rfl
                  (by simp only [Network.eraseVal, Network.Val.lam.injEq] at hB₀; exact hB₀.2))
                hsub
          | pFix tf ty body' v =>
              obtain ⟨tf₀, t₀, B₀, body, τb, ēb, rfl, rfl, hB₀, -, hBody, hFix, hSubArr⟩ :=
                ParRed.val_target_fix hWFF hWFD hInt1.toPar
              obtain ⟨_t2, _e2, _t2', hEq, hDom, hCod, hEffSub⟩ :=
                Network.lem_TySub_inv_arrow_left hSubArr
              obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
              have hvv : ParRed FSig D Θ [] ty [] (.val w) (.val v) :=
                .sub _ _ _ τ' ty [] [] hArgNil hDom ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
              have hv : Network.TypedN FSig D Θ [] (.val w) ty [] := hvv.typed_left hWFF hWFD
              have hvFix : Network.TypedN FSig D Θ [] (.val (.fix (.arrow ty ēb τb) ty body))
                  (.arrow ty ēb τb) [] := hFix.typed_left hWFF hWFD
              refine ⟨Network.substProc 0 w (Network.substProc 1 (.fix tf₀ t₀ B₀) B₀),
                .step _ _ [] .silent (.pFix tf₀ t₀ B₀ w), ?_⟩
              -- substitute the recursive value at index 1, then the argument at 0
              have hInner := ParRed.subst (Γ₁ := [ty]) hWFD hvFix hFix hBody
              simp only [List.length_cons, List.length_nil] at hInner
              have hOuter : ParRed FSig D Θ [] τ'' ē' _ _ :=
                .sub _ _ _ τb τ'' ēb ē' (ParRed.subst (Γ₁ := []) hWFD hv hvv hInner) hCod hEffSub
              exact .ann _ τ'' ē' _ _ _
                (Network.procRed_preservation FSig D hWFF hWFD Θ [] _ _ τ'' ē'
                  (.app Θ [] _ _ τ' τ'' ē' hTy1 hTy2) (.pFix tf₀ t₀ B₀ w))
                (hOuter.typed_left hWFF hWFD)
                (Network.eraseProc_subst_congr rfl
                  (Network.eraseProc_subst_congr hB₀
                    (by simp only [Network.eraseVal, Network.Val.fix.injEq] at hB₀; exact hB₀.2.2)))
                hOuter
          | pBot =>
              rcases ParRed.val_target_bot hInt1.toPar with rfl | rfl | ⟨i, -, hi⟩
              · -- the function is `⊥`: typing forces the argument to be `⊥` too
                have hDomBot : Network.TySub Θ τ' .bot :=
                  Network.lem_TySub_bot_domain τ' τ'' ē'
                    (Network.lem_inv_bot FSig D Θ [] _ _ hTy1) rfl
                have hwBot : Network.TypedN FSig D Θ [] (.val w) .bot [] :=
                  Network.lem_val_EffectFree FSig D Θ [] w .bot ē'
                    (.sub Θ [] _ τ' .bot ē' ē' hTy2 hDomBot
                      ⟨List.Subset.refl _, (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hTy2).2⟩)
                have hw : w = .bot := by
                  rcases Network.lem_val_bot hwBot with ⟨i, rfl⟩ | rfl
                  · exact absurd hwBot (fun hv => var_not_typed hv (by simp))
                  · rfl
                subst hw
                have hRty : Network.TypedN FSig D Θ [] (.val .bot) τ'' ē' :=
                  Network.procRed_preservation FSig D hWFF hWFD Θ [] _ _ τ'' ē'
                    (.app Θ [] _ _ τ' τ'' ē' hTy1 hTy2) .pBot
                exact ⟨.val .bot, .step _ _ [] .silent .pBot, ParRed.refl hRty⟩
              · -- the function is `λ x:⊥. ⊥`: β lands on `⊥` for any argument
                have hBeta : Network.ProcRed FSig D
                    (.app (.val (.lam .bot (.val .bot))) (.val w)) .silent (.val .bot) := by
                  simpa [Network.substProc, Network.substVal] using
                    Network.ProcRed.pApp (F := FSig) (D := D) .bot (.val .bot) w
                have hRty : Network.TypedN FSig D Θ [] (.val .bot) τ'' ē' :=
                  Network.procRed_preservation FSig D hWFF hWFD Θ [] _ _ τ'' ē'
                    (.app Θ [] _ _ τ' τ'' ē' hTy1 hTy2) hBeta
                exact ⟨.val .bot, .step _ _ [] .silent hBeta, ParRed.refl hRty⟩
              · simp at hi
  | ite Pc Pc' P1 P1' P2 P2' τ' ē' hIntC hPar1 hPar2 ihc =>
      rcases ProcStep.ite_decomp hStep with ⟨C₁, rfl, hC₁⟩ | ⟨hRed, hVal⟩
      · obtain ⟨Yc, hYc, hParY⟩ := ihc hC₁
        refine ⟨.ite Yc P1 P2, ?_, .ite [] Yc C₁ P1 P1' P2 P2' τ' ē' hParY hPar1 hPar2⟩
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.ite P1 P2) hYc
      · -- the condition is already a boolean constant on both ends
        have hPcVal : IsVal Pc := hIntC.isVal_iff.mpr hVal
        match Pc, hPcVal with
        | .val u, _ =>
            cases hRed with
            | pIfTrue Pt Pe =>
                have : u = .const (.bool true) := ParRed.val_target_const hIntC.toPar
                subst this
                exact ⟨P1, .step _ _ [] .silent (.pIfTrue P1 P2), hPar1⟩
            | pIfFalse Pt Pe =>
                have : u = .const (.bool false) := ParRed.val_target_const hIntC.toPar
                subst this
                exact ⟨P2, .step _ _ [] .silent (.pIfFalse P1 P2), hPar2⟩
  | choose p l A A' τ' ē' hp hPar =>
      exact absurd hStep (fun hs => ProcStep.select_silent_absurd hs)
  | offer p brs brs' τ' ē' hp hNe hLbl hBrs =>
      exact absurd hStep (fun hs => ProcStep.offer_silent_absurd hs)
  | mu τk τ' ē' q brs brs' _ _ _ _ _ _ =>
      exact absurd hStep (fun hs => ProcStep.mu_offer_silent_absurd hs)
  | muBot τk τ' ē' hk hPn hB =>
      -- `μk. ⊥ ↦ ⊥` is the same real step on both sides
      refine ⟨R, hStep, ParRed.refl ?_⟩
      exact Network.procStep_preservation FSig D hWFF hWFD Θ [] _ R _ _
        (.mu Θ [] τk τ' ē' _ hk hPn (by simp [Network.MuBody]) hB) hStep
  | call f ps qs τ' ē' body hD hLen hNodup hΘ =>
      refine ⟨R, hStep, ParRed.refl ?_⟩
      exact Network.procStep_preservation FSig D hWFF hWFD Θ [] _ R _ _
        (.call Θ [] f ps qs τ' ē' body hD hLen hNodup hΘ) hStep
  | handle qs A A' eff tx tk tr eb eb' rb rb' τ' ē' sig
      hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet hIntBody ihBody =>
      rcases ProcStep.handle_decomp hStep with ⟨A₁, rfl, hA₁⟩ | hRed
      · obtain ⟨Y, hY, hParY⟩ := ihBody hA₁
        refine ⟨.handle Y (.mk eff tx tk eb tr rb), ?_, ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.handle (.mk eff tx tk eb tr rb)) hY
        · exact .handle [] qs Y A₁ eff tx tk tr eb eb' rb rb' τ' ē' sig
            hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet hParY
      · cases hRed with
        | pReturn hd v =>
            -- (p-return): the handled body is a value on both ends
            have hAval : IsVal A := hIntBody.isVal_iff.mpr (by simp [IsVal])
            match A, hAval with
            | .val v₀, _ =>
                have hvv : ParRed FSig D Θ [] tr [] (.val v₀) (.val v) :=
                  ParRed.effRow_nil_of_isVal hWFF hWFD hIntBody.toPar (by simp [IsVal])
                have hv : Network.TypedN FSig D Θ [] (.val v₀) tr [] := hvv.typed_left hWFF hWFD
                refine ⟨Network.substProc 0 v₀ rb, .step _ _ [] .silent (.pReturn _ v₀), ?_⟩
                exact ParRed.subst (Γ₁ := []) hWFD hv hvv hRet
        | pHandle ctx hd v sigR hNotBound hSigR hNameR =>
            -- (p-handle): the body is a raise configuration, so by the parallel
            -- raise inversion the source is one too
            obtain ⟨ctx₀, v₀, hAeq, hNB₀, hval, hcont⟩ :=
              ParRedInt.raise_inv hWFF hWFD hSigR hNameR hIntBody rfl hNotBound
            subst hAeq
            have hsig : sigR = sig := effSig_unique hWFF hSigR hSig (hNameR.trans hName.symm)
            subst hsig
            -- put the handler's annotations in canonical form, so that `tk`
            -- inside the handler and `tk` as an index stay in step
            subst hPs; subst hTx; subst hTk
            -- `#0` types at whatever the raise's continuation expects
            have hFill : ∀ (τh : Ty) (ēh : List Effect),
                Network.TypedN FSig D Θ [] (.raise eff (.val v₀)) τh ēh →
                Network.TypedN FSig D Θ
                  [Network.substPNamesTy sigR.params eff.params sigR.retType]
                  (.val (.var 0)) τh [] := by
              intro τh ēh hTy
              obtain ⟨sig'', hSig'', hName'', hLen'', hNodup'', hPs'', -, -, hSubRet⟩ :=
                Network.lem_inv_raise FSig D hWFF Θ [] eff _ τh ēh hTy
              have hsig'' : sig'' = sigR :=
                effSig_unique hWFF hSig'' hSigR (hName''.trans hNameR.symm)
              rw [hsig''] at hSubRet hLen''
              refine .sub Θ _ _ _ τh [] [] (.var Θ _ 0 _ rfl ?_) hSubRet
                ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
              have hWFsig := hWFF.2 sigR hSigR
              exact (Network.lem_procsub_in_ty sigR.params eff.params sigR.retType
                hLen''.symm hWFsig.2.2).trans hPs''
            refine ⟨_, .step _ _ [] .silent
              (Network.ProcRed.pHandle ctx₀
                (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                  (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ')
                  eb tr rb) v₀ sigR hNB₀ hSigR hNameR), ?_⟩
            -- substitute the raised value, then the continuation
            have hInner := ParRed.subst
              (Γ₁ := [.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ'])
              hWFD (hval.typed_left hWFF hWFD) hval hEff
            simp only [List.length_cons, List.length_nil] at hInner
            have hPnArrow : Network.pnTy
                (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ') ⊆ Θ := by
              have hb := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ eb τ' ē'
                (hEff.typed_left hWFF hWFD)
              have hWFsig := hWFF.2 sigR hSigR
              have hret : Network.pnTy
                  (Network.substPNamesTy sigR.params eff.params sigR.retType) ⊆ Θ :=
                (Network.lem_procsub_in_ty sigR.params eff.params sigR.retType hLen
                  hWFsig.2.2).trans hΘ
              exact Finset.union_subset (Finset.union_subset hret hb.1) hb.2
            have hvvCont : ParRed FSig D Θ []
                (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ') []
                (.val (.lam (Network.substPNamesTy sigR.params eff.params sigR.retType)
                  (.handle ((Network.shiftEvalCtx 0 1 ctx₀).fill (.val (.var 0)))
                    (Network.shiftHandler 0 1
                      (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                        (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ')
                        eb tr rb)))))
                (.val (.lam (Network.substPNamesTy sigR.params eff.params sigR.retType)
                  (.handle ((Network.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
                    (Network.shiftHandler 0 1
                      (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                        (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ')
                        eb' tr rb'))))) := by
              refine .abs _ _ τ' ē' _ _ ?_ hPnArrow
              simp only [Network.shiftHandler]
              refine .handle _ sigR.params _ _ eff _ _ tr _ _ _ _ τ' ē' sigR
                hSigR hNameR rfl hLen hNodup rfl rfl hΘ ?_ ?_ (hcont _ hFill)
              · have := ParRed.shift (FSig := FSig) (D := D) (Θ := Θ)
                  (Γ₁ := [.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ',
                    Network.substPNamesTy sigR.params eff.params sigR.argType])
                  (Δ := [Network.substPNamesTy sigR.params eff.params sigR.retType])
                  (Γ := []) hWFD hEff
                simpa using this
              · have := ParRed.shift (FSig := FSig) (D := D) (Θ := Θ) (Γ₁ := [tr])
                  (Δ := [Network.substPNamesTy sigR.params eff.params sigR.retType])
                  (Γ := []) hWFD hRet
                simpa using this
            exact ParRed.subst (Γ₁ := []) hWFD (hvvCont.typed_left hWFF hWFD) hvvCont hInner
  | raise sig eff A A' hSig hName hLen hNodup hPs hInt ih =>
      obtain ⟨A₁, rfl, hA₁⟩ := ProcStep.raise_decomp hStep
      obtain ⟨Y, hY, hParY⟩ := ih hA₁
      refine ⟨.raise eff Y, ?_, .raise [] sig eff Y A₁ hSig hName hLen hNodup hPs hParY⟩
      simpa [Network.Frame.fill] using
        Network.ProcStep.under_frame (Network.Frame.raise eff) hY
  | sub A A' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      obtain ⟨Y, hY, hParY⟩ := ih hStep
      exact ⟨Y, hY, .sub [] Y R τ₁ τ₂ ē₁ ē₂ hParY hT hE⟩

-- ─── Corollary 8 and Lemma 9 (bifurcation) ──────────────────────────────────

/-- Postponement, with the leftover put back into internal form by Lemma 6. -/
theorem ParRedInt.postpone_int (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P Q R : Proc}
    (h : ParRedInt FSig D Θ [] τ ē P Q)
    (hStep : SilentStep FSig D Q R) :
    ∃ Y, SilentStar FSig D P Y ∧ ParRedInt FSig D Θ [] τ ē Y R := by
  obtain ⟨Y₀, hPY₀, hPar⟩ := h.postpone hWFF hWFD hStep
  obtain ⟨-, S, hStar, hInt⟩ := hPar.toStrong hWFF hWFD rfl
  exact ⟨S, (Relation.ReflTransGen.single hPY₀).trans hStar, hInt⟩

/-- …along a whole evaluation sequence. -/
theorem ParRedInt.postpone_star (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P Q R : Proc}
    (h : ParRedInt FSig D Θ [] τ ē P Q)
    (hStar : SilentStar FSig D Q R) :
    ∃ Y, SilentStar FSig D P Y ∧ ParRedInt FSig D Θ [] τ ē Y R := by
  induction hStar generalizing P with
  | refl => exact ⟨P, .refl, h⟩
  | @tail B C _ hstep ih =>
      obtain ⟨Y, hPY, hInt⟩ := ih h
      obtain ⟨Z, hYZ, hIntZ⟩ := hInt.postpone_int hWFF hWFD hstep
      exact ⟨Z, hPY.trans hYZ, hIntZ⟩

abbrev ParStar (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx)
    (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) : Proc → Proc → Prop :=
  Relation.ReflTransGen (ParRed FSig D Θ Γ τ ē)

abbrev ParIntStar (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx)
    (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) : Proc → Proc → Prop :=
  Relation.ReflTransGen (ParRedInt FSig D Θ Γ τ ē)

/-- **Lemma 9 (Bifurcation).**  A parallel-reduction sequence can be rearranged
into real evaluation steps followed by internal steps only.  This is what the
network-level completeness argument runs on: once the chain `𝒩 ⇝* ⟦M⟧` is in
this shape, pushing it past a real step never turns a prophecy step into a real
one, so the induction on chain length terminates. -/
theorem ParStar.bifurcate (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P Q : Proc}
    (h : ParStar FSig D Θ [] τ ē P Q) :
    ∃ S, SilentStar FSig D P S ∧ ParIntStar FSig D Θ [] τ ē S Q := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Q, .refl, .refl⟩
  | @head A B hAB _ ih =>
      -- `A ⇛ B ⇛* Q`: split the first step by Lemma 6, then push its internal
      -- remainder past the evaluation steps the tail starts with
      obtain ⟨S, hBS, hIntStar⟩ := ih
      obtain ⟨-, S₀, hAS₀, hInt₀⟩ := hAB.toStrong hWFF hWFD rfl
      obtain ⟨S₁, hS₀S₁, hIntS₁⟩ := hInt₀.postpone_star hWFF hWFD hBS
      exact ⟨S₁, hAS₀.trans hS₀S₁, .head hIntS₁ hIntStar⟩

end Prophecy

end Choreff
