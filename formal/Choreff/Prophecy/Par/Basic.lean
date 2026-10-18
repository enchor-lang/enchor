import Choreff.Prophecy.Substitution

/-!
# Parallel prophecy reduction

`ParRed`, typed parallel prophecy reduction: reflexivity, typing, `ParRed.toStar` (`⇛ ⊆ ⇝*`), shifting and `ParRed.subst` (Crary's Lemma 1).
-/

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
-- typed), `prune` and `bottom` with parallel-reducing subterms — and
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

open Network (Proc Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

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

  | appBot (Γ : Network.TyCtx) (P1 P1' P2 P2' : Proc) (ē : List Effect) :
      ParRed FSig D Θ Γ .bot ē P1 P1' →
      ParRed FSig D Θ Γ .bot ē P2 P2' →
      ParRed FSig D Θ Γ .bot ē (.app P1 P2) (.app P1' P2')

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
      ParRed FSig D Θ Γ (Network.substPNamesTy qs ps τ) (Network.substPNamesEffSet qs ps ē)
        (.call f ps) (.call f ps)

  | handle (Γ : Network.TyCtx) (P P' : Proc)
           (eff : Effect) (tx tk tr : Ty) (eb eb' rb rb' : Proc)
           (τ : Ty) (ē : List Effect) (sig : Network.EffSig) :
      sig ∈ FSig →
      sig.name = eff.name →
      eff.params.length = sig.params.length →
      eff.params.Nodup →
      tx = Network.substPNamesTy sig.params eff.params sig.argType →
      tk = .arrow (Network.substPNamesTy sig.params eff.params sig.retType) ē τ →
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
      Network.EffSet.Sub Θ ē₁ ē₂ →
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

/-- `ParRed.handle` with the signature's parameters named `qs`. -/
theorem ParRed.handle_qs {FSig : List Network.EffSig} {D : List Network.ProcDef}
    {Θ : Network.PCtx} (Γ : Network.TyCtx) (qs : List PName) (P P' : Proc)
    (eff : Effect) (tx tk tr : Ty) (eb eb' rb rb' : Proc) (τ : Ty) (ē : List Effect)
    (sig : Network.EffSig) (hSig : sig ∈ FSig) (hName : sig.name = eff.name)
    (hSigPs : sig.params = qs) (hLen : eff.params.length = qs.length) (hNodup : eff.params.Nodup)
    (hTx : tx = Network.substPNamesTy qs eff.params sig.argType)
    (hTk : tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ē τ)
    (hEff : ParRed FSig D Θ (tk :: tx :: Γ) τ ē eb eb')
    (hRet : ParRed FSig D Θ (tr :: Γ) τ ē rb rb')
    (hBody : ParRed FSig D Θ Γ tr (eff :: ē) P P') :
    ParRed FSig D Θ Γ τ ē
      (.handle P (.mk eff tx tk eb tr rb)) (.handle P' (.mk eff tx tk eb' tr rb')) := by
  subst hSigPs
  exact .handle Γ P P' eff tx tk tr eb eb' rb rb' τ ē sig hSig hName hLen hNodup hTx hTk
    hEff hRet hBody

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
  | appBot Γ P1 P2 ē _ _ ih1 ih2 =>
      exact ⟨.appBot Γ P1 P1 P2 P2 ē ih1.1 ih2.1, fun _ _ h => by cases h⟩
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
  | handle Γ P h τ ē sig hSig hName hLen hNodup hTx hTk _ _ hPbody ihEff ihRet ihP =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      cases h with
      | mk eff tx tk eb tr rb =>
          exact ⟨.handle_qs Γ qs P P eff tx tk tr eb eb rb rb τ ē sig hSig hName hPs hLen hNodup
            hTx hTk ihEff.1 ihRet.1 ihP.1, fun _ _ h => by cases h⟩
  | raise Γ sig eff P hSig hName hLen hNodup hPs _ ih =>
      exact ⟨.raise Γ sig eff P P hSig hName hLen hNodup hPs ih.1, fun _ _ h => by cases h⟩
  | mu Γ τk τ ē P hk hPn hMB hB ih =>
      refine ⟨?_, fun _ _ h => by cases h⟩
      match P, hMB with
      | .val .bot, _ => exact .muBot Γ τk τ ē hk hPn hB
      | .offer q brs, _ =>
          obtain ⟨hq, hNe, -⟩ := Network.TypedN.inv_offer FSig D Θ _ q brs τ ē hB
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

theorem ParRed.typed_left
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
  | appBot Γ P1 P1' P2 P2' ē _ _ ih1 ih2 => exact .appBot _ _ _ _ ē ih1 ih2
  | ite Γ P P' P1 P1' P2 P2' t ē _ _ _ ih ih1 ih2 => exact .ite _ _ _ _ _ t ē ih ih1 ih2
  | choose Γ p l P P' t ē hp _ ih => exact .choose _ _ p l _ t ē hp ih
  | fix Γ t τ' ē body body' _ hPn ih => exact .fix _ _ t τ' ē _ ih hPn
  | call Γ f ps qs t ē body hD hLen hNodup hΘ => exact .call _ _ f ps qs t ē body hD hLen hNodup hΘ
  | handle Γ P P' eff tx tk tr eb eb' rb rb' t ē sig hSig hName hLen hNodup hTx hTk _ _ _ ihEff ihRet ihP =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      exact .handle_qs _ _ qs _ _ t ē sig hSig hName hPs hLen hNodup hTx hTk ihEff ihRet ihP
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

theorem ParRed.typed_right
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
  | appBot Γ P1 P1' P2 P2' ē _ _ ih1 ih2 => exact .appBot _ _ _ _ ē ih1 ih2
  | ite Γ P P' P1 P1' P2 P2' t ē _ _ _ ih ih1 ih2 => exact .ite _ _ _ _ _ t ē ih ih1 ih2
  | choose Γ p l P P' t ē hp _ ih => exact .choose _ _ p l _ t ē hp ih
  | fix Γ t τ' ē body body' _ hPn ih => exact .fix _ _ t τ' ē _ ih hPn
  | call Γ f ps qs t ē body hD hLen hNodup hΘ => exact .call _ _ f ps qs t ē body hD hLen hNodup hΘ
  | handle Γ P P' eff tx tk tr eb eb' rb rb' t ē sig hSig hName hLen hNodup hTx hTk _ _ _ ihEff ihRet ihP =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      exact .handle_qs _ _ qs _ _ t ē sig hSig hName hPs hLen hNodup hTx hTk ihEff ihRet ihP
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
            (by simpa [Network.Context.tyCtx] using hHead.1)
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
          simp only [Network.Context.fill, List.append_assoc, List.singleton_append] at head tail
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
            (by simpa [Network.Context.tyCtx] using hHead.1)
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
          simp only [Network.Context.fill, List.append_assoc, List.singleton_append] at head tail
          have : b'p = (l, b'p.2) := by
            rw [← hb'1]
          rw [this]
          exact head.append tail

-- `ParRed` is sound for `⇝*`: each congruence is `ProphecyProcRedStar.under` at
-- the matching network context, and `step` prefixes one `⇝` at the hole.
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
        (by simpa [Network.Context.tyCtx] using ih)
      simpa [Network.Context.fill] using hU
  | fix Γ t τ' ē body body' _ hPn ih =>
      have hU := ProphecyProcRedStar.under hWFF hWFD (.fix (.arrow t ē τ') t .hole)
        (.fix Γ t τ' ē .hole τ' ē (.hole _ _ _) hPn)
        (by simpa [Network.Context.tyCtx] using ih)
      simpa [Network.Context.fill] using hU
  | app Γ P1 P1' P2 P2' t τ' ē h1 h2 ih1 ih2 =>
      have hT1 := h1.typed_left
      have hT1' := h1.typed_right
      have hT2 := h2.typed_left
      have hPn := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ Γ _ τ' ē
        (Network.TypedN.app Θ Γ P1 P2 t τ' ē hT1 hT2)
      have s1 := ProphecyProcRedStar.under hWFF hWFD (.frame (.appL P2) .hole)
        (.frame Γ (Network.Frame.appL P2) .hole _ _ _ _ _ _ (.hole _ _ _)
          (Network.TypedEC.appL [] P2 t τ' τ' ē ē hT2 (.empty _ _ hPn.1 hPn.2)))
        (by simpa [Network.Context.tyCtx] using ih1)
      have s2 := ProphecyProcRedStar.under hWFF hWFD (.appR P1' .hole)
        (.appR Γ P1' .hole t t τ' ē ē hT1' (.hole _ _ _))
        (by simpa [Network.Context.tyCtx] using ih2)
      have s1' : ProphecyProcRedStar FSig D Θ Γ τ' ē (.app P1 P2) (.app P1' P2) := by
        simpa [Network.Context.fill, Network.Frame.fill] using s1
      have s2' : ProphecyProcRedStar FSig D Θ Γ τ' ē (.app P1' P2) (.app P1' P2') := by
        simpa [Network.Context.fill] using s2
      exact s1'.append s2'
  | appBot Γ P1 P1' P2 P2' ē h1 h2 ih1 ih2 =>
      have hT1 := h1.typed_left
      have hT1' := h1.typed_right
      have hT2 := h2.typed_left
      have hPn := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ Γ _ .bot ē
        (Network.TypedN.appBot Θ Γ P1 P2 ē hT1 hT2)
      have s1 := ProphecyProcRedStar.under hWFF hWFD (.frame (.appL P2) .hole)
        (.frame Γ (Network.Frame.appL P2) .hole _ _ _ _ _ _ (.hole _ _ _)
          (Network.TypedEC.appLBot [] P2 .bot ē ē hT2 (.empty _ _ hPn.1 hPn.2)))
        (by simpa [Network.Context.tyCtx] using ih1)
      have s2 := ProphecyProcRedStar.under hWFF hWFD (.appR P1' .hole)
        (.appRBot Γ P1' .hole .bot ē ē hT1' (.hole _ _ _))
        (by simpa [Network.Context.tyCtx] using ih2)
      have s1' : ProphecyProcRedStar FSig D Θ Γ .bot ē (.app P1 P2) (.app P1' P2) := by
        simpa [Network.Context.fill, Network.Frame.fill] using s1
      have s2' : ProphecyProcRedStar FSig D Θ Γ .bot ē (.app P1' P2) (.app P1' P2') := by
        simpa [Network.Context.fill] using s2
      exact s1'.append s2'
  | ite Γ Pc Pc' P1 P1' P2 P2' t ē hc h1 h2 ihc ih1 ih2 =>
      have hTc := hc.typed_left
      have hTc' := hc.typed_right
      have hT1 := h1.typed_left
      have hT1' := h1.typed_right
      have hT2 := h2.typed_left
      have hPn := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ Γ _ t ē
        (Network.TypedN.ite Θ Γ Pc P1 P2 t ē hTc hT1 hT2)
      have s1 := ProphecyProcRedStar.under hWFF hWFD (.frame (.ite P1 P2) .hole)
        (.frame Γ (Network.Frame.ite P1 P2) .hole _ _ _ _ _ _ (.hole _ _ _)
          (Network.TypedEC.ite [] P1 P2 t t ē ē hT1 hT2 (.empty _ _ hPn.1 hPn.2)))
        (by simpa [Network.Context.tyCtx] using ihc)
      have s2 := ProphecyProcRedStar.under hWFF hWFD (.ifThen Pc' .hole P2)
        (.ifThen Γ Pc' P2 .hole t t ē ē hTc' hT2 (.hole _ _ _))
        (by simpa [Network.Context.tyCtx] using ih1)
      have s3 := ProphecyProcRedStar.under hWFF hWFD (.ifElse Pc' P1' .hole)
        (.ifElse Γ Pc' P1' .hole t t ē ē hTc' hT1' (.hole _ _ _))
        (by simpa [Network.Context.tyCtx] using ih2)
      have s1' : ProphecyProcRedStar FSig D Θ Γ t ē (.ite Pc P1 P2) (.ite Pc' P1 P2) := by
        simpa [Network.Context.fill, Network.Frame.fill] using s1
      have s2' : ProphecyProcRedStar FSig D Θ Γ t ē (.ite Pc' P1 P2) (.ite Pc' P1' P2) := by
        simpa [Network.Context.fill] using s2
      have s3' : ProphecyProcRedStar FSig D Θ Γ t ē (.ite Pc' P1' P2) (.ite Pc' P1' P2') := by
        simpa [Network.Context.fill] using s3
      exact (s1'.append s2').append s3'
  | choose Γ p l P P' t ē hp _ ih =>
      have hU := ProphecyProcRedStar.under hWFF hWFD (.degFrame (.select p l) .hole)
        (.dfSelect Γ p l .hole t t ē ē hp (.hole _ _ _))
        (by simpa [Network.Context.tyCtx] using ih)
      simpa [Network.Context.fill, Network.DegenerateFrame.fill] using hU
  | raise Γ sig eff P P' hSig hName hLen hNodup hPs hp ih =>
      have hT := hp.typed_left
      have hPn := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ Γ _ _ _
        (Network.TypedN.raise Θ Γ sig eff P hSig hName hLen hNodup hPs hT)
      have hU := ProphecyProcRedStar.under hWFF hWFD (.frame (.raise eff) .hole)
        (.frame Γ (Network.Frame.raise eff) .hole _ _ _ _ _ _ (.hole _ _ _)
          (Network.TypedEC.raise [] _ _ sig eff hSig hName hLen hNodup hPs
            (.empty _ _ hPn.1 hPn.2)))
        (by simpa [Network.Context.tyCtx] using ih)
      simpa [Network.Context.fill, Network.Frame.fill] using hU
  | handle Γ Pb Pb' eff tx tk tr eb eb' rb rb' t ē sig hSig hName hLen hNodup hTx hTk hEff hRet hBody ihEff ihRet ihBody =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      have hTeb := hEff.typed_left
      have hTeb' := hEff.typed_right
      have hTrb := hRet.typed_left
      have hTb := hBody.typed_left
      have hTb' := hBody.typed_right
      have hPn := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ Γ _ t ē
        (Network.TypedN.handle_qs Θ Γ qs Pb (.mk eff tx tk eb tr rb) t ē sig
          hSig hName hPs hLen hNodup hTx hTk hTeb hTrb hTb)
      have hPnRet : Network.pnTy tr ⊆ Θ :=
        (Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ Γ _ tr (eff :: ē) hTb).1
      -- the handled body first, then the effect clause, then the return clause
      have s1 := ProphecyProcRedStar.under hWFF hWFD
        (.frame (.handle (.mk eff tx tk eb tr rb)) .hole)
        (.frame Γ (Network.Frame.handle (.mk eff tx tk eb tr rb)) .hole _ _ _ _ _ _
          (.hole _ _ _)
          (Network.TypedEC.handle_qs [] (.mk eff tx tk eb tr rb) t t ē ē qs sig
            hSig hName hPs hLen hNodup hTx hTk
            (Network.TypedN.handle_params_subset hWFF hWFD hTb) hPnRet hTeb hTrb
            (.empty _ _ hPn.1 hPn.2)))
        (by simpa [Network.Context.tyCtx] using ihBody)
      have s2 := ProphecyProcRedStar.under hWFF hWFD
        (.handle Pb' (.handler eff tx tk .hole tr rb))
        (.handleEff_qs Γ Pb' eff tx tk tr .hole rb t t ē ē qs sig
          hSig hName hPs hLen hNodup hTx hTk (.hole _ _ _) hTrb hTb')
        (by simpa [Network.Context.tyCtx] using ihEff)
      have s3 := ProphecyProcRedStar.under hWFF hWFD
        (.handle Pb' (.return_ eff tx tk eb' tr .hole))
        (.handleRet_qs Γ Pb' eff tx tk tr eb' .hole t t ē ē qs sig
          hSig hName hPs hLen hNodup hTx hTk hTeb' (.hole _ _ _) hTb')
        (by simpa [Network.Context.tyCtx] using ihRet)
      have s1' : ProphecyProcRedStar FSig D Θ Γ t ē
          (.handle Pb (.mk eff tx tk eb tr rb)) (.handle Pb' (.mk eff tx tk eb tr rb)) := by
        simpa [Network.Context.fill, Network.Frame.fill] using s1
      have s2' : ProphecyProcRedStar FSig D Θ Γ t ē
          (.handle Pb' (.mk eff tx tk eb tr rb)) (.handle Pb' (.mk eff tx tk eb' tr rb)) := by
        simpa [Network.Context.fill, Network.HdlContext.fill] using s2
      have s3' : ProphecyProcRedStar FSig D Θ Γ t ē
          (.handle Pb' (.mk eff tx tk eb' tr rb)) (.handle Pb' (.mk eff tx tk eb' tr rb')) := by
        simpa [Network.Context.fill, Network.HdlContext.fill] using s3
      exact (s1'.append s2').append s3'
  | offer Γ p brs brs' t ē hp hNe hLbl hBrs ih =>
      have hWalk := toStar_brs hWFF hWFD hp brs [] brs'
        (by intro l P hMem; simp at hMem)
        hLbl
        (fun i l P P' h1 h2 => ⟨ih i l P P' h1 h2, (hBrs i l P P' h1 h2).typed_left⟩)
      simpa using hWalk
  | mu Γ τk t ē p brs brs' hk hPn hp hNe hLbl hBrs ih =>
      have hWalk := toStar_brs_mu hWFF hWFD hp hk hPn brs [] brs'
        (by intro l P hMem; simp at hMem)
        hLbl
        (fun i l P P' h1 h2 => ⟨ih i l P P' h1 h2, (hBrs i l P P' h1 h2).typed_left⟩)
      simpa using hWalk
  | muBot Γ τk t ē hk hPn hB => exact .refl _
  | step Γ t ē P P₁ P' hP hStep _ ih =>
      exact .trans _ _ _
        (.step P P₁ .hole t ē (.hole _ _ _)
          (by simpa [Network.Context.tyCtx] using hP)
          (by simpa [Network.Context.tyCtx] using hStep)) ih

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
      -- the index bookkeeping of `TypedN.weaken_general`'s `var` case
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
  | appBot Γ' P1 P1' P2 P2' ē _ _ ih1 ih2 =>
      simp only [Network.shiftProc]
      exact .appBot _ _ _ _ _ ē (ih1 hΓ) (ih2 hΓ)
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
  | handle Γ' P P' eff tx tk tr eb eb' rb rb' t ē sig hSig hName hLen hNodup hTx hTk _ _ _ ihEff ihRet ihP =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      subst hΓ
      simp only [Network.shiftProc, Network.shiftHandler]
      exact .handle_qs _ qs _ _ eff tx tk tr _ _ _ _ t ē sig hSig hName hPs hLen hNodup hTx hTk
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
          Network.TypedN.weaken_general FSig D Θ Γ Δ (τk :: .bot :: Γ₁) _ t ē hB)
  | step Γ' t ē P P₁ P' hP hStep _ ih =>
      subst hΓ
      refine .step _ t ē _ _ _ ?_ ?_ (ih rfl)
      · exact Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ P t ē hP
      · exact prophecyRed_shift hWFD hStep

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
  | appBot Γ' P1 P1' P2 P2' ē _ _ ih1 ih2 =>
      simp only [Network.substProc]
      exact .appBot _ _ _ _ _ ē (ih1 hΓ) (ih2 hΓ)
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
  | handle Γ' P P' eff tx tk tr eb eb' rb rb' t ē sig hSig hName hLen hNodup hTx hTk _ _ _ ihEff ihRet ihP =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      subst hΓ
      simp only [Network.substProc, Network.substHandler]
      exact .handle_qs _ qs _ _ eff tx tk tr _ _ _ _ t ē sig hSig hName hPs hLen hNodup hTx hTk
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
          Network.TypedN.subst_general FSig D Θ (τk :: .bot :: Γ₁) Γ _ v t τ₂ ē [] hB hv)
  | step Γ' t ē P P₁ P' hP hStep _ ih =>
      subst hΓ
      -- `botVar` on the substituted slot collapses to an identity (`v = ⊥`)
      rcases prophecyRed_subst hWFD hv hStep with hS | hEq
      · refine .step _ t ē _ _ _ ?_ hS (ih rfl)
        exact Network.TypedN.subst_general FSig D Θ Γ₁ Γ P v t τ₂ ē [] hP hv
      · rw [hEq]; exact ih rfl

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
-- only notion of reduction.  Here `prune`, `commute`, `bottom`, `botVar` all
-- fire at the root yet are never *real* steps, so they stay available to an
-- internal step: `ProphecyRedNC` collects exactly those (and `botVar`).

end Prophecy
end Choreff
