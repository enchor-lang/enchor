import EnChor.Prophecy.Par.Basic

/-!
# Internal parallel reduction

`ParRedInt` (the paper's `⇒int`, Figure 17: no contraction at the active position), `StrongPar`, and
`ncStep_postpone_eps` (Lemma 8 of the appendix for silent steps; Lemma 8 itself is `ncStep_postpone`,
in `Completeness/Postpone.lean`).
-/

namespace EnChor
open Network (Exp Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : Network.PCtx}

inductive ProphecyRedNC (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef)
    (Θ : Network.PCtx) (Γ : Network.TyCtx) (ē : EffSet) : Exp → Exp → Prop where
  | prune (q : PName) (branches branches' : List (BrLabel × Exp))
      (hSub : branches'.Sublist branches) (hNonempty : branches' ≠ []) :
      ProphecyRedNC 𝔽 𝔻 Θ Γ ē (Exp.offer q branches) (Exp.offer q branches')
  | commute (ℱ : Network.Frame) (B : Network.DegenerateFrame) (P : Exp)
      (hSide : ∀ (H : Network.Handler), ℱ = Network.Frame.handle H →
          ∀ (t : Ty) (Q : Exp), B = Network.DegenerateFrame.lamapp t Q →
            ∃ ē' : EffSet,
              ē' ⊆ ē ∧ H.eff ∉ ē' ∧ Network.TypedN 𝔽 𝔻 Θ Γ Q t ē') :
      ProphecyRedNC 𝔽 𝔻 Θ Γ ē
        (ℱ.fill (B.fill P))
        (B.fill ((Network.shiftFrame 0 B.binderCount ℱ).fill P))
  | handleRet (P : Exp) (H : Network.Handler)
      (hSide : ∃ ē' : EffSet, ē' ⊆ ē ∧ H.eff ∉ ē' ∧
        Network.TypedN 𝔽 𝔻 Θ Γ P H.retVarTy ē') :
      ProphecyRedNC 𝔽 𝔻 Θ Γ ē (.handle P H) (.app (.val (.lam H.retVarTy H.retBody)) P)
  | bottom (P : Exp) :
      ProphecyRedNC 𝔽 𝔻 Θ Γ ē (.app (.val .bot) P) (.app (.val (.lam .bot (.val .bot))) P)
  | botVar (i : Nat) (hΓ : Γ[i]? = some .bot) :
      ProphecyRedNC 𝔽 𝔻 Θ Γ ē (.val (.var i)) (.val .bot)
  | fixUnfold (t : Ty) (q : PName) (brs : List (BrLabel × Exp)) :
      ProphecyRedNC 𝔽 𝔻 Θ Γ ē (.fix t q brs)
        (Network.substExp 0 (.lam .bot (Network.shiftExp 0 1 (.fix t q brs)))
          (.offer q brs))

theorem ProphecyRedNC.toRed {Γ : Network.TyCtx} {ē : EffSet} {P P' : Exp}
    (h : ProphecyRedNC 𝔽 𝔻 Θ Γ ē P P') : ProphecyRed 𝔽 𝔻 Θ Γ ē P P' := by
  cases h with
  | prune q brs brs' hSub hNe => exact .prune q brs brs' hSub hNe
  | commute ℱ B P hSide => exact .commute ℱ B P hSide
  | handleRet P hd hSide => exact .handleRet P hd hSide
  | bottom P => exact .bottom P
  | botVar i hΓ => exact .botVar i hΓ
  | fixUnfold t q brs => exact .fixUnfold t q brs

/-- Syntactic values, for the "is the left of an application already a value"
side conditions (Crary's `M value` / `M nonvalue`). -/
def IsVal : Exp → Prop
  | .val _ => True
  | _      => False

inductive ParRedInt (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef) (Θ : Network.PCtx) :
    Network.TyCtx → Ty → EffSet → Exp → Exp → Prop where

  -- a root rule that is never a real step, then more internal reduction
  | step (Γ : Network.TyCtx) (τ : Ty) (ē : EffSet) (P P₁ P' : Exp) :
      Network.TypedN 𝔽 𝔻 Θ Γ P τ ē →
      ProphecyRedNC 𝔽 𝔻 Θ Γ ē P P₁ →
      ParRedInt 𝔽 𝔻 Θ Γ τ ē P₁ P' →
      ParRedInt 𝔽 𝔻 Θ Γ τ ē P P'

  -- a value has no active redex inside it: every reduction is internal
  | val (Γ : Network.TyCtx) (τ : Ty) (ē : EffSet) (v v' : Network.Val) :
      ParRed 𝔽 𝔻 Θ Γ τ ē (.val v) (.val v') →
      ParRedInt 𝔽 𝔻 Θ Γ τ ē (.val v) (.val v')

  -- • P₂ — the active position is the function
  | appL (Γ : Network.TyCtx) (P1 P1' P2 P2' : Exp) (τ τ' : Ty) (ē : EffSet) :
      ¬ IsVal P1 →
      ParRedInt 𝔽 𝔻 Θ Γ (.arrow τ ē τ') ē P1 P1' →
      ParRed 𝔽 𝔻 Θ Γ τ ē P2 P2' →
      ParRedInt 𝔽 𝔻 Θ Γ τ' ē (.app P1 P2) (.app P1' P2')

  -- v • — and the both-values case, where the root redex must not be contracted
  | appR (Γ : Network.TyCtx) (P1 P1' P2 P2' : Exp) (τ τ' : Ty) (ē : EffSet) :
      ParRedInt 𝔽 𝔻 Θ Γ (.arrow τ ē τ') ē P1 P1' →
      ParRedInt 𝔽 𝔻 Θ Γ τ ē P2 P2' →
      ParRedInt 𝔽 𝔻 Θ Γ τ' ē (.app P1 P2) (.app P1' P2')

  -- the same two positions, at `⊥` (`NTAppBot`)
  | appLBot (Γ : Network.TyCtx) (P1 P1' P2 P2' : Exp) (ē : EffSet) :
      ¬ IsVal P1 →
      ParRedInt 𝔽 𝔻 Θ Γ .bot ē P1 P1' →
      ParRed 𝔽 𝔻 Θ Γ .bot ē P2 P2' →
      ParRedInt 𝔽 𝔻 Θ Γ .bot ē (.app P1 P2) (.app P1' P2')

  | appRBot (Γ : Network.TyCtx) (P1 P1' P2 P2' : Exp) (ē : EffSet) :
      ParRedInt 𝔽 𝔻 Θ Γ .bot ē P1 P1' →
      ParRedInt 𝔽 𝔻 Θ Γ .bot ē P2 P2' →
      ParRedInt 𝔽 𝔻 Θ Γ .bot ē (.app P1 P2) (.app P1' P2')

  | ite (Γ : Network.TyCtx) (P P' P1 P1' P2 P2' : Exp) (τ : Ty) (ē : EffSet) :
      ParRedInt 𝔽 𝔻 Θ Γ .bool ē P P' →
      ParRed 𝔽 𝔻 Θ Γ τ ē P1 P1' →
      ParRed 𝔽 𝔻 Θ Γ τ ē P2 P2' →
      ParRedInt 𝔽 𝔻 Θ Γ τ ē (.ite P P1 P2) (.ite P' P1' P2')

  -- `select`/`offer` only step with a label, and their bodies are not active
  | choose (Γ : Network.TyCtx) (p : PName) (l : BrLabel) (P P' : Exp)
           (τ : Ty) (ē : EffSet) :
      p ∈ Θ →
      ParRed 𝔽 𝔻 Θ Γ τ ē P P' →
      ParRedInt 𝔽 𝔻 Θ Γ τ ē (.select p l P) (.select p l P')

  | offer (Γ : Network.TyCtx) (p : PName) (brs brs' : List (BrLabel × Exp))
          (τ : Ty) (ē : EffSet) :
      p ∈ Θ → brs ≠ [] →
      (∀ i : Nat, (brs[i]?).map Prod.fst = (brs'[i]?).map Prod.fst) →
      (∀ (i : Nat) (l : BrLabel) (P P' : Exp),
        brs[i]? = some (l, P) → brs'[i]? = some (l, P') → ParRed 𝔽 𝔻 Θ Γ τ ē P P') →
      ParRedInt 𝔽 𝔻 Θ Γ τ ē (.offer p brs) (.offer p brs')

  | call (Γ : Network.TyCtx) (f : ProcName) (ps qs : List PName) (τ : Ty)
         (ē : EffSet) (body : Exp) :
      ⟨f, qs, τ, ē, body⟩ ∈ 𝔻 →
      ps.length = qs.length →
      ps.Nodup →
      (∀ p, p ∈ ps → p ∈ Θ) →
      ParRedInt 𝔽 𝔻 Θ Γ (Network.substPNamesTy qs ps τ) (Network.substPNamesEffSet qs ps ē)
        (.call f ps) (.call f ps)

  -- the handled body is active; the clauses are not
  | handle (Γ : Network.TyCtx) (P P' : Exp)
           (eff : Effect) (tx tk tr : Ty) (eb eb' rb rb' : Exp)
           (τ : Ty) (ē : EffSet) (sig : Network.EffSig) :
      sig ∈ 𝔽 →
      sig.name = eff.name →
      eff.params.length = sig.params.length →
      eff.params.Nodup →
      tx = Network.substPNamesTy sig.params eff.params sig.argType →
      tk = .arrow (Network.substPNamesTy sig.params eff.params sig.retType) ē τ →
      ParRed 𝔽 𝔻 Θ (tk :: tx :: Γ) τ ē eb eb' →
      ParRed 𝔽 𝔻 Θ (tr :: Γ) τ ē rb rb' →
      ParRedInt 𝔽 𝔻 Θ Γ tr (insert eff ē) P P' →
      ParRedInt 𝔽 𝔻 Θ Γ τ ē
        (.handle P (.mk eff tx tk eb tr rb)) (.handle P' (.mk eff tx tk eb' tr rb'))

  | raise (Γ : Network.TyCtx) (sig : Network.EffSig) (eff : Effect) (P P' : Exp)
      (ē : EffSet) :
      sig ∈ 𝔽 →
      sig.name = eff.name →
      sig.params.length = eff.params.length →
      eff.params.Nodup →
      eff.params.toFinset ⊆ Θ →
      ParRedInt 𝔽 𝔻 Θ Γ (Network.substPNamesTy sig.params eff.params sig.argType) ē P P' →
      ParRedInt 𝔽 𝔻 Θ Γ (Network.substPNamesTy sig.params eff.params sig.retType) (insert eff ē)
        (.raise eff P) (.raise eff P')

  -- fix k:τk. &_q{…}: the offer at the head is fixed (the `fix`'s own
  -- rules read it), only the branches reduce, under the `fix`'s binder `k`
  | fix (Γ : Network.TyCtx) (τk τ : Ty) (ē : EffSet) (q : PName)
       (brs brs' : List (BrLabel × Exp)) :
      τk = .arrow .bot ē τ → Network.pnTy τk ⊆ Θ →
      q ∈ Θ → brs ≠ [] →
      (∀ i : Nat, (brs[i]?).map Prod.fst = (brs'[i]?).map Prod.fst) →
      (∀ (i : Nat) (l : BrLabel) (P P' : Exp),
        brs[i]? = some (l, P) → brs'[i]? = some (l, P') →
          ParRed 𝔽 𝔻 Θ (τk :: Γ) τ ē P P') →
      ParRedInt 𝔽 𝔻 Θ Γ τ ē (.fix τk q brs) (.fix τk q brs')

  | sub (Γ : Network.TyCtx) (P P' : Exp) (τ₁ τ₂ : Ty) (ē₁ ē₂ : EffSet) :
      ParRedInt 𝔽 𝔻 Θ Γ τ₁ ē₁ P P' →
      Network.TySub Θ τ₁ τ₂ →
      Network.EffSet.Sub Θ ē₁ ē₂ →
      ParRedInt 𝔽 𝔻 Θ Γ τ₂ ē₂ P P'

/-- `ParRedInt.handle` with the signature's parameters named `qs`. -/
theorem ParRedInt.handle_qs {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef}
    {Θ : Network.PCtx} (Γ : Network.TyCtx) (qs : List PName) (P P' : Exp)
    (eff : Effect) (tx tk tr : Ty) (eb eb' rb rb' : Exp) (τ : Ty) (ē : EffSet)
    (sig : Network.EffSig) (hSig : sig ∈ 𝔽) (hName : sig.name = eff.name)
    (hSigPs : sig.params = qs) (hLen : eff.params.length = qs.length) (hNodup : eff.params.Nodup)
    (hTx : tx = Network.substPNamesTy qs eff.params sig.argType)
    (hTk : tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ē τ)
    (hEff : ParRed 𝔽 𝔻 Θ (tk :: tx :: Γ) τ ē eb eb')
    (hRet : ParRed 𝔽 𝔻 Θ (tr :: Γ) τ ē rb rb')
    (hBody : ParRedInt 𝔽 𝔻 Θ Γ tr (insert eff ē) P P') :
    ParRedInt 𝔽 𝔻 Θ Γ τ ē
      (.handle P (.mk eff tx tk eb tr rb)) (.handle P' (.mk eff tx tk eb' tr rb')) := by
  subst hSigPs
  exact .handle Γ P P' eff tx tk tr eb eb' rb rb' τ ē sig hSig hName hLen hNodup hTx hTk
    hEff hRet hBody

theorem ParRedInt.toPar {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    (h : ParRedInt 𝔽 𝔻 Θ Γ τ ē P P') : ParRed 𝔽 𝔻 Θ Γ τ ē P P' := by
  induction h with
  | step τ ē P P₁ P' hP hNC _ ih => exact .step _ τ ē P P₁ P' hP hNC.toRed ih
  | val τ ē v v' h => exact h
  | appL P1 P1' P2 P2' τ τ' ē _ _ h2 ih1 => exact .app _ _ _ _ _ τ τ' ē ih1 h2
  | appR P1 P1' P2 P2' τ τ' ē _ _ ih1 ih2 => exact .app _ _ _ _ _ τ τ' ē ih1 ih2
  | appLBot P1 P1' P2 P2' ē _ _ h2 ih1 => exact .appBot _ _ _ _ _ ē ih1 h2
  | appRBot P1 P1' P2 P2' ē _ _ ih1 ih2 => exact .appBot _ _ _ _ _ ē ih1 ih2
  | ite P P' P1 P1' P2 P2' τ ē _ h1 h2 ih => exact .ite _ _ _ _ _ _ _ τ ē ih h1 h2
  | choose p l P P' τ ē hp h => exact .choose _ p l _ _ τ ē hp h
  | offer p brs brs' τ ē hp hNe hLbl hBrs => exact .offer _ p brs brs' τ ē hp hNe hLbl hBrs
  | fix τk τ ē q brs brs' hk hPn hq hNe hLbl hBrs =>
      exact .fix _ τk τ ē q brs brs' hk hPn hq hNe hLbl hBrs
  | call f ps qs τ ē body hD hLen hNodup hΘ => exact .call _ f ps qs τ ē body hD hLen hNodup hΘ
  | handle P P' eff tx tk tr eb eb' rb rb' τ ē sig hSig hName hLen hNodup hTx hTk hEff hRet _ ih =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      exact .handle_qs _ qs _ _ eff tx tk tr _ _ _ _ τ ē sig hSig hName hPs hLen hNodup
        hTx hTk hEff hRet ih
  | raise sig eff P P' ē0 hSig hName hLen hNodup hPs _ ih =>
      exact .raise _ sig eff _ _ _ hSig hName hLen hNodup hPs ih
  | sub P P' τ₁ τ₂ ē₁ ē₂ _ hT hE ih => exact .sub _ _ _ τ₁ τ₂ ē₁ ē₂ ih hT hE

-- ═══ Strong parallel reduction ═══════════════════════════════════════════════
--
-- Crary's `M ⇓ N`: real evaluation steps first, then ONE internal parallel step.
-- The Main Lemma (Lemma 9) says every parallel step can be arranged this way, and
-- that is what bifurcation (Lemma 12) runs on.

/-- `P ⇓ P'`: a parallel step that can be arranged as real evaluation steps
followed by a single internal parallel step.  The first component is Crary's
`M ⇛ N` conjunct, which the application congruence below consumes. -/
def StrongPar (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef) (Θ : Network.PCtx)
    (Γ : Network.TyCtx) (τ : Ty) (ē : EffSet) (P P' : Exp) : Prop :=
  ParRed 𝔽 𝔻 Θ Γ τ ē P P' ∧
    ∃ S : Exp, Network.ProcEpsStar 𝔽 𝔻 P S ∧ ParRedInt 𝔽 𝔻 Θ Γ τ ē S P'

-- ─── Step infrastructure ────────────────────────────────────────────────────

/-- No notion of reduction fires on a value. -/
theorem ProcRed.not_isVal {P P' : Exp} {a : Network.Action}
    (h : Network.ProcRed 𝔽 𝔻 P a P') : ¬ IsVal P := by
  cases h <;> simp [IsVal]

theorem EvalCtx.fill_not_isVal {ℰ : Network.EvalCtx} {X : Exp}
    (hX : ¬ IsVal X) : ¬ IsVal (ℰ.fill X) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ, rfl⟩
  · simpa [Network.EvalCtx.fill] using hX
  · rw [Network.EvalCtx.fill_snoc]
    cases ℱ <;> simp [Network.Frame.fill, IsVal]

theorem ProcStep.source_not_isVal {P P' : Exp} {a : Network.Action}
    (h : Network.ProcStep 𝔽 𝔻 P a P') : ¬ IsVal P := by
  cases h with
  | step R R' ℰ a hRed => exact EvalCtx.fill_not_isVal (ProcRed.not_isVal hRed)

/-- A step of `v w` with both sides values can only be the root contraction. -/
theorem ProcStep.app_val_val {v w : Network.Val} {X : Exp} {a : Network.Action}
    (h : Network.ProcStep 𝔽 𝔻 (.app (.val v) (.val w)) a X) :
    Network.ProcRed 𝔽 𝔻 (.app (.val v) (.val w)) a X := by
  generalize hS : (Exp.app (Exp.val v) (Exp.val w)) = S at h
  cases h with
  | step R R' ℰ lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ, rfl⟩
      · simp only [Network.EvalCtx.fill_nil] at hS ⊢
        exact hS ▸ hRed
      · -- the outermost frame's hole would have to fill to a value
        exfalso
        rw [Network.EvalCtx.fill_snoc] at hS
        have hNV : ¬ IsVal (rest.fill R) := EvalCtx.fill_not_isVal (ProcRed.not_isVal hRed)
        cases ℱ with
        | appL Q =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hS
            exact hNV (by rw [← hS.1]; simp [IsVal])
        | appR u =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hS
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

theorem ParRedInt.isVal_iff {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    (h : ParRedInt 𝔽 𝔻 Θ Γ τ ē P P') : IsVal P ↔ IsVal P' := by
  induction h with
  | step τ ē P P₁ P' hP hNC _ ih =>
      refine Iff.trans ?_ ih
      cases hNC with
      | prune q brs brs' _ _ => simp [IsVal]
      | commute ℱ B P _ =>
          cases ℱ <;> cases B <;>
            simp [IsVal, Network.Frame.fill, Network.DegenerateFrame.fill]
      | handleRet P hd _ => simp [IsVal]
      | bottom P => simp [IsVal]
      | botVar _ _ => simp [IsVal]
      | fixUnfold t q brs => simp [IsVal, Network.substExp]
  | val τ ē v v' h => simp [IsVal]
  | appL P1 P1' P2 P2' τ τ' ē _ _ _ _ => simp [IsVal]
  | appR P1 P1' P2 P2' τ τ' ē _ _ _ _ => simp [IsVal]
  | appLBot P1 P1' P2 P2' ē _ _ _ _ => simp [IsVal]
  | appRBot P1 P1' P2 P2' ē _ _ _ _ => simp [IsVal]
  | ite P P' P1 P1' P2 P2' τ ē _ _ _ _ => simp [IsVal]
  | choose p l P P' τ ē _ _ => simp [IsVal]
  | offer p brs brs' τ ē _ _ _ _ => simp [IsVal]
  | call f ps qs τ ē body _ _ _ _ => simp [IsVal]
  | fix τk τ ē q brs brs' _ _ _ _ _ _ => simp [IsVal]
  | handle P P' eff tx tk tr eb eb' rb rb' τ ē sig =>
      simp [IsVal]
  | raise sig eff P P' _ _ _ _ _ _ _ _ => simp [IsVal]
  | sub P P' τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih

/-- `select` and `offer` only step with a label, never silently. -/
theorem ProcStep.select_silent_absurd {p : PName} {l : BrLabel} {P X : Exp}
    (h : Network.ProcStep 𝔽 𝔻 (.select p l P) .ε X) : False := by
  generalize hS : (Exp.select p l P) = S at h
  cases h with
  | step R R' ℰ a hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS; subst hS; cases hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases ℱ <;> simp [Network.Frame.fill] at hS

theorem ProcStep.offer_silent_absurd {p : PName} {brs : List (BrLabel × Exp)} {X : Exp}
    (h : Network.ProcStep 𝔽 𝔻 (.offer p brs) .ε X) : False := by
  generalize hS : (Exp.offer p brs) = S at h
  cases h with
  | step R R' ℰ a hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS; subst hS; cases hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases ℱ <;> simp [Network.Frame.fill] at hS

/-- A recursive offer only steps with a label (`fixOffer`). -/
theorem ProcStep.fix_offer_silent_absurd {t : Ty} {p : PName} {brs : List (BrLabel × Exp)}
    {X : Exp} (h : Network.ProcStep 𝔽 𝔻 (.fix t p brs) .ε X) : False := by
  generalize hS : (Exp.fix t p brs) = S at h
  cases h with
  | step R R' ℰ a hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS; subst hS; cases hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases ℱ <;> simp [Network.Frame.fill] at hS

/-- With the function already a value and the argument not, the step is in the
argument. -/
theorem ProcStep.app_val_nonval {v : Network.Val} {Q X : Exp} {a : Network.Action}
    (h : Network.ProcStep 𝔽 𝔻 (.app (.val v) Q) a X) (hQ : ¬ IsVal Q) :
    ∃ Q₁, X = .app (.val v) Q₁ ∧ Network.ProcStep 𝔽 𝔻 Q a Q₁ := by
  generalize hS : (Exp.app (Exp.val v) Q) = S at h
  cases h with
  | step R R' ℰ lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ, rfl⟩
      · -- a root contraction would need `Q` to be a value
        rw [Network.EvalCtx.fill_nil] at hS ⊢
        subst hS
        exact absurd (by cases hRed <;> simp [IsVal]) hQ
      · rw [Network.EvalCtx.fill_snoc] at hS ⊢
        cases ℱ with
        | appL Q2 =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hS
            exact absurd (by rw [← hS.1]; simp [IsVal])
              (EvalCtx.fill_not_isVal (ProcRed.not_isVal hRed))
        | appR u =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hS
            obtain ⟨hu, hQeq⟩ := hS
            refine ⟨rest.fill R', ?_, ?_⟩
            · simp [Network.Frame.fill, hu]
            · exact hQeq ▸ .step R R' rest a hRed
        | ite _ _ => simp [Network.Frame.fill] at hS
        | handle _ => simp [Network.Frame.fill] at hS
        | raise _ => simp [Network.Frame.fill] at hS

-- ─── `⇓` congruences (Crary's Lemmas 2 and 3) ───────────────────────────────

/-- Crary's Lemma 2: the function side is still a non-value after the internal step, so
the whole application is again internal. -/
theorem StrongPar.appL {Γ : Network.TyCtx} {τ τ' : Ty} {ē : EffSet}
    {P1 P1' P2 P2' : Exp}
    (h1 : StrongPar 𝔽 𝔻 Θ Γ (.arrow τ ē τ') ē P1 P1')
    (h2 : ParRed 𝔽 𝔻 Θ Γ τ ē P2 P2')
    (hNV : ¬ IsVal P1') :
    StrongPar 𝔽 𝔻 Θ Γ τ' ē (.app P1 P2) (.app P1' P2') := by
  obtain ⟨hPar, S, hStar, hInt⟩ := h1
  refine ⟨.app Γ _ _ _ _ τ τ' ē hPar h2, .app S P2, ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      Network.ProcEpsStar.under_frame (𝔽 := 𝔽) (𝔻 := 𝔻) (Network.Frame.appL P2) hStar
  · exact .appL Γ S P1' P2 P2' τ τ' ē (fun hv => hNV (hInt.isVal_iff.mp hv)) hInt h2

/-- Crary's Lemma 3. -/
theorem StrongPar.app {Γ : Network.TyCtx} {τ τ' : Ty} {ē : EffSet}
    {P1 P1' P2 P2' : Exp}
    (h1 : StrongPar 𝔽 𝔻 Θ Γ (.arrow τ ē τ') ē P1 P1')
    (h2 : StrongPar 𝔽 𝔻 Θ Γ τ ē P2 P2') :
    StrongPar 𝔽 𝔻 Θ Γ τ' ē (.app P1 P2) (.app P1' P2') := by
  by_cases hNV : IsVal P1'
  · -- the function side is already a value: evaluate it, then the argument
    obtain ⟨hPar1, S, hStar1, hInt1⟩ := h1
    obtain ⟨hPar2, T, hStar2, hInt2⟩ := h2
    have hSval : IsVal S := hInt1.isVal_iff.mpr hNV
    -- `S` is a value, so the argument sits under an `appR` frame
    match S, hSval with
    | .val u, _ =>
        have sA : Network.ProcEpsStar 𝔽 𝔻 (.app P1 P2) (.app (.val u) P2) := by
          simpa [Network.Frame.fill] using
            Network.ProcEpsStar.under_frame (𝔽 := 𝔽) (𝔻 := 𝔻) (Network.Frame.appL P2) hStar1
        have sB : Network.ProcEpsStar 𝔽 𝔻 (.app (.val u) P2) (.app (.val u) T) := by
          simpa [Network.Frame.fill] using
            Network.ProcEpsStar.under_frame (𝔽 := 𝔽) (𝔻 := 𝔻) (Network.Frame.appR u) hStar2
        refine ⟨.app Γ _ _ _ _ τ τ' ē hPar1 hPar2, .app (.val u) T, sA.trans sB, ?_⟩
        · exact .appR Γ (.val u) P1' T P2' τ τ' ē hInt1 hInt2
  · exact h1.appL h2.1 hNV

theorem StrongPar.appLBot {Γ : Network.TyCtx} {ē : EffSet}
    {P1 P1' P2 P2' : Exp}
    (h1 : StrongPar 𝔽 𝔻 Θ Γ .bot ē P1 P1')
    (h2 : ParRed 𝔽 𝔻 Θ Γ .bot ē P2 P2')
    (hNV : ¬ IsVal P1') :
    StrongPar 𝔽 𝔻 Θ Γ .bot ē (.app P1 P2) (.app P1' P2') := by
  obtain ⟨hPar, S, hStar, hInt⟩ := h1
  refine ⟨.appBot Γ _ _ _ _ ē hPar h2, .app S P2, ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      Network.ProcEpsStar.under_frame (𝔽 := 𝔽) (𝔻 := 𝔻) (Network.Frame.appL P2) hStar
  · exact .appLBot Γ S P1' P2 P2' ē (fun hv => hNV (hInt.isVal_iff.mp hv)) hInt h2

/-- Crary's Lemma 3, at `⊥`. -/
theorem StrongPar.appBot {Γ : Network.TyCtx} {ē : EffSet}
    {P1 P1' P2 P2' : Exp}
    (h1 : StrongPar 𝔽 𝔻 Θ Γ .bot ē P1 P1')
    (h2 : StrongPar 𝔽 𝔻 Θ Γ .bot ē P2 P2') :
    StrongPar 𝔽 𝔻 Θ Γ .bot ē (.app P1 P2) (.app P1' P2') := by
  by_cases hNV : IsVal P1'
  · obtain ⟨hPar1, S, hStar1, hInt1⟩ := h1
    obtain ⟨hPar2, T, hStar2, hInt2⟩ := h2
    have hSval : IsVal S := hInt1.isVal_iff.mpr hNV
    match S, hSval with
    | .val u, _ =>
        have sA : Network.ProcEpsStar 𝔽 𝔻 (.app P1 P2) (.app (.val u) P2) := by
          simpa [Network.Frame.fill] using
            Network.ProcEpsStar.under_frame (𝔽 := 𝔽) (𝔻 := 𝔻) (Network.Frame.appL P2) hStar1
        have sB : Network.ProcEpsStar 𝔽 𝔻 (.app (.val u) P2) (.app (.val u) T) := by
          simpa [Network.Frame.fill] using
            Network.ProcEpsStar.under_frame (𝔽 := 𝔽) (𝔻 := 𝔻) (Network.Frame.appR u) hStar2
        exact ⟨.appBot Γ _ _ _ _ ē hPar1 hPar2, .app (.val u) T, sA.trans sB,
          .appRBot Γ (.val u) P1' T P2' ē hInt1 hInt2⟩
  · exact h1.appLBot h2.1 hNV

theorem StrongPar.ite {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet}
    {Pc Pc' P1 P1' P2 P2' : Exp}
    (hc : StrongPar 𝔽 𝔻 Θ Γ .bool ē Pc Pc')
    (h1 : ParRed 𝔽 𝔻 Θ Γ τ ē P1 P1')
    (h2 : ParRed 𝔽 𝔻 Θ Γ τ ē P2 P2') :
    StrongPar 𝔽 𝔻 Θ Γ τ ē (.ite Pc P1 P2) (.ite Pc' P1' P2') := by
  obtain ⟨hPar, S, hStar, hInt⟩ := hc
  refine ⟨.ite Γ _ _ _ _ _ _ τ ē hPar h1 h2, .ite S P1 P2, ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      Network.ProcEpsStar.under_frame (𝔽 := 𝔽) (𝔻 := 𝔻) (Network.Frame.ite P1 P2) hStar
  · exact .ite Γ S Pc' P1 P1' P2 P2' τ ē hInt h1 h2

theorem StrongPar.raise {Γ : Network.TyCtx} {sig : Network.EffSig} {eff : Effect} {P P' : Exp}
    {ē : EffSet}
    (hSig : sig ∈ 𝔽) (hName : sig.name = eff.name)
    (hLen : sig.params.length = eff.params.length) (hNodup : eff.params.Nodup)
    (hPs : eff.params.toFinset ⊆ Θ)
    (h : StrongPar 𝔽 𝔻 Θ Γ (Network.substPNamesTy sig.params eff.params sig.argType) ē P P') :
    StrongPar 𝔽 𝔻 Θ Γ (Network.substPNamesTy sig.params eff.params sig.retType) (insert eff ē)
      (.raise eff P) (.raise eff P') := by
  obtain ⟨hPar, S, hStar, hInt⟩ := h
  refine ⟨.raise Γ sig eff _ _ _ hSig hName hLen hNodup hPs hPar, .raise eff S, ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      Network.ProcEpsStar.under_frame (𝔽 := 𝔽) (𝔻 := 𝔻) (Network.Frame.raise eff) hStar
  · exact .raise Γ sig eff S P' _ hSig hName hLen hNodup hPs hInt

theorem StrongPar.handle {Γ : Network.TyCtx} {qs : List PName} {P P' : Exp}
    {eff : Effect} {tx tk tr : Ty} {eb eb' rb rb' : Exp} {τ : Ty} {ē : EffSet}
    {sig : Network.EffSig}
    (hSig : sig ∈ 𝔽) (hName : sig.name = eff.name) (hPs : sig.params = qs)
    (hLen : eff.params.length = qs.length) (hNodup : eff.params.Nodup)
    (hTx : tx = Network.substPNamesTy qs eff.params sig.argType)
    (hTk : tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ē τ)
    (hEff : ParRed 𝔽 𝔻 Θ (tk :: tx :: Γ) τ ē eb eb')
    (hRet : ParRed 𝔽 𝔻 Θ (tr :: Γ) τ ē rb rb')
    (hBody : StrongPar 𝔽 𝔻 Θ Γ tr (insert eff ē) P P') :
    StrongPar 𝔽 𝔻 Θ Γ τ ē
      (.handle P (.mk eff tx tk eb tr rb)) (.handle P' (.mk eff tx tk eb' tr rb')) := by
  obtain ⟨hPar, S, hStar, hInt⟩ := hBody
  refine ⟨.handle_qs Γ qs _ _ eff tx tk tr _ _ _ _ τ ē sig hSig hName hPs hLen hNodup hTx hTk
      hEff hRet hPar,
    .handle S (.mk eff tx tk eb tr rb), ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      Network.ProcEpsStar.under_frame (𝔽 := 𝔽) (𝔻 := 𝔻)
        (Network.Frame.handle (.mk eff tx tk eb tr rb)) hStar
  · exact .handle_qs Γ qs S P' eff tx tk tr eb eb' rb rb' τ ē sig hSig hName hPs hLen hNodup
      hTx hTk hEff hRet hInt

-- ─── Lemma 8: postponing one root rule past a real step ─────────────────────
--
-- Crary has no analogue: there `int⇛` cannot contract at the root at all.  Our
-- four `ProphecyRedNC` rules can, so the Main Lemma's `step` case needs to know that a
-- root rule commutes with the evaluation steps that follow it — and comes back
-- as a root rule (or disappears), never as a full parallel step.
--
-- Typing is needed, and closedness with it: for `bottom`, `⊥ Q` steps only when
-- `Q` is literally `⊥`, which follows from `Q : ⊥` only for a closed `Q`.

theorem Network.Frame.subst_shift_self (c : Nat) (w : Network.Val) (ℱ : Network.Frame) :
    Network.Frame.subst c w (Network.shiftFrame c 1 ℱ) = ℱ := by
  cases ℱ with
  | appL Q => simp [Network.Frame.subst, Network.shiftFrame, Network.subst_shift_cancel]
  | appR u => simp [Network.Frame.subst, Network.shiftFrame, Network.subst_shift_cancel_val]
  | ite Pt Pe => simp [Network.Frame.subst, Network.shiftFrame, Network.subst_shift_cancel]
  | handle H =>
      cases H with
      | mk e tx tk be tr br =>
          simp [Network.Frame.subst, Network.shiftFrame, Network.shiftHandler,
            Network.substHandler, Network.subst_shift_cancel]
  | raise e => simp [Network.Frame.subst, Network.shiftFrame]

/-- A variable whose slot is absent from the context is not typeable; with
`Γ = []` that rules out every variable. -/
theorem var_not_typed {Γ : Network.TyCtx} {i : Nat} {τ : Ty} {ē : EffSet}
    (h : Network.TypedN 𝔽 𝔻 Θ Γ (.val (.var i)) τ ē) (hΓ : Γ[i]? = none) : False := by
  generalize hP : (Exp.val (Network.Val.var i)) = P at h
  induction h with
  | var Γ' x t hx hPn => cases hP; rw [hΓ] at hx; simp at hx
  | sub Γ' P' τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hΓ hP
  | _ => simp at hP

/-- Lemma 8 for a silent step (see `ncStep_postpone`): a root prophecy rule followed by a
real step; the real step can go first, leaving the rule or nothing. -/
theorem ncStep_postpone_eps (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P P₁ X : Exp}
    (hP : Network.TypedN 𝔽 𝔻 Θ [] P τ ē)
    (hNC : ProphecyRedNC 𝔽 𝔻 Θ [] ē P P₁)
    (hStep : Network.ProcEpsStep 𝔽 𝔻 P₁ X) :
    ∃ Y, Network.ProcEpsStep 𝔽 𝔻 P Y ∧ (Y = X ∨ ProphecyRedNC 𝔽 𝔻 Θ [] ē Y X) := by
  cases hNC with
  | prune q brs brs' hSub hNe => exact absurd hStep (fun h => ProcStep.offer_silent_absurd h)
  | fixUnfold t q brs =>
      exact absurd hStep (fun h => ProcStep.offer_silent_absurd (by simpa [Network.substExp] using h))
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
              | pApp ty body v => simp [Network.substExp, Network.substVal]
            -- typing forces `w = ⊥`, so the source is a (p-bot) redex
            obtain ⟨-, -, hArg⟩ := (Network.TypedN.inv_app 𝔽 𝔻 hWFF hWFD Θ [] _ _ τ ē hP).resolve_left
              (fun ⟨_, hFun, _⟩ =>
                nomatch Network.TySub.bot_left (Network.TypedN.inv_bot 𝔽 𝔻 Θ [] _ _ hFun) rfl)
            have hwBot : Network.TypedN 𝔽 𝔻 Θ [] (.val w) .bot ∅ :=
              Network.TypedN.val_effectFree 𝔽 𝔻 Θ [] w .bot ē hArg
            have hw : w = .bot := by
              rcases Network.val_bot hwBot with ⟨i, rfl⟩ | rfl
              · exact absurd hwBot (fun hv => var_not_typed hv (by simp))
              · rfl
            subst hw
            exact ⟨.val .bot, .step _ _ [] .ε .pBot, Or.inl hX.symm⟩
      · -- the step is inside the argument; the source does the same step
        obtain ⟨Q₁, hXeq, hQstep⟩ := ProcStep.app_val_nonval hStep hQ
        refine ⟨.app (.val .bot) Q₁, ?_, Or.inr ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appR .bot) hQstep
        · exact hXeq ▸ .bottom Q₁
  | handleRet Q hd hSide =>
      -- an inert handler: either the contractum's β fires (then the source's own
      -- `pReturn` lands in the same place), or the step is inside the body and the
      -- rule fires again afterwards
      obtain ⟨ē', hSubset, hNotIn, hQty⟩ := hSide
      by_cases hQ : IsVal Q
      · match Q, hQ with
        | .val w, _ =>
            have hRed := ProcStep.app_val_val hStep
            have hX : X = Network.substExp 0 w hd.retBody := by
              cases hRed with
              | pApp ty body v => rfl
            exact ⟨Network.substExp 0 w hd.retBody,
              .step _ _ [] .ε (.pReturn hd w), Or.inl hX.symm⟩
      · obtain ⟨Q₁, hXeq, hQstep⟩ := ProcStep.app_val_nonval hStep hQ
        refine ⟨.handle Q₁ hd, ?_, Or.inr ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.handle hd) hQstep
        · exact hXeq ▸ ProphecyRedNC.handleRet Q₁ hd
            ⟨ē', hSubset, hNotIn,
              Network.ProcStep.preservation 𝔽 𝔻 hWFF hWFD Θ [] Q Q₁ _ ē' hQty hQstep⟩
  | commute ℱ B R hSide =>
      cases B with
      | select p l =>
          exact absurd hStep (fun h => ProcStep.select_silent_absurd
            (by simpa [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
              Network.shiftFrame_zero] using h))
      | offer p l =>
          exact absurd hStep (fun h => ProcStep.offer_silent_absurd
            (by simpa [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
              Network.shiftFrame_zero] using h))
      | lamapp t Q =>
          simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount] at hStep ⊢
          by_cases hQ : IsVal Q
          · -- the commuted term is a β-redex; firing it lands where the source's
            -- own β (under `ℱ`) lands, because `subst` undoes the frame's shift
            match Q, hQ with
            | .val w, _ =>
                have hRed := ProcStep.app_val_val hStep
                have hX : X = ℱ.fill (Network.substExp 0 w R) := by
                  cases hRed with
                  | pApp ty body v =>
                      rw [Network.substExp_frame_fill, Network.Frame.subst_shift_self]
                refine ⟨ℱ.fill (Network.substExp 0 w R), ?_, Or.inl hX.symm⟩
                exact Network.ProcStep.under_frame ℱ (.step _ _ [] .ε (.pApp t R w))
          · -- the step is inside the argument, and `commute` fires again after it
            obtain ⟨Q₁, hXeq, hQstep⟩ := ProcStep.app_val_nonval hStep hQ
            refine ⟨ℱ.fill (.app (.val (.lam t R)) Q₁), ?_, Or.inr ?_⟩
            · exact Network.ProcStep.under_frame ℱ
                (by simpa [Network.Frame.fill] using
                  Network.ProcStep.under_frame (Network.Frame.appR (.lam t R)) hQstep)
            · -- the side condition transfers to `Q₁` by preservation
              refine hXeq ▸ ProphecyRedNC.commute ℱ (.lamapp t Q₁) R ?_
              rintro H rfl t' Q' hB
              simp only [Network.DegenerateFrame.lamapp.injEq] at hB
              obtain ⟨rfl, rfl⟩ := hB
              obtain ⟨ē', hSubset, hNotIn, hQty⟩ := hSide H rfl t Q rfl
              exact ⟨ē', hSubset, hNotIn,
                Network.ProcStep.preservation 𝔽 𝔻 hWFF hWFD Θ [] Q Q₁ t ē' hQty hQstep⟩

/-- Lemma 8 along a whole evaluation sequence. -/
theorem ncStep_postpone_star (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P P₁ S : Exp}
    (hP : Network.TypedN 𝔽 𝔻 Θ [] P τ ē)
    (hNC : ProphecyRedNC 𝔽 𝔻 Θ [] ē P P₁)
    (hStar : Network.ProcEpsStar 𝔽 𝔻 P₁ S) :
    ∃ Y, Network.ProcEpsStar 𝔽 𝔻 P Y ∧ (Y = S ∨ ProphecyRedNC 𝔽 𝔻 Θ [] ē Y S) := by
  induction hStar with
  | refl => exact ⟨P, .refl, Or.inr hNC⟩
  | tail hstar hstep ih =>
      obtain ⟨Y, hPY, hYcase⟩ := ih
      rcases hYcase with rfl | hNC'
      · exact ⟨_, hPY.tail hstep, Or.inl rfl⟩
      · obtain ⟨Z, hYZ, hZcase⟩ :=
          ncStep_postpone_eps hWFF hWFD (Network.ProcEpsStar.preservation hWFF hWFD hPY hP) hNC' hstep
        exact ⟨Z, hPY.tail hYZ, hZcase⟩

/-- Gluing step for the Main Lemma (Lemma 9): whatever `ncStep_postpone_star` left in front of the
internal step is either nothing at all or one more root rule. -/
theorem ncTail (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P Y S P' : Exp}
    (hP : Network.TypedN 𝔽 𝔻 Θ [] P τ ē)
    (hPY : Network.ProcEpsStar 𝔽 𝔻 P Y)
    (hcase : Y = S ∨ ProphecyRedNC 𝔽 𝔻 Θ [] ē Y S)
    (hInt : ParRedInt 𝔽 𝔻 Θ [] τ ē S P') :
    ParRedInt 𝔽 𝔻 Θ [] τ ē Y P' := by
  rcases hcase with rfl | hNC
  · exact hInt
  · exact .step [] τ ē Y S P' (Network.ProcEpsStar.preservation hWFF hWFD hPY hP) hNC hInt

end Prophecy
end EnChor
