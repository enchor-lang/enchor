import Choreff.Prophecy.Par.Basic

/-!
# Internal parallel reduction

`ParRedInt` (no contraction at the active position), `StrongPar`, and `ncStep_postpone` (Lemma R).
-/

namespace Choreff
open Network (Proc Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

inductive ProphecyRedNC (FSig : List Network.EffSig) (D : List Network.ProcDef)
    (Θ : Network.PCtx) (Γ : Network.TyCtx) (ē : List Effect) : Proc → Proc → Prop where
  | prune (q : PName) (branches branches' : List (BrLabel × Proc))
      (hSub : branches'.Sublist branches) (hNonempty : branches' ≠ []) :
      ProphecyRedNC FSig D Θ Γ ē (Proc.offer q branches) (Proc.offer q branches')
  | commute (F : Network.Frame) (B : Network.DegenerateFrame) (P : Proc)
      (hSide : ∀ (h : Network.Handler), F = Network.Frame.handle h →
          ∀ (t : Ty) (Q : Proc), B = Network.DegenerateFrame.lamapp t Q →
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

  -- the same two positions, at `⊥` (`NTAppBot`)
  | appLBot (Γ : Network.TyCtx) (P1 P1' P2 P2' : Proc) (ē : List Effect) :
      ¬ IsVal P1 →
      ParRedInt FSig D Θ Γ .bot ē P1 P1' →
      ParRed FSig D Θ Γ .bot ē P2 P2' →
      ParRedInt FSig D Θ Γ .bot ē (.app P1 P2) (.app P1' P2')

  | appRBot (Γ : Network.TyCtx) (P1 P1' P2 P2' : Proc) (ē : List Effect) :
      ParRedInt FSig D Θ Γ .bot ē P1 P1' →
      ParRedInt FSig D Θ Γ .bot ē P2 P2' →
      ParRedInt FSig D Θ Γ .bot ē (.app P1 P2) (.app P1' P2')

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
      ParRedInt FSig D Θ Γ (Network.substPNamesTy qs ps τ) (Network.substPNamesEffSet qs ps ē)
        (.call f ps) (.call f ps)

  -- the handled body is active; the clauses are not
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
      Network.EffSet.Sub Θ ē₁ ē₂ →
      ParRedInt FSig D Θ Γ τ₂ ē₂ P P'

/-- `ParRedInt.handle` with the signature's parameters named `qs`. -/
theorem ParRedInt.handle_qs {FSig : List Network.EffSig} {D : List Network.ProcDef}
    {Θ : Network.PCtx} (Γ : Network.TyCtx) (qs : List PName) (P P' : Proc)
    (eff : Effect) (tx tk tr : Ty) (eb eb' rb rb' : Proc) (τ : Ty) (ē : List Effect)
    (sig : Network.EffSig) (hSig : sig ∈ FSig) (hName : sig.name = eff.name)
    (hSigPs : sig.params = qs) (hLen : eff.params.length = qs.length) (hNodup : eff.params.Nodup)
    (hTx : tx = Network.substPNamesTy qs eff.params sig.argType)
    (hTk : tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ē τ)
    (hEff : ParRed FSig D Θ (tk :: tx :: Γ) τ ē eb eb')
    (hRet : ParRed FSig D Θ (tr :: Γ) τ ē rb rb')
    (hBody : ParRedInt FSig D Θ Γ tr (eff :: ē) P P') :
    ParRedInt FSig D Θ Γ τ ē
      (.handle P (.mk eff tx tk eb tr rb)) (.handle P' (.mk eff tx tk eb' tr rb')) := by
  subst hSigPs
  exact .handle Γ P P' eff tx tk tr eb eb' rb rb' τ ē sig hSig hName hLen hNodup hTx hTk
    hEff hRet hBody

theorem ParRedInt.toPar {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRedInt FSig D Θ Γ τ ē P P') : ParRed FSig D Θ Γ τ ē P P' := by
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
  | mu τk τ ē q brs brs' hk hPn hq hNe hLbl hBrs =>
      exact .mu _ τk τ ē q brs brs' hk hPn hq hNe hLbl hBrs
  | muBot τk τ ē hk hPn hB => exact .muBot _ τk τ ē hk hPn hB
  | call f ps qs τ ē body hD hLen hNodup hΘ => exact .call _ f ps qs τ ē body hD hLen hNodup hΘ
  | handle P P' eff tx tk tr eb eb' rb rb' τ ē sig hSig hName hLen hNodup hTx hTk hEff hRet _ ih =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      exact .handle_qs _ qs _ _ eff tx tk tr _ _ _ _ τ ē sig hSig hName hPs hLen hNodup
        hTx hTk hEff hRet ih
  | raise sig eff P P' hSig hName hLen hNodup hPs _ ih =>
      exact .raise _ sig eff _ _ hSig hName hLen hNodup hPs ih
  | sub P P' τ₁ τ₂ ē₁ ē₂ _ hT hE ih => exact .sub _ _ _ τ₁ τ₂ ē₁ ē₂ ih hT hE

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

theorem ParRedInt.isVal_iff {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRedInt FSig D Θ Γ τ ē P P') : IsVal P ↔ IsVal P' := by
  induction h with
  | step τ ē P P₁ P' hP hNC _ ih =>
      refine Iff.trans ?_ ih
      cases hNC with
      | prune q brs brs' _ _ => simp [IsVal]
      | commute Fr B P _ =>
          cases Fr <;> cases B <;>
            simp [IsVal, Network.Frame.fill, Network.DegenerateFrame.fill]
      | handleRet P hd _ => simp [IsVal]
      | bottom P => simp [IsVal]
      | botVar _ _ => simp [IsVal]
      | muUnfold t q brs => simp [IsVal, Network.substProc]
  | val τ ē v v' h => simp [IsVal]
  | appL P1 P1' P2 P2' τ τ' ē _ _ _ _ => simp [IsVal]
  | appR P1 P1' P2 P2' τ τ' ē _ _ _ _ => simp [IsVal]
  | appLBot P1 P1' P2 P2' ē _ _ _ _ => simp [IsVal]
  | appRBot P1 P1' P2 P2' ē _ _ _ _ => simp [IsVal]
  | ite P P' P1 P1' P2 P2' τ ē _ _ _ _ => simp [IsVal]
  | choose p l P P' τ ē _ _ => simp [IsVal]
  | offer p brs brs' τ ē _ _ _ _ => simp [IsVal]
  | call f ps qs τ ē body _ _ _ _ => simp [IsVal]
  | mu τk τ ē q brs brs' _ _ _ _ _ _ => simp [IsVal]
  | muBot τk τ ē _ _ _ => simp [IsVal]
  | handle P P' eff tx tk tr eb eb' rb rb' τ ē sig =>
      simp [IsVal]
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

theorem StrongPar.appLBot {Γ : Network.TyCtx} {ē : List Effect}
    {P1 P1' P2 P2' : Proc}
    (h1 : StrongPar FSig D Θ Γ .bot ē P1 P1')
    (h2 : ParRed FSig D Θ Γ .bot ē P2 P2')
    (hNV : ¬ IsVal P1') :
    StrongPar FSig D Θ Γ .bot ē (.app P1 P2) (.app P1' P2') := by
  obtain ⟨hPar, S, hStar, hInt⟩ := h1
  refine ⟨.appBot Γ _ _ _ _ ē hPar h2, .app S P2, ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      SilentStar.under_frame (FSig := FSig) (D := D) (Network.Frame.appL P2) hStar
  · exact .appLBot Γ S P1' P2 P2' ē (fun hv => hNV (hInt.isVal_iff.mp hv)) hInt h2

/-- Lemma 3, at `⊥`. -/
theorem StrongPar.appBot {Γ : Network.TyCtx} {ē : List Effect}
    {P1 P1' P2 P2' : Proc}
    (h1 : StrongPar FSig D Θ Γ .bot ē P1 P1')
    (h2 : StrongPar FSig D Θ Γ .bot ē P2 P2') :
    StrongPar FSig D Θ Γ .bot ē (.app P1 P2) (.app P1' P2') := by
  by_cases hNV : IsVal P1'
  · obtain ⟨hPar1, S, hStar1, hInt1⟩ := h1
    obtain ⟨hPar2, T, hStar2, hInt2⟩ := h2
    have hSval : IsVal S := hInt1.isVal_iff.mpr hNV
    match S, hSval with
    | .val u, _ =>
        have sA : SilentStar FSig D (.app P1 P2) (.app (.val u) P2) := by
          simpa [Network.Frame.fill] using
            SilentStar.under_frame (FSig := FSig) (D := D) (Network.Frame.appL P2) hStar1
        have sB : SilentStar FSig D (.app (.val u) P2) (.app (.val u) T) := by
          simpa [Network.Frame.fill] using
            SilentStar.under_frame (FSig := FSig) (D := D) (Network.Frame.appR u) hStar2
        exact ⟨.appBot Γ _ _ _ _ ē hPar1 hPar2, .app (.val u) T, sA.trans sB,
          .appRBot Γ (.val u) P1' T P2' ē hInt1 hInt2⟩
  · exact h1.appLBot h2.1 hNV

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
    (hEff : ParRed FSig D Θ (tk :: tx :: Γ) τ ē eb eb')
    (hRet : ParRed FSig D Θ (tr :: Γ) τ ē rb rb')
    (hBody : StrongPar FSig D Θ Γ tr (eff :: ē) P P') :
    StrongPar FSig D Θ Γ τ ē
      (.handle P (.mk eff tx tk eb tr rb)) (.handle P' (.mk eff tx tk eb' tr rb')) := by
  obtain ⟨hPar, S, hStar, hInt⟩ := hBody
  refine ⟨.handle_qs Γ qs _ _ eff tx tk tr _ _ _ _ τ ē sig hSig hName hPs hLen hNodup hTx hTk
      hEff hRet hPar,
    .handle S (.mk eff tx tk eb tr rb), ?_, ?_⟩
  · simpa [Network.Frame.fill] using
      SilentStar.under_frame (FSig := FSig) (D := D)
        (Network.Frame.handle (.mk eff tx tk eb tr rb)) hStar
  · exact .handle_qs Γ qs S P' eff tx tk tr eb eb' rb rb' τ ē sig hSig hName hPs hLen hNodup
      hTx hTk hEff hRet hInt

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
  | appL Q => simp [Network.Frame.subst, Network.shiftFrame, Network.subst_shift_cancel]
  | appR u => simp [Network.Frame.subst, Network.shiftFrame, Network.subst_shift_cancel_val]
  | ite Pt Pe => simp [Network.Frame.subst, Network.shiftFrame, Network.subst_shift_cancel]
  | handle h =>
      cases h with
      | mk e tx tk be tr br =>
          simp [Network.Frame.subst, Network.shiftFrame, Network.shiftHandler,
            Network.substHandler, Network.subst_shift_cancel]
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
            obtain ⟨-, -, hArg⟩ := (Network.TypedN.inv_app FSig D hWFF hWFD Θ [] _ _ τ ē hP).resolve_left
              (fun ⟨_, hFun, _⟩ =>
                nomatch Network.TySub.bot_left (Network.TypedN.inv_bot FSig D Θ [] _ _ hFun) rfl)
            have hwBot : Network.TypedN FSig D Θ [] (.val w) .bot [] :=
              Network.TypedN.val_effectFree FSig D Θ [] w .bot ē hArg
            have hw : w = .bot := by
              rcases Network.val_bot hwBot with ⟨i, rfl⟩ | rfl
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
              Network.ProcStep.preservation FSig D hWFF hWFD Θ [] Q Q₁ _ ē' hQty hQstep⟩
  | commute F B R hSide =>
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
              simp only [Network.DegenerateFrame.lamapp.injEq] at hB
              obtain ⟨rfl, rfl⟩ := hB
              obtain ⟨ē', hSubset, hNotIn, hQty⟩ := hSide h rfl t Q rfl
              exact ⟨ē', hSubset, hNotIn,
                Network.ProcStep.preservation FSig D hWFF hWFD Θ [] Q Q₁ t ē' hQty hQstep⟩

theorem SilentStar.preservation (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (hStar : SilentStar FSig D P P') (hP : Network.TypedN FSig D Θ Γ P τ ē) :
    Network.TypedN FSig D Θ Γ P' τ ē := by
  induction hStar with
  | refl => exact hP
  | tail _ hstep ih => exact Network.ProcStep.preservation FSig D hWFF hWFD Θ Γ _ _ τ ē ih hstep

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
theorem ncTail (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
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

end Prophecy
end Choreff
