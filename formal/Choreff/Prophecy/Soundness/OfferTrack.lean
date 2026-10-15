import Choreff.Prophecy.Completeness

/-!
# Tracking offers

Offers in evaluation position along prophecy steps: `OfferFail`, `OfferNodup`, `ParRed.offer_track`.
-/

-- Soundness of the prophecy relation (`lem:soundness-step`,
-- `thm:prophecy-soundness` of the appendix).
--
-- Shape of the argument.  Unlike completeness, no standardization is needed: a
-- prophecy step pushed past ONE real step leaves at most one real step on the
-- other side, and a `⇝*` residue on the side of the *result* — which is only
-- ever composed, never pushed again.  So the chain `P ⇝* P₀` is consumed one
-- step at a time (`proc_soundness`), a strip-lemma induction.
--
-- The single-step lemma is proved for a *parallel* step (`ParRed.strip`) because
-- `ParRed`'s congruence rules follow the term structure, which is what the real
-- step's decomposition (`ProcStep.*_decomp`) follows too; the network context
-- vs. evaluation-context overlap analysis of the appendix disappears.  A single
-- `⇝` is a `⇛` (`ParRed.ofProphecy`).
--
-- Three repairs relative to the appendix (see `Choreff/CLAUDE.md`, Prophecy soundness):
--   * the result of the real step must be typed (`recv` returns any constant);
--   * the offer being fired must have distinct labels (pruning keeps a sublist,
--     so this persists);
--   * a prune that removes the fired label is not excluded by hypothesis but
--     reported as a third outcome, `OfferFail`, which the network-level theorem
--     refutes with `SelectCoherent`.

namespace Choreff

open Network (Proc Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy

variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

-- ═══ Step infrastructure ════════════════════════════════════════════════════

/-- An offer is a leaf: no frame fills to it. -/
theorem offer_leaf {q : PName} {brs : List (BrLabel × Proc)} :
    (∀ (f : Network.Frame) (Z : Proc), Proc.offer q brs = f.fill Z → IsVal Z) ∧
      ¬ IsVal (Proc.offer q brs) := by
  refine ⟨fun f Z h => ?_, by simp [IsVal]⟩
  cases f <;> simp [Network.Frame.fill] at h

/-- Decomposing a term as "evaluation context around an offer" is unique. -/
theorem EvalCtx.offer_decomp_unique {ctx₁ ctx₂ : Network.EvalCtx} {q₁ q₂ : PName}
    {b₁ b₂ : List (BrLabel × Proc)}
    (h : ctx₁.fill (.offer q₁ b₁) = ctx₂.fill (.offer q₂ b₂)) : q₁ = q₂ ∧ b₁ = b₂ := by
  have := EvalCtx.leaf_unique offer_leaf.1 offer_leaf.1 offer_leaf.2 offer_leaf.2 ctx₁ h
  simp only [Proc.offer.injEq] at this
  exact this

theorem EvalCtx.fill_offer_not_isVal {ctx : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Proc)} : ¬ IsVal (ctx.fill (.offer q brs)) :=
  EvalCtx.fill_not_isVal (by simp [IsVal])

/-- `ℰ[raise_eff v]` does not step at all, provided `eff` is not caught in `ℰ`. -/
theorem ProcStep.raise_stuck {e : Effect} {v : Network.Val} {μ : Network.PLabel} {X : Proc} :
    ∀ (ctx : Network.EvalCtx), e ∉ ctx.boundHandlers →
      ¬ Network.ProcStep FSig D (ctx.fill (.raise e (.val v))) μ X := by
  intro ctx
  induction ctx using List.reverseRecOn generalizing X with
  | nil =>
      intro _ h
      obtain ⟨A₁, -, hA⟩ := ProcStep.raise_decomp h
      exact ProcStep.source_not_isVal hA (by simp [IsVal])
  | append_singleton rest f ih =>
      intro hNB h
      have hNB' : e ∉ Network.EvalCtx.boundHandlers rest := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      have hNV : ¬ IsVal (Network.EvalCtx.fill rest (.raise e (.val v))) := EvalCtx.fill_not_isVal (by simp [IsVal])
      rw [Network.EvalCtx.fill_snoc] at h
      cases f with
      | appL Q =>
          rcases ProcStep.app_decomp h with ⟨A₁, -, hA⟩ | ⟨-, -, -, hV⟩ | ⟨-, hV, -⟩
          · exact ih hNB' hA
          · exact hNV hV
          · exact hNV hV
      | appR u =>
          rcases ProcStep.app_decomp h with ⟨A₁, -, hA⟩ | ⟨B₁, -, hB, -⟩ | ⟨-, -, hV⟩
          · exact ProcStep.source_not_isVal hA (by simp [IsVal])
          · exact ih hNB' hB
          · exact hNV hV
      | ite Pt Pe =>
          rcases ProcStep.ite_decomp h with ⟨C₁, -, hC⟩ | ⟨-, hV⟩
          · exact ih hNB' hC
          · exact hNV hV
      | raise e' =>
          obtain ⟨A₁, -, hA⟩ := ProcStep.raise_decomp h
          exact ih hNB' hA
      | handle hd =>
          rcases ProcStep.handle_decomp h with ⟨A₁, -, hA⟩ | hRed
          · exact ih hNB' hA
          · generalize hS : Proc.handle (Network.EvalCtx.fill rest (.raise e (.val v))) hd = S
              at hRed
            cases hRed with
            | pReturn hd' w =>
                simp only [Proc.handle.injEq] at hS
                exact absurd hS.1 (Network.EvalCtx.fill_raise_ne_val rest _ _ _)
            | pHandle ctx' hd' w sig _ _ _ =>
                simp only [Proc.handle.injEq] at hS
                obtain ⟨hB, rfl⟩ := hS
                obtain ⟨-, rfl, -⟩ := Network.EvalCtx.raise_decomp_unique _ _ _ _ _ _ hB
                exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                  (Or.inr (by simp [Network.EvalCtx.boundHandlers])))
            | _ => simp at hS

/-- A silent redex at the root has exactly one step: its own contraction. -/
theorem ProcStep.root_silent_det (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {P P' P₁ : Proc} {μ : Network.PLabel}
    (hRed : Network.ProcRed FSig D P .silent P')
    (hStep : Network.ProcStep FSig D P μ P₁) : μ = .silent ∧ P₁ = P' := by
  cases hRed with
  | pApp ty body v =>
      have h := ProcStep.app_val_val hStep
      cases h; exact ⟨rfl, rfl⟩
  | pBot =>
      have h := ProcStep.app_val_val hStep
      cases h; exact ⟨rfl, rfl⟩
  | muBot t =>
      have h := ProcStep.mu_red hStep
      cases h; exact ⟨rfl, rfl⟩
  | pFix tf ty body v =>
      have h := ProcStep.app_val_val hStep
      cases h; exact ⟨rfl, rfl⟩
  | pIfTrue pt pe =>
      rcases ProcStep.ite_decomp hStep with ⟨C₁, -, hC⟩ | ⟨h, -⟩
      · exact absurd hC (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · cases h; exact ⟨rfl, rfl⟩
  | pIfFalse pt pe =>
      rcases ProcStep.ite_decomp hStep with ⟨C₁, -, hC⟩ | ⟨h, -⟩
      · exact absurd hC (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · cases h; exact ⟨rfl, rfl⟩
  | pDef f ps qs ty ē body hMem hLen =>
      have h := ProcStep.call_decomp hStep
      cases h with
      | pDef _ _ qs' ty' ē' body' hMem' _ =>
          refine ⟨rfl, ?_⟩
          -- procedure names are distinct, so the two definitions coincide
          have hEq := List.inj_on_of_nodup_map hWFD.1 hMem' hMem rfl
          simp only [Network.ProcDef.mk.injEq] at hEq
          obtain ⟨-, rfl, -, -, rfl⟩ := hEq
          rfl
  | pReturn hd v =>
      rcases ProcStep.handle_decomp hStep with ⟨A₁, -, hA⟩ | h
      · exact absurd hA (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · generalize hS : Proc.handle (.val v) hd = S at h
        cases h with
        | pReturn => cases hS; exact ⟨rfl, rfl⟩
        | pHandle ctx' hd' w sig _ _ _ =>
            simp only [Proc.handle.injEq] at hS
            exact absurd hS.1.symm (Network.EvalCtx.fill_raise_ne_val _ _ _ _)
        | _ => simp at hS
  | pHandle ctx hd v sig hNB hSig hName =>
      rcases ProcStep.handle_decomp hStep with ⟨A₁, -, hA⟩ | h
      · exact absurd hA (ProcStep.raise_stuck ctx hNB)
      · generalize hS : Proc.handle (ctx.fill (.raise hd.eff (.val v))) hd = S at h
        cases h with
        | pReturn hd' w =>
            simp only [Proc.handle.injEq] at hS
            exact absurd hS.1 (Network.EvalCtx.fill_raise_ne_val _ _ _ _)
        | pHandle ctx' hd' w sig' _ hSig' hName' =>
            simp only [Proc.handle.injEq] at hS
            obtain ⟨hB, rfl⟩ := hS
            obtain ⟨rfl, -, rfl⟩ := Network.EvalCtx.raise_decomp_unique _ _ _ _ _ _ hB
            have := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
            subst this
            exact ⟨rfl, rfl⟩
        | _ => simp at hS

-- ─── An offer at an evaluation position is not a silent redex ───────────────

/-- An evaluation context around an offer, with one frame peeled off: the frame is
the context's outermost one, and its hole holds the rest. -/
theorem EvalCtx.fill_offer_frame {ctx : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Proc)} {f : Network.Frame} {Z : Proc}
    (h : ctx.fill (.offer q brs) = f.fill Z) (hZ : ∀ w, Z ≠ .val w) :
    ∃ rest, ctx = rest ++ [f] ∧ Z = Network.EvalCtx.fill rest (.offer q brs) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
  · rw [Network.EvalCtx.fill_nil] at h
    cases f <;> simp [Network.Frame.fill] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    have hX : ∀ w, Network.EvalCtx.fill rest (.offer q brs) ≠ .val w := fun w hw =>
      EvalCtx.fill_offer_not_isVal (by rw [hw]; simp [IsVal])
    obtain ⟨rfl, hEq⟩ := Network.Frame.fill_inj_of_ne_val hX hZ h
    exact ⟨rest, rfl, hEq.symm⟩

theorem EvalCtx.fill_offer_ne_app_val {ctx : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Proc)} {a b : Network.Val} :
    ctx.fill (.offer q brs) ≠ .app (.val a) (.val b) := by
  intro h
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
  · simp [Network.EvalCtx.fill_nil] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    cases g <;> simp only [Network.Frame.fill, Proc.app.injEq, reduceCtorEq] at h
    · exact EvalCtx.fill_offer_not_isVal (by rw [h.1]; simp [IsVal])
    · exact EvalCtx.fill_offer_not_isVal (by rw [h.2]; simp [IsVal])

theorem EvalCtx.fill_offer_ne_ite_val {ctx : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Proc)} {a : Network.Val} {pt pe : Proc} :
    ctx.fill (.offer q brs) ≠ .ite (.val a) pt pe := by
  intro h
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
  · simp [Network.EvalCtx.fill_nil] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    cases g <;> simp only [Network.Frame.fill, Proc.ite.injEq, reduceCtorEq] at h
    exact EvalCtx.fill_offer_not_isVal (by rw [h.1]; simp [IsVal])

/-- A raise configuration and an offer cannot sit at the same evaluation position. -/
theorem EvalCtx.fill_offer_ne_fill_raise {ctx ctx' : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Proc)} {e : Effect} {v : Network.Val} :
    ctx.fill (.offer q brs) ≠ ctx'.fill (.raise e (.val v)) := by
  intro h
  have hRaise : ∀ (f : Network.Frame) (Z : Proc), Proc.raise e (.val v) = f.fill Z → IsVal Z := by
    intro f Z hf
    cases f <;> simp [Network.Frame.fill] at hf
    rw [← hf.2]; simp [IsVal]
  have := EvalCtx.leaf_unique offer_leaf.1 hRaise offer_leaf.2 (by simp [IsVal]) ctx h
  simp at this

/-- An offer in evaluation position under `v •` sits in the argument. -/
theorem EvalCtx.fill_offer_appR {ctx : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Proc)} {u : Network.Val} {Z : Proc}
    (h : ctx.fill (.offer q brs) = .app (.val u) Z) :
    ∃ rest, ctx = rest ++ [.appR u] ∧ Z = Network.EvalCtx.fill rest (.offer q brs) := by
  refine EvalCtx.fill_offer_frame (f := .appR u) h (fun w hw => ?_)
  subst hw
  exact EvalCtx.fill_offer_ne_app_val h

theorem ProcRed.silent_ne_offer_fill {R R' : Proc} {ctx : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Proc)}
    (h : Network.ProcRed FSig D R .silent R') : R ≠ ctx.fill (.offer q brs) := by
  intro hEq
  cases h with
  | pApp => exact EvalCtx.fill_offer_ne_app_val hEq.symm
  | pBot => exact EvalCtx.fill_offer_ne_app_val hEq.symm
  | pFix => exact EvalCtx.fill_offer_ne_app_val hEq.symm
  | pIfTrue => exact EvalCtx.fill_offer_ne_ite_val hEq.symm
  | pIfFalse => exact EvalCtx.fill_offer_ne_ite_val hEq.symm
  | pDef =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq; cases g <;> simp [Network.Frame.fill] at hEq
  | muBot =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq; cases g <;> simp [Network.Frame.fill] at hEq
  | pReturn hd v =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g <;> simp only [Network.Frame.fill, Proc.handle.injEq, reduceCtorEq] at hEq
        exact EvalCtx.fill_offer_not_isVal (by rw [← hEq.1]; simp [IsVal])
  | pHandle ctx' hd v sig =>
      obtain ⟨rest, -, hZ⟩ := EvalCtx.fill_offer_frame (f := .handle hd) hEq.symm
        (fun w => Network.EvalCtx.fill_raise_ne_val _ _ _ w)
      exact EvalCtx.fill_offer_ne_fill_raise hZ.symm

-- ─── The same, for a recursive offer (branch `handler-muoffer`) ─────────────

/-- A recursive offer is a leaf too. -/
theorem mu_leaf {t : Ty} {q : PName} {brs : List (BrLabel × Proc)} :
    (∀ (f : Network.Frame) (Z : Proc), Proc.mu t (.offer q brs) = f.fill Z → IsVal Z) ∧
      ¬ IsVal (Proc.mu t (.offer q brs)) := by
  refine ⟨fun f Z h => ?_, by simp [IsVal]⟩
  cases f <;> simp [Network.Frame.fill] at h

theorem EvalCtx.fill_mu_not_isVal {ctx : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Proc)} : ¬ IsVal (ctx.fill (.mu t (.offer q brs))) :=
  EvalCtx.fill_not_isVal (by simp [IsVal])

/-- An evaluation context around an offer, with one frame peeled off: the frame is
the context's outermost one, and its hole holds the rest. -/
theorem EvalCtx.fill_mu_frame {ctx : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Proc)} {f : Network.Frame} {Z : Proc}
    (h : ctx.fill (.mu t (.offer q brs)) = f.fill Z) (hZ : ∀ w, Z ≠ .val w) :
    ∃ rest, ctx = rest ++ [f] ∧ Z = Network.EvalCtx.fill rest (.mu t (.offer q brs)) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
  · rw [Network.EvalCtx.fill_nil] at h
    cases f <;> simp [Network.Frame.fill] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    have hX : ∀ w, Network.EvalCtx.fill rest (.mu t (.offer q brs)) ≠ .val w := fun w hw =>
      EvalCtx.fill_mu_not_isVal (by rw [hw]; simp [IsVal])
    obtain ⟨rfl, hEq⟩ := Network.Frame.fill_inj_of_ne_val hX hZ h
    exact ⟨rest, rfl, hEq.symm⟩

theorem EvalCtx.fill_mu_ne_app_val {ctx : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Proc)} {a b : Network.Val} :
    ctx.fill (.mu t (.offer q brs)) ≠ .app (.val a) (.val b) := by
  intro h
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
  · simp [Network.EvalCtx.fill_nil] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    cases g <;> simp only [Network.Frame.fill, Proc.app.injEq, reduceCtorEq] at h
    · exact EvalCtx.fill_mu_not_isVal (by rw [h.1]; simp [IsVal])
    · exact EvalCtx.fill_mu_not_isVal (by rw [h.2]; simp [IsVal])

theorem EvalCtx.fill_mu_ne_ite_val {ctx : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Proc)} {a : Network.Val} {pt pe : Proc} :
    ctx.fill (.mu t (.offer q brs)) ≠ .ite (.val a) pt pe := by
  intro h
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
  · simp [Network.EvalCtx.fill_nil] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    cases g <;> simp only [Network.Frame.fill, Proc.ite.injEq, reduceCtorEq] at h
    exact EvalCtx.fill_mu_not_isVal (by rw [h.1]; simp [IsVal])

/-- A raise configuration and an offer cannot sit at the same evaluation position. -/
theorem EvalCtx.fill_mu_ne_fill_raise {ctx ctx' : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Proc)} {e : Effect} {v : Network.Val} :
    ctx.fill (.mu t (.offer q brs)) ≠ ctx'.fill (.raise e (.val v)) := by
  intro h
  have hRaise : ∀ (f : Network.Frame) (Z : Proc), Proc.raise e (.val v) = f.fill Z → IsVal Z := by
    intro f Z hf
    cases f <;> simp [Network.Frame.fill] at hf
    rw [← hf.2]; simp [IsVal]
  have := EvalCtx.leaf_unique mu_leaf.1 hRaise mu_leaf.2 (by simp [IsVal]) ctx h
  simp at this

/-- An offer in evaluation position under `v •` sits in the argument. -/
theorem EvalCtx.fill_mu_appR {ctx : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Proc)} {u : Network.Val} {Z : Proc}
    (h : ctx.fill (.mu t (.offer q brs)) = .app (.val u) Z) :
    ∃ rest, ctx = rest ++ [.appR u] ∧ Z = Network.EvalCtx.fill rest (.mu t (.offer q brs)) := by
  refine EvalCtx.fill_mu_frame (f := .appR u) h (fun w hw => ?_)
  subst hw
  exact EvalCtx.fill_mu_ne_app_val h

theorem ProcRed.silent_ne_mu_fill {R R' : Proc} {ctx : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Proc)}
    (h : Network.ProcRed FSig D R .silent R') : R ≠ ctx.fill (.mu t (.offer q brs)) := by
  intro hEq
  cases h with
  | pApp => exact EvalCtx.fill_mu_ne_app_val hEq.symm
  | pBot => exact EvalCtx.fill_mu_ne_app_val hEq.symm
  | pFix => exact EvalCtx.fill_mu_ne_app_val hEq.symm
  | pIfTrue => exact EvalCtx.fill_mu_ne_ite_val hEq.symm
  | pIfFalse => exact EvalCtx.fill_mu_ne_ite_val hEq.symm
  | pDef =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq; cases g <;> simp [Network.Frame.fill] at hEq
  | muBot =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq; cases g <;> simp [Network.Frame.fill] at hEq
  | pReturn hd v =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g <;> simp only [Network.Frame.fill, Proc.handle.injEq, reduceCtorEq] at hEq
        exact EvalCtx.fill_mu_not_isVal (by rw [← hEq.1]; simp [IsVal])
  | pHandle ctx' hd v sig =>
      obtain ⟨rest, -, hZ⟩ := EvalCtx.fill_mu_frame (f := .handle hd) hEq.symm
        (fun w => Network.EvalCtx.fill_raise_ne_val _ _ _ w)
      exact EvalCtx.fill_mu_ne_fill_raise hZ.symm

/-- A plain offer and a recursive offer never sit at the same evaluation position. -/
theorem EvalCtx.fill_offer_ne_fill_mu {ctx ctx' : Network.EvalCtx} {q q' : PName}
    {brs brs' : List (BrLabel × Proc)} {t : Ty} :
    ctx.fill (.offer q brs) ≠ ctx'.fill (.mu t (.offer q' brs')) := by
  intro h
  have := EvalCtx.leaf_unique offer_leaf.1 mu_leaf.1 offer_leaf.2 mu_leaf.2 ctx h
  simp at this

/-- Decomposing a term as "evaluation context around a recursive offer" is unique. -/
theorem EvalCtx.mu_decomp_unique {ctx₁ ctx₂ : Network.EvalCtx} {t₁ t₂ : Ty} {q₁ q₂ : PName}
    {b₁ b₂ : List (BrLabel × Proc)}
    (h : ctx₁.fill (.mu t₁ (.offer q₁ b₁)) = ctx₂.fill (.mu t₂ (.offer q₂ b₂))) :
    q₁ = q₂ ∧ b₁ = b₂ := by
  have := EvalCtx.leaf_unique mu_leaf.1 mu_leaf.1 mu_leaf.2 mu_leaf.2 ctx₁ h
  simp only [Proc.mu.injEq, Proc.offer.injEq] at this
  exact ⟨this.2.1, this.2.2⟩

-- ═══ The failure outcome, and distinct labels ═══════════════════════════════

/-- The real step fires `&_q l`, but the prophecy side has pruned `l` from the
offer in evaluation position. -/
def OfferFail (μ : Network.PLabel) (P : Proc) : Prop :=
  ∃ q l ctx brs, μ = .offerL q l ∧ P = Network.EvalCtx.fill ctx (.offer q brs) ∧
    l ∉ brs.map Prod.fst

theorem OfferFail.frame {μ : Network.PLabel} {P : Proc} (f : Network.Frame)
    (h : OfferFail μ P) : OfferFail μ (f.fill P) := by
  obtain ⟨q, l, ctx, brs, rfl, rfl, hl⟩ := h
  exact ⟨q, l, ctx ++ [f], brs, rfl, (Network.EvalCtx.fill_snoc _ _ _).symm, hl⟩

/-- The offer in evaluation position (if any) has distinct labels. -/
def OfferNodup (P : Proc) : Prop :=
  (∀ ctx q brs, P = Network.EvalCtx.fill ctx (.offer q brs) → (brs.map Prod.fst).Nodup) ∧
  -- a recursive offer too (branch `handler-muoffer`): `muUnfold` turns it into a plain one
  (∀ ctx t q brs, P = Network.EvalCtx.fill ctx (.mu t (.offer q brs)) →
    (brs.map Prod.fst).Nodup)

theorem OfferNodup.frame_inv {P : Proc} (f : Network.Frame)
    (h : OfferNodup (f.fill P)) : OfferNodup P :=
  ⟨fun ctx q brs hP => h.1 (ctx ++ [f]) q brs (by rw [Network.EvalCtx.fill_snoc, hP]),
   fun ctx t q brs hP => h.2 (ctx ++ [f]) t q brs (by rw [Network.EvalCtx.fill_snoc, hP])⟩

-- ═══ Offer tracking (lem:prophecy-select, part 1) ═══════════════════════════

/-- One root rule keeps an offer in evaluation position, and only drops labels. -/
theorem ProphecyRed.offer_track {Γ : Network.TyCtx} {ē : List Effect} {P P' : Proc}
    (h : ProphecyRed FSig D Θ Γ ē P P') :
    ∀ ctx q brs, P = Network.EvalCtx.fill ctx (.offer q brs) →
      ∃ ctx' brs', P' = Network.EvalCtx.fill ctx' (.offer q brs') ∧
        (brs'.map Prod.fst).Sublist (brs.map Prod.fst) := by
  intro ctx q brs hP
  cases h with
  | compute R R' hRed => exact absurd hP (ProcRed.silent_ne_offer_fill hRed)
  | prune q' b b' hSub hNe =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp only [Network.EvalCtx.fill_nil, Proc.offer.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        exact ⟨[], b', rfl, hSub.map _⟩
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | muUnfold t q' b =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | botVar _ _ => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_offer_not_isVal
  | bottom P0 =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_offer_appR hP.symm
      exact ⟨rest ++ [.appR (.lam .bot (.val .bot))], brs,
        by rw [Network.EvalCtx.fill_snoc]; rfl, List.Sublist.refl _⟩
  | handleRet Q hd hSide =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP; simp at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g <;> simp only [Network.Frame.fill, Proc.handle.injEq, reduceCtorEq] at hP
        obtain ⟨hQ, rfl⟩ := hP
        exact ⟨rest ++ [.appR (.lam hd.retVarTy hd.retBody)], brs,
          by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, List.Sublist.refl _⟩
  | commute F B R hSide =>
      have hBnv : ∀ w, B.fill R ≠ .val w := by cases B <;> simp [Network.DegenerateFrame.fill]
      obtain ⟨rest, rfl, hR⟩ := EvalCtx.fill_offer_frame hP.symm hBnv
      cases B with
      | select p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', g, rfl⟩
          · simp [Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases g <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | offer p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', g, rfl⟩
          · simp only [Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil, Proc.offer.injEq] at hR
            obtain ⟨rfl, rfl⟩ := hR
            exact ⟨[], [(l, (Network.shiftFrame 0 0 F).fill R)],
              by simp [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount, Network.EvalCtx.fill_nil],
              by simp⟩
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases g <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | lamapp t Q =>
          simp only [Network.DegenerateFrame.fill] at hR
          obtain ⟨rest', rfl, rfl⟩ := EvalCtx.fill_offer_appR hR.symm
          refine ⟨rest' ++ [.appR (.lam t ((Network.shiftFrame 0 1 F).fill R))], brs, ?_,
            List.Sublist.refl _⟩
          simp [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount, Network.EvalCtx.fill_snoc,
            Network.Frame.fill]

/-- A parallel step out of a value lands on a value. -/
theorem ParRed.val_to_val {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {u : Network.Val}
    {P' : Proc} (h : ParRed FSig D Θ Γ τ ē (.val u) P') : ∃ u', P' = .val u' := by
  generalize hS : (Proc.val u) = S at h
  induction h generalizing u with
  | bot => exact ⟨_, rfl⟩
  | var => exact ⟨_, rfl⟩
  | const => exact ⟨_, rfl⟩
  | send => exact ⟨_, rfl⟩
  | recv => exact ⟨_, rfl⟩
  | abs => exact ⟨_, rfl⟩
  | fix => exact ⟨_, rfl⟩
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hS
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      exact ih rfl
  | _ => simp at hS

/-- The `offer` congruence keeps the label list exactly. -/
theorem labels_eq_of_pointwise {brs brs' : List (BrLabel × Proc)}
    (h : ∀ i : Nat, (brs[i]?).map Prod.fst = (brs'[i]?).map Prod.fst) :
    brs.map Prod.fst = brs'.map Prod.fst := by
  apply List.ext_getElem?
  intro i
  simpa [List.getElem?_map] using h i

/-- `lem:prophecy-select` (1), at `⇛`: an offer in evaluation position stays in
evaluation position, and its labels only shrink (as a sublist, so distinctness
is kept). -/
theorem ParRed.offer_track {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē P P') :
    ∀ ctx q brs, P = Network.EvalCtx.fill ctx (.offer q brs) →
      ∃ ctx' brs', P' = Network.EvalCtx.fill ctx' (.offer q brs') ∧
        (brs'.map Prod.fst).Sublist (brs.map Prod.fst) := by
  induction h with
  | bot | var | const | send | recv | abs | fix =>
      intro ctx q brs hP
      exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_offer_not_isVal
  | call =>
      intro ctx q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | choose =>
      intro ctx q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | mu =>
      intro ctx q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | muBot =>
      intro ctx q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | offer Γ' p b b' τ' ē' hp hNe hLbl _ _ =>
      intro ctx q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp only [Network.EvalCtx.fill_nil, Proc.offer.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        exact ⟨[], b', rfl, (labels_eq_of_pointwise hLbl) ▸ List.Sublist.refl _⟩
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      intro ctx q brs hP
      obtain ⟨ctx₁, brs₁, hA₁, hSub₁⟩ := ProphecyRed.offer_track hRed ctx q brs hP
      obtain ⟨ctx₂, brs₂, hA', hSub₂⟩ := ih ctx₁ q brs₁ hA₁
      exact ⟨ctx₂, brs₂, hA', hSub₂.trans hSub₁⟩
  | app Γ' P1 P1' P2 P2' _ _ ē' h1 h2 ih1 ih2
  | appBot Γ' P1 P1' P2 P2' ē' h1 h2 ih1 ih2 =>
      intro ctx q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | appL Q =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ctx', brs', h', hs⟩ := ih1 rest q brs rfl
            exact ⟨ctx' ++ [.appL P2'], brs', by rw [Network.EvalCtx.fill_snoc, h']; rfl, hs⟩
        | appR u =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            obtain ⟨ctx', brs', h', hs⟩ := ih2 rest q brs rfl
            exact ⟨ctx' ++ [.appR u'], brs', by rw [Network.EvalCtx.fill_snoc, h']; rfl, hs⟩
        | _ => simp [Network.Frame.fill] at hP
  | ite Γ' Pc Pc' P1 P1' P2 P2' t ē' hc h1 h2 ihc =>
      intro ctx q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | ite A B =>
            simp only [Network.Frame.fill, Proc.ite.injEq] at hP
            obtain ⟨rfl, rfl, rfl⟩ := hP
            obtain ⟨ctx', brs', h', hs⟩ := ihc rest q brs rfl
            exact ⟨ctx' ++ [.ite P1' P2'], brs', by rw [Network.EvalCtx.fill_snoc, h']; rfl, hs⟩
        | _ => simp [Network.Frame.fill] at hP
  | handle Γ' qs Pb Pb' eff tx tk tr eb eb' rb rb' t ē' sig
      _ _ _ _ _ _ _ _ _ _ _ _ _ ihBody =>
      intro ctx q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | handle hd =>
            simp only [Network.Frame.fill, Proc.handle.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ctx', brs', h', hs⟩ := ihBody rest q brs rfl
            exact ⟨ctx' ++ [.handle (.mk eff tx tk eb' tr rb')], brs',
              by rw [Network.EvalCtx.fill_snoc, h']; rfl, hs⟩
        | _ => simp [Network.Frame.fill] at hP
  | raise Γ' sig eff A A' _ _ _ _ _ _ ih =>
      intro ctx q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | raise e =>
            simp only [Network.Frame.fill, Proc.raise.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ctx', brs', h', hs⟩ := ih rest q brs rfl
            exact ⟨ctx' ++ [.raise eff], brs', by rw [Network.EvalCtx.fill_snoc, h']; rfl, hs⟩
        | _ => simp [Network.Frame.fill] at hP

-- ─── Tracking a recursive offer (branch `handler-muoffer`) ─────────────────

end Prophecy
end Choreff
