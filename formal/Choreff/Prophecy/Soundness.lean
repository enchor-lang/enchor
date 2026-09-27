import Choreff.Prophecy.Completeness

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
-- step's decomposition (`ProcStep.*_decomp`) follows too; the degenerate-context
-- vs. evaluation-context overlap analysis of the appendix disappears.  A single
-- `⇝` is a `⇛` (`ParRed.ofProphecy`).
--
-- Three repairs relative to the appendix (see ../../CLAUDE.md):
--   * the result of the real step must be typed (`recv` returns any constant);
--   * the offer being fired must have distinct labels (pruning keeps a sublist,
--     so this persists);
--   * a prune that removes the fired label is not excluded by hypothesis but
--     reported as a third outcome, `OfferFail`, which the network-level theorem
--     refutes with `SelectCoherent`.

namespace Choreff

open Network (Proc Ty TyCtx PCtx TypedN pnProc EffSig ProcDef WFProcDefs WFEffSigs)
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

theorem OfferNodup.of_erase {P P' : Proc} (hE : Network.eraseProc P = Network.eraseProc P')
    (h : OfferNodup P) : OfferNodup P' := by
  refine ⟨fun ctx q brs hP => ?_, fun ctx t q brs hP => ?_⟩
  · subst hP
    obtain ⟨ctx', brs', rfl, -, hl⟩ := Network.eraseProc_eq_offer_fill hE
    rw [← hl]; exact h.1 ctx' q brs' rfl
  · subst hP
    obtain ⟨ctx', t', brs', rfl, -, hl⟩ := Network.eraseProc_eq_mu_offer_fill hE
    rw [← hl]; exact h.2 ctx' t' q brs' rfl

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
  | botLam => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_offer_not_isVal
  | botVar _ _ => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_offer_not_isVal
  | bottom P0 =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_offer_appR hP.symm
      exact ⟨rest ++ [.appR (.lam .bot (.val .bot))], brs,
        by rw [Network.EvalCtx.fill_snoc]; rfl, List.Sublist.refl _⟩
  | narrow τ₀ τ' B Q _ _ _ =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_offer_appR hP.symm
      exact ⟨rest ++ [.appR (.lam τ' B)], brs,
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
      have hBnv : ∀ w, B.fill R ≠ .val w := by cases B <;> simp [DegenerateFrame.fill]
      obtain ⟨rest, rfl, hR⟩ := EvalCtx.fill_offer_frame hP.symm hBnv
      cases B with
      | select p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', g, rfl⟩
          · simp [DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases g <;> simp [DegenerateFrame.fill, Network.Frame.fill] at hR
      | offer p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', g, rfl⟩
          · simp only [DegenerateFrame.fill, Network.EvalCtx.fill_nil, Proc.offer.injEq] at hR
            obtain ⟨rfl, rfl⟩ := hR
            exact ⟨[], [(l, (Network.shiftFrame 0 0 F).fill R)],
              by simp [DegenerateFrame.fill, DegenerateFrame.binderCount, Network.EvalCtx.fill_nil],
              by simp⟩
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases g <;> simp [DegenerateFrame.fill, Network.Frame.fill] at hR
      | lamapp t Q =>
          simp only [DegenerateFrame.fill] at hR
          obtain ⟨rest', rfl, rfl⟩ := EvalCtx.fill_offer_appR hR.symm
          refine ⟨rest' ++ [.appR (.lam t ((Network.shiftFrame 0 1 F).fill R))], brs, ?_,
            List.Sublist.refl _⟩
          simp [DegenerateFrame.fill, DegenerateFrame.binderCount, Network.EvalCtx.fill_snoc,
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
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      subst hS
      obtain ⟨u₁, rfl, -⟩ := Network.eraseProc_eq_val hE.symm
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
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      intro ctx q brs hP
      subst hP
      obtain ⟨ctx₁, brs₁, hA₁, -, hl⟩ := Network.eraseProc_eq_offer_fill hE.symm
      obtain ⟨ctx₂, brs₂, hA', hSub₂⟩ := ih ctx₁ q brs₁ hA₁
      exact ⟨ctx₂, brs₂, hA', hl ▸ hSub₂⟩
  | app Γ' P1 P1' P2 P2' t τ' ē' h1 h2 ih1 ih2 =>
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

/-- Where a recursive offer in evaluation position goes: it stays (same labels), or it
has been unrolled into a plain offer (labels only dropped, by later prunes). -/
def MuTrack (P : Proc) (q : PName) (brs : List (BrLabel × Proc)) : Prop :=
  (∃ ctx t brs', P = Network.EvalCtx.fill ctx (.mu t (.offer q brs')) ∧
    brs'.map Prod.fst = brs.map Prod.fst) ∨
  (∃ ctx brs', P = Network.EvalCtx.fill ctx (.offer q brs') ∧
    (brs'.map Prod.fst).Sublist (brs.map Prod.fst))

theorem MuTrack.frame {P : Proc} {q : PName} {brs : List (BrLabel × Proc)} (f : Network.Frame)
    (h : MuTrack P q brs) : MuTrack (f.fill P) q brs := by
  rcases h with ⟨ctx, t, brs', rfl, hl⟩ | ⟨ctx, brs', rfl, hl⟩
  · exact Or.inl ⟨ctx ++ [f], t, brs', (Network.EvalCtx.fill_snoc _ _ _).symm, hl⟩
  · exact Or.inr ⟨ctx ++ [f], brs', (Network.EvalCtx.fill_snoc _ _ _).symm, hl⟩

theorem substBrs_labels (i : Nat) (v : Network.Val) (brs : List (BrLabel × Proc)) :
    (Network.substBrs i v brs).map Prod.fst = brs.map Prod.fst := by
  rw [Network.substBrs_eq_map, List.map_map]; rfl

/-- One root rule on a term with a recursive offer in evaluation position. -/
theorem ProphecyRed.mu_track {Γ : Network.TyCtx} {ē : List Effect} {P P' : Proc}
    (h : ProphecyRed FSig D Θ Γ ē P P') :
    ∀ ctx t q brs, P = Network.EvalCtx.fill ctx (.mu t (.offer q brs)) → MuTrack P' q brs := by
  intro ctx t q brs hP
  cases h with
  | compute R R' hRed => exact absurd hP (ProcRed.silent_ne_mu_fill hRed)
  | prune q' b b' _ _ =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | muUnfold t' q' b =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp only [Network.EvalCtx.fill_nil, Proc.mu.injEq, Proc.offer.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        refine Or.inr ⟨[], Network.substBrs 0
          (.lam .bot (Network.shiftProc 0 1 (.mu t' (.offer q' b)))) (Network.substBrs 1 .bot b),
          by simp [Network.substProc, Network.EvalCtx.fill_nil], ?_⟩
        rw [substBrs_labels, substBrs_labels]
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | botLam => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_mu_not_isVal
  | botVar _ _ => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_mu_not_isVal
  | bottom P0 =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_mu_appR hP.symm
      exact Or.inl ⟨rest ++ [.appR (.lam .bot (.val .bot))], t, brs,
        by rw [Network.EvalCtx.fill_snoc]; rfl, rfl⟩
  | narrow τ₀ τ' B Q _ _ _ =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_mu_appR hP.symm
      exact Or.inl ⟨rest ++ [.appR (.lam τ' B)], t, brs,
        by rw [Network.EvalCtx.fill_snoc]; rfl, rfl⟩
  | handleRet Q hd hSide =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP; simp at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g <;> simp only [Network.Frame.fill, Proc.handle.injEq, reduceCtorEq] at hP
        obtain ⟨hQ, rfl⟩ := hP
        exact Or.inl ⟨rest ++ [.appR (.lam hd.retVarTy hd.retBody)], t, brs,
          by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, rfl⟩
  | commute F B R hSide =>
      have hBnv : ∀ w, B.fill R ≠ .val w := by cases B <;> simp [DegenerateFrame.fill]
      obtain ⟨rest, rfl, hR⟩ := EvalCtx.fill_mu_frame hP.symm hBnv
      cases B with
      | select p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', g, rfl⟩
          · simp [DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases g <;> simp [DegenerateFrame.fill, Network.Frame.fill] at hR
      | offer p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', g, rfl⟩
          · simp [DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases g <;> simp [DegenerateFrame.fill, Network.Frame.fill] at hR
      | lamapp t' Q =>
          simp only [DegenerateFrame.fill] at hR
          obtain ⟨rest', rfl, rfl⟩ := EvalCtx.fill_mu_appR hR.symm
          refine Or.inl ⟨rest' ++ [.appR (.lam t' ((Network.shiftFrame 0 1 F).fill R))], t, brs,
            ?_, rfl⟩
          simp [DegenerateFrame.fill, DegenerateFrame.binderCount, Network.EvalCtx.fill_snoc,
            Network.Frame.fill]

/-- A parallel step on a term with a recursive offer in evaluation position. -/
theorem ParRed.mu_track {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē P P') :
    ∀ ctx t q brs, P = Network.EvalCtx.fill ctx (.mu t (.offer q brs)) → MuTrack P' q brs := by
  induction h with
  | bot | var | const | send | recv | abs | fix =>
      intro ctx t q brs hP
      exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_mu_not_isVal
  | call | choose | offer | muBot =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | mu Γ' τk t' ē' p b b' hk hPn hp hNe hLbl _ _ =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp only [Network.EvalCtx.fill_nil, Proc.mu.injEq, Proc.offer.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        exact Or.inl ⟨[], τk, b', rfl, (labels_eq_of_pointwise hLbl).symm⟩
      · rw [Network.EvalCtx.fill_snoc] at hP; cases g <;> simp [Network.Frame.fill] at hP
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | step Γ' τ' ē' A A₁ A' hA hRed hRest ih =>
      intro ctx t q brs hP
      rcases ProphecyRed.mu_track hRed ctx t q brs hP with
        ⟨ctx₁, t₁, brs₁, hA₁, hl₁⟩ | ⟨ctx₁, brs₁, hA₁, hl₁⟩
      · rcases ih ctx₁ t₁ q brs₁ hA₁ with ⟨ctx₂, t₂, brs₂, hA', hl₂⟩ | ⟨ctx₂, brs₂, hA', hl₂⟩
        · exact Or.inl ⟨ctx₂, t₂, brs₂, hA', hl₂.trans hl₁⟩
        · exact Or.inr ⟨ctx₂, brs₂, hA', hl₁ ▸ hl₂⟩
      · obtain ⟨ctx₂, brs₂, hA', hl₂⟩ := hRest.offer_track ctx₁ q brs₁ hA₁
        exact Or.inr ⟨ctx₂, brs₂, hA', hl₂.trans hl₁⟩
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      intro ctx t q brs hP
      subst hP
      obtain ⟨ctx₁, t₁, brs₁, hA₁, -, hl⟩ := Network.eraseProc_eq_mu_offer_fill hE.symm
      rcases ih ctx₁ t₁ q brs₁ hA₁ with ⟨ctx₂, t₂, brs₂, hA', hl₂⟩ | ⟨ctx₂, brs₂, hA', hl₂⟩
      · exact Or.inl ⟨ctx₂, t₂, brs₂, hA', hl₂.trans hl⟩
      · exact Or.inr ⟨ctx₂, brs₂, hA', hl ▸ hl₂⟩
  | app Γ' P1 P1' P2 P2' t' τ' ē' h1 h2 ih1 ih2 =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | appL Q =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            exact (ih1 rest t q brs rfl).frame (.appL P2')
        | appR u =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            exact (ih2 rest t q brs rfl).frame (.appR u')
        | _ => simp [Network.Frame.fill] at hP
  | ite Γ' Pc Pc' P1 P1' P2 P2' t' ē' hc h1 h2 ihc =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | ite A B =>
            simp only [Network.Frame.fill, Proc.ite.injEq] at hP
            obtain ⟨rfl, rfl, rfl⟩ := hP
            exact (ihc rest t q brs rfl).frame (.ite P1' P2')
        | _ => simp [Network.Frame.fill] at hP
  | handle Γ' qs Pb Pb' eff tx tk tr eb eb' rb rb' t' ē' sig
      _ _ _ _ _ _ _ _ _ _ _ _ _ ihBody =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | handle hd =>
            simp only [Network.Frame.fill, Proc.handle.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            exact (ihBody rest t q brs rfl).frame (.handle (.mk eff tx tk eb' tr rb'))
        | _ => simp [Network.Frame.fill] at hP
  | raise Γ' sig eff A A' _ _ _ _ _ _ ih =>
      intro ctx t q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, g, rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases g with
        | raise e =>
            simp only [Network.Frame.fill, Proc.raise.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            exact (ih rest t q brs rfl).frame (.raise eff)
        | _ => simp [Network.Frame.fill] at hP

/-- A failure persists along a parallel step. -/
theorem OfferFail.par {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {μ : Network.PLabel}
    {P P' : Proc} (hF : OfferFail μ P) (h : ParRed FSig D Θ Γ τ ē P P') : OfferFail μ P' := by
  obtain ⟨q, l, ctx, brs, rfl, rfl, hl⟩ := hF
  obtain ⟨ctx', brs', rfl, hs⟩ := h.offer_track ctx q brs rfl
  exact ⟨q, l, ctx', brs', rfl, rfl, fun hm => hl (hs.subset hm)⟩

/-- A term whose fireable offer is a plain offer with distinct labels. -/
theorem OfferNodup.of_offer {ctx : Network.EvalCtx} {q : PName} {brs : List (BrLabel × Proc)}
    (h : (brs.map Prod.fst).Nodup) : OfferNodup (Network.EvalCtx.fill ctx (.offer q brs)) :=
  ⟨fun ctx' q' brs' hEq => by
    obtain ⟨-, rfl⟩ := EvalCtx.offer_decomp_unique hEq.symm; exact h,
   fun ctx' t q' brs' hEq => absurd hEq EvalCtx.fill_offer_ne_fill_mu⟩

/-- Distinct labels follow a tracked recursive offer. -/
theorem OfferNodup.of_track {P P' : Proc} {ctx : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Proc)}
    (hN : OfferNodup P) (hP : P = Network.EvalCtx.fill ctx (.mu t (.offer q brs)))
    (hT : MuTrack P' q brs) : OfferNodup P' := by
  have hnd := hN.2 ctx t q brs hP
  rcases hT with ⟨ctx', t', brs', rfl, hl⟩ | ⟨ctx', brs', rfl, hl⟩
  · refine ⟨fun c q' b hEq => absurd hEq.symm EvalCtx.fill_offer_ne_fill_mu, ?_⟩
    intro c t'' q' b hEq
    obtain ⟨-, rfl⟩ := EvalCtx.mu_decomp_unique hEq.symm
    rw [hl]; exact hnd
  · exact OfferNodup.of_offer (hl.nodup hnd)

/-- Distinct labels persist along a parallel step — for the offer the real step
fires, which is the only one `ParRed.strip` asks about. -/
theorem OfferNodup.par {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    {ctx : Network.EvalCtx} {q : PName} {brs : List (BrLabel × Proc)}
    (hN : OfferNodup P) (hP : P = Network.EvalCtx.fill ctx (.offer q brs))
    (h : ParRed FSig D Θ Γ τ ē P P') : OfferNodup P' := by
  obtain ⟨ctx', brs', rfl, hs⟩ := h.offer_track ctx q brs hP
  exact OfferNodup.of_offer (hs.nodup (hN.1 ctx q brs hP))

-- ═══ Root rules against a real step ═════════════════════════════════════════

/-- A step of `f[X]`, `X` not a value: inside `X`, or a root contraction. -/
theorem ProcStep.frame_decomp {f : Network.Frame} {X Y : Proc} {μ : Network.PLabel}
    (h : Network.ProcStep FSig D (f.fill X) μ Y) (hX : ¬ IsVal X) :
    (∃ X₁, Y = f.fill X₁ ∧ Network.ProcStep FSig D X μ X₁) ∨
      Network.ProcRed FSig D (f.fill X) μ Y := by
  cases f with
  | appL Q =>
      rcases ProcStep.app_decomp h with ⟨A₁, rfl, hA⟩ | ⟨-, -, -, hV⟩ | ⟨-, hV, -⟩
      · exact Or.inl ⟨A₁, rfl, hA⟩
      · exact absurd hV hX
      · exact absurd hV hX
  | appR u =>
      rcases ProcStep.app_decomp h with ⟨A₁, -, hA⟩ | ⟨B₁, rfl, hB, -⟩ | ⟨-, -, hV⟩
      · exact absurd hA (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · exact Or.inl ⟨B₁, rfl, hB⟩
      · exact absurd hV hX
  | ite Pt Pe =>
      rcases ProcStep.ite_decomp h with ⟨C₁, rfl, hC⟩ | ⟨-, hV⟩
      · exact Or.inl ⟨C₁, rfl, hC⟩
      · exact absurd hV hX
  | handle hd =>
      rcases ProcStep.handle_decomp h with ⟨A₁, rfl, hA⟩ | hRed
      · exact Or.inl ⟨A₁, rfl, hA⟩
      · exact Or.inr hRed
  | raise e =>
      obtain ⟨A₁, rfl, hA⟩ := ProcStep.raise_decomp h
      exact Or.inl ⟨A₁, rfl, hA⟩

/-- A root contraction of `f[X]`, `X` not a value, is a `p-handle` catching a raise
in `X`. -/
theorem ProcRed.frame_root {f : Network.Frame} {X Y : Proc} {μ : Network.PLabel}
    (h : Network.ProcRed FSig D (f.fill X) μ Y) (hX : ¬ IsVal X) :
    ∃ hd ctx v, f = .handle hd ∧ X = Network.EvalCtx.fill ctx (.raise hd.eff (.val v)) ∧
      hd.eff ∉ Network.EvalCtx.boundHandlers ctx := by
  generalize hS : f.fill X = S at h
  cases h with
  | pHandle ctx hd v sig hNB _ _ =>
      cases f <;> simp only [Network.Frame.fill, Proc.handle.injEq, reduceCtorEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      exact ⟨_, ctx, v, rfl, rfl, hNB⟩
  | _ =>
      exfalso
      cases f <;> simp only [Network.Frame.fill, Proc.app.injEq, Proc.ite.injEq,
        Proc.handle.injEq, reduceCtorEq] at hS
      all_goals first
        | exact hX (by rw [hS.1]; simp [IsVal])
        | exact hX (by rw [hS.2]; simp [IsVal])

/-- The typing of a stepped argument, recovered at any type the original had below
the `λ`'s domain — the retyping `ncStep_postpone_label` does inline. -/
theorem arg_step_typed (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {t σ : Ty} {ρ : List Effect} {R Q Q₁ : Proc} {μ : Network.PLabel}
    (hApp : TypedN FSig D Θ [] (.app (.val (.lam t R)) Q₁) σ ρ)
    (hQ₁ : Network.ProcStep FSig D Q μ Q₁) :
    ∀ (ρ' : List Effect) (s : Ty), Network.TySub Θ s t →
      TypedN FSig D Θ [] Q s ρ' → TypedN FSig D Θ [] Q₁ s ρ' := by
  obtain ⟨t'', hFun'', hArg''⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hApp
  obtain ⟨_ē3, _τ3, hSubL, -⟩ := Network.lem_inv_lam FSig D Θ [] _ _ _ _ hFun''
  obtain ⟨_a, _b, _c, hEq, hDomT, -, -⟩ := Network.lem_TySub_inv_arrow_left hSubL
  obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
  intro ρ' s hst hQs
  rcases step_result_typed hWFF hWFD hQs hQ₁ hArg'' with hOk | ⟨q, c, rfl, rfl⟩
  · exact hOk
  · have hc := TySub.base_left (lem_inv_const hArg'') rfl
    subst hc
    have htb := TySub.base_left hDomT rfl
    subst htb
    have hsb := TySub.base_right hst rfl
    subst hsb
    have hPnρ := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hQs).2
    exact .sub Θ [] _ _ _ [] ρ' (.const Θ [] c) (Network.TySub.base _)
      ⟨List.nil_subset _, hPnρ⟩

/-- Forward Lemma R: a root prophecy rule against a real step anywhere in the
term.  Either the rule *was* the real step (a root `compute`), or after the real
step the rule fires again (or has become a no-op), or the rule pruned the label
the real step fires. -/
theorem root_strip (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P P' P₁ : Proc} {μ : Network.PLabel}
    (hP : TypedN FSig D Θ [] P τ ē)
    (hRed : ProphecyRed FSig D Θ [] ē P P')
    (hStep : Network.ProcStep FSig D P μ P₁)
    (hP₁ : TypedN FSig D Θ [] P₁ τ ē)
    (hNodup : ∀ q l, μ = .offerL q l → OfferNodup P) :
    (μ = .silent ∧ P₁ = P') ∨
    (∃ P₁', Network.ProcStep FSig D P' μ P₁' ∧
      (P₁' = P₁ ∨ ProphecyRed FSig D Θ [] ē P₁ P₁')) ∨
    OfferFail μ P' := by
  cases hRed with
  | compute R R' hRed => exact Or.inl (ProcStep.root_silent_det hWFF hWFD hRed hStep)
  | botLam => exact absurd hStep (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
  | botVar _ _ => exact absurd hStep (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
  | muUnfold t q brs =>
      -- the unrolled offer fires the same branch to the same term
      have hR := ProcStep.mu_red hStep
      cases hR with
      | muOffer _ _ l _ b hmem =>
          refine Or.inr (Or.inl ⟨_, .step _ _ [] _ (.offer q l _ _ ?_), Or.inl rfl⟩)
          simp only [Network.substProc, Network.substBrs_eq_map, List.map_map]
          exact List.mem_map.mpr ⟨(l, b), hmem, rfl⟩
  | prune q brs brs' hSub hNe =>
      have hR := ProcStep.offer_red hStep
      cases hR with
      | offer _ l _ _ hmem =>
          by_cases hmem' : (l, P₁) ∈ brs'
          · exact Or.inr (Or.inl ⟨P₁, .step _ _ [] _ (.offer q l brs' P₁ hmem'), Or.inl rfl⟩)
          · refine Or.inr (Or.inr ⟨q, l, [], brs', rfl, rfl, fun hl => ?_⟩)
            obtain ⟨⟨l', X⟩, hX, hl'⟩ := List.mem_map.mp hl
            simp only at hl'
            subst hl'
            have hNd := (hNodup q l' rfl).1 [] q brs rfl
            have := List.inj_on_of_nodup_map hNd (hSub.subset hX) hmem rfl
            exact hmem' (this ▸ hX)
  | handleRet Q hd hSide =>
      obtain ⟨ē', hSub', hNotIn, hQty⟩ := hSide
      rcases ProcStep.handle_decomp hStep with ⟨A₁, rfl, hA₁⟩ | hR
      · -- the step is inside the handled body: the prophecy side steps in its
        -- argument, and the rule fires again
        refine Or.inr (Or.inl ⟨.app (.val (.lam hd.retVarTy hd.retBody)) A₁, ?_, Or.inr ?_⟩)
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame
              (Network.Frame.appR (.lam hd.retVarTy hd.retBody)) hA₁
        · obtain ⟨τ0, ē0, qs, sig, -, -, -, -, -, -, -, -, -, -, -, -, hBody₁⟩ :=
            Network.lem_inv_handle FSig D hWFF hWFD Θ [] A₁ hd τ ē hP₁
          refine .handleRet A₁ hd ⟨ē', hSub', hNotIn, ?_⟩
          rcases step_result_typed hWFF hWFD hQty hA₁ hBody₁ with hOk | ⟨q, c, rfl, hA⟩
          · exact hOk
          · -- the body was a bare `recv` redex: its result is a constant, and the
            -- handled body's type is that constant's base type
            have hc := TySub.base_left (lem_inv_const (hA ▸ hBody₁)) rfl
            have hPnρ := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hQty).2
            rw [hc, hA]
            exact .sub Θ [] _ _ _ [] ē' (.const Θ [] c) (Network.TySub.base _)
              ⟨List.nil_subset _, hPnρ⟩
      · cases hR with
        | pReturn hd' w =>
            -- both sides contract to `retBody[w]`
            exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.pApp hd.retVarTy hd.retBody w), Or.inl rfl⟩)
        | pHandle ctx hd' v sig hNB hSigMem hSigName =>
            -- the body raises the handled effect, which the side condition forbids
            exact absurd (raise_in_effRow hWFF hWFD ctx hd.eff v hNB hQty) hNotIn
  | narrow τ₀ τ' B Q hs hp hSide =>
      obtain ⟨ē', hSub', hQty⟩ := hSide
      rcases ProcStep.app_decomp hStep with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hR, -, hVQ⟩
      · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · -- the step is in the argument: the narrowed side takes it too, and narrows again
        refine Or.inr (Or.inl ⟨.app (.val (.lam τ' B)) Q₁, ?_, Or.inr ?_⟩)
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appR (.lam τ' B)) hQ₁
        · obtain ⟨t, hFun, hArg⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ τ ē hP₁
          refine .narrow τ₀ τ' B Q₁ hs hp ⟨ē', hSub', ?_⟩
          rcases step_result_typed hWFF hWFD hQty hQ₁ hArg with hOk | ⟨q, c, rfl, hA⟩
          · exact hOk
          · -- a bare `recv` redex received a constant; the domains are then all
            -- that constant's base type
            obtain ⟨e₀, b, hsub, -⟩ := Network.lem_inv_lam FSig D _ _ _ _ _ _ hFun
            obtain ⟨_, _, _, heq, hdom, -, -⟩ := Network.lem_TySub_inv_arrow_left hsub
            cases heq
            have hc := TySub.base_left (lem_inv_const (hA ▸ hArg)) rfl
            subst hc
            have h0 := TySub.base_left hdom rfl
            subst h0
            have h1 := TySub.base_right hs rfl
            subst h1
            have hPnρ := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hQty).2
            rw [hA]
            exact .sub Θ [] _ _ _ [] ē' (.const Θ [] c) (Network.TySub.base _)
              ⟨List.nil_subset _, hPnρ⟩
      · match Q, hVQ with
        | .val w, _ =>
            cases hR with
            | pApp _ _ _ =>
                exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.pApp τ' B w), Or.inl rfl⟩)
  | bottom Q =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hR, -, hVQ⟩
      · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · refine Or.inr (Or.inl ⟨.app (.val (.lam .bot (.val .bot))) Q₁, ?_, Or.inr (.bottom Q₁)⟩)
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.appR (.lam .bot (.val .bot))) hQ₁
      · match Q, hVQ with
        | .val w, _ =>
            cases hR with
            | pBot =>
                exact Or.inr (Or.inl ⟨.val .bot, .step _ _ [] _ (.pApp .bot (.val .bot) .bot),
                  Or.inl (by simp)⟩)
  | commute F B R hSide =>
      cases B with
      | select p l =>
          simp only [DegenerateFrame.fill, DegenerateFrame.binderCount,
            Network.shiftFrame_zero] at hStep ⊢
          rcases ProcStep.frame_decomp hStep (by simp [IsVal]) with ⟨X₁, rfl, hX⟩ | hR
          · have hR := ProcStep.select_red hX
            cases hR
            exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.choice p l _), Or.inl rfl⟩)
          · obtain ⟨hd, ctx, v, -, hX, -⟩ := ProcRed.frame_root hR (by simp [IsVal])
            exact absurd hX.symm Network.EvalCtx.fill_raise_ne_select
      | offer p l =>
          simp only [DegenerateFrame.fill, DegenerateFrame.binderCount,
            Network.shiftFrame_zero] at hStep ⊢
          rcases ProcStep.frame_decomp hStep (by simp [IsVal]) with ⟨X₁, rfl, hX⟩ | hR
          · have hR := ProcStep.offer_red hX
            cases hR with
            | offer _ l' _ _ hmem =>
                simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                obtain ⟨rfl, rfl⟩ := hmem
                exact Or.inr (Or.inl ⟨F.fill X₁,
                  .step _ _ [] _ (.offer p l' [(l', F.fill X₁)] (F.fill X₁) (by simp)),
                  Or.inl rfl⟩)
          · obtain ⟨hd, ctx, v, -, hX, -⟩ := ProcRed.frame_root hR (by simp [IsVal])
            exact absurd hX.symm Network.EvalCtx.fill_raise_ne_offer
      | lamapp t Q =>
          simp only [DegenerateFrame.fill, DegenerateFrame.binderCount] at hStep ⊢
          rcases ProcStep.frame_decomp hStep (by simp [IsVal]) with ⟨X₁, rfl, hX⟩ | hR
          · rcases ProcStep.app_decomp hX with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hRX, -, hVQ⟩
            · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
            · -- the step is in the argument; `commute` fires again after it
              refine Or.inr (Or.inl
                ⟨.app (.val (.lam t ((Network.shiftFrame 0 1 F).fill R))) Q₁, ?_, Or.inr ?_⟩)
              · simpa [Network.Frame.fill] using
                  Network.ProcStep.under_frame
                    (Network.Frame.appR (.lam t ((Network.shiftFrame 0 1 F).fill R))) hQ₁
              · refine .commute F (.lamapp t Q₁) R ?_
                rintro h hF t' Q' hB
                simp only [DegenerateFrame.lamapp.injEq] at hB
                obtain ⟨rfl, rfl⟩ := hB
                obtain ⟨ē', hSub', hNotIn, hQty⟩ := hSide h hF t Q rfl
                obtain ⟨σ, ρ, -, hIn⟩ :=
                  Network.lem_effectsToContexts FSig D hWFF hWFD Θ [] [F] τ ē _
                    (by simpa [Network.EvalCtx.fill] using hP₁)
                have hPnt := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hQty).1
                exact ⟨ē', hSub', hNotIn,
                  arg_step_typed hWFF hWFD hIn hQ₁ ē' t (Network.TySub.refl Θ t hPnt) hQty⟩
            · -- the argument is a value: both sides β-reduce to the same term
              match Q, hVQ with
              | .val w, _ =>
                  cases hRX with
                  | pApp =>
                      refine Or.inr (Or.inl ⟨_, .step _ _ [] _ (.pApp t _ w), Or.inl ?_⟩)
                      rw [Network.substProc_frame_fill, Network.Frame.subst_shift_self]; rfl
          · -- a handler catching a raise in `(λ x:t. R) Q`: the raise is in `Q`,
            -- which the side condition types without the handled effect
            obtain ⟨hd, ctx, v, rfl, hX, hNB⟩ := ProcRed.frame_root hR (by simp [IsVal])
            obtain ⟨ctx₀, rfl, rfl⟩ := Network.EvalCtx.fill_raise_appR_shape hX.symm
            obtain ⟨ē', -, hNotIn, hQty⟩ := hSide hd rfl t _ rfl
            have hNB₀ : hd.eff ∉ Network.EvalCtx.boundHandlers ctx₀ := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            exact absurd (raise_in_effRow hWFF hWFD ctx₀ hd.eff v hNB₀ hQty) hNotIn

-- ═══ Inversions of `⇛` out of a value ═══════════════════════════════════════

/-- Out of a value other than an abstraction or a variable, a parallel step is
the identity. -/
theorem ParRed.val_source_rigid {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {u : Network.Val} {P' : Proc} (h : ParRed FSig D Θ Γ τ ē (.val u) P')
    (hLam : ∀ t b, u ≠ .lam t b) (hFix : ∀ tf t b, u ≠ .fix tf t b)
    (hVar : ∀ i, u ≠ .var i) : P' = .val u := by
  generalize hS : (Proc.val u) = S at h
  induction h generalizing u with
  | bot => cases hS; rfl
  | var => cases hS; exact absurd rfl (hVar _)
  | const => cases hS; rfl
  | send => cases hS; rfl
  | recv => cases hS; rfl
  | abs => cases hS; exact absurd rfl (hLam _ _)
  | fix => cases hS; exact absurd rfl (hFix _ _ _)
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hLam hFix hVar hS
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨rfl | ⟨i, rfl, -⟩, -⟩ := ProphecyRed.from_val hRed
      · exact absurd rfl (hLam _ _)
      · exact absurd rfl (hVar _)
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      -- a rigid value carries no annotation: retyping leaves it alone
      subst hS
      obtain ⟨u₁, rfl, hu⟩ := Network.eraseProc_eq_val hE.symm
      have hu₁ : u₁ = u := by
        cases u with
        | lam t b => exact absurd rfl (hLam t b)
        | fix tf t b => exact absurd rfl (hFix tf t b)
        | var i => exact absurd rfl (hVar i)
        | send p => exact Network.eraseVal_eq_send hu
        | recv p => exact Network.eraseVal_eq_recv hu
        | const c => exact Network.eraseVal_eq_const hu
        | bot => exact Network.eraseVal_eq_bot hu
      subst hu₁
      exact ih hLam hFix hVar rfl
  | _ => simp at hS

theorem ParRed.val_source_bot {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē (.val .bot) P') : P' = .val .bot :=
  h.val_source_rigid (by simp) (by simp) (by simp)

/-- Out of an abstraction: up to retyping (`ann`), the body steps; or `botLam` folds
`λ x:⊥. ⊥` to `⊥`. -/
theorem ParRed.val_source_lam (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {t : Ty} {body : Proc} {P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē (.val (.lam t body)) P') :
    (∃ t₁ B₁ body' τb ēb, P' = .val (.lam t₁ body') ∧
      Network.eraseVal (.lam t body) = Network.eraseVal (.lam t₁ B₁) ∧
      TypedN FSig D Θ Γ (.val (.lam t₁ B₁)) τ ē ∧
      ParRed FSig D Θ (t₁ :: Γ) τb ēb B₁ body' ∧ Network.TySub Θ (.arrow t₁ ēb τb) τ) ∨
    (t = .bot ∧ body = .val .bot ∧ P' = .val .bot) := by
  generalize hS : (Proc.val (.lam t body)) = S at h
  induction h generalizing t body with
  | abs Γ' t' τ' ē' b b' hb hPn _ =>
      cases hS
      exact Or.inl ⟨t', b, b', τ', ē', rfl, rfl,
        (ParRed.abs _ _ _ _ _ _ hb hPn).typed_left hWFF hWFD, hb, Network.TySub.refl Θ _ hPn⟩
  | sub Γ' A A' τ₁ τ₂ ē₁ ē₂ _ hT2 hE ih =>
      rcases ih hS with ⟨t₁, B₁, body', τb, ēb, rfl, hEr, hTy, hBody, hSub⟩ | hBot
      · exact Or.inl ⟨t₁, B₁, body', τb, ēb, rfl, hEr, .sub _ _ _ _ _ _ _ hTy hT2 hE, hBody,
          Network.TySub.trans _ _ _ hSub hT2⟩
      · exact Or.inr hBot
  | step Γ' τ' ē' A A₁ A' hA hRed hRest ih =>
      subst hS
      obtain ⟨hu | ⟨i, hu, -⟩, rfl⟩ := ProphecyRed.from_val hRed
      · simp only [Network.Val.lam.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact Or.inr ⟨rfl, rfl, hRest.val_source_bot⟩
      · cases hu
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      subst hS
      obtain ⟨u₁, rfl, hu⟩ := Network.eraseProc_eq_val hE.symm
      have hu0 := hu
      simp only [Network.eraseVal] at hu
      obtain ⟨t₁', B₁', rfl, ht, hB⟩ := Network.eraseVal_eq_lam hu
      rcases ih rfl with ⟨t₁, B₁, body', τb, ēb, rfl, hEr, hTy, hBody, hSub⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨t₁, B₁, body', τb, ēb, rfl, hu0.symm.trans hEr, hTy, hBody, hSub⟩
      · -- retyping keeps a `⊥` annotation and the body `⊥`
        refine Or.inr ⟨Network.eraseTy_eq_bot ht.symm, ?_, rfl⟩
        obtain ⟨w, rfl, hw⟩ := Network.eraseProc_eq_val hB.symm
        rw [Network.eraseVal_eq_bot hw]
  | _ => simp at hS

/-- Out of a `fix`: up to retyping, only the body steps (`botLam` needs a `λ`). -/
theorem ParRed.val_source_fix (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {tf t : Ty} {body : Proc} {P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē (.val (.fix tf t body)) P') :
    ∃ tf₁ t₁ B₁ body' τb ēb, tf₁ = .arrow t₁ ēb τb ∧ P' = .val (.fix tf₁ t₁ body') ∧
      Network.eraseVal (.fix tf t body) = Network.eraseVal (.fix tf₁ t₁ B₁) ∧
      TypedN FSig D Θ Γ (.val (.fix tf₁ t₁ B₁)) τ ē ∧
      ParRed FSig D Θ (t₁ :: tf₁ :: Γ) τb ēb B₁ body' ∧
      ParRed FSig D Θ Γ tf₁ [] (.val (.fix tf₁ t₁ B₁)) (.val (.fix tf₁ t₁ body')) ∧
      Network.TySub Θ tf₁ τ := by
  generalize hS : (Proc.val (.fix tf t body)) = S at h
  induction h generalizing tf t body with
  | fix Γ' t' τ' ē' b b' hb hPn _ =>
      cases hS
      exact ⟨_, t', b, b', τ', ē', rfl, rfl, rfl,
        (ParRed.fix _ _ τ' ē' _ _ hb hPn).typed_left hWFF hWFD, hb, .fix _ _ τ' ē' _ _ hb hPn,
        Network.TySub.refl Θ _ hPn⟩
  | sub Γ' A A' τ₁ τ₂ ē₁ ē₂ _ hT2 hE ih =>
      obtain ⟨tf₁, t₁, B₁, body', τb, ēb, h1, rfl, hEr, hTy, hBody, hFix, hSub⟩ := ih hS
      exact ⟨tf₁, t₁, B₁, body', τb, ēb, h1, rfl, hEr, .sub _ _ _ _ _ _ _ hTy hT2 hE, hBody, hFix,
        Network.TySub.trans _ _ _ hSub hT2⟩
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨hu | ⟨i, hu, -⟩, -⟩ := ProphecyRed.from_val hRed <;> simp at hu
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      subst hS
      obtain ⟨u₁, rfl, hu⟩ := Network.eraseProc_eq_val hE.symm
      have hu0 := hu
      simp only [Network.eraseVal] at hu
      obtain ⟨tf₁', t₁', B₁', rfl, -, -, -⟩ := Network.eraseVal_eq_fix hu
      obtain ⟨tf₁, t₁, B₁, body', τb, ēb, h1, rfl, hEr, hTy, hBody, hFix, hSub⟩ := ih rfl
      exact ⟨tf₁, t₁, B₁, body', τb, ēb, h1, rfl, hu0.symm.trans hEr, hTy, hBody, hFix, hSub⟩
  | _ => simp at hS

/-- A bare `recv` redex is left alone by a parallel step: no root rule applies to
it, and its argument is `⊥`. -/
theorem ParRed.recv_redex_target {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {q : PName}
    {P' : Proc} (h : ParRed FSig D Θ Γ τ ē (.app (.val (.recv q)) (.val .bot)) P') :
    P' = .app (.val (.recv q)) (.val .bot) := by
  generalize hS : (Proc.app (.val (.recv q)) (.val .bot)) = S at h
  induction h with
  | app Γ' P1 P1' P2 P2' t τ' ē' h1 h2 _ _ =>
      simp only [Proc.app.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      rw [h1.val_source_rigid (by simp) (by simp) (by simp), h2.val_source_bot]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hS
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      exfalso
      subst hS
      generalize hX : Proc.app (.val (.recv q)) (.val .bot) = X at hRed
      cases hRed with
      | compute _ _ hR => subst hX; cases hR
      | commute F B R _ =>
          cases F <;> cases B <;> simp [Network.Frame.fill, DegenerateFrame.fill] at hX
      | _ => simp at hX
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      -- a `recv` redex carries no annotation
      subst hS
      obtain ⟨F, G, hA₁, hF, hG⟩ := Network.eraseProc_eq_app hE.symm
      obtain ⟨u, rfl, hu⟩ := Network.eraseProc_eq_val hF
      obtain ⟨w, rfl, hw⟩ := Network.eraseProc_eq_val hG
      rw [Network.eraseVal_eq_recv hu, Network.eraseVal_eq_bot hw] at hA₁
      exact (ih hA₁.symm).trans hA₁
  | _ => simp at hS

-- ═══ Forward parallel raise tracking ════════════════════════════════════════
--
-- `raise_prophecy` run at `⇛`, in the direction soundness needs: the SOURCE is
-- a raise configuration.  It must be a single parallel step (not `raise_prophecy`
-- iterated) because the (p-handle) case substitutes the raised value into the
-- handler at the handler's own argument type, which `ParRed.subst` supports and
-- the `⇝*` clause of `raise_prophecy` (stated at an arbitrary `τarg`) does not.
-- Mirror image of `ParRedInt.raise_inv`.

def RaiseFwdConcl (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx)
    (sig : Network.EffSig) (eff : Effect) (τ : Ty) (ē : List Effect)
    (B : Proc) (ctx : Network.EvalCtx) (v : Network.Val) : Prop :=
  ∃ (ctx' : Network.EvalCtx) (v' : Network.Val),
    B = ctx'.fill (.raise eff (.val v')) ∧
    eff ∉ ctx'.boundHandlers ∧
    ParRed FSig D Θ [] (Network.substPNamesTy sig.params eff.params sig.argType) []
      (.val v) (.val v') ∧
    ∀ (τret : Ty),
      (∀ (τh : Ty) (ēh : List Effect),
        Network.TypedN FSig D Θ [] (.raise eff (.val v)) τh ēh →
        Network.TypedN FSig D Θ (τret :: []) (.val (.var 0)) τh []) →
      ParRed FSig D Θ (τret :: []) τ ē
        ((Network.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
        ((Network.shiftEvalCtx 0 1 ctx').fill (.val (.var 0)))

theorem ParRed.raise_fwd (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {sig : Network.EffSig} (hSig : sig ∈ FSig) {eff : Effect} (hName : sig.name = eff.name)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {A B : Proc}
    (hΓ : Γ = []) (h : ParRed FSig D Θ Γ τ ē A B) :
    ∀ {ctx : Network.EvalCtx} {v : Network.Val},
      A = ctx.fill (.raise eff (.val v)) →
      eff ∉ ctx.boundHandlers →
      RaiseFwdConcl FSig D Θ sig eff τ ē B ctx v := by
  induction h with
  | bot | var | const | send | recv | abs | fix =>
      intro ctx v hEq _
      exact absurd hEq.symm (Network.EvalCtx.fill_raise_ne_val ctx _ _ _)
  | choose =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_select
  | offer =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_offer
  | mu | muBot =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_mu
  | call =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_call
  | ann Γ' τ' ē' X X₁ X' hX hX₁ hE _ ih =>
      -- retyping on the way out: take the raise apart on the other side by erasure
      subst hΓ
      intro ctx v hEq hNB
      subst hEq
      rw [Network.eraseProc_ctx_fill] at hE
      obtain ⟨ctx₁, R, rfl, hctx, hR⟩ := Network.eraseProc_eq_ctx_fill ctx hE.symm
      simp only [Network.eraseProc] at hR
      obtain ⟨B₁, rfl, hB₁⟩ := Network.eraseProc_eq_raise hR
      obtain ⟨v₁, rfl, hv₁⟩ := Network.eraseProc_eq_val hB₁
      have hNB₁ : eff ∉ ctx₁.boundHandlers := by
        rw [Network.boundHandlers_of_eraseCtx hctx]; exact hNB
      obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ := ih rfl rfl hNB₁
      obtain ⟨-, -, -, hconv, -⟩ := raise_retype_typed hWFF hWFD hX hX₁
      refine ⟨ctx', v', hB, hNB', ?_, ?_⟩
      · exact .ann _ _ _ _ _ _ (raise_val_typed_sig hWFF hWFD hSig hName hX)
          (raise_val_typed_sig hWFF hWFD hSig hName hX₁)
          (by simp [Network.eraseProc, hv₁]) hval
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
  | sub Γ' A' B' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      intro ctx v hEq hNB
      obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ := ih hΓ hEq hNB
      exact ⟨ctx', v', hB, hNB', hval,
        fun τret hFill => .sub _ _ _ τ₁ τ₂ ē₁ ē₂ (hcont τret hFill) hT hE⟩
  | app Γ' P1 P1' P2 P2' τ' τ'' ē' h1 h2 ih1 ih2 =>
      subst hΓ
      intro ctx v hEq hNB
      by_cases hV : IsVal P1
      · match P1, hV with
        | .val u, _ =>
            obtain ⟨ctx₁, rfl, hP2⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
            have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ := ih2 rfl hP2 hNB₁
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            refine ⟨ctx' ++ [.appR u'], v', by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl,
              ?_, hval, ?_⟩
            · intro hm
              rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
              · exact hNB' h1
              · simp [Network.EvalCtx.boundHandlers] at h2
            · intro τret hFill
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.Frame.fill]
              exact .app _ _ _ _ _ τ' τ'' ē'
                (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD h1)
                (hcont τret hFill)
      · obtain ⟨ctx₁, rfl, hP1⟩ := Network.EvalCtx.fill_raise_frame_shape
          (Fr := Network.Frame.appL P2) (X := P1)
          (fun w hw => hV (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
        have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ := ih1 rfl hP1 hNB₁
        refine ⟨ctx' ++ [.appL P2'], v', by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl,
          ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB' h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · intro τret hFill
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .app _ _ _ _ _ τ' τ'' ē' (hcont τret hFill)
            (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD h2)
  | ite Γ' Pc Pc' P1 P1' P2 P2' τ' ē' hc h1 h2 ihc =>
      subst hΓ
      intro ctx v hEq hNB
      obtain ⟨ctx₁, rfl, hPc⟩ := EvalCtx.fill_raise_ite_shape hEq.symm
      have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ := ihc rfl hPc hNB₁
      refine ⟨ctx' ++ [.ite P1' P2'], v', by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl,
        ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB' h1
        · simp [Network.EvalCtx.boundHandlers] at h2
      · intro τret hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        exact .ite _ _ _ _ _ _ _ τ' ē' (hcont τret hFill)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD h1)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD h2)
  | handle Γ' qs Pb Pb' eff' tx tk tr eb eb' rb rb' τ' ē' sig' hSig' hName' hPs hLen hNodup
      hTx hTk hΘ hEff hRet hBody _ _ ihBody =>
      subst hΓ
      intro ctx v hEq hNB
      obtain ⟨ctx₁, rfl, hPb⟩ := Network.EvalCtx.fill_raise_handle_shape hEq.symm
      have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ := ihBody rfl hPb hNB₁
      refine ⟨ctx' ++ [.handle (.mk eff' tx tk eb' tr rb')], v',
        by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB' h1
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
  | raise Γ' sig' eff' P P' hSig' hName' hLen hNodup hPs hP ih =>
      subst hΓ
      intro ctx v hEq hNB
      rcases Network.EvalCtx.fill_raise_raise_shape hEq.symm with ⟨rfl, rfl, rfl⟩ | ⟨ctx₁, rfl, hP1⟩
      · -- the tracked raise IS this one
        obtain ⟨v', rfl⟩ := ParRed.val_to_val hP
        have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
        subst hsig
        refine ⟨[], v', rfl, by simp [Network.EvalCtx.boundHandlers], hP, ?_⟩
        intro τret hFill
        have hParA := ParRed.raise (FSig := FSig) (D := D) (Θ := Θ) []
          sig' _ (.val v) (.val v') hSig' hName' hLen hNodup hPs hP
        have hVar := hFill _ _ (hParA.typed_left hWFF hWFD)
        simp only [Network.shiftEvalCtx, List.map_nil, Network.EvalCtx.fill_nil]
        refine .sub _ _ _ _ _ [] _ (ParRed.refl hVar)
          (Network.TySub.refl Θ _ ?_) ⟨List.nil_subset _, ?_⟩
        · exact (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ hVar).1
        · simpa [Network.pnEffRow, Network.pnEff] using hPs
      · have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ := ih rfl hP1 hNB₁
        refine ⟨ctx' ++ [.raise eff'], v', by rw [Network.EvalCtx.fill_snoc, ← hB]; rfl,
          ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB' h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · intro τret hFill
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .raise _ sig' eff' _ _ hSig' hName' hLen hNodup hPs (hcont τret hFill)
  | step Γ' τ' ē' X X₁ X' hX hRed hRest ih =>
      subst hΓ
      intro ctx v hEq hNB
      cases hRed with
      | compute _ _ hR => exact absurd (hEq ▸ hR) (Network.raise_not_redex hNB)
      | prune q brs brs' _ _ => exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_offer
      | muUnfold _ _ _ => exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_mu
      | botLam => exact absurd hEq.symm (Network.EvalCtx.fill_raise_ne_val ctx _ _ _)
      | botVar _ _ => exact absurd hEq.symm (Network.EvalCtx.fill_raise_ne_val ctx _ _ _)
      | handleRet Q hd hSide =>
          obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide
          obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_handle_shape hEq.symm
          have hNB₂ : eff ∉ ctx₂.boundHandlers := fun hm =>
            hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
          obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ :=
            ih rfl (ctx := ctx₂ ++ [.appR (.lam hd.retVarTy hd.retBody)])
              (by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl)
              (fun hm => by
                rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                · exact hNB₂ h1
                · simp [Network.EvalCtx.boundHandlers] at h2)
          refine ⟨ctx', v', hB, hNB', hval, fun τret hFill => ?_⟩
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
      | narrow τ₀ τ'' B Q hs hp hSide =>
          obtain ⟨ē'', hSub'', hQty⟩ := hSide
          obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
          have hNB₂ : eff ∉ ctx₂.boundHandlers := fun hm =>
            hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
          obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ :=
            ih rfl (ctx := ctx₂ ++ [.appR (.lam τ'' B)])
              (by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl)
              (fun hm => by
                rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                · exact hNB₂ h1
                · simp [Network.EvalCtx.boundHandlers] at h2)
          refine ⟨ctx', v', hB, hNB', hval, fun τret hFill => ?_⟩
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
      | bottom Q =>
          obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
          have hNB₂ : eff ∉ ctx₂.boundHandlers := fun hm =>
            hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
          obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ :=
            ih rfl (ctx := ctx₂ ++ [.appR (.lam .bot (.val .bot))])
              (by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl)
              (fun hm => by
                rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                · exact hNB₂ h1
                · simp [Network.EvalCtx.boundHandlers] at h2)
          refine ⟨ctx', v', hB, hNB', hval, fun τret hFill => ?_⟩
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
      | commute Fr B0 R hSide =>
          cases B0 with
          | select p l =>
              exact absurd hEq.symm (by
                intro h'
                obtain ⟨ctx₃, -, h3⟩ := Network.EvalCtx.fill_raise_frame_shape
                  (Fr := Fr) (X := .select p l R) (by simp) (by simpa [DegenerateFrame.fill] using h')
                exact Network.EvalCtx.fill_raise_ne_select h3.symm)
          | offer p l =>
              exact absurd hEq.symm (by
                intro h'
                obtain ⟨ctx₃, -, h3⟩ := Network.EvalCtx.fill_raise_frame_shape
                  (Fr := Fr) (X := .offer p [(l, R)]) (by simp)
                  (by simpa [DegenerateFrame.fill] using h')
                exact Network.EvalCtx.fill_raise_ne_offer h3.symm)
          | lamapp t Q =>
              simp only [DegenerateFrame.fill] at hEq ⊢
              obtain ⟨ctx₃, rfl, h3⟩ := Network.EvalCtx.fill_raise_frame_shape
                (Fr := Fr) (X := .app (.val (.lam t R)) Q) (by simp) hEq.symm
              obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape h3.symm
              have hNB₂ : eff ∉ ctx₂.boundHandlers := fun hm =>
                hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl
                  ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))))
              obtain ⟨ctx', v', hB, hNB', hval, hcont⟩ :=
                ih rfl (ctx := ctx₂ ++ [.appR (.lam t ((Network.shiftFrame 0 1 Fr).fill R))])
                  (by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl)
                  (fun hm => by
                    rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                    · exact hNB₂ h1
                    · simp [Network.EvalCtx.boundHandlers] at h2)
              refine ⟨ctx', v', hB, hNB', hval, fun τret hFill => ?_⟩
              -- the same `commute`, one binder deeper (as in `ParRedInt.raise_inv`)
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
              show ProphecyRed FSig D Θ [τret] ē'
                  ((Network.shiftFrame 0 1 Fr).fill
                    (Proc.app (Proc.val (Network.Val.lam t (Network.shiftProc 1 1 R)))
                      ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0)))))
                  (Proc.app (Proc.val (Network.Val.lam t
                      (Network.shiftProc 1 1 ((Network.shiftFrame 0 1 Fr).fill R))))
                    ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0))))
              rw [hSC]
              exact hCom

/-- `ParRed.val_domain_swap` with the second typing on the SOURCE: re-index a
value's parallel step at a domain the source can take.  Needed when the argument
of an application is the `recv` redex itself, and the received constant fixes the
domain of the function the source applies. -/
theorem ParRed.val_domain_swap_src (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {v v' : Network.Val} {A A' B B' : Ty} {ē ē' : List Effect} {α : BaseTy}
    (h : ParRed FSig D Θ [] (.arrow A ē B) [] (.val v) (.val v'))
    (h2 : TypedN FSig D Θ [] (.val v) (.arrow A' ē' B') []) (hA' : A' = .base α) :
    ParRed FSig D Θ [] (.arrow A' ē B) [] (.val v) (.val v') := by
  have h1 := h.typed_left hWFF hWFD
  cases v with
  | var i => exact absurd h2 (fun hv => var_not_typed hv (by simp))
  | const c => exact absurd (TySub.base_left (lem_inv_const h2) rfl) (by simp)
  | lam t b =>
      rcases ParRed.val_source_lam hWFF hWFD h with
        ⟨t₁, B₁, b', τb, ēb, hv', hEr, -, hBody, hSub1⟩ | ⟨rfl, rfl, hv'⟩
      · simp only [Proc.val.injEq] at hv'
        subst hv'
        obtain ⟨_τ2, _ē2, -, -, hSub2⟩ := lem_inv_lam_pn h2
        obtain ⟨_a1, _b1, _c1, hEq1, -, hCod1, hEff1⟩ := Network.lem_TySub_inv_arrow_left hSub1
        obtain ⟨_a2, _b2, _c2, hEq2, hDom2, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub2
        obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
        obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq2
        -- the received constant fixes a base domain, which retyping keeps
        subst hA'
        have ht : t = .base α := TySub.base_left hDom2 rfl
        subst ht
        have ht₁ : t₁ = .base α := by
          simp only [Network.eraseVal, Network.Val.lam.injEq] at hEr
          exact Network.eraseTy_eq_base hEr.1.symm
        subst ht₁
        have hPnB := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ (hBody.typed_left hWFF hWFD)
        have hPn : Network.pnTy (.arrow (.base α) ēb τb) ⊆ Θ :=
          Finset.union_subset (Finset.union_subset (by simp [Network.pnTy]) hPnB.1) hPnB.2
        have hTgt : ParRed FSig D Θ [] (.arrow (.base α) ē B) [] (.val (.lam (.base α) B₁))
            (.val (.lam (.base α) b')) :=
          .sub _ _ _ (.arrow (.base α) ēb τb) _ [] [] (.abs [] _ τb ēb B₁ b' hBody hPn)
            (.arrow _ _ τb B ēb ē (Network.TySub.base α) hCod1 hEff1)
            ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
        exact .ann _ _ _ _ _ _ (val_arrow_domain_swap hWFF hWFD h1 h2) (hTgt.typed_left hWFF hWFD)
          (congrArg Proc.val hEr) hTgt
      · -- `λ x:⊥. ⊥ ⇛ ⊥`: both domains are `⊥`
        obtain ⟨_τ1, _ē1, -, -, hSub1⟩ := lem_inv_lam_pn h1
        obtain ⟨_a, _b, _c, hEq, hDom, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub1
        obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
        obtain ⟨_τ2, _ē2, -, -, hSub2⟩ := lem_inv_lam_pn h2
        obtain ⟨_a', _b', _c', hEq', hDom', -, -⟩ := Network.lem_TySub_inv_arrow_left hSub2
        obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq'
        have hA : A = .bot := TySub.bot_right hDom rfl
        have hA'' : A' = .bot := TySub.bot_right hDom' rfl
        subst hA; subst hA''
        exact h
  | fix tf t b =>
      obtain ⟨tf₁, t₁, B₁, b', τb, ēb, rfl, hv', hEr, -, -, hFix, hSub1⟩ :=
        ParRed.val_source_fix hWFF hWFD h
      simp only [Proc.val.injEq] at hv'
      subst hv'
      obtain ⟨_τ2, _ē2, rfl, -, -, hSub2⟩ := lem_inv_fix_pn h2
      obtain ⟨_a1, _b1, _c1, hEq1, -, hCod1, hEff1⟩ := Network.lem_TySub_inv_arrow_left hSub1
      obtain ⟨_a2, _b2, _c2, hEq2, hDom2, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub2
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq2
      subst hA'
      have ht : t = .base α := TySub.base_left hDom2 rfl
      subst ht
      have ht₁ : t₁ = .base α := by
        simp only [Network.eraseVal, Network.Val.fix.injEq] at hEr
        exact Network.eraseTy_eq_base hEr.2.1.symm
      subst ht₁
      have hTgt : ParRed FSig D Θ [] (.arrow (.base α) ē B) [] _ _ :=
        .sub _ _ _ _ _ [] [] hFix (.arrow _ _ τb B ēb ē (Network.TySub.base α) hCod1 hEff1)
          ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
      exact .ann _ _ _ _ _ _ (val_arrow_domain_swap hWFF hWFD h1 h2) (hTgt.typed_left hWFF hWFD)
        (congrArg Proc.val hEr) hTgt
  | send p =>
      have e := h.val_source_rigid (by simp) (by simp) (by simp)
      simp only [Proc.val.injEq] at e
      subst e
      exact ParRed.refl (val_arrow_domain_swap hWFF hWFD h1 h2)
  | recv p =>
      have e := h.val_source_rigid (by simp) (by simp) (by simp)
      simp only [Proc.val.injEq] at e
      subst e
      exact ParRed.refl (val_arrow_domain_swap hWFF hWFD h1 h2)
  | bot =>
      have e := h.val_source_rigid (by simp) (by simp) (by simp)
      simp only [Proc.val.injEq] at e
      subst e
      exact ParRed.refl (val_arrow_domain_swap hWFF hWFD h1 h2)

-- ═══ Congruence of `⇝*` through evaluation frames ═══════════════════════════
-- (the frame cases of `ParRed.toStar`, with the pieces supplied separately)

theorem star_app (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {A A' B B' : Proc} {t τ' : Ty} {ē : List Effect}
    (hA : ProphecyProcRedStar FSig D Θ Γ (.arrow t ē τ') ē A A')
    (hB : ProphecyProcRedStar FSig D Θ Γ t ē B B')
    (hTA : TypedN FSig D Θ Γ A (.arrow t ē τ') ē) (hTB : TypedN FSig D Θ Γ B t ē) :
    ProphecyProcRedStar FSig D Θ Γ τ' ē (.app A B) (.app A' B') := by
  have hTA' := preservation_prophecy_star hWFF hWFD hA hTA
  have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ' ē
    (Network.TypedN.app Θ Γ A B t τ' ē hTA hTB)
  have s1 := ProphecyProcRedStar.under hWFF hWFD (.frame (.appL B) .hole)
    (.frame Γ (Network.Frame.appL B) .hole _ _ _ _ _ _ (.hole _ _ _)
      (Network.TypedEC.appL [] B t τ' τ' ē ē hTB (.empty _ _ hPn.1 hPn.2)))
    (by simpa [DegenerateCtx.tyCtx] using hA)
  have s2 := ProphecyProcRedStar.under hWFF hWFD (.appR A' .hole)
    (.appR Γ A' .hole t t τ' ē ē hTA' (.hole _ _ _))
    (by simpa [DegenerateCtx.tyCtx] using hB)
  have s1' : ProphecyProcRedStar FSig D Θ Γ τ' ē (.app A B) (.app A' B) := by
    simpa [DegenerateCtx.fill, Network.Frame.fill] using s1
  have s2' : ProphecyProcRedStar FSig D Θ Γ τ' ē (.app A' B) (.app A' B') := by
    simpa [DegenerateCtx.fill] using s2
  exact s1'.append s2'

theorem star_ite (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {C C' A A' B B' : Proc} {t : Ty} {ē : List Effect}
    (hC : ProphecyProcRedStar FSig D Θ Γ (.base "Bool") ē C C')
    (hA : ProphecyProcRedStar FSig D Θ Γ t ē A A')
    (hB : ProphecyProcRedStar FSig D Θ Γ t ē B B')
    (hTC : TypedN FSig D Θ Γ C (.base "Bool") ē)
    (hTA : TypedN FSig D Θ Γ A t ē) (hTB : TypedN FSig D Θ Γ B t ē) :
    ProphecyProcRedStar FSig D Θ Γ t ē (.ite C A B) (.ite C' A' B') := by
  have hTC' := preservation_prophecy_star hWFF hWFD hC hTC
  have hTA' := preservation_prophecy_star hWFF hWFD hA hTA
  have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ t ē
    (Network.TypedN.ite Θ Γ C A B t ē hTC hTA hTB)
  have s1 := ProphecyProcRedStar.under hWFF hWFD (.frame (.ite A B) .hole)
    (.frame Γ (Network.Frame.ite A B) .hole _ _ _ _ _ _ (.hole _ _ _)
      (Network.TypedEC.ite [] A B t t ē ē hTA hTB (.empty _ _ hPn.1 hPn.2)))
    (by simpa [DegenerateCtx.tyCtx] using hC)
  have s2 := ProphecyProcRedStar.under hWFF hWFD (.ifThen C' .hole B)
    (.ifThen Γ C' B .hole t t ē ē hTC' hTB (.hole _ _ _))
    (by simpa [DegenerateCtx.tyCtx] using hA)
  have s3 := ProphecyProcRedStar.under hWFF hWFD (.ifElse C' A' .hole)
    (.ifElse Γ C' A' .hole t t ē ē hTC' hTA' (.hole _ _ _))
    (by simpa [DegenerateCtx.tyCtx] using hB)
  have s1' : ProphecyProcRedStar FSig D Θ Γ t ē (.ite C A B) (.ite C' A B) := by
    simpa [DegenerateCtx.fill, Network.Frame.fill] using s1
  have s2' : ProphecyProcRedStar FSig D Θ Γ t ē (.ite C' A B) (.ite C' A' B) := by
    simpa [DegenerateCtx.fill] using s2
  have s3' : ProphecyProcRedStar FSig D Θ Γ t ē (.ite C' A' B) (.ite C' A' B') := by
    simpa [DegenerateCtx.fill] using s3
  exact (s1'.append s2').append s3'

theorem star_raise (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {sig : Network.EffSig} {eff : Effect} {A A' : Proc}
    (hSig : sig ∈ FSig) (hName : sig.name = eff.name)
    (hLen : sig.params.length = eff.params.length) (hNodup : eff.params.Nodup)
    (hPs : eff.params.toFinset ⊆ Θ)
    (hA : ProphecyProcRedStar FSig D Θ Γ
      (Network.substPNamesTy sig.params eff.params sig.argType) [] A A')
    (hT : TypedN FSig D Θ Γ A (Network.substPNamesTy sig.params eff.params sig.argType) []) :
    ProphecyProcRedStar FSig D Θ Γ (Network.substPNamesTy sig.params eff.params sig.retType)
      [eff] (.raise eff A) (.raise eff A') := by
  have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ _ _
    (Network.TypedN.raise Θ Γ sig eff A hSig hName hLen hNodup hPs hT)
  have hU := ProphecyProcRedStar.under hWFF hWFD (.frame (.raise eff) .hole)
    (.frame Γ (Network.Frame.raise eff) .hole _ _ _ _ _ _ (.hole _ _ _)
      (Network.TypedEC.raise [] _ _ sig eff hSig hName hLen hNodup hPs
        (.empty _ _ hPn.1 hPn.2)))
    (by simpa [DegenerateCtx.tyCtx] using hA)
  simpa [DegenerateCtx.fill, Network.Frame.fill] using hU

theorem star_handle (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {qs : List PName} {Pb Pb' : Proc}
    {eff : Effect} {tx tk tr : Ty} {eb eb' rb rb' : Proc}
    {t : Ty} {ē : List Effect} {sig : Network.EffSig}
    (hSig : sig ∈ FSig) (hName : sig.name = eff.name) (hPs : sig.params = qs)
    (hLen : eff.params.length = qs.length) (hNodup : eff.params.Nodup)
    (hTx : tx = Network.substPNamesTy qs eff.params sig.argType)
    (hTk : tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ē t)
    (hΘ : eff.params.toFinset ⊆ Θ)
    (hB : ProphecyProcRedStar FSig D Θ Γ tr (eff :: ē) Pb Pb')
    (hE : ProphecyProcRedStar FSig D Θ (tk :: tx :: Γ) t ē eb eb')
    (hR : ProphecyProcRedStar FSig D Θ (tr :: Γ) t ē rb rb')
    (hTb : TypedN FSig D Θ Γ Pb tr (eff :: ē))
    (hTeb : TypedN FSig D Θ (tk :: tx :: Γ) eb t ē)
    (hTrb : TypedN FSig D Θ (tr :: Γ) rb t ē) :
    ProphecyProcRedStar FSig D Θ Γ t ē
      (.handle Pb (.mk eff tx tk eb tr rb)) (.handle Pb' (.mk eff tx tk eb' tr rb')) := by
  have hTb' := preservation_prophecy_star hWFF hWFD hB hTb
  have hTeb' := preservation_prophecy_star hWFF hWFD hE hTeb
  have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ t ē
    (Network.TypedN.handle Θ Γ qs Pb (.mk eff tx tk eb tr rb) t ē sig
      hSig hName hPs hLen hNodup hTx hTk hΘ hTeb hTrb hTb)
  have hPnRet : Network.pnTy tr ⊆ Θ :=
    (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ tr (eff :: ē) hTb).1
  have s1 := ProphecyProcRedStar.under hWFF hWFD
    (.frame (.handle (.mk eff tx tk eb tr rb)) .hole)
    (.frame Γ (Network.Frame.handle (.mk eff tx tk eb tr rb)) .hole _ _ _ _ _ _
      (.hole _ _ _)
      (Network.TypedEC.handle [] (.mk eff tx tk eb tr rb) t t ē ē qs sig
        hSig hName hPs hLen hNodup hTx hTk hΘ hPnRet hTeb hTrb (.empty _ _ hPn.1 hPn.2)))
    (by simpa [DegenerateCtx.tyCtx] using hB)
  have s2 := ProphecyProcRedStar.under hWFF hWFD
    (.handle Pb' (.handler eff tx tk .hole tr rb))
    (.handleEff Γ Pb' eff tx tk tr .hole rb t t ē ē qs sig
      hSig hName hPs hLen hNodup hTx hTk hΘ (.hole _ _ _) hTrb hTb')
    (by simpa [DegenerateCtx.tyCtx] using hE)
  have s3 := ProphecyProcRedStar.under hWFF hWFD
    (.handle Pb' (.return_ eff tx tk eb' tr .hole))
    (.handleRet Γ Pb' eff tx tk tr eb' .hole t t ē ē qs sig
      hSig hName hPs hLen hNodup hTx hTk hΘ hTeb' (.hole _ _ _) hTb')
    (by simpa [DegenerateCtx.tyCtx] using hR)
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

/-- One root rule, as a prophecy step at the empty degenerate context. -/
theorem ProphecyProcRed.root {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (hP : TypedN FSig D Θ Γ P τ ē) (h : ProphecyRed FSig D Θ Γ ē P P') :
    ProphecyProcRed FSig D Θ Γ τ ē P P' :=
  .step P P' .hole τ ē (.hole _ _ _) (by simpa [DegenerateCtx.tyCtx] using hP)
    (by simpa [DegenerateCtx.tyCtx] using h)

-- ═══ The strip lemma ════════════════════════════════════════════════════════

/-- What pushing a (parallel) prophecy step `P ⇛ P₂` past a real step `P →μ P₁`
leaves: the real step was absorbed (`μ = τ`, and `P₁ ⇝* P₂`), or it is replayed
from `P₂` with the prophecy residue on the result side, or the prophecy step
pruned the offered label. -/
def StripConcl (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx)
    (τ : Ty) (ē : List Effect) (μ : Network.PLabel) (P₁ P₂ : Proc) : Prop :=
  (μ = .silent ∧ ProphecyProcRedStar FSig D Θ [] τ ē P₁ P₂) ∨
  (∃ P₃, Network.ProcStep FSig D P₂ μ P₃ ∧ ProphecyProcRedStar FSig D Θ [] τ ē P₁ P₃) ∨
  OfferFail μ P₂

theorem StripConcl.lift {τ₁ τ : Ty} {ē₁ ē : List Effect} {μ : Network.PLabel} {A₁ A₂ : Proc}
    (f₁ f₂ : Network.Frame) (h : StripConcl FSig D Θ τ₁ ē₁ μ A₁ A₂)
    (hLift : ∀ X, ProphecyProcRedStar FSig D Θ [] τ₁ ē₁ A₁ X →
      ProphecyProcRedStar FSig D Θ [] τ ē (f₁.fill A₁) (f₂.fill X)) :
    StripConcl FSig D Θ τ ē μ (f₁.fill A₁) (f₂.fill A₂) := by
  rcases h with ⟨hμ, hS⟩ | ⟨A₃, hStep, hS⟩ | hF
  · exact Or.inl ⟨hμ, hLift _ hS⟩
  · exact Or.inr (Or.inl ⟨f₂.fill A₃, Network.ProcStep.under_frame f₂ hStep, hLift _ hS⟩)
  · exact Or.inr (Or.inr (hF.frame f₂))

theorem StripConcl.sub (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect} {μ : Network.PLabel} {A₁ A₂ : Proc}
    (h : StripConcl FSig D Θ τ₁ ē₁ μ A₁ A₂)
    (hT : Network.TySub Θ τ₁ τ₂) (hE : Network.EffRow.sub Θ ē₁ ē₂) :
    StripConcl FSig D Θ τ₂ ē₂ μ A₁ A₂ := by
  rcases h with ⟨hμ, hS⟩ | ⟨A₃, hStep, hS⟩ | hF
  · exact Or.inl ⟨hμ, hS.sub hWFF hWFD hT hE⟩
  · exact Or.inr (Or.inl ⟨A₃, hStep, hS.sub hWFF hWFD hT hE⟩)
  · exact Or.inr (Or.inr hF)

theorem StripConcl.prepend {τ : Ty} {ē : List Effect} {μ : Network.PLabel} {X A₁ A₂ : Proc}
    (h : StripConcl FSig D Θ τ ē μ A₁ A₂) (hX : ProphecyProcRedStar FSig D Θ [] τ ē X A₁) :
    StripConcl FSig D Θ τ ē μ X A₂ := by
  rcases h with ⟨hμ, hS⟩ | ⟨A₃, hStep, hS⟩ | hF
  · exact Or.inl ⟨hμ, hX.append hS⟩
  · exact Or.inr (Or.inl ⟨A₃, hStep, hX.append hS⟩)
  · exact Or.inr (Or.inr hF)

/-- A step that fires an offer has one in evaluation position. -/
theorem ProcStep.offer_shape {P P₁ : Proc} {q : PName} {l : BrLabel}
    (h : Network.ProcStep FSig D P (.offerL q l) P₁) :
    (∃ ctx brs, P = Network.EvalCtx.fill ctx (.offer q brs)) ∨
      ∃ ctx t brs, P = Network.EvalCtx.fill ctx (.mu t (.offer q brs)) := by
  cases h with
  | step R R' ctx _ hRed =>
      cases hRed with
      | offer _ _ brs _ _ => exact Or.inl ⟨ctx, brs, rfl⟩
      | muOffer t _ _ brs _ _ => exact Or.inr ⟨ctx, t, brs, rfl⟩

theorem OfferNodup.root {Γ : Network.TyCtx} {ē : List Effect} {P P' : Proc}
    {ctx : Network.EvalCtx} {q : PName} {brs : List (BrLabel × Proc)}
    (hN : OfferNodup P) (hP : P = Network.EvalCtx.fill ctx (.offer q brs))
    (h : ProphecyRed FSig D Θ Γ ē P P') : OfferNodup P' := by
  obtain ⟨ctx', brs', rfl, hs⟩ := h.offer_track ctx q brs hP
  exact OfferNodup.of_offer (hs.nodup (hN.1 ctx q brs hP))

/-- **The strip lemma** (`lem:soundness-step`, for a parallel step).  A prophecy
step `P ⇛ P₂` and a real step `P →μ P₁` of a closed process can be completed to
a square: `P₂ →μ? P₃` with `P₁ ⇝* P₃` — or the prophecy step pruned the label an
offer fires (`OfferFail`), which only the network level can rule out.

`hP₁` is the repair for `recv` (the received constant need not fit); `hNodup`
the repair for repeated labels.  Stated at `Γ = []` because the root rules need
closedness (`⊥ v` steps only when `v` is literally `⊥`); every recursive call is
at an evaluation position, which never binds. -/
theorem ParRed.strip (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P₂ : Proc}
    (hΓ : Γ = []) (h : ParRed FSig D Θ Γ τ ē P P₂) :
    ∀ {μ : Network.PLabel} {P₁ : Proc}, Network.ProcStep FSig D P μ P₁ →
      TypedN FSig D Θ [] P₁ τ ē →
      (∀ q l, μ = .offerL q l → OfferNodup P) →
      StripConcl FSig D Θ τ ē μ P₁ P₂ := by
  induction h with
  | bot | var | const | send | recv | abs | fix =>
      intro μ P₁ hStep _ _
      exact absurd hStep (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
  | call =>
      subst hΓ
      intro μ P₁ hStep _ _
      exact Or.inr (Or.inl ⟨P₁, hStep, .refl _⟩)
  | mu Γ' τk t' ē' q brs brs' hk hPn hq hNe hLbl hBrs _ =>
      -- the same branch fires on both sides; the unrolled continuations are related by
      -- the `μ`'s own parallel step
      subst hΓ
      intro μ P₁ hStep _ _
      have hRed := ProcStep.mu_red hStep
      cases hRed with
      | muOffer _ _ l _ b hmem =>
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
          have hL := hLbl i
          rw [hi] at hL
          cases hb' : brs'[i]? with
          | none => rw [hb'] at hL; simp at hL
          | some b' =>
              rw [hb'] at hL
              have hb1 : b'.1 = l := by simpa using hL.symm
              have hbi : brs'[i]? = some (l, b'.2) := by rw [hb', ← hb1]
              refine Or.inr (Or.inl ⟨_, .step _ _ [] _
                (.muOffer τk q l brs' b'.2 (List.mem_of_getElem? hbi)), ?_⟩)
              exact (ParRed.mu_unfold hWFD hWFF (.mu [] τk t' ē' q brs brs' hk hPn hq hNe hLbl hBrs)
                hk hPn (hBrs i l b b'.2 hi hbi)).toStar hWFF hWFD
  | muBot Γ' τk t' ē' hk hPn hB =>
      -- `μk. ⊥ ↦ ⊥` on both sides
      subst hΓ
      intro μ P₁ hStep _ _
      have hRed := ProcStep.mu_red hStep
      cases hRed with
      | muBot _ => exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.muBot τk), .refl _⟩)
  | sub Γ' A A' τ₁ τ₂ ē₁ ē₂ hPar hT hE ih =>
      subst hΓ
      intro μ P₁ hStep hP₁ hNd
      rcases step_result_typed hWFF hWFD (hPar.typed_left hWFF hWFD) hStep hP₁ with
        hOk | ⟨q, c, rfl, rfl⟩
      · exact (ih rfl hStep hOk hNd).sub hWFF hWFD hT hE
      · rw [hPar.recv_redex_target]
        exact Or.inr (Or.inl ⟨_, hStep, .refl _⟩)
  | ann Γ' τ' ē' A A₁ A' hA hA₁ hE _ ih =>
      -- the retyped side takes the same step (erasure lockstep); a received constant
      -- fits it because erasure keeps base annotations
      subst hΓ
      intro μ P₁ hStep hP₁ hNd
      obtain ⟨Y, hA₁Y, hYE, hY⟩ := ProcStep.erase_lockstep_typed hWFF hWFD hA₁ hE.symm hStep hP₁
      have hIH := ih rfl hA₁Y hY (fun q l hμ => OfferNodup.of_erase hE (hNd q l hμ))
      exact hIH.prepend (ProphecyProcRedStar.single (.retype _ _ hP₁ hY hYE.symm))
  | step Γ' τ' ē' A A₁ A' hA hRed hRest ih =>
      subst hΓ
      intro μ P₁ hStep hP₁ hNd
      rcases root_strip hWFF hWFD hA hRed hStep hP₁ hNd with
        ⟨rfl, rfl⟩ | ⟨P₁', hStep', hcase⟩ | hFail
      · exact Or.inl ⟨rfl, hRest.toStar hWFF hWFD⟩
      · have hP₁' : TypedN FSig D Θ [] P₁' τ' ē' := by
          rcases hcase with rfl | hR'
          · exact hP₁
          · exact prophecyRed_preservation hWFF hWFD hP₁ hR'
        have hNd' : ∀ q l, μ = .offerL q l → OfferNodup A₁ := by
          intro q l hμ
          subst hμ
          rcases ProcStep.offer_shape hStep with ⟨ctx, brs, hAeq⟩ | ⟨ctx, t, brs, hAeq⟩
          · exact OfferNodup.root (hNd q l rfl) hAeq hRed
          · exact (hNd q l rfl).of_track hAeq (ProphecyRed.mu_track hRed ctx t q brs hAeq)
        have hIH := ih rfl hStep' hP₁' hNd'
        rcases hcase with rfl | hR'
        · exact hIH
        · exact hIH.prepend (ProphecyProcRedStar.single (ProphecyProcRed.root hP₁ hR'))
      · exact Or.inr (Or.inr (hFail.par hRest))
  | app Γ' P1 P1' P2 P2' t τ' ē' h1 h2 ih1 ih2 =>
      subst hΓ
      intro μ P₁ hStep hP₁ hNd
      have hT1 := h1.typed_left hWFF hWFD
      have hT2 := h2.typed_left hWFF hWFD
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hV⟩ |
        ⟨hR, hV1, hV2⟩
      · -- the step is in the function
        obtain ⟨t'', hFunR, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hP₁
        rcases step_result_typed hWFF hWFD hT1 hA₁ hFunR with hOk | ⟨q, c, rfl, rfl⟩
        · exact (ih1 rfl hA₁ hOk (fun q l hμ => (hNd q l hμ).frame_inv (.appL P2))).lift
            (.appL P2) (.appL P2')
            (fun X hX => star_app hWFF hWFD hX (h2.toStar hWFF hWFD) hOk hT2)
        · exact absurd (TySub.base_left (lem_inv_const hFunR) rfl) (by simp)
      · -- the step is in the argument, the function being a value
        match P1, hV with
        | .val u, _ =>
          obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
          obtain ⟨t'', hFunR, hArgR⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hP₁
          rcases step_result_typed hWFF hWFD hT2 hB₁ hArgR with hOk | ⟨q, c, rfl, rfl⟩
          · exact (ih2 rfl hB₁ hOk (fun q l hμ => (hNd q l hμ).frame_inv (.appR u))).lift
              (.appR u) (.appR u')
              (fun X hX => star_app hWFF hWFD (h1.toStar hWFF hWFD) hX hT1 hOk)
          · -- the argument is the `recv` redex itself: it is left alone, and the
            -- function's step is re-indexed at the domain the constant fixes
            rw [h2.recv_redex_target]
            refine Or.inr (Or.inl ⟨.app (.val u') (.val (.const c)), ?_, ?_⟩)
            · simpa [Network.Frame.fill] using
                Network.ProcStep.under_frame (Network.Frame.appR u') hB₁
            · have hPnē := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hP₁).2
              have hFunNil := Network.lem_val_EffectFree FSig D Θ [] u _ _ hFunR
              have hSw := ParRed.val_domain_swap_src hWFF hWFD
                (ParRed.effRow_nil_of_isVal hWFF hWFD h1 (by simp [IsVal])) hFunNil
                (TySub.base_left (lem_inv_const hArgR) rfl)
              have hPnArr := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hFunNil).1
              have hSw' : ParRed FSig D Θ [] (.arrow t'' ē' τ') ē' (.val u) (.val u') :=
                .sub _ _ _ _ _ [] ē' hSw (Network.TySub.refl Θ _ hPnArr)
                  ⟨List.nil_subset _, hPnē⟩
              exact star_app hWFF hWFD (hSw'.toStar hWFF hWFD) (.refl _) hFunR hArgR
      · -- a root contraction
        match P1, hV1, P2, hV2 with
        | .val u, _, .val w, _ =>
          cases hR with
          | pApp ty body w =>
              rcases ParRed.val_source_lam hWFF hWFD h1 with
                ⟨t₁, B₁, body', τb, ēb, rfl, hEr, -, hBody, hSub⟩ | ⟨rfl, rfl, rfl⟩
              · obtain ⟨w', rfl⟩ := ParRed.val_to_val h2
                obtain ⟨_a, _b, _c, hEq, hDom, hCod, hEff⟩ :=
                  Network.lem_TySub_inv_arrow_left hSub
                obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
                have hww : ParRed FSig D Θ [] t₁ [] (.val w) (.val w') :=
                  .sub _ _ _ _ _ [] [] (ParRed.effRow_nil_of_isVal hWFF hWFD h2 (by simp [IsVal]))
                    hDom ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
                have hS := ParRed.subst (Γ₁ := []) hWFD (hww.typed_left hWFF hWFD) hww hBody
                have hS' := ParRed.sub _ _ _ _ _ _ _ hS hCod hEff
                refine Or.inr (Or.inl ⟨Network.substProc 0 w' body',
                  .step _ _ [] _ (.pApp t₁ body' w'), ?_⟩)
                -- the source's λ may carry other annotations: retype first
                exact .trans _ _ _ (.retype _ _ hP₁ (hS'.typed_left hWFF hWFD)
                  (Network.eraseProc_subst_congr rfl
                    (by simp only [Network.eraseVal, Network.Val.lam.injEq] at hEr; exact hEr.2)))
                  (hS'.toStar hWFF hWFD)
              · -- `λ x:⊥. ⊥ ⇛ ⊥`: the argument is `⊥` by typing and closedness
                obtain ⟨_ē1, _τ1, hSubL, -⟩ := Network.lem_inv_lam FSig D Θ [] _ _ _ _ hT1
                obtain ⟨_a, _b, _c, hEq, hDom, -, -⟩ := Network.lem_TySub_inv_arrow_left hSubL
                obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
                have ht : t = .bot := TySub.bot_right hDom rfl
                subst ht
                have hw := Network.lem_val_EffectFree FSig D Θ [] w _ _ hT2
                rcases Network.lem_val_bot hw with ⟨i, rfl⟩ | rfl
                · exact absurd hw (fun hv => var_not_typed hv (by simp))
                · rw [h2.val_source_bot]
                  exact Or.inr (Or.inl ⟨.val .bot, .step _ _ [] _ .pBot,
                    by simpa [Network.substProc, Network.substVal] using .refl _⟩)
          | pFix tf ty body w =>
              obtain ⟨tf₁, t₁, B₁, body', τb, ēb, rfl, rfl, hEr, -, hBody, hFix, hSub⟩ :=
                ParRed.val_source_fix hWFF hWFD h1
              obtain ⟨w', rfl⟩ := ParRed.val_to_val h2
              obtain ⟨_a, _b, _c, hEq, hDom, hCod, hEff⟩ := Network.lem_TySub_inv_arrow_left hSub
              obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
              have hww : ParRed FSig D Θ [] t₁ [] (.val w) (.val w') :=
                .sub _ _ _ _ _ [] [] (ParRed.effRow_nil_of_isVal hWFF hWFD h2 (by simp [IsVal]))
                  hDom ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
              have hS1 := ParRed.subst (Γ₁ := [t₁]) hWFD (hFix.typed_left hWFF hWFD) hFix hBody
              simp only [List.length_cons, List.length_nil, Nat.zero_add,
                List.singleton_append] at hS1
              have hS2 := ParRed.subst (Γ₁ := []) hWFD (hww.typed_left hWFF hWFD) hww hS1
              have hS' := ParRed.sub _ _ _ _ _ _ _ hS2 hCod hEff
              refine Or.inr (Or.inl ⟨_, .step _ _ [] _ (.pFix _ t₁ body' w'), ?_⟩)
              exact .trans _ _ _ (.retype _ _ hP₁ (hS'.typed_left hWFF hWFD)
                (Network.eraseProc_subst_congr rfl (Network.eraseProc_subst_congr hEr
                  (by simp only [Network.eraseVal, Network.Val.fix.injEq] at hEr; exact hEr.2.2))))
                (hS'.toStar hWFF hWFD)
          | pBot =>
              rw [h1.val_source_bot, h2.val_source_bot]
              exact Or.inr (Or.inl ⟨_, .step _ _ [] _ .pBot, .refl _⟩)
          | send p c =>
              rw [h1.val_source_rigid (by simp) (by simp) (by simp), h2.val_source_rigid (by simp) (by simp) (by simp)]
              exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.send p c), .refl _⟩)
          | recv p c =>
              rw [h1.val_source_rigid (by simp) (by simp) (by simp), h2.val_source_bot]
              exact Or.inr (Or.inl ⟨_, .step _ _ [] _ (.recv p c), .refl _⟩)
  | ite Γ' Pc Pc' P1 P1' P2 P2' t ē' hc h1 h2 ihc =>
      subst hΓ
      intro μ P₁ hStep hP₁ hNd
      rcases ProcStep.ite_decomp hStep with ⟨C₁, rfl, hC⟩ | ⟨hR, hV⟩
      · obtain ⟨hCR, -, -⟩ := Network.lem_inv_ite FSig D Θ [] _ _ _ _ _ hP₁
        exact (ihc rfl hC hCR (fun q l hμ => (hNd q l hμ).frame_inv (.ite P1 P2))).lift
          (.ite P1 P2) (.ite P1' P2')
          (fun X hX => star_ite hWFF hWFD hX (h1.toStar hWFF hWFD) (h2.toStar hWFF hWFD)
            hCR (h1.typed_left hWFF hWFD) (h2.typed_left hWFF hWFD))
      · match Pc, hV with
        | .val u, _ =>
          cases hR with
          | pIfTrue =>
              rw [hc.val_source_rigid (by simp) (by simp) (by simp)]
              exact Or.inr (Or.inl ⟨P1', .step _ _ [] _ (.pIfTrue _ _), h1.toStar hWFF hWFD⟩)
          | pIfFalse =>
              rw [hc.val_source_rigid (by simp) (by simp) (by simp)]
              exact Or.inr (Or.inl ⟨P2', .step _ _ [] _ (.pIfFalse _ _), h2.toStar hWFF hWFD⟩)
  | choose Γ' p l A A' t ē' hp hA ih =>
      subst hΓ
      intro μ P₁ hStep _ _
      have hR := ProcStep.select_red hStep
      cases hR
      exact Or.inr (Or.inl ⟨A', .step _ _ [] _ (.choice p l A'), hA.toStar hWFF hWFD⟩)
  | offer Γ' p brs brs' t ē' hp hNe hLbl hBrs ih =>
      subst hΓ
      intro μ P₁ hStep _ _
      have hR := ProcStep.offer_red hStep
      cases hR with
      | offer _ l _ _ hmem =>
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
          have hL := hLbl i
          rw [hi] at hL
          cases hb : brs'[i]? with
          | none => rw [hb] at hL; simp at hL
          | some b =>
              rw [hb] at hL
              have hb1 : b.1 = l := by simpa using hL.symm
              have hbi : brs'[i]? = some (l, b.2) := by rw [hb, ← hb1]
              exact Or.inr (Or.inl ⟨b.2,
                .step _ _ [] _ (.offer p l brs' b.2 (List.mem_of_getElem? hbi)),
                (hBrs i l P₁ b.2 hi hbi).toStar hWFF hWFD⟩)
  | raise Γ' sig eff A A' hSig hName hLen hNodup hPs hA ih =>
      subst hΓ
      intro μ P₁ hStep hP₁ hNd
      obtain ⟨A₁, rfl, hA₁⟩ := ProcStep.raise_decomp hStep
      obtain ⟨sig', hSig', hName', -, -, -, -, hArgR, -⟩ :=
        Network.lem_inv_raise FSig D hWFF Θ [] eff _ _ _ hP₁
      have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
      subst hsig
      exact (ih rfl hA₁ hArgR (fun q l hμ => (hNd q l hμ).frame_inv (.raise eff))).lift
        (.raise eff) (.raise eff)
        (fun X hX => star_raise hWFF hWFD hSig' hName hLen hNodup hPs hX hArgR)
  | handle Γ' qs Pb Pb' eff tx tk tr eb eb' rb rb' t ē' sig
      hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet hBody _ _ ihBody =>
      subst hΓ
      intro μ P₁ hStep hP₁ hNd
      rcases ProcStep.handle_decomp hStep with ⟨A₁, rfl, hA₁⟩ | hR
      · obtain ⟨τ0, ē0, qs0, sig0, -, hSubE, -, -, -, -, -, -, -, -, -, -, hBodyR⟩ :=
          Network.lem_inv_handle FSig D hWFF hWFD Θ [] _ _ _ _ hP₁
        have hPnBody := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _
          (hBody.typed_left hWFF hWFD)).2
        have hBodyR' : TypedN FSig D Θ [] A₁ tr (eff :: ē') :=
          .sub Θ [] _ _ _ _ _ hBodyR
            (Network.TySub.refl Θ _ (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hBodyR).1)
            ⟨fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hSubE.1 hx'), hPnBody⟩
        exact (ihBody rfl hA₁ hBodyR'
            (fun q l hμ => (hNd q l hμ).frame_inv (.handle (.mk eff tx tk eb tr rb)))).lift
          (.handle (.mk eff tx tk eb tr rb)) (.handle (.mk eff tx tk eb' tr rb'))
          (fun X hX => star_handle hWFF hWFD hSig hName hPs hLen hNodup hTx hTk hΘ
            hX (hEff.toStar hWFF hWFD) (hRet.toStar hWFF hWFD)
            hBodyR' (hEff.typed_left hWFF hWFD) (hRet.typed_left hWFF hWFD))
      · cases hR with
        | pReturn hd v =>
            obtain ⟨v', rfl⟩ := ParRed.val_to_val hBody
            have hvv : ParRed FSig D Θ [] tr [] (.val v) (.val v') :=
              ParRed.effRow_nil_of_isVal hWFF hWFD hBody (by simp [IsVal])
            refine Or.inr (Or.inl ⟨Network.substProc 0 v' rb', .step _ _ [] _ (.pReturn _ v'), ?_⟩)
            exact (ParRed.subst (Γ₁ := []) hWFD (hvv.typed_left hWFF hWFD) hvv hRet).toStar hWFF hWFD
        | pHandle ctx hd v sigR hNB hSigR hNameR =>
            -- (p-handle): track the raise configuration forward through `⇛`, then
            -- substitute the related values (as `ParRedInt.postpone` does)
            obtain ⟨ctx', v', rfl, hNB', hval, hcont⟩ :=
              ParRed.raise_fwd hWFF hWFD hSigR hNameR rfl hBody rfl hNB
            have hsig : sigR = sig := effSig_unique hWFF hSigR hSig (hNameR.trans hName.symm)
            subst hsig
            subst hPs; subst hTx; subst hTk
            have hFill : ∀ (τh : Ty) (ēh : List Effect),
                Network.TypedN FSig D Θ [] (.raise eff (.val v)) τh ēh →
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
            refine Or.inr (Or.inl ⟨_, .step _ _ [] .silent
              (Network.ProcRed.pHandle ctx'
                (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                  (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t)
                  eb' tr rb') v' sigR hNB' hSigR hNameR), ?_⟩)
            -- substitute the raised value, then the continuation
            have hInner := ParRed.subst
              (Γ₁ := [.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t])
              hWFD (hval.typed_left hWFF hWFD) hval hEff
            simp only [List.length_cons, List.length_nil] at hInner
            have hPnArrow : Network.pnTy
                (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t) ⊆ Θ := by
              have hb := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ eb t ē'
                (hEff.typed_left hWFF hWFD)
              have hWFsig := hWFF.2 sigR hSigR
              have hret : Network.pnTy
                  (Network.substPNamesTy sigR.params eff.params sigR.retType) ⊆ Θ :=
                (Network.lem_procsub_in_ty sigR.params eff.params sigR.retType hLen
                  hWFsig.2.2).trans hΘ
              exact Finset.union_subset (Finset.union_subset hret hb.1) hb.2
            have hvvCont : ParRed FSig D Θ []
                (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t) []
                (.val (.lam (Network.substPNamesTy sigR.params eff.params sigR.retType)
                  (.handle ((Network.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
                    (Network.shiftHandler 0 1
                      (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                        (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t)
                        eb tr rb)))))
                (.val (.lam (Network.substPNamesTy sigR.params eff.params sigR.retType)
                  (.handle ((Network.shiftEvalCtx 0 1 ctx').fill (.val (.var 0)))
                    (Network.shiftHandler 0 1
                      (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                        (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t)
                        eb' tr rb'))))) := by
              refine .abs _ _ t ē' _ _ ?_ hPnArrow
              simp only [Network.shiftHandler]
              refine .handle _ sigR.params _ _ eff _ _ tr _ _ _ _ t ē' sigR
                hSigR hNameR rfl hLen hNodup rfl rfl hΘ ?_ ?_ (hcont _ hFill)
              · have := ParRed.shift (FSig := FSig) (D := D) (Θ := Θ)
                  (Γ₁ := [.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' t,
                    Network.substPNamesTy sigR.params eff.params sigR.argType])
                  (Δ := [Network.substPNamesTy sigR.params eff.params sigR.retType])
                  (Γ := []) hWFD hEff
                simpa using this
              · have := ParRed.shift (FSig := FSig) (D := D) (Θ := Θ) (Γ₁ := [tr])
                  (Δ := [Network.substPNamesTy sigR.params eff.params sigR.retType])
                  (Γ := []) hWFD hRet
                simpa using this
            exact (ParRed.subst (Γ₁ := []) hWFD (hvvCont.typed_left hWFF hWFD) hvvCont
              hInner).toStar hWFF hWFD

/-- `lem:soundness-step` as stated in the appendix: one prophecy step against one
real step (with the three repairs; see the file header). -/
theorem soundness_step (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P P₁ P₂ : Proc} {μ : Network.PLabel}
    (hRed : ProphecyProcRed FSig D Θ [] τ ē P P₂)
    (hStep : Network.ProcStep FSig D P μ P₁)
    (hP₁ : TypedN FSig D Θ [] P₁ τ ē)
    (hNodup : ∀ q l, μ = .offerL q l → OfferNodup P) :
    StripConcl FSig D Θ τ ē μ P₁ P₂ :=
  ParRed.strip hWFF hWFD rfl (ParRed.ofProphecy hWFF hWFD hRed) hStep hP₁ hNodup

theorem OfferFail.star (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {μ : Network.PLabel} {P P' : Proc}
    (hF : OfferFail μ P) (h : ProphecyProcRedStar FSig D Θ Γ τ ē P P') : OfferFail μ P' := by
  induction h with
  | refl => exact hF
  | trans A B C hAB _ ih => exact ih (hF.par (ParRed.ofProphecy hWFF hWFD hAB))

-- ═══ Soundness, single process ══════════════════════════════════════════════

/-- **Soundness, single process**, over a whole `⇝*` chain.  A strip-lemma
induction: each prophecy step of the chain turns the real step into at most one
real step further along, and the `⇝*` residue lands on the result side, where it
is only composed. -/
theorem proc_soundness (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P P₀ : Proc}
    (hChain : ProphecyProcRedStar FSig D Θ [] τ ē P P₀) :
    ∀ {μ : Network.PLabel} {P₁ : Proc}, Network.ProcStep FSig D P μ P₁ →
      TypedN FSig D Θ [] P₁ τ ē →
      (∀ q l, μ = .offerL q l → OfferNodup P) →
      StripConcl FSig D Θ τ ē μ P₁ P₀ := by
  induction hChain with
  | refl A =>
      intro μ P₁ hStep _ _
      exact Or.inr (Or.inl ⟨P₁, hStep, .refl _⟩)
  | trans A B C hAB hBC ih =>
      intro μ P₁ hStep hP₁ hNd
      have hPar := ParRed.ofProphecy hWFF hWFD hAB
      rcases ParRed.strip hWFF hWFD rfl hPar hStep hP₁ hNd with
        ⟨hμ, hS⟩ | ⟨P₃, hStep₃, hS⟩ | hF
      · exact Or.inl ⟨hμ, hS.append hBC⟩
      · have hP₃ := preservation_prophecy_star hWFF hWFD hS hP₁
        have hNd' : ∀ q l, μ = .offerL q l → OfferNodup B := by
          intro q l hμ
          subst hμ
          rcases ProcStep.offer_shape hStep with ⟨ctx, brs, hAeq⟩ | ⟨ctx, t, brs, hAeq⟩
          · exact OfferNodup.par (hNd q l rfl) hAeq hPar
          · exact (hNd q l rfl).of_track hAeq (ParRed.mu_track hPar ctx t q brs hAeq)
        exact (ih hStep₃ hP₃ hNd').prepend hS
      · exact Or.inr (Or.inr (hF.star hWFF hWFD hBC))

-- ═══ Soundness, network level (thm:prophecy-soundness) ══════════════════════

/-- The coherence the target network must have for a prune to be harmless: when
`p` can select `l` towards `q` and `q` offers from `p` in evaluation position, the
offer contains `l`.  For `⟦M⟧` this is the choreography argument of the
appendix's `thm:prophecy-soundness` (steps i–viii); it is a hypothesis here. -/
def SelectCoherent (FSig : List Network.EffSig) (D : List Network.ProcDef)
    (N₀ : Network.Network) : Prop :=
  ∀ (p q : PName) (l : BrLabel) (X Y : Proc) (ctx : Network.EvalCtx)
    (brs : List (BrLabel × Proc)),
    N₀.lookup p = some X → Network.ProcStep FSig D X (.selectL q l) Y →
    N₀.lookup q = some (Network.EvalCtx.fill ctx (.offer p brs)) → l ∈ brs.map Prod.fst

theorem NetProphecyStar.target {Θn : PName → Network.PCtx}
    {T : PName → Ty × List Effect} {N N₀ : Network.Network}
    (h : NetProphecyStar FSig D Θn T N N₀) {p : PName} {X : Proc}
    (hX : N.lookup p = some X) :
    ∃ P₀, N₀.lookup p = some P₀ ∧ ProphecyProcRedStar FSig D (Θn p) [] (T p).1 (T p).2 X P₀ := by
  rcases h p with ⟨hn, -⟩ | ⟨P, P', hP, hP', hc⟩
  · rw [hX] at hn; cases hn
  · rw [hX] at hP; cases hP; exact ⟨P', hP', hc⟩

/-- Updating one process on both sides of a pointwise chain. -/
theorem NetProphecyStar.insert {Θn : PName → Network.PCtx}
    {T : PName → Ty × List Effect} {N N₀ : Network.Network}
    (h : NetProphecyStar FSig D Θn T N N₀) (p : PName) {X X₀ : Proc}
    (hX : ProphecyProcRedStar FSig D (Θn p) [] (T p).1 (T p).2 X X₀) :
    NetProphecyStar FSig D Θn T (N.insert p X) (N₀.insert p X₀) := by
  intro r
  by_cases hr : r = p
  · subst hr
    exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hX⟩
  · rw [Finmap.lookup_insert_of_ne _ hr, Finmap.lookup_insert_of_ne _ hr]
    exact h r

/-- Updating one process on the source side only. -/
theorem NetProphecyStar.update {Θn : PName → Network.PCtx}
    {T : PName → Ty × List Effect} {N N₀ : Network.Network}
    (h : NetProphecyStar FSig D Θn T N N₀) (p : PName) {X X₀ : Proc}
    (hX₀ : N₀.lookup p = some X₀)
    (hX : ProphecyProcRedStar FSig D (Θn p) [] (T p).1 (T p).2 X X₀) :
    NetProphecyStar FSig D Θn T (N.insert p X) N₀ := by
  intro r
  by_cases hr : r = p
  · subst hr
    exact Or.inr ⟨_, _, Finmap.lookup_insert _, hX₀, hX⟩
  · rw [Finmap.lookup_insert_of_ne _ hr]
    exact h r

/-- **`thm:prophecy-soundness`**.  If `𝒩 ⇝* 𝒩₀` (pointwise at `T`) and `𝒩 →lbl 𝒩'`,
then `𝒩₀` matches the step and `𝒩'` catches up by `⇝*` — or, for a silent step,
the step was absorbed and `𝒩' ⇝* 𝒩₀` already.

Generalises the appendix's `⟦M⟧` to any `𝒩₀`; what the proof needs of it is
`SelectCoherent`.  `hTy` (the result is typed at `T`) is the `recv` repair, and
`hNodup` (offers in evaluation position have distinct labels) the repair for
repeated labels. -/
theorem net_soundness (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Θn : PName → Network.PCtx}
    {T : PName → Ty × List Effect} {N N₀ N' : Network.Network} {lbl : Network.NLabel}
    (hRel : NetProphecyStar FSig D Θn T N N₀)
    (hStep : Network.NetStep FSig D N lbl N')
    (hTy : ∀ p P, N'.lookup p = some P → TypedN FSig D (Θn p) [] P (T p).1 (T p).2)
    (hNodup : ∀ p P, N.lookup p = some P → OfferNodup P)
    (hCoh : SelectCoherent FSig D N₀) :
    (lbl = .silent ∧ NetProphecyStar FSig D Θn T N' N₀) ∨
      ∃ Ñ, Network.NetStep FSig D N₀ lbl Ñ ∧ NetProphecyStar FSig D Θn T N' Ñ := by
  cases hStep with
  | tau p ctx P P' _ hLk hRed =>
      obtain ⟨P₀, hP₀, hChain⟩ := hRel.target hLk
      rcases proc_soundness hWFF hWFD hChain (.step P P' ctx .silent hRed)
          (hTy p _ (Finmap.lookup_insert _)) (fun q l h => by cases h) with
        ⟨-, hS⟩ | ⟨P₃, hS₃, hS⟩ | ⟨q, l, -, -, h, -, -⟩
      · exact Or.inl ⟨rfl, hRel.update p hP₀ hS⟩
      · cases hS₃ with
        | step R R' ctx' _ hRed' =>
            exact Or.inr ⟨_, .tau p ctx' R R' N₀ hP₀ hRed', hRel.insert p hS⟩
      · cases h
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      by_cases hpq : p = q
      · -- a process cannot expose both a `send` and a `recv` redex
        subst hpq
        have heq : ctx1.fill P1 = ctx2.fill P2 := by
          rw [h1] at h2; exact Option.some.inj h2
        obtain ⟨hL1, hNV1⟩ := ProcRed.labelled_leaf (by simp) hRed1
        obtain ⟨hL2, hNV2⟩ := ProcRed.labelled_leaf (by simp) hRed2
        have hP := EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ctx1 heq
        subst hP
        cases hRed1; cases hRed2
      · obtain ⟨Pp, hPp, hChainP⟩ := hRel.target h1
        obtain ⟨Pq, hPq, hChainQ⟩ := hRel.target h2
        rcases proc_soundness hWFF hWFD hChainP (.step P1 P1' ctx1 _ hRed1)
            (hTy p _ (by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]))
            (fun q l h => by cases h) with
          ⟨h, -⟩ | ⟨Sp, hSp, hSP⟩ | ⟨_, _, _, _, h, -, -⟩
        · cases h
        · rcases proc_soundness hWFF hWFD hChainQ (.step P2 P2' ctx2 _ hRed2)
              (hTy q _ (Finmap.lookup_insert _)) (fun q l h => by cases h) with
            ⟨h, -⟩ | ⟨Sq, hSq, hSQ⟩ | ⟨_, _, _, _, h, -, -⟩
          · cases h
          · cases hSp with
            | step R1 R1' c1 _ hR1 =>
            cases hSq with
            | step R2 R2' c2 _ hR2 =>
              refine Or.inr ⟨_, .com p q c1 c2 R1 R1' R2 R2' N₀ c hPp hPq hR1 hR2, ?_⟩
              exact (hRel.insert p hSP).insert q hSQ
          · cases h
        · cases h
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      by_cases hpq : p = q
      · subst hpq
        have heq : ctx1.fill P1 = ctx2.fill P2 := by
          rw [h1] at h2; exact Option.some.inj h2
        obtain ⟨hL1, hNV1⟩ := ProcRed.labelled_leaf (by simp) hRed1
        obtain ⟨hL2, hNV2⟩ := ProcRed.labelled_leaf (by simp) hRed2
        have hP := EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ctx1 heq
        subst hP
        cases hRed1; cases hRed2
      · obtain ⟨Pp, hPp, hChainP⟩ := hRel.target h1
        obtain ⟨Pq, hPq, hChainQ⟩ := hRel.target h2
        rcases proc_soundness hWFF hWFD hChainP (.step P1 P1' ctx1 _ hRed1)
            (hTy p _ (by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]))
            (fun q l h => by cases h) with
          ⟨h, -⟩ | ⟨Sp, hSp, hSP⟩ | ⟨_, _, _, _, h, -, -⟩
        · cases h
        · rcases proc_soundness hWFF hWFD hChainQ (.step P2 P2' ctx2 _ hRed2)
              (hTy q _ (Finmap.lookup_insert _))
              (fun _ _ _ => hNodup q _ h2) with
            ⟨h, -⟩ | ⟨Sq, hSq, hSQ⟩ | ⟨q', l', ctx₀, brs₀, hμ, hPq₀, hl⟩
          · cases h
          · cases hSp with
            | step R1 R1' c1 _ hR1 =>
            cases hSq with
            | step R2 R2' c2 _ hR2 =>
              refine Or.inr ⟨_, .select p q c1 c2 R1 R1' R2 R2' N₀ l hPp hPq hR1 hR2, ?_⟩
              exact (hRel.insert p hSP).insert q hSQ
          · -- the prophecy chain pruned `l` from `q`'s offer, but `p` still selects it
            simp only [Network.PLabel.offerL.injEq] at hμ
            obtain ⟨rfl, rfl⟩ := hμ
            exact absurd (hCoh p q l Pp Sp ctx₀ brs₀ hPp hSp (hPq₀ ▸ hPq)) hl
        · cases h

/-- Offer tracking along a whole chain. -/
theorem ProphecyProcRedStar.offer_track (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ProphecyProcRedStar FSig D Θ Γ τ ē P P') :
    ∀ ctx q brs, P = Network.EvalCtx.fill ctx (.offer q brs) →
      ∃ ctx' brs', P' = Network.EvalCtx.fill ctx' (.offer q brs') ∧
        (brs'.map Prod.fst).Sublist (brs.map Prod.fst) := by
  induction h with
  | refl => intro ctx q brs hP; exact ⟨ctx, brs, hP, List.Sublist.refl _⟩
  | trans A B C hAB _ ih =>
      intro ctx q brs hP
      obtain ⟨ctx₁, brs₁, hB, hs₁⟩ := (ParRed.ofProphecy hWFF hWFD hAB).offer_track ctx q brs hP
      obtain ⟨ctx₂, brs₂, hC, hs₂⟩ := ih ctx₁ q brs₁ hB
      exact ⟨ctx₂, brs₂, hC, hs₂.trans hs₁⟩

/-- A select step keeps the source's type. -/
theorem ProcStep.select_typed (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {X Y : Proc} {q : PName} {l : BrLabel} {τ : Ty} {ē : List Effect}
    (hX : TypedN FSig D Θ [] X τ ē) (h : Network.ProcStep FSig D X (.selectL q l) Y) :
    TypedN FSig D Θ [] Y τ ē := by
  cases h with
  | step R R' ctx _ hRed =>
      obtain ⟨σ, ρ, hEC, hR⟩ := Network.lem_effectsToContexts FSig D hWFF hWFD Θ [] ctx τ ē R hX
      cases hRed with
      | choice =>
          exact Network.lem_contextSub FSig D hWFF hWFD Θ [] ctx σ τ ρ ē hEC _
            (Network.lem_inv_choose Θ [] _ _ _ σ ρ hR).2

/-- `SelectCoherent` transfers backwards along `⇝*` (the appendix's step (i)): the
offer only loses labels, and the select is still there at the end of `p`'s chain.
So downstream it suffices to establish it for the projection of a normal form. -/
theorem SelectCoherent.of_star (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Θn : PName → Network.PCtx} {T : PName → Ty × List Effect} {N N₀ : Network.Network}
    (hRel : NetProphecyStar FSig D Θn T N N₀)
    (hTy₀ : ∀ p P, N₀.lookup p = some P → TypedN FSig D (Θn p) [] P (T p).1 (T p).2)
    (hCoh : SelectCoherent FSig D N₀) : SelectCoherent FSig D N := by
  intro p q l X Y ctx brs hX hStepX hQ
  obtain ⟨X₀, hX₀, hChainX⟩ := hRel.target hX
  obtain ⟨Q₀, hQ₀, hChainQ⟩ := hRel.target hQ
  have hXty := hChainX.source_typed hWFF hWFD (hTy₀ p X₀ hX₀)
  rcases proc_soundness hWFF hWFD hChainX hStepX (ProcStep.select_typed hWFF hWFD hXty hStepX)
      (fun _ _ h => by cases h) with ⟨h, -⟩ | ⟨Y₀, hY₀, -⟩ | ⟨_, _, _, _, h, -, -⟩
  · cases h
  · obtain ⟨ctx₀, brs₀, rfl, hs⟩ := hChainQ.offer_track hWFF hWFD ctx p brs rfl
    exact hs.subset (hCoh p q l X₀ Y₀ ctx₀ brs₀ hX₀ hY₀ hQ₀)
  · cases h

end Prophecy

end Choreff
