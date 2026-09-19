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
  ∀ ctx q brs, P = Network.EvalCtx.fill ctx (.offer q brs) → (brs.map Prod.fst).Nodup

theorem OfferNodup.frame_inv {P : Proc} (f : Network.Frame)
    (h : OfferNodup (f.fill P)) : OfferNodup P := by
  intro ctx q brs hP
  exact h (ctx ++ [f]) q brs (by rw [Network.EvalCtx.fill_snoc, hP])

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
  | botLam => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_offer_not_isVal
  | bottom P0 =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_offer_appR hP.symm
      exact ⟨rest ++ [.appR (.lam .bot (.val .bot))], brs,
        by rw [Network.EvalCtx.fill_snoc]; rfl, List.Sublist.refl _⟩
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

/-- A failure persists along a parallel step. -/
theorem OfferFail.par {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {μ : Network.PLabel}
    {P P' : Proc} (hF : OfferFail μ P) (h : ParRed FSig D Θ Γ τ ē P P') : OfferFail μ P' := by
  obtain ⟨q, l, ctx, brs, rfl, rfl, hl⟩ := hF
  obtain ⟨ctx', brs', rfl, hs⟩ := h.offer_track ctx q brs rfl
  exact ⟨q, l, ctx', brs', rfl, rfl, fun hm => hl (hs.subset hm)⟩

/-- Distinct labels persist along a parallel step — for the offer the real step
fires, which is the only one `ParRed.strip` asks about. -/
theorem OfferNodup.par {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    {ctx : Network.EvalCtx} {q : PName} {brs : List (BrLabel × Proc)}
    (hN : OfferNodup P) (hP : P = Network.EvalCtx.fill ctx (.offer q brs))
    (h : ParRed FSig D Θ Γ τ ē P P') : OfferNodup P' := by
  obtain ⟨ctx', brs', rfl, hs⟩ := h.offer_track ctx q brs hP
  intro ctx'' q'' brs'' hEq
  obtain ⟨-, rfl⟩ := EvalCtx.offer_decomp_unique hEq.symm
  exact hs.nodup (hN ctx q brs hP)

-- ═══ Root rules against a real step ═════════════════════════════════════════

/-- `subst` undoes the shift a frame picks up when it moves under a binder. -/
theorem Frame.subst_shift_self' (c : Nat) (w : Network.Val) (f : Network.Frame) :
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
            have hNd := hNodup q l' rfl [] q brs rfl
            have := List.inj_on_of_nodup_map hNd (hSub.subset hX) hmem rfl
            exact hmem' (this ▸ hX)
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
                      rw [Network.substProc_frame_fill, Frame.subst_shift_self']; rfl
          · -- a handler catching a raise in `(λ x:t. R) Q`: the raise is in `Q`,
            -- which the side condition types without the handled effect
            obtain ⟨hd, ctx, v, rfl, hX, hNB⟩ := ProcRed.frame_root hR (by simp [IsVal])
            obtain ⟨ctx₀, rfl, rfl⟩ := Network.EvalCtx.fill_raise_appR_shape hX.symm
            obtain ⟨ē', -, hNotIn, hQty⟩ := hSide hd rfl t _ rfl
            have hNB₀ : hd.eff ∉ Network.EvalCtx.boundHandlers ctx₀ := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            exact absurd (raise_in_effRow hWFF hWFD ctx₀ hd.eff v hNB₀ hQty) hNotIn

-- ═══ Inversions of `⇛` out of a value ═══════════════════════════════════════

/-- Out of a value other than an abstraction, a parallel step is the identity. -/
theorem ParRed.val_source_rigid {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {u : Network.Val} {P' : Proc} (h : ParRed FSig D Θ Γ τ ē (.val u) P')
    (hLam : ∀ t b, u ≠ .lam t b) (hFix : ∀ tf t b, u ≠ .fix tf t b) : P' = .val u := by
  generalize hS : (Proc.val u) = S at h
  induction h generalizing u with
  | bot => cases hS; rfl
  | var => cases hS; rfl
  | const => cases hS; rfl
  | send => cases hS; rfl
  | recv => cases hS; rfl
  | abs => cases hS; exact absurd rfl (hLam _ _)
  | fix => cases hS; exact absurd rfl (hFix _ _ _)
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hLam hFix hS
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨rfl, -⟩ := ProphecyRed.from_val hRed
      exact absurd rfl (hLam _ _)
  | _ => simp at hS

theorem ParRed.val_source_bot {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē (.val .bot) P') : P' = .val .bot :=
  h.val_source_rigid (by simp) (by simp)

/-- Out of an abstraction: the body steps, or `botLam` folds `λ x:⊥. ⊥` to `⊥`. -/
theorem ParRed.val_source_lam {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {t : Ty} {body : Proc} {P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē (.val (.lam t body)) P') :
    (∃ body' τb ēb, P' = .val (.lam t body') ∧
      ParRed FSig D Θ (t :: Γ) τb ēb body body' ∧ Network.TySub Θ (.arrow t ēb τb) τ) ∨
    (t = .bot ∧ body = .val .bot ∧ P' = .val .bot) := by
  generalize hS : (Proc.val (.lam t body)) = S at h
  induction h generalizing t body with
  | abs Γ' t' τ' ē' b b' hb hPn _ =>
      cases hS
      exact Or.inl ⟨b', τ', ē', rfl, hb, Network.TySub.refl Θ _ hPn⟩
  | sub Γ' A A' τ₁ τ₂ ē₁ ē₂ _ hT2 hE ih =>
      rcases ih hS with ⟨body', τb, ēb, rfl, hBody, hSub⟩ | hBot
      · exact Or.inl ⟨body', τb, ēb, rfl, hBody, Network.TySub.trans _ _ _ hSub hT2⟩
      · exact Or.inr hBot
  | step Γ' τ' ē' A A₁ A' hA hRed hRest ih =>
      subst hS
      obtain ⟨hu, rfl⟩ := ProphecyRed.from_val hRed
      simp only [Network.Val.lam.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact Or.inr ⟨rfl, rfl, hRest.val_source_bot⟩
  | _ => simp at hS

/-- Out of a `fix`: only the body steps (`botLam` needs a `λ`). -/
theorem ParRed.val_source_fix {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {tf t : Ty} {body : Proc} {P' : Proc}
    (h : ParRed FSig D Θ Γ τ ē (.val (.fix tf t body)) P') :
    ∃ body' τb ēb, tf = .arrow t ēb τb ∧ P' = .val (.fix tf t body') ∧
      ParRed FSig D Θ (t :: tf :: Γ) τb ēb body body' ∧
      ParRed FSig D Θ Γ tf [] (.val (.fix tf t body)) (.val (.fix tf t body')) ∧
      Network.TySub Θ tf τ := by
  generalize hS : (Proc.val (.fix tf t body)) = S at h
  induction h generalizing tf t body with
  | fix Γ' t' τ' ē' b b' hb hPn _ =>
      cases hS
      exact ⟨b', τ', ē', rfl, rfl, hb, .fix _ _ τ' ē' _ _ hb hPn, Network.TySub.refl Θ _ hPn⟩
  | sub Γ' A A' τ₁ τ₂ ē₁ ē₂ _ hT2 hE ih =>
      obtain ⟨body', τb, ēb, h1, rfl, hBody, hFix, hSub⟩ := ih hS
      exact ⟨body', τb, ēb, h1, rfl, hBody, hFix, Network.TySub.trans _ _ _ hSub hT2⟩
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨hu, -⟩ := ProphecyRed.from_val hRed
      simp at hu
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
      rw [h1.val_source_rigid (by simp) (by simp), h2.val_source_bot]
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
  | _ => simp at hS

-- ═══ Forward parallel raise tracking ════════════════════════════════════════
--
-- `raise_prophecy` run at `⇛`, in the direction soundness needs: the SOURCE is
-- a raise configuration.  It must be a single parallel step (not `raise_prophecy`
-- iterated) because the (p-handle) case substitutes the raised value into the
-- handler at the handler's own argument type, which `ParRed.subst` supports and
-- the `⇝*` clause of `raise_prophecy` (stated at an arbitrary `τarg`) does not.
-- Mirror image of `ParRedInt.raise_inv`.

theorem EvalCtx.fill_raise_ite_shape' {ctx : Network.EvalCtx} {eff : Effect}
    {v : Network.Val} {C A B : Proc}
    (hEq : ctx.fill (.raise eff (.val v)) = .ite C A B) :
    ∃ ctx₀ : Network.EvalCtx, ctx = ctx₀ ++ [.ite A B] ∧
      C = ctx₀.fill (.raise eff (.val v)) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [Network.EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [Network.EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Network.Frame.fill, Proc.ite.injEq, reduceCtorEq] at hEq
    exact ⟨ctx₀, by rw [hEq.2.1, hEq.2.2], hEq.1.symm⟩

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
  | call =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_call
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
      obtain ⟨ctx₁, rfl, hPc⟩ := EvalCtx.fill_raise_ite_shape' hEq.symm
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
      | botLam => exact absurd hEq.symm (Network.EvalCtx.fill_raise_ne_val ctx _ _ _)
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

end Prophecy

end Choreff
