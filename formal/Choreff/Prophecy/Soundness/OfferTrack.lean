import Choreff.Prophecy.Completeness.Net

/-!
# Tracking offers

Offers in evaluation position along prophecy steps: `OfferFail`, `OfferNodup`, `ParRed.offer_track`.
-/

-- Soundness of the prophecy relation.
--
-- Shape of the argument.  Unlike completeness, no standardization is needed: a
-- prophecy step pushed past ONE real step leaves at most one real step on the
-- other side, and a `⇝*` residue on the side of the *result* — which is only
-- ever composed, never pushed again.  So the chain `P ⇝* P₀` is consumed one
-- step at a time (`proc_soundness`), a strip-lemma induction.
--
-- The single-step lemma is proved for a *parallel* step (`ParRed.strip`) because
-- `ParRed`'s congruence rules follow the term structure, which is what the real
-- step's decomposition (`ProcStep.*_decomp`) follows too, so no analysis of how a
-- network context and an evaluation context overlap is needed.  A single
-- `⇝` is a `⇛` (`ParRed.ofProphecy`).
--
-- Three side conditions, discharged for `⟦M⟧` by `Prophecy.soundness`:
--   * the result of the real step must be typed (`recv` returns any constant);
--   * the offer being fired must have distinct labels (pruning keeps a sublist,
--     so this persists);
--   * a prune that removes the fired label is not excluded by hypothesis but
--     reported as a third outcome, `OfferFail`, which the network-level theorem
--     refutes with `SelectCoherent`.

namespace Choreff

open Network (Exp Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy

variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : Network.PCtx}

-- ═══ Step infrastructure ════════════════════════════════════════════════════

/-- An offer is a leaf: no frame fills to it. -/
theorem offer_leaf {q : PName} {brs : List (BrLabel × Exp)} :
    (∀ (ℱ : Network.Frame) (Z : Exp), Exp.offer q brs = ℱ.fill Z → IsVal Z) ∧
      ¬ IsVal (Exp.offer q brs) := by
  refine ⟨fun ℱ Z h => ?_, by simp [IsVal]⟩
  cases ℱ <;> simp [Network.Frame.fill] at h

/-- Decomposing a term as "evaluation context around an offer" is unique. -/
theorem EvalCtx.offer_decomp_unique {ℰ₁ ℰ₂ : Network.EvalCtx} {q₁ q₂ : PName}
    {b₁ b₂ : List (BrLabel × Exp)}
    (h : ℰ₁.fill (.offer q₁ b₁) = ℰ₂.fill (.offer q₂ b₂)) : q₁ = q₂ ∧ b₁ = b₂ := by
  have := EvalCtx.leaf_unique offer_leaf.1 offer_leaf.1 offer_leaf.2 offer_leaf.2 ℰ₁ h
  simp only [Exp.offer.injEq] at this
  exact this

theorem EvalCtx.fill_offer_not_isVal {ℰ : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Exp)} : ¬ IsVal (ℰ.fill (.offer q brs)) :=
  EvalCtx.fill_not_isVal (by simp [IsVal])

/-- `ℰ[raise_eff v]` does not step at all, provided `eff` is not caught in `ℰ`. -/
theorem ProcStep.raise_stuck {e : Effect} {v : Network.Val} {a : Network.Action} {X : Exp} :
    ∀ (ℰ : Network.EvalCtx), e ∉ ℰ.boundHandlers →
      ¬ Network.ProcStep 𝔽 𝔻 (ℰ.fill (.raise e (.val v))) a X := by
  intro ℰ
  induction ℰ using List.reverseRecOn generalizing X with
  | nil =>
      intro _ h
      obtain ⟨A₁, -, hA⟩ := ProcStep.raise_decomp h
      exact ProcStep.source_not_isVal hA (by simp [IsVal])
  | append_singleton rest ℱ ih =>
      intro hNB h
      have hNB' : e ∉ Network.EvalCtx.boundHandlers rest := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      have hNV : ¬ IsVal (Network.EvalCtx.fill rest (.raise e (.val v))) := EvalCtx.fill_not_isVal (by simp [IsVal])
      rw [Network.EvalCtx.fill_snoc] at h
      cases ℱ with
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
          · generalize hS : Exp.handle (Network.EvalCtx.fill rest (.raise e (.val v))) hd = S
              at hRed
            cases hRed with
            | pReturn hd' w =>
                simp only [Exp.handle.injEq] at hS
                exact absurd hS.1 (Network.EvalCtx.fill_raise_ne_val rest _ _ _)
            | pHandle ℰ' hd' w sig _ _ _ =>
                simp only [Exp.handle.injEq] at hS
                obtain ⟨hB, rfl⟩ := hS
                obtain ⟨-, rfl, -⟩ := Network.EvalCtx.raise_decomp_unique _ _ _ _ _ _ hB
                exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                  (Or.inr (by simp [Network.EvalCtx.boundHandlers])))
            | _ => simp at hS

/-- A silent redex at the root has exactly one step: its own contraction. -/
theorem ProcStep.root_silent_det (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {P P' P₁ : Exp} {a : Network.Action}
    (hRed : Network.ProcRed 𝔽 𝔻 P .ε P')
    (hStep : Network.ProcStep 𝔽 𝔻 P a P₁) : a = .ε ∧ P₁ = P' := by
  cases hRed with
  | pApp ty body v =>
      have h := ProcStep.app_val_val hStep
      cases h; exact ⟨rfl, rfl⟩
  | pBot =>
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
      · generalize hS : Exp.handle (.val v) hd = S at h
        cases h with
        | pReturn => cases hS; exact ⟨rfl, rfl⟩
        | pHandle ℰ' hd' w sig _ _ _ =>
            simp only [Exp.handle.injEq] at hS
            exact absurd hS.1.symm (Network.EvalCtx.fill_raise_ne_val _ _ _ _)
        | _ => simp at hS
  | pHandle ℰ hd v sig hNB hSig hName =>
      rcases ProcStep.handle_decomp hStep with ⟨A₁, -, hA⟩ | h
      · exact absurd hA (ProcStep.raise_stuck ℰ hNB)
      · generalize hS : Exp.handle (ℰ.fill (.raise hd.eff (.val v))) hd = S at h
        cases h with
        | pReturn hd' w =>
            simp only [Exp.handle.injEq] at hS
            exact absurd hS.1 (Network.EvalCtx.fill_raise_ne_val _ _ _ _)
        | pHandle ℰ' hd' w sig' _ hSig' hName' =>
            simp only [Exp.handle.injEq] at hS
            obtain ⟨hB, rfl⟩ := hS
            obtain ⟨rfl, -, rfl⟩ := Network.EvalCtx.raise_decomp_unique _ _ _ _ _ _ hB
            have := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
            subst this
            exact ⟨rfl, rfl⟩
        | _ => simp at hS

-- ─── An offer at an evaluation position is not a silent redex ───────────────

/-- An evaluation context around an offer, with one frame peeled off: the frame is
the context's outermost one, and its hole holds the rest. -/
theorem EvalCtx.fill_offer_frame {ℰ : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Exp)} {ℱ : Network.Frame} {Z : Exp}
    (h : ℰ.fill (.offer q brs) = ℱ.fill Z) (hZ : ∀ w, Z ≠ .val w) :
    ∃ rest, ℰ = rest ++ [ℱ] ∧ Z = Network.EvalCtx.fill rest (.offer q brs) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
  · rw [Network.EvalCtx.fill_nil] at h
    cases ℱ <;> simp [Network.Frame.fill] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    have hX : ∀ w, Network.EvalCtx.fill rest (.offer q brs) ≠ .val w := fun w hw =>
      EvalCtx.fill_offer_not_isVal (by rw [hw]; simp [IsVal])
    obtain ⟨rfl, hEq⟩ := Network.Frame.fill_inj_of_ne_val hX hZ h
    exact ⟨rest, rfl, hEq.symm⟩

theorem EvalCtx.fill_offer_ne_app_val {ℰ : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Exp)} {a b : Network.Val} :
    ℰ.fill (.offer q brs) ≠ .app (.val a) (.val b) := by
  intro h
  rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
  · simp [Network.EvalCtx.fill_nil] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    cases ℱ' <;> simp only [Network.Frame.fill, Exp.app.injEq, reduceCtorEq] at h
    · exact EvalCtx.fill_offer_not_isVal (by rw [h.1]; simp [IsVal])
    · exact EvalCtx.fill_offer_not_isVal (by rw [h.2]; simp [IsVal])

theorem EvalCtx.fill_offer_ne_ite_val {ℰ : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Exp)} {a : Network.Val} {pt pe : Exp} :
    ℰ.fill (.offer q brs) ≠ .ite (.val a) pt pe := by
  intro h
  rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
  · simp [Network.EvalCtx.fill_nil] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    cases ℱ' <;> simp only [Network.Frame.fill, Exp.ite.injEq, reduceCtorEq] at h
    exact EvalCtx.fill_offer_not_isVal (by rw [h.1]; simp [IsVal])

/-- A raise configuration and an offer cannot sit at the same evaluation position. -/
theorem EvalCtx.fill_offer_ne_fill_raise {ℰ ℰ' : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Exp)} {e : Effect} {v : Network.Val} :
    ℰ.fill (.offer q brs) ≠ ℰ'.fill (.raise e (.val v)) := by
  intro h
  have hRaise : ∀ (ℱ : Network.Frame) (Z : Exp), Exp.raise e (.val v) = ℱ.fill Z → IsVal Z := by
    intro ℱ Z hf
    cases ℱ <;> simp [Network.Frame.fill] at hf
    rw [← hf.2]; simp [IsVal]
  have := EvalCtx.leaf_unique offer_leaf.1 hRaise offer_leaf.2 (by simp [IsVal]) ℰ h
  simp at this

/-- An offer in evaluation position under `V •` sits in the argument. -/
theorem EvalCtx.fill_offer_appR {ℰ : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Exp)} {u : Network.Val} {Z : Exp}
    (h : ℰ.fill (.offer q brs) = .app (.val u) Z) :
    ∃ rest, ℰ = rest ++ [.appR u] ∧ Z = Network.EvalCtx.fill rest (.offer q brs) := by
  refine EvalCtx.fill_offer_frame (ℱ := .appR u) h (fun w hw => ?_)
  subst hw
  exact EvalCtx.fill_offer_ne_app_val h

theorem ProcRed.silent_ne_offer_fill {R R' : Exp} {ℰ : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Exp)}
    (h : Network.ProcRed 𝔽 𝔻 R .ε R') : R ≠ ℰ.fill (.offer q brs) := by
  intro hEq
  cases h with
  | pApp => exact EvalCtx.fill_offer_ne_app_val hEq.symm
  | pBot => exact EvalCtx.fill_offer_ne_app_val hEq.symm
  | pIfTrue => exact EvalCtx.fill_offer_ne_ite_val hEq.symm
  | pIfFalse => exact EvalCtx.fill_offer_ne_ite_val hEq.symm
  | pDef =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq; cases ℱ' <;> simp [Network.Frame.fill] at hEq
  | pReturn hd v =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases ℱ' <;> simp only [Network.Frame.fill, Exp.handle.injEq, reduceCtorEq] at hEq
        exact EvalCtx.fill_offer_not_isVal (by rw [← hEq.1]; simp [IsVal])
  | pHandle ℰ' hd v sig =>
      obtain ⟨rest, -, hZ⟩ := EvalCtx.fill_offer_frame (ℱ := .handle hd) hEq.symm
        (fun w => Network.EvalCtx.fill_raise_ne_val _ _ _ w)
      exact EvalCtx.fill_offer_ne_fill_raise hZ.symm

-- ─── The same, for a recursive offer ─────────────

/-- A recursive offer is a leaf too. -/
theorem fix_leaf {t : Ty} {q : PName} {brs : List (BrLabel × Exp)} :
    (∀ (ℱ : Network.Frame) (Z : Exp), Exp.fix t q brs = ℱ.fill Z → IsVal Z) ∧
      ¬ IsVal (Exp.fix t q brs) := by
  refine ⟨fun ℱ Z h => ?_, by simp [IsVal]⟩
  cases ℱ <;> simp [Network.Frame.fill] at h

theorem EvalCtx.fill_fix_not_isVal {ℰ : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Exp)} : ¬ IsVal (ℰ.fill (.fix t q brs)) :=
  EvalCtx.fill_not_isVal (by simp [IsVal])

/-- An evaluation context around an offer, with one frame peeled off: the frame is
the context's outermost one, and its hole holds the rest. -/
theorem EvalCtx.fill_fix_frame {ℰ : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Exp)} {ℱ : Network.Frame} {Z : Exp}
    (h : ℰ.fill (.fix t q brs) = ℱ.fill Z) (hZ : ∀ w, Z ≠ .val w) :
    ∃ rest, ℰ = rest ++ [ℱ] ∧ Z = Network.EvalCtx.fill rest (.fix t q brs) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
  · rw [Network.EvalCtx.fill_nil] at h
    cases ℱ <;> simp [Network.Frame.fill] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    have hX : ∀ w, Network.EvalCtx.fill rest (.fix t q brs) ≠ .val w := fun w hw =>
      EvalCtx.fill_fix_not_isVal (by rw [hw]; simp [IsVal])
    obtain ⟨rfl, hEq⟩ := Network.Frame.fill_inj_of_ne_val hX hZ h
    exact ⟨rest, rfl, hEq.symm⟩

theorem EvalCtx.fill_fix_ne_app_val {ℰ : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Exp)} {a b : Network.Val} :
    ℰ.fill (.fix t q brs) ≠ .app (.val a) (.val b) := by
  intro h
  rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
  · simp [Network.EvalCtx.fill_nil] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    cases ℱ' <;> simp only [Network.Frame.fill, Exp.app.injEq, reduceCtorEq] at h
    · exact EvalCtx.fill_fix_not_isVal (by rw [h.1]; simp [IsVal])
    · exact EvalCtx.fill_fix_not_isVal (by rw [h.2]; simp [IsVal])

theorem EvalCtx.fill_fix_ne_ite_val {ℰ : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Exp)} {a : Network.Val} {pt pe : Exp} :
    ℰ.fill (.fix t q brs) ≠ .ite (.val a) pt pe := by
  intro h
  rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
  · simp [Network.EvalCtx.fill_nil] at h
  · rw [Network.EvalCtx.fill_snoc] at h
    cases ℱ' <;> simp only [Network.Frame.fill, Exp.ite.injEq, reduceCtorEq] at h
    exact EvalCtx.fill_fix_not_isVal (by rw [h.1]; simp [IsVal])

/-- A raise configuration and an offer cannot sit at the same evaluation position. -/
theorem EvalCtx.fill_fix_ne_fill_raise {ℰ ℰ' : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Exp)} {e : Effect} {v : Network.Val} :
    ℰ.fill (.fix t q brs) ≠ ℰ'.fill (.raise e (.val v)) := by
  intro h
  have hRaise : ∀ (ℱ : Network.Frame) (Z : Exp), Exp.raise e (.val v) = ℱ.fill Z → IsVal Z := by
    intro ℱ Z hf
    cases ℱ <;> simp [Network.Frame.fill] at hf
    rw [← hf.2]; simp [IsVal]
  have := EvalCtx.leaf_unique fix_leaf.1 hRaise fix_leaf.2 (by simp [IsVal]) ℰ h
  simp at this

/-- An offer in evaluation position under `V •` sits in the argument. -/
theorem EvalCtx.fill_fix_appR {ℰ : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Exp)} {u : Network.Val} {Z : Exp}
    (h : ℰ.fill (.fix t q brs) = .app (.val u) Z) :
    ∃ rest, ℰ = rest ++ [.appR u] ∧ Z = Network.EvalCtx.fill rest (.fix t q brs) := by
  refine EvalCtx.fill_fix_frame (ℱ := .appR u) h (fun w hw => ?_)
  subst hw
  exact EvalCtx.fill_fix_ne_app_val h

theorem ProcRed.silent_ne_fix_fill {R R' : Exp} {ℰ : Network.EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Exp)}
    (h : Network.ProcRed 𝔽 𝔻 R .ε R') : R ≠ ℰ.fill (.fix t q brs) := by
  intro hEq
  cases h with
  | pApp => exact EvalCtx.fill_fix_ne_app_val hEq.symm
  | pBot => exact EvalCtx.fill_fix_ne_app_val hEq.symm
  | pIfTrue => exact EvalCtx.fill_fix_ne_ite_val hEq.symm
  | pIfFalse => exact EvalCtx.fill_fix_ne_ite_val hEq.symm
  | pDef =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq; cases ℱ' <;> simp [Network.Frame.fill] at hEq
  | pReturn hd v =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases ℱ' <;> simp only [Network.Frame.fill, Exp.handle.injEq, reduceCtorEq] at hEq
        exact EvalCtx.fill_fix_not_isVal (by rw [← hEq.1]; simp [IsVal])
  | pHandle ℰ' hd v sig =>
      obtain ⟨rest, -, hZ⟩ := EvalCtx.fill_fix_frame (ℱ := .handle hd) hEq.symm
        (fun w => Network.EvalCtx.fill_raise_ne_val _ _ _ w)
      exact EvalCtx.fill_fix_ne_fill_raise hZ.symm

/-- A plain offer and a recursive offer never sit at the same evaluation position. -/
theorem EvalCtx.fill_offer_ne_fill_fix {ℰ ℰ' : Network.EvalCtx} {q q' : PName}
    {brs brs' : List (BrLabel × Exp)} {t : Ty} :
    ℰ.fill (.offer q brs) ≠ ℰ'.fill (.fix t q' brs') := by
  intro h
  have := EvalCtx.leaf_unique offer_leaf.1 fix_leaf.1 offer_leaf.2 fix_leaf.2 ℰ h
  simp at this

/-- Decomposing a term as "evaluation context around a recursive offer" is unique. -/
theorem EvalCtx.fix_decomp_unique {ℰ₁ ℰ₂ : Network.EvalCtx} {t₁ t₂ : Ty} {q₁ q₂ : PName}
    {b₁ b₂ : List (BrLabel × Exp)}
    (h : ℰ₁.fill (.fix t₁ q₁ b₁) = ℰ₂.fill (.fix t₂ q₂ b₂)) :
    q₁ = q₂ ∧ b₁ = b₂ := by
  have := EvalCtx.leaf_unique fix_leaf.1 fix_leaf.1 fix_leaf.2 fix_leaf.2 ℰ₁ h
  simp only [Exp.fix.injEq] at this
  exact ⟨this.2.1, this.2.2⟩

-- ═══ The failure outcome, and distinct labels ═══════════════════════════════

/-- The real step fires `&_q l`, but the prophecy side has pruned `l` from the
offer in evaluation position. -/
def OfferFail (a : Network.Action) (P : Exp) : Prop :=
  ∃ q l ℰ brs, a = .offer q l ∧ P = Network.EvalCtx.fill ℰ (.offer q brs) ∧
    l ∉ brs.map Prod.fst

theorem OfferFail.frame {a : Network.Action} {P : Exp} (ℱ : Network.Frame)
    (h : OfferFail a P) : OfferFail a (ℱ.fill P) := by
  obtain ⟨q, l, ℰ, brs, rfl, rfl, hl⟩ := h
  exact ⟨q, l, ℰ ++ [ℱ], brs, rfl, (Network.EvalCtx.fill_snoc _ _ _).symm, hl⟩

/-- The offer in evaluation position (if any) has distinct labels. -/
def OfferNodup (P : Exp) : Prop :=
  (∀ ℰ q brs, P = Network.EvalCtx.fill ℰ (.offer q brs) → (brs.map Prod.fst).Nodup) ∧
  -- a recursive offer too: `fixUnfold` turns it into a plain one
  (∀ ℰ t q brs, P = Network.EvalCtx.fill ℰ (.fix t q brs) →
    (brs.map Prod.fst).Nodup)

theorem OfferNodup.frame_inv {P : Exp} (ℱ : Network.Frame)
    (h : OfferNodup (ℱ.fill P)) : OfferNodup P :=
  ⟨fun ℰ q brs hP => h.1 (ℰ ++ [ℱ]) q brs (by rw [Network.EvalCtx.fill_snoc, hP]),
   fun ℰ t q brs hP => h.2 (ℰ ++ [ℱ]) t q brs (by rw [Network.EvalCtx.fill_snoc, hP])⟩

-- ═══ Offer tracking ══════════════════════════════════════════════════════════

/-- One root rule keeps an offer in evaluation position, and only drops labels. -/
theorem ProphecyRed.offer_track {Γ : Network.TyCtx} {ē : EffSet} {P P' : Exp}
    (h : ProphecyRed 𝔽 𝔻 Θ Γ ē P P') :
    ∀ ℰ q brs, P = Network.EvalCtx.fill ℰ (.offer q brs) →
      ∃ ℰ' brs', P' = Network.EvalCtx.fill ℰ' (.offer q brs') ∧
        (brs'.map Prod.fst).Sublist (brs.map Prod.fst) := by
  intro ℰ q brs hP
  cases h with
  | compute R R' hRed => exact absurd hP (ProcRed.silent_ne_offer_fill hRed)
  | prune q' b b' hSub hNe =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp only [Network.EvalCtx.fill_nil, Exp.offer.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        exact ⟨[], b', rfl, hSub.map _⟩
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | fixUnfold t q' b =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | botVar _ _ => exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_offer_not_isVal
  | bottom P0 =>
      obtain ⟨rest, -, rfl⟩ := EvalCtx.fill_offer_appR hP.symm
      exact ⟨rest ++ [.appR (.lam .bot (.val .bot))], brs,
        by rw [Network.EvalCtx.fill_snoc]; rfl, List.Sublist.refl _⟩
  | handleRet Q hd hSide =>
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hP; simp at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' <;> simp only [Network.Frame.fill, Exp.handle.injEq, reduceCtorEq] at hP
        obtain ⟨hQ, rfl⟩ := hP
        exact ⟨rest ++ [.appR (.lam hd.retVarTy hd.retBody)], brs,
          by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, List.Sublist.refl _⟩
  | commute ℱ B R hSide =>
      have hBnv : ∀ w, B.fill R ≠ .val w := by cases B <;> simp [Network.DegenerateFrame.fill]
      obtain ⟨rest, rfl, hR⟩ := EvalCtx.fill_offer_frame hP.symm hBnv
      cases B with
      | select p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', ℱ', rfl⟩
          · simp [Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil] at hR
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases ℱ' <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | offer p l =>
          rcases Network.EvalCtx.eq_nil_or_snoc rest with rfl | ⟨rest', ℱ', rfl⟩
          · simp only [Network.DegenerateFrame.fill, Network.EvalCtx.fill_nil, Exp.offer.injEq] at hR
            obtain ⟨rfl, rfl⟩ := hR
            exact ⟨[], [(l, (Network.shiftFrame 0 0 ℱ).fill R)],
              by simp [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount, Network.EvalCtx.fill_nil],
              by simp⟩
          · rw [Network.EvalCtx.fill_snoc] at hR
            cases ℱ' <;> simp [Network.DegenerateFrame.fill, Network.Frame.fill] at hR
      | lamapp t Q =>
          simp only [Network.DegenerateFrame.fill] at hR
          obtain ⟨rest', rfl, rfl⟩ := EvalCtx.fill_offer_appR hR.symm
          refine ⟨rest' ++ [.appR (.lam t ((Network.shiftFrame 0 1 ℱ).fill R))], brs, ?_,
            List.Sublist.refl _⟩
          simp [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount, Network.EvalCtx.fill_snoc,
            Network.Frame.fill]

/-- A parallel step out of a value lands on a value. -/
theorem ParRed.val_to_val {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {u : Network.Val}
    {P' : Exp} (h : ParRed 𝔽 𝔻 Θ Γ τ ē (.val u) P') : ∃ u', P' = .val u' := by
  generalize hS : (Exp.val u) = S at h
  induction h generalizing u with
  | bot => exact ⟨_, rfl⟩
  | var => exact ⟨_, rfl⟩
  | const => exact ⟨_, rfl⟩
  | send => exact ⟨_, rfl⟩
  | recv => exact ⟨_, rfl⟩
  | abs => exact ⟨_, rfl⟩
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hS
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      exact ih rfl
  | _ => simp at hS

/-- The `offer` congruence keeps the label list exactly. -/
theorem labels_eq_of_pointwise {brs brs' : List (BrLabel × Exp)}
    (h : ∀ i : Nat, (brs[i]?).map Prod.fst = (brs'[i]?).map Prod.fst) :
    brs.map Prod.fst = brs'.map Prod.fst := by
  apply List.ext_getElem?
  intro i
  simpa [List.getElem?_map] using h i

/-- Offer tracking, at `⇛`: an offer in evaluation position stays in
evaluation position, and its labels only shrink (as a sublist, so distinctness
is kept). -/
theorem ParRed.offer_track {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    (h : ParRed 𝔽 𝔻 Θ Γ τ ē P P') :
    ∀ ℰ q brs, P = Network.EvalCtx.fill ℰ (.offer q brs) →
      ∃ ℰ' brs', P' = Network.EvalCtx.fill ℰ' (.offer q brs') ∧
        (brs'.map Prod.fst).Sublist (brs.map Prod.fst) := by
  induction h with
  | bot | var | const | send | recv | abs =>
      intro ℰ q brs hP
      exact absurd (by rw [← hP]; simp [IsVal]) EvalCtx.fill_offer_not_isVal
  | call =>
      intro ℰ q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | choose =>
      intro ℰ q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | fix =>
      intro ℰ q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | offer Γ' p b b' τ' ē' hp hNe hLbl _ _ =>
      intro ℰ q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp only [Network.EvalCtx.fill_nil, Exp.offer.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        exact ⟨[], b', rfl, (labels_eq_of_pointwise hLbl) ▸ List.Sublist.refl _⟩
      · rw [Network.EvalCtx.fill_snoc] at hP; cases ℱ' <;> simp [Network.Frame.fill] at hP
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      intro ℰ q brs hP
      obtain ⟨ℰ₁, brs₁, hA₁, hSub₁⟩ := ProphecyRed.offer_track hRed ℰ q brs hP
      obtain ⟨ℰ₂, brs₂, hA', hSub₂⟩ := ih ℰ₁ q brs₁ hA₁
      exact ⟨ℰ₂, brs₂, hA', hSub₂.trans hSub₁⟩
  | app Γ' P1 P1' P2 P2' _ _ ē' h1 h2 ih1 ih2
  | appBot Γ' P1 P1' P2 P2' ē' h1 h2 ih1 ih2 =>
      intro ℰ q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | appL Q =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ℰ', brs', h', hs⟩ := ih1 rest q brs rfl
            exact ⟨ℰ' ++ [.appL P2'], brs', by rw [Network.EvalCtx.fill_snoc, h']; rfl, hs⟩
        | appR u =>
            simp only [Network.Frame.fill, Exp.app.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨u', rfl⟩ := ParRed.val_to_val h1
            obtain ⟨ℰ', brs', h', hs⟩ := ih2 rest q brs rfl
            exact ⟨ℰ' ++ [.appR u'], brs', by rw [Network.EvalCtx.fill_snoc, h']; rfl, hs⟩
        | _ => simp [Network.Frame.fill] at hP
  | ite Γ' Pc Pc' P1 P1' P2 P2' t ē' hc h1 h2 ihc =>
      intro ℰ q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | ite A B =>
            simp only [Network.Frame.fill, Exp.ite.injEq] at hP
            obtain ⟨rfl, rfl, rfl⟩ := hP
            obtain ⟨ℰ', brs', h', hs⟩ := ihc rest q brs rfl
            exact ⟨ℰ' ++ [.ite P1' P2'], brs', by rw [Network.EvalCtx.fill_snoc, h']; rfl, hs⟩
        | _ => simp [Network.Frame.fill] at hP
  | handle Γ' Pb Pb' eff tx tk tr eb eb' rb rb' t ē' sig _ _ _ _ _ _ _ _ _ _ _ ihBody =>
      intro ℰ q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | handle hd =>
            simp only [Network.Frame.fill, Exp.handle.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ℰ', brs', h', hs⟩ := ihBody rest q brs rfl
            exact ⟨ℰ' ++ [.handle (.mk eff tx tk eb' tr rb')], brs',
              by rw [Network.EvalCtx.fill_snoc, h']; rfl, hs⟩
        | _ => simp [Network.Frame.fill] at hP
  | raise Γ' sig eff A A' _ _ _ _ _ _ _ ih =>
      intro ℰ q brs hP
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ with rfl | ⟨rest, ℱ', rfl⟩
      · simp [Network.EvalCtx.fill_nil] at hP
      · rw [Network.EvalCtx.fill_snoc] at hP
        cases ℱ' with
        | raise e =>
            simp only [Network.Frame.fill, Exp.raise.injEq] at hP
            obtain ⟨rfl, rfl⟩ := hP
            obtain ⟨ℰ', brs', h', hs⟩ := ih rest q brs rfl
            exact ⟨ℰ' ++ [.raise eff], brs', by rw [Network.EvalCtx.fill_snoc, h']; rfl, hs⟩
        | _ => simp [Network.Frame.fill] at hP

end Prophecy
end Choreff
