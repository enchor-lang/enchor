import Choreff.Projection.Substitution
import Choreff.Prophecy.Ctx

-- A machine-checked witness that `lem_proj_subst` ("projection commutes with
-- substitution") is false as stated, even for closed, well-typed terms.
--
--   T = Int@q →_{[r]}^{[]} Int@q       V = λ x:Int@q. x        U = λ y:Int@q. z
--
-- `V : T` (the participant annotation `[r]` is pure slack — effect-row
-- subsumption produces the same slack without any annotation), so
-- `let z:T = V in U` is well typed and `letVal`-reduces to `U[z := V]`.
-- At r:  ⟦V⟧ = ⊥ and ⟦U⟧ = λ⊥. #1, so ⟦U⟧[z := ⟦V⟧] = λ⊥. ⊥,
-- whereas ⟦U[z := V]⟧ = ⊥, because r ∉ pn(λ y:Int@q. V).

namespace Choreff.BotSlack

open Choreo (TypedC)

abbrev q : PName := "q"
abbrev r : PName := "r"
abbrev Iq : Choreo.Ty := .baseat "Int" q
abbrev T : Choreo.Ty := .arrow Iq [r] [] Iq
abbrev V : Choreo.Val := .lam Iq (.val (.var 0))
abbrev U : Choreo.Choreo := .val (.lam Iq (.val (.var 1)))

abbrev F : List Choreo.CEffSig := []
abbrev D : List Choreo.CProcDef := []
abbrev Θ : Choreo.PCtx := {q, r}

theorem hWFF : Choreo.WFEffSigs F := by simp [Choreo.WFEffSigs]
theorem hWFD : Choreo.WFProcDefs F D := by simp [Choreo.WFProcDefs]

-- ─── the terms are well typed, and the redex really steps ────────────────────

theorem typed_V : TypedC F D Θ [] (.val V) T [] := by
  refine .abs Θ [] Iq Iq [r] [] _ ?_ (by simp [Choreo.TyEffNodup]) (by
    simp [Choreo.pnTy, Choreo.pnEffRow]; decide)
  exact .var _ _ 0 Iq rfl (by simp [Choreo.pnTy, Choreo.pnEffRow])

theorem typed_U : TypedC F D Θ [T] U (.arrow Iq [] [] T) [] := by
  refine .abs Θ [T] Iq T [] [] _ ?_ (by simp [Choreo.TyEffNodup]) (by
    simp [Choreo.pnTy, Choreo.pnEffRow]; decide)
  exact .var _ _ 1 T rfl (by simp [Choreo.pnTy, Choreo.pnEffRow])

theorem typed_let : TypedC F D Θ [] (.letIn T (.val V) U) (.arrow Iq [] [] T) [] :=
  .letIn Θ [] T (.arrow Iq [] [] T) (.val V) U []
    (by simp [Choreo.pnTy, Choreo.pnEffRow]; decide) typed_V typed_U

theorem steps :
    Choreo.ChoreoRed F D [] (.letIn T (.val V) U)
      (.parts (Choreo.pnTy T ∪ Choreo.pnVal [] V)) (Choreo.substChoreo 0 V U) :=
  .letVal T V U

-- The `[r]` participant annotation on `T` is *not* what creates the slack:
-- effect-row subsumption does the same with no annotation at all, and that
-- cannot be legislated away — `TypedC.app` types a function at the ambient row,
-- so a pure λ used in an effectful context must have its arrow's row widened,
-- and `pnTy` counts the row.
abbrev Fr : Effect := ⟨"F", [r]⟩
abbrev T' : Choreo.Ty := .arrow Iq [] [Fr] Iq

theorem typed_V' : TypedC F D Θ [] (.val V) T' [] := by
  refine .sub Θ [] _ (.arrow Iq [] [] Iq) T' [] [] ?_ ?_
    ⟨by simp [Choreo.pnEffRow], by simp, by simp [Choreo.EffRowNodup]⟩
  · refine .abs Θ [] Iq Iq [] [] _ ?_ (by simp [Choreo.TyEffNodup])
      (by simp [Choreo.pnTy, Choreo.pnEffRow])
    exact .var _ _ 0 Iq rfl (by simp [Choreo.pnTy, Choreo.pnEffRow])
  · refine .arrow Iq Iq Iq Iq [] [] [] [Fr] (.baseat _ _ (by decide)) (.baseat _ _ (by decide))
      (by simp [Choreo.pnTy, Choreo.pnEffRow, Choreo.pnEff])
      (by simp [Choreo.pnTy, Choreo.pnEffRow, Choreo.pnEff])
      ⟨by simp [Choreo.pnEffRow, Choreo.pnEff], by simp,
        by simp [Choreo.EffRowNodup]⟩

-- …and r sits in pn(T') while being absent from pn(V), exactly as before.
theorem slack' : r ∈ Choreo.pnTy T' ∧ r ∉ Choreo.pnVal [] V := by
  constructor
  · simp [Choreo.pnTy, Choreo.pnEffRow, Choreo.pnEff]
  · simp [Choreo.pnVal, Choreo.pnTy, Choreo.pnChoreo]; decide

-- ─── the projections at r ────────────────────────────────────────────────────

theorem proj_V : ProjVal F D hWFF hWFD r [] V .bot := by
  refine .lam_bot [] Iq _ (.val .bot)
    (by simp [Choreo.pnTy, Choreo.pnChoreo, Choreo.pnVal]; decide) ?_
  exact .val _ _ _ (.var_bot _ 0 rfl (by simp [Choreo.pnTy]; decide))

theorem proj_U :
    ProjChoreo F D hWFF hWFD r ([] ++ T :: []) U (.val (.lam .bot (.val (.var 1)))) := by
  have hTy : projTy Iq r = Network.Ty.bot := by simp [projTy]; decide
  rw [← hTy]
  refine .val _ _ _ (.lam_in _ Iq _ _ ?_ ?_)
  · right; simp [Choreo.pnChoreo, Choreo.pnVal, Choreo.pnTy, Choreo.pnEffRow]
  · exact .val _ _ _ (.var_in _ 1 rfl (by simp [Choreo.pnTy, Choreo.pnEffRow]))

-- The substituted term is `λ y:Int@q. V`, which does not mention r at all.
theorem subst_eq : Choreo.substChoreo 0 V U = .val (.lam Iq (.val V)) := by
  simp [Choreo.substChoreo, Choreo.substVal, Choreo.shiftVal, Choreo.shiftChoreo]

theorem proj_U_subst :
    ProjChoreo F D hWFF hWFD r ([] ++ []) (Choreo.substChoreo 0 V U) (.val .bot) := by
  rw [subst_eq]
  refine .val _ _ _ (.lam_bot _ Iq _ (.val .bot) ?_ ?_)
  · simp [Choreo.pnTy, Choreo.pnChoreo, Choreo.pnVal]; decide
  · exact .val _ _ _ (.lam_bot _ Iq _ (.val .bot)
      (by simp [Choreo.pnTy, Choreo.pnChoreo, Choreo.pnVal]; decide)
      (.val _ _ _ (.var_bot _ 0 rfl (by simp [Choreo.pnTy]; decide))))

-- ─── hence `lem_proj_subst`'s conclusion fails here ──────────────────────────

theorem lem_proj_subst_counterexample :
    ¬ ProjChoreo F D hWFF hWFD r ([] ++ []) (Choreo.substChoreo 0 V U)
        (Network.substProc 0 .bot (.val (.lam .bot (.val (.var 1))))) := by
  intro h
  have := ProjChoreo.inj_eq h proj_U_subst
  simp [Network.substProc, Network.substVal] at this

-- ─── the repaired existence lemma agrees with the hand-built projection ─────

theorem general_lemma_applies :
    ∃ Q, ProjChoreo F D hWFF hWFD r ([] ++ []) (Choreo.substChoreo 0 V U) Q ∧
      SameOffer (.val (.lam .bot (.val (.var 1)))) Q :=
  proj_choreo_subst_total F D hWFF hWFD Θ [] T V r typed_V _ proj_V [] U _ proj_U

-- …and the projection it produces is the collapsed `⊥`, not the substituted
-- `λ⊥. ⊥`, which is exactly the gap `botLam` has to close.
theorem general_lemma_gives_bot :
    (general_lemma_applies.choose) = .val .bot := by
  have h := general_lemma_applies.choose_spec.1
  exact ProjChoreo.inj_eq h proj_U_subst

-- ─── what `ProphecyRed.botLam` repairs ───────────────────────────────────────
--
-- The two sides are ⇝-normal without `botLam`: `⊥` is a value that no rule
-- touches, and `λ x:⊥. ⊥` is matched by no left-hand side (`compute` needs a
-- `ProcRed` and values do not step, `prune` an `offer`, `commute` a frame fill,
-- `bottom` an application).  With it, the gap above closes in one step.

namespace Repair

variable (FS : List Network.EffSig) (DN : List Network.ProcDef) (Θn : Network.PCtx)

-- `⊥` also inhabits `⊥ →^[] ⊥` (this is `bot_unfold`), which is what types the
-- intermediate term of a nested collapse at the chain's fixed type.
theorem bot_typed_arrow :
    Network.TypedN FS DN Θn Γn (.val .bot) (.arrow .bot [] .bot) [] :=
  .sub Θn Γn _ .bot _ [] [] (.bot Θn Γn) .bot_unfold
    ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩

theorem bot_typed_lam :
    Network.TypedN FS DN Θn Γn (.val (.lam .bot (.val .bot))) (.arrow .bot [] .bot) [] :=
  .abs Θn Γn .bot .bot [] _ (.bot Θn _) (by simp [Network.pnTy, Network.pnEffRow])

-- ⟦U⟧_r [z := ⟦V⟧_r]  ⇝  ⟦U[z := V]⟧_r
theorem closes_the_gap :
    Prophecy.ProphecyProcRedStar FS DN Θn [] (.arrow .bot [] .bot) []
      (Network.substProc 0 .bot (.val (.lam .bot (.val (.var 1)))))
      (.val .bot) := by
  show Prophecy.ProphecyProcRedStar _ _ _ _ _ _ (.val (.lam .bot (.val .bot))) _
  exact .single (.step _ _ .hole (.arrow .bot [] .bot) [] (.hole _ _ _)
    (by simpa [Prophecy.DegenerateCtx.tyCtx] using bot_typed_lam FS DN Θn (Γn := []))
    (by simpa [Prophecy.DegenerateCtx.tyCtx] using Prophecy.ProphecyRed.botLam))

-- Nested collapses need no further rule: `DegenerateCtx.lam` is already a
-- congruence for the prophecy relation, so `λ⊥. λ⊥. ⊥ ⇝ λ⊥. ⊥ ⇝ ⊥`.
theorem nested :
    Prophecy.ProphecyProcRedStar FS DN Θn []
      (.arrow .bot [] (.arrow .bot [] .bot)) []
      (.val (.lam .bot (.val (.lam .bot (.val .bot)))))
      (.val .bot) := by
  refine .trans _ (.val (.lam .bot (.val .bot))) _ ?_ (.single ?_)
  · -- one step under the outer λ
    exact .step (.val (.lam .bot (.val .bot))) (.val .bot) (.lam .bot .hole)
      (.arrow .bot [] .bot) []
      (.lam [] .bot (.arrow .bot [] .bot) [] .hole _ _ (.hole _ _ _)
        (by simp [Network.pnTy, Network.pnEffRow]))
      (by simpa [Prophecy.DegenerateCtx.tyCtx] using bot_typed_lam FS DN Θn (Γn := [.bot]))
      (by simpa [Prophecy.DegenerateCtx.tyCtx] using Prophecy.ProphecyRed.botLam)
  · -- …then at the top
    exact .step _ _ .hole (.arrow .bot [] (.arrow .bot [] .bot)) [] (.hole _ _ _)
      (by
        simpa [Prophecy.DegenerateCtx.tyCtx] using
          (Network.TypedN.abs Θn [] .bot (.arrow .bot [] .bot) [] _
            (bot_typed_arrow FS DN Θn (Γn := [.bot]))
            (by simp [Network.pnTy, Network.pnEffRow])))
      (by
        simpa [Prophecy.DegenerateCtx.tyCtx] using
          (Prophecy.ProphecyRed.botLam (FSig := FS) (D := DN) (Θ := Θn) (Γ := []) (ē := [])))

end Repair

end Choreff.BotSlack
