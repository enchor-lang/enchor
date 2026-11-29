import Choreff.Prophecy.Completeness.Postpone

/-!
# Prophecy completeness, for any network

`proc_completeness` (one process) and `net_completeness` (a network related pointwise to
any typed-result target).  The paper's form, for `𝒩 ⇝* ⟦M⟧`, is `Prophecy.completeness`
(`Prophecy/Completeness.lean`).
-/

namespace Choreff
open Network (Exp Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : Network.PCtx}

/-- **Lemma 13.**  Push an internal chain past one real step, one internal step at a time
(splitting off the step nearest the real one).  Each postponement leaves a
single parallel step AFTER the real step, where it never needs pushing again —
that is why this induction terminates where the naive one does not. -/
theorem ParIntStar.push (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {S P₁ : Exp}
    (h : ParIntStar 𝔽 𝔻 Θ [] τ ē S P₁) :
    ∀ {a : Network.Action} {P₂ : Exp}, Network.ProcStep 𝔽 𝔻 P₁ a P₂ →
      TypedN 𝔽 𝔻 Θ [] P₂ τ ē →
      ∃ P₃, Network.ProcStep 𝔽 𝔻 S a P₃ ∧ ParStar 𝔽 𝔻 Θ [] τ ē P₃ P₂ := by
  induction h with
  | refl =>
      intro a P₂ hStep hP₂
      exact ⟨P₂, hStep, .refl⟩
  | @tail X P₁ _ hInt ih =>
      intro a P₂ hStep hP₂
      -- postpone the last internal step
      have hYP₂ : ∃ Y, Network.ProcStep 𝔽 𝔻 X a Y ∧ ParRed 𝔽 𝔻 Θ [] τ ē Y P₂ := by
        by_cases ha : a = .ε
        · subst ha; exact hInt.postpone hWFF hWFD hStep
        · exact hInt.postpone_label hWFF hWFD ha hStep hP₂
      obtain ⟨Y, hXY, hParY⟩ := hYP₂
      obtain ⟨P₃, hS₃, hPar₃⟩ := ih hXY (hParY.typed_left)
      exact ⟨P₃, hS₃, hPar₃.tail hParY⟩

/-- **Theorem 9 (Single-process completeness).**  If `P ⇝* P₁` and `P₁` takes a real step `a` to a `P₂` typed
at the chain's type, then `P` takes silent steps and then `a`, reaching a
process that `⇝*`-reduces to `P₂`.

The typing premise on `P₂` is needed: after a `recv` step it does not follow
from `P₁`'s typing, since `recv p : ⊥ → τ` for any τ. -/
theorem proc_completeness (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P P₁ P₂ : Exp} {a : Network.Action}
    (hChain : ProphecyProcRedStar 𝔽 𝔻 Θ [] τ ē P P₁)
    (hStep : Network.ProcStep 𝔽 𝔻 P₁ a P₂)
    (hP₂ : TypedN 𝔽 𝔻 Θ [] P₂ τ ē) :
    ∃ S P₃, Network.ProcEpsStar 𝔽 𝔻 P S ∧ Network.ProcStep 𝔽 𝔻 S a P₃ ∧
      ProphecyProcRedStar 𝔽 𝔻 Θ [] τ ē P₃ P₂ := by
  obtain ⟨S, hPS, hIntStar⟩ := (ParStar.ofProphecyStar hWFF hWFD hChain).bifurcate hWFF hWFD
  obtain ⟨P₃, hS₃, hPar₃⟩ := hIntStar.push hWFF hWFD hStep hP₂
  exact ⟨S, P₃, hPS, hS₃, hPar₃.toStar hWFF hWFD⟩

-- ═══ Completeness, network level ════════════════════════════════════════════
--
-- Networks are related pointwise, at a fixed per-process process context `Θn`
-- and type assignment `T` (for projected networks: `Θ \ {p}` and the projections
-- of the choreography's type, which choreography preservation keeps fixed).
-- Pointwise is the natural form here: prophecy steps on different processes
-- commute trivially, and each real network step touches at most two processes.

def NetProphecyStar (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef)
    (Θn : PName → Network.PCtx)
    (T : PName → Ty × EffSet) (𝒩 𝒩' : Network.Network) : Prop :=
  ∀ p, ProphecyProcRedStar 𝔽 𝔻 (Θn p) [] (T p).1 (T p).2 (𝒩 p) (𝒩' p)


/-- A process's silent steps are network steps, touching only that process. -/
theorem silentStar_net {𝒩 : Network.Network} {p : PName} {S : Exp}
    (hStar : Network.ProcEpsStar 𝔽 𝔻 (𝒩 p) S) :
    ∃ 𝒩', Network.NetTauStar 𝔽 𝔻 𝒩 𝒩' ∧ 𝒩' p = S ∧ ∀ q, q ≠ p → 𝒩' q = 𝒩 q := by
  generalize hP : 𝒩 p = P at hStar
  induction hStar using Relation.ReflTransGen.head_induction_on generalizing 𝒩 with
  | refl => exact ⟨𝒩, .refl, hP, fun _ _ => rfl⟩
  | head hstep _ ih =>
      cases hstep with
      | step R R' ℰ a hRed =>
          obtain ⟨𝒩', hStar', hN'p, hN'q⟩ :=
            ih (𝒩 := Function.update 𝒩 p (ℰ.fill R')) (by simp)
          refine ⟨𝒩', .head (.tau p ℰ R R' 𝒩 hP hRed) hStar', hN'p, ?_⟩
          intro q hq
          rw [hN'q q hq, Function.update_of_ne hq]

/-- Two evaluation contexts cannot expose two different "leaf" redexes of the
same term (leaves: nothing but values at an evaluation position inside).  Used
to rule out a process communicating with itself. -/
theorem EvalCtx.leaf_unique {ℰ₂ : Network.EvalCtx} {X1 X2 : Exp}
    (hX1 : ∀ (ℱ : Network.Frame) (Z : Exp), X1 = ℱ.fill Z → IsVal Z)
    (hX2 : ∀ (ℱ : Network.Frame) (Z : Exp), X2 = ℱ.fill Z → IsVal Z)
    (hNV1 : ¬ IsVal X1) (hNV2 : ¬ IsVal X2) :
    ∀ (ℰ₁ : Network.EvalCtx), ℰ₁.fill X1 = ℰ₂.fill X2 → X1 = X2 := by
  intro ℰ₁
  induction ℰ₁ using List.reverseRecOn generalizing ℰ₂ with
  | nil =>
      intro h
      rw [Network.EvalCtx.fill_nil] at h
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ₂ with rfl | ⟨rest, ℱ, rfl⟩
      · simpa using h
      · rw [Network.EvalCtx.fill_snoc] at h
        exact absurd (hX1 ℱ _ h) (EvalCtx.fill_not_isVal hNV2)
  | append_singleton rest1 ℱ₁ ih =>
      intro h
      rw [Network.EvalCtx.fill_snoc] at h
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ₂ with rfl | ⟨rest2, ℱ₂, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at h
        exact absurd (hX2 ℱ₁ _ h.symm) (EvalCtx.fill_not_isVal hNV1)
      · rw [Network.EvalCtx.fill_snoc] at h
        have hn1 : ∀ w, Network.EvalCtx.fill rest1 X1 ≠ Exp.val w := fun w hw =>
          EvalCtx.fill_not_isVal (ℰ := rest1) hNV1 (by rw [hw]; simp [IsVal])
        have hn2 : ∀ w, Network.EvalCtx.fill rest2 X2 ≠ Exp.val w := fun w hw =>
          EvalCtx.fill_not_isVal (ℰ := rest2) hNV2 (by rw [hw]; simp [IsVal])
        obtain ⟨-, hInner⟩ := Network.Frame.fill_inj_of_ne_val hn1 hn2 h
        exact ih hInner

/-- The sources of labelled notions of reduction are leaves. -/
theorem ProcRed.labelled_leaf {X X' : Exp} {a : Network.Action} (ha : a ≠ .ε)
    (h : Network.ProcRed 𝔽 𝔻 X a X') :
    (∀ (ℱ : Network.Frame) (Z : Exp), X = ℱ.fill Z → IsVal Z) ∧ ¬ IsVal X := by
  refine ⟨?_, ProcRed.not_isVal h⟩
  intro ℱ Z hf
  cases h <;> first
    | exact absurd rfl ha
    | (cases ℱ <;> simp [Network.Frame.fill] at hf <;>
        first | (rw [← hf.1]; simp [IsVal]) | (rw [← hf.2]; simp [IsVal]))

/-- **Prophecy completeness, for any network.**  If `𝒩 ⇝* 𝒩₁` (pointwise at `T`) and
`𝒩₁ →μ Ñ` with `Ñ` typed at `T`, then `𝒩 →τ* →μ 𝒩' ⇝* Ñ`.  `Prophecy.completeness` is the
paper's form, for `𝒩₁ = ⟦M⟧`, with the typing premise discharged. -/
theorem net_completeness (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Θn : PName → Network.PCtx}
    {T : PName → Ty × EffSet} {𝒩 𝒩₁ Ñ : Network.Network} {μ : Observable}
    (hRel : NetProphecyStar 𝔽 𝔻 Θn T 𝒩 𝒩₁)
    (hStep : Network.NetStep 𝔽 𝔻 𝒩₁ μ Ñ)
    (hTy : ∀ p, TypedN 𝔽 𝔻 (Θn p) [] (Ñ p) (T p).1 (T p).2) :
    ∃ 𝒩₂ 𝒩', Network.NetTauStar 𝔽 𝔻 𝒩 𝒩₂ ∧ Network.NetStep 𝔽 𝔻 𝒩₂ μ 𝒩' ∧
      NetProphecyStar 𝔽 𝔻 Θn T 𝒩' Ñ := by
  cases hStep with
  | tau p ℰ P P' _ hLk hRed =>
      have hChain := hRel p
      rw [hLk] at hChain
      obtain ⟨S, P₃, hPS, hS₃, hP₃⟩ := proc_completeness hWFF hWFD hChain
        (.step P P' ℰ .ε hRed) (by simpa using hTy p)
      obtain ⟨𝒩₂, hN₂, hN₂p, hN₂q⟩ := silentStar_net hPS
      cases hS₃ with
      | step R R' ℰ' _ hRed' =>
          refine ⟨𝒩₂, _, hN₂, .tau p ℰ' R R' 𝒩₂ hN₂p hRed', ?_⟩
          intro q
          by_cases hq : q = p
          · subst hq; simpa using hP₃
          · rw [Function.update_of_ne hq, hN₂q q hq, Function.update_of_ne hq]
            exact hRel q
  | com p q ℰ₁ ℰ₂ P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      by_cases hpq : p = q
      · -- a process cannot expose both a `send` and a `recv` redex
        subst hpq
        have heq : ℰ₁.fill P1 = ℰ₂.fill P2 := by rw [← h1, ← h2]
        obtain ⟨hL1, hNV1⟩ := ProcRed.labelled_leaf (by simp) hRed1
        obtain ⟨hL2, hNV2⟩ := ProcRed.labelled_leaf (by simp) hRed2
        have hP := EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ℰ₁ heq
        subst hP
        cases hRed1; cases hRed2
      · have hChainP := hRel p
        have hChainQ := hRel q
        rw [h1] at hChainP; rw [h2] at hChainQ
        obtain ⟨Sp, P3p, hPSp, hSp3, hP3p⟩ := proc_completeness hWFF hWFD hChainP
          (.step P1 P1' ℰ₁ _ hRed1)
          (by simpa [Function.update_of_ne hpq] using hTy p)
        obtain ⟨Sq, P3q, hPSq, hSq3, hP3q⟩ := proc_completeness hWFF hWFD hChainQ
          (.step P2 P2' ℰ₂ _ hRed2) (by simpa using hTy q)
        obtain ⟨𝒩a, hNa, hNap, hNaq⟩ := silentStar_net hPSp
        obtain ⟨𝒩₂, hNb, hNbq, hNbo⟩ :=
          silentStar_net (𝒩 := 𝒩a) (p := q) (S := Sq) (by rw [hNaq q (Ne.symm hpq)]; exact hPSq)
        have hNbp : 𝒩₂ p = Sp := by rw [hNbo p hpq]; exact hNap
        cases hSp3 with
        | step R1 R1' c1 _ hR1 =>
        cases hSq3 with
        | step R2 R2' c2 _ hR2 =>
          refine ⟨𝒩₂, _, hNa.trans hNb,
            .com p q c1 c2 R1 R1' R2 R2' 𝒩₂ c hNbp hNbq hR1 hR2, ?_⟩
          intro r
          by_cases hrq : r = q
          · subst hrq; simpa using hP3q
          · rw [Function.update_of_ne hrq, Function.update_of_ne hrq]
            by_cases hrp : r = p
            · subst hrp; simpa using hP3p
            · rw [Function.update_of_ne hrp, Function.update_of_ne hrp, hNbo r hrq, hNaq r hrp]
              exact hRel r
  | select p q ℰ₁ ℰ₂ P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      by_cases hpq : p = q
      · subst hpq
        have heq : ℰ₁.fill P1 = ℰ₂.fill P2 := by rw [← h1, ← h2]
        obtain ⟨hL1, hNV1⟩ := ProcRed.labelled_leaf (by simp) hRed1
        obtain ⟨hL2, hNV2⟩ := ProcRed.labelled_leaf (by simp) hRed2
        have hP := EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ℰ₁ heq
        subst hP
        cases hRed1; cases hRed2
      · have hChainP := hRel p
        have hChainQ := hRel q
        rw [h1] at hChainP; rw [h2] at hChainQ
        obtain ⟨Sp, P3p, hPSp, hSp3, hP3p⟩ := proc_completeness hWFF hWFD hChainP
          (.step P1 P1' ℰ₁ _ hRed1)
          (by simpa [Function.update_of_ne hpq] using hTy p)
        obtain ⟨Sq, P3q, hPSq, hSq3, hP3q⟩ := proc_completeness hWFF hWFD hChainQ
          (.step P2 P2' ℰ₂ _ hRed2) (by simpa using hTy q)
        obtain ⟨𝒩a, hNa, hNap, hNaq⟩ := silentStar_net hPSp
        obtain ⟨𝒩₂, hNb, hNbq, hNbo⟩ :=
          silentStar_net (𝒩 := 𝒩a) (p := q) (S := Sq) (by rw [hNaq q (Ne.symm hpq)]; exact hPSq)
        have hNbp : 𝒩₂ p = Sp := by rw [hNbo p hpq]; exact hNap
        cases hSp3 with
        | step R1 R1' c1 _ hR1 =>
        cases hSq3 with
        | step R2 R2' c2 _ hR2 =>
          refine ⟨𝒩₂, _, hNa.trans hNb,
            .select p q c1 c2 R1 R1' R2 R2' 𝒩₂ l hNbp hNbq hR1 hR2, ?_⟩
          intro r
          by_cases hrq : r = q
          · subst hrq; simpa using hP3q
          · rw [Function.update_of_ne hrq, Function.update_of_ne hrq]
            by_cases hrp : r = p
            · subst hrp; simpa using hP3p
            · rw [Function.update_of_ne hrp, Function.update_of_ne hrp, hNbo r hrq, hNaq r hrp]
              exact hRel r

-- ─── Discharging the typing premise downstream ──────────────────────────────
--
-- In the bisimulation proof the premise on `Ñ` comes from projection
-- completeness, `Ñ ⇝* ⟦M₂⟧` with `⟦M₂⟧` typed: a non-empty typed chain starts
-- from a typed term (its first step records the source's typing), and an empty
-- one is an equality.

theorem ProphecyProcRedStar.source_typed (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    (h : ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ ē P P') (hP' : TypedN 𝔽 𝔻 Θ Γ P' τ ē) :
    TypedN 𝔽 𝔻 Θ Γ P τ ē := by
  rcases h.cases_head with rfl | ⟨_, hStep, _⟩
  · exact hP'
  · cases hStep with
    | step R R' O τ₁ ē₁ hCtx hR _ => exact Network.TypedContext.fill_typed hWFF hWFD hCtx R hR

end Prophecy

end Choreff
