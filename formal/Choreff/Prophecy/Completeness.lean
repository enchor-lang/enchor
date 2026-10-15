import Choreff.Prophecy.Completeness.Postpone

/-!
# Prophecy completeness

`proc_completeness` and `completeness` (`thm:prophecy-completeness`).
-/

namespace Choreff
open Network (Proc Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

/-- Push an internal chain past one real step, one internal step at a time
(splitting off the step nearest the real one).  Each postponement leaves a
single parallel step AFTER the real step, where it never needs pushing again —
that is why this induction terminates where the naive one does not. -/
theorem ParIntStar.push (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {S P₁ : Proc}
    (h : ParIntStar FSig D Θ [] τ ē S P₁) :
    ∀ {μ : Network.PLabel} {P₂ : Proc}, Network.ProcStep FSig D P₁ μ P₂ →
      TypedN FSig D Θ [] P₂ τ ē →
      ∃ P₃, Network.ProcStep FSig D S μ P₃ ∧ ParStar FSig D Θ [] τ ē P₃ P₂ := by
  induction h with
  | refl =>
      intro μ P₂ hStep hP₂
      exact ⟨P₂, hStep, .refl⟩
  | @tail X P₁ _ hInt ih =>
      intro μ P₂ hStep hP₂
      -- postpone the last internal step
      have hYP₂ : ∃ Y, Network.ProcStep FSig D X μ Y ∧ ParRed FSig D Θ [] τ ē Y P₂ := by
        by_cases hμ : μ = .silent
        · subst hμ; exact hInt.postpone hWFF hWFD hStep
        · exact hInt.postpone_label hWFF hWFD hμ hStep hP₂
      obtain ⟨Y, hXY, hParY⟩ := hYP₂
      obtain ⟨P₃, hS₃, hPar₃⟩ := ih hXY (hParY.typed_left)
      exact ⟨P₃, hS₃, hPar₃.tail hParY⟩

/-- **Completeness, single process** (`lem:completeness-step`, generalised to a
whole `⇝*` chain).  If `P ⇝* P₁` and `P₁` takes a real step `μ` to a `P₂` typed
at the chain's type, then `P` takes silent steps and then `μ`, reaching a
process that `⇝*`-reduces to `P₂`.

The typing premise on `P₂` is Gap 1: after a `recv` step it does not follow
from `P₁`'s typing, since `recv p : ⊥ → τ` for any τ. -/
theorem proc_completeness (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P P₁ P₂ : Proc} {μ : Network.PLabel}
    (hChain : ProphecyProcRedStar FSig D Θ [] τ ē P P₁)
    (hStep : Network.ProcStep FSig D P₁ μ P₂)
    (hP₂ : TypedN FSig D Θ [] P₂ τ ē) :
    ∃ S P₃, SilentStar FSig D P S ∧ Network.ProcStep FSig D S μ P₃ ∧
      ProphecyProcRedStar FSig D Θ [] τ ē P₃ P₂ := by
  obtain ⟨S, hPS, hIntStar⟩ := (ParStar.ofProphecyStar hWFF hWFD hChain).bifurcate hWFF hWFD
  obtain ⟨P₃, hS₃, hPar₃⟩ := hIntStar.push hWFF hWFD hStep hP₂
  exact ⟨S, P₃, hPS, hS₃, hPar₃.toStar hWFF hWFD⟩

-- ═══ Completeness, network level (thm:prophecy-completeness) ════════════════
--
-- Networks are related pointwise, at a fixed per-process process context `Θn`
-- and type assignment `T` (for projected networks: `Θ \ {p}` and the projections
-- of the choreography's type, which choreography preservation keeps fixed).
-- Pointwise is the natural form here: prophecy steps on different processes
-- commute trivially, and each real network step touches at most two processes.

def NetProphecyStar (FSig : List Network.EffSig) (D : List Network.ProcDef)
    (Θn : PName → Network.PCtx)
    (T : PName → Ty × List Effect) (N N' : Network.Network) : Prop :=
  ∀ p, (N.lookup p = none ∧ N'.lookup p = none) ∨
    ∃ P P', N.lookup p = some P ∧ N'.lookup p = some P' ∧
      ProphecyProcRedStar FSig D (Θn p) [] (T p).1 (T p).2 P P'

theorem NetProphecyStar.source {Θn : PName → Network.PCtx}
    {T : PName → Ty × List Effect} {N N₁ : Network.Network}
    (h : NetProphecyStar FSig D Θn T N N₁) {p : PName} {X : Proc}
    (hX : N₁.lookup p = some X) :
    ∃ P, N.lookup p = some P ∧ ProphecyProcRedStar FSig D (Θn p) [] (T p).1 (T p).2 P X := by
  rcases h p with ⟨-, hn⟩ | ⟨P, P', hP, hP', hc⟩
  · rw [hX] at hn; cases hn
  · rw [hX] at hP'; cases hP'; exact ⟨P, hP, hc⟩

theorem NetStepSilent_Star.trans {N₁ N₂ N₃ : Network.Network}
    (h1 : Network.NetStepSilentStar FSig D N₁ N₂) (h2 : Network.NetStepSilentStar FSig D N₂ N₃) :
    Network.NetStepSilentStar FSig D N₁ N₃ := by
  induction h1 with
  | refl => exact h2
  | step A B C hAB _ ih => exact .step A B N₃ hAB (ih h2)

/-- A process's silent steps are network steps, touching only that process. -/
theorem silentStar_net {N : Network.Network} {p : PName} {P S : Proc}
    (hStar : SilentStar FSig D P S) (hLk : N.lookup p = some P) :
    ∃ N', Network.NetStepSilentStar FSig D N N' ∧ N'.lookup p = some S ∧
      ∀ q, q ≠ p → N'.lookup q = N.lookup q := by
  induction hStar using Relation.ReflTransGen.head_induction_on generalizing N with
  | refl => exact ⟨N, .refl N, hLk, fun _ _ => rfl⟩
  | head hstep _ ih =>
      cases hstep with
      | step R R' ctx l hRed =>
          obtain ⟨N', hStar', hN'p, hN'q⟩ :=
            ih (N := N.insert p (ctx.fill R')) (Finmap.lookup_insert _)
          refine ⟨N', .step _ _ _ (.tau p ctx R R' N hLk hRed) hStar', hN'p, ?_⟩
          intro q hq
          rw [hN'q q hq, Finmap.lookup_insert_of_ne _ hq]

/-- Two evaluation contexts cannot expose two different "leaf" redexes of the
same term (leaves: nothing but values at an evaluation position inside).  Used
to rule out a process communicating with itself. -/
theorem EvalCtx.leaf_unique {ctx2 : Network.EvalCtx} {X1 X2 : Proc}
    (hX1 : ∀ (f : Network.Frame) (Z : Proc), X1 = f.fill Z → IsVal Z)
    (hX2 : ∀ (f : Network.Frame) (Z : Proc), X2 = f.fill Z → IsVal Z)
    (hNV1 : ¬ IsVal X1) (hNV2 : ¬ IsVal X2) :
    ∀ (ctx1 : Network.EvalCtx), ctx1.fill X1 = ctx2.fill X2 → X1 = X2 := by
  intro ctx1
  induction ctx1 using List.reverseRecOn generalizing ctx2 with
  | nil =>
      intro h
      rw [Network.EvalCtx.fill_nil] at h
      rcases Network.EvalCtx.eq_nil_or_snoc ctx2 with rfl | ⟨rest, f, rfl⟩
      · simpa using h
      · rw [Network.EvalCtx.fill_snoc] at h
        exact absurd (hX1 f _ h) (EvalCtx.fill_not_isVal hNV2)
  | append_singleton rest1 f1 ih =>
      intro h
      rw [Network.EvalCtx.fill_snoc] at h
      rcases Network.EvalCtx.eq_nil_or_snoc ctx2 with rfl | ⟨rest2, f2, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at h
        exact absurd (hX2 f1 _ h.symm) (EvalCtx.fill_not_isVal hNV1)
      · rw [Network.EvalCtx.fill_snoc] at h
        have hn1 : ∀ w, Network.EvalCtx.fill rest1 X1 ≠ Proc.val w := fun w hw =>
          EvalCtx.fill_not_isVal (ctx := rest1) hNV1 (by rw [hw]; simp [IsVal])
        have hn2 : ∀ w, Network.EvalCtx.fill rest2 X2 ≠ Proc.val w := fun w hw =>
          EvalCtx.fill_not_isVal (ctx := rest2) hNV2 (by rw [hw]; simp [IsVal])
        obtain ⟨-, hInner⟩ := Network.Frame.fill_inj_of_ne_val hn1 hn2 h
        exact ih hInner

/-- The sources of labelled notions of reduction are leaves. -/
theorem ProcRed.labelled_leaf {X X' : Proc} {μ : Network.PLabel} (hμ : μ ≠ .silent)
    (h : Network.ProcRed FSig D X μ X') :
    (∀ (f : Network.Frame) (Z : Proc), X = f.fill Z → IsVal Z) ∧ ¬ IsVal X := by
  refine ⟨?_, ProcRed.not_isVal h⟩
  intro f Z hf
  cases h <;> first
    | exact absurd rfl hμ
    | (cases f <;> simp [Network.Frame.fill] at hf <;>
        first | (rw [← hf.1]; simp [IsVal]) | (rw [← hf.2]; simp [IsVal]))

theorem completeness (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Θn : PName → Network.PCtx}
    {T : PName → Ty × List Effect} {N N₁ Ñ : Network.Network} {lbl : Network.NLabel}
    (hRel : NetProphecyStar FSig D Θn T N N₁)
    (hStep : Network.NetStep FSig D N₁ lbl Ñ)
    (hTy : ∀ p P, Ñ.lookup p = some P → TypedN FSig D (Θn p) [] P (T p).1 (T p).2) :
    ∃ N₂ N', Network.NetStepSilentStar FSig D N N₂ ∧ Network.NetStep FSig D N₂ lbl N' ∧
      NetProphecyStar FSig D Θn T N' Ñ := by
  cases hStep with
  | tau p ctx P P' _ hLk hRed =>
      obtain ⟨Pn, hPn, hChain⟩ := hRel.source hLk
      obtain ⟨S, P₃, hPS, hS₃, hP₃⟩ := proc_completeness hWFF hWFD hChain
        (.step P P' ctx .silent hRed) (hTy p _ (Finmap.lookup_insert _))
      obtain ⟨N₂, hN₂, hN₂p, hN₂q⟩ := silentStar_net hPS hPn
      cases hS₃ with
      | step R R' ctx' _ hRed' =>
          refine ⟨N₂, _, hN₂, .tau p ctx' R R' N₂ hN₂p hRed', ?_⟩
          intro q
          by_cases hq : q = p
          · subst hq
            exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hP₃⟩
          · rw [Finmap.lookup_insert_of_ne _ hq, hN₂q q hq, Finmap.lookup_insert_of_ne _ hq]
            exact hRel q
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
      · obtain ⟨Pp, hPp, hChainP⟩ := hRel.source h1
        obtain ⟨Pq, hPq, hChainQ⟩ := hRel.source h2
        obtain ⟨Sp, P3p, hPSp, hSp3, hP3p⟩ := proc_completeness hWFF hWFD hChainP
          (.step P1 P1' ctx1 _ hRed1)
          (hTy p _ (by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]))
        obtain ⟨Sq, P3q, hPSq, hSq3, hP3q⟩ := proc_completeness hWFF hWFD hChainQ
          (.step P2 P2' ctx2 _ hRed2) (hTy q _ (Finmap.lookup_insert _))
        obtain ⟨Na, hNa, hNap, hNaq⟩ := silentStar_net hPSp hPp
        obtain ⟨N₂, hNb, hNbq, hNbo⟩ :=
          silentStar_net hPSq (by rw [hNaq q (Ne.symm hpq)]; exact hPq)
        have hNbp : N₂.lookup p = some Sp := by rw [hNbo p hpq]; exact hNap
        cases hSp3 with
        | step R1 R1' c1 _ hR1 =>
        cases hSq3 with
        | step R2 R2' c2 _ hR2 =>
          refine ⟨N₂, _, NetStepSilent_Star.trans hNa hNb,
            .com p q c1 c2 R1 R1' R2 R2' N₂ c hNbp hNbq hR1 hR2, ?_⟩
          intro r
          by_cases hrq : r = q
          · subst hrq
            exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hP3q⟩
          · rw [Finmap.lookup_insert_of_ne _ hrq, Finmap.lookup_insert_of_ne _ hrq]
            by_cases hrp : r = p
            · subst hrp
              exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hP3p⟩
            · rw [Finmap.lookup_insert_of_ne _ hrp, Finmap.lookup_insert_of_ne _ hrp,
                hNbo r hrq, hNaq r hrp]
              exact hRel r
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
      · obtain ⟨Pp, hPp, hChainP⟩ := hRel.source h1
        obtain ⟨Pq, hPq, hChainQ⟩ := hRel.source h2
        obtain ⟨Sp, P3p, hPSp, hSp3, hP3p⟩ := proc_completeness hWFF hWFD hChainP
          (.step P1 P1' ctx1 _ hRed1)
          (hTy p _ (by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]))
        obtain ⟨Sq, P3q, hPSq, hSq3, hP3q⟩ := proc_completeness hWFF hWFD hChainQ
          (.step P2 P2' ctx2 _ hRed2) (hTy q _ (Finmap.lookup_insert _))
        obtain ⟨Na, hNa, hNap, hNaq⟩ := silentStar_net hPSp hPp
        obtain ⟨N₂, hNb, hNbq, hNbo⟩ :=
          silentStar_net hPSq (by rw [hNaq q (Ne.symm hpq)]; exact hPq)
        have hNbp : N₂.lookup p = some Sp := by rw [hNbo p hpq]; exact hNap
        cases hSp3 with
        | step R1 R1' c1 _ hR1 =>
        cases hSq3 with
        | step R2 R2' c2 _ hR2 =>
          refine ⟨N₂, _, NetStepSilent_Star.trans hNa hNb,
            .select p q c1 c2 R1 R1' R2 R2' N₂ l hNbp hNbq hR1 hR2, ?_⟩
          intro r
          by_cases hrq : r = q
          · subst hrq
            exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hP3q⟩
          · rw [Finmap.lookup_insert_of_ne _ hrq, Finmap.lookup_insert_of_ne _ hrq]
            by_cases hrp : r = p
            · subst hrp
              exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hP3p⟩
            · rw [Finmap.lookup_insert_of_ne _ hrp, Finmap.lookup_insert_of_ne _ hrp,
                hNbo r hrq, hNaq r hrp]
              exact hRel r

-- ─── Discharging the typing premise downstream ──────────────────────────────
--
-- In the bisimulation proof the premise on `Ñ` comes from projection
-- completeness, `Ñ ⇝* ⟦M₂⟧` with `⟦M₂⟧` typed: a non-empty typed chain starts
-- from a typed term (its first step records the source's typing), and an empty
-- one is an equality.

theorem ProphecyProcRedStar.source_typed (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ProphecyProcRedStar FSig D Θ Γ τ ē P P') (hP' : TypedN FSig D Θ Γ P' τ ē) :
    TypedN FSig D Θ Γ P τ ē := by
  cases h with
  | refl => exact hP'
  | trans _ _ _ hStep _ =>
      cases hStep with
      | step R R' O τ₁ ē₁ hCtx hR _ => exact Network.TypedContext.fill_typed hWFF hWFD hCtx R hR

theorem NetProphecyStar.typed_of_target (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Θn : PName → Network.PCtx} {T : PName → Ty × List Effect} {N N' : Network.Network}
    (h : NetProphecyStar FSig D Θn T N N')
    (hTy : ∀ p P, N'.lookup p = some P → TypedN FSig D (Θn p) [] P (T p).1 (T p).2) :
    ∀ p P, N.lookup p = some P → TypedN FSig D (Θn p) [] P (T p).1 (T p).2 := by
  intro p P hP
  rcases h p with ⟨hn, -⟩ | ⟨P₀, P', hP₀, hP', hc⟩
  · rw [hP] at hn; cases hn
  · rw [hP] at hP₀; cases hP₀
    exact hc.source_typed hWFF hWFD (hTy p P' hP')

end Prophecy

end Choreff
