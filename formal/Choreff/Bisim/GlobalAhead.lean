import Choreff.Bisim.GlobalRet
import Choreff.DF.Determinism
import Choreff.DF.Nodup

/-!
# The network may run ahead by silent steps (option 2b)

Branch `global-tight`, `GLOBAL_TIGHT.md` stage 7.  `GRel` asks each network process to
`⇝*`-reach its projection.  An out-of-scope handler observer breaks this: its projection
`fix … ⊥` unrolls at once, and no prophecy step folds it back.  The relation here lets the
network be ahead of the projection by real silent steps:

    P  ⇝*  X   with   ⟦M⟧_r  →τ*  X

This file: the network-level layer (`Ahead`, `NetAhead`, `push_ahead`,
`net_ahead_complete`), then the choreography-level relation `GRelA` and the
completeness half `global_simulation_ahead`.
-/

namespace Choreff

open Prophecy (ProphecyProcRedStar SilentStar NetProphecyStar)

section NetAhead

variable {FSig : List Network.EffSig} {D : List Network.ProcDef}

variable (FSig D) in
/-- `P` is related to `Q` up to a silent run of `Q`: `P ⇝* X` with `Q →τ* X`. -/
def Ahead (Θ : Network.PCtx) (τ : Network.Ty) (ē : List Effect) (Q P : Network.Proc) : Prop :=
  ∃ X, SilentStar FSig D Q X ∧ ProphecyProcRedStar FSig D Θ [] τ ē P X

variable (FSig D) in
/-- One process of `NetAhead`. -/
def AheadEntry (Θn : PName → Network.PCtx) (T : PName → Network.Ty × List Effect)
    (N₀ N : Network.Network) (r : PName) : Prop :=
  (N₀.lookup r = none ∧ N.lookup r = none) ∨
    ∃ Q P, N₀.lookup r = some Q ∧ N.lookup r = some P ∧ Ahead FSig D (Θn r) (T r).1 (T r).2 Q P

variable (FSig D) in
/-- The network `N` is related to the reference network `N₀` (in practice a projection)
pointwise, up to silent runs of `N₀`. -/
def NetAhead (Θn : PName → Network.PCtx) (T : PName → Network.Ty × List Effect)
    (N₀ N : Network.Network) : Prop :=
  ∀ r, AheadEntry FSig D Θn T N₀ N r

/-- **Pushing a prophecy chain past a silent run.**  If `Q →τ* X` and `Q ⇝* Q'`, then
`Q'` has a silent run to some `X'` with `X ⇝* X'` (`proc_soundness`, one step at a
time; a silent step never meets `OfferFail`). -/
theorem push_ahead (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Θ : Network.PCtx} {τ : Network.Ty} {ē : List Effect} {Q X : Network.Proc}
    (hRun : SilentStar FSig D Q X) :
    ∀ {Q' : Network.Proc}, Network.TypedN FSig D Θ [] Q τ ē →
      ProphecyProcRedStar FSig D Θ [] τ ē Q Q' →
      ∃ X', SilentStar FSig D Q' X' ∧ ProphecyProcRedStar FSig D Θ [] τ ē X X' := by
  induction hRun using Relation.ReflTransGen.head_induction_on with
  | refl => intro Q' _ hc; exact ⟨Q', .refl, hc⟩
  | head hs _ ih =>
      intro Q' hQ hc
      have hQ1 := Prophecy.SilentStar.preservation hWFF hWFD (Relation.ReflTransGen.single hs) hQ
      rcases Prophecy.proc_soundness hWFF hWFD hc hs hQ1 (fun _ _ h => by cases h) with
        ⟨-, hc1⟩ | ⟨Q'', hs', hc1⟩ | hF
      · exact ih hQ1 hc1
      · obtain ⟨X', hr, hx⟩ := ih hQ1 hc1
        exact ⟨X', Relation.ReflTransGen.head hs' hr, hx⟩
      · obtain ⟨_, _, _, _, h, -⟩ := hF
        cases h

/-- An entry survives a prophecy chain on the reference side, when the reference
process did not take part in the step. -/
theorem AheadEntry.push (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N₁ N Ñ N₂ : Network.Network} {r : PName}
    (hTy₁ : ∀ Q, N₁.lookup r = some Q → Network.TypedN FSig D (Θn r) [] Q (T r).1 (T r).2)
    (hE : AheadEntry FSig D Θn T N₁ N r)
    (hS : (Ñ.lookup r = none ∧ N₂.lookup r = none) ∨
      ∃ A B, Ñ.lookup r = some A ∧ N₂.lookup r = some B ∧
        ProphecyProcRedStar FSig D (Θn r) [] (T r).1 (T r).2 A B)
    (heq : Ñ.lookup r = N₁.lookup r) : AheadEntry FSig D Θn T N₂ N r := by
  rcases hE with ⟨h1, h2⟩ | ⟨Q, P, h1, h2, X, hrun, hc⟩
  · rcases hS with ⟨-, h3⟩ | ⟨A, B, hA, -, -⟩
    · exact Or.inl ⟨h3, h2⟩
    · rw [heq, h1] at hA; cases hA
  · rcases hS with ⟨h3, -⟩ | ⟨A, B, hA, hB, hcB⟩
    · rw [heq, h1] at h3; cases h3
    · rw [heq, h1] at hA
      cases hA
      obtain ⟨X', hr', hx⟩ := push_ahead hWFF hWFD hrun (hTy₁ Q h1) hcB
      exact Or.inr ⟨B, P, hB, h2, X', hr', hc.append hx⟩

theorem NetAhead.push (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N₁ N N₂ : Network.Network}
    (hTy₁ : ∀ r Q, N₁.lookup r = some Q → Network.TypedN FSig D (Θn r) [] Q (T r).1 (T r).2)
    (hA : NetAhead FSig D Θn T N₁ N) (hS : NetProphecyStar FSig D Θn T N₁ N₂) :
    NetAhead FSig D Θn T N₂ N :=
  fun r => AheadEntry.push hWFF hWFD (hTy₁ r) (hA r) (hS r) rfl

theorem NetAhead.ofStar {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N₀ N : Network.Network} (h : NetProphecyStar FSig D Θn T N N₀) :
    NetAhead FSig D Θn T N₀ N := by
  intro r
  rcases h r with ⟨h1, h2⟩ | ⟨P, Q, hP, hQ, hc⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨Q, P, hQ, hP, Q, .refl, hc⟩

theorem NetAhead.pre {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N₀ N N' : Network.Network} (h : NetProphecyStar FSig D Θn T N N')
    (h' : NetAhead FSig D Θn T N₀ N') : NetAhead FSig D Θn T N₀ N := by
  intro r
  rcases h' r with ⟨h1, h2⟩ | ⟨Q, P', h1, h2, X, hrun, hc⟩
  · rcases h r with ⟨h3, -⟩ | ⟨A, B, -, hB, -⟩
    · exact Or.inl ⟨h1, h3⟩
    · rw [h2] at hB; cases hB
  · rcases h r with ⟨-, h3⟩ | ⟨A, B, hA, hB, hcB⟩
    · rw [h2] at h3; cases h3
    · rw [h2] at hB
      cases hB
      exact Or.inr ⟨Q, A, h1, hA, X, hrun, hcB.append hc⟩

/-- A network related to a typed reference network is typed. -/
theorem NetAhead.typed (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N₀ N : Network.Network} (h : NetAhead FSig D Θn T N₀ N)
    (hTy : ∀ r Q, N₀.lookup r = some Q → Network.TypedN FSig D (Θn r) [] Q (T r).1 (T r).2) :
    ∀ r P, N.lookup r = some P → Network.TypedN FSig D (Θn r) [] P (T r).1 (T r).2 := by
  intro r P hP
  rcases h r with ⟨-, h2⟩ | ⟨Q, P', h1, h2, X, hrun, hc⟩
  · rw [h2] at hP; cases hP
  · rw [h2] at hP
    cases hP
    exact Prophecy.ProphecyProcRedStar.source_typed hWFF hWFD hc
      (Prophecy.SilentStar.preservation hWFF hWFD hrun (hTy r Q h1))

/-- An acting process whose step is not silent has no silent run: processes are
deterministic. -/
theorem run_zero (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Q Y X : Network.Proc} {μ : Network.PLabel} (hNd : Prophecy.OfferNodup Q)
    (hStep : Network.ProcStep FSig D Q μ Y) (hμ : μ ≠ .silent)
    (hRun : SilentStar FSig D Q X) : X = Q := by
  rcases Relation.ReflTransGen.cases_head hRun with rfl | ⟨Q1, hs1, -⟩
  · rfl
  · have := (DF.ProcStep.det hWFF hWFD hStep hs1 hNd).1
    cases μ <;> simp_all [DF.SameAct]

/-- `N` with one process moved forward along a chain. -/
theorem netStar_insert {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N N' : Network.Network} (h : NetProphecyStar FSig D Θn T N N') {p : PName} {P X : Network.Proc}
    (hP : N.lookup p = some P) (hc : ProphecyProcRedStar FSig D (Θn p) [] (T p).1 (T p).2 P X) :
    NetProphecyStar FSig D Θn T N (N'.insert p X) := by
  intro r
  by_cases hr : r = p
  · subst hr; exact Or.inr ⟨P, X, hP, Finmap.lookup_insert _, hc⟩
  · rw [Finmap.lookup_insert_of_ne _ hr]; exact h r

theorem netStar_refl {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    (N : Network.Network) : NetProphecyStar FSig D Θn T N N := by
  intro p
  cases h : N.lookup p with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some P => exact Or.inr ⟨P, P, rfl, rfl, .refl _⟩

/-- The two-process case (`com`/`sel`) of `net_ahead_complete`: both acting processes
have an empty run (their steps are not silent), so the network takes the step. -/
theorem two_ahead_complete (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N₁ N N₂ : Network.Network} {lbl : Network.NLabel} {p q : PName}
    {ctx1 ctx2 : Network.EvalCtx} {P1 P1' P2 P2' : Network.Proc} {μ1 μ2 : Network.PLabel}
    (hA : NetAhead FSig D Θn T N₁ N)
    (hTy₁ : ∀ r Q, N₁.lookup r = some Q → Network.TypedN FSig D (Θn r) [] Q (T r).1 (T r).2)
    (hTy₂ : ∀ r Q, N₂.lookup r = some Q → Network.TypedN FSig D (Θn r) [] Q (T r).1 (T r).2)
    (hNd : ∀ r Q, N₁.lookup r = some Q → Prophecy.OfferNodup Q)
    (h1 : N₁.lookup p = some (ctx1.fill P1)) (h2 : N₁.lookup q = some (ctx2.fill P2))
    (hR1 : Network.ProcRed FSig D P1 μ1 P1') (hR2 : Network.ProcRed FSig D P2 μ2 P2')
    (hμ1 : μ1 ≠ .silent) (hμ2 : μ2 ≠ .silent) (hμ : ¬ DF.SameAct μ1 μ2)
    (mk : ∀ N' : Network.Network, N'.lookup p = some (ctx1.fill P1) →
      N'.lookup q = some (ctx2.fill P2) →
      Network.NetStep FSig D N' lbl ((N'.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')))
    (hPost : NetProphecyStar FSig D Θn T ((N₁.insert p (ctx1.fill P1')).insert q (ctx2.fill P2'))
      N₂) :
    ∃ Nm N', Network.NetStepSilent_Star FSig D N Nm ∧ Network.NetStep FSig D Nm lbl N' ∧
      NetAhead FSig D Θn T N₂ N' := by
  have hS1 : Network.ProcStep FSig D (ctx1.fill P1) μ1 (ctx1.fill P1') := .step _ _ ctx1 _ hR1
  have hS2 : Network.ProcStep FSig D (ctx2.fill P2) μ2 (ctx2.fill P2') := .step _ _ ctx2 _ hR2
  have hpq : p ≠ q := by
    intro hpq; subst hpq
    rw [h1] at h2
    have heq := Option.some.inj h2
    rw [heq] at hS1
    exact hμ (DF.ProcStep.det hWFF hWFD hS1 hS2 (hNd p _ (h1.trans (congrArg some heq)))).1
  have hTyN := hA.typed hWFF hWFD hTy₁
  -- the reference side after the step, at the acting processes
  have postOf : ∀ r (Y : Network.Proc),
      ((N₁.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup r = some Y →
      ∃ B, N₂.lookup r = some B ∧ ProphecyProcRedStar FSig D (Θn r) [] (T r).1 (T r).2 Y B := by
    intro r Y hY
    rcases hPost r with ⟨h3, -⟩ | ⟨A, B, hA', hB, hcB⟩
    · rw [hY] at h3; cases h3
    · rw [hY] at hA'; cases hA'; exact ⟨B, hB, hcB⟩
  have hLq : ((N₁.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup q =
      some (ctx2.fill P2') := Finmap.lookup_insert _
  have hLp : ((N₁.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup p =
      some (ctx1.fill P1') := by
    rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]
  obtain ⟨Bq, hBq, hcBq⟩ := postOf q _ hLq
  obtain ⟨Bp, hBp, hcBp⟩ := postOf p _ hLp
  -- the acting processes are exactly at the reference
  rcases hA p with ⟨h3, -⟩ | ⟨Qp, Pp, h3, hPp, Xp, hrp, hcp⟩
  · rw [h1] at h3; cases h3
  rw [h1] at h3; cases h3
  rcases hA q with ⟨h4, -⟩ | ⟨Qq, Pq, h4, hPq, Xq, hrq, hcq⟩
  · rw [h2] at h4; cases h4
  rw [h2] at h4; cases h4
  obtain rfl := run_zero hWFF hWFD (hNd p _ h1) hS1 hμ1 hrp
  obtain rfl := run_zero hWFF hWFD (hNd q _ h2) hS2 hμ2 hrq
  let NX := (N.insert p (ctx1.fill P1)).insert q (ctx2.fill P2)
  have hRel : NetProphecyStar FSig D Θn T N NX :=
    netStar_insert (netStar_insert (netStar_refl N) hPp hcp) hPq hcq
  have hNX := mk NX (by simp only [NX]; rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert])
    (Finmap.lookup_insert _)
  have hOther : ∀ r, r ≠ p → r ≠ q →
      ((NX.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup r = N.lookup r := by
    intro r hrp hrq
    simp only [NX]
    rw [Finmap.lookup_insert_of_ne _ hrq, Finmap.lookup_insert_of_ne _ hrp,
      Finmap.lookup_insert_of_ne _ hrq, Finmap.lookup_insert_of_ne _ hrp]
  have hXq : ((NX.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup q =
      some (ctx2.fill P2') := Finmap.lookup_insert _
  have hXp : ((NX.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup p =
      some (ctx1.fill P1') := by
    rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]
  have hTyX : ∀ r Y, ((NX.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup r = some Y →
      Network.TypedN FSig D (Θn r) [] Y (T r).1 (T r).2 := by
    intro r Y hY
    by_cases hrq : r = q
    · subst hrq; rw [hXq] at hY; cases hY
      exact Prophecy.ProphecyProcRedStar.source_typed hWFF hWFD hcBq (hTy₂ _ _ hBq)
    by_cases hrp : r = p
    · subst hrp; rw [hXp] at hY; cases hY
      exact Prophecy.ProphecyProcRedStar.source_typed hWFF hWFD hcBp (hTy₂ _ _ hBp)
    rw [hOther r hrp hrq] at hY
    exact hTyN r Y hY
  obtain ⟨Nm, N', hs, hst, hstar⟩ := Prophecy.net_completeness hWFF hWFD hRel hNX hTyX
  refine ⟨Nm, N', hs, hst, NetAhead.pre hstar fun r => ?_⟩
  by_cases hrq : r = q
  · subst hrq; exact Or.inr ⟨Bq, _, hBq, hXq, Bq, .refl, hcBq⟩
  by_cases hrp : r = p
  · subst hrp; exact Or.inr ⟨Bp, _, hBp, hXp, Bp, .refl, hcBp⟩
  have hE := AheadEntry.push hWFF hWFD (hTy₁ r) (hA r) (hPost r)
    (by rw [Finmap.lookup_insert_of_ne _ hrq, Finmap.lookup_insert_of_ne _ hrp])
  unfold AheadEntry at hE ⊢
  rw [hOther r hrp hrq]
  exact hE

/-- **Matching a reference step up to silent runs.**  If the network is ahead of `N₁`,
and `N₁ →lbl Ñ ⇝* N₂`, then the network either takes the step (after silent steps) and
is ahead of `N₂`, or — for a silent step that the acting process has already taken —
is ahead of `N₂` as it is. -/
theorem net_ahead_complete (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N₁ N Ñ N₂ : Network.Network} {lbl : Network.NLabel}
    (hA : NetAhead FSig D Θn T N₁ N)
    (hTy₁ : ∀ r Q, N₁.lookup r = some Q → Network.TypedN FSig D (Θn r) [] Q (T r).1 (T r).2)
    (hTy₂ : ∀ r Q, N₂.lookup r = some Q → Network.TypedN FSig D (Θn r) [] Q (T r).1 (T r).2)
    (hNd : ∀ r Q, N₁.lookup r = some Q → Prophecy.OfferNodup Q)
    (hStep : Network.NetStep FSig D N₁ lbl Ñ)
    (hPost : NetProphecyStar FSig D Θn T Ñ N₂) :
    (∃ Nm N', Network.NetStepSilent_Star FSig D N Nm ∧ Network.NetStep FSig D Nm lbl N' ∧
      NetAhead FSig D Θn T N₂ N') ∨ (lbl = .silent ∧ NetAhead FSig D Θn T N₂ N) := by
  have hTyN := hA.typed hWFF hWFD hTy₁
  cases hStep with
  | tau p ctx R R' _ hLk hRed =>
      have hSP : Network.ProcStep FSig D (ctx.fill R) .silent (ctx.fill R') := .step R R' ctx _ hRed
      have hTyR' := Prophecy.SilentStar.preservation hWFF hWFD (Relation.ReflTransGen.single hSP)
        (hTy₁ p _ hLk)
      have other : ∀ r, r ≠ p → AheadEntry FSig D Θn T N₂ N r := fun r hr =>
        AheadEntry.push hWFF hWFD (hTy₁ r) (hA r) (hPost r) (Finmap.lookup_insert_of_ne _ hr)
      obtain ⟨B, hB, hcB⟩ : ∃ B, N₂.lookup p = some B ∧
          ProphecyProcRedStar FSig D (Θn p) [] (T p).1 (T p).2 (ctx.fill R') B := by
        rcases hPost p with ⟨h3, -⟩ | ⟨A, B, hA', hB, hcB⟩
        · rw [Finmap.lookup_insert] at h3; cases h3
        · rw [Finmap.lookup_insert] at hA'; cases hA'; exact ⟨B, hB, hcB⟩
      rcases hA p with ⟨h1, -⟩ | ⟨Q, P, h1, h2, X, hrun, hc⟩
      · rw [hLk] at h1; cases h1
      rw [hLk] at h1; cases h1
      rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨Q1, hs1, hrun1⟩
      · -- the network takes the step now
        let NX := N.insert p (ctx.fill R)
        have hRel : NetProphecyStar FSig D Θn T N NX := netStar_insert (netStar_refl N) h2 hc
        have hNX : Network.NetStep FSig D NX .silent (NX.insert p (ctx.fill R')) :=
          .tau p ctx R R' NX (Finmap.lookup_insert _) hRed
        have hOther : ∀ r, r ≠ p → (NX.insert p (ctx.fill R')).lookup r = N.lookup r := by
          intro r hr; simp only [NX]
          rw [Finmap.lookup_insert_of_ne _ hr, Finmap.lookup_insert_of_ne _ hr]
        have hXp : (NX.insert p (ctx.fill R')).lookup p = some (ctx.fill R') :=
          Finmap.lookup_insert _
        have hTyX : ∀ r Y, (NX.insert p (ctx.fill R')).lookup r = some Y →
            Network.TypedN FSig D (Θn r) [] Y (T r).1 (T r).2 := by
          intro r Y hY
          by_cases hr : r = p
          · subst hr; rw [hXp] at hY; cases hY; exact hTyR'
          · rw [hOther r hr] at hY; exact hTyN r Y hY
        obtain ⟨Nm, N', hs, hst, hstar⟩ := Prophecy.net_completeness hWFF hWFD hRel hNX hTyX
        refine Or.inl ⟨Nm, N', hs, hst, NetAhead.pre hstar fun r => ?_⟩
        by_cases hr : r = p
        · subst hr; exact Or.inr ⟨B, _, hB, hXp, B, .refl, hcB⟩
        · have hE := other r hr
          unfold AheadEntry at hE ⊢
          rw [hOther r hr]
          exact hE
      · -- the acting process is already past the step
        obtain rfl := (DF.ProcStep.det hWFF hWFD hSP hs1 (hNd p _ hLk)).2 rfl
        obtain ⟨X', hr', hx⟩ := push_ahead hWFF hWFD hrun1 hTyR' hcB
        refine Or.inr ⟨rfl, fun r => ?_⟩
        by_cases hr : r = p
        · subst hr; exact Or.inr ⟨B, P, hB, h2, X', hr', hc.append hx⟩
        · exact other r hr
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      exact Or.inl (two_ahead_complete hWFF hWFD hA hTy₁ hTy₂ hNd h1 h2 hRed1 hRed2
        (by simp) (by simp) (by simp [DF.SameAct])
        (fun N' g1 g2 => .com p q ctx1 ctx2 P1 P1' P2 P2' N' c g1 g2 hRed1 hRed2) hPost)
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      exact Or.inl (two_ahead_complete hWFF hWFD hA hTy₁ hTy₂ hNd h1 h2 hRed1 hRed2
        (by simp) (by simp) (by simp [DF.SameAct])
        (fun N' g1 g2 => .select p q ctx1 ctx2 P1 P1' P2 P2' N' l g1 g2 hRed1 hRed2) hPost)

theorem netStar_trans {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N₁ N₂ N₃ : Network.Network} (h₁ : NetProphecyStar FSig D Θn T N₁ N₂)
    (h₂ : NetProphecyStar FSig D Θn T N₂ N₃) : NetProphecyStar FSig D Θn T N₁ N₃ := by
  intro p
  rcases h₁ p with ⟨a, b⟩ | ⟨P, P', hP, hP', hc⟩ <;>
    rcases h₂ p with ⟨c, d⟩ | ⟨Q, Q', hQ, hQ', hc'⟩
  · exact Or.inl ⟨a, d⟩
  · rw [b] at hQ; cases hQ
  · rw [hP'] at c; cases c
  · rw [hP'] at hQ; cases hQ; exact Or.inr ⟨P, Q', hP, hQ', hc.append hc'⟩

variable (FSig D) in
/-- A silent run of known length. -/
inductive RunN : Nat → Network.Proc → Network.Proc → Prop
  | refl (P : Network.Proc) : RunN 0 P P
  | head {n : Nat} {P Q R : Network.Proc} :
      Network.ProcStep FSig D P .silent Q → RunN n Q R → RunN (n + 1) P R

theorem RunN.toStar {n : Nat} {P Q : Network.Proc} (h : RunN FSig D n P Q) :
    SilentStar FSig D P Q := by
  induction h with
  | refl => exact .refl
  | head hs _ ih => exact Relation.ReflTransGen.head hs ih

theorem RunN.ofStar {P Q : Network.Proc} (h : SilentStar FSig D P Q) : ∃ n, RunN FSig D n P Q := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .head hs hn⟩

theorem RunN.zero {P Q : Network.Proc} (h : RunN FSig D 0 P Q) : Q = P := by
  cases h; rfl

/-- `push_ahead`, counting: the run never gets longer. -/
theorem push_ahead_n (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Θ : Network.PCtx} {τ : Network.Ty} {ē : List Effect} {n : Nat} {Q X : Network.Proc}
    (hRun : RunN FSig D n Q X) :
    ∀ {Q' : Network.Proc}, Network.TypedN FSig D Θ [] Q τ ē →
      ProphecyProcRedStar FSig D Θ [] τ ē Q Q' →
      ∃ m X', m ≤ n ∧ RunN FSig D m Q' X' ∧ ProphecyProcRedStar FSig D Θ [] τ ē X X' := by
  induction hRun with
  | refl => intro Q' _ hc; exact ⟨0, Q', le_refl _, .refl _, hc⟩
  | head hs _ ih =>
      intro Q' hQ hc
      have hQ1 := Prophecy.SilentStar.preservation hWFF hWFD (Relation.ReflTransGen.single hs) hQ
      rcases Prophecy.proc_soundness hWFF hWFD hc hs hQ1 (fun _ _ h => by cases h) with
        ⟨-, hc1⟩ | ⟨Q'', hs', hc1⟩ | hF
      · obtain ⟨m, X', hm, hr, hx⟩ := ih hQ1 hc1
        exact ⟨m, X', by omega, hr, hx⟩
      · obtain ⟨m, X', hm, hr, hx⟩ := ih hQ1 hc1
        exact ⟨m + 1, X', by omega, .head hs' hr, hx⟩
      · obtain ⟨_, _, _, _, h, -⟩ := hF
        cases h

end NetAhead


-- ─── the choreography-level relation and the completeness half ─────────────

section GlobalAheadSim

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List Network.ProcDef}

variable (F D hWFF hWFD D_n) in
/-- **The relation with the network allowed ahead.**  Each process `P ⇝* X` with
`⟦M⟧_r →τ* X`.  `GRel` is the case where every run is empty (`GRel.toA`). -/
def GRelA (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo.Choreo)
    (N : Network.Network) : Prop :=
  (∀ r, N.lookup r = none ↔ r ∉ Θ) ∧
  ∀ r P, N.lookup r = some P → ∃ Q, ProjChoreo F D hWFF hWFD r [] M Q ∧
    Ahead (projCEffSigs F) D_n (Θ \ {r}) (projTy T r) (projEffRow ē r) Q P

theorem GRelA.toNet {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo}
    {N N₀ : Network.Network} (hR : GRelA F D hWFF hWFD D_n Θ T ē M N)
    (hV : Projection F D hWFF hWFD Θ M N₀) :
    NetAhead (projCEffSigs F) D_n (fun r => Θ \ {r}) (fun r => (projTy T r, projEffRow ē r))
      N₀ N := by
  intro r
  cases hN : N.lookup r with
  | none => exact Or.inl ⟨(hV.lookup_none_iff r).mpr ((hR.1 r).mp hN), hN⟩
  | some P =>
      obtain ⟨Q, hQ, hA⟩ := hR.2 r P hN
      have hr : r ∈ Θ := by
        by_contra h; rw [(hR.1 r).mpr h] at hN; cases hN
      obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hr
      obtain rfl := ProjChoreo.inj_eq hQ (hV.lookup_some hQ₁).2
      exact Or.inr ⟨Q, P, hQ₁, hN, hA⟩

theorem GRelA.ofNet {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo}
    {N N₀ : Network.Network} (hV : Projection F D hWFF hWFD Θ M N₀)
    (h : NetAhead (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N₀ N) :
    GRelA F D hWFF hWFD D_n Θ T ē M N := by
  refine ⟨fun r => ?_, fun r P hP => ?_⟩
  · rcases h r with ⟨h1, h2⟩ | ⟨Q, P, h1, h2, -⟩
    · rw [h2]; simpa using (hV.lookup_none_iff r).mp h1
    · rw [h2]; simpa using (hV.lookup_some h1).1
  · rcases h r with ⟨-, h2⟩ | ⟨Q, P', h1, h2, hA⟩
    · rw [h2] at hP; cases hP
    · rw [h2] at hP; cases hP; exact ⟨Q, (hV.lookup_some h1).2, hA⟩

/-- A related official term has a projection network. -/
theorem GRelA.projection {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo}
    {N : Network.Network} (hR : GRelA F D hWFF hWFD D_n Θ T ē M N) :
    ∃ N₁, Projection F D hWFF hWFD Θ M N₁ :=
  Projection.exists Θ (fun r hr => by
    cases hN : N.lookup r with
    | none => exact absurd ((hR.1 r).mp hN) (not_not.mpr hr)
    | some P => obtain ⟨Q, hQ, -⟩ := hR.2 r P hN; exact ⟨Q, hQ⟩)

theorem GRel.toA {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo}
    {N : Network.Network} (hR : GRel F D hWFF hWFD D_n Θ T ē M N) :
    GRelA F D hWFF hWFD D_n Θ T ē M N :=
  ⟨hR.1, fun r P hP => by
    obtain ⟨Q, hQ, hc⟩ := hR.2 r P hP
    exact ⟨Q, hQ, Q, .refl, hc⟩⟩

theorem GRelA.init (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo} {N : Network.Network}
    (hT : Choreo.TypedC F D Θ [] M T ē) (hN : Projection F D hWFF hWFD Θ M N) :
    GOfficial F D Θ T ē (Choreo.spineRetightAll Θ.toList M) ∧
      GRelA F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList M) N :=
  have h := GRel.init (D_n := D_n) hDn hWFFn hT hN
  ⟨h.1, h.2.toA⟩

/-- **Weak simulation, network allowed ahead.**  `global_simulation_tight` for `GRelA`:
a step of the official term is matched by `→τ* →μ` of the network, or — for a silent
step — by nothing (either a `.norm` step, or one the network has already taken). -/
theorem global_simulation_ahead (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    {μ : Choreo.EvalLabel} {N : Network.Network}
    (hM : GOfficial F D Θ T ē M) (hR : GRelA F D hWFF hWFD D_n Θ T ē M N)
    (hStep : Choreo.ChoreoStep F D [] M μ M') :
    ∃ Mt, TightSucc M M' Mt ∧
    GOfficial F D Θ T ē (Choreo.spineRetightAll Θ.toList Mt) ∧
    ((∃ N₂ N', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N' ∧
      GRelA F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList Mt) N') ∨
    (μ = .tau ∧ GRelA F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList Mt) N)) := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨Mt, hS, hTt, hProj, hComp⟩ := tight_successor hDn hWFFn hM hStep
  obtain ⟨N₁, hN₁⟩ := hR.projection
  have hA := hR.toNet hN₁
  have hT'' := Choreo.spineRetightAll_typed hWFF hWFD Θ.toList hTt
  have hO'' : GOfficial F D Θ T ē (Choreo.spineRetightAll Θ.toList Mt) := by
    refine ⟨hT'', fun r => ?_⟩
    by_cases hr : r ∈ Θ
    · exact Choreo.spineRetightAll_tight hWFF hWFD _ hTt r (Finset.mem_toList.mpr hr)
    · exact Choreo.SpineTight.of_not_pn _
        (fun h => hr ((Choreo.lem_pn_in_pctx hWFF hWFD hT'').1 h))
  refine ⟨Mt, hS, hO'', ?_⟩
  obtain ⟨N₂', hN₂'⟩ := Projection.exists (M := Mt) Θ (fun r hr => by
    obtain ⟨Q, hQ⟩ := hN₁.exists_lookup hr
    exact hProj r Q (hN₁.lookup_some hQ).2)
  obtain ⟨Nf, hNf⟩ := Projection.exists (M := Choreo.spineRetightAll Θ.toList Mt) Θ
    (fun r hr => by
      obtain ⟨Q, hQ⟩ := hN₂'.exists_lookup hr
      obtain ⟨Q', h', -⟩ := retightAll_chain hDn hWFFn hTt Θ.toList (hN₂'.lookup_some hQ).2
      exact ⟨Q', h'⟩)
  have hChain : NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N₂' Nf := by
    intro r
    cases h2 : N₂'.lookup r with
    | none => exact Or.inl ⟨rfl, (hNf.lookup_none_iff r).mpr ((hN₂'.lookup_none_iff r).mp h2)⟩
    | some Q =>
        obtain ⟨Q', h', hc⟩ := retightAll_chain hDn hWFFn hTt Θ.toList (hN₂'.lookup_some h2).2
        obtain ⟨Qf, hQf⟩ := hNf.exists_lookup (hN₂'.lookup_some h2).1
        obtain rfl := ProjChoreo.inj_eq h' (hNf.lookup_some hQf).2
        exact Or.inr ⟨Q, Q', rfl, hQf, hc⟩
  have hTy₁ : ∀ r Q, N₁.lookup r = some Q → Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) []
      Q (projTy T r) (projEffRow ē r) := fun r Q hQ => by
    simpa [projCtx] using
      proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hM.1 r Q (hN₁.lookup_some hQ).2
  have hTyf : ∀ r Q, Nf.lookup r = some Q → Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) []
      Q (projTy T r) (projEffRow ē r) := fun r Q hQ => by
    simpa [projCtx] using
      proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT'' r Q (hNf.lookup_some hQ).2
  have hNd : ∀ r Q, N₁.lookup r = some Q → Prophecy.OfferNodup Q := fun r Q hQ =>
    (DF.ProjChoreo.nd (hN₁.lookup_some hQ).2).offerNodup
  rcases hComp N₁ N₂' hN₁ hN₂' with ⟨Ñ, hNS, hStar⟩ | ⟨hτ, hStar⟩
  · rcases net_ahead_complete hWFFn hWFDn hA hTy₁ hTyf hNd hNS (netStar_trans hStar hChain) with
      ⟨Nm, N', h1, h2, h3⟩ | ⟨hl, h3⟩
    · exact Or.inl ⟨Nm, N', h1, h2, GRelA.ofNet hNf h3⟩
    · refine Or.inr ⟨?_, GRelA.ofNet hNf h3⟩
      cases μ <;> simp_all [Choreo.EvalLabel.toNLabel]
  · exact Or.inr ⟨hτ, GRelA.ofNet hNf (NetAhead.push hWFFn hWFDn hTy₁ hA (netStar_trans hStar hChain))⟩

end GlobalAheadSim

end Choreff
