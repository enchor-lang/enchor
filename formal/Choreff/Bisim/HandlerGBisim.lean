import Choreff.Bisim.HandlerGSound
import Choreff.DF.Measure

/-!
# The bisimulation with handlers, plain `GRel` (branch `handler-muoffer`)

`GBisimH`: an official (typed, spine-tight) choreography and a network, each process of which
`⇝*`-reaches its projection of the official term.  The four halves:

* `gbisimH_complete` — a choreography step is matched by `→τ* →μ` on the network (or, for τ,
  by nothing), at the re-tightened tight successor (`global_simulation_tight`);
* `gbisimH_normalize` — official τ steps reach a normal form, the network untouched;
* `gbisimH_sound` — at a normal form, a network step is matched by a choreography step (or,
  silent, absorbed) (`g_soundness_rel_h`);
* `gbisimH_init` — the projection of a typed choreography is related to its official form.

The official step (`OStepH`) is a choreography step followed by spine re-tightening, at the
tight successor for an early return.
-/

namespace Choreff

open Choreo (ChoreoRed TypedC)
open Choreo (Choreo)
open Network (TypedN ProcDef)

section GBisimH

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

variable (F D hWFF hWFD D_n) in
/-- The bisimulation relation with handlers: an official term, and a network related to it
by plain `GRel` (each process `⇝*` its projection). -/
structure GBisimH (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : Choreo) (N : Network.Network) : Prop where
  official : GOfficial F D Θ T [] M
  rel : GRel F D hWFF hWFD D_n Θ T [] M N

variable (F D) in
/-- One official step: a choreography step to its tight successor, then spine
re-tightening. -/
def OStepH (Θ : Choreo.PCtx) (M : Choreo) (μ : Choreo.EvalLabel) (M'' : Choreo) : Prop :=
  ∃ M' Mt, Choreo.ChoreoStep F D [] M μ M' ∧ TightSucc M M' Mt ∧
    M'' = Choreo.spineRetightAll Θ.toList Mt

variable (F D) in
/-- Official τ steps. -/
def OTauStarH (Θ : Choreo.PCtx) : Choreo → Choreo → Prop :=
  Relation.ReflTransGen (fun M M'' => OStepH F D Θ M .tau M'')

-- ─── Normalization: alternate `.norm` steps with re-tightening ──────────────

theorem lambdaCount_spineRetight (q : PName) :
    ∀ (Γ : Choreo.TyCtx) (M : Choreo), lambdaCount (Choreo.spineRetight q Γ M) = lambdaCount M
  | _, .val _ => rfl
  | Γ, .app v m => by
      simp only [Choreo.spineRetight, lambdaCount, lambdaCount_spineRetight q Γ m]
  | Γ, .letIn t m1 m2 => by
      simp only [Choreo.spineRetight]
      split <;> simp only [lambdaCount, lambdaCount_spineRetight]
  | Γ, .ite p m m1 m2 => by
      simp only [Choreo.spineRetight, lambdaCount, lambdaCount_spineRetight q Γ m]
  | Γ, .select p r l m => by
      simp only [Choreo.spineRetight, lambdaCount, lambdaCount_spineRetight q Γ m]
  | Γ, .handle m h => by
      simp only [Choreo.spineRetight]
      split
      · cases h
        simp only [lambdaCount, lambdaCount_spineRetight q Γ m, Choreo.eraseH,
          Choreo.CHandler.withCont, Choreo.CHandler.contVarTy, lambdaCountHandler]
      · simp only [lambdaCount, lambdaCount_spineRetight q Γ m]
  | _, .raise _ _ => rfl
  | _, .call _ _ => rfl

theorem commutePotentialAux_spineRetight (q : PName) :
    ∀ (n : Nat) (Γ : Choreo.TyCtx) (M : Choreo),
      commutePotentialAux n (Choreo.spineRetight q Γ M) = commutePotentialAux n M
  | _, _, .val _ => rfl
  | n, Γ, .app v m => by
      simp only [Choreo.spineRetight, commutePotentialAux, commutePotentialAux_spineRetight q _ Γ m]
  | n, Γ, .letIn t m1 m2 => by
      simp only [Choreo.spineRetight]
      split <;> simp only [commutePotentialAux, commutePotentialAux_spineRetight]
  | n, Γ, .ite p m m1 m2 => by
      simp only [Choreo.spineRetight, commutePotentialAux, commutePotentialAux_spineRetight q _ Γ m]
  | n, Γ, .select p r l m => by
      simp only [Choreo.spineRetight, commutePotentialAux, commutePotentialAux_spineRetight q _ Γ m]
  | n, Γ, .handle m h => by
      simp only [Choreo.spineRetight]
      split <;> simp only [commutePotentialAux, commutePotentialAux_spineRetight q _ Γ m]
  | _, _, .raise _ _ => rfl
  | _, _, .call _ _ => rfl

theorem measure_spineRetightAll : ∀ (ps : List PName) (M : Choreo),
    lambdaCount (Choreo.spineRetightAll ps M) = lambdaCount M ∧
      commutePotential (Choreo.spineRetightAll ps M) = commutePotential M
  | [], _ => ⟨rfl, rfl⟩
  | p :: ps, M => by
      obtain ⟨h1, h2⟩ := measure_spineRetightAll ps M
      show lambdaCount (Choreo.spineRetight p [] _) = _ ∧
        commutePotentialAux 0 (Choreo.spineRetight p [] _) = _
      rw [lambdaCount_spineRetight, commutePotentialAux_spineRetight]
      exact ⟨h1, h2⟩

/-- **Normalization with handlers.**  Re-tightening a handler's `tk` can create a
`commute` redex, so `.norm` steps and re-tightening alternate; both measures ignore
annotations, and each `.norm` step decreases them lexicographically. -/
theorem gbisimH_normalize (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {N : Network.Network} :
    ∀ {M : Choreo}, GBisimH F D hWFF hWFD D_n Θ T M N →
      ∃ M', OTauStarH F D Θ M M' ∧ normalForm F D [] M' ∧ GBisimH F D hWFF hWFD D_n Θ T M' N := by
  suffices aux : ∀ a c (M : Choreo), lambdaCount M = a → commutePotential M = c →
      GBisimH F D hWFF hWFD D_n Θ T M N →
      ∃ M', OTauStarH F D Θ M M' ∧ normalForm F D [] M' ∧
        GBisimH F D hWFF hWFD D_n Θ T M' N from
    by intro M hB; exact aux _ _ M rfl rfl hB
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  intro M ha hc hB
  by_cases hNF : normalForm F D [] M
  · exact ⟨M, .refl, hNF, hB⟩
  simp only [normalForm, not_forall, not_not] at hNF
  obtain ⟨ctx, Δ, rfl, Δ', hRed⟩ := hNF
  have hT₁ := Choreo.thm_preservation_red hWFF hWFD (by simp) ctx hB.official.1 hRed
  have hB₂ : GBisimH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList (ctx.fill Δ')) N :=
    ⟨GOfficial.of_typed hWFF hWFD hT₁,
      GRel.retightAll hDn hWFFn hT₁ (GRel.norm hDn hWFFn hB.official.1 hB.rel hRed)⟩
  have hStep : OStepH F D Θ (ctx.fill Δ) .tau (Choreo.spineRetightAll Θ.toList (ctx.fill Δ')) :=
    ⟨ctx.fill Δ', ctx.fill Δ', .tau_norm default ctx Δ Δ' hRed, Or.inl rfl, rfl⟩
  have hmeas := measure_spineRetightAll Θ.toList (ctx.fill Δ')
  rcases norm_step_measure (Γ := []) hRed with hlt | ⟨heq, hlt⟩
  · obtain ⟨M', hτ, hnf, hb⟩ := iha _ (by rw [← ha, hmeas.1]; exact hlt) _ _ rfl rfl hB₂
    exact ⟨M', .head hStep hτ, hnf, hb⟩
  · obtain ⟨M', hτ, hnf, hb⟩ := ihc _ (by rw [← hc, hmeas.2]; exact hlt) _
      (by rw [hmeas.1, heq, ha]) rfl hB₂
    exact ⟨M', .head hStep hτ, hnf, hb⟩

-- ─── The halves ─────────────────────────────────────────────────────────────

/-- **Completeness half with handlers**: an official step is matched by `→τ* →μ` on the
network, or (τ) by nothing. -/
theorem gbisimH_complete (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M M' : Choreo} {N : Network.Network}
    {μ : Choreo.EvalLabel}
    (hB : GBisimH F D hWFF hWFD D_n Θ T M N) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    ∃ Mt, TightSucc M M' Mt ∧
      ((μ = .tau ∧ GBisimH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList Mt) N) ∨
      ∃ N₂ N'', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
        Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N'' ∧
        GBisimH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList Mt) N'') := by
  obtain ⟨Mt, hS, hOff, hrest⟩ := global_simulation_tight hDn hWFFn hB.official hB.rel hStep
  refine ⟨Mt, hS, ?_⟩
  rcases hrest with ⟨N₂, N'', h1, h2, h3⟩ | ⟨hμ, h3⟩
  · exact Or.inr ⟨N₂, N'', h1, h2, ⟨hOff, h3⟩⟩
  · exact Or.inl ⟨hμ, ⟨hOff, h3⟩⟩

/-- **Soundness half with handlers**: at a normal form, a network step is matched by an
official step, or (silent) absorbed.  Side conditions as in `net_soundness`. -/
theorem gbisimH_sound (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hB : GBisimH F D hWFF hWFD D_n Θ T M N) (hNF : normalForm F D [] M)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N')
    (hTy : ∀ r P, N'.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffRow [] r))
    (hNodup : ∀ r P, N.lookup r = some P → Prophecy.OfferNodup P) :
    (μ = .silent ∧ GBisimH F D hWFF hWFD D_n Θ T M N') ∨
    ∃ (μc : Choreo.EvalLabel) (M'' : Choreo), μc.toNLabel = μ ∧
      OStepH F D Θ M μc M'' ∧ GBisimH F D hWFF hWFD D_n Θ T M'' N' := by
  rcases g_soundness_rel_h hDn hWFFn hB.official hNF hB.rel hStep hTy hNodup with
    ⟨rfl, hR⟩ | ⟨μc, M', Mt, hlbl, hstep, hS, hTt, hR⟩
  · exact Or.inl ⟨rfl, ⟨hB.official, hR⟩⟩
  · exact Or.inr ⟨μc, _, hlbl, ⟨M', Mt, hstep, hS, rfl⟩, ⟨GOfficial.of_typed hWFF hWFD hTt, hR⟩⟩

/-- **Start**: the projection of a typed choreography is related to its official form. -/
theorem gbisimH_init (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T []) (hN : Projection F D hWFF hWFD Θ M N) :
    GBisimH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M) N := by
  obtain ⟨hO, hR⟩ := GRel.init (D_n := D_n) hDn hWFFn hT hN
  exact ⟨hO, hR⟩

end GBisimH

end Choreff
