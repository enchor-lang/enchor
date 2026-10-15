import Choreff.Bisim.Soundness
import Choreff.Bisim.Measure

/-!
# The bisimulation with handlers, plain `GRel` (branch `handler-muoffer`, pn-tight)

`GBisim`: a typed (hence tight, `GOfficial.of_typed`) choreography and a network, each
process of which `⇝*`-reaches its projection.  The four halves:

* `gbisim_complete` — a choreography step is matched by `→τ* →μ` on the network (or, for τ,
  by nothing), related at the step's own successor (`global_simulation`);
* `gbisim_normalize` — choreography τ steps (`.norm` ones) reach a normal form, the network
  untouched;
* `gbisim_sound` — at a normal form, a network step is matched by a choreography step (or,
  silent, absorbed) (`g_soundness_rel`);
* `gbisim_init` — the projection of a typed choreography is related to it.
-/

namespace Choreff

open Choreo (ChoreoRed TypedC)
open Choreo (Choreo)
open Network (TypedN ProcDef)

section GBisimH

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef} {D_n : List ProcDef}

variable (F D D_n) in
/-- The bisimulation relation with handlers: an official term, and a network related to it
by plain `GRel` (each process `⇝*` its projection). -/
structure GBisim (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : Choreo) (N : Network.Network) : Prop where
  official : GOfficial F D Θ T [] M
  rel : GRel F D D_n Θ T [] M N

variable (F D) in
/-- Choreography τ steps. -/
def ChoreoTauStar : Choreo → Choreo → Prop :=
  Relation.ReflTransGen (fun M M' => Choreo.ChoreoStep F D [] M .tau M')

/-- **Normalization.**  Each `.norm` step decreases `(lambdaCount, commutePotential)`
lexicographically (`norm_step_measure`). -/
theorem gbisim_normalize (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {N : Network.Network} :
    ∀ {M : Choreo}, GBisim F D D_n Θ T M N →
      ∃ M', ChoreoTauStar F D M M' ∧ NormalForm F D [] M' ∧
        GBisim F D D_n Θ T M' N := by
  suffices aux : ∀ a c (M : Choreo), lambdaCount M = a → commutePotential M = c →
      GBisim F D D_n Θ T M N →
      ∃ M', ChoreoTauStar F D M M' ∧ NormalForm F D [] M' ∧
        GBisim F D D_n Θ T M' N from
    by intro M hB; exact aux _ _ M rfl rfl hB
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  intro M ha hc hB
  by_cases hNF : NormalForm F D [] M
  · exact ⟨M, .refl, hNF, hB⟩
  simp only [NormalForm, not_forall, not_not] at hNF
  obtain ⟨ctx, Δ, rfl, Δ', hRed⟩ := hNF
  have hT₁ := Choreo.ChoreoRed.preservation_fill hWFF hWFD (by simp) ctx hB.official.1 hRed
  have hB₂ : GBisim F D D_n Θ T (ctx.fill Δ') N :=
    ⟨GOfficial.of_typed hWFF hWFD hT₁, GRel.norm hWFF hWFD hDn hWFFn hB.official.1 hB.rel hRed⟩
  have hStep : Choreo.ChoreoStep F D [] (ctx.fill Δ) .tau (ctx.fill Δ') :=
    .tau_norm default ctx Δ Δ' hRed
  rcases norm_step_measure (Γ := []) hRed with hlt | ⟨heq, hlt⟩
  · obtain ⟨M', hτ, hnf, hb⟩ := iha _ (by rw [← ha]; exact hlt) _ _ rfl rfl hB₂
    exact ⟨M', .head hStep hτ, hnf, hb⟩
  · obtain ⟨M', hτ, hnf, hb⟩ := ihc _ (by rw [← hc]; exact hlt) _
      (by rw [heq, ha]) rfl hB₂
    exact ⟨M', .head hStep hτ, hnf, hb⟩

-- ─── The halves ─────────────────────────────────────────────────────────────

/-- **Completeness half with handlers**: a choreography step is matched by `→τ* →μ` on
the network, or (τ) by nothing. -/
theorem gbisim_complete (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M M' : Choreo} {N : Network.Network}
    {μ : Choreo.EvalLabel}
    (hB : GBisim F D D_n Θ T M N) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    (μ = .tau ∧ GBisim F D D_n Θ T M' N) ∨
      ∃ N₂ N'', Network.NetStepSilentStar (projCEffSigs F) D_n N N₂ ∧
        Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N'' ∧
        GBisim F D D_n Θ T M' N'' := by
  obtain ⟨hOff, hrest⟩ := global_simulation hWFF hWFD hDn hWFFn hB.official hB.rel hStep
  rcases hrest with ⟨N₂, N'', h1, h2, h3⟩ | ⟨hμ, h3⟩
  · exact Or.inr ⟨N₂, N'', h1, h2, ⟨hOff, h3⟩⟩
  · exact Or.inl ⟨hμ, ⟨hOff, h3⟩⟩

/-- **Soundness half with handlers**: at a normal form, a network step is matched by a
choreography step, or (silent) absorbed.  Side conditions as in `soundness`. -/
theorem gbisim_sound (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hB : GBisim F D D_n Θ T M N) (hNF : NormalForm F D [] M)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N')
    (hTy : ∀ r P, N'.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffSet [] r))
    (hNodup : ∀ r P, N.lookup r = some P → Prophecy.OfferNodup P) :
    (μ = .silent ∧ GBisim F D D_n Θ T M N') ∨
    ∃ (μc : Choreo.EvalLabel) (M' : Choreo), μc.toNLabel = μ ∧
      Choreo.ChoreoStep F D [] M μc M' ∧ GBisim F D D_n Θ T M' N' := by
  rcases g_soundness_rel hWFF hWFD hDn hWFFn hB.official hNF hB.rel hStep hTy hNodup with
    ⟨rfl, hR⟩ | ⟨μc, M', hlbl, hstep, hR⟩
  · exact Or.inl ⟨rfl, ⟨hB.official, hR⟩⟩
  · exact Or.inr ⟨μc, M', hlbl, hstep,
      ⟨GOfficial.of_typed hWFF hWFD
        (Choreo.ChoreoStep.preservation hWFF hWFD (by simp) _ _ _ hB.official.1 hstep), hR⟩⟩

/-- **Start**: the projection of a typed choreography is related to it. -/
theorem gbisim_init (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T []) (hN : Projection F D Θ M N) :
    GBisim F D D_n Θ T M N := by
  obtain ⟨hO, hR⟩ := GRel.init (D_n := D_n) hWFF hWFD hT hN
  exact ⟨hO, hR⟩

end GBisimH

end Choreff
