import Choreff.Prophecy.Completeness
import Choreff.Prophecy.Soundness
import Choreff.Bisim.NetRun

/-!
# The weak bisimulation

Theorem 7, for `ProjRel` (`𝒩 ⇝* ⟦M⟧` pointwise), with no side conditions left.
Each half composes the projection theorem with the prophecy theorem for `⟦M⟧`, as the
paper does.

* `BisimRel M 𝒩`: `M` is typed (hence tight), `𝒩 ⇝* ⟦M⟧`, and every offer label in `𝒩` is
  distinct (`Bisim.NetNd`, which holds of projections and is preserved by every network step).
* **`weak_bisim_complete`**: a choreography step `M →μ M'` is matched by `𝒩 →τ* →μ 𝒩''`
  (or, for a `.ε` step, by nothing), related at `M'` — `projection_completeness`,
  then `Prophecy.completeness`.
* **`weak_bisim_sound`**: a network step `𝒩 →μ 𝒩'` is matched by choreography τ steps and
  then (unless it is silent and absorbed) one choreography `μ` step — normalization, then
  `Prophecy.soundness` (distinct labels from `NetNd`) and `projection_soundness`.

The relation is about the typed choreography itself, and a step's successor is its own
result.
-/

namespace Choreff

open Choreo (TypedC)
open Network (ProcDef)

section Weak

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {𝔻n : List ProcDef}

/-- Projected procedure bodies have distinct offer labels. -/
theorem projDefs_ndH (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n) : ∀ d ∈ 𝔻n, Bisim.NdP d.body := by
  intro d hd
  obtain ⟨cd, -, hcd⟩ := (hDn.1 d).mp hd
  cases hcd with
  | mk _ _ _ _ hBody => exact Bisim.ProjCExp.nd hBody

variable (𝔽 𝔻 𝔻n) in
/-- The weak bisimulation relation: `TypedRel` (typed `M`, `𝒩 ⇝* ⟦M⟧`) and
distinct offer labels throughout the network. -/
structure BisimRel (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : Choreo.CExp) (𝒩 : Network.Network) :
    Prop where
  typedRel : TypedRel 𝔽 𝔻 𝔻n Θ T M 𝒩
  nd : Bisim.NetNd 𝒩

theorem NetNd.silentStar (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n) {𝒩 𝒩' : Network.Network}
    (h : Network.NetTauStar (projCEffSigs 𝔽) 𝔻n 𝒩 𝒩') (hN : Bisim.NetNd 𝒩) : Bisim.NetNd 𝒩' := by
  induction h with
  | refl => exact hN
  | tail _ hBC ih => exact ih.step (projDefs_ndH hDn) ⟨_, hBC⟩

/-- **Weak bisimulation, completeness half** (Theorem 7, first direction). -/
theorem weak_bisim_complete (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {τ : Choreo.Ty} {M M' : Choreo.CExp} {𝒩 : Network.Network}
    {μ : Observable}
    (hR : BisimRel 𝔽 𝔻 𝔻n Θ τ M 𝒩) (hStep : Choreo.ChoreoStep 𝔽 𝔻 [] M μ M') :
    (μ = .tau ∧ BisimRel 𝔽 𝔻 𝔻n Θ τ M' 𝒩) ∨
      ∃ 𝒩₂ 𝒩'', Network.NetTauStar (projCEffSigs 𝔽) 𝔻n 𝒩 𝒩₂ ∧
        Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₂ μ 𝒩'' ∧
        BisimRel 𝔽 𝔻 𝔻n Θ τ M' 𝒩'' := by
  have hO := hR.typedRel.typed
  have hO' := (Choreo.ChoreoStep.preservation hWFF hWFD (by simp) M M' μ hO hStep)
  -- the projections of `M` and of `M'`
  obtain ⟨𝒩₁, hProj⟩ := hR.typedRel.rel.projection
  obtain ⟨𝒩₁', hProj'⟩ := Projection.exists (M := M') (fun r =>
    proj_step_preserves hWFF hWFD (by simp) hDn.2.1 hO hStep (hProj r))
  have hRel := hR.typedRel.rel.toStar hProj
  -- the projection theorem takes the step to `⟦M⟧`, the prophecy theorem to `𝒩`
  rcases projection_completeness hWFF hWFD hDn hWFFn hO hStep hProj hProj' with
    ⟨Ñ, hNS, hStar⟩ | ⟨hμ, -, hStar⟩
  · obtain ⟨𝒩₂, 𝒩'', h1, h2, h3⟩ :=
      Prophecy.completeness hWFF hWFD hDn hWFFn hO hProj hRel hNS
    exact Or.inr ⟨𝒩₂, 𝒩'', h1, h2,
      ⟨hO', ProjRel.pre h3 (ProjRel.pre hStar (ProjRel.ofProjection hProj'))⟩,
      (NetNd.silentStar hDn h1 hR.nd).step (projDefs_ndH hDn) ⟨_, h2⟩⟩
  · exact Or.inl ⟨hμ, ⟨hO', ProjRel.pre hRel (ProjRel.pre hStar (ProjRel.ofProjection hProj'))⟩, hR.nd⟩

/-- **Weak bisimulation, soundness half** (Theorem 7, second direction), with no
premises: a network step is absorbed (silent) or matched by choreography τ steps and one
choreography step with the same label. -/
theorem weak_bisim_sound (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {τ : Choreo.Ty} {M : Choreo.CExp} {𝒩 𝒩' : Network.Network}
    {μ : Observable}
    (hR : BisimRel 𝔽 𝔻 𝔻n Θ τ M 𝒩)
    (hStep : Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩 μ 𝒩') :
    ∃ M₀, ChoreoTauStar 𝔽 𝔻 M M₀ ∧
      ((μ = .tau ∧ BisimRel 𝔽 𝔻 𝔻n Θ τ M₀ 𝒩') ∨
      ∃ M'' : Choreo.CExp,
        Choreo.ChoreoStep 𝔽 𝔻 [] M₀ μ M'' ∧ BisimRel 𝔽 𝔻 𝔻n Θ τ M'' 𝒩') := by
  obtain ⟨M₀, hτ, hNF, hB₀⟩ := TypedRel.normalize hWFF hWFD hDn hWFFn hR.typedRel
  have hNd' : Bisim.NetNd 𝒩' := hR.nd.step (projDefs_ndH hDn) ⟨_, hStep⟩
  have hO := hB₀.typed
  obtain ⟨𝒩₁, hProj⟩ := hB₀.rel.projection
  refine ⟨M₀, hτ, ?_⟩
  -- the prophecy theorem takes the step to `⟦M₀⟧`, the projection theorem to `M₀`
  rcases Prophecy.soundness hWFF hWFD hDn hWFFn hO hNF hProj (hB₀.rel.toStar hProj)
      (fun r => (hR.nd r).offerNodup) hStep with
    ⟨hμ, hStar⟩ | ⟨Ñ, hNS, hStar⟩
  · exact Or.inl ⟨hμ, ⟨hO, ProjRel.pre hStar (ProjRel.ofProjection hProj)⟩, hNd'⟩
  · obtain ⟨M'', hstep, hrel⟩ := projection_soundness hWFF hWFD hDn hWFFn hO hNF hProj hNS
    exact Or.inr ⟨M'', hstep, ⟨(Choreo.ChoreoStep.preservation hWFF hWFD (by simp) _ _ _ hO hstep),
      ProjRel.pre hStar hrel⟩, hNd'⟩

end Weak

end Choreff
