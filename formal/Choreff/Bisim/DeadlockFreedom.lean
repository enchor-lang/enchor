import Choreff.Bisim.Typed
import Choreff.Bisim.NetRun

/-!
# The weak bisimulation and deadlock freedom, with handlers (branch `handler-muoffer`)

`appendices.tex`'s `thm:bisimulation` and `thm:deadlock-freedom`, for plain `GRel`
(`𝒩 ⇝* ⟦M⟧` pointwise), with no side conditions left:

* `GRelNd M N`: `M` is typed (hence tight), `N ⇝* ⟦M⟧`, and every offer label in `N` is
  distinct (`Bisim.NetNd`, which holds of projections and is preserved by every network step).
* **`weak_bisim_complete`**: a choreography step `M →μ M'` is matched by `N →τ* →μ N''`
  (or, for a `.norm` step, by nothing), related at `M'`.
* **`weak_bisim_sound`**: a network step `N →μ N'` is matched by choreography τ steps and
  then (unless it is silent and absorbed) one choreography `μ` step — `soundness`'s
  premises are discharged: typed results by `gbisim_step_typed`, distinct labels by
  `NetNd`.
* **`deadlock_freedom`**: if `⟦M₀⟧ →* N` and `N` cannot step, every process of `N` is a
  value — by soundness along the run, normalization, progress of the choreography, and
  completeness at a normal form (`successor_nf`: there a choreography step is a real step of
  the projection, never a `.norm` step).

With pn-tight typing there is no official copy of the term: the relation is about the
choreography itself, and a step's successor is its own result.
-/

namespace Choreff

open Choreo (ChoreoRed TypedC pnChoreo pnVal pnTy)
open Network (TypedN ProcDef NetStep)

section GTightNF

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef} {D_n : List ProcDef}

open Network

/-- **At a normal form, the projection takes every choreography step for real**
(`projection_completeness_typed` without its `.norm` alternative). -/
theorem successor_nf (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    {μ : Choreo.EvalLabel}
    (hM : GOfficial F D Θ T ē M) (hNF : NormalForm F D [] M)
    (hStep : Choreo.ChoreoStep F D [] M μ M') :
    ∀ N₁ N₂, Projection F D Θ M N₁ → Projection F D Θ M' N₂ →
      ∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
        Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
          (fun r => (projTy T r, projEffSet ē r)) N' N₂ := by
  intro N₁ N₂ h1 h2
  have hps : pnChoreo [] M ⊆ Θ := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hM.1).1
  rcases projection_completeness_typed hWFF hWFD hDn hWFFn hM.1 hStep h1 h2 hps with
    h | ⟨-, ⟨ctx, m, m', hMeq, hRed⟩, -⟩
  · exact h
  · exact (hNF ctx m hMeq ⟨m', hRed⟩).elim

end GTightNF

section GWeak

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef} {D_n : List ProcDef}

/-- Projected procedure bodies have distinct offer labels. -/
theorem projDefs_ndH (hDn : IsProjProcDefs F D D_n) : ∀ d ∈ D_n, Bisim.NdP d.body := by
  intro d hd
  obtain ⟨cd, -, hcd⟩ := (hDn.1 d).mp hd
  cases hcd with
  | mk _ _ _ _ hBody => exact Bisim.ProjChoreo.nd hBody

variable (F D D_n) in
/-- The weak bisimulation relation with handlers: `GBisim` (official term, `𝒩 ⇝* ⟦M⟧`) and
distinct offer labels throughout the network. -/
structure GRelNd (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : Choreo.Choreo) (N : Network.Network) :
    Prop where
  bisim : GBisim F D D_n Θ T M N
  nd : Bisim.NetNd N

theorem NetNd.silentStar (hDn : IsProjProcDefs F D D_n) {N N' : Network.Network}
    (h : Network.NetStepSilentStar (projCEffSigs F) D_n N N') (hN : Bisim.NetNd N) : Bisim.NetNd N' := by
  induction h with
  | refl => exact hN
  | step A B C hAB _ ih => exact ih (hN.step (projDefs_ndH hDn) ⟨_, hAB⟩)

/-- Official τ steps from `M` reach a normal form, the network untouched. -/
theorem grelNd_normalize (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo.Choreo} {N : Network.Network}
    (hR : GRelNd F D D_n Θ T M N) :
    ∃ M₀, ChoreoTauStar F D M M₀ ∧ NormalForm F D [] M₀ ∧ GRelNd F D D_n Θ T M₀ N := by
  obtain ⟨M₀, hτ, hNF, hB⟩ := gbisim_normalize hWFF hWFD hDn hWFFn hR.bisim
  exact ⟨M₀, hτ, hNF, hB, hR.nd⟩

/-- **Weak bisimulation, completeness half** (`thm:bisimulation`, first direction). -/
theorem weak_bisim_complete (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M M' : Choreo.Choreo} {N : Network.Network}
    {μ : Choreo.EvalLabel}
    (hR : GRelNd F D D_n Θ T M N) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    (μ = .tau ∧ GRelNd F D D_n Θ T M' N) ∨
      ∃ N₂ N'', Network.NetStepSilentStar (projCEffSigs F) D_n N N₂ ∧
        Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N'' ∧
        GRelNd F D D_n Θ T M' N'' := by
  rcases gbisim_complete hWFF hWFD hDn hWFFn hR.bisim hStep with ⟨hμ, hB⟩ | ⟨N₂, N'', h1, h2, hB⟩
  · exact Or.inl ⟨hμ, hB, hR.nd⟩
  · exact Or.inr ⟨N₂, N'', h1, h2, hB,
      (NetNd.silentStar hDn h1 hR.nd).step (projDefs_ndH hDn) ⟨_, h2⟩⟩

/-- **Weak bisimulation, soundness half** (`thm:bisimulation`, second direction), with no
premises: a network step is absorbed (silent) or matched by choreography τ steps and one
choreography step with the same label. -/
theorem weak_bisim_sound (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo.Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hR : GRelNd F D D_n Θ T M N)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N') :
    ∃ M₀, ChoreoTauStar F D M M₀ ∧
      ((μ = .silent ∧ GRelNd F D D_n Θ T M₀ N') ∨
      ∃ (μc : Choreo.EvalLabel) (M'' : Choreo.Choreo), μc.toNLabel = μ ∧
        Choreo.ChoreoStep F D [] M₀ μc M'' ∧ GRelNd F D D_n Θ T M'' N') := by
  obtain ⟨M₀, hτ, hNF, hR₀⟩ := grelNd_normalize hWFF hWFD hDn hWFFn hR
  have hNd' : Bisim.NetNd N' := hR.nd.step (projDefs_ndH hDn) ⟨_, hStep⟩
  refine ⟨M₀, hτ, ?_⟩
  rcases gbisim_sound hWFF hWFD hDn hWFFn hR₀.bisim hNF hStep
      (gbisim_step_typed hWFF hWFD hDn hWFFn hR₀.bisim hNF hStep)
      (fun r P hP => (hR.nd r P hP).offerNodup) with
    ⟨hμ, hB⟩ | ⟨μc, M'', hl, hO, hB⟩
  · exact Or.inl ⟨hμ, hB, hNd'⟩
  · exact Or.inr ⟨μc, M'', hl, hO, hB, hNd'⟩

/-- **Start**: the projection of a typed choreography is related to it. -/
theorem grelNd_init (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo.Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T []) (hN : Projection F D Θ M N) :
    GRelNd F D D_n Θ T M N :=
  ⟨gbisim_init hWFF hWFD hT hN, fun _ _ hP => Bisim.ProjChoreo.nd (hN.lookup_some hP).2⟩

/-- A network step keeps some choreography related. -/
theorem grelNd_step (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo.Choreo} {N N' : Network.Network}
    (hR : GRelNd F D D_n Θ T M N) (hStep : Bisim.NStep (projCEffSigs F) D_n N N') :
    ∃ M', GRelNd F D D_n Θ T M' N' := by
  obtain ⟨μ, hStep⟩ := hStep
  obtain ⟨M₀, -, h⟩ := weak_bisim_sound hWFF hWFD hDn hWFFn hR hStep
  rcases h with ⟨-, h⟩ | ⟨_, M'', -, -, h⟩
  exacts [⟨M₀, h⟩, ⟨M'', h⟩]

/-- **Deadlock freedom with handlers** (`thm:deadlock-freedom`).  If `⟦M₀⟧ →* N` and `N`
cannot step, every process of `N` is a value.  By soundness along the run, some official
term is related to `N`; normalized, it is a value (then every process silently reaches a
value, and being stuck, already is one) or it steps (then, at a normal form, the network
steps too: `successor_nf` and prophecy completeness). -/
theorem deadlock_freedom (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M₀ : Choreo.Choreo} {N₀ N : Network.Network}
    (hT : TypedC F D Θ [] M₀ T []) (hN₀ : Projection F D Θ M₀ N₀)
    (hReach : Relation.ReflTransGen (Bisim.NStep (projCEffSigs F) D_n) N₀ N)
    (hStuck : ∀ N', ¬ Bisim.NStep (projCEffSigs F) D_n N N') : Bisim.AllVal N := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hΓ : Choreo.WFTyCtx [] := by simp
  -- some choreography is related to `N`
  have hRel : ∃ M, GRelNd F D D_n Θ T M N := by
    clear hStuck
    induction hReach with
    | refl => exact ⟨_, grelNd_init hWFF hWFD hT hN₀⟩
    | tail _ hs ih =>
        obtain ⟨M, hR⟩ := ih
        exact grelNd_step hWFF hWFD hDn hWFFn hR hs
  obtain ⟨M, hR⟩ := hRel
  obtain ⟨M₁, -, hNF, hR₁⟩ := grelNd_normalize hWFF hWFD hDn hWFFn hR
  have hT₁ := hR₁.bisim.official.1
  -- `N` is related pointwise to the projection of `M₁`
  have hProjM : ∀ r ∈ Θ, ∃ Q, ProjChoreo F D r [] M₁ Q := by
    intro r hr
    cases hN : N.lookup r with
    | none => exact absurd ((hR₁.bisim.rel.1 r).mp hN) (not_not.mpr hr)
    | some P => obtain ⟨Q, hQ, -⟩ := hR₁.bisim.rel.2 r P hN; exact ⟨Q, hQ⟩
  obtain ⟨N₁, hN₁⟩ := Projection.exists Θ hProjM
  rcases Choreo.TypedC.progress F D hWFF hWFD M₁ T Θ hT₁ with ⟨V, rfl⟩ | ⟨M', μ, hStep⟩
  · -- a value: every process silently reaches a value, and being stuck, is one
    intro r P hP
    obtain ⟨Q, hQ, hc⟩ := hR₁.bisim.rel.2 r P hP
    cases hQ with
    | val _ _ w _ =>
        obtain ⟨S, hPS, hS⟩ := Bisim.silent_to_value hWFFn hWFDn hc
        rcases hPS.cases_head with h | ⟨Z, hZ, -⟩
        · exact h ▸ hS
        · exfalso
          cases hZ with
          | step R R' ctx _ hRed =>
              exact hStuck _ ⟨_, .tau r ctx R R' N hP hRed⟩
  · -- a step: at a normal form the projection takes it for real, so the network steps
    exfalso
    obtain ⟨N₂, hN₂⟩ := Projection.exists (M := M') Θ (fun r hr => by
      obtain ⟨Q, hQ⟩ := hProjM r hr
      exact proj_step_preserves hWFF hWFD (by simp) hDn.2.1 hT₁ hStep hQ)
    obtain ⟨N', hNS, hStar⟩ := successor_nf hWFF hWFD hDn hWFFn hR₁.bisim.official hNF hStep N₁ N₂ hN₁ hN₂
    have hTt := Choreo.ChoreoStep.preservation hWFF hWFD (by simp) _ _ _ hT₁ hStep
    have hTyN' := Prophecy.NetProphecyStar.typed_of_target hWFFn hWFDn hStar
      (Bisim.Projection.typed hWFF hWFD hDn hTt hN₂)
    obtain ⟨N₃, N'', hτ, hμ, -⟩ :=
      Prophecy.completeness hWFFn hWFDn (hR₁.bisim.rel.toStar hN₁) hNS hTyN'
    cases hτ with
    | refl => exact hStuck _ ⟨_, hμ⟩
    | step _ B _ hAB _ => exact hStuck _ ⟨_, hAB⟩

end GWeak

end Choreff
