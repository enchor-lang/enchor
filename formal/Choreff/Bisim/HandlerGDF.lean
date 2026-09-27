import Choreff.Bisim.HandlerGTyped
import Choreff.DF.DeadlockFreedom

/-!
# The weak bisimulation and deadlock freedom, with handlers (branch `handler-muoffer`)

`appendices.tex`'s `thm:bisimulation` and `thm:deadlock-freedom`, for plain `GRel`
(`𝒩 ⇝* ⟦M⟧` pointwise), with no side conditions left:

* `GRelH M N`: `M` is official (typed, spine-tight), `N ⇝* ⟦M⟧`, and every offer label in
  `N` is distinct (`DF.NetNd`, which holds of projections and is preserved by every
  network step).
* **`gbisimH_weak_complete`**: a choreography step `M →μ M'` is matched by `N →τ* →μ N''`
  (or, for a `.norm` step, by nothing), related at the re-tightened tight successor.
* **`gbisimH_weak_sound`**: a network step `N →μ N'` is matched by official τ steps and then
  (unless it is silent and absorbed) one official `μ` step — `net_soundness`'s premises are
  discharged: typed results by `gbisimH_step_typed`, distinct labels by `NetNd`.
* **`deadlock_freedom_h`**: if `⟦M₀⟧ →* N` and `N` cannot step, every process of `N` is a
  value — by soundness along the run, normalization, progress of the choreography, and
  completeness at a normal form (`tight_successor_nf`: there a choreography step is a
  real step of the projection, never a `.norm` step).

The official step is a choreography step followed by spine re-tightening, at the tight
successor for an early return (`OStepH`).
-/

namespace Choreff

open Choreo (ChoreoRed TypedC pnChoreo pnVal pnTy)
open Network (TypedN ProcDef NetStep)

section GTightNF

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

open Network

/-- **At a normal form, every step of an official term has a matched tight successor that
the projection takes for real** (`tight_successor` without its `.norm` alternative). -/
theorem tight_successor_nf (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    {μ : Choreo.EvalLabel}
    (hM : GOfficial F D Θ T ē M) (hNF : normalForm F D [] M)
    (hStep : Choreo.ChoreoStep F D [] M μ M') :
    ∃ Mt, TightSucc M M' Mt ∧ Choreo.TypedC F D Θ [] Mt T ē ∧
      (∀ r Q, ProjChoreo F D hWFF hWFD r [] M Q → ∃ Q', ProjChoreo F D hWFF hWFD r [] Mt Q') ∧
      ∀ N₁ N₂, Projection F D hWFF hWFD Θ M N₁ → Projection F D hWFF hWFD Θ Mt N₂ →
        ∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
          Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
            (fun r => (projTy T r, projEffRow ē r)) N' N₂ := by
  have hps : pnChoreo [] M ⊆ Θ := (Choreo.lem_pn_in_pctx hWFF hWFD hM.1).1
  have hT' := Choreo.thm_preservation hWFF hWFD (by simp) M M' μ hM.1 hStep
  have plain : (∀ N₁ N₂, Projection F D hWFF hWFD Θ M N₁ → Projection F D hWFF hWFD Θ M' N₂ →
      ∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
        Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
          (fun r => (projTy T r, projEffRow ē r)) N' N₂) →
      ∃ Mt, TightSucc M M' Mt ∧ Choreo.TypedC F D Θ [] Mt T ē ∧
        (∀ r Q, ProjChoreo F D hWFF hWFD r [] M Q → ∃ Q', ProjChoreo F D hWFF hWFD r [] Mt Q') ∧
        ∀ N₁ N₂, Projection F D hWFF hWFD Θ M N₁ → Projection F D hWFF hWFD Θ Mt N₂ →
          ∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
            Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
              (fun r => (projTy T r, projEffRow ē r)) N' N₂ :=
    fun hC => ⟨M', Or.inl rfl, hT',
      fun r Q hQ => proj_step_preserves (by simp) hDn.2.1 hM.1 hStep hQ, hC⟩
  have tc := fun ctx m r (h : M = Choreo.EvalCtx.fill ctx m) =>
    (Choreo.SpineTight.fill r ctx [] m (h ▸ hM.2 r)).1
  cases hStep with
  | tau p qs ctx m m' hRed hp hStp =>
      by_cases hRT : RetTightHole (ctx.boundVariables ++ []) m (.parts qs) m'
      · exact plain (fun N₁ N₂ h1 h2 => (projection_completeness_red hDn hWFFn hM.1 hRed hRT
          ⟨p, hp, hStp.toA (tc ctx m p rfl)⟩ (by simp) h1 h2 hps))
      · -- a `retEarly` step whose result is slack: use the tight successor
        simp only [RetTightHole, not_forall] at hRT
        obtain ⟨hd, m0, rfl, rfl, hCond, hlbl, -⟩ := hRT
        injection hlbl with hq
        subst hq
        have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
        have hHT := Choreo.retEarly_tight_holeTyped hWFF hWFD (G := ctx.boundVariables ++ []) hCond
        have hTt := Choreo.fill_holeTyped hWFF hWFD hΓ ctx hM.1 hHT
        refine ⟨_, Or.inr ⟨ctx, hd, m0, rfl, rfl, rfl⟩, hTt, ?_,
          fun N₁ N₂ h1 h2 => (by
            obtain ⟨P, Y, hl, hs, hc⟩ := projection_completeness_retEarly hDn hWFFn hM.1 hCond hp
              (hStp.toA (tc ctx _ p rfl)) h1 h2 hps
            exact ⟨_, NetStep.of_procStep_at hl hs, hc⟩)⟩
        intro r Q hQ
        obtain ⟨Qh, hQh⟩ := proj_evalCtx_hole ctx hΓ hM.1 hQ
        obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hM.1
        have hΓ' : ∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t := by
          intro t ht
          rcases List.mem_append.mp ht with h | h
          exacts [hbvNd t h, by simp at h]
        have hRedE := Choreo.ChoreoRed.retEarly (F := F) (D := D) hd m0 hCond
        obtain ⟨Ql, hQl⟩ := (proj_red_preserves hΓ' hDn.2.1 hTm hRedE hQh).1
        have hTl := Choreo.lem_preservationSmall F D hWFF hWFD hΓ' _ _ _ hTm hRedE
        obtain ⟨Qt, hQt⟩ := proj_letIn_eraseAll_exists hΓ' hTl
          (Choreo.absentOf (ctx.boundVariables ++ []) hd m0)
          (fun q hq => by simpa [Choreo.absentOf] using (List.mem_filter.mp hq).2) hQl
        exact (proj_evalCtx_congr ctx hΓ hM.1 hQ hQt (pn_retEarly_tight_sub _)).1
  | com p q ctx m m' hRed hSp hSq =>
      exact plain (fun N₁ N₂ h1 h2 => (projection_completeness_red hDn hWFFn hM.1 hRed
        (fun _ _ _ _ _ hl => by cases hl)
        ⟨hSp.toA (tc ctx m p rfl), hSq.toA (tc ctx m q rfl)⟩ (by simp) h1 h2 hps))
  | sel p q l ctx m m' hRed hSp hSq =>
      exact plain (fun N₁ N₂ h1 h2 => (projection_completeness_red hDn hWFFn hM.1 hRed
        (fun _ _ _ _ _ hl => by cases hl)
        ⟨hSp.toA (tc ctx m p rfl), hSq.toA (tc ctx m q rfl)⟩ (by simp) h1 h2 hps))
  | tau_norm p ctx m m' hRed =>
      -- no `.norm` redex in a normal form
      exact (hNF ctx m rfl ⟨m', hRed⟩).elim

end GTightNF

section GWeak

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- Projected procedure bodies have distinct offer labels. -/
theorem projDefs_ndH (hDn : IsProjProcDefs F D hWFF hWFD D_n) : ∀ d ∈ D_n, DF.NdP d.body := by
  intro d hd
  obtain ⟨cd, -, hcd⟩ := (hDn.1 d).mp hd
  cases hcd with
  | mk _ _ _ _ hBody => exact DF.ProjChoreo.nd hBody

variable (F D hWFF hWFD D_n) in
/-- The weak bisimulation relation with handlers: `GBisimH` (official term, `𝒩 ⇝* ⟦M⟧`) and
distinct offer labels throughout the network. -/
structure GRelH (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : Choreo.Choreo) (N : Network.Network) :
    Prop where
  bisim : GBisimH F D hWFF hWFD D_n Θ T M N
  nd : DF.NetNd N

theorem NetNd.silentStar (hDn : IsProjProcDefs F D hWFF hWFD D_n) {N N' : Network.Network}
    (h : Network.NetStepSilent_Star (projCEffSigs F) D_n N N') (hN : DF.NetNd N) : DF.NetNd N' := by
  induction h with
  | refl => exact hN
  | step A B C hAB _ ih => exact ih (hN.step (projDefs_ndH hDn) ⟨_, hAB⟩)

/-- Official τ steps from `M` reach a normal form, the network untouched. -/
theorem grelH_normalize (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo.Choreo} {N : Network.Network}
    (hR : GRelH F D hWFF hWFD D_n Θ T M N) :
    ∃ M₀, OTauStarH F D Θ M M₀ ∧ normalForm F D [] M₀ ∧ GRelH F D hWFF hWFD D_n Θ T M₀ N := by
  obtain ⟨M₀, hτ, hNF, hB⟩ := gbisimH_normalize hDn hWFFn hR.bisim
  exact ⟨M₀, hτ, hNF, hB, hR.nd⟩

/-- **Weak bisimulation, completeness half** (`thm:bisimulation`, first direction). -/
theorem gbisimH_weak_complete (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M M' : Choreo.Choreo} {N : Network.Network}
    {μ : Choreo.EvalLabel}
    (hR : GRelH F D hWFF hWFD D_n Θ T M N) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    ∃ Mt, TightSucc M M' Mt ∧
      ((μ = .tau ∧ GRelH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList Mt) N) ∨
      ∃ N₂ N'', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
        Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N'' ∧
        GRelH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList Mt) N'') := by
  obtain ⟨Mt, hS, h⟩ := gbisimH_complete hDn hWFFn hR.bisim hStep
  refine ⟨Mt, hS, ?_⟩
  rcases h with ⟨hμ, hB⟩ | ⟨N₂, N'', h1, h2, hB⟩
  · exact Or.inl ⟨hμ, hB, hR.nd⟩
  · exact Or.inr ⟨N₂, N'', h1, h2, hB,
      (NetNd.silentStar hDn h1 hR.nd).step (projDefs_ndH hDn) ⟨_, h2⟩⟩

/-- **Weak bisimulation, soundness half** (`thm:bisimulation`, second direction), with no
premises: a network step is absorbed (silent) or matched by official τ steps and one
official step with the same label. -/
theorem gbisimH_weak_sound (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo.Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hR : GRelH F D hWFF hWFD D_n Θ T M N)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N') :
    ∃ M₀, OTauStarH F D Θ M M₀ ∧
      ((μ = .silent ∧ GRelH F D hWFF hWFD D_n Θ T M₀ N') ∨
      ∃ (μc : Choreo.EvalLabel) (M'' : Choreo.Choreo), μc.toNLabel = μ ∧
        OStepH F D Θ M₀ μc M'' ∧ GRelH F D hWFF hWFD D_n Θ T M'' N') := by
  obtain ⟨M₀, hτ, hNF, hR₀⟩ := grelH_normalize hDn hWFFn hR
  have hNd' : DF.NetNd N' := hR.nd.step (projDefs_ndH hDn) ⟨_, hStep⟩
  refine ⟨M₀, hτ, ?_⟩
  rcases gbisimH_sound hDn hWFFn hR₀.bisim hNF hStep
      (gbisimH_step_typed hDn hWFFn hR₀.bisim hNF hStep)
      (fun r P hP => (hR.nd r P hP).offerNodup) with
    ⟨hμ, hB⟩ | ⟨μc, M'', hl, hO, hB⟩
  · exact Or.inl ⟨hμ, hB, hNd'⟩
  · exact Or.inr ⟨μc, M'', hl, hO, hB, hNd'⟩

/-- **Start**: the projection of a typed choreography is related to its official form. -/
theorem grelH_init (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo.Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T []) (hN : Projection F D hWFF hWFD Θ M N) :
    GRelH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M) N :=
  ⟨gbisimH_init hDn hWFFn hT hN, fun p P hP => DF.ProjChoreo.nd (hN.lookup_some hP).2⟩

/-- A network step keeps some official term related. -/
theorem grelH_step (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo.Choreo} {N N' : Network.Network}
    (hR : GRelH F D hWFF hWFD D_n Θ T M N) (hStep : DF.NStep (projCEffSigs F) D_n N N') :
    ∃ M', GRelH F D hWFF hWFD D_n Θ T M' N' := by
  obtain ⟨μ, hStep⟩ := hStep
  obtain ⟨M₀, -, h⟩ := gbisimH_weak_sound hDn hWFFn hR hStep
  rcases h with ⟨-, h⟩ | ⟨_, M'', -, -, h⟩
  exacts [⟨M₀, h⟩, ⟨M'', h⟩]

/-- **Deadlock freedom with handlers** (`thm:deadlock-freedom`).  If `⟦M₀⟧ →* N` and `N`
cannot step, every process of `N` is a value.  By soundness along the run, some official
term is related to `N`; normalized, it is a value (then every process silently reaches a
value, and being stuck, already is one) or it steps (then, at a normal form, the network
steps too: `tight_successor_nf` and prophecy completeness). -/
theorem deadlock_freedom_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M₀ : Choreo.Choreo} {N₀ N : Network.Network}
    (hT : TypedC F D Θ [] M₀ T []) (hN₀ : Projection F D hWFF hWFD Θ M₀ N₀)
    (hReach : Relation.ReflTransGen (DF.NStep (projCEffSigs F) D_n) N₀ N)
    (hStuck : ∀ N', ¬ DF.NStep (projCEffSigs F) D_n N N') : DF.AllVal N := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  -- some official term is related to `N`
  have hRel : ∃ M, GRelH F D hWFF hWFD D_n Θ T M N := by
    clear hStuck
    induction hReach with
    | refl => exact ⟨_, grelH_init hDn hWFFn hT hN₀⟩
    | tail _ hs ih =>
        obtain ⟨M, hR⟩ := ih
        exact grelH_step hDn hWFFn hR hs
  obtain ⟨M, hR⟩ := hRel
  obtain ⟨M₁, -, hNF, hR₁⟩ := grelH_normalize hDn hWFFn hR
  have hT₁ := hR₁.bisim.official.1
  -- `N` is related pointwise to the projection of `M₁`
  have hProjM : ∀ r ∈ Θ, ∃ Q, ProjChoreo F D hWFF hWFD r [] M₁ Q := by
    intro r hr
    cases hN : N.lookup r with
    | none => exact absurd ((hR₁.bisim.rel.1 r).mp hN) (not_not.mpr hr)
    | some P => obtain ⟨Q, hQ, -⟩ := hR₁.bisim.rel.2 r P hN; exact ⟨Q, hQ⟩
  obtain ⟨N₁, hN₁⟩ := Projection.exists Θ hProjM
  rcases Choreo.thm_progress F D hWFF hWFD M₁ T Θ hT₁ with ⟨V, rfl⟩ | ⟨M', μ, hStep⟩
  · -- a value: every process silently reaches a value, and being stuck, is one
    intro r P hP
    obtain ⟨Q, hQ, hc⟩ := hR₁.bisim.rel.2 r P hP
    cases hQ with
    | val _ _ w _ =>
        obtain ⟨S, hPS, hS⟩ := DF.silent_to_value hWFFn hWFDn hc
        rcases hPS.cases_head with h | ⟨Z, hZ, -⟩
        · exact h ▸ hS
        · exfalso
          cases hZ with
          | step R R' ctx _ hRed =>
              exact hStuck _ ⟨_, .tau r ctx R R' N hP hRed⟩
  · -- a step: at a normal form the projection takes it for real, so the network steps
    exfalso
    obtain ⟨Mt, -, hTt, hProj, hComp⟩ := tight_successor_nf hDn hWFFn hR₁.bisim.official hNF hStep
    obtain ⟨N₂, hN₂⟩ := Projection.exists (M := Mt) Θ (fun r hr => by
      obtain ⟨Q, hQ⟩ := hProjM r hr
      exact hProj r Q hQ)
    obtain ⟨N', hNS, hStar⟩ := hComp N₁ N₂ hN₁ hN₂
    have hTyN' := Prophecy.NetProphecyStar.typed_of_target hWFFn hWFDn hStar
      (DF.Projection.typed hDn hTt hN₂)
    obtain ⟨N₃, N'', hτ, hμ, -⟩ :=
      Prophecy.net_completeness hWFFn hWFDn (hR₁.bisim.rel.toStar hN₁) hNS hTyN'
    cases hτ with
    | refl => exact hStuck _ ⟨_, hμ⟩
    | step _ B _ hAB _ => exact hStuck _ ⟨_, hAB⟩

end GWeak

end Choreff
