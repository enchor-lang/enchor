import EnChor.Bisim.Bisimulation

/-!
# Deadlock freedom

Theorem 8: if `⟦M₀⟧ →* 𝒩` and `𝒩` cannot step, every
process of `𝒩` is a value — by soundness along the run (`weak_bisim_sound`), normalization,
progress of the choreography, and completeness at a normal form (`successor_nf`: there a
choreography step is a real step of the projection, never a `.ε` step).
-/

namespace EnChor

open Choreo (ChoreoRed TypedC pnCExp pnVal pnTy)
open Network (TypedN ProcDef NetStep)

section NF

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {𝔻n : List ProcDef}

open Network

/-- **At a normal form, the projection takes every choreography step for real**
(`projection_completeness` without its `.ε` alternative). -/
theorem successor_nf (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet} {M M' : Choreo.CExp}
    {μ : Observable}
    (hM : Choreo.TypedC 𝔽 𝔻 Θ [] M T ē) (hNF : NormalForm 𝔽 𝔻 [] M)
    (hStep : Choreo.ChoreoStep 𝔽 𝔻 [] M μ M') :
    ∀ 𝒩₁ 𝒩₂, Projection 𝔽 𝔻 M 𝒩₁ → Projection 𝔽 𝔻 M' 𝒩₂ →
      ∃ 𝒩', Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₁ μ 𝒩' ∧
        Prophecy.NetProphecyStar (projCEffSigs 𝔽) 𝔻n (fun r => Θ \ {r})
          (fun r => (projTy T r, projEffSet ē r)) 𝒩' 𝒩₂ := by
  intro 𝒩₁ 𝒩₂ h1 h2
  rcases projection_completeness hWFF hWFD hDn hWFFn hM hStep h1 h2 with
    h | ⟨-, ⟨ℰ, m, m', hMeq, -, hRed⟩, -⟩
  · exact h
  · exact (hNF ℰ m hMeq ⟨m', hRed⟩).elim

end NF

section Weak

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {𝔻n : List ProcDef}

/-- **Deadlock freedom** (Theorem 8).  If `⟦M₀⟧ →* 𝒩` and `𝒩`
cannot step, every process of `𝒩` is a value.  By soundness along the run, some typed
choreography is related to `𝒩`; normalized, it is a value (then every process silently reaches a
value, and being stuck, already is one) or it steps (then, at a normal form, the network
steps too: `successor_nf` and prophecy completeness). -/
theorem deadlock_freedom (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {τ : Choreo.Ty} {M₀ : Choreo.CExp} {𝒩₀ 𝒩 : Network.Network}
    (hT : TypedC 𝔽 𝔻 Θ [] M₀ τ ∅) (hN₀ : Projection 𝔽 𝔻 M₀ 𝒩₀)
    (hReach : Relation.ReflTransGen (Bisim.NetStepAny (projCEffSigs 𝔽) 𝔻n) 𝒩₀ 𝒩)
    (hStuck : ∀ 𝒩', ¬ Bisim.NetStepAny (projCEffSigs 𝔽) 𝔻n 𝒩 𝒩') : Bisim.NetValues 𝒩 := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hΓ : Choreo.WFTyCtx [] := by simp
  -- some choreography is related to `𝒩`
  have hRel : ∃ M, BisimRel 𝔽 𝔻 𝔻n Θ τ M 𝒩 := by
    clear hStuck
    induction hReach with
    | refl => exact ⟨_, TypedRel.init hT hN₀, fun r => Bisim.ProjCExp.nd (hN₀ r)⟩
    | tail _ hs ih =>
        -- a network step keeps some choreography related
        obtain ⟨M, hR⟩ := ih
        obtain ⟨μ, hs⟩ := hs
        obtain ⟨M₀, -, h⟩ := weak_bisim_sound hWFF hWFD hDn hWFFn hR hs
        rcases h with ⟨-, h⟩ | ⟨M'', -, h⟩
        exacts [⟨M₀, h⟩, ⟨M'', h⟩]
  obtain ⟨M, hR⟩ := hRel
  obtain ⟨M₁, -, hNF, hB₁⟩ := TypedRel.normalize hWFF hWFD hDn hWFFn hR.typedRel
  have hT₁ := hB₁.typed
  -- `𝒩` is related pointwise to the projection of `M₁`
  have hProjM : ∀ r, ∃ Q, ProjCExp 𝔽 𝔻 r [] M₁ Q := fun r => by
    obtain ⟨Q, hQ, -⟩ := hB₁.rel r; exact ⟨Q, hQ⟩
  obtain ⟨𝒩₁, hN₁⟩ := Projection.exists hProjM
  rcases Choreo.TypedC.progress 𝔽 𝔻 hWFF hWFD M₁ τ Θ hT₁ with ⟨V, rfl⟩ | ⟨M', μ, hStep⟩
  · -- a value: every process silently reaches a value, and being stuck, is one
    intro r
    obtain ⟨Q, hQ, hc⟩ := hB₁.rel r
    generalize hP : 𝒩 r = P at hc
    cases hQ with
    | val _ _ w _ =>
        obtain ⟨S, hPS, hS⟩ := Bisim.silent_to_value hWFFn hWFDn hc
        rcases hPS.cases_head with h | ⟨Z, hZ, -⟩
        · exact h ▸ hS
        · exfalso
          cases hZ with
          | step R R' ℰ _ hRed =>
              exact hStuck _ ⟨_, .tau r ℰ R R' 𝒩 hP hRed⟩
  · -- a step: at a normal form the projection takes it for real, so the network steps
    exfalso
    obtain ⟨𝒩₂, hN₂⟩ := Projection.exists (M := M') (fun r => by
      obtain ⟨Q, hQ⟩ := hProjM r
      exact proj_step_preserves hWFF hWFD (by simp) hDn.2.1 hT₁ hStep hQ)
    obtain ⟨𝒩', hNS, -⟩ := successor_nf hWFF hWFD hDn hWFFn hB₁.typed hNF hStep 𝒩₁ 𝒩₂ hN₁ hN₂
    obtain ⟨𝒩₃, 𝒩'', hτ, hμ, -⟩ :=
      Prophecy.completeness hWFF hWFD hDn hWFFn hT₁ hN₁ (hB₁.rel.toStar hN₁) hNS
    rcases hτ.cases_head with rfl | ⟨_, hAB, _⟩
    · exact hStuck _ ⟨_, hμ⟩
    · exact hStuck _ ⟨_, hAB⟩

end Weak

end EnChor
