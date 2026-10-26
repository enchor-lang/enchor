import Choreff.Bisim.Decomp
import Choreff.Projection.CompletenessTyped

/-!
# The relation

`GOfficial`, `GRel` (`𝒩 ⇝* ⟦M⟧`), and `global_simulation` (the completeness half).
-/

namespace Choreff
open Choreo (ChoreoRed pnChoreo pnVal pnTy EvalCtx AnsCtx TypedC Steppable SpineTight)
open Choreo (Choreo)
open Network (Proc Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

section Core
variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}

variable (F D) in
/-- The official state: typed, and tight on the evaluation spine at every process.
Handlers allowed. -/
def GOfficial (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo.Choreo) : Prop :=
  Choreo.TypedC F D Θ [] M T ē ∧ ∀ r, Choreo.SpineTight r [] M

variable (F D D_n) in
/-- **One** term for every process: each process `⇝*`-reaches its projection of `M`. -/
def GRel (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo.Choreo)
    (N : Network.Network) : Prop :=
  ∀ r, ∃ Q, ProjChoreo F D r [] M Q ∧
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffSet ē r) (N r) Q

theorem GRel.pre {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo}
    {N N' : Network.Network}
    (hS : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffSet ē r)) N N')
    (h : GRel F D D_n Θ T ē M N') : GRel F D D_n Θ T ē M N := fun r => by
  obtain ⟨Q, hQ, hc'⟩ := h r
  exact ⟨Q, hQ, (hS r).append hc'⟩

/-- pn-tight: a typed choreography is official. -/
theorem GOfficial.of_typed (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    (hT : TypedC F D Θ [] M T ē) : GOfficial F D Θ T ē M :=
  ⟨hT, fun r => Choreo.TypedC.spineTight hWFF hWFD hT r⟩

/-- The projection network is related to its choreography. -/
theorem GRel.ofProjection {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N₁ : Network.Network} (hV : Projection F D M N₁) :
    GRel F D D_n Θ T ē M N₁ :=
  fun r => ⟨N₁ r, hV r, .refl _⟩

/-- A related network `⇝*`-reaches the projection network, pointwise. -/
theorem GRel.toStar {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N N₁ : Network.Network} (hR : GRel F D D_n Θ T ē M N)
    (hV : Projection F D M N₁) :
    Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffSet ē r)) N N₁ := by
  intro r
  obtain ⟨Q, hQ, hc⟩ := hR r
  obtain rfl := ProjChoreo.inj_eq hQ (hV r)
  exact hc

/-- A related official term has a projection network. -/
theorem GRel.projection {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N : Network.Network} (hR : GRel F D D_n Θ T ē M N) :
    ∃ N₁, Projection F D M N₁ :=
  Projection.exists (fun r => by obtain ⟨Q, hQ, -⟩ := hR r; exact ⟨Q, hQ⟩)

/-- **Start**: the projection of a typed choreography is related to it. -/
theorem GRel.init (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T ē) (hN : Projection F D M N) :
    GOfficial F D Θ T ē M ∧ GRel F D D_n Θ T ē M N :=
  ⟨GOfficial.of_typed hWFF hWFD hT, GRel.ofProjection hN⟩

/-- A `.norm` step keeps the relation, with the network untouched: every process's
projection `⇝*`-reaches the successor's (`projection_normal`). -/
theorem GRel.norm (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ctx : Choreo.EvalCtx} {m m' : Choreo}
    {N : Network.Network}
    (hT : TypedC F D Θ [] (ctx.fill m) T [])
    (hR : GRel F D D_n Θ T [] (ctx.fill m) N)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') :
    GRel F D D_n Θ T [] (ctx.fill m') N := by
  intro r
  obtain ⟨Q, hQ, hc⟩ := hR r
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hWFF hWFD hDn hT hRed hQ
  exact ⟨Q', hQ', hc.append (projection_normal hWFF hWFD (by simp) hT
    (.step [] ctx m m' _ hRed (.base _ _)) hQ hQ' hDn hWFFn)⟩

/-- Finish a matched step: `completeness` pushes the prophecy chain past it. -/
theorem gfinish (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M' : Choreo.Choreo}
    {N N₁ Ñ : Network.Network} {lbl : Network.NLabel}
    (hT' : Choreo.TypedC F D Θ [] M' T ē)
    (hRel : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffSet ē r)) N N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ lbl Ñ)
    (hPost : GRel F D D_n Θ T ē M' Ñ) :
    ∃ N₂ N', Network.NetStepSilentStar (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ lbl N' ∧ GRel F D D_n Θ T ē M' N' := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hTy : ∀ r, Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) [] (Ñ r)
      (projTy T r) (projEffSet ē r) := by
    intro r
    obtain ⟨Q, hQ, hc⟩ := hPost r
    exact hc.source_typed hWFFn hWFDn (by
      simpa [projCtx] using proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT' r Q hQ)
  obtain ⟨N₂, N', h1, h2, h3⟩ := Prophecy.completeness hWFFn hWFDn hRel hStep hTy
  exact ⟨N₂, N', h1, h2, GRel.pre (N' := Ñ) h3 hPost⟩

/-- **Weak simulation with one official term, handlers included.**  A step of the
official choreography is matched by `→τ* →μ` of the network (or by nothing, for a
`.norm` step), and the relation is re-established with the spine-re-tightened
successor. -/
theorem global_simulation (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    {μ : Choreo.EvalLabel} {N : Network.Network}
    (hM : GOfficial F D Θ T ē M) (hR : GRel F D D_n Θ T ē M N)
    (hStep : Choreo.ChoreoStep F D [] M μ M') :
    GOfficial F D Θ T ē M' ∧
    ((∃ N₂ N', Network.NetStepSilentStar (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N' ∧
      GRel F D D_n Θ T ē M' N') ∨
    (μ = .tau ∧ GRel F D D_n Θ T ē M' N)) := by
  have hT' := Choreo.ChoreoStep.preservation hWFF hWFD (by simp) M M' μ hM.1 hStep
  have hO'' := GOfficial.of_typed hWFF hWFD hT'
  refine ⟨hO'', ?_⟩
  -- the projections of `M` and of `M'`
  have hProjM : ∀ r, ∃ Q, ProjChoreo F D r [] M Q := fun r => by
    obtain ⟨Q, hQ, -⟩ := hR r; exact ⟨Q, hQ⟩
  obtain ⟨N₁, hN₁⟩ := Projection.exists hProjM
  obtain ⟨N₂', hN₂'⟩ := Projection.exists (M := M') (fun r => by
    obtain ⟨Q, hQ⟩ := hProjM r
    exact proj_step_preserves hWFF hWFD (by simp) hDn.2.1 hM.1 hStep hQ)
  -- the network is related to `⟦M⟧`
  have hRel := hR.toStar hN₁
  have hPost : GRel F D D_n Θ T ē M' N₂' := GRel.ofProjection hN₂'
  rcases projection_completeness_typed hWFF hWFD hDn hWFFn hM.1 hStep hN₁ hN₂' with
    ⟨Ñ, hNS, hStar⟩ | ⟨hτ, -, hStar⟩
  · exact Or.inl (gfinish hWFF hWFD hDn hWFFn hO''.1 hRel hNS (GRel.pre hStar hPost))
  · exact Or.inr ⟨hτ, GRel.pre hRel (GRel.pre hStar hPost)⟩

/-- A process that does not act: its projection `⇝*`-reaches the projection of the
re-tightened successor. -/
theorem g_passive (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {n n' : Choreo} {lbl : Choreo.CLabel} {r : PName} {Q : Proc}
    (hT : TypedC F D Θ [] (ctx.fill n) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) n lbl n')
    (hHole : r ∈ pnChoreo (ctx.boundVariables ++ []) n →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (Choreo.WFTyCtx (ctx.boundVariables ++ [])) →
        TypedC F D Θ' (ctx.boundVariables ++ []) n T' ē' →
        ProjChoreo F D r (ctx.boundVariables ++ []) n Q →
        ProjChoreo F D r (ctx.boundVariables ++ []) n' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffSet ē' r) Q Q')
    (hQ : ProjChoreo F D r [] (ctx.fill n) Q) :
    ∃ Q'', ProjChoreo F D r [] (ctx.fill n') Q'' ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffSet ē r) Q Q'' := by
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hWFF hWFD hDn hT hRed hQ
  have h1 := proj_proc_passive hWFF hWFD hDn hWFFn (by simp) hT hRed trivial hHole hQ hQ'
  exact ⟨Q', hQ', by simpa [projCtx] using h1⟩

/-- A process that acts: one real step, then `⇝*` to the projection of the
re-tightened successor. -/
theorem g_active (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {n n' : Choreo} {lbl : Choreo.CLabel} {r : PName} {Q : Proc} {μ : Network.PLabel}
    (hT : TypedC F D Θ [] (ctx.fill n) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) n lbl n')
    (hStp : Choreo.SteppableA r [] ctx) (hrm : r ∈ pnChoreo (ctx.boundVariables ++ []) n)
    (hBase : ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (Choreo.WFTyCtx (ctx.boundVariables ++ [])) →
        TypedC F D Θ' (ctx.boundVariables ++ []) n T' ē' →
        ProjChoreo F D r (ctx.boundVariables ++ []) n Q →
        ProjChoreo F D r (ctx.boundVariables ++ []) n' Q' →
        ∃ X, Network.ProcStep (projCEffSigs F) D_n Q μ X ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
            (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffSet ē' r) X Q')
    (hQ : ProjChoreo F D r [] (ctx.fill n) Q) :
    ∃ Y Q'', Network.ProcStep (projCEffSigs F) D_n Q μ Y ∧
      ProjChoreo F D r [] (ctx.fill n') Q'' ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffSet ē r) Y Q'' := by
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hWFF hWFD hDn hT hRed hQ
  obtain ⟨Y, hY, h1⟩ := proj_ctx_lift_step hWFF hWFD hDn hWFFn ctx (by simp) hT hRed trivial hStp hrm hBase hQ hQ'
  exact ⟨Y, Q', hY, hQ', by simpa [projCtx] using h1⟩

end Core

end Choreff
