import Choreff.Choreo.PnTight
import Choreff.Projection.Completeness

/-!
# pn-tight: the tightness premises of projection completeness are free

With pn-tight typing (`docs/PN_TIGHT.md`, `docs/history/PN_TIGHT_PORT.md`), every typed choreography is tight
(`Choreo.TypedC.tightC`), and a `retEarly` step's result `let` is already tight
(`Choreo.retEarly_absent_not_in_retTy`).  So `projection_completeness`'s two
tightness premises are discharged from typing alone, and the step's own successor is
the one the network reaches: no re-tightening, no tight successor.
-/

namespace Choreff

open Choreo (pnChoreo ChoreoRed)

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List Network.ProcDef}

/-- Every step of a typed choreography satisfies `StepRetTight`. -/
theorem stepRetTight_of_typed (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    (hT : Choreo.TypedC F D Θ [] M T ē) : StepRetTight M M' := by
  intro ctx m m' lbl hM _ h m0 hm _ _ _ s _ hs
  subst hM hm
  obtain ⟨_, _, _, _, hHole, hBv⟩ :=
    Choreo.TypedC.decompose_fill hWFF hWFD (by simp) hT
  exact Choreo.retEarly_absent_not_in_retTy hWFF hWFD
    (by simpa using hBv) hHole hs

/-- **Projection completeness, premise-free for typed choreographies.** -/
theorem projection_completeness_typed (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M₁ M₂ : Choreo.Choreo}
    {μ : Choreo.EvalLabel} {ps : Finset PName} {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] M₁ T ē) (hStep : Choreo.ChoreoStep F D [] M₁ μ M₂)
    (hN₁ : Projection F D hWFF hWFD ps M₁ N₁) (hN₂ : Projection F D hWFF hWFD ps M₂ N₂)
    (hps : pnChoreo [] M₁ ⊆ ps) :
    (∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N' N₂) ∨
    (μ = .tau ∧
      (∃ (ctx : Choreo.EvalCtx) (m m' : Choreo.Choreo),
        M₁ = ctx.fill m ∧ ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N₁ N₂) :=
  projection_completeness hDn hWFFn hT hStep hN₁ hN₂ hps
    (Choreo.TypedC.tightC hWFF hWFD hT) (stepRetTight_of_typed hWFF hWFD hT)

end Choreff
