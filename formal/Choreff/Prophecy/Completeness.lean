import Choreff.Bisim.Typed

/-!
# The Prophecy Theorem, completeness

`Prophecy.completeness`: for a closed, typed, effect-free `M` and `𝒩 ⇝* ⟦M⟧` (`ProjStar`,
pointwise at the projected types), a step `⟦M⟧ →μ 𝒩̃'` is matched by `𝒩 →τ* →μ 𝒩' ⇝* 𝒩̃'`.

It is `net_completeness` (`Completeness/Net.lean`, for any network) with its premise
discharged: the step's result is typed by `TypedRel.step_typed`, at a normal form of `M`.
That uses the projection lemmas, which is why this file comes after `Bisim/`.
-/

namespace Choreff

open Choreo (CExp)
open Network (TypedN ProcDef)

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {𝔻n : List ProcDef}

/-- **Prophecy Theorem, completeness** (Theorem 5).
Let `M` be closed, typed and effect-free, and `𝒩 ⇝* ⟦M⟧`.  If `⟦M⟧ →μ 𝒩̃'`, then
`𝒩 →τ* →μ 𝒩' ⇝* 𝒩̃'`. -/
theorem Prophecy.completeness (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n) (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {τ : Choreo.Ty} {M : CExp} {𝒩 𝒩₁ Ñ : Network.Network}
    {μ : Observable}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ [] M τ ∅) (hProj : Projection 𝔽 𝔻 M 𝒩₁)
    (hRel : ProjStar 𝔽 𝔻n Θ τ 𝒩 𝒩₁)
    (hStep : Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₁ μ Ñ) :
    ∃ 𝒩₂ 𝒩', Network.NetTauStar (projCEffSigs 𝔽) 𝔻n 𝒩 𝒩₂ ∧
      Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₂ μ 𝒩' ∧ ProjStar 𝔽 𝔻n Θ τ 𝒩' Ñ := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  -- `⟦M⟧` is related to a normal form of `M`, at which every step's result is typed
  obtain ⟨M₀, -, hNF, hB₀⟩ := TypedRel.normalize hWFF hWFD hDn hWFFn
    (TypedRel.init (𝔻n := 𝔻n) hT hProj)
  exact Prophecy.net_completeness hWFFn hWFDn hRel hStep
    (TypedRel.step_typed hWFF hWFD hDn hWFFn hB₀ hNF hStep)

end Choreff
