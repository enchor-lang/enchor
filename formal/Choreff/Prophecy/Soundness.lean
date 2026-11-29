import Choreff.Bisim.Typed

/-!
# The Prophecy Theorem, soundness

`Prophecy.soundness`: for a closed, typed, effect-free `M` in normal form and `𝒩 ⇝* ⟦M⟧`
(`ProjStar`) whose offers have distinct labels, a step `𝒩 →μ 𝒩'` is matched by
`⟦M⟧ →μ̂ 𝒩̃'` with `𝒩' ⇝* 𝒩̃'`.

It is `net_soundness` (`Soundness/Net.lean`, for any network) with two of its premises
discharged: the step's result is typed (`TypedRel.step_typed`) and `⟦M⟧` is `SelectCoherent`
(`proj_selectCoherent`).  That uses the projection lemmas, which is why this file comes after
`Bisim/`.
-/

namespace Choreff

open Choreo (CExp)
open Network (TypedN ProcDef)

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {𝔻n : List ProcDef}

/-- **Prophecy Theorem, soundness** (Theorem 5).  Let `M`
be closed, typed, effect-free and in normal form, `𝒩 ⇝* ⟦M⟧`, and let the offers of `𝒩`
have distinct labels.  If `𝒩 →μ 𝒩'`, then `⟦M⟧ →μ̂ 𝒩̃'` with `𝒩' ⇝* 𝒩̃'`, where `→μ̂` is
one `μ` step, or none if `μ = τ`. -/
theorem Prophecy.soundness (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n) (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {τ : Choreo.Ty} {M : CExp} {𝒩 𝒩₁ 𝒩' : Network.Network}
    {μ : Observable}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ [] M τ ∅) (hNF : NormalForm 𝔽 𝔻 [] M)
    (hProj : Projection 𝔽 𝔻 M 𝒩₁) (hRel : ProjStar 𝔽 𝔻n Θ τ 𝒩 𝒩₁)
    (hNodup : ∀ p, Prophecy.OfferNodup (𝒩 p))
    (hStep : Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩 μ 𝒩') :
    (μ = .tau ∧ ProjStar 𝔽 𝔻n Θ τ 𝒩' 𝒩₁) ∨
      ∃ Ñ, Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₁ μ Ñ ∧ ProjStar 𝔽 𝔻n Θ τ 𝒩' Ñ := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hB : TypedRel 𝔽 𝔻 𝔻n Θ τ M 𝒩 := ⟨hT, ProjRel.pre hRel (ProjRel.ofProjection hProj)⟩
  exact Prophecy.net_soundness hWFFn hWFDn hRel hStep
    (TypedRel.step_typed hWFF hWFD hDn hWFFn hB hNF hStep) hNodup
    (proj_selectCoherent hWFF hWFD hDn hWFFn hT hNF hProj)

end Choreff
