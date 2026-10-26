import Choreff.Bisim.Typed

/-!
# The prophecy theorem for projections

`Prophecy.completeness` and `Prophecy.soundness` are stated for any network `𝒩₀` and carry
premises about it.  Taking `𝒩₀ = ⟦M⟧` for a closed, typed, effect-free choreography `M`, the
premises are discharged, which gives the paper's form of the theorem:

* `Prophecy.completeness_proj`: the real step's result is typed by `gbisim_step_typed`, at a
  normal form of `M` (which `⟦M⟧` also `⇝*`-reaches, by `projection_normal`);
* `Prophecy.soundness_proj`, for `M` in normal form: the step's result is typed (again
  `gbisim_step_typed`) and `⟦M⟧` is `SelectCoherent` (`g_selectCoherent`).  Distinct offer
  labels in `𝒩` remain a hypothesis.

The relation is pointwise at the projected types: process `r` at `Θ \ {r}` and `⟦T⟧_r`.
-/

namespace Choreff

open Choreo (Choreo)
open Network (TypedN ProcDef)

section ProphecyProj

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef} {D_n : List ProcDef}

/-- `𝒩 ⇝* ⟦M⟧` at the projected types. -/
abbrev ProjStar (F : List Choreo.CEffSig) (D_n : List ProcDef) (Θ : Choreo.PCtx) (T : Choreo.Ty)
    (N N₁ : Network.Network) : Prop :=
  Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
    (fun r => (projTy T r, projEffSet [] r)) N N₁

/-- **Prophecy theorem, completeness, for a projection** (`thm:prophecy-completeness`).
Let `M` be closed, typed and effect-free, and `𝒩 ⇝* ⟦M⟧`.  If `⟦M⟧ →μ 𝒩̃'`, then
`𝒩 →τ* →μ 𝒩' ⇝* 𝒩̃'`. -/
theorem Prophecy.completeness_proj (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (hDn : IsProjProcDefs F D D_n) (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N₁ Ñ : Network.Network}
    {lbl : Network.NLabel}
    (hT : Choreo.TypedC F D Θ [] M T []) (hV : Projection F D M N₁)
    (hRel : ProjStar F D_n Θ T N N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ lbl Ñ) :
    ∃ N₂ N', Network.NetStepSilentStar (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ lbl N' ∧ ProjStar F D_n Θ T N' Ñ := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  -- `⟦M⟧` is related to a normal form of `M`, at which every step's result is typed
  obtain ⟨M₀, -, hNF, hB₀⟩ := gbisim_normalize hWFF hWFD hDn hWFFn
    (gbisim_init (D_n := D_n) hWFF hWFD hT hV)
  exact Prophecy.completeness hWFFn hWFDn hRel hStep
    (gbisim_step_typed hWFF hWFD hDn hWFFn hB₀ hNF hStep)

/-- **Prophecy theorem, soundness, for a projection** (`thm:prophecy-soundness`).  Let `M`
be closed, typed, effect-free and in normal form, `𝒩 ⇝* ⟦M⟧`, and let the offers of `𝒩`
have distinct labels.  If `𝒩 →μ 𝒩'`, then `⟦M⟧ →μ̂ 𝒩̃'` with `𝒩' ⇝* 𝒩̃'`, where `→μ̂` is
one `μ` step, or none if `μ = τ`. -/
theorem Prophecy.soundness_proj (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (hDn : IsProjProcDefs F D D_n) (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N₁ N' : Network.Network}
    {lbl : Network.NLabel}
    (hT : Choreo.TypedC F D Θ [] M T []) (hNF : NormalForm F D [] M)
    (hV : Projection F D M N₁) (hRel : ProjStar F D_n Θ T N N₁)
    (hNodup : ∀ p, Prophecy.OfferNodup (N p))
    (hStep : Network.NetStep (projCEffSigs F) D_n N lbl N') :
    (lbl = .silent ∧ ProjStar F D_n Θ T N' N₁) ∨
      ∃ Ñ, Network.NetStep (projCEffSigs F) D_n N₁ lbl Ñ ∧ ProjStar F D_n Θ T N' Ñ := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hO := GOfficial.of_typed hWFF hWFD hT
  have hB : GBisim F D D_n Θ T M N := ⟨hO, GRel.pre hRel (GRel.ofProjection hV)⟩
  exact Prophecy.soundness hWFFn hWFDn hRel hStep
    (gbisim_step_typed hWFF hWFD hDn hWFFn hB hNF hStep) hNodup
    (g_selectCoherent hWFF hWFD hDn hWFFn hO hNF hV)

end ProphecyProj

end Choreff
