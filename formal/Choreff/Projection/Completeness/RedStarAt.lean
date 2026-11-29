import Choreff.Prophecy.Substitution

-- `RedStarAt`: prophecy reduction quantified over the typing indices, so that it
-- composes through congruence layers.

namespace Choreff

open Network (Exp Ty TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

variable {𝔽 : List EffSig} {𝔻 : List ProcDef} {Θ : Network.PCtx}

/-- "`X` reduces to `Y` by prophecy steps, at whatever indices `X` is typed at."
Quantifying over the indices is what makes this composable: each congruence step
re-derives the inner indices by inversion. -/
def RedStarAt (𝔽 : List EffSig) (𝔻 : List ProcDef) (Θ : Network.PCtx)
    (X Y : Exp) : Prop :=
  ∀ (Γ : Network.TyCtx) (τ : Ty) (ē : EffSet),
    TypedN 𝔽 𝔻 Θ Γ X τ ē → ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ ē X Y

theorem RedStarAt.rfl' (X : Exp) : RedStarAt 𝔽 𝔻 Θ X X := fun _ _ _ _ => .refl

theorem RedStarAt.trans (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {X Y Z : Exp} (h1 : RedStarAt 𝔽 𝔻 Θ X Y) (h2 : RedStarAt 𝔽 𝔻 Θ Y Z) :
    RedStarAt 𝔽 𝔻 Θ X Z := fun Γ τ ē hT =>
  (h1 Γ τ ē hT).trans (h2 Γ τ ē (preservation_prophecy_star hWFF hWFD (h1 Γ τ ē hT) hT))

/-- One notion of reduction at the top of the term. -/
theorem RedStarAt.ofRed {X Y : Exp}
    (h : ∀ (Γ : Network.TyCtx) (τ : Ty) (ē : EffSet),
      TypedN 𝔽 𝔻 Θ Γ X τ ē → ProphecyRed 𝔽 𝔻 Θ Γ ē X Y) :
    RedStarAt 𝔽 𝔻 Θ X Y := fun Γ τ ē hT =>
  .single (.step X Y .hole τ ē (.hole _ _ _)
    (by simpa [Network.Context.tyCtx] using hT)
    (by simpa [Network.Context.tyCtx] using h Γ τ ē hT))

-- ─── Congruence, one layer at a time ────────────────────────────────────────

-- ─── Substitution into a `⇝*` chain ────────────────────────────────────────

theorem prophecy_sub_star (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ₁ Γ : Network.TyCtx} {w : Network.Val} {τ₂ : Ty} {ē₂ : EffSet}
    (hv : TypedN 𝔽 𝔻 Θ Γ (.val w) τ₂ ē₂)
    {τ : Ty} {ē : EffSet} {P P' : Exp}
    (h : ProphecyProcRedStar 𝔽 𝔻 Θ (Γ₁ ++ τ₂ :: Γ) τ ē P P') :
    ProphecyProcRedStar 𝔽 𝔻 Θ (Γ₁ ++ Γ) τ ē
      (Network.substExp Γ₁.length w P) (Network.substExp Γ₁.length w P') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head A B hStep _ ih =>
      rcases prophecy_sub hWFD hv hStep with h | h
      · exact .head h ih
      · rw [h]; exact ih

end Choreff
