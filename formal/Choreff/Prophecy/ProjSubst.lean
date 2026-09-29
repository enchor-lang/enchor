import Choreff.Projection.Substitution
import Choreff.Prophecy.Defs
import Choreff.Prophecy.Ctx
import Choreff.Prophecy.Preservation
import Choreff.Prophecy.Substitution

-- `RedStarAt`: prophecy reduction quantified over the typing indices, so that it
-- composes through congruence layers.  (The `⇝*` proof of projection-vs-substitution
-- that once lived here is gone: under pn-tight typing the two sides are equal,
-- `proj_subst_eq` in `ProjSubstEq.lean`, and the `botLam` rule it needed is removed.)

namespace Choreff

open Network (Proc Ty TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Choreo (pnTy pnChoreo pnCHandler pnVal)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx TypedDegenerateCtx
  ProphecyRed ProphecyProcRed ProphecyProcRedStar)

variable {FSig : List EffSig} {D : List ProcDef} {Θ : Network.PCtx}

/-- "`X` reduces to `Y` by prophecy steps, at whatever indices `X` is typed at."
Quantifying over the indices is what makes this composable: each congruence step
re-derives the inner indices by inversion. -/
def RedStarAt (FSig : List EffSig) (D : List ProcDef) (Θ : Network.PCtx)
    (X Y : Proc) : Prop :=
  ∀ (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect),
    TypedN FSig D Θ Γ X τ ē → ProphecyProcRedStar FSig D Θ Γ τ ē X Y

theorem RedStarAt.rfl' (X : Proc) : RedStarAt FSig D Θ X X := fun _ _ _ _ => .refl _

theorem RedStarAt.trans (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {X Y Z : Proc} (h1 : RedStarAt FSig D Θ X Y) (h2 : RedStarAt FSig D Θ Y Z) :
    RedStarAt FSig D Θ X Z := fun Γ τ ē hT =>
  (h1 Γ τ ē hT).append (h2 Γ τ ē (preservation_prophecy_star hWFF hWFD (h1 Γ τ ē hT) hT))

/-- One notion of reduction at the top of the term. -/
theorem RedStarAt.ofRed {X Y : Proc}
    (h : ∀ (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect),
      TypedN FSig D Θ Γ X τ ē → ProphecyRed FSig D Θ Γ ē X Y) :
    RedStarAt FSig D Θ X Y := fun Γ τ ē hT =>
  .single (.step X Y .hole τ ē (.hole _ _ _)
    (by simpa [DegenerateCtx.tyCtx] using hT)
    (by simpa [DegenerateCtx.tyCtx] using h Γ τ ē hT))

-- ─── Congruence, one layer at a time ────────────────────────────────────────

theorem RedStarAt.lam (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (t : Ty) {X Y : Proc} (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (.val (.lam t X)) (.val (.lam t Y)) := by
  intro Γ τ ē hT
  obtain ⟨ē0, τ0, hSub, hX⟩ := Network.lem_inv_lam FSig D Θ Γ t X τ ē hT
  have hCtx : TypedDegenerateCtx FSig D Θ Γ (.lam t .hole) τ0 ē0 (.arrow t ē0 τ0) [] :=
    .lam Γ t τ0 ē0 .hole τ0 ē0 (.hole _ _ _) (Network.lem_TySub_pn_both Θ hSub).1
  have hU := ProphecyProcRedStar.under hWFF hWFD (.lam t .hole) hCtx
    (by simpa [DegenerateCtx.tyCtx] using h (t :: Γ) τ0 ē0 hX)
  refine ProphecyProcRedStar.sub hWFF hWFD hSub
    ⟨List.nil_subset _, (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ ē hT).2⟩ ?_
  simpa [DegenerateCtx.fill] using hU

-- ─── Substitution into a `⇝*` chain ────────────────────────────────────────

theorem prophecy_sub_star (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : Network.TyCtx} {w : Network.Val} {τ₂ : Ty} {ē₂ : List Effect}
    (hv : TypedN FSig D Θ Γ (.val w) τ₂ ē₂)
    {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ProphecyProcRedStar FSig D Θ (Γ₁ ++ τ₂ :: Γ) τ ē P P') :
    ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē
      (Network.substProc Γ₁.length w P) (Network.substProc Γ₁.length w P') := by
  induction h with
  | refl A => exact .refl _
  | trans A B C hStep _ ih =>
      rcases prophecy_sub hWFD hv hStep with h | h
      · exact .trans _ _ _ h ih
      · rw [h]; exact ih

end Choreff
