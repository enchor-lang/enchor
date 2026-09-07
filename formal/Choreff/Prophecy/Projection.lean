import Choreff.Choreo.Semantics
import Choreff.Choreo.Typing
import Choreff.Choreo.Properties
import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Projection.Properties
import Choreff.Prophecy.Defs

namespace Choreff

open Choreo (Choreo ChoreoRed ChoreoNormRed pnChoreo pnVal pnTy)
open Network (Proc Ty TypedN pnProc pnBranches pnHandler EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx ProphecyRed ProphecyProcRed ProphecyProcRedStar)

theorem projection_normal_step
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hRed: ChoreoRed F D Γ M .norm M')
    (hMProj: ProjChoreo F D hWFF hWFD p Γ M P)
    (hM'Proj: ProjChoreo F D hWFF hWFD p Γ M' P')
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Network.PCtx} {Γ_n : Network.TyCtx} {τ_n : Ty} {ē_n : List Effect}:
    ProphecyProcRedStar (projCEffSigs F) D_n Θ Γ_n τ_n ē_n P P' := by
  cases hRed with
  | app t body m =>
    by_cases hpm : p ∈ pnChoreo Γ m
    · by_cases hpLam : p ∈ Choreo.pnVal Γ (Choreo.Val.lam t body)
      · -- both M and M' projec to Network.app (Network.val (Network.lam t body)) mP
        -- where mP is the projection of m, so P = P'
        sorry
      · -- p ∉ p ∈ Choreo.pnVal Γ (Choreo.Val.lam t body) implies the lambda is projected into bot
        -- so P = ⊥ mP, where mP is the projection of m
        -- and P' = (λ⊥. ⊥) mP
        -- so P → P' by a bottom step
        sorry
    · by_cases hpm : p ∈ pnChoreo Γ body
      · by_cases hpt : p ∈ pnTy t
        · -- Unfolding projection gives P = P'
          sorry
        · -- We get P → P' by a bottom step similar to the previous case
          sorry
      · by_cases hpt : p ∈ pnTy t
        -- In both cases, we get P = P'
        · sorry
        · sorry
  | commute f a m hNotHandle =>
    have hProjf := lem_proj_frame hWFF hWFD hΓ (projCEffSigs F) D_n hMProj
    obtain ⟨nf, hBh, hProjf⟩ := hProjf
    by_cases hpm : p ∈ pnChoreo Γ m
    · by_cases hpa : p ∈ a.pn Γ
      · sorry
      · have hProjam := lem_proj_ansCtx_out F D hWFF hWFD Γ p a hpa hM'Proj
        sorry
    · by_cases hpa : p ∈ a.pn Γ
      · sorry
      · sorry

theorem projection_normal
    (hRed: ChoreoNormRed F D Γ M M')
    (hMProj: ProjChoreo F D hWFF hWFD p Γ M P)
    (hM'Proj: ProjChoreo F D hWFF hWFD p Γ M' P')
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Network.PCtx} {Γ_n : Network.TyCtx} {τ_n : Ty} {ē_n : List Effect}:
    ProphecyProcRedStar (projCEffSigs F) D_n Θ Γ_n τ_n ē_n P P'
     := by
  -- use induction on the normal reduction
  sorry

end Choreff
