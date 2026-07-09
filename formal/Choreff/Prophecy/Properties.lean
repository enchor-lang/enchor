import Choreff.Network.Typing
import Choreff.Network.Semantics
import Choreff.Prophecy

namespace Choreff.Network

open Projection (DegenerateCtx DegenerateHdlCtx DegenerateFrame ProphecyRed ProphecyProcRed)

theorem ProphecyRed_preservation
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hTyped : TypedN F D Θ Γ P τ ē)
    (hRed : ProphecyRed F D P P') :
    TypedN F D Θ Γ P' τ ē := by
  induction hRed with
  | compute P P' hStep =>
    sorry
    -- exact procRed_preservation F D hWFF hWFD hTyped hStep
  | prune q br br' hSub =>
    sorry
  | commute F B P'' hNotRaise => sorry
    -- TODO: case work on F and B.
  | bottom P'' => sorry
    -- rcases lem_inv_app

-- theorem ProphecyProcRed_preservation
--     (F : List EffSig) (D : List ProcDef)
--     (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
--     (hTyped : TypedN F D Θ Γ P τ ē)
--     (hRed : ProphecyProcRed F D P P') :
--     TypedN F D Θ Γ P' τ ē := by
--   cases hRed with
  -- | step P P' O hRed =>

end Choreff.Network
