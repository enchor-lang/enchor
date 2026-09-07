import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Prophecy.Defs

namespace Choreff

open Network (Proc TypedN pnTy pnProc pnVal pnBranches pnHandler EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx ProphecyRed ProphecyProcRed)

theorem preservation_prophecy
    (P P' : Proc) (hTyped : TypedN F D Θ Γ P τ ē)
    (hRed: ProphecyProcRed F D P P'):
    TypedN F D Θ Γ P' τ ē := by
    sorry

end Choreff
