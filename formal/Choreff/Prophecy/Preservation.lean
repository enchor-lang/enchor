import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Prophecy.Defs

namespace Choreff

open Network (Proc Ty TypedN pnProc pnBranches pnHandler EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx ProphecyRed ProphecyProcRed)

-- With the typed prophecy relation the source's typing is already recorded by
-- `ProphecyProcRed.step` (`hCtx` types the context, `hP` the redex), so this is
-- a local argument about `ProphecyRed` plus context re-assembly — no
-- type-erasure reasoning, which is what the effect-based `commute` side
-- condition buys.
theorem preservation_prophecy
    {FSig : List EffSig} {D : List ProcDef} {Θ : Network.PCtx} {Γ : Network.TyCtx}
    {τ : Ty} {ē : List Effect} (P P' : Proc)
    (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (hRed : ProphecyProcRed FSig D Θ Γ τ ē P P') :
    TypedN FSig D Θ Γ P' τ ē := by
  sorry

end Choreff
