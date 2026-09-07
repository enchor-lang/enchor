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
open Network (Proc TypedN pnTy pnProc pnVal pnBranches pnHandler EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx ProphecyRed ProphecyProcRed ProphecyProcRedStar)

lemma prophecy_sub
    (hRed: ProphecyProcRed F D P P') (v : Network.Val) (i : ℕ)
    : ProphecyProcRed F D (Network.substProc i v P) (Network.substProc i v P') := by
  sorry

lemma raise_prophecy
    (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val)
    (hNotBound : eff ∉ ctx.boundHandlers)
    (hRed : ProphecyProcRed F D (ctx.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v))) P₁) :
    ∃ (ctx' : Network.EvalCtx) (v' : Network.Val),
      eff ∉ ctx'.boundHandlers ∧
      P₁ = ctx'.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v')) ∧
      ProphecyProcRedStar F D (Proc.val v) (Proc.val v') ∧
      ∀ (P' : Network.Proc), ProphecyProcRedStar F D (ctx.fill P) (ctx'.fill P')
    := by sorry

lemma raise_prophecy_converse
    (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val)
    (hNotBound : eff ∉ ctx.boundHandlers)
    (hRed : ProphecyProcRed F D (ctx.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v))) P₁) :
    ∃ (ctx' : Network.EvalCtx) (v' : Network.Val),
      eff ∉ ctx'.boundHandlers ∧
      P₁ = ctx'.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v')) ∧
      ProphecyProcRedStar F D (Proc.val v') (Proc.val v) ∧
      ∀ (P' : Network.Proc), ProphecyProcRedStar F D (ctx'.fill P') (ctx.fill P)
    := by sorry

lemma sub_prophecy
    (hRed: ProphecyProcRed F D (.val v) (.val v')) (P : Network.Proc) (i : ℕ)
    : ProphecyProcRedStar F D (Network.substProc i v P) (Network.substProc i v' P) := by
  sorry

end Choreff
