-- Lean formalization of EnChor
-- A choreographic programming language with effect handlers

-- Common
import EnChor.Common

-- Choreographies
import EnChor.Choreo.EvalCtxShift
import EnChor.Choreo.NextStep
import EnChor.Choreo.NormalForm
import EnChor.Choreo.Tightness
import EnChor.Choreo.Preservation
import EnChor.Choreo.Progress
import EnChor.Choreo.Semantics
import EnChor.Choreo.Subst
import EnChor.Choreo.Syntax
import EnChor.Choreo.Typing
import EnChor.Choreo.Typing.EffectErase
import EnChor.Choreo.Typing.EvalCtx
import EnChor.Choreo.Typing.EvalCtxBasic
import EnChor.Choreo.Typing.Inversion
import EnChor.Choreo.Typing.PNames
import EnChor.Choreo.Typing.RenamePNames
import EnChor.Choreo.Typing.Substitution
import EnChor.Choreo.Typing.Subtyping
import EnChor.Choreo.Typing.Weakening
import EnChor.Choreo.UniqueDecomp

-- Networks
import EnChor.Network.Determinism
import EnChor.Network.EvalCtx
import EnChor.Network.Preservation
import EnChor.Network.Semantics
import EnChor.Network.Shift
import EnChor.Network.Subst
import EnChor.Network.Subst.Comp
import EnChor.Network.Subst.Shift
import EnChor.Network.Syntax
import EnChor.Network.Typing
import EnChor.Network.Typing.Basic
import EnChor.Network.Typing.EvalCtx
import EnChor.Network.Typing.Inversion
import EnChor.Network.Typing.RenamePNames
import EnChor.Network.Typing.Substitution
import EnChor.Network.Typing.Weakening

-- Endpoint projection
import EnChor.Projection.Bot
import EnChor.Projection.Completeness
import EnChor.Projection.Completeness.Ctx
import EnChor.Projection.Completeness.Lift
import EnChor.Projection.Completeness.Normal
import EnChor.Projection.Completeness.Parts
import EnChor.Projection.Completeness.RedStarAt
import EnChor.Projection.Completeness.Redex
import EnChor.Projection.Defs
import EnChor.Projection.Determinism
import EnChor.Projection.EvalCtx
import EnChor.Projection.EvalCtxShift
import EnChor.Projection.FreeVars
import EnChor.Projection.Modularity
import EnChor.Projection.Preservation
import EnChor.Projection.RedexToRedex
import EnChor.Projection.Rename
import EnChor.Projection.Shift
import EnChor.Projection.SubstEq
import EnChor.Projection.Substitution
import EnChor.Projection.TypePreservation
import EnChor.Projection.Types

-- Prophecy reduction
import EnChor.Prophecy.Completeness
import EnChor.Prophecy.Completeness.Net
import EnChor.Prophecy.Completeness.Postpone
import EnChor.Prophecy.Completeness.Retype
import EnChor.Prophecy.Ctx
import EnChor.Prophecy.Defs
import EnChor.Prophecy.Par
import EnChor.Prophecy.Par.Basic
import EnChor.Prophecy.Par.Internal
import EnChor.Prophecy.Par.ToStrong
import EnChor.Prophecy.Preservation
import EnChor.Prophecy.Soundness
import EnChor.Prophecy.Soundness.Net
import EnChor.Prophecy.Soundness.OfferTrack
import EnChor.Prophecy.Soundness.RaiseFwd
import EnChor.Prophecy.Soundness.RootStrip
import EnChor.Prophecy.Substitution
import EnChor.Prophecy.Substitution.Step

-- Weak bisimulation and deadlock freedom (with handlers)
import EnChor.Bisim.Bisimulation
import EnChor.Bisim.DeadlockFreedom
import EnChor.Bisim.Decomp
import EnChor.Bisim.Measure
import EnChor.Bisim.NetRun
import EnChor.Bisim.Nodup
import EnChor.Bisim.OfferNe
import EnChor.Bisim.RecvTrack
import EnChor.Bisim.Relation
import EnChor.Bisim.Soundness
import EnChor.Bisim.Typed

-- Examples
import EnChor.Examples.Tightness

-- The main results, with an axiom check
import EnChor.Results
