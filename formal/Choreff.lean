-- Lean formalization of Choreff
-- A choreographic programming language with effect handlers

-- Common
import Choreff.Common

-- Choreographies
import Choreff.Choreo.EvalCtxShift
import Choreff.Choreo.NextStep
import Choreff.Choreo.NormalForm
import Choreff.Choreo.PnTight
import Choreff.Choreo.Preservation
import Choreff.Choreo.Progress
import Choreff.Choreo.Semantics
import Choreff.Choreo.Subst
import Choreff.Choreo.Syntax
import Choreff.Choreo.Typing
import Choreff.Choreo.Typing.EffectErase
import Choreff.Choreo.Typing.EvalCtx
import Choreff.Choreo.Typing.EvalCtxBasic
import Choreff.Choreo.Typing.Inversion
import Choreff.Choreo.Typing.PNames
import Choreff.Choreo.Typing.RenamePNames
import Choreff.Choreo.Typing.Substitution
import Choreff.Choreo.Typing.Subtyping
import Choreff.Choreo.Typing.Weakening
import Choreff.Choreo.UniqueDecomp

-- Networks
import Choreff.Network.Determinism
import Choreff.Network.EvalCtx
import Choreff.Network.Preservation
import Choreff.Network.Semantics
import Choreff.Network.Shift
import Choreff.Network.Subst
import Choreff.Network.Subst.Comp
import Choreff.Network.Subst.Shift
import Choreff.Network.Syntax
import Choreff.Network.Typing
import Choreff.Network.Typing.Basic
import Choreff.Network.Typing.EvalCtx
import Choreff.Network.Typing.Inversion
import Choreff.Network.Typing.RenamePNames
import Choreff.Network.Typing.Substitution
import Choreff.Network.Typing.Weakening

-- Endpoint projection
import Choreff.Projection.Bot
import Choreff.Projection.Completeness
import Choreff.Projection.Completeness.Ctx
import Choreff.Projection.Completeness.Lift
import Choreff.Projection.Completeness.Normal
import Choreff.Projection.Completeness.Parts
import Choreff.Projection.Completeness.RedStarAt
import Choreff.Projection.Completeness.Redex
import Choreff.Projection.CompletenessTyped
import Choreff.Projection.Defs
import Choreff.Projection.Determinism
import Choreff.Projection.EvalCtx
import Choreff.Projection.EvalCtxShift
import Choreff.Projection.FreeVars
import Choreff.Projection.Modularity
import Choreff.Projection.Preservation
import Choreff.Projection.RedexToRedex
import Choreff.Projection.Rename
import Choreff.Projection.Shift
import Choreff.Projection.SubstEq
import Choreff.Projection.Substitution
import Choreff.Projection.TypePreservation
import Choreff.Projection.Types

-- Prophecy reduction
import Choreff.Prophecy.Completeness
import Choreff.Prophecy.Completeness.Postpone
import Choreff.Prophecy.Completeness.Retype
import Choreff.Prophecy.Ctx
import Choreff.Prophecy.Defs
import Choreff.Prophecy.Par
import Choreff.Prophecy.Par.Basic
import Choreff.Prophecy.Par.Internal
import Choreff.Prophecy.Par.ToStrong
import Choreff.Prophecy.Preservation
import Choreff.Prophecy.Soundness
import Choreff.Prophecy.Soundness.OfferTrack
import Choreff.Prophecy.Soundness.RaiseFwd
import Choreff.Prophecy.Soundness.RootStrip
import Choreff.Prophecy.Substitution
import Choreff.Prophecy.Substitution.Step

-- Weak bisimulation and deadlock freedom (with handlers)
import Choreff.Bisim.Bisimulation
import Choreff.Bisim.DeadlockFreedom
import Choreff.Bisim.Decomp
import Choreff.Bisim.Measure
import Choreff.Bisim.NetRun
import Choreff.Bisim.Nodup
import Choreff.Bisim.OfferNe
import Choreff.Bisim.RecvTrack
import Choreff.Bisim.Relation
import Choreff.Bisim.Soundness
import Choreff.Bisim.Typed

-- Counterexamples
import Choreff.Counterexamples.PnTight
import Choreff.Counterexamples.SlackSoundness

-- The main results, with an axiom check
import Choreff.Results
