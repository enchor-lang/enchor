-- Lean formalization of Choreff
-- A choreographic programming language with effect handlers

import Choreff.Common

import Choreff.Network.Syntax
import Choreff.Network.Subst
import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Network.Erase

import Choreff.Choreo.Syntax
import Choreff.Choreo.Subst
import Choreff.Choreo.Semantics
import Choreff.Choreo.Typing
import Choreff.Choreo.Properties
import Choreff.Choreo.EvalCtxShift

import Choreff.Projection.Defs
import Choreff.Projection.Properties
import Choreff.Projection.Rename
import Choreff.Projection.Substitution
import Choreff.Projection.Preservation

import Choreff.Prophecy.Defs
import Choreff.Prophecy.Ctx
import Choreff.Prophecy.Preservation
import Choreff.Prophecy.Substitution
import Choreff.Prophecy.ProjSubst
import Choreff.Prophecy.ProjCtx
import Choreff.Prophecy.Projection

import Choreff.Steps

import Choreff.BotSlack
import Choreff.SlackSoundness
import Choreff.EraseSlack
import Choreff.Prophecy.Par
import Choreff.Prophecy.Completeness
import Choreff.Prophecy.Soundness
import Choreff.Prophecy.ProjCompleteness

-- Experiment (branch derivation-epp): EPP by induction on typing derivations
import Choreff.Deriv.Syntax
import Choreff.Deriv.Typing
import Choreff.Deriv.Semantics
import Choreff.Deriv.Projection
import Choreff.Deriv.Annots
import Choreff.Deriv.Obstruction
import Choreff.Deriv.SlackResolved
import Choreff.Deriv.ProjT
import Choreff.Deriv.Combos
import Choreff.Deriv.Narrow
import Choreff.Deriv.EraseProj

-- Deadlock freedom via network confluence (branch derivation-epp)
import Choreff.Bisim.Tighten
import Choreff.Bisim.Collapse
import Choreff.Bisim.Transport
import Choreff.Bisim.NoHandle
import Choreff.Bisim.Simulation
import Choreff.Bisim.HandlerErase
import Choreff.Bisim.Global
import Choreff.Bisim.OfferNe
import Choreff.Bisim.Soundness
import Choreff.Bisim.Bisimulation
import Choreff.Bisim.GlobalSound
import Choreff.Bisim.GlobalBisim
import Choreff.Bisim.GlobalRet
import Choreff.Bisim.GlobalAhead
import Choreff.Bisim.GlobalAheadSound
import Choreff.Bisim.HandlerTight
import Choreff.Bisim.HandlerGSound
import Choreff.Bisim.HandlerGBisim
import Choreff.Bisim.RecvTrack
import Choreff.Bisim.HandlerGTyped
import Choreff.Bisim.HandlerGDF
-- `Bisim/HandlerSound.lean` (GRelA soundness with handlers) is superseded on branch
-- `handler-muoffer` and not built; see the note at its top.
import Choreff.DF.Measure
import Choreff.DF.Determinism
import Choreff.DF.Nodup
import Choreff.DF.Diamond
import Choreff.DF.RandomDescent
import Choreff.DF.DeadlockFreedom
