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

-- pn-tight (PN_TIGHT_PORT.md, phase C pending): the slack counterexamples' witnesses are
-- untypable under pn-tight typing, so these three do not build yet.
-- import Choreff.BotSlack
-- import Choreff.SlackSoundness
-- import Choreff.EraseSlack
import Choreff.Prophecy.Par
import Choreff.Prophecy.Completeness
import Choreff.Prophecy.Soundness
import Choreff.Prophecy.ProjCompleteness
import Choreff.Prophecy.ProjSubstEq
import Choreff.PnTight

-- Experiment (branch derivation-epp): EPP by induction on typing derivations
import Choreff.Deriv.Syntax
import Choreff.Deriv.Typing
import Choreff.Deriv.Semantics
import Choreff.Deriv.Projection
import Choreff.Deriv.Annots
-- pn-tight (phase C): `Obstruction`'s witness widens a λ's row by subtyping, which is no
-- longer allowed; `Combos`, `Narrow` and `EraseProj` build on it.
-- import Choreff.Deriv.Obstruction
import Choreff.Deriv.SlackResolved
import Choreff.Deriv.ProjT
-- import Choreff.Deriv.Combos
-- import Choreff.Deriv.Narrow
-- import Choreff.Deriv.EraseProj

-- The weak bisimulation and deadlock freedom with handlers (branch handler-muoffer, pn-tight)
import Choreff.Bisim.OfferNe
import Choreff.Bisim.Core
import Choreff.Bisim.HandlerGSound
import Choreff.Bisim.HandlerGBisim
import Choreff.Bisim.RecvTrack
import Choreff.Bisim.HandlerGTyped
import Choreff.Bisim.HandlerGDF
import Choreff.DF.Measure
import Choreff.DF.Determinism
import Choreff.DF.Nodup
import Choreff.DF.Diamond
import Choreff.DF.RandomDescent
import Choreff.DF.DeadlockFreedom
