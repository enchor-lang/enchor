# Deferred changes

Clean-ups that are correct to make but were postponed until the main theorems
(projection completeness and soundness) are done. Each entry says what to
change, why, which proofs it touches, and roughly what it saves.

## 1. Network handlers: drop the continuation annotation `tk` (design decision pending)

**Where.** `Network.Handler` (`Network/Syntax.lean`), `TypedN.handle`, `ProcRed.pHandle`,
the handler projections in `Projection/Defs.lean`; everything that builds or matches
`Handler.mk`.

**Observation.** The network `tk` is redundant.  `TypedN.handle` forces
`h.contVarTy = retType →ē τ`, where `τ | ē` is the handle's own type and row, and
(p-handle) takes the continuation λ's annotation from the effect signature, not from `tk`.
Its only role is to be copied: (p-handle) reinstalls `h` inside the continuation.

**Why it matters.** Re-tightening a choreography handler's `tk` (branch `handler-tight`,
`history/GLOBAL_TIGHT.md` stage 8) is in effect removing that annotation on the choreography side.
With `tk` gone from network handlers, the in-scope shared case needs no prophecy rule at
all: narrowing the handle's type is subsumption.  The branch instead uses a whole-term
retyping prophecy rule (option A), which also covers the other copied annotation below.

**What remains.** The out-of-scope observer's recursive offer `fix k:τk. &_q{…}` is
annotated with `projTy tk s` (`ProjHandlerOutOfScope.mk`), and (fix-offer) copies it when it
unrolls.  Option B alone therefore still needs either retyping restricted to that `fix`, or an observer
projection whose annotations do not depend on `tk`.

**Cost.** A syntax change to `Handler.mk` (one field fewer) across the whole development;
mechanical.

**Decide** after the handler soundness experiment, whether the paper and the formalization
switch to (B).

## 2. Leftovers from the 2026-10 reorganization

- **Unused members of mutual blocks.**  `scripts/Reach.lean` reports the declarations that
  no main result uses.  Each sits in a `mutual` block whose other members are used (for
  example `substVal_comp` beside `substExp_comp`, or the `ProjVal`/handler companions of a
  `ProjCExp` lemma), so removing it means restructuring that block's proof.
- **`Network.Network`.**  The network type is named after its namespace; the
  `dupNamespace` linter is silenced on it (`Network/Syntax.lean`).  (The choreography term
  type, formerly `Choreo.Choreo`, is now `Choreo.CExp`.)
- **Proof golfing and `explicitVarsOfIff`**: see `GOLFING.md`.
