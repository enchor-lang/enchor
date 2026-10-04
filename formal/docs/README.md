# Design notes

Notes on the Lean development that do not belong in the source.  For a map of the code,
see `../CLAUDE.md` (overview, main results) and `../Choreff/CLAUDE.md` (module guide).

## Current

| File | What it is |
|---|---|
| `PN_TIGHT.md` | pn-tight typing (`pn(V) = pn(T)`): the design the type system now follows, and what it costs in expressivity |
| `STANDARDIZATION.md` | Paper-style write-up of the prophecy theorems: why the small-step induction fails and how Crary's standardization replaces it |
| `DEFERRED.md` | Clean-ups postponed until after the main theorems, including leftovers of the 2026-10 reorganization |
| `GOLFING.md` | Plan and targets for a later proof-golfing pass |

## History (`history/`)

Logs of experiment branches.  They describe the development **as it was on those
branches**: file and declaration names predate the 2026-10 reorganization (old → new names
in `../scripts/renames.tsv`), and several of the files they mention no longer exist.

| File | Branch(es) | Outcome |
|---|---|---|
| `DERIVATION_EPP.md` | `derivation-epp` | EPP by induction on typing derivations, unannotated `let` |
| `DF_EXPERIMENTS.md` | `derivation-epp` | Deadlock-freedom attempts (confluence-based proof) |
| `DERIVATION_BISIM.md` | `derivation-bisim` | Per-process views; handler-free weak bisimulation |
| `VIEWS_EPP.md` | `derivation-epp`, `derivation-bisim` | What derivation-directed EPP bought and cost |
| `DERIVATION_COMBOS.md` | `derivation-combos` | The design space of derivation-directed EPP |
| `GLOBAL_TIGHT.md` | `global-tight`, `handler-tight`, `handler-muoffer` | One tight term plus a narrowing rule; **stages 9–10 describe the weak bisimulation and deadlock-freedom proof now on `main`** |
| `PN_TIGHT_PORT.md` | `pn-tight-muoffer` | Port of pn-tight typing onto `handler-muoffer` (merged into `main`) |
