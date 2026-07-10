# Choreff Formalization

Lean 4 formalization of Choreff, a choreographic programming language with effect handlers.
The reference document is `lyx/choreo-par.lyx`.

## Two-Language Design

Two mutually-defined languages are formalized:

- **Choreo** — the *choreography* language: a global, bird's-eye-view program over named processes.
- **Network** — the *network* language: a collection of per-process programs (a `Finmap PName Proc`).

The central object is **EPP** (endpoint projection), a mapping from a choreography to a network by projecting each participant's local behavior. The main theorems are:

- `projection_completeness` — every Choreo step is matched by a Network step on the projected network.
- `projection_soundness` — every Network step on a projected network corresponds to a Choreo step.

Both are stated and (partially) proved in `Choreff/Steps.lean`.

## Directory Structure

```
Choreff.lean                  -- entry point: imports everything in dependency order
Choreff/
  Common.lean                 -- shared primitive sorts (PName, BrLabel, Effect, Const)
  Choreo/                     -- choreography language
    Syntax.lean               -- types, terms (Choreo/Val/CHandler), global envs (CEffSig, CProcDef)
    Subst.lean                -- de Bruijn substitution (term vars and process names)
    Typing.lean               -- TypedC, TySub, EffRow.sub, WFEffSigs, WFProcDefs
    Semantics.lean            -- Frame, AnsCtx, EvalCtx, ChoreoRed, ChoreoStep
    Properties.lean           -- TySub.refl/trans, TypedEC, weakening, inversion lemmas
  Network/                    -- per-process network language
    Syntax.lean               -- types (with Ty.bot), terms (Proc/Val/Handler), Network = Finmap
    Subst.lean                -- de Bruijn substitution
    Typing.lean               -- TypedN, TySub (with bot-unfolding rules), WF conditions
    Semantics.lean            -- ProcRed, ProcStep, NetStep, NetStepSilent_Star
  Projection/
    Defs.lean                 -- EPP relations: ProjChoreo, ProjVal, projTy, MergeProc, projEffect
    Properties.lean           -- inj_eq, lem_proj_bot, lem_proj_subst, lem_proj_modularity
  Prophecy.lean               -- ProphecyRed/Step: auxiliary reduction for simulation proof
  Steps.lean                  -- top-level theorems connecting Choreo, Network, and Projection
```

## Proof Status

Many key theorems carry `sorry`. As of the last known state:

| Theorem | File | Status |
|---|---|---|
| `ProjChoreo.inj_eq` | `Projection/Properties.lean` | complete (modulo two noted edge cases) |
| `lem_proj_bot` | `Projection/Properties.lean` | complete |
| `lem_proj_modularity` | `Projection/Properties.lean` | complete |
| `lem_proj_subst` | `Projection/Properties.lean` | **sorry** |
| `lem_existenceCommuteNormalForm` | `Steps.lean` | **sorry** |
| `lem_existenceNormalForm` | `Steps.lean` | **sorry** |
| `lem_chorNextStepEff` | `Steps.lean` | partial (many cases sorry) |
| `lem_chorNextStep` | `Steps.lean` | **sorry** |
| `lem_proj_redex_to_redex` | `Steps.lean` | partial |
| `projection_completeness` | `Steps.lean` | **sorry** |
| `projection_soundness` | `Steps.lean` | **sorry** |

## Key Conventions

- **Term variables**: de Bruijn indices (`Nat`). Index 0 = innermost binder. Substitution helpers in `*/Subst.lean`.
- **Process names**: `String` (no binding structure). Collected by `pnTy`, `pnChoreo`, `pnVal`, `pnCHandler`.
- **Process context**: `Θ : Finset PName` — the set of participant names in scope.
- **Term context**: `Γ : List Ty` — de Bruijn; index 0 = head.
- **Effect rows**: `List Effect` treated as sets (subtyping = subset). `Effect = { name : EffName; params : List PName }`.
- **Global environments**: `F : List CEffSig` (effect signatures), `D : List CProcDef` or `List ProcDef` (procedure definitions). Both are passed as parameters everywhere.
- **Typing judgments**: written `TypedC F D Θ Γ M T ē` (Choreo) and `TypedN F D Θ Γ P τ ē` (Network).
