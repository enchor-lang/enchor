# Choreff Formalization

Lean 4 formalization of Choreff, a choreographic programming language with effect handlers.
The reference document is `lyx/choreo-par.lyx`.

## Two-Language Design

Two mutually-defined languages are formalized:

- **Choreo** — the *choreography* language: a global, bird's-eye-view program over named processes.
- **Network** — the *network* language: a collection of per-process programs (a `Finmap PName Proc`).

The central object is **EPP** (endpoint projection), a mapping from a choreography to a network by projecting each participant's local behavior. The ultimate goal (not yet stated as theorems) is:

- **projection completeness** — every Choreo step is matched by a Network step on the projected network.
- **projection soundness** — every Network step on a projected network corresponds to a Choreo step.

What's built so far in `Choreff/Steps.lean` is the machinery those proofs will need: normal-form existence (`lem_existenceCommuteNF`, `lem_existenceNormalForm`), a case-complete "what can M do next" analysis (`lem_chorNextStepEff`/`lem_chorNextStep`), and the key simulation step `lem_proj_redex_to_redex` (a redex projects to a process that can itself step). `Choreff/Prophecy.lean` defines an auxiliary reduction relation (`ProphecyRed`/`ProphecyStep`) intended for the soundness argument but not yet used by any theorem. See the Proof Status table below for what's actually proved.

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
    Properties.lean           -- weakening, inversion lemmas, procRed_preservation/procStep_preservation
  Projection/
    Defs.lean                 -- EPP relations: ProjChoreo, ProjVal, projTy, MergeProc, projEffect
    Properties.lean           -- inj_eq, lem_proj_bot, lem_proj_modularity, proj_type_preservation, proj_WFDef_preservation
  Prophecy.lean               -- ProphecyRed/Step: auxiliary reduction, prepared for the future soundness proof
  Steps.lean                  -- top-level results connecting Choreo, Network, and Projection
```

## Proof Status

As of 2026-09-05, **zero `sorry`s anywhere in the project** (`lake build` succeeds, 704/704). Every theorem below is fully proved. The headline results per file:

| Theorem | File | What it says |
|---|---|---|
| `procRed_preservation` / `procStep_preservation` | `Network/Properties.lean` | Network-level subject reduction (silent steps) |
| `thm_preservation` | `Choreo/Properties.lean` | Choreo-level subject reduction (any `ChoreoStep`) |
| `thm_progress` | `Choreo/Properties.lean` | Choreo-level progress (closed, no ambient effects) |
| `lem_progressEff` | `Choreo/Properties.lean` | progress with ambient effects (value / steps / stuck-on-raise) |
| `ProjChoreo.inj_eq` (+ `ProjVal`/`MergeProc`/handler variants) | `Projection/Properties.lean` | EPP is deterministic |
| `lem_proj_bot` | `Projection/Properties.lean` | `p`'s projection is `⊥` iff `p ∉ pn(M)` |
| `lem_proj_modularity` | `Projection/Properties.lean` | projection only depends on the parts of `M` mentioning `p` |
| `proj_type_preservation` | `Projection/Properties.lean` | **EPP preserves typing** |
| `proj_WFDef_preservation` | `Projection/Properties.lean` | EPP preserves procedure-definition well-formedness |
| `lem_existenceCommuteNF` / `lem_existenceNormalForm` | `Steps.lean` | every choreography reduces to a normal form |
| `lem_chorNextStepEff` / `lem_chorNextStep` | `Steps.lean` | case-complete "what can `M` do next at `p`" analysis |
| `lem_proj_redex_to_redex` | `Steps.lean` | a redex's projection can itself take a step (simulation building block) |
| `lem_normalForm_unique_decomp` | `Steps.lean` | in normal form, a two-participant redex decomposition is unique |

**Not yet started**: the actual completeness/soundness theorems for EPP (see the two bullets above) — that's the next thing to build on top of this foundation. New work will introduce new `sorry`s as usual; this table should be kept in sync with the file as that happens.

## Key Conventions

- **Term variables**: de Bruijn indices (`Nat`). Index 0 = innermost binder. Substitution helpers in `*/Subst.lean`.
- **Process names**: `String` (no binding structure). Collected by `pnTy`, `pnChoreo`, `pnVal`, `pnCHandler`.
- **Process context**: `Θ : Finset PName` — the set of participant names in scope.
- **Term context**: `Γ : List Ty` — de Bruijn; index 0 = head.
- **Effect rows**: `List Effect` treated as sets (subtyping = subset). `Effect = { name : EffName; params : List PName }`.
- **Global environments**: `F : List CEffSig` (effect signatures), `D : List CProcDef` or `List ProcDef` (procedure definitions). Both are passed as parameters everywhere.
- **Typing judgments**: written `TypedC F D Θ Γ M T ē` (Choreo) and `TypedN F D Θ Γ P τ ē` (Network).
