# Proof golfing: plan for a targeted pass

The 2026-10 reorganization (branch `reorg`) left every proof as it was.  This file is
the starting point for a later, targeted golfing pass in a separate session.

## Scope and ground rules

- **Proofs only.** Statements, names, argument order and implicitness stay as they are.
  (Two statement-level items are listed under *Not golfing* below.)
- **One file per commit**, with `lake build` green after each.
- **After each file, check that nothing was lost:**
  - `lake build Choreff.Results` still shows only `[propext, Classical.choice, Quot.sound]`
    for every main result;
  - `lake env lean scripts/Reach.lean` still reports 70 unreached declarations.  If golfing
    makes a helper unused, the count goes up: delete the helper in the same commit.
- **Keep the comments that explain the proof strategy.**  Many long proofs carry
  case-by-case commentary; it should survive the rewrite.
- **Don't make proofs slower.**  Check the per-declaration time before and after with
  `lean_profile_proof` (lean-lsp MCP), or `set_option profiler true in` on the declaration.
  A shorter proof that leans on an unrestricted `simp` inside a large `induction` is not an
  improvement.
- **Tools:** the `lean4:golf` skill, or the `lean4:proof-golfer` agent per file;
  `lean_multi_attempt` to test alternatives in place.

## Where the length is

911 theorems, 26.8k lines of proof; 51 proofs are at least 100 lines, 21 at least 200.

Largest files by total proof length (lines, theorems, proofs ≥ 100 lines):

| File | Proof lines | Theorems | ≥ 100 lines |
|---|---|---|---|
| `Choreo/UniqueDecomp.lean` | 1182 | 27 | 3 |
| `Prophecy/Par/Basic.lean` | 789 | 9 | 3 |
| `Projection/Completeness/Normal.lean` | 754 | 10 | 1 |
| `Prophecy/Par.lean` | 729 | 5 | 2 |
| `Projection/Preservation.lean` | 690 | 14 | 2 |
| `Projection/TypePreservation.lean` | 682 | 3 | 1 |
| `Choreo/Preservation.lean` | 678 | 15 | 1 |
| `Choreo/Progress.lean` | 663 | 10 | 2 |
| `Prophecy/Soundness/RaiseFwd.lean` | 648 | 13 | 1 |
| `Prophecy/Completeness/Postpone.lean` | 634 | 15 | 2 |

The 30 longest proofs:

| Theorem | Lines | File |
|---|---|---|
| `proj_type_preservation` | 626 | `Projection/TypePreservation.lean` |
| `NormalForm.unique_decomp` | 557 | `Choreo/UniqueDecomp.lean` |
| `Choreo.TypedC.next_step_eff` | 439 | `Choreo/NextStep.lean` |
| `projection_normal_step` | 436 | `Projection/Completeness/Normal.lean` |
| `Choreo.ChoreoRed.preservation` | 411 | `Choreo/Preservation.lean` |
| `Prophecy.ParRedInt.raise_inv` | 408 | `Prophecy/Par.lean` |
| `proj_redex_to_redex` | 395 | `Projection/RedexToRedex.lean` |
| `Prophecy.ParRed.strip` | 356 | `Prophecy/Soundness/Net.lean` |
| `Prophecy.ParRed.raise_fwd` | 350 | `Prophecy/Soundness/RaiseFwd.lean` |
| `proj_substPNames` | 335 | `Projection/Rename.lean` |
| `ProjCExp.modularity` | 286 | `Projection/Modularity.lean` |
| `Prophecy.ParRedInt.postpone` | 282 | `Prophecy/Par.lean` |
| `proj_frame` | 276 | `Projection/EvalCtx.lean` |
| `proj_frame_shift` | 274 | `Projection/EvalCtxShift.lean` |
| `Choreo.TypedC.progress_eff` | 235 | `Choreo/Progress.lean` |
| `Prophecy.ParRedInt.postpone_label` | 233 | `Prophecy/Completeness/Postpone.lean` |
| `sub_prophecy_aux` | 220 | `Prophecy/Substitution.lean` |
| `redex_label` | 220 | `Bisim/Decomp.lean` |
| `proj_handle_redex` | 220 | `Projection/Completeness/Redex.lean` |
| `Choreo.TypedC.substPNames` | 213 | `Choreo/Typing/RenamePNames.lean` |
| `raise_vs_ctx0_absurd` | 205 | `Choreo/UniqueDecomp.lean` |
| `Choreo.TypedC.handle_continuation` | 185 | `Choreo/Progress.lean` |
| `proj_frame_pair_typed` | 182 | `Projection/Completeness/Ctx.lean` |
| `Choreo.TypedC.effectErase_strong` | 180 | `Choreo/Typing/EffectErase.lean` |
| `proj_red_preserves` | 179 | `Projection/Preservation.lean` |
| `Network.TypedN.substPNames` | 174 | `Network/Typing/RenamePNames.lean` |
| `Prophecy.ParRed.subst` | 168 | `Prophecy/Par/Basic.lean` |
| `proj_handle_red_preserves` | 164 | `Projection/Preservation.lean` |
| `Prophecy.ncStep_postpone_label` | 160 | `Prophecy/Completeness/Postpone.lean` |
| `Prophecy.ParRed.toStar` | 156 | `Prophecy/Par/Basic.lean` |

To regenerate these numbers, list every theorem's declaration range
(`findDeclarationRanges?`) the way `scripts/Decls.lean` does.

## Candidates worth looking at first

- **Mirror pairs.**  `Prophecy.ParRedInt.raise_inv` (`Prophecy/Par.lean`) and
  `Prophecy.ParRed.raise_fwd` (`Prophecy/Soundness/RaiseFwd.lean`) are the backward and
  forward versions of the same decomposition, about 400 and 350 lines.  A shared lemma
  for the decomposition cases may shorten both.
- **Inversion lemmas.**  `TypedC.inv_*` and `TypedN.inv_*` each chase `sub` wrappers by
  induction on the derivation, with the same boilerplate.  A small tactic or a generic
  "invert through `sub`" lemma could replace it.
- **`Choreo/UniqueDecomp.lean`.**  Many `*_absurd` lemmas, each ruling out one way two
  decompositions can disagree.  Look for a common case split.
- **`proj_type_preservation`** (626 lines).  One large induction over the projection
  relation; the `_in` / `_bot` constructor pairs may share more than they do now.

## Not golfing (statement-level, separate decision)

- `explicitVarsOfIff`: about 25 lemmas (mostly the `NdB`/`NeB` families in
  `Bisim/Nodup.lean` and `Bisim/OfferNe.lean`) take explicit variables that appear on both
  sides of an `↔`; Mathlib style makes them implicit.  Changing it touches every call site.
  See `scripts/Lint.lean`.
