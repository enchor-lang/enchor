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

What's built so far in `Choreff/Steps.lean` is the machinery those proofs will need: normal-form existence (`lem_existenceCommuteNF`, `lem_existenceNormalForm`), a case-complete "what can M do next" analysis (`lem_chorNextStepEff`/`lem_chorNextStep`), and the key simulation step `lem_proj_redex_to_redex` (a redex projects to a process that can itself step). `Choreff/Prophecy/` defines the auxiliary reduction relation the completeness argument runs through, together with its substitution and preservation theory. See the Proof Status table below for what's actually proved.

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
    EvalCtxShift.lean         -- shifting through evaluation contexts
  Network/                    -- per-process network language
    Syntax.lean               -- types (with Ty.bot), terms (Proc/Val/Handler), Network = Finmap
    Subst.lean                -- de Bruijn substitution
    Typing.lean               -- TypedN, TySub (with bot-unfolding rules), WF conditions
    Semantics.lean            -- ProcRed, ProcStep, NetStep, NetStepSilent_Star
    Properties.lean           -- weakening, inversion lemmas, procRed_preservation/procStep_preservation
    Erase.lean                -- annotation erasure; erasure-equal terms step in lockstep (branch handler-tight)
  Projection/
    Defs.lean                 -- EPP relations: ProjChoreo, ProjVal, projTy, MergeProc, projEffect
    Properties.lean           -- inj_eq, lem_proj_bot, lem_proj_modularity, proj_type_preservation, proj_WFDef_preservation
    Substitution.lean         -- M[x := V] still projects (proj_choreo_subst_total), SameOffer, merge lifting
    Rename.lean               -- projection under process-name renaming (proj_substPNames)
    Preservation.lean         -- projectability preserved by every ChoreoStep
  BotSlack.lean               -- counterexample to `lem_proj_subst`, and what repairs it
  SlackSoundness.lean         -- counterexamples to projection soundness (let slack, early return)
  Prophecy/                   -- auxiliary reduction used by the completeness argument
    Defs.lean                 -- DegenerateCtx, TypedDegenerateCtx, ProphecyRed/ProcRed/Star/Step
    Ctx.lean                  -- context algebra (comp/depth/tyCtx/subst/shift) + Network-level helpers
    Preservation.lean         -- prophecyRed_preservation, preservation_prophecy
    Substitution.lean         -- prophecy_sub, sub_prophecy, prophecy_closed, raise_* lemmas
    ProjSubst.lean            -- RedStarAt toolkit + the ⇝* half of projection-vs-substitution
    ProjCtx.lean              -- projected Choreo context layers, typed at pinned indices
    Projection.lean           -- projection_normal_step / projection_normal
    Par.lean                  -- parallel prophecy reduction + Crary's standardization
    Completeness.lean         -- thm:prophecy-completeness (net_completeness), Gap 1 retyping
    Soundness.lean            -- thm:prophecy-soundness (net_soundness), strip lemma
    ProjCompleteness.lean     -- thm:projection-completeness (projection_completeness)
  Steps.lean                  -- top-level results connecting Choreo, Network, and Projection
  Deriv/                      -- EXPERIMENT (branch derivation-epp): unannotated let, EPP on
                              --   typing derivations; see DERIVATION_EPP.md for the verdict,
                              --   DERIVATION_COMBOS.md for the full design space (branch
                              --   derivation-combos: ProjT.lean, Combos.lean)
  Bisim/                      -- branch derivation-bisim: per-process views bisimulation
                              --   (DERIVATION_BISIM.md); Global.lean (branch global-tight): one
                              --   spine-tight term + narrow rule (GLOBAL_TIGHT.md)
  DF/                         -- deadlock freedom via network confluence (branch derivation-epp);
                              --   see DF_EXPERIMENTS.md
```

Import order inside `Prophecy/`: `Defs → Ctx → Preservation → Substitution → ProjCtx → Projection`
(`Substitution` needs `preservation_prophecy` for `sub_prophecy`).  `Par.lean` (parallel
prophecy reduction) sits after `ProjSubst`; `Completeness → Soundness` after it.

## Proof Status

`lake build` succeeds (718 jobs). Everything is proved: the development is `sorry`-free.

| Theorem | File | What it says |
|---|---|---|
| `procRed_preservation` / `procStep_preservation` | `Network/Properties.lean` | Network-level subject reduction (silent steps) |
| `substProc_comp` (+ Val/Handler/Brs) | `Prophecy/Ctx.lean` | the de Bruijn substitution lemma |
| `ProcRed_subst` | `Prophecy/Substitution.lean` | `substProc` mirror of `ProcRed_shift` |
| `thm_preservation` | `Choreo/Properties.lean` | Choreo-level subject reduction (any `ChoreoStep`) |
| `thm_progress` | `Choreo/Properties.lean` | Choreo-level progress (closed, no ambient effects) |
| `lem_progressEff` | `Choreo/Properties.lean` | progress with ambient effects (value / steps / stuck-on-raise) |
| `ProjChoreo.inj_eq` (+ `ProjVal`/`MergeProc`/handler variants) | `Projection/Properties.lean` | EPP is deterministic |
| `lem_proj_bot` | `Projection/Properties.lean` | `p`'s projection is `⊥` iff `p ∉ pn(M)` |
| `lem_proj_modularity` | `Projection/Properties.lean` | projection only depends on the parts of `M` mentioning `p` |
| `proj_type_preservation` | `Projection/Properties.lean` | **EPP preserves typing** |
| `proj_WFDef_preservation` | `Projection/Properties.lean` | EPP preserves procedure-definition well-formedness |
| `proj_choreo_subst_total` (+ `_val_`/handler variants) | `Projection/Substitution.lean` | `M[x := V]` still projects, keeping `offer` heads (`SameOffer`) |
| `MergeProc.subst_lift` | `Projection/Substitution.lean` | an `ite`-observer merge can be rebuilt after a substitution |
| `proj_normRed_preserves` (+ `proj_norm_red_preserves`, `proj_evalCtx_congr`) | `Projection/Preservation.lean` | projectability is preserved by `.norm` steps under any evaluation context |
| `proj_step_preserves` (+ `proj_red_preserves`, `proj_handle_red_preserves`) | `Projection/Preservation.lean` | **projectability is preserved by every `ChoreoStep`** |
| `proj_substPNames` | `Projection/Rename.lean` | projection commutes with process-name renaming |
| `lem_handle_continuation_typed` | `Choreo/Properties.lean` | typing of the `handle` rule's continuation and raised value |
| `RedStarAt` + congruence toolkit | `Prophecy/ProjSubst.lean` | prophecy congruence for every layer, indices quantified so it composes |
| `merge_redStar`, `BranchSim` | `Prophecy/ProjSubst.lean` | an `ite`-observer merge reduces branch-by-branch |
| `proj_val_subst_red` / `proj_choreo_subst_red` | `Prophecy/ProjSubst.lean` | `⟦M⟧_p[x := ⟦V⟧_p] ⇝* ⟦M[x := V]⟧_p` (the repaired `lem_proj_subst`) |
| `Network.lem_strengthening_general`, `RedStarAt.shift` | `Prophecy/ProjSubst.lean` | converse of `lem_weakening_general`; `⇝*` commutes with shifts |
| `ProjChoreo.shift` (+ `ProjVal`/handler/`_nil` variants) | `Projection/Properties.lean` | projection commutes with shifting past a block of binders |
| `lem_proj_frame_shift` / `lem_proj_frame_shift_bot` | `Projection/Properties.lean` | a Choreo frame and its shift project to a network frame and *its* shift |
| `projection_normal_step` | `Prophecy/Projection.lean` | a `.norm` Choreo step is matched by prophecy steps on the projections |
| `projection_normal_ctx` / `projection_normal` | `Prophecy/Projection.lean` | …under any evaluation context, and over a whole `ChoreoNormRed` chain |
| `proj_frame_pair_typed` / `proj_ansCtx_pair_typed` | `Prophecy/ProjCtx.lean` | a projected context layer is typed at the projected Choreo hole indices |
| `preservation_prophecy` | `Prophecy/Preservation.lean` | the prophecy relation preserves typing |
| `prophecy_sub` | `Prophecy/Substitution.lean` | a prophecy step survives substitution |
| `sub_prophecy` | `Prophecy/Substitution.lean` | substituting a reducing value gives a reduction sequence |
| `raise_prophecy` / `raise_prophecy_converse` | `Prophecy/Substitution.lean` | a prophecy step maps an unhandled-raise configuration to another (and back) |
| `prophecy_closed`, `raise_in_effRow` | `Prophecy/Substitution.lean` | auxiliary facts (see file) |
| `ParRed.subst` / `.toStar` / `.shift` | `Prophecy/Par.lean` | parallel prophecy reduction: Crary's Lemma 1, soundness for `⇝*`, weakening |
| `ncStep_postpone` / `ParRed.toStrong` | `Prophecy/Par.lean` | root rules commute with evaluation steps (Lemma R); every parallel step is real-steps-then-internal (Crary's Lemma 6) |
| `ParRedInt.raise_inv` / `.postpone` | `Prophecy/Par.lean` | parallel raise inversion; postponement (Crary's Lemma 7) |
| `ParStar.bifurcate` | `Prophecy/Par.lean` | **bifurcation**: `⇝*` is real steps then internal steps only (Crary's Lemma 9) |
| `proc_completeness` | `Prophecy/Completeness.lean` | completeness for one process, over a whole `⇝*` chain (`lem:completeness-step`) |
| `net_completeness` | `Prophecy/Completeness.lean` | **`thm:prophecy-completeness`**: `𝒩 ⇝* 𝒩₁ →μ Ñ` gives `𝒩 →τ* →μ 𝒩' ⇝* Ñ` |
| `ParRed.strip` / `soundness_step` | `Prophecy/Soundness.lean` | `lem:soundness-step`: a prophecy step and a real step close to a square (or the prune removed the fired label) |
| `proc_soundness` | `Prophecy/Soundness.lean` | soundness for one process, over a whole `⇝*` chain (strip-lemma induction) |
| `net_soundness` | `Prophecy/Soundness.lean` | **`thm:prophecy-soundness`**: `𝒩 ⇝* 𝒩₀`, `𝒩 →μ 𝒩'` gives `𝒩₀ →μ Ñ` with `𝒩' ⇝* Ñ` (or, for τ, `𝒩' ⇝* 𝒩₀`) |
| `proj_ctx_lift_star` / `proj_ctx_lift_step` | `Prophecy/Projection.lean` / `ProjCompleteness.lean` | lift a hole-level `⇝*` / real step through a Choreo evaluation context, at pinned indices, for any label |
| `proj_parts_redex`, `proj_handle_redex`, `proj_com_redex`, `proj_sel_redex` | `Prophecy/ProjCompleteness.lean` | redex level: acting processes take a real root step then `⇝*`; others `⇝*` |
| `projection_completeness_red` / `projection_completeness` | `Prophecy/ProjCompleteness.lean` | **`thm:projection-completeness`**: a non-`.norm` step gives `⟦M₁⟧ →μ 𝒩' ⇝* ⟦M₂⟧`; a `.norm` step gives `⟦M₁⟧ ⇝* ⟦M₂⟧` |
| `lem_existenceCommuteNF` / `lem_existenceNormalForm` | `Steps.lean` | every choreography reduces to a normal form |
| `lem_chorNextStepEff` / `lem_chorNextStep` | `Steps.lean` | case-complete "what can `M` do next at `p`" analysis |
| `lem_proj_redex_to_redex` | `Steps.lean` | a redex's projection can itself take a step |
| `lem_normalForm_unique_decomp` | `Steps.lean` | in normal form, a two-participant redex decomposition is unique |

**No outstanding `sorry`s.**  The last one, `projection_normal`'s `step` case, is closed by
`projection_normal_ctx` (see `Choreff/CLAUDE.md`, Projection.lean / ProjCtx.lean).

**Projection completeness is proved** (`projection_completeness`, see `Choreff/CLAUDE.md`,
ProjCompleteness.lean).  It needed a new prophecy rule, `botVar` (a `⊥`-typed variable
`⇝ ⊥`), for the network (p-handle) continuation.

**Deadlock freedom is proved** (branch `derivation-epp`, `DF/DeadlockFreedom.lean`,
`DF.deadlock_freedom`) *without* projection soundness: network processes are
deterministic, so network steps have the diamond property (`DF.net_diamond`), and
random descent plus projection completeness finish the job.  See `DF_EXPERIMENTS.md`.

**Branch `handler-muoffer`: weak bisimulation and deadlock freedom with handlers are
proved** for plain `GRel` (`𝒩 ⇝* ⟦M⟧`), with no side conditions (`Bisim/HandlerGDF.lean`:
`gbisimH_weak_complete`, `gbisimH_weak_sound`, `deadlock_freedom_h`).  The choreography side
is the *official* term (spine re-tightened after each step); see `GLOBAL_TIGHT.md` stage 9.

**Projection soundness is false as currently defined**: `Choreff/SlackSoundness.lean`
machine-checks two counterexamples (a `let` whose annotation mentions `p` only as slack;
a handler whose return clause runs early at processes with no part left in the body).
A design change to the Choreo semantics and/or EPP is needed first.

**Not yet started**: projection soundness.  Its use of
`net_soundness` must discharge three premises (see `Choreff/CLAUDE.md`, Soundness.lean):
`N'` typed at `T`, distinct labels at offers in evaluation position, and
`SelectCoherent` of the projected network.

**Deferred clean-ups** (to do after the main theorems): see `DEFERRED.md`.

**Paper-style writeup of the prophecy argument** (why the pen-and-paper
small-step induction fails, and how Crary's standardization replaces it):
see `STANDARDIZATION.md`.

## Key Conventions

- **Term variables**: de Bruijn indices (`Nat`). Index 0 = innermost binder. Substitution helpers in `*/Subst.lean`.
- **Process names**: `String` (no binding structure). Collected by `pnTy`, `pnChoreo`, `pnVal`, `pnCHandler`.
- **Process context**: `Θ : Finset PName` — the set of participant names in scope.
- **Term context**: `Γ : List Ty` — de Bruijn; index 0 = head.
- **Effect rows**: `List Effect` treated as sets (subtyping = subset). `Effect = { name : EffName; params : List PName }`.
- **Global environments**: `F : List CEffSig` (effect signatures), `D : List CProcDef` or `List ProcDef` (procedure definitions). Both are passed as parameters everywhere.
- **Typing judgments**: written `TypedC F D Θ Γ M T ē` (Choreo) and `TypedN F D Θ Γ P τ ē` (Network).
