# Choreff Formalization

Lean 4 formalization of Choreff, a choreographic programming language with effect handlers.
The reference document is `lyx/choreo-par.lyx`.  Module-by-module guide: `Choreff/CLAUDE.md`.
Design notes: `docs/` (index in `docs/README.md`).

## Two-Language Design

- **Choreo** — the *choreography* language: a global, bird's-eye-view program over named processes.
- **Network** — the *network* language: a process for every name (`PName → Proc`), `⊥` at
  every process that takes no part.

**EPP** (endpoint projection) maps a choreography to a network by projecting each
participant's local behavior.  It is a relation (`ProjChoreo`), and it is deterministic.
The network side is related to the projection through the auxiliary **prophecy**
reduction `⇝` (`Prophecy/`), which lets a network be "behind" `⟦M⟧` by administrative steps.

## Main results

`Choreff/Results.lean` lists them and checks that each depends on the standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).  The development is `sorry`-free.

| Result | Declaration | File |
|---|---|---|
| Choreo subject reduction (any `ChoreoStep`) | `Choreo.ChoreoStep.preservation` | `Choreo/Preservation.lean` |
| Choreo progress (closed, no ambient effects) | `Choreo.TypedC.progress` | `Choreo/Progress.lean` |
| Choreo progress with ambient effects (value / steps / stuck on a raise) | `Choreo.TypedC.progress_eff` | `Choreo/Progress.lean` |
| Network subject reduction (silent steps) | `Network.ProcRed.preservation`, `Network.ProcStep.preservation` | `Network/Preservation.lean` |
| Modularity of EPP (§5.2 Lemma 4) | `ProjChoreo.modularity` | `Projection/Modularity.lean` |
| EPP preserves well-formedness of effect signatures (`⟦𝔽⟧`) | `proj_wfEffSigs` | `Projection/TypePreservation.lean` |
| Projection completeness | `projection_completeness`, `projection_completeness_typed` | `Projection/Completeness.lean`, `Projection/CompletenessTyped.lean` |
| Projection soundness (at a normal form) | `projection_soundness` | `Bisim/Soundness.lean` |
| Prophecy completeness (`thm:prophecy-completeness`) | `Prophecy.completeness` | `Prophecy/Completeness.lean` |
| Prophecy soundness (`thm:prophecy-soundness`) | `Prophecy.soundness` | `Prophecy/Soundness.lean` |
| Prophecy completeness / soundness for `𝒩 ⇝* ⟦M⟧` (the paper's form; soundness at a normal form) | `Prophecy.completeness_proj`, `Prophecy.soundness_proj` | `Bisim/ProphecyProj.lean` |
| Weak bisimulation between a typed `M` and any `𝒩 ⇝* ⟦M⟧` (with handlers) | `weak_bisim_complete`, `weak_bisim_sound` | `Bisim/DeadlockFreedom.lean` |
| Deadlock freedom of projected networks (with handlers) | `deadlock_freedom` | `Bisim/DeadlockFreedom.lean` |

Also kept as stated in the submitted paper draft (not used by the results above):
`exists_commuteNF`, `exists_normalForm` (`Choreo/NormalForm.lean`) and
`NormalForm.unique_decomp` (`Choreo/UniqueDecomp.lean`).

**Projection soundness** (`thm:projection-soundness`): if `⟦M⟧ →μ 𝒩'` for a typed,
spine-tight, closed `M` in normal form, then `M →μ M'` with `𝒩' ⇝* ⟦M'⟧`.  The `⇝*` cannot
be dropped: a handler participant with no part left in the body returns early; the
choreography matches it with `retEarly`, which peels the `handle` into a `let` for *every*
participant, and those still in the body catch up by `handleRet`.  The normal-form
hypothesis is kept in the statement; `weak_bisim_sound` discharges it (normalization, then
`Prophecy.soundness`), and there a silent step may be absorbed by zero choreography steps.
(The earlier let-slack counterexample is untypable under pn-tight typing:
`Counterexamples/PnTight.lean`.)

There is no network-level progress theorem; none is planned.

### Differences from the paper

Checked against the revised draft of 2026-11 (`draft.pdf`, after branch `paper-alignment`:
μ/fix binding only `k`, no muBot, [NTRaise] with effects, steppability on `pn(𝒜)`, total
networks, the prophecy theorem for `⟦M⟧`).  The paper leaves implicit `hWFF`/`hWFD`,
projectability as a `ProjChoreo` derivation, and distinct offer labels.  Remaining
differences:
- **`if`** carries its owner in Lean (`ite p`); the paper reads it off the scrutinee's type
  (§6).
- **Well-formed definitions**: Lean's `WFEffSigs`/`WFProcDefs` also require distinct names,
  distinct parameters, a non-empty parameter list (definitions) and distinct parameters in
  every effect of a type (`TyEffNodup`).
- **Projection of `handle`** at a non-parameter requires `p ∉ pn(M)` (`handle_handler`);
  the paper's "else if p ∈ pn(H)" omits it, since typing makes it vacuous.  Kept as is in
  both (decided 2026-10); at most a sentence in the artifact.
- **Prophecy theorems**: `Prophecy.completeness`/`soundness` are stated for any network,
  with explicit premises (the network after the real step is typed; for soundness, offers
  have distinct labels and the target is `SelectCoherent`).  The paper's form, for
  `𝒩 ⇝* ⟦M⟧`, is `Prophecy.completeness_proj`/`soundness_proj`: `M` closed, typed and
  effect-free, and for soundness in normal form; distinct offer labels in `𝒩` stay a
  hypothesis.
- **Projection of `handle`** at a non-parameter requires `p ∉ pn(M)` (`handle_handler`);
  typing makes it vacuous.

## Directory structure

```
Choreff.lean          -- imports every module, grouped by directory
Choreff/
  Common.lean         -- PName, BrLabel, Effect, Const; the only Mathlib imports
  Results.lean        -- the main results, with an axiom check
  Choreo/             -- choreographies
    Syntax, Subst, Typing, Semantics, EvalCtxShift
    Typing/           -- Subtyping, EvalCtxBasic, RenamePNames, PNames, Weakening,
                      --   Inversion, Substitution, EvalCtx, EffectErase
    Progress, Preservation, PnTight
    NormalForm, NextStep, UniqueDecomp
  Network/            -- per-process networks
    Syntax, Subst, Typing, Semantics, Shift, EvalCtx, Determinism, Preservation
    Subst/            -- Shift (shift/subst algebra), Comp (the substitution lemma)
    Typing/           -- Basic, Inversion, Weakening, Substitution, EvalCtx, RenamePNames
  Projection/         -- EPP
    Defs, Determinism, Shift, Bot, FreeVars, Modularity, EvalCtx, EvalCtxShift, Types,
    TypePreservation, Substitution, SubstEq, Rename, Preservation, RedexToRedex
    Completeness/     -- Ctx, Normal, RedStarAt, Lift, Redex, Parts
    Completeness, CompletenessTyped
  Prophecy/           -- the prophecy relation and its two theorems
    Defs, Ctx, Preservation, Substitution (+ Substitution/Step)
    Par (+ Par/Basic, Par/Internal, Par/ToStrong)        -- Crary's standardization
    Completeness (+ Completeness/Retype, Completeness/Postpone)
    Soundness (+ Soundness/OfferTrack, Soundness/RootStrip, Soundness/RaiseFwd)
  Bisim/              -- weak bisimulation and deadlock freedom
    Decomp, Relation, Soundness, Bisimulation, Typed, DeadlockFreedom,
    RecvTrack, OfferNe, Nodup, NetRun, Measure, ProphecyProj
  Counterexamples/    -- PnTight
docs/                 -- design notes (docs/README.md); docs/history/ for experiment logs
scripts/              -- maintenance tools (below)
```

Where a file has a directory of the same name (`Prophecy/Par.lean` and `Prophecy/Par/`),
the directory holds its supporting lemmas and the file holds the main theorem.

## Supporting results

| Result | Declaration | File |
|---|---|---|
| The de Bruijn substitution lemma | `Network.substProc_comp` (+ `Val`/`Handler`/`Brs`) | `Network/Subst/Comp.lean` |
| Reductions survive shifting / substitution | `Network.ProcRed.shift`, `Network.ProcRed.subst` | `Network/Shift.lean`, `Prophecy/Substitution/Step.lean` |
| Process determinism | `Network.ProcStep.det` | `Network/Determinism.lean` |
| One `ChoreoRed` step preserves typing | `Choreo.ChoreoRed.preservation` | `Choreo/Preservation.lean` |
| Typing of the `handle` rule's continuation | `Choreo.TypedC.handle_continuation` | `Choreo/Progress.lean` |
| pn-tight: a value mentions exactly its type's processes; typing implies tightness | `Choreo.TypedC.pnVal_eq_pnTy`; `Choreo.TypedC.spineTight` | `Choreo/Typing/PNames.lean`, `Choreo/PnTight.lean` |
| What a typed `M` can do next at `p` | `Choreo.TypedC.next_step_eff`, `Choreo.TypedC.next_step` | `Choreo/NextStep.lean` |
| EPP is deterministic | `ProjChoreo.inj_eq` (+ `ProjVal`/`MergeProc`/handler variants) | `Projection/Determinism.lean` |
| `p`'s projection is `⊥` iff `p ∉ pn(M)` | `ProjChoreo.eq_bot_iff`, `ProjVal.eq_bot_iff` | `Projection/Bot.lean` |
| EPP preserves typing / procedure well-formedness | `proj_type_preservation`, `proj_wfProcDefs` | `Projection/TypePreservation.lean` |
| Projection commutes with shifting | `ProjChoreo.shift` (+ variants); `proj_frame_shift`, `proj_frame_shift_bot` | `Projection/Shift.lean`, `Projection/EvalCtxShift.lean` |
| Projection commutes with substitution, exactly | `proj_subst_eq` | `Projection/SubstEq.lean` |
| `M[x := V]` still projects; merges can be rebuilt | `proj_choreo_subst_total`, `MergeProc.subst_lift` | `Projection/Substitution.lean` |
| Projection commutes with process-name renaming | `proj_substPNames` | `Projection/Rename.lean` |
| Projectability is preserved by every `ChoreoStep` | `proj_step_preserves` (+ `proj_red_preserves`, `proj_handle_red_preserves`) | `Projection/Preservation.lean` |
| A redex projects to a process that can step | `proj_redex_to_redex` | `Projection/RedexToRedex.lean` |
| `.norm` steps are matched by prophecy steps | `projection_normal_step`, `projection_normal_ctx`, `projection_normal` | `Projection/Completeness/Normal.lean` |
| Prophecy reduction preserves typing | `prophecyRed_preservation`, `preservation_prophecy` | `Prophecy/Preservation.lean` |
| Prophecy steps and substitution | `prophecy_sub`, `sub_prophecy` | `Prophecy/Substitution.lean` |
| Crary's standardization | `ParRed.subst` (Lemma 1), `ParRed.toStrong` (6), `ParRedInt.postpone` (7), `ParStar.bifurcate` (9); `ncStep_postpone` (Lemma R) | `Prophecy/Par/*.lean`, `Prophecy/Par.lean` |
| Single-process completeness / soundness | `proc_completeness`; `ParRed.strip`, `proc_soundness` | `Prophecy/Completeness.lean`, `Prophecy/Soundness.lean` |

## Status and open items

- **pn-tight typing** (`docs/PN_TIGHT.md`).  A value mentions exactly the processes of its
  type: `TApp` is algorithmic (the function keeps its own latent row, contained in the
  ambient one), arrow subtyping keeps `pnTy`, and `TAbs`/`THandle` (`TkTight`) allow no
  participant slack.  So typed terms are tight and projection commutes with substitution
  exactly.  The prophecy relation is `compute`, `prune`, `commute`, `handleRet`, `bottom`,
  `botVar`, `muUnfold`.  The cost is expressivity: a higher-order function can no longer be
  used at a type with a wider latent row.
- **Deadlock freedom** needs no confluence: soundness along the run, normalization,
  progress, and completeness at a normal form.  Process determinism replays a typed
  receive.  Write-up: `docs/history/GLOBAL_TIGHT.md`, stages 9–10.
- **Prophecy soundness** carries three premises a downstream user must discharge: the
  real step's result is typed, offers in evaluation position have distinct labels, and the
  network is `SelectCoherent` (see `Choreff/CLAUDE.md`, Prophecy soundness).
- **Deferred clean-ups**: `docs/DEFERRED.md`.  **Proof golfing**: `docs/GOLFING.md`.
- **Paper-style write-up of the prophecy argument**: `docs/STANDARDIZATION.md`.

## Conventions

- **Term variables**: de Bruijn indices (`Nat`); index 0 = innermost binder.
- **Process names**: `String` (no binding structure), collected by `pnTy`, `pnChoreo`, `pnVal`,
  `pnCHandler`.  **Process context** `Θ : Finset PName`; **term context** `Γ : List Ty`.
- **Effect sets**: `EffSet := Finset Effect` (`Common.lean`; subtyping = subset), written
  `∅`, `{e}`, `insert e ē`; short lemma names in namespace `EffSet` (`mem_insert`, …);
  `Effect = { name : EffName; params : List PName }`.
- **Global environments**: `F : List CEffSig` (effect signatures), `D : List CProcDef` /
  `List ProcDef` (procedure definitions), passed as parameters everywhere.
- **Well-formed term contexts**: `Choreo.WFTyCtx Γ` (every type in `Γ` is `TyEffNodup`), an
  `abbrev`, so `hΓ t ht` still works; build it with `hΓ.cons`, `.append`, `WFTyCtx.nil`, and
  `simp` splits it with `cons_iff` / `append_iff`.  It sits next to `hWFF`/`hWFD` in statements.
- **Typing judgments**: `TypedC F D Θ Γ M T ē` (Choreo) and `TypedN F D Θ Γ P τ ē` (Network).
- **Names** follow Mathlib: theorems `snake_case`, with a referenced type written in
  `lowerCamelCase` (`tySub_bot_of_typed_bot`); types and `Prop`s `UpperCamelCase`; data
  `lowerCamelCase`.  Lemmas about a judgment live in its namespace so dot notation works
  (`hM.inv_app hWFF hWFD hΓ` for `TypedC.inv_app hWFF hWFD hΓ hM`).
  No `lem_`/`thm_` prefixes; paper labels go in docstrings.  `lemma` and `theorem` are
  both used: former `lem_` results are `lemma`.
- **Imports** are minimal (computed from use; see `scripts/`); Mathlib is imported only in
  `Common.lean`.

## Maintenance scripts (`scripts/`, run from `formal/`)

| Script | Use |
|---|---|
| `lake env lean scripts/Reach.lean` | Dead-code report: declarations no main result uses (`unreached.tsv`).  Its root list mirrors `Results.lean`.  Currently 78, all unused members of mutual blocks. |
| `lake env lean scripts/NeededWF.lean` | `neededWF.tsv`: for each declaration with `WFEffSigs`/`WFProcDefs` arguments, whether each is really needed (used other than by passing it to an unneeded position; greatest fixpoint over proof terms).  Only `._f` auxiliaries of structural recursion are reported unneeded. |
| `lake env lean scripts/Lint.lean` | Batteries `#lint` (accepted reports listed in the file) |
| `lake env lean scripts/Deps.lean && python3 scripts/min_imports.py` | Recompute minimal imports; then `python3 scripts/fix_opens.py` drops stale `open` names |
| `python3 scripts/keywords.py fill` / `apply` | Choose `theorem`/`lemma` per declaration in `scripts/renames.tsv` |
| `scripts/renames.tsv` | Old → new names of the 2026-10 reorganization; `apply_renames.py` and `rename_docs.py` apply such a table to code and Markdown |
| `split_file.py`, `delete_dead.py`, `Decls.lean`, `make_renames.py` | Tools used for the reorganization (file splitting, dead-code deletion, the rename table) |

`lake exe shake` gives wrong suggestions for this project; use `min_imports.py` instead.
