# EnChor Formalization

Lean 4 formalization of EnChor, a choreographic programming language with effect handlers.
The reference document is `lyx/choreo-par.lyx`.  Module-by-module guide: `EnChor/CLAUDE.md`.
Design notes: `docs/` (index in `docs/README.md`).

## Two-Language Design

- **Choreo** — the *choreography* language: a global, bird's-eye-view program over named processes.
- **Network** — the *network* language: a process for every name (`PName → Exp`), `⊥` at
  every process that takes no part.

**EPP** (endpoint projection) maps a choreography to a network by projecting each
participant's local behavior.  It is a relation (`ProjCExp`), and it is deterministic.
The network side is related to the projection through the auxiliary **prophecy**
reduction `⇝` (`Prophecy/`), which lets a network be "behind" `⟦M⟧` by administrative steps.

## Main results

`EnChor/Results.lean` lists them (§7, then Appendix A; `README.md` is the reviewer-facing
counterpart of this file) and checks that each depends on the standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).  The development is `sorry`-free.

In the paper's order (numbers as in `trdraft.pdf`, the extended version, §7):

| Paper | Declaration | File |
|---|---|---|
| Lemma 1 (filling a typed context) | `Choreo.TypedEC.fill_typed` | `Choreo/Typing/EvalCtx.lean` |
| Lemma 2 (decomposing `ℰ[M]`) | `Choreo.TypedC.decompose_fill` | `Choreo/Typing/EvalCtx.lean` |
| Theorem 1 (Preservation, any `ChoreoStep`) | `Choreo.ChoreoStep.preservation` | `Choreo/Preservation.lean` |
| Theorem 2 (Progress with Effects) | `Choreo.TypedC.progress_eff` | `Choreo/Progress.lean` |
| Corollary 1 (Progress) | `Choreo.TypedC.progress` | `Choreo/Progress.lean` |
| Lemma 3 (normal forms exist) | `exists_normalForm` | `Choreo/NormalForm.lean` |
| Theorem 3 (Modularity of EPP) | `ProjCExp.modularity` | `Projection/Modularity.lean` |
| Theorem 4 (EPP preserves typing) | `proj_type_preservation` | `Projection/TypePreservation.lean` |
| Corollary 2 (`⟦𝔻⟧` well-typed) | `proj_wfProcDefs` | `Projection/TypePreservation.lean` |
| Lemma 4 (`⟦𝔽⟧` well-typed) | `proj_wfEffSigs` | `Projection/TypePreservation.lean` |
| Lemma 5 (normalizing steps, `⟦M₁⟧ ⇝* ⟦M₂⟧`) | `projection_normal` | `Projection/Completeness/Normal.lean` |
| Theorem 5 (Prophecy Theorem), for `𝒩 ⇝* ⟦M⟧`; soundness at a normal form | `Prophecy.completeness`, `Prophecy.soundness` | `Prophecy/Completeness.lean`, `Prophecy/Soundness.lean` |
| Theorem 6 (Projection Theorem); soundness at a normal form | `projection_completeness`, `projection_soundness` | `Projection/Completeness.lean`, `Bisim/Soundness.lean` |
| Theorem 7 (weak bisimulation, with handlers) | `weak_bisim_complete`, `weak_bisim_sound` | `Bisim/Bisimulation.lean` |
| Theorem 8 (Deadlock Freedom, with handlers) | `deadlock_freedom` | `Bisim/DeadlockFreedom.lean` |
| — (network subject reduction, silent steps) | `Network.ProcRed.preservation`, `Network.ProcStep.preservation` | `Network/Preservation.lean` |

Also kept as stated in the submitted paper draft (not used by the results above):
`exists_commuteNF` (`Choreo/NormalForm.lean`) and `NormalForm.unique_decomp`
(`Choreo/UniqueDecomp.lean`).

**Projection soundness**: if `⟦M⟧ →μ 𝒩'` for a typed, closed `M` in normal form, then `M →μ M'` with `𝒩' ⇝* ⟦M'⟧`.  The `⇝*` cannot
be dropped: a handler participant with no part left in the body returns early; the
choreography matches it with `retEarly`, which peels the `handle` into a `let` for *every*
participant, and those still in the body catch up by `handleRet`.  The normal-form
hypothesis is kept in the statement; `weak_bisim_sound` discharges it (normalization, then
`Prophecy.soundness`), and there a silent step may be absorbed by zero choreography steps.
(A `let` annotation mentioning a process the bound term does not is untypable:
`Examples/Tightness.lean`.)

There is no network-level progress theorem; none is planned.

### Differences from the paper

Checked against the extended version of 2026-11-30 (`trdraft.pdf`; figure numbers in the
Lean comments follow it), after branches `paper-alignment`
and `paper-sync`: Booleans as the only constants and base type; the draft's names —
expressions `CExp`/`Exp`, actions `CAction`/`Action`, one `Observable`; the network's `fix`
is a recursive offer binding only `k`, with no separate fixpoint value; no muBot, [NTRaise]
with effects, steppability on `pn(𝒜)`, total networks, the prophecy theorem for `⟦M⟧`).
The paper leaves implicit `hWFF`/`hWFD`, projectability as a `ProjCExp` derivation, and distinct offer labels.  Remaining
differences:
- **`if`** carries its owner in Lean (`ite p`); the paper reads it off the scrutinee's type
  (§6).
- **Well-formed definitions**: Lean's `WFEffSigs`/`WFProcDefs` also require distinct names,
  distinct parameters, a non-empty parameter list (definitions) and distinct parameters in
  every effect of a type (`TyEffNodup`).
- **Projection of `handle`** at a non-parameter requires `p ∉ pn(M)` (`handle_handler`);
  the paper's "else if p ∈ pn(H)" omits it, since typing makes it vacuous.  Kept as is in
  both (decided 2026-10); at most a sentence in the artifact.
- **Prophecy theorems**: `Prophecy.completeness`/`soundness` are the paper's form, for
  `𝒩 ⇝* ⟦M⟧` with `M` closed, typed and effect-free (for soundness, in normal form);
  distinct offer labels in `𝒩` stay a hypothesis of soundness.  They are proved from
  `Prophecy.net_completeness`/`net_soundness`, stated for any network with explicit
  premises (the network after the real step is typed; for soundness, offers have distinct
  labels and the target is `SelectCoherent`), which `TypedRel.step_typed` and
  `proj_selectCoherent` discharge.

## Directory structure

```
EnChor.lean          -- imports every module, grouped by directory
EnChor/
  Common.lean         -- PName, BrLabel, Effect, EffSet, Observable; the only Mathlib imports
  Results.lean        -- the main results, with an axiom check
  Choreo/             -- choreographies
    Syntax, Subst, Typing, Semantics, EvalCtxShift
    Typing/           -- Subtyping, EvalCtxBasic, RenamePNames, PNames, Weakening,
                      --   Inversion, Substitution, EvalCtx, EffectErase
    Progress, Preservation, Tightness
    NormalForm, NextStep, UniqueDecomp
  Network/            -- per-process networks
    Syntax, Subst, Typing, Semantics, Shift, EvalCtx, Determinism, Preservation
    Subst/            -- Shift (shift/subst algebra), Comp (the substitution lemma)
    Typing/           -- Basic, Inversion, Weakening, Substitution, EvalCtx, RenamePNames
  Projection/         -- EPP
    Defs, Determinism, Shift, Bot, FreeVars, Modularity, EvalCtx, EvalCtxShift, Types,
    TypePreservation, Substitution, SubstEq, Rename, Preservation, RedexToRedex
    Completeness/     -- Ctx, Normal, RedStarAt, Lift, Redex, Parts
    Completeness
  Prophecy/           -- the prophecy relation and its two theorems
    Defs, Ctx, Preservation, Substitution (+ Substitution/Step)
    Par (+ Par/Basic, Par/Internal, Par/ToStrong)        -- Crary's standardization
    Completeness (+ Completeness/Net, Completeness/Retype, Completeness/Postpone)
    Soundness (+ Soundness/Net, Soundness/OfferTrack, Soundness/RootStrip, Soundness/RaiseFwd)
  Bisim/              -- weak bisimulation and deadlock freedom
    Decomp, Relation, Soundness, Bisimulation, Typed, DeadlockFreedom,
    RecvTrack, OfferNe, Nodup, NetRun, Measure
  Examples/           -- Tightness (what tight typing allows and rules out)
docs/                 -- design notes (docs/README.md); docs/history/ for experiment logs
scripts/              -- maintenance tools (below)
```

Where a file has a directory of the same name (`Prophecy/Par.lean` and `Prophecy/Par/`),
the directory holds its supporting lemmas and the file holds the main theorem.

## Supporting results

| Result | Declaration | File |
|---|---|---|
| The de Bruijn substitution lemma | `Network.substExp_comp` (+ `Val`/`Handler`/`Brs`) | `Network/Subst/Comp.lean` |
| Reductions survive shifting / substitution | `Network.ProcRed.shift`, `Network.ProcRed.subst` | `Network/Shift.lean`, `Prophecy/Substitution/Step.lean` |
| Process determinism | `Network.ProcStep.det` | `Network/Determinism.lean` |
| One `ChoreoRed` step preserves typing | `Choreo.ChoreoRed.preservation` | `Choreo/Preservation.lean` |
| Typing of the `handle` rule's continuation | `Choreo.TypedC.handle_continuation` | `Choreo/Progress.lean` |
| Tightness: a value mentions exactly its type's processes; typing implies tightness | `Choreo.TypedC.pnVal_eq_pnTy`; `Choreo.TypedC.spineTight` | `Choreo/Typing/PNames.lean`, `Choreo/Tightness.lean` |
| What a typed `M` can do next at `p` | `Choreo.TypedC.next_step_eff`, `Choreo.TypedC.next_step` | `Choreo/NextStep.lean` |
| EPP is deterministic | `ProjCExp.inj_eq` (+ `ProjVal`/`MergeExp`/handler variants) | `Projection/Determinism.lean` |
| `p`'s projection is `⊥` iff `p ∉ pn(M)` | `ProjCExp.eq_bot_iff`, `ProjVal.eq_bot_iff` | `Projection/Bot.lean` |
| EPP preserves typing / procedure well-formedness | `proj_type_preservation`, `proj_wfProcDefs` | `Projection/TypePreservation.lean` |
| Projection commutes with shifting | `ProjCExp.shift` (+ variants); `proj_frame_shift`, `proj_frame_shift_bot` | `Projection/Shift.lean`, `Projection/EvalCtxShift.lean` |
| Projection commutes with substitution, exactly | `proj_subst_eq` | `Projection/SubstEq.lean` |
| `M[x := V]` still projects; merges can be rebuilt | `proj_cexp_subst_total`, `MergeExp.subst_lift` | `Projection/Substitution.lean` |
| Projection commutes with process-name renaming | `proj_substPNames` | `Projection/Rename.lean` |
| Projectability is preserved by every `ChoreoStep` | `proj_step_preserves` (+ `proj_red_preserves`, `proj_handle_red_preserves`) | `Projection/Preservation.lean` |
| A redex projects to a process that can step | `proj_redex_to_redex` | `Projection/RedexToRedex.lean` |
| `.ε` steps are matched by prophecy steps | `projection_normal_step`, `projection_normal_ctx`, `projection_normal` | `Projection/Completeness/Normal.lean` |
| Prophecy reduction preserves typing | `prophecyRed_preservation`, `preservation_prophecy` | `Prophecy/Preservation.lean` |
| Prophecy steps and substitution | `prophecy_sub`, `sub_prophecy` | `Prophecy/Substitution.lean` |
| Standardization, after Crary (appendix A) | `ParRed.subst` (Lemma 7), `ncStep_postpone` (8), `ParRed.toStrong` (9, Main Lemma), `ParRedInt.postpone` (10), `ParRedInt.raise_inv` (11), `ParStar.bifurcate` (12), `ParIntStar.push` (13) | `Prophecy/Par/*.lean`, `Prophecy/Par.lean`, `Prophecy/Completeness/*.lean` |
| Single-process completeness (Theorem 9) / soundness | `proc_completeness`; `ParRed.strip`, `proc_soundness` | `Prophecy/Completeness/Net.lean`, `Prophecy/Soundness/Net.lean` |

## Status and open items

- **pn-tight typing** (`docs/PN_TIGHT.md`).  A value mentions exactly the processes of its
  type: `TApp` is algorithmic (the function keeps its own latent row, contained in the
  ambient one), arrow subtyping keeps `pnTy`, and `TAbs`/`THandle` (`TkTight`) allow no
  participant slack.  So typed terms are tight and projection commutes with substitution
  exactly.  The prophecy relation is `compute`, `prune`, `commute`, `handleRet`, `bottom`,
  `botVar`, `fixUnfold`.  The cost is expressivity: a higher-order function can no longer be
  used at a type with a wider latent row.
- **Deadlock freedom** needs no confluence: soundness along the run, normalization,
  progress, and completeness at a normal form.  Process determinism replays a typed
  receive.  Write-up: `docs/history/GLOBAL_TIGHT.md`, stages 9–10.
- **Prophecy soundness**: `net_soundness` carries three premises (the real step's result
  is typed, offers in evaluation position have distinct labels, the network is
  `SelectCoherent`); `Prophecy.soundness` discharges the first and third for `⟦M⟧` and keeps
  distinct labels as a hypothesis, which `BisimRel` supplies.
- **Deferred clean-ups**: `docs/DEFERRED.md`.  **Proof golfing**: `docs/GOLFING.md`.
- **Paper-style write-up of the prophecy argument**: `docs/STANDARDIZATION.md`.

## Conventions

- **Term variables**: de Bruijn indices (`Nat`); index 0 = innermost binder.
- **Process names**: `String` (no binding structure), collected by `pnTy`, `pnCExp`, `pnVal`,
  `pnCHandler`.  **Process context** `Θ : Finset PName`; **term context** `Γ : List Ty`.
- **Effect sets**: `EffSet := Finset Effect` (`Common.lean`; subtyping = subset), written
  `∅`, `{e}`, `insert e ē`; short lemma names in namespace `EffSet` (`mem_insert`, …);
  `Effect = { name : EffName; params : List PName }`.
- **Global environments**: `𝔽 : List CEffSig` (effect signatures) and `𝔻 : List CProcDef`
  (procedure definitions), passed as parameters everywhere; on the network side `𝔽`/`𝔻` too,
  or `𝔽n`/`𝔻n` (`⟦𝔽⟧`, `⟦𝔻⟧`) when a lemma also binds the choreography ones.
- **Well-formed term contexts**: `Choreo.WFTyCtx Γ` (every type in `Γ` is `TyEffNodup`), an
  `abbrev`, so `hΓ t ht` still works; build it with `hΓ.cons`, `.append`, `WFTyCtx.nil`, and
  `simp` splits it with `cons_iff` / `append_iff`.  It sits next to `hWFF`/`hWFD` in statements.
- **Typing judgments**: `TypedC 𝔽 𝔻 Θ Γ M τ ē` (Choreo) and `TypedN 𝔽 𝔻 Θ Γ P τ ē` (Network).
- **Variable names**, as in the paper: frames `ℱ` (the network one `ℱn` when a lemma binds
  both), evaluation contexts `ℰ` (the network one `ℰn` when a
  lemma binds both), answering contexts `𝒜` (lists `𝒜s`), full choreography contexts `C`,
  networks `𝒩` (`Ñ` for the paper's `𝒩̃`, since Lean identifiers take no combining tilde),
  handlers `H` (both languages; the projected one `Hn`), choreography values `V` and
  expressions `M` (network ones stay `v` and `P`), choreography types `τ` in `Choreo/` and in
  the paper's results (elsewhere `T`/`t`, since network types are `τ`).  Lowercase names
  remain where the capital one was already taken in a declaration.
- **Closures** are `Relation.ReflTransGen` of a one-step relation, named `…Star`:
  `Network.ProcEpsStar`, `Network.NetTauStar`, `Choreo.ChoreoNormStar`,
  `Choreo.ChoreoCommuteStar`, `ProphecyProcRedStar`, `ParStar`, `ChoreoTauStar`.  Induct
  with `Relation.ReflTransGen.head_induction_on` (or the default `refl`/`tail`).
- **Step labels**, as in the paper: an action `a` labels a notion of reduction (`CAction`
  on `ChoreoRed`, `Network.Action` on `ProcRed`/`ProcStep`; `a'` for the network action
  when a lemma binds both), an observable `μ` labels an evaluation step (`Observable` on
  `ChoreoStep`/`NetStep`).  An answering context bound next to an action is `A` (𝒜).
- **Comments** cite the paper by its printed theorem names and numbers ("Theorem 6
  (Projection Theorem)"), never by TeX labels, the `.lyx` source, or branch names.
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
| `lake env lean scripts/Reach.lean` | Dead-code report: declarations no main result uses (`unreached.tsv`).  Its root list mirrors `Results.lean`.  Currently 85, none of it removable: 72 unused members of mutual blocks (a mutual theorem compiles to one auxiliary definition, so a companion such as `substVal_comp` is needed by `substExp_comp`'s proof without being named), 11 `EffSet` short-name / `pnEffSet` lemmas (kept as API), and 2 instances (`deriving Repr` on `Effect`; `Decidable HandlerAbsent`). |
| `lake env lean scripts/NeededWF.lean` | `neededWF.tsv`: for each declaration with `WFEffSigs`/`WFProcDefs` arguments, whether each is really needed (used other than by passing it to an unneeded position; greatest fixpoint over proof terms).  Only `._f` auxiliaries of structural recursion are reported unneeded. |
| `lake env lean scripts/Lint.lean` | Batteries `#lint` (accepted reports listed in the file) |
| `lake env lean scripts/Deps.lean && python3 scripts/min_imports.py` | Recompute minimal imports; then `python3 scripts/fix_opens.py` drops stale `open` names |
| `python3 scripts/keywords.py fill` / `apply` | Choose `theorem`/`lemma` per declaration in `scripts/renames.tsv` |
| `scripts/renames.tsv` | Old → new names of the 2026-10 reorganization; `apply_renames.py` and `rename_docs.py` apply such a table to code and Markdown |
| `scripts/renames_paper_sync.tsv` | Old → new names of branch `paper-sync` (2026-11: the draft's names, Booleans, `fix` as a recursive offer); `-` marks a deleted declaration |
| `split_file.py`, `delete_dead.py`, `Decls.lean`, `make_renames.py` | Tools used for the reorganization (file splitting, dead-code deletion, the rename table) |

`lake exe shake` gives wrong suggestions for this project; use `min_imports.py` instead.
