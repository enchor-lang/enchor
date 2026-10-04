# One globally tight term plus a narrowing prophecy rule (branch `global-tight`)

Branched from `derivation-bisim` (per-process views), with `derivation-combos`
merged in for its design-space analysis and counterexamples.  This is row 8 of
`DERIVATION_COMBOS.md`: instead of one view per process, keep **one** official
choreography whose `let` annotations are tight, and let the network follow each
re-tightening with a new prophecy rule.  Everything marked **(Lean)** builds,
`sorry`-free, with standard axioms only.

Motivation: `derivation-bisim`'s views bisimulation is handler-free because handler
rules' side conditions mention all of `p̄`, and per-process views disagree on them.
With a single term there is nothing to transport.

## Stage 1: the `narrow` rule, threaded through the prophecy metatheory (done)

    (λx:τ. B) Q  ⇝  (λx:τ'. B) Q        τ' ≤ τ,  pn(τ') ⊆ Θ,  Q : τ' | ē' ⊆ ē

- **(Lean)** `ProphecyRed.narrow` (`Prophecy/Defs.lean`).
- **(Lean)** `Network.narrowing` (`Prophecy/Ctx.lean`): typing under a pointwise
  narrower context.
- Cases were added to: preservation, substitution, shift, `raise_prophecy`,
  `raise_prophecy_converse`, `ProphecyRedNC`, Lemma R (silent and labelled),
  Lemma 6, `ParRedInt.raise_inv`, `isVal_iff`, offer tracking, `root_strip` and
  `raise_fwd`.
- Every case mirrors `bottom`, the other root rule on an application headed by a
  value.  The typed side condition travels exactly as `handleRet`'s does.
- `net_completeness`, `net_soundness`, `ParStar.bifurcate`, `projection_completeness`
  and the views bisimulation are **unchanged in statement** and all still build.
- Cost: ~350 lines, no new difficulty.
- The `recv` retyping (labelled Lemma R, `root_strip`) worked as for `handleRet`.  A
  received constant forces every domain in sight to its base type.
- `Deriv/Annots`' `Move` now excludes narrowing, since narrowing is exactly the step
  that refutes `Obstruction.no_move`.

## Stage 2: re-tightening one `let` at another process is one `narrow` (done)

`Bisim/Global.lean`:

- **(Lean)** `ProjChoreo.agree` (with `ProjVal`/handler variants, `pnChoreo_agree`):
  projection depends on the context only through *which entries mention the
  process* (`CtxAgree`).
- **(Lean)** `proj_let_retighten_other`: re-tightening `let x : t = M₁ in M₂` at `q`
  (annotation `t ↦ eraseP q t`) changes, at `r ≠ q`, **only the `let`-λ's
  annotation**.
  - An observer's projection is identical, and a participant's body projection is
    identical.
  - This is `CtxAgree` plus `mem_pnTy_eraseP_iff`: `eraseP q` keeps every other name.
  - So no cascade happens at other processes; a cascade only appears through the
    retightening of later `let`s, see below.
- **(Lean)** `let_retighten_narrow`: the matching network step is a single
  `ProphecyRed.narrow` at the `let`'s projected indices.
  - The subtyping side condition is `lem_projTy_TySub ∘ eraseP_sub`.
  - The typing side condition is `proj_type_preservation ∘ strengthen`.

## Stage 3: the completeness half, one official term, handlers included (done)

`Bisim/Global.lean`.  All proved, standard axioms only.

**Only the evaluation spine needs to be tight.**  `projection_completeness` uses
tightness only through `TightCtx` of the step's evaluation context.
- The spine is the holes of `V •`, `if_p • …`, `let x = • in M`, `handle • with H`,
  `let x = M in •` and `select l •`.
- Values, branches and handler clauses are off the spine.
- Narrowing then happens only at evaluation positions, where the pinned-index layer
  lemmas (`proj_frame_pair_typed`, `proj_ansCtx_pair_typed`) apply.
- `RedStarAt` (which quantifies over all indices) cannot carry `narrow`'s typed side
  condition: nothing relates an arbitrary ambient row to the projected one.

| name | statement |
|---|---|
| `SpineTight`, `SpineTight.fill` | spine tightness; gives `TightCtx` for every decomposition |
| `spineRetight`, `spineRetightAll` | re-tighten the spine at one or all processes |
| `TypedC.narrowCtx` | Choreo typing survives a pointwise-narrower context |
| `spineRetight_typed`, `spineRetightAll_typed/_tight` | typed at the same type, spine-tight at every process |
| `spineRetight_pn_ne`, `spineRetight_tight_ne` | re-tightening at `q` keeps every other process's names and tightness |
| **`projection_completeness_spine`** | `projection_completeness` assuming only spine tightness |
| `ProjChoreo.agree`, `proj_let_retighten_other`, `let_retighten_narrow` | Stage 2 |
| `spine_frame_lift` | lift a pinned hole chain through one evaluation frame |
| **`proj_spineRetight_other`** | at `r ≠ q`: `⟦M⟧_r ⇝* ⟦spineRetight q M⟧_r` at the projected indices |
| **`proj_spineRetight_self`** | at `q` itself: the same, by β with `⊥` and collapses only (`proj_retight` restricted to the spine) |
| `retightAll_chain` | the chain for re-tightening at a list of processes |
| `GOfficial`, `GRel`, `GRel.pre`, `gfinish` | the single-term relation |
| **`global_simulation`** | a step of the official term is matched by `→τ* →μ` of the network (nothing for `.norm`), and the relation holds for the re-tightened successor |
| **`GRel.init`** | the projection of any typed choreography is related to its official form |

**How the at-`r ≠ q` chain works.**  At every spine `let` whose annotation is erased
there is one `narrow` step (Stage 2).  Its body is recursed into under the narrowed
binder; the body's projection is unchanged there by `ProjChoreo.agree`.  Cascades
(`let y = x in …`) are just more spine `let`s.  At the leaving process nothing
narrows: its `let`s go from in to observer, and the network gets there by a real β
and substitution collapses.

**What this buys over views** (`derivation-bisim`):
- No `NoHandle` hypothesis.  The views simulation is handler-free because the
  handler rules' side conditions mention all of `p̄` and views disagree on them.
  With one term there is nothing to transport.
- No per-process views; one official term, re-tightened after each step.
- The price is the `narrow` prophecy rule (Stage 1).  Its threading through the
  metatheory was routine.

## Stage 4: the bisimulation with one official term, handler-free (done)

`Bisim/GlobalSound.lean`, `Bisim/GlobalBisim.lean`.  All proved, standard axioms only.

**What changed from the views proof.**  Every process projects the official term
itself, so nothing is transported between views.
- `lem_chorNextStep(Eff)` now needs only spine tightness (`SpineTight`, moved to
  `Choreo/Semantics.lean`; `TightC.toSpine` keeps the views proof building).  Every
  use of tightness in it was at an evaluation position.
- `view_retight` becomes `retightAll_chain`.
- The pairing arguments (`decomp_shared`, `sel_positions_agree`, `proj_offer_partner`,
  `redex_label`) are reused unchanged.

| name | statement |
|---|---|
| `g_redex_label` | an active process's step is at a redex of the official term, and the label determines the redex |
| `g_active`, `g_passive` | acting/passive processes reach the projection of the re-tightened successor |
| `g_soundness_tau/com/sel`, `g_soundness` | a step of the official term's projection is matched by a choreography step |
| `g_selectCoherent` | the projection network is `SelectCoherent` (`net_soundness`'s premise) |
| **`g_soundness_rel`** | soundness for any related network, through `net_soundness` |
| `Choreo.spineRetight_same`, `GRel.norm`, `GRel.normRed`, `GRel.retightAll` | re-tightening only changes annotations; `.norm` steps and re-tightening keep the relation |
| `GBisim`, **`gbisim_normalize`**, **`gbisim_complete`**, **`gbisim_sound`**, **`gbisim_init`** | the packaged bisimulation, as on the views branch |

Hypotheses are the same as `derivation-bisim`'s `bisim_*`:
- handler-free official term and procedure bodies (`NoHandle`, `NoHandleDefs`);
- for soundness, the official term in normal form (`gbisim_normalize` supplies it);
- `net_soundness`'s two network-side premises (typed result, distinct offer labels).

## Stage 5: handlers, analysis (not built)

The completeness half already covers handlers (`global_simulation`).  Soundness uses
handler-freeness only in `redex_label` (and in `normalForm_of_same`, see the end of
this section).  Classifying the handler redexes shows three easy cases and two real
obstacles.

**Easy cases.**  At a participant `r` of a `handle`, `return_` or `retEarly` step,
the projected root step is `pHandle` or `pReturn`: silent, and matched by that very
choreography step.

**Obstacle 1: `retEarly`'s side condition** (resolved in stage 6).  `retEarly` fired only if the return
annotation `T_ret` mentions no absent participant.  A handler participant `r` absent
from the body projects to `handle ⊥ with ⟦H⟧_r` and returns at once.  If `T_ret` has
slack at `r`:
- the choreography must wait for the body to become a value;
- the network does not wait;
- `T_ret` is written in the program, so spine re-tightening does not tighten it.

Two fixes:
- **(1a) Build the erasure into the rule:**
  `handle_p̄ M with H ↦^{A} let x : erase_A(T_ret) = M in H.retBody`, with
  `A = p̄ \ pn(M)`, and no side condition.
  - Typing is `strengthen`: it also drops `H.eff` from the row, because every `q ∈ A`
    is a parameter of `H.eff`.  `retBody` then types under the narrower binder by
    `narrowCtx`.
  - Present participants follow with `handleRet` then one `narrow`.
  - Absent participants follow with `pReturn` then the substitution collapse of
    `proj_retight`.
  - No new prophecy rule is needed.  The cost is moving `eraseP`/`strengthen` below
    `thm_preservation`, and redoing `proj_retEarly_redex`.
- **(1b)** Re-tighten `T_ret` as part of the spine.  This needs a *second* narrowing
  rule, for handler annotations, including the `fix` that out-of-scope participants
  project to.

**Obstacle 2: out-of-scope observers unroll early.**  Take `s` out of scope of `H`
(not a parameter of `H.eff`) but mentioned in its clauses, with no part in the body.
- `s` projects to `fix … ⊥`, which unrolls at once (`pFix`, `pApp`) to the merged
  offer it will wait on (`SlackSoundness.Early.s_unroll`).
- If `retEarly` is enabled (some parameter is absent), this τ is matched by the
  choreography's `retEarly` τ.
- If every parameter is in the body, the choreography has no τ at all (e.g.
  `handle_{p,q} com_{p,q}(…) with H`, clauses selecting towards `s`).  The τ must be
  absorbed.  But `GRel` needs `N_s ⇝* ⟦M⟧_s`, and no prophecy step folds the unrolled
  `fix` back.
- So `g_soundness_rel` is **false as stated** once handlers are allowed.  The step is
  harmless: internal and deterministic, and `s` then waits on an offer.  The
  *relation* is what cannot express it.  Argued here, not yet machine-checked.

Two fixes:
- **(2a) EPP:** project an out-of-scope participant with no part in the body directly
  to the unrolled form.  When such a participant leaves the body later, the network
  unrolls behind the projection, which `⇝*` already allows.  The cost is a new
  `ProjChoreo` case, rippling through every projection lemma.
- **(2b) Relation:** let the network run ahead of the projection by silent steps,
  `N_r ⇝* X` with `⟦M⟧_r →τ* X`.  Soundness absorbs such a step.  Completeness then
  needs silent steps to commute with the matched step and with prophecy chains.
  Processes are deterministic (`DF.net_diamond`) and prophecy has a strip lemma
  (`ParRed.strip`), so this looks provable, but it is a new layer.

**Normal forms.**  With handlers, `commute`'s side condition reads `let` annotations
through variables' types.  So re-tightening can change what is a normal form, and
`gbisim_normalize` must alternate `.norm` steps with re-tightening.  It then needs a
termination measure that ignores annotations (`lambdaCount`/`commutePotential`, as in
`DF/Measure.lean` on `derivation-bisim`).

**Not an obstacle:** the `handle` rule's `SteppableAll` constrains only the context
*between* `handle` and `raise`.  The outer context needs one steppable participant,
as for any `.parts` step.  A blocking `let` between them is commuted out in normal
forms whenever the handler's participants are not all blocked.

## Stage 6: obstacle 1 resolved, completeness with no side condition (done)

`Bisim/GlobalRet.lean`.  All proved, standard axioms only (build: 750 jobs).

**The design choice.**  The rule keeps its result `let x : T_ret = M in H.retBody` and
simply drops the `T_ret` side condition (`Choreo/Semantics.lean`).  The reason: under
derivation-based EPP the `let` annotation is not really there.  Projection reads the
type of the bound term, so both the choreography before a step and the one after it
are taken tight, and the successor the network is related to is the tight one:

    Mt = C[let x : eraseAll_A(T_ret) = M in H.retBody],   A = p̄ \ pn(M)   (`absentOf`)

This is fix (1a) moved from the rule into the relation.  The semantics stays as small
as possible, and the erasure lives where EPP needs it.

**How each process follows** (`proj_retEarly_redex_tight`):
- A participant of the body applies `handleRet`, then one `narrow` from `⟦T_ret⟧_r` to
  `⟦eraseAll_A T_ret⟧_r`.  `narrow`'s side condition is the body typed at the tight type
  (`strengthenAll`).  `h.eff` drops out of its row because `A` is nonempty and every
  `q ∈ A` is a parameter of `h.eff`.
- An absent participant takes the real step `pReturn`, giving `⟦retBody⟧[⊥]`.  The
  substitution collapse of `proj_retight` then brings it to the projection of the
  dropped `let`.  The variable is typed at `T_ret` by subsumption from the tight type,
  and projects to `⊥`.
- An out-of-scope participant unrolls `fix` (`outScope_handler_chain`).  Its projection
  of the body is unchanged (`ProjChoreo.agree`), because `r ∉ A`.
- A process not in the handler has `⊥` on both sides (`pn_retEarly_tight_sub`).

| name | statement |
|---|---|
| `pn_retEarly_tight_sub` | the tight result mentions no new process |
| `proj_retEarly_redex_tight` (`_star`) | redex level: acting processes `pReturn` then `⇝*`; others `⇝*` |
| `projection_completeness_retEarly` | `⟦C[handle M with H]⟧ →τ 𝒩' ⇝* ⟦Mt⟧` (lifts via `proj_ctx_lift_step_H`/`_star_H` and `retEarly_tight_holeTyped`) |
| `proj_letIn_eraseAll_exists` | the tight `let` stays projectable |
| `gsim_core` | the shared tail of the simulation, for any typed, projectable successor |
| **`global_simulation_tight`** | `global_simulation` with **no `StepRetTight` premise**: the successor is `spineRetightAll Θ Mt`, with `Mt = M'` or the tight `retEarly` successor |

`global_simulation` (with the premise) is kept.  The handler-free `gbisim_complete`
discharges its premise via `NoHandle` and still uses it.

## Stage 7: obstacle 2, fix (2b) — the network may run ahead by silent steps (done, handler-free soundness)

`Bisim/GlobalAhead.lean`, `Bisim/GlobalAheadSound.lean`.  All proved, standard axioms only
(build: 752 jobs).

**The relation.**  `GRel` asked `P ⇝* ⟦M⟧_r` for each process.  `GRelA` asks

    P ⇝* X   and   ⟦M⟧_r →τ* X        (any silent run of the projection)

`GRel ⊆ GRelA` (`GRel.toA`, empty runs).  An out-of-scope observer's early `fix`
unrolling is now just a silent run of its projection.  At network level: `Ahead`,
`AheadEntry`, `NetAhead` (relative to a reference network, in practice `⟦M⟧`).

**Completeness** (`global_simulation_ahead`, handlers included, no side condition).
- `push_ahead`: a prophecy chain `Q ⇝* Q'` pushes past a silent run `Q →τ* X`, giving
  `Q' →τ* X'` with `X ⇝* X'`.  This is `proc_soundness` one step at a time; a silent step
  never meets `OfferFail`.  Passive processes use it.
- `net_ahead_complete`: an acting process whose step is not silent has an empty run
  (`run_zero`, by determinism `DF.ProcStep.det`), so `net_completeness` applies.  A silent
  acting process has either an empty run (the network takes the step) or has already
  taken it (determinism: the run starts with it).  In the second case the network does
  nothing, and weak simulation allows that.
- `tight_successor` (factored out of `global_simulation_tight`, `GlobalRet.lean`) gives the
  choreography side; the network side is then `net_ahead_complete` + `NetAhead.push`.

**Soundness** (`ga_sound`, handler-free).
- A **silent** network step is always absorbed: stripping it against `P ⇝* X` absorbs it,
  or extends the run by one step.
- A **visible** step at `p`, `q` is matched by official τ steps then the visible step.
  First the choreography **catches up** (`ga_catch_up`).  While the run at `p` is
  non-empty, its first step is a silent step of `⟦M⟧_p`, matched by a choreography τ step
  (`g_soundness_tau`).  Runs are counted (`RunN`), and `push_ahead_n` never lengthens one.
  So the run at `p` shrinks, and runs at other processes do not grow (induction on the
  length; `ga_normalize` in between).  After catching up `p` then `q`, both runs are empty,
  and `g_soundness_com` / `g_soundness_sel` / `g_selectCoherent` apply to the projection.
- `OStep`/`OTauStar`: official τ steps (a τ step or a `.norm` reduction, then spine
  re-tightening).

Packaged: `GBisimA`, `gabisim_complete`, `ga_normalize`, `ga_sound`, `gabisim_init`.

| name | statement |
|---|---|
| `push_ahead` / `push_ahead_n` | a prophecy chain pushes past a silent run (counted: never longer) |
| `net_ahead_complete` | a reference step `N₁ →μ Ñ ⇝* N₂` is matched by a network ahead of `N₁` |
| **`global_simulation_ahead`** | completeness for `GRelA`, handlers included |
| `ga_catch_step` / **`ga_catch_up`** | the choreography catches up with one process's silent run |
| **`ga_sound`** | soundness for `GRelA` (handler-free): τ absorbed; visible = official τ* then the step |

**Handlers (not built).**  What stands between `ga_sound` and handlers:
1. `redex_label` for handler redexes.  A silent root step at `r` of `⟦handle m with H⟧_r` is
   `pHandle`/`pReturn` (matched: `handle`, `return_`, or `retEarly` with the tight
   successor).  Or it is an out-of-scope observer's `fix` unrolling (`redexAt.handle` with
   `r ∉ p̄`): **administrative**, with no choreography step.
2. The catch-up must skip administrative steps.  The plan is to catch up the leader of the
   visible step first (sender / selector).  An out-of-scope observer only *offers* first
   (its clause projections must merge, so they are offers or `⊥`), so a leader's run
   starts with no administrative step.  Then the follower's administrative prefix should be
   absorbed by `push_ahead` once the leader's catch-up has resolved the handler.  Proving
   this needs a unique-decomposition argument relating the follower's pending `fix` to the
   leader's redex.
3. Normal forms: with handlers, re-tightening can create commute redexes, so
   `ga_normalize` must alternate `.norm` steps with re-tightening, under a measure that
   ignores annotations (`DF/Measure.lean`).

**Remaining for a full bisimulation (as of stage 3; stage 4 did the handler-free part,
stage 6 removed obstacle 1, stage 7 relaxed the relation and proved handler-free soundness
for it):**
- The soundness half.  `derivation-bisim`'s `Bisim/Soundness.lean` is handler-free
  and views-based.  With one term, the view-transport parts (`view_decomp`,
  `redexAt_transport`, `normalForm_of_same`) are no longer needed.
- The key steps to redo for a single term, with handlers:
  - an active process has a redex (`view_activity`);
  - the label determines the redex (`redex_label`);
  - `decomp_shared`;
  - `SelectCoherent` of the network.
- `net_soundness` also needs its three premises discharged (recv typing, nodup
  labels, `SelectCoherent`).

## Stage 8: handler observers and tight handler annotations (in progress, branch `handler-tight`)

**Why.**  Two findings after stage 7.
1. The paper's soundness proof has no case for an out-of-scope observer's `(fix)` step.
   `if` observers are safe because their application waits on the observer's own work in
   the condition.  A handler observer's `(fix …) ⊥` has nothing to wait for.  Fix: project
   the observer to its **unrolled** form (`unrollFix`, WIP on branch `global-tight-unroll`):
   an inert merged offer, or `⊥`.  This is a proof-level projection.  An implementation may
   project to `F ⊥`, which reaches the unrolled form by `compute` prophecy steps.
2. A handler's continuation annotation `tk = T' →_{rs} ē₀ t` can be **slack**: it can mention
   a process `r` with no part in the handler (not a parameter, in neither clause except
   through `k`).  `pn` counts `pnTy tk`, so `r` becomes a "type-only observer": it counts as
   a participant (blocking, redexes) but projects to `⊥`.  This breaks `r` at an enclosing
   `let`: the choreography blocks `r`, while the network β-reduces.  It also breaks "redex
   maps to redex".  Dropping `tk` from `pn` is unsound: effect erasure (commute, `retEarly`)
   needs `pnEffRow ē₀ ⊆ pn`, because the annotation fixes the handle's row.  Typing cannot
   keep `tk` tight either: substituting a value with smaller `pn` into a clause makes `tk`
   slack after the step.

**Fix: re-tighten `tk` as we re-tighten `let`.**  Erase each slack `r` from `tk`
(`Choreo.eraseH`).  In the derivation-based reading this is choosing a tight derivation for
`k`, and one always exists.  This is part of the re-tightening before projection, as for
`let`.

| name | statement |
|---|---|
| `Choreo.HSlack` | `r ∉ p̄`, and `r` is in neither clause (effect clause measured with `k : tx`) |
| `Choreo.handle_erase_typed` | the erased handler is typed at the same type and row: narrow `k` to `eraseP r tk` first (then `r` is gone from the clauses), then `strengthen` clauses and body, then subsume back |
| `Choreo.pnChoreo_ctx_repl` | replacing one context entry's type changes `pn` by at most that type's names |
| `proj_handle_erase_other` | at `s ≠ r` with no effect of `tk` mentioning both, the projection is unchanged |

**Observers (revised).**  The unrolled projection conflicts with the `RedStarAt`-based
substitution theory (`proj_choreo_subst_red` cannot push a chain through the substitution
without typing the pieces).  Option (c) is taken instead: keep the folded projection
`(fix …) ⊥` and let GRelA (stage 7) absorb the early unrolling as the network running ahead.

**Network side.**  At other processes the erasure is invisible, except when an effect of
`tk` mentions both `r` and `s` (`shared_changes`, branch `derivation-combos`).  Then `⟦tk⟧_s`
shrinks: the in-scope handler's `contVarTy` changes, or an out-of-scope observer's `fix`/`λ`
annotations.  Handled from the start (not deferred).  At `r` itself: `(fix …) ⊥ ⇝* ⊥` by
`compute`.

*First attempt: root rules (abandoned).*  `hnarrow` (narrow `contVarTy` at a `handle`) and
`fnarrow` (narrow the observer's `fix`) as `ProphecyRed` rules, mirroring `narrow`.  They
thread through Defs/Preservation/Substitution, but break Lemma R (`ncStep_postpone`): real
steps *copy* these annotations.  (p-handle) reinstalls `h` inside the continuation
`λx. handle ctx[x] h`, and (p-fix) substitutes the `fix` into its own body, so after the real
step the two sides differ by the rule under binders, not by one root step.  `narrow` escapes
this because β discards the λ annotation.

*Taken: whole-term retyping (option A, done).*  One `ProphecyProcRed` rule, at the layer
that knows `τ`: `retype : P ⇝ P'` when `eraseProc P = eraseProc P'` and both are typed at the
ambient `τ | ē`.  Real steps never inspect annotations, so Lemma R becomes an untyped
lockstep lemma (`Network.ProcStep.erase_lockstep`).  The rule is stable under substitution
and shifting, because its side condition is typing at `τ | ē`.  It subsumes
`hnarrow`/`fnarrow` and their copies.

*Erasure collapses arrow annotations only* (`Network.eraseTy`: base and `⊥` kept).  Erasing
everything breaks prophecy completeness through the `recv` gap.
`(λx:Int. B) (recv q ⊥)` and `(λx:Bool. B) (recv q ⊥)` erase alike and are both typed
(`recv` types at anything), so the first retypes to the second.  After receiving `true` the
second is typed and the first is not, so no typed `⇝*` can close the square.  A received
constant only ever types at a base type, and the annotation that caps it (a λ's or `fix`'s
domain, a handler's return binder) is kept exactly when it is a base type
(`frame_recv_retype_erase`).  Every annotation that re-tightening `tk` changes is an
arrow: `tk` itself, the observer `fix`'s self type, and its `λk` domain.

*Threaded through the prophecy metatheory* (branch `handler-tight`, full build, no `sorry`):
- `Network/Erase.lean`: erasure, its commutation with shift, substitution and filling
  contexts, context decomposition, `ProcRed/ProcStep.erase_lockstep`.
- Preservation and substitution: `prophecy_sub`, `prophecyProcRed_shift`,
  `raise_prophecy{,_converse}` (`raise_retype_typed`).
- Parallel reduction: `ParRed.ann` / `ParRedInt.ann`.  These are prefix constructors like
  `step`, because a standalone retype would break Crary's Lemma 1: substituting a parallel
  step into it gives two steps.  Lemma 6 (`toStrong`, via `SilentStar.erase_lockstep`),
  Lemma 7 (`postpone`), `raise_inv`.  The value inversions (`val_target_*`,
  `val_source_*`) now return the source up to erasure.
- Completeness: `postpone_label` via `ProcStep.erase_lockstep_typed`, and
  `val_domain_swap(_src)` now takes the domain to be a base type, which is what the
  `recv` call sites supply.
- Soundness: the strip lemma, `raise_fwd`, `offer_track` (`OfferNodup.of_erase`).

*Recorded for later: drop `tk` from network handlers (option B).*  See `../DEFERRED.md` §3.
Likely preferable long-term: re-tightening `tk` is in effect removing the annotation on the
choreography side.

**Order.**  (1) Observers via option (c).  (2) Handler re-tightening on the spine, with
retyping for the shared case.  (3) Soundness with handlers.  All three done (below).

**(2) Handler re-tightening on the spine (done).**  `SpineTight` now also asks, for every
handler on the spine, `HSlack Γ r h → r ∉ pnTy tk` (`Choreo/Semantics.lean`).
`spineRetight` erases `q` from `tk` (`eraseH`) when `HSlack Γ q h`.
- Typing: `handle_erase_typed` (`Bisim/HandlerErase.lean`, with `handle_slack_facts`,
  `pnCHandler_eraseH_*`).
- At `r ≠ q`: `proj_handle_eraseH` — the projection changes only in arrow annotations
  (`eraseTy_projTy_eraseP`: `projTy` is an arrow exactly when the process occurs), so one
  `retype` step follows it, shared effect or not.  `NoShared` is no longer needed.
- At `q`: the observer's `(fix …) ⊥` computes to `⊥` (`RedStarAt.fixCollapse`); its merged
  clauses are `⊥` because the return clause is and `MergeProc` only merges like with like.
- `global_simulation(_tight/_ahead)` go through unchanged.

**(3) Soundness with handlers (done, `Bisim/HandlerSound.lean`, standard axioms only).**
- `redex_label` (generalized in place): a silent step at a redex is a `.parts` step at `r`,
  or *administrative*, `AdminAt`: `r` observes a handler from outside and has no part in its
  body, so its `(fix …) ⊥` unrolls with no choreography step.  Handler steps are silent
  (`ProcRed.handle_silent`, `ProcRed.fix_silent`).
- `admin_involved`: under spine tightness such an observer takes part in a clause for real;
  `admin_run`: after the unrolling the process can only β-reduce and then offer, from a
  partner in the handler (determinism, `three_state_run`).
- `tight_successor_at` (+ `projection_completeness_parts_at`, and
  `projection_completeness_retEarly` now naming the step): a `.parts` step's network step is
  at the chosen participant, which is what catch-up needs.
- `ga_catch_step_h` / `ga_catch_up_h`: catch-up to the tight successor, stopping at an
  administrative step (`AdminStop`).  `ga_normalize_h`: `.norm` steps alternate with
  re-tightening (re-tightening `tk` can create `commute` redexes), terminating on
  `(lambdaCount, commutePotential)`, which ignore annotations.
- **`ga_sound_h`**: a silent network step is absorbed; for `com`/`sel` the leader is caught
  up (an admin stop contradicts its send/select), then the follower (an admin stop
  contradicts a receive; an administrative *offer* is refuted by `sel_vs_admin`, via
  `decomp_shared` against the leader's select).  Then `g_soundness_com_h` /
  `g_soundness_sel_h` / `g_selectCoherent_h`.
- Packaged with `gabisim_complete_h` and `gabisim_init_h` (`GBisimH` = official term +
  `GRelA`, no `NoHandle`).
- Premises still carried by `ga_sound_h` (as by `ga_sound`): the step's result is typed, and
  offers in evaluation position have distinct labels (`net_soundness`'s).

## Stage 9: the recursive offer `μk.P` (branch `handler-muoffer`, completeness side done)

Goal: remove the network-ahead relation (`GRelA`) so that plain `GRel` (`𝒩 ⇝* ⟦M⟧`, as in
`appendices.tex`) carries the bisimulation with handlers.  The only reason the network ran
ahead was the outside observer's `(fix …) ⊥`, which unrolled silently before the
choreography moved.  The proof trick: couple the unrolling with the offer.

**Network construct.**  `Proc.mu τk P` binds `k` (idx 0, `τk = ⊥ →ē τ`) and `x` (idx 1,
`⊥`); `P` is an offer or `⊥` (`MuBody`, a premise of `TypedN.mu`).

* `muOffer`: `μk. &_q{l : B, …} ↦^{&_q l} B[x := ⊥][k := λ_:⊥. μk. …]` — the unrolling
  happens together with the offer, so the observer never moves on its own.
* `muBot`: `μk. ⊥ ↦ ⊥` (silent).  Needed because an observer that occurs in a handler only
  through `tk` would otherwise be stuck forever while the choreography lets it continue
  (a prophecy-only `μk. ⊥ ⇝ ⊥` breaks completeness: `(λx.P)(μ⊥)` cannot β-step).  It
  never runs ahead: spine tightness drops such an observer from `tk` (`tx`, `tr` only
  mention parameters), so on the spine the official projection is already `⊥` and the
  step is absorbed.

**Projection.**  An outside observer no longer projects the handled body (it has no part
in it): `⟦handle M h⟧_r = μ(⟦tk⟧_r). (⟦effBody⟧_r ⊔ shift ⟦retBody⟧_r)` (`handle_handler`,
now with `r ∉ pn(M)`).  The return clause's binder takes `x`'s slot.

**Prophecy.**  `muUnfold`: `μk. &_q{…} ⇝ &_q{…}[x := ⊥][k := λ_:⊥. μk. …]` (a root rule that
is never a real step, in `ProphecyRedNC`); the μ context (`DegenerateCtx.mu`) reaches only
into branches, so a prophecy step never rewrites the offer a μ's rules read.  Consequences:

* `sub_prophecy` and `ParRed.refl` needed the "branch chains too" strengthening (the IH of
  the μ body is for the whole offer, the congruence is branch-wise);
* `ParRed.mu` / `ParRedInt.mu` / `.muBot` congruences; Lemma R and Lemma 7 (silent and
  labelled) get μ cases; `ParRed.mu_unfold` relates both unrollings by the μ's own step;
* soundness: `MuTrack` (a μ-offer in evaluation position stays, with the same labels, or is
  unrolled into a plain offer with fewer), `OfferNodup` covers μ-offers.

**Completeness at the observer** (`outScope_handler_chain`): `muUnfold` then `prune` reaches
either clause; the effect clause's `k := λ_:⊥. μk. …` is *exactly* the observer's
projection of the choreography's continuation (no dummy continuation any more).

**Soundness with handlers, plain `GRel`** (`Bisim/HandlerGSound.lean`).  An outside observer's
μ never moves on its own on a spine-tight term: no silent step (`admin_silent_absurd`, via
`admin_involved`), and its offer cannot meet a selection (`sel_vs_admin`; `redex_label`
records that the offer's partner is in the handler).  So every step of `⟦M⟧` (M official, in
normal form) is matched by one choreography step, at the tight successor
(`g_soundness_rel_h`).

**The premises, discharged.**  *Typed results* (`Bisim/HandlerGTyped.lean`,
`gbisimH_step_typed`): only a receive can fail in general; for a related network the
receiver's pending `recv p ⊥` persists along its `⇝*` chain (`Bisim/RecvTrack.lean`), the
sender pins the choreography's `com` redex, and prophecy completeness plus determinism replay
the projection's typed receive on the network process.  *Distinct labels*: `DF.NetNd` holds
of projections and every network step preserves it.  *SelectCoherent*: `g_selectCoherent_h`.

**The paper's theorems** (`Bisim/HandlerGBisim.lean`, `Bisim/HandlerGDF.lean`):
`GRelH` = official term + `𝒩 ⇝* ⟦M⟧` + distinct labels.
* `gbisimH_weak_complete` / `gbisimH_weak_sound` — `thm:bisimulation` (weak bisimulation),
  with no side conditions; official steps are choreography steps followed by spine
  re-tightening, at the tight successor for an early return (`OStepH`).
* `deadlock_freedom_h` — `thm:deadlock-freedom`: `⟦M₀⟧ →* N` stuck implies every process of
  `N` is a value.  By soundness along the run, normalization, `thm_progress`, and
  completeness at a normal form (`tight_successor_nf`: there a step is never `.norm`, so the
  projection takes it for real).  No confluence.

**Status.**  Full build green, no `sorry` (axioms: `propext`, `Classical.choice`,
`Quot.sound`).  `Bisim/HandlerSound.lean` (GRelA) is superseded and not built.
Not formalized: trace equivalence as a separate statement (it is a corollary of the weak
bisimulation).

## Stage 10: pn-tight typing removes re-tightening (branch `pn-tight-muoffer`)

Stages 1–9 re-tighten the official term because typing lets annotations carry *slack*: a
`let`/λ/handler annotation may mention processes the term does not involve.  Branch
`pn-tight-muoffer` removes the slack from the type system instead (`../PN_TIGHT.md`,
`PN_TIGHT_PORT.md`):
- `TApp` becomes algorithmic;
- arrow subtyping keeps `pnTy`;
- `TAbs` and `THandle` (`TkTight`) forbid participant slack.

Then `pn(V) = pn(T)` for values, every typed term is spine-tight (`lem_typed_spineTight`),
and an early return's `let` is already tight.  Consequences:

* **No official term.**  `GOfficial` is just typing.  A step `M →μ M'` is matched and the
  relation holds at `M'` itself.  `spineRetightAll`, `TightSucc`, `OStepH`, `Tighten`,
  `Collapse`, `HandlerErase`, `Global(Ret)` are deleted.  Normalization is plain `.norm`
  reduction.
* **No `narrow`, no `retype`.**  Nothing re-tightens, so the network never follows an
  annotation change.  The two rules are removed with their metatheory, including
  `Network/Erase.lean` and the erasure lockstep (stage 8).
* **No `botLam`.**  Projection commutes with substitution exactly (`proj_subst_eq`), so
  the `λ⊥.⊥ ⇝ ⊥` collapse is never needed.
* **Kept:** `botVar` (a raise may mention more processes than the resumed type), and
  `handleRet`, `muUnfold`, `bottom`, `commute`, `prune`, `compute`.  Also kept: the network
  rule `muBot`.  Its use is unreachable for typed choreographies, but proving that needs a
  reachable-network invariant.

`gbisimH_weak_complete`, `gbisimH_weak_sound` and `deadlock_freedom_h` are re-proved in this
simpler form, standard axioms only.  `Bisim/` went from 10.8k to 2.4k lines, and the
prophecy files lost about 2.7k more.  The cost is expressivity: a function cannot be used
at a type with a wider latent row (`../PN_TIGHT.md`).

The alternative below (re-tightening as a choreography step) is moot under pn-tight
typing.

## Alternative design (not taken here): re-tightening as a choreography step

Here re-tightening is applied to the whole spine *before* projection, and the relation
holds the re-tightened official term (`GOfficial`, `spineRetightAll`).  The alternative
makes re-tightening a **reduction step of the choreography**, applied locally when needed:

    let x : t = M₁ in M₂      ↦(retight-let)   let x : eraseP p t = M₁ in M₂      if p ∉ pn(M₁), p ∈ pn(t)
    handle M with H          ↦(retight-hdl)   handle M with eraseH p H           if HSlack p H, p ∈ pn(tk)

Both at evaluation positions, labelled like the other `.norm` steps (silent, no
participants).

**Pros.**
- **The official invariant is just "normal form".**  With re-tightening among the
  `.norm` steps, "no re-tightening redex on the spine" is part of `normalForm`.
  `GOfficial`, `spineRetightAll`, `retightAll_chain` and the "official successor" statements
  (`Mt`, `TightSucc`) disappear.  Theorems speak about the actual choreography reduction.
- **The normal-form alternation problem disappears.**  Stage 5 notes that re-tightening can
  create commute redexes (a slack annotation feeds `blk` through `pnChoreo`).  With both as
  steps, one normalization covers β, commute and re-tightening.
- **Soundness is more natural.**  A network β at a slack `let` (the "early" step) is matched
  by an actual choreography τ step, the re-tightening, rather than hidden inside the
  official term.
- **It is local.**  Only annotations that matter get erased, when they matter.

**Cons.**
- **The language changes.**  The choreography semantics gains type-level steps that only
  change annotations.  Harmless operationally, but a paper must justify them.  With
  annotations read as "chosen derivations", they are derivation changes made explicit.
- **A termination measure is needed.**  Normalization must terminate with re-tightening
  included: lexicographic, (annotation-blind measure: β count / commute potential,
  `DF/Measure.lean`) then (total annotation size).  β/commute decrease the first
  component; re-tightening leaves it unchanged and decreases the second.  The order
  matters: substitution can duplicate annotations.
- **More `.norm` cases.**  Every `.norm` case analysis (`projection_normal_step`,
  `redex_label`'s `hNotNorm`, `lem_existenceNormalForm`, preservation) gets two new cases.
- **Nondeterminism.**  Re-tightening steps commute with others but add choice.  Any
  confluence/diamond argument (DF on branch `derivation-epp`) must cover them.

**The obligations are the same** as in the approach taken here:
- typing: `letIn_erase_typed` / `handle_erase_typed`;
- network at other processes: `narrow` (`let_retighten_narrow`, `proj_spineRetight_other`)
  and the planned handler-annotation `narrow`;
- network at the slack process: `compute` β plus collapse (`proj_spineRetight_self`), or
  nothing for a handler.

Only the packaging differs.

**Changes needed before experimenting with it:**
1. `ChoreoRed`: add `retightLet` and `retightHdl` (label `.norm`), with the side conditions
   above.  Update `thm_preservation` / `lem_preservationSmall` (via the two erase-typed
   lemmas, which would move below `Choreo/Properties.lean`, together with `eraseP`,
   `strengthen`, `narrowCtx`, `Avoid`).
2. `projection_normal_step`: the two new `.norm` cases.  Each is the single-annotation
   version of `proj_spineRetight_other` / `_self` (plus the handler rule).  Move those
   lemmas below `Prophecy/Projection.lean`, or restate them per redex.
3. `lem_existenceNormalForm`: a new termination measure (above).  Normal forms become
   spine-tight, so `SpineTight` hypotheses (`lem_chorNextStep`) follow from `normalForm`.
4. Replace `GOfficial`/`GRel` by `GRel` over plain typed normal forms.  Drop
   `spineRetightAll` from the completeness/soundness statements.  `global_simulation`'s
   successor becomes `M'` itself (then normalized).
5. Check `redex_label` / `decomp_shared` / `normalForm_of_same`: `normalForm_of_same`
   (annotation-insensitive normal forms) becomes unnecessary, since normal forms no longer
   need transporting across re-tightening.
