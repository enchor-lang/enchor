# Toward bisimulation with derivation-directed EPP (branch `derivation-bisim`)

Branched from `derivation-epp` (which keeps the deadlock-freedom proof for the
original semantics).  Log of design decisions, attempts, and where things stand.
Newest entries last.

## The reframing that makes reuse possible

`Deriv.Der.proj` (EPP on a derivation) reads a `let`-bound variable's type off the
derivation, and otherwise decides everything syntactically.  So EPP on a derivation
**is** the existing `ProjChoreo` applied to the annotated term whose `let`
annotations are the derivation's types.  "Choosing a derivation" = "choosing a
re-annotation".

`Deriv/Obstruction.no_move` says one annotation for all processes cannot work.
`Deriv/Obstruction.per_process` says per-process choices can.  So:

* the choreography is taken **modulo `let` annotations**;
* each process `p` is projected from its own **view**: a re-annotation that is
  *tight at `p`* (`Choreo.TightC p`: a `let` annotation mentions `p` only if `M₁`
  does);
* the bisimulation relation will be
  `R(M, 𝒩) :⇔ ∀ p, ∃ Mₚ ≈ M typed, TightC p Mₚ, 𝒩ₚ ⇝* ⟦Mₚ⟧ₚ`.

No ghost contexts, and `ProjChoreo` is unchanged.  The price is the re-annotation
and collapse lemmas (below).

## Stage 1 — annotation-free semantics in the main development (done)

* `AnsCtx.blk` (new): `let x:T = M₁ in •` blocks `pn(M₁)` only; `Steppable` uses it.
  `letVal`'s label is `pn(V)`.  `commute`'s handler side condition also uses `blk`
  (preservation via the sharp erasure `lem_effectErase_row`; `lem_preservationSmall`
  / `thm_preservation` moved below it).
* `SteppableA` = the old annotation-sensitive steppability, kept for the lemmas that
  need the *projection structure* of a context (`lem_proj_evalCtx`,
  `proj_ctx_lift_step`).  `Steppable.toA`: on a view tight at `r`, the two agree.
  `Steppable.toA_of_bv_nil`: without `let` layers they agree (handler bodies).
* `TightC`/`TightV`/`TightH`/`TightCtx`, `TightC.fill`.
* `projection_completeness` now assumes the annotated term is tight at every process
  (`hTight`); `projection_completeness_red` takes `StepOKA`.  The slack β of a
  `letVal` redex at a process in `pn(T) \ pn(V)` is now a passive prophecy step.
* `Steps.lean`: `redexAt.letIn` (the slack β) is **removed**;
  `lem_chorNextStepEff`/`lem_chorNextStep` take `TightC p`; unique decomposition
  goes through unchanged otherwise.
* `SlackSoundness` counterexample 1 is now `com_first`: the choreography does
  `com_{p,s}` first, as the network does.  Counterexample 2 (early `return`) stands.
* `DF/DeadlockFreedom.lean` is excluded from the build on this branch until the
  per-process relation replaces its use of `projection_completeness`.

### Finding: the semantics still reads annotations through variables

`pnChoreo Γ M` gives a variable the `pn` of its type in `Γ`, and `Γ` comes from
`let` annotations.  So `blk`, the `letVal` label and the `commute` side condition
can depend on the annotation even after the change above (e.g. `let y = x in …`
inside the body of an unfinished `let x : T = …`).  In a closed choreography, at
runtime, this is harmless: the enclosing unfinished `let` blocks everyone in
`pn(M₁) ⊇ pn(T)`.  The principled fix is a footprint context (as in
`Deriv/Semantics.lean`), a large refactor of `pnChoreo`.  For now the plan
tolerates it: an *official* representative runs the semantics, and views follow
by step transport (redex rules are shape-invariant in the handler-free fragment).

## Stage 2 — views exist, and the network can follow a re-annotation (done)

`Bisim/Tighten.lean` (typing side, all proved):
* `strengthen`: `p ∉ pn(M)` ⟹ `M` typed at `Θ \ {p}`, at `eraseP p T`, `eraseRow p ē`.
  `eraseP` drops `p` from participant lists and every effect mentioning `p` from rows,
  moving the effect's *other* names into the participant list — so no other name is
  lost.  This is exactly what `EraseSlack` forbids for a *single* derivation (it
  changes `⟦T⟧_q`), and exactly what is harmless per process.
* `retight p Γ M`: a function (no derivation needed — a `let`'s annotation is its bound
  term's type) re-annotating every `let` whose bound term does not involve `p`.
  `retight_typed`: typed, same type, `TightC p`; proved over pointwise-narrower
  contexts (`CtxSub`), which is the narrowing of the bound variable.  `exists_tight`.

`Bisim/Collapse.lean` (projection side, all proved, handler-free for now):
* **`proj_retight`**: `⟦M⟧ₚ ⇝* ⟦retight p M⟧ₚ` (with offer heads kept).  This is the
  whole cost of replacing ghost contexts.  At a slack `let` the network β-reduces
  `(λx. P₂) ⊥`; the narrowing of `x` is `proj_choreo_subst_red` applied to a *fresh
  variable* (`substChoreo_var_shift`: `M[x ↦ y]` after weakening is `M` itself), and
  `Network.substProc_bot_shift` + `RedStarAt.unshiftBot` drop the binder.
  Induction is on the *term* (the narrowed projection is not a subderivation).
* `thm_preservation_red`: preservation needs no steppability, so the passive-process
  lemmas no longer take `StepOK` (now `True`).

**Comparison with ghosting** (the agreed fix): ghosting changes the projection
relation and every projection lemma (`List (Option Ty)` contexts); re-annotation
keeps `ProjChoreo` and all its lemmas, and adds ~900 lines (typing + collapse).

## Stage 3 — weak simulation (done, handler-free)

`Bisim/Transport.lean` (tail) + `Bisim/NoHandle.lean` + `Bisim/Simulation.lean`, all
proved (standard axioms only).

* **Global tightness is maintainable.**  `retight_tight_ne`: retightening at `q` keeps
  a view tight at `p ≠ q` (retightening only drops `q`; `mem_pnTy_eraseP_iff`).
  `retightAll ps M` is typed at the same type and tight at every `p ∈ ps`;
  `tight_of_not_mem` covers `p ∉ Θ`.  So the *official* state is
  `retightAll Θ (M')` after each step (`Official.step`), up to `Same`.
* `NoHandle` is closed under steps given handler-free procedure bodies
  (`NoHandleDefs`), and is `Same`-invariant.
* **The relation.**  `ViewRel Θ T ē M N`: `N`'s keys are `Θ`, and each process `r`
  `⇝*`-reaches `⟦V_r⟧_r` for some view `V_r` of `M` (`IsView`: `Same V_r M`, typed at
  `Θ;[] ⊢ T | ē`, `TightC r`, handler-free).  `ViewRel.init`: the projection of an
  official term (every view = the term).  `ViewRel.of_same`.
* **`view_simulation` / `view_simulation_official`**: `Official M`, `ViewRel M N`,
  `M →μ M'` ⟹ either `N →τ* →μ N'` with `ViewRel M' N'`, or (a `.norm` step)
  `ViewRel M' N`.  The official successor is `retightAll Θ M'`.
  Proof shape, per process `r`:
  1. `view_decomp`: `V_r = ctx_r[n]` with `eraseCtx ctx_r = eraseCtx ctx`, and `n`
     takes the same step (`red_transport`); the `letVal` label may differ, but for an
     acting `r` tightness of both sides + `CtxAgree` (from `steppable_transport`)
     gives `r ∈` both labels (`tightV_pn_iff`).
  2. acting: `steppable_transport` → `Steppable r ctx_r` → `SteppableA` (tight view),
     then `proj_ctx_lift_step` with the existing redex lemmas; passive:
     `proj_proc_passive`; `.norm`: `projection_normal` on the view.
  3. `view_retight`: the successor view `ctx_r[n']` need not be tight at `r`, so
     retighten it; `proj_retight` gives the collapse chain.
  4. network level: build the views' network `N₁` (`Network.build`), `N ⇝* N₁`,
     assemble `N₁ →μ Ñ` by `Finmap.insert` exactly as `projection_completeness_red`
     did, and `net_completeness` gives `N →τ* →μ N' ⇝* Ñ` (`view_finish`).
* Nothing in the old completeness proof had to change: the per-process redex and
  context lemmas are reused verbatim, applied at each process's own view.

**Remaining for bisimulation**: the soundness half (a network step of a `ViewRel`
network is matched by a choreography step), handlers (early `return`), then DF.

## Stage 4 — the soundness half, and a bisimulation (done, handler-free)

`Bisim/OfferNe.lean`, `Bisim/Soundness.lean`, `Bisim/Bisimulation.lean`.  All proved,
standard axioms only.  This is the result the branch was opened for: **projection
soundness, which is false for the old EPP, holds for the view-based one.**

### What made soundness work

* **Views remove the let-slack counterexample** — a `let` annotation mentioning `p`
  only as slack does not exist in `p`'s view, so `p`'s projection has no spurious β.
* **Redexes and normal forms are shape-invariant** (handler-free): `normalForm_of_same`,
  `redexAt_transport`.  The `commute` side condition only looks at `handle` frames, so
  a normal form of the official term is a normal form of every view.
* **An active process has a redex**: `view_activity`.  If `p`'s projection can step,
  `p ∈ pn(V_p)` (else the projection is `⊥`), so `lem_chorNextStep` applies; the
  "value stack" alternative is impossible because such a stack projects to a *value*
  at `p` (`proj_ansStack_isVal`).
* **The label determines the redex**: `redex_label`, and `view_redex_label` which
  transports the classification to the official term.  The step is read *at* the redex:
  for a labelled step, `EvalCtx.leaf_unique` identifies the fired redex with the
  projection of the choreographic one, so no `SameAct` slack is left; for `τ`,
  determinism (`DF.ProcStep.det`) gives it.
* **Pairing two processes**: `decomp_shared`.  Two steppable decompositions of the same
  term, each of whose redex mentions the other's process, coincide or nest.  The only
  branching of evaluation positions is a `let` (bound term vs. body), and there the
  answering context blocks the process whose redex sits in the bound term.  The nested
  cases are killed by the redex shapes (`com`, `select`) or by `pn`.
* **Knowledge of choice, formally**: `proj_offer_partner` — if a projection is
  `offer q' …` then `q'` occurs *syntactically* in the choreography (`pnCore`, an
  annotation-free `pn`; `pnCore_same`, `pnCore_sub`).  This is what rules out an
  observer's merged offer being mis-paired with an unrelated `select` — the classic
  "the offer's partner must be inside the blocking `let`" argument.
* **`SelectCoherent` is now a theorem** for a views network (`viewnet_selectCoherent`),
  discharging one of `net_soundness`'s three premises.  It needs offers to be non-empty
  (`Bisim/OfferNe.lean`, mirroring `DF.NdP`).

### The theorems

| name | statement |
|---|---|
| `view_soundness_tau/com/sel` | a network step of the *views' network* is matched by a choreography step with the same label, and the relation is re-established (determinism identifies the two network steps) |
| `view_soundness` | the three cases, by label |
| `viewnet_selectCoherent` | the views network is `SelectCoherent` |
| `view_soundness_rel` | soundness for any related network, via `net_soundness`; silent steps may be *absorbed* (the network was catching up with the prophecy) |
| `bisim_complete` / `bisim_sound` | the two halves, packaged with `Official` |
| `bisim_normalize` | `.norm` steps are invisible to the network; every related state normalises, keeping the relation |
| `bisim_init` | the projection of an official choreography is related to it |

### Remaining premises and limits

* `bisim_sound` inherits `net_soundness`'s two repairs as hypotheses: the result of the
  real step is typed (`recv` can receive anything in isolation), and offers in evaluation
  position have distinct labels.  Both are about the *network* side, not the views.
* Handler-free: `NoHandle` on the choreography and on the procedure definitions.
  Handlers need the early-`return` rule (`SlackSoundness`'s second counterexample) and
  `proj_retight`'s handler cases.
* Soundness needs the official state in normal form; `bisim_normalize` supplies it, so
  the bisimulation is *up to* the choreography's `.norm` steps (β and commute, which the
  network cannot see) and up to re-annotation (`Same`).

## Stage 5 — the early-`return` rule (done for projection completeness)

The second `SlackSoundness` counterexample: a handler participant `r` with no part
in the body projects to `handle ⊥ with ⟦H⟧`, which `pReturn`s at once, while the
choreography's `return` waits for the body to become a value.

### Why one rule is not enough (the direction argument)

`ViewRel` says `N_r ⇝* ⟦V_r⟧`: the *projection is ahead*, the network catches up.
The early return has the network ahead, so the choreography must be able to move
first — it needs a rule.  But a choreography rule rewrites the *whole* term, and
whatever it rewrites to must project, at the participants that are *in* the body,
to something their network state can still reach.  Peeling

    handle M with H  ↦  let x : T_ret = M in H.retBody

leaves them at `handle ⟦M⟧ with ⟦H⟧` while the peeled term projects to
`(λ x. ⟦H.retBody⟧) ⟦M⟧`, and no existing prophecy rule bridges those.  So the
choreography rule must come with a *network* rule.

### The two rules (both proved)

* `ChoreoRed.retEarly` (`Choreo/Semantics.lean`):
  `handle M with H ↦^{p̄ \ pn(M)} let x : T_ret = M in H.retBody`, enabled when
  `¬(p̄ ⊆ pn(M))` — some handler participant has no part in the body, so `M` cannot
  raise `H.eff` (a raise mentions *all* of `p̄`, syntactically or through the type of
  whatever produces it).  Second side condition: `T_ret` mentions no absent
  participant (*tightness of the return annotation*) — without it the returning
  process would project the `let` as `(λ x. …) ⊥`, one β behind its network.
  Subject reduction uses the existing sharp erasure `lem_effectErase_row`, which is
  exactly "the handler is inert".
* `ProphecyRed.handleRet` (`Prophecy/Defs.lean`):
  `handle P with h ⇝ (λ x:τ_r. h.retBody) P`, with `commute`'s typed side condition
  (`P` typable without `h.eff`).  "An inert handler *is* its return clause."

### Answers to the design questions

* **Two rules, not one with a disjunctive condition.**  The value case must keep
  producing `H.retBody[x := V]` directly, and its label is the *whole* `p̄` (every
  participant takes its own `pReturn`), whereas the early rule acts only on
  `p̄ \ pn(M)`.  A single rule would have to switch both its result *and* its label on
  the side condition.  (With `handleRet` in place, a unified "always peel" rule is
  now *sound* — the value case would peel and then `letVal` — but it turns one step
  into two and makes the label degenerate to `∅` when every participant is present.)
* **A real `.parts` step, not a `.norm` one.**  The participants that act do take a
  real network step (`pReturn`), so a labelled step matches them exactly (and
  *soundness* can match rather than absorb it).  A `.norm` step would also force a
  new termination measure for `lem_existenceNormalForm` and change what a normal form
  is.  The label's participant set is annotation-sensitive, but so is `letVal`'s, and
  the view machinery already handles that shape.

### What went through

`retEarly` needed cases in: preservation, `proj_red_preserves`, `lem_proj_redex_to_redex`,
`choreoRed_mem_of_label`, the two raise-vs-frame lemmas and `lem_normalForm_unique_decomp`.
`handleRet` needed cases in the *entire* prophecy metatheory — preservation,
`prophecyRed_subst`/`_shift`, `raise_prophecy(_converse)_aux`, `ProphecyRedNC`,
Lemma R (`ncStep_postpone`), `ParRedInt.isVal_iff`, `ParRed.toStrong`,
`ParRedInt.raise_inv`, `ncStep_postpone_label`, `offer_track`, `root_strip`,
`ParRed.raise_fwd` — and every case went through, mostly by mirroring `commute`/`bottom`.
Lemma R is the pleasant one: `handle v h → R[v]` and `(λx.R) v → R[v]` meet at once.

`proj_retEarly_redex` (`Prophecy/ProjCompleteness.lean`) closes the redex level, so
**`projection_completeness` covers the new rule**:
* absent participants: `pReturn` lands exactly on the projection of the `let`
  (`letIn_obs`, by the tightness condition) — no prophecy needed;
* participants in the body: one `handleRet` step, its side condition supplied by the
  choreography's own erasure (and `projEffect_injective` to see that the projected
  effect is not in the projected erased row);
* out-of-scope participants: `outScope_handler_chain` (unroll the `fix`, prune to the
  return clause).

`SlackSoundness.Early.early_step` now exhibits the matching choreography step;
`present_projection_differs` records that `p`, `q` still hold a `handle` (which is
what `handleRet` bridges).

### Still open for handlers

The `Bisim/` layer is still handler-free (`NoHandle`): `red_transport`, `proj_retight`
and `TightC` do not yet cover handlers, and tightness must be extended to the handler's
annotations (`T_ret`, and the same question for `T_x`/`T_k`).  So the *bisimulation*
with handlers is not yet in place — but the projection-completeness half now is.

## Stage 6 — deadlock freedom on this branch (done, handler-free)

`DF/DeadlockFreedom.lean` is back in the build, with a new proof of
`deadlock_freedom`: if `⟦M₀⟧ →* N` and `N` cannot step then every process of `N` is a
value — for any *typed* handler-free `M₀` (no tightness assumption) and handler-free
procedure bodies.  Standard axioms only.

### Why the old proof could not just be patched

The old proof follows the choreography with a *single* projected network
(`N' ⇝* ⟦M⟧`).  On this branch `projection_completeness` needs `M` tight at every
process, and a step can break tightness.  Retightening at `q` repairs it — but it
changes the *type annotations* in `r`'s projection for `r ≠ q` (`eraseP q` drops the
effects mentioning `q` from rows, which `projTy · r` sees), and no prophecy step
rewrites an annotation.  So one network cannot follow a globally retightened term.
This is the whole reason the bisimulation uses *per-process* views, each retightened
only at its owner (`proj_retight` is a same-process lemma).

### The new proof

* invariant: `Official M ∧ ViewRel M N'` (the bisimulation relation);
* start: `ViewRel.of_projection` — the projection of *any* typed choreography is
  related to its retightening, `r`'s view being `retight r M` (the network gets there
  by `proj_retight`);
* each round: `thm_progress` on `M`; a value makes every view a value, so the network
  silently reaches all values (`silent_to_value`, `to_values_net`) and random descent
  identifies that state with `N`; a step is followed by `view_simulation_official`;
* **no normal forms**: a `.norm` step leaves the network where it is and decreases
  `(lambdaCount, commutePotential)` lexicographically (`norm_step_measure`,
  `DF/Measure.lean`), and both measures ignore annotations, so retightening keeps them
  (`lambdaCount_same`, `commutePotential_same`).  The induction is on
  (remaining network steps, `lambdaCount`, `commutePotential`).  This also sidesteps a
  real problem with normal forms here: `normalForm` is not re-annotation invariant once
  handlers are present (see below).

Also: `proj_retight` now covers handlers (congruence under the handler; the
out-of-scope `fix` is retightened through the merge and collapses to `⊥` when `r`
leaves).

### The handler obstruction (what is left)

The view machinery (`red_transport`, `view_decomp`, `normalForm_of_same`) is
handler-free because three handler rules have side conditions or labels that talk
about *all* of the handler's participants and read annotations:

* `commute` under a `handle` frame: `¬(p̄ ⊆ blk 𝒜)`;
* `retEarly`: `¬(p̄ ⊆ pn M)` and label `p̄ \ pn M`;
* `handle`: `SteppableAll p̄`.

A view is tight only at its owner `r`; for another participant `s` the view may still
carry slack that the (globally tight) official term does not, so the condition can hold
for the official term and fail for the view.  Retightening every view at every process
is not an option (previous paragraph).  Candidate fixes:

1. make these side conditions *type-directed* (`M` typable without `H.eff`, as the
   network's `commute` is) — typing is preserved by retightening, so they would
   transport; costs threading `Θ`, `ē` through `ChoreoRed`;
2. strengthen `IsView` with "agrees with the official term on every other process",
   and find the invariant that survives stepping;
3. an annotation-free sound criterion for "cannot raise `H.eff`" (hard: a raise can
   hide behind a variable whose type carries the effect).
