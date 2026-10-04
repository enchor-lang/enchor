# EPP by typing derivation: what we built, what it bought us, what it cost

*Findings from branches `derivation-epp` and `derivation-bisim`, compared with the
original development (EPP by induction on syntax, `let x : T = M₁ in M₂` with an
annotation `T`).  Everything referred to as proved is machine-checked, sorry-free,
standard axioms only; `lake build` is green on `derivation-bisim` (742 jobs).
Detailed logs: `DERIVATION_EPP.md` (first experiment) and `DERIVATION_BISIM.md`
(per-stage log of the second).*

---

## 1. TL;DR

- **The question.**  Projection soundness is false in the original development
  (`SlackSoundness.lean`): a `let` annotation can mention a process `p` that has no
  part in the bound term, so the choreography blocks `p` while `⟦M⟧_p` runs ahead.
  Would defining EPP by induction on typing derivations (no annotation) fix this?
- **Short answer.**  Projecting from *one* derivation for all processes does not
  work: there is a machine-checked obstruction (§3).  Projecting each process from
  *its own* derivation does work, and in the handler-free fragment we now have a
  **weak bisimulation** (completeness *and* soundness) and **deadlock freedom**.
- **The trick that made it cheap.**  Choosing a derivation for a process is the same
  as choosing a re-annotation of the term (a *view*).  So we never had to define EPP
  on derivations in the main development: `ProjChoreo` is unchanged, and each process
  is projected from its own view with the existing relation.
- **Still open.**  Handlers in the bisimulation and in deadlock freedom (§7).  The
  early-`return` counterexample is fixed on the completeness side.

---

## 2. Baseline: what the original development has

| | Original (`main` / `derivation-epp` before `f77eb93`) |
|---|---|
| `let` | `let x : T = M₁ in M₂`, `T` checked by subsumption, may carry *slack* (processes not in `M₁`) |
| Blocking | `let x : T = M₁ in •` blocks `pn(T) ∪ pn(M₁)` |
| EPP | `ProjChoreo p Γ M P`, by syntax; the `let` is "in" at `p` iff `p ∈ pn(T) ∪ pn(M₁)` |
| Completeness | `projection_completeness` (prophecy-based, `⟦M₁⟧ →μ 𝒩' ⇝* ⟦M₂⟧`) |
| Soundness | **false**: `SlackSoundness.lean` (let slack; handler early return) |
| Deadlock freedom | proved on `derivation-epp` *without* soundness: completeness + network confluence (determinism, diamond, random descent) |

---

## 3. Experiment 1 (branch `derivation-epp`, `Choreff/Deriv/`): one derivation for everybody

A fragment without handlers, unannotated `let`, derivations as data (`Der : Type`),
EPP a function `Der.proj` on derivations.

Findings (all machine-checked):

1. **Counterexample 1 disappears, but not because of derivations.**  What fixes it is
   the *annotation-free* side condition (block on `pn(M₁)`, not `pn(T)`).  That works
   just as well with the annotation kept.
2. **A single derivation cannot follow execution** (`Obstruction.no_move`).  As `M₁`
   runs, a process can leave it; the derivation then has to re-choose the bound
   variable's type, which changes the projected λ-annotation seen by *other*
   processes.  No sequence of real network steps or prophecy steps changes an
   annotation (`Annots.OkP_evolve`: annotations are never invented), so the network
   cannot reach the new projection.
3. **Per-process derivations escape** (`Obstruction.per_process`), and the only thing
   the per-process choice changes at `p` is that `x`'s type loses `p`, i.e. `x`
   projects to `⊥`, which is exactly the "ghost variable" of the fix we had agreed on.

Verdict on that branch: a single derivation is impossible; per-process derivations
looked like a heavier encoding of ghosting.  Experiment 2 revisits the second point
and finds a cheap way to make it work.

---

## 4. Experiment 2 (branch `derivation-bisim`): per-process views

### 4.1 The reframing

`Der.proj` reads the type of a `let`-bound variable off the derivation and decides
everything else syntactically.  So

> EPP on a derivation **=** `ProjChoreo` applied to the term re-annotated with that
> derivation's types.

A **view** of `M` at `r` is a re-annotation `V ≈ M` (same shape, `Same V M`) that is
typed and **tight at `r`**: a `let` annotation mentions `r` only if its bound term
does (`TightC r`).  The relation between choreographies and networks is

```
ViewRel M 𝒩  :⇔  ∀ r, ∃ V_r, IsView r M V_r ∧ 𝒩_r ⇝* ⟦V_r⟧_r
```

and the choreography that runs the semantics is an **official** representative,
tight at every process (`Official`).

No ghost contexts, no derivations-as-data, and `ProjChoreo` with all its lemmas is
reused unchanged.

### 4.2 Changes to the existing development

| Where | Change | Why |
|---|---|---|
| `Choreo/Semantics.lean` | `AnsCtx.blk`: a `let` blocks `pn(M₁)` only; `letVal`'s label is `pn(V)`; `commute`'s handler condition uses `blk` | annotation-free semantics (this is the part of "fix A" that is needed either way) |
| `Choreo/Semantics.lean` | kept the old notion as `SteppableA`; `Steppable.toA` shows the two agree on a view tight at `r` | the projection-structure lemmas need the old notion |
| `Choreo/Semantics.lean` | new rule **`retEarly`**: `handle M with H ↦^{p̄ \ pn(M)} let x : T_ret = M in H.retBody` when some handler participant is absent from `M` (and `T_ret` is tight) | the early-`return` counterexample (§6) |
| `Choreo/Properties.lean` | preservation for the new blocking and for `retEarly` (via the existing sharp effect erasure `lem_effectErase_row`); `thm_preservation_red` (no steppability needed) | subject reduction |
| `Prophecy/Defs.lean` | new prophecy rule **`handleRet`**: `handle P with h ⇝ (λx:τ_r. h.retBody) P` when `P` types without `h.eff` | the network-side partner of `retEarly` |
| `Prophecy/*` | `handleRet` threaded through the whole metatheory (preservation, substitution/shift, raise lemmas, Lemma R, postponement, strip) | every case went through by mirroring `commute`/`bottom` |
| `Prophecy/ProjCompleteness.lean` | `projection_completeness` now **assumes the term is tight at every process**; the slack β of a `letVal` is a passive prophecy step; `proj_retEarly_redex` | consequence of annotation-free blocking |
| `Steps.lean` | `redexAt.letIn` (the slack β) removed; `lem_chorNextStep` takes `TightC p`; `retEarly` cases | same |
| `SlackSoundness.lean` | counterexample 1 is now `com_first` (resolved); counterexample 2 now exhibits the matching `early_step` | documents what changed |
| `DF/DeadlockFreedom.lean` | new proof (§5.3) | the old proof no longer applies |

Net size on top of the branch point: about **5,000 new lines** (`Bisim/`,
`DF/Measure.lean`) plus about 1,000 changed lines in existing files.

### 4.3 New files

| File | Content |
|---|---|
| `Bisim/Tighten.lean` | `retight p M` (re-annotate every `let` whose bound term misses `p`), `strengthen` (a term without `p` types without `p`), `retight_typed` |
| `Bisim/Collapse.lean` | **`proj_retight`**: `⟦M⟧_p ⇝* ⟦retight p M⟧_p`, the network can always catch up with a retightening *at its own process*.  Now covers handlers. |
| `Bisim/Transport.lean` | views tight at `r` agree on everything `r` can observe (`tight_pn_iff`); a step of the official term is a step of every view (`red_transport`, `steppable_transport`); `retightAll` gives globally tight terms |
| `Bisim/NoHandle.lean` | the handler-free fragment is closed under steps |
| `Bisim/Simulation.lean` | **`view_simulation`** (completeness half) |
| `Bisim/Soundness.lean`, `Bisim/OfferNe.lean` | **`view_soundness_rel`** (soundness half), `viewnet_selectCoherent` |
| `Bisim/Bisimulation.lean` | `bisim_complete`, `bisim_sound`, `bisim_normalize`, `ViewRel.of_projection` |
| `DF/Measure.lean` | `.norm` steps decrease `(lambdaCount, commutePotential)`; both ignore annotations |

---

## 5. Results

### 5.1 Weak bisimulation (handler-free)

- **Completeness** (`bisim_complete`): a choreography step `M →μ M'` is matched by
  `𝒩 →τ* →μ 𝒩'` (or by nothing for a `.norm` step), and the relation holds again
  with the official successor `retightAll M'`.  Each process steps *its own* view
  and then retightens it; `proj_retight` supplies the network's catch-up.
- **Soundness** (`bisim_sound`): a network step of a related network is matched by a
  choreography step with the same label, or absorbed when the network was only
  catching up.  Main ingredients:
  - an active process really has a redex in the official term, and the fired label
    determines it (`view_redex_label`);
  - two processes' redexes coincide (`decomp_shared`): evaluation positions only
    branch at a `let`, and there the answering context blocks the process whose redex
    lies in the bound term;
  - "knowledge of choice" as a lemma: an offer's partner occurs syntactically in the
    choreography (`proj_offer_partner`, with an annotation-free `pnCore`);
  - `SelectCoherent`, previously a premise of `net_soundness`, is now a theorem for
    view networks.
- **Normalisation** (`bisim_normalize`): soundness needs the official term in normal
  form; `.norm` steps are invisible to the network, so every related state
  normalises while keeping the relation.

### 5.2 The early-`return` rule (completeness with handlers)

A handler participant with no part in the body projects to `handle ⊥ with ⟦H⟧` and
returns immediately.  The relation direction (`𝒩 ⇝* ⟦V⟧`: the projection is ahead,
the network catches up) means the choreography must be able to move first, hence
`retEarly`.  But peeling the handler changes what the participants *in* the body see
(`handle ⟦M⟧` becomes `(λx. ⟦retBody⟧) ⟦M⟧`), and no existing prophecy rule bridges
that; hence the paired network rule `handleRet`.  `projection_completeness` now
covers `retEarly`.  Design decisions:
- `retEarly` is **separate from `return_`**: they differ in their results and labels.
- `retEarly` is a **real `.parts` step**, not `.norm`: the absent participants take a
  real `pReturn`.

### 5.3 Deadlock freedom (handler-free)

`DF.deadlock_freedom`: if `⟦M₀⟧ →* 𝒩` and `𝒩` cannot step, every process of `𝒩` is a
value.  It holds for any typed handler-free `M₀`; no tightness is assumed, because
`ViewRel.of_projection` relates the projection of any typed term to its
retightening.

The old proof could not be patched, for an instructive reason.  It follows a *single*
projected network `⟦M⟧`.  Keeping `M` tight means retightening at every process, and
retightening at `q` changes type annotations in *`r`'s* projection (erasing `q` drops
effects from rows that `projTy · r` sees).  No prophecy step rewrites an annotation.
This is the same phenomenon as the Experiment 1 obstruction, and the reason views
must be per-process.  The new proof runs on the view relation and needs **no normal
forms**: `.norm` steps decrease `(lambdaCount, commutePotential)`, and both measures
are invariant under re-annotation.

---

## 6. Gains and losses compared with the original

### Gains

- **A bisimulation where the original has a false soundness theorem**, in the
  handler-free fragment.  Both `SlackSoundness` counterexamples are addressed:
  - let slack: resolved;
  - early return: resolved on the completeness side.
- **EPP itself is untouched.**  `ProjChoreo`, `proj_type_preservation`,
  substitution, renaming and preservation are all reused as-is.  The per-process
  choice lives entirely in which term we project, and a view is always obtained by
  the explicit function `retight`, so no derivation-level machinery is needed.
- **Better than ghosting on engineering cost.**  Ghosting would change the projection
  relation and every projection lemma (contexts become `List (Option Ty)`).  Views
  cost two new lemma families, re-annotation (`Tighten`) and collapse (`Collapse`),
  and leave the rest alone.
- **Stronger by-products.**
  - `SelectCoherent` is proved rather than assumed.
  - "Knowledge of choice" is an explicit lemma.
  - Deadlock freedom holds for arbitrary typed sources and needs no normal-form
    existence.
- **Clearer handler semantics**: "an inert handler is its return clause" is now a
  rule on both sides (`retEarly`, `handleRet`), with a principled side condition:
  some participant is absent, so no raise is possible.

### Losses and costs

- **The choreography semantics changed.**  Blocking is annotation-free.  Where the
  two semantics differ, the new one allows steps the old one forbade.  This is
  intended, but results about the old semantics do not transfer verbatim.
- **"The projection of `M`" is no longer one network.**  The relation is
  existential and per process (`∃ V_r, 𝒩_r ⇝* ⟦V_r⟧_r`), and results are stated up
  to re-annotation (`Same`).  The bisimulation is also up to the choreography's
  `.norm` steps (β, commute), which the network cannot see.
- **Global tightness is now a hypothesis** of `projection_completeness`.  The
  official term must be retightened after every step (`retightAll`).
- **Handlers regressed in scope.**  On `derivation-epp`, deadlock freedom covers the
  full language.  On `derivation-bisim`, the bisimulation and deadlock freedom are
  handler-free (see §7).
- **Two network-side premises remain in soundness**, inherited from `net_soundness`:
  - the result of a real step is typed (`recv` can receive anything in isolation);
  - offers in evaluation position have distinct labels.
- **The semantics still reads annotations through variables.**  `pnChoreo Γ M` gives a
  variable the `pn` of its type in `Γ`, so `blk`, the `letVal` label and the `commute`
  condition can still depend on annotations.  This is harmless for closed terms at
  run time, and we handle it by transporting steps from the official term.  The
  principled fix, a footprint context in `pnChoreo`, was not done.
- **More metatheory.**  One more prophecy rule to maintain (`handleRet`) and about
  5,000 new lines of proof.

---

## 7. Open problem: handlers in the view machinery

Transporting steps between views (`red_transport`, `view_decomp`) is handler-free
because three handler rules have side conditions or labels that talk about **all**
participants `p̄` of the handler *and* read annotations:

| Rule | Condition / label |
|---|---|
| `commute` under a `handle` frame | `¬(p̄ ⊆ blk 𝒜)` |
| `retEarly` | `¬(p̄ ⊆ pn M)`, label `p̄ \ pn M` |
| `handle` | `SteppableAll p̄` |

A view is tight only at its owner.  For another participant `s`, the view may keep
slack that the official term has already dropped, so the condition can hold for the
official term and fail in the view.  Retightening every view everywhere is ruled out
(§5.3).  The same issue also means `normalForm` is not invariant under re-annotation
once handlers are present.

Candidate fixes, most promising first:

1. **Type-directed side conditions** ("the subterm types without `H.eff`", as the
   network's `commute` already does).  Typing is preserved by retightening, so the
   conditions would transport.  Cost: `ChoreoRed` must carry `Θ` and `ē`.
2. **Stronger views**: add "agrees with the official term on every other process" to
   `IsView`.  This needs an invariant that survives stepping, and we do not have one
   yet.
3. **An annotation-free, sound test for "cannot raise `H.eff`"**.  This is hard,
   because a raise can hide behind a variable whose type carries the effect.

Everything else needed for handlers is in place: `proj_retight` covers handlers, and
projection completeness covers `retEarly`.

---

## 8. Where to look

- The result: `Bisim/Bisimulation.lean` (`bisim_complete`, `bisim_sound`,
  `bisim_normalize`, `ViewRel.of_projection`), `DF/DeadlockFreedom.lean`
  (`deadlock_freedom`).
- The two key lemmas behind views: `Bisim/Tighten.lean` (`retight_typed`) and
  `Bisim/Collapse.lean` (`proj_retight`).
- Why one derivation is not enough: `Deriv/Obstruction.lean` (`no_move`), and §5.3
  above for the same phenomenon in the deadlock-freedom proof.
- Counterexamples and their status: `SlackSoundness.lean`.
- Stage-by-stage log with dead ends: `DERIVATION_BISIM.md`.
