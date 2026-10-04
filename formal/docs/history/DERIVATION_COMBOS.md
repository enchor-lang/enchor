# Derivation-directed EPP: the full design space (branch `derivation-combos`)

> Follow-up: row 8 (one globally tight term plus a narrowing prophecy rule) is
> developed on branch `global-tight`, see `GLOBAL_TIGHT.md`.  There the narrowing
> rule is a real prophecy rule, so `Deriv/Narrow.lean` is only the root-level check.

Branched from `derivation-epp`.  New Lean: `Choreff/Deriv/ProjT.lean`,
`Choreff/Deriv/Combos.lean`, `Choreff/Deriv/Narrow.lean`, `Choreff/Deriv/EraseProj.lean`.  Everything marked **(Lean)** is machine-checked,
`sorry`-free, standard axioms only.

## The question

EPP is defined by recursion on a typing derivation, not on syntax.  With
subsumption, one term has many derivations, and `let x = M₁ in M₂` gets its
bound type `t₁` from the derivation of `M₁`.  `Deriv/Obstruction.lean` showed that
one derivation for the whole network fails when an observer `p ∉ pn(M₁)` must
avoid `x` (`p ∉ pn(t₁)`) and there is no ghosting.

The proposal examined here: keep the old `letIn` rule, reading `t₁` off the
derivation.  So `let` is *in* at `p` (`(λx:⟦t₁⟧_p. P₂) P₁`) iff
`p ∈ pn(t₁) ∪ pn(M₁)`.  Then `p` never has to lose `x`, and the derivation never
has to change.  Is there a combination of choices built on this, or on anything
nearby, that gets a bisimulation from the existing prophecy completeness/soundness
and projection completeness?

## The axes

| axis | options |
|---|---|
| **D** — derivation scope | **G**: one derivation for the whole network · **PP**: one per process |
| **P** — when `let` is *in* at `p` | **P-M**: `p ∈ pn(M₁)` · **P-TM**: `p ∈ pn(t₁) ∪ pn(M₁)` |
| **O** — observer's body | **Ghost**: `x` projects to `⊥` (ghost context / `substProc 0 ⊥`) · **NoGhost**: `x` must not occur |
| **S** — who `let x = M₁ in •` blocks (`Steppable`, and `letVal`'s label) | **S-M**: `pn(M₁)` · **S-TM**: `pn(t₁) ∪ pn(M₁)` |
| **C** — `commute` of a `handle` frame past `let` | **C-TM**: `¬(p̄ ⊆ pn(t₁) ∪ pn(M₁))` (current main) · **C-M**: `¬(p̄ ⊆ pn(M₁))` (agreed fix) · **C-D**: `M₁`'s derivation row lacks `H.eff` |
| **R** — derivation after a step | preservation image · re-chosen freely |

Some combinations collapse:

* **Ghost is vacuous under P-TM.**  A P-TM observer has `p ∉ pn(t₁)`, so `x`
  already projects to `⊥` at `p` (`Der.projT`'s observer `substProc` is only
  bookkeeping).
* **Under PP with views tight at their owner, P-TM = P-M and S-TM = S-M** at the
  owner.  That is `derivation-bisim`.
* **S-TM with free re-choice (R)** unblocks `p` exactly when some derivation drops `p`
  from `t₁`.  So it reduces to "S-M plus re-choosing the derivation".
* **C only matters with handlers.**  `commute` is a `.norm` step, so it is invisible in
  traces.  For completeness, any C that implies "`M₁` is typable without `H.eff`"
  works; C-TM and C-M both do, via the sharp erasure.  C matters in only one place:
  moving side conditions *between* derivations (PP, below).

## Two network facts decide every case

**F1 — eager ⊥-β.**  If `p`'s projection has `(λx:τ. P₂) ⊥` in evaluation position,
`p` β-reduces it and runs `P₂` at once.  Nothing in the network can make `p` wait on
a type.  So:
- a choreography that blocks `p` on `t₁` (S-TM) is *behind* the network, and
  soundness fails;
- a choreography that lets `p` go (S-M) but whose projection keeps the λ is also
  behind, and completeness fails.  The relation is `N ⇝* ⟦M⟧`, and no prophecy rule
  re-introduces a λ.

**F2 — annotations are immutable** (`Annots.OkP_evolve`).  No real or prophecy step
changes a λ annotation.  So one derivation can never re-choose `t₁` in a way that
changes a participant's `⟦t₁⟧_q`.  By `EraseSlack`, dropping `p` from `t₁` does
exactly that when `t₁`'s row has an effect of both `p` and `q`.

## Verdict per combination

| # | D | P | O | S | verdict | evidence |
|---|---|---|---|---|---|---|
| 1 | G | P-M | NoGhost | S-M | ✗ completeness | `Obstruction.no_move` (F2) |
| 2 | G | P-M | NoGhost | S-TM | ✗ | as 1 |
| 3 | G | P-M | Ghost | S-M | ✓ = **fix A**; the derivation is irrelevant | `Combos.ghost_single` **(Lean)** |
| 4 | G | P-M | Ghost | S-TM | ✗ soundness | as 5: the ghosted `p` runs, the choreography blocks it |
| 5 | G | P-TM | — | S-TM | ✗ soundness (**the proposal, blocking semantics**) | `Combos.stm_unsound` **(Lean)** (F1 + F2) |
| 6 | G | P-TM | — | S-M | ✗ completeness (**the proposal, annotation-free semantics**) | `Combos.no_follow` + `Combos.halves` **(Lean)** (F1 + F2) |
| 7 | PP | tight at owner | — | S-M | ✓ handler-free; blocked on handler side conditions | `derivation-bisim`, `DERIVATION_BISIM.md` |
| 8 | G | tight everywhere | — | S-M | ? plausible, needs **one new prophecy rule** | below, not built |
| 9 | G | P-TM | — | S-M, relation up to ⊥-β | ? plausible; this is 3 moved into the relation | below, not built |

### Why the proposal (rows 5, 6) fails

The program in `Combos.lean` is open in `f : Bool@q →^{E(p,q)} Bool@q`:

    M   = let x = if_p false@p then select_{p,q} L (λy:Bool@q. f y)
                               else select_{p,q} R Rq
          in com_{p,s} true@p
    Rq  = if_q (com_{r,q} true@r) then λy:Bool@q. y else λy:Bool@q. y

    M →τ →sel_{p,q,R} M'' = let x = Rq in com_{p,s} true@p
      →com_{p,s} M'''     = let x = Rq in true@s             (S-M only)

After its `select`, `p` has left `M₁`.  `q` has not, and `q`'s remaining part
(`com_{r,q}`) is visible, so the choreography cannot absorb it into τ-steps.

- **(Lean) `q_forces`.**  Every derivation of `M` gives `x` a type with `E(p,q)`
  in its row (`forced`), so `q`'s projected `let`-λ carries `E₁(p)`.  By F2, any
  derivation of `M''` or `M'''` that `q`'s network can still reach keeps
  `p ∈ pn(t₁)`.
- **(Lean) `M_proj_p`, `run_inv`.**  Every derivation projects `M` at `p` to
  `(λx:τ. send_s true) A`.  `p`'s network is deterministic: `τ`, `⊕_q R`, then the
  β, then the send, then `⊥`.  It cannot send without consuming the λ.
- **Row 6, S-M: `no_follow`.**  For any derivation `d` of `M` and any `d'''` of
  `M'''`, it cannot hold both that `q`'s network reaches `⟦d'''⟧_q` and that `p`'s
  network, after its send, `⇝*`-reaches `⟦d'''⟧_p`:
  - if `d'''` keeps `p ∈ pn(t₁)`, then `⟦d'''⟧_p` is an application (the λ), while
    `p` is already the value `⊥`, and values stay values (`move_star_val`);
  - otherwise `q` fails.

  `halves` checks that each half is satisfiable on its own: the preservation image
  `dKeep` serves `q`, and the retightened `dTight` serves `p`.  So the theorem is not
  vacuous.
- **Row 5, S-TM: `stm_unsound`.**  Once `q`'s network follows to `M''`, the
  derivation keeps `p ∈ pn(t₁)`, so S-TM blocks `p` at the `let`.  The only
  `com_{p,s}` redex is under that `let` (`M''_com_ps`), and `M''` has no τ-step
  (`M''_no_tau`).  Yet `p`'s network reaches its send (`p_ready`).  This is
  `SlackSoundness`'s first counterexample, with the slack now *forced* rather than
  chosen.

So P-TM does remove `Obstruction`'s requirement (`p ∉ pn(t₁)` at observers), but it
only moves the problem.  With one derivation, a process in `pn(t₁) \ pn(M₁)` has two
options, and both fail:
- follow its network, which has β-reduced the λ away (F1) — only possible if `t₁`
  drops `p`, which `q` cannot follow (F2);
- keep the λ, which is behind its network.

### Ghosting makes the derivation irrelevant (row 3)

`Der.proj`'s observer case, `substProc 0 ⊥ P₂` when `p ∈ pn(t₁)`, is ghosting.
**(Lean) `ghost_single`**, on `Obstruction`'s program: the single preservation-image
derivation `dM''E` (which keeps `x : T₁`) is reached by both `p`'s and `q`'s
networks (`ghost_endpoints`).  `per_process` there needed two derivations only
because it forbade ghosting.  With ghosting, `t₁` is only ever read at `pn(M₁)`,
which is blocked anyway, so any fixed `t₁` works.  The derivation adds nothing to
the annotated fix A.

## The combinations that can work

All four avoid F1 by never letting a projection keep a λ that its network has
consumed.  They differ in how they get around F2.

**A — ghosting (row 3; the agreed fix).**  One term, annotation or derivation alike.
- Pros: no new prophecy rule; handler side conditions are read on one term.
- Cons: `ProjChoreo` needs a ghost context (`List (Option Ty)`), and every
  projection lemma is re-proved over it.

**B — per-process views (row 7; `derivation-bisim`).**  Avoids F2 by never changing
`r`'s annotations for another process's sake.
- Pros: weak bisimulation is proved handler-free, with `ProjChoreo` unchanged.
- Cons: handler rules whose side conditions mention all of `p̄` (`commute` under
  `handle`, `retEarly`, `handle`) do not transport between views.
- New observation: on that branch this is candidate fix 1 of stage 6.  The
  type-directed **C-D** (and its analogues for `retEarly` / `handle`) is the one
  choice on the C axis that is invariant under retightening, because retightening
  preserves typing.

**C — one globally tight derivation plus a narrowing prophecy rule (row 8, new).**
Retighten *every* `let` after every step (`retightAll`, already on
`derivation-bisim`).  Then `pn(t₁) ⊆ pn(M₁)` everywhere, so P-TM = P-M,
S-TM = S-M, and ghosting is vacuous: the axes collapse.
- The only obstacle is F2: retightening at `q` narrows `r`'s annotation
  `⟦t₁⟧_r ↦ ⟦eraseP q t₁⟧_r`.  That is exactly why stage 6 of `DERIVATION_BISIM.md`
  rejected global retightening.
- One prophecy rule removes the obstacle:

      (λx:τ. P) Q  ⇝  (λx:τ'. P) Q     if τ' ≤ τ and Q : τ' | ē' ⊆ ē

  `P` stays typed by narrowing (τ' ≤ τ).  With the rule, `Obstruction`'s `q`
  reaches `⟦dM''T⟧_q`: its `offer`, then one narrowing step.
- Expected cost: thread the rule through the prophecy metatheory, as was done for
  `handleRet`.
  - It is a non-computing root rule on an application, like `commute`.
  - Lemma R and the strip lemma are immediate: β on `(λx:τ.P) v` and on
    `(λx:τ'.P) v` gives the same `P[v/x]`.
  - Steps of `Q` commute with it, given preservation of `Q : τ'` (for `recv`, this
    is the same kind of premise `net_soundness` already has).
  - Plus: a network narrowing lemma; `eraseP q T ≤ T` for types of `M₁` with
    `q ∉ pn(M₁)` (`q` occurs only positively there, the same fact as
    `lem_pnTy_dom_sub_pnChoreo`); and `proj_retight` for `r ≠ q`, which is a chain
    of narrowing steps.
- Why it may be "nice": one term, so handler side conditions are read on one
  derivation (no stage-6 obstruction); no ghost contexts; `ProjChoreo` unchanged.

**D — P-TM with the relation taken up to ⊥-β (row 9, new).**  Keep the original
`ProjChoreo` and S-M, and relate `N ⇝* ⌊⟦M⟧⌋`, where `⌊·⌋` contracts every
`(λx:τ.P) ⊥`.
- `net_completeness` / `net_soundness` already accept any target network, and
  `DegenerateCtx` reaches every position, so `⟦M⟧ ⇝* ⌊⟦M⟧⌋`.
- But `⌊⟦M⟧⌋` *is* ghost projection.  Projection completeness would have to be
  re-proved through `⌊·⌋`: commutation of `⌊·⌋` with real and prophecy steps, a
  development argument.  This is A with the ghost moved from EPP into the
  relation.  It is only attractive if changing `ProjChoreo` is ruled out.

## Row 8 in detail: one globally tight derivation

New Lean: `Choreff/Deriv/EraseProj.lean`.  The retightening machinery cited below
(`eraseP`, `strengthen`, `retight`, `retightAll`) is on `derivation-bisim`
(`Bisim/Tighten.lean`, `Bisim/Transport.lean`), for the annotated language, where
a `let` annotation plays the role of the derivation's type.

**Where tightness is needed.**  Only at `let`, and there `pn(t₁) ⊆ pn(M₁)`.  A `let`
is the only construct that keeps a *chosen* type next to a term that is still
running, and the only place EPP chooses between in and observer.
- λ domains are syntactic, and λ bodies do not run.  An application `(λy:A. b) M`
  becomes a `let` by a `.norm` step, and that `let` gets a chosen type.
- Tightness is relative to a context: `pn(M₁)` reads the types of free variables,
  which come from enclosing `let`s, so `TightC` threads `Γ`.
- It must hold for every `let` that can become active, including `let`s under a λ or
  in an untaken branch.  The simplest invariant is "everywhere" (`TightC`).
- Handler annotations (`T_x`, `T_k`, `T_ret`) are syntactic, not chosen.
  `retEarly`'s tightness side condition on `T_ret` is the handler analogue.

**A tight derivation always exists.**  `retightAll Θ M` is typed at the same
`T | ē` (`retightAll_typed`) and tight at every process (`retightAll_tight`).  It
rests on `strengthen` (`p ∉ pn(M₁)` ⟹ `M₁ : eraseP p t₁`) and `eraseP_sub`
(`eraseP p t ≤ t`, so the body still types under the narrowed variable).

**No single derivation stays tight.**  Tightness at the start is not preserved by
steps, and no initial choice avoids this.  On `Combos`' program:
- every derivation gives `x` a type with `E(p,q)` (`forced`), tight at the start
  because `p ∈ pn(M₁)`;
- after `p`'s `select`, `p ∉ pn(Rq)`, so every tight derivation of `M''` drops `p`
  (`q_forces` / `letRq_not_ok`: `q`'s network cannot follow without narrowing).

Slack has two sources:
- the bound term loses participants as it runs (branch taken, `com`, `select`);
- `letVal` substitutes a value with fewer names than the variable's type, making
  `let y = x in …` in the body slack.

**When narrowing is avoidable.**
- **(Lean) `projTy_eraseP`**: for `r ≠ q`, `⟦eraseP q T⟧_r = ⟦T⟧_r` unless some effect
  in a row `eraseP` acts on mentions both `q` and `r`.
- **(Lean) `mem_pnTy_eraseP`**: `r ∈ pn(eraseP q T) ↔ r ∈ pn(T)`, so the in/observer
  status at `r` never changes either.
- **(Lean) `shared_changes`**: the condition is sharp.  On `Obstruction`'s `T₁`,
  erasing `p` changes `q`'s projection.

So re-tightening at `q` touches another process's projection *only* through a
multiparty effect that `q` shares with a process that stays.  Otherwise the only
change is at `q` itself, in→observer.  `q`'s network gets there by a real β on
`(λx.P) ⊥` plus `proj_retight`'s collapse, with no new rule.  The narrowing rule is
therefore needed exactly for shared multiparty effects in `let` types, which are
the point of Choreff, so in practice it is needed.

**Tight derivations before and after a step.**  Let `d` be tight for `M`,
`M →μ M'`, `d'` the preservation image, and `d'' = retightAll d'`:
- same shape (`Same`), same `T | ē`;
- each `let` type becomes `t'' = eraseP_L t'` with `t'' ≤ t'` and
  `pn(t'') = pn(t') \ L`, where `L` is the set of names that left `M₁` in this step.
  Tightness of `d` means `L` was in `pn(M₁)` before;
- only `let`s the step touched change: those whose bound term contains the redex,
  and, after `letVal` or β, those whose bound term mentions the substituted
  variable (a cascade through the narrowed context);
- per process `r`, `⟦d'⟧_r` and `⟦d''⟧_r` differ only in:
  - `let`s `r` itself left (in→observer: real β + collapse, `proj_retight`);
  - `let` annotations narrowed by a shared effect (one narrowing step each,
    `lem_projTy_TySub ∘ eraseP_sub`).

  Everything else is identical (`projTy_eraseP`).  So the lemma row 8 needs is
  `⟦d'⟧_r ⇝* ⟦retightAll d'⟧_r` with narrowing.  It is not proved yet: on
  `derivation-bisim` only the `r = q` case (`proj_retight`) is.

Not established: that `retightAll`'s result is independent of the order of the
processes, or that it is the least tight derivation.

## If the steps may change too

The failures above hinge on two facts: F1 is about a *real* step, F2 about *all*
steps.  Which ones can be repaired by adding steps?  New Lean:
`Choreff/Deriv/Narrow.lean`.

### What each failure needs

| failure | what is missing | kind of step |
|---|---|---|
| rows 1, 2 (`no_move`) | `q`'s `let` annotation must shrink when `p` leaves | prophecy: **narrowing** |
| row 6 with a re-chosen derivation | same, for `q` (`p` already gets there: `halves`) | prophecy: **narrowing** |
| row 6 with the preservation image | `p`'s network, which consumed the λ, must get it back | prophecy: **⊥-expansion** `P[⊥/x] ⇝ (λx:τ.P) ⊥`, or a real-step change |
| rows 4, 5 with a re-chosen derivation | re-choosing a tight `t₁` unblocks `p`; `q` must follow it | prophecy: **narrowing** |
| rows 4, 5 with the preservation image | the choreography blocks `p`, whose network is free | nothing on the prophecy side: it is a *trace* mismatch |

### Narrowing works (with a re-chosen, tight derivation)

    (λx:τ. P) Q  ⇝  (λx:τ'. P) Q        if τ' ≤ τ, pn(τ') ⊆ Θ, and Q : τ' | ē

- **(Lean) `narrowing`**: the network typing lemma the rule needs (typing survives
  pointwise narrowing of the context).  The development had weakening but not
  narrowing.
- **(Lean) `NarrowRed.preservation`**: the rule preserves typing at the ambient
  `σ | ē`.
- **(Lean) `lam_retype_step`**: real steps cannot distinguish `(λx:τ.P) Q` from
  `(λx:τ'.P) Q`.  Each step of one is matched, with the same label, by the other,
  either landing on the same process (the β) or on the same pair with `Q` stepped.
  It is symmetric, so it is the root case of both the strip lemma and Lemma R.
  Narrowing is a non-computing root rule, like `commute`.
- **(Lean) `narrow_dissolves`**: on `Combos`' program, re-choosing the tight `dTight`
  of `M'''`, `q`'s network reaches `⟦dTight⟧_q` (its `offer`, then one narrowing
  step), and `p`'s reaches `⟦dTight⟧_p` after its send.  These are exactly the
  hypotheses `no_follow` refutes without narrowing.
- The side condition is available from the choreography.  `derivation-bisim`'s
  `retight_typed` shows the retightened type is a Choreo *subtype* of the old one
  (`CtxSub`), and `lem_projTy_TySub` carries that to the network.

With narrowing, the derivation can be re-tightened after every step, so
`pn(t₁) ⊆ pn(M₁)` everywhere.  Then **all of the single-derivation rows become the
same design, row 8**: P-TM = P-M, S-TM = S-M, and ghosting is vacuous.  The choice
between them stops mattering.

What is left to check, for the full metatheory:
- a case for the rule in every prophecy lemma: preservation, substitution/shift,
  `raise_prophecy(_converse)`, Lemma R, the Crary lemmas in `Par.lean`, the strip
  lemma.  This is the same threading `handleRet` needed on `derivation-bisim`;
- `Q : τ'` must survive `Q`'s real steps for the strip lemma.  Silent steps are fine
  (`procStep_preservation`).  `recv` is the usual gap, now also at the narrowed
  type.  Received values are constants, so it looks dischargeable the way
  `recv_retype` is;
- `proj_retight` for processes other than the one leaving: `⟦M⟧_r ⇝*
  ⟦retight q M⟧_r` by narrowing steps at nested `let`s (reachable through
  `DegenerateCtx`, which has holes under λ, `fix` and handler bodies).

### ⊥-expansion does not work

Keeping the preservation-image derivation (row 6 as proposed) would need the
network to put the consumed λ back: `P[⊥/x] ⇝ (λx:τ.P) ⊥`.
**(Lean) `expansion_breaks_strip`**: `send_s true` sends, but its expansion
`(λx:τ. send_s true) ⊥` cannot send in one step (only its β is enabled).  So the
one-step strip lemma behind `net_soundness` fails.  Expansion is the inverse of a
real silent step.  Allowing it would make `⇝*` absorb backward computation and
invalidate the standardization argument too.

### Changing the real steps

- **Row 6 with the preservation image** could be rescued by letting the network
  evaluate *under* `(λx:τ. •) ⊥` instead of β-reducing it.  That is a runtime ghost:
  the body runs with `x` unbound, so `x` needs a "⊥ on use" rule.  With both rules
  the process is no longer deterministic, which `DF`'s diamond argument relies on.
  It changes the programming language to encode what ghosting does in EPP.
- **Rows 4 and 5 with the preservation image** cannot be rescued by steps at all
  without changing *communication*.  `p` would have to wait for the other
  participants of `M₁`, which needs a synchronisation message that the choreography
  does not contain.

So if only the prophecy relation may change, one rule, narrowing, makes the
single-derivation approach viable, provided the derivation is re-tightened after
each step.  If real steps may change too, nothing further becomes viable at an
acceptable price.

## Recommendation

- No combination on the original list gives a bisimulation from the existing
  structure with one derivation, no ghosting and the existing prophecy relation.
  Rows 1, 2, 5 and 6 are refuted in Lean.  Row 4 is refuted by the same argument
  as row 5, but not separately in Lean.  The two facts F1 and F2 explain all of
  them.
- Using the derivation's `pn(t₁)` in the projection (P-TM) does not help unless the
  derivation is tight, and a tight derivation needs either ghosting (A), per-process
  views (B) or a narrowing rule (C).
- Allowing new prophecy steps, the narrowing rule makes candidate C concrete.  Its
  root behaviour is now checked in Lean (`Narrow.lean`).  Every single-derivation
  row then collapses into C.
- Next experiment, in order:
  1. **C-D on views (B).**  It is small, targets the only open problem on
     `derivation-bisim`, and needs no new prophecy rule.
  2. **Global tightness plus the narrowing rule (C)**: thread `NarrowRed` through
     the prophecy metatheory on a branch off `derivation-bisim`.  It keeps one term
     (handlers become easy) at the price of one prophecy rule, and reuses
     `Bisim/Tighten.lean` and `Collapse.lean`.

## Lean inventory (this branch)

| name | file | statement |
|---|---|---|
| `Der.partT`, `Der.projT` | `Deriv/ProjT.lean` | participants counting `pn(t₁)`; EPP with `let` in iff `p ∈ pn(t₁) ∪ part(M₁)` |
| `Der.projT_eq_proj` | `Deriv/ProjT.lean` | on `let`-free terms, `projT = proj`, `partT = part` |
| `Der.projT_bot` | `Deriv/ProjT.lean` | `r ∉ partT ⟹ ⟦d⟧_r = ⊥` |
| `step₁`–`step₃` | `Deriv/Combos.lean` | the S-M run `M →τ →sel M'' →com_{p,s} M'''` |
| `forced`, `M_ok`, `letRq_not_ok`, **`q_forces`** | `Deriv/Combos.lean` | `q`'s network forces `p ∈ pn(t₁)` in every reachable derivation |
| `M_proj_p`, `run_inv`, `run_send`, `move_star_val` | `Deriv/Combos.lean` | every derivation projects `M` at `p` to one process up to `τ`; its send comes after the β, and leaves a value |
| **`no_follow`** | `Deriv/Combos.lean` | row 6: no `d'''` serves both `p` (after its send) and `q` |
| `dM`, `dKeep`, `dTight`, **`halves`** | `Deriv/Combos.lean` | non-vacuity: each half of `no_follow` holds for some derivation |
| `M''_redexes`, `M''_no_tau`, `M''_com_ps`, `p_ready`, **`stm_unsound`** | `Deriv/Combos.lean` | row 5: S-TM blocks `p`, `M''` has no τ, `p`'s network sends |
| **`ghost_single`**, `ghost_endpoints`, `ghost_proj_p` | `Deriv/Combos.lean` | row 3: with ghosting one derivation is followed by both processes |
| `NCtx`, **`narrowing`** | `Deriv/Narrow.lean` | network typing survives pointwise narrowing of the context |
| `NarrowRed`, **`NarrowRed.preservation`** | `Deriv/Narrow.lean` | the narrowing rule and its subject reduction |
| **`lam_retype_step`** | `Deriv/Narrow.lean` | real steps of `(λx:τ.P) Q` and `(λx:τ'.P) Q` match label for label |
| `MoveN`, **`narrow_dissolves`** | `Deriv/Narrow.lean` | with narrowing, both halves of `no_follow` hold for the tight `dTight` |
| **`expansion_breaks_strip`** | `Deriv/Narrow.lean` | ⊥-expansion breaks the one-step strip lemma |
| `mem_pnTy_eraseP`, **`projTy_eraseP`**, `shared_changes` | `Deriv/EraseProj.lean` | re-tightening at `q` changes `⟦T⟧_r` only via effects shared by `q` and `r` (sharp) |
