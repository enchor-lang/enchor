# Deadlock-freedom experiments (branch `derivation-epp`)

Log of the approaches tried on this branch toward deadlock freedom, with their
pros, cons, and where each gets stuck.  Newest attempt last.

## Attempt 0 — derivation-based EPP (see `DERIVATION_EPP.md`)

EPP on typing derivations, unannotated `let`.  With one global derivation it hits a
machine-checked obstruction (`Deriv/Obstruction.no_move`): a participant's projected
`let` annotation would have to change, and no network or prophecy step changes
annotations.  Would need a new prophecy rule rewriting λ-annotations.

## Attempt 1 — deadlock freedom *without* projection soundness (confluence)

**Idea.**  The soundness counterexamples show the network can run *ahead of / out of
order with* the choreography.  That breaks bisimulation, but deadlock freedom does
not care about order: every network process is deterministic, and offers carry
distinct labels, so two different enabled network steps never share a process and
the network step relation has the **diamond property**.  In a diamond system, if some
execution from `⟦M₀⟧` reaches a stuck `N` in `n` steps, every execution from `⟦M₀⟧`
has length `≤ n` and can still reach `N` ("random descent").  Projection
*completeness* (already proved) plus progress and normal forms build one execution
that never stops before every process is a value.  Hence `N` is all values.

No change to the language, EPP, or prophecy relation, and no new prophecy rule.

### Result: **proved** (`Choreff/DF/`, ~1100 lines, `sorry`-free, standard axioms)

```
theorem DF.deadlock_freedom (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    (hT : TypedC F D Θ [] M₀ T []) (hN₀ : Projection F D hWFF hWFD Θ M₀ N₀)
    (hReach : N₀ →* N) (hStuck : N cannot step) : every process of N is a value
```

For the **full** existing language (handlers, procedures, the annotated `let`, the
existing EPP and prophecy relation).  The premises are the ones projection
completeness already has.

| File | Content |
|---|---|
| `DF/Determinism.lean` | `ProcStep.det`: two steps of one process are the same action (`SameAct`: equal labels up to the value received / label offered), and equal labels give equal results.  From `root_silent_det`, `frame_decomp`, `raise_stuck`; needs `OfferNodup` for the offer case. |
| `DF/Nodup.lean` | `NdP`: all offers anywhere have distinct labels.  Preserved by every real step (`NdP_procStep`; shifting, substitution, process-name substitution, `pHandle`'s continuation), true of every projection (`ProjChoreo.nd`, via `MergeProc.nd` and `labelsDisjoint`), implies `OfferNodup`. |
| `DF/Diamond.lean` | `net_diamond`: `N → A`, `N → B` ⟹ `A = B ∨ ∃ C, A → C ∧ B → C`.  A step is a `Shape` (list of per-process moves); disjoint moves commute (`applyMoves_comm`); moves sharing a process coincide (`shared_eq`), since an action names its partner. |
| `DF/RandomDescent.lean` | abstract: diamond + forward-closed invariant ⟹ from `a →ⁿ z` terminal, every `a →ᵐ b` has `m ≤ n` and `b →ⁿ⁻ᵐ z`. |
| `DF/DeadlockFreedom.lean` | the glue.  Strong induction on `n - m` (distance left to the stuck state): normalise with `lem_existenceNormalForm` / `projection_normal`; `thm_progress` on the normal form; a value ⟹ the network silently reaches an all-values state (`ParStar.bifurcate`, `ParRedInt.isVal_iff`, `to_values_net`), which is terminal hence `= N`; a step (never `.norm`, by normal form) ⟹ `projection_completeness` + `net_completeness` give ≥ 1 network step keeping `N' ⇝* ⟦M'⟧`, and random descent bounds the length. |

**Pros.**
- No projection soundness, so the soundness counterexamples (let slack, early
  return) are irrelevant to deadlock freedom.  The network may run ahead or out of
  order; confluence makes that harmless.
- No change to the language, the typing, the EPP or the prophecy relation.
- Small: the only new network-level fact is determinism of processes.

**Cons / what it does not give.**
- It is not a bisimulation.  Trace correspondence (every network trace is a
  choreography trace) is still false as defined, exactly as `SlackSoundness.lean`
  shows.  If the paper wants the weak-bisimulation theorem, soundness still needs a
  design change.
- It relies on each process being deterministic.  That holds for the current
  network language because offers keep distinct labels, procedure names are unique
  (`WFProcDefs`), and effect names are unique (`WFEffSigs`).  Any future
  nondeterministic construct (internal choice, a nondeterministic receive) would
  break the diamond.

**Where the derivation-EPP / new-prophecy-rule question stands.**  It only matters for
soundness/bisimulation now.  For deadlock freedom neither is needed.
