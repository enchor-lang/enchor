# One globally tight term plus a narrowing prophecy rule (branch `global-tight`)

Branched from `derivation-bisim`.  This is row 8 of `DERIVATION_COMBOS.md` (branch
`derivation-combos`): instead of one view per process, keep **one** official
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

## The plan for the completeness half

**Only the evaluation spine needs to be tight.**  `projection_completeness` uses
tightness only through `TightC.fill …).1`, i.e. `TightCtx` of the step's evaluation
context.  So the invariant can be "every `let` reachable through evaluation
positions is tight at every process", not full `TightC`.
- This matters because narrowing then happens only at evaluation positions.
  `ProjCtx`'s pinned-index layer lemmas (`proj_frame_pair_typed`,
  `proj_ansCtx_pair_typed`) cover exactly those.
- Full retightening would also narrow inside λ bodies and branches, which needs a
  pinned-index congruence toolkit for every construct.
- `RedStarAt` (which quantifies over all indices) cannot carry `narrow`'s typed side
  condition: nothing relates an arbitrary ambient row to the projected one.

**A cascade remains, on the spine.**  In `let x = M₁ in (let y = x in B)`, once `x`'s
type loses `q`, the inner `let` (on the spine, through the outer `letA`) becomes
slack at `q`.
- At `q` this must be collapsed, as in `proj_retight`.
- At `r ≠ q` it is another `narrow`.
- So the retightening function recurses into the body under the narrowed binder,
  exactly as `retight` does, but only along the spine.

**Pieces still to build:**
- `spineRetight q Γ M`, which retightens `let`s at evaluation positions only, plus
  its typing lemma;
- a spine-tightness invariant;
- `⟦M⟧_r ⇝* ⟦spineRetight q M⟧_r` at pinned indices for every `r`: collapse at
  `r = q`, narrowing at `r ≠ q`;
- `projection_completeness` with the spine hypothesis;
- the global completeness theorem, assembled with `net_completeness`.
