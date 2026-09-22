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
