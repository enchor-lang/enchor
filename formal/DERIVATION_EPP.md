# Experiment: EPP by induction on typing derivations

Branch `derivation-epp`, directory `Choreff/Deriv/`.  Everything below marked
**(Lean)** is machine-checked and `sorry`-free.

## The question

In `let x:T = M₁ in M₂`, the annotation `T` can mention a process `p` with no part
in `M₁` (subsumption slack).  The choreography blocks `p` on the `let`, but `⟦M⟧_p`
runs ahead (`SlackSoundness.lean`, counterexample 1).  The proposal was to drop the
annotation entirely and define EPP by recursion on the typing derivation. Does that
fix the problem better than the agreed fix?

The agreed fix, called **A** below: side conditions on `pn(M₁)` only, and the
bound variable ghosted at observers.

## What was built

A fragment of Choreo (λ, application, `ite`, `select`, `com`; no handlers) with:

| File | Content |
|---|---|
| `Deriv/Syntax.lean` | terms with an **unannotated** `let x = M₁ in M₂` |
| `Deriv/Typing.lean` | `Der Θ Γ M T ē : Type`: derivations as data.  `let` takes `t₁` from `M₁`'s derivation.  `Der.part`: participants, with `let`-bound variables typed by the derivation. |
| `Deriv/Semantics.lean` | annotation-free semantics: `let x = M₁ in •` blocks exactly `pn(M₁)` |
| `Deriv/Projection.lean` | `Der.proj : Der … → PName → Option Proc`, EPP as a **function on derivations**.  `let` is *in* iff `p ∈ part(M₁)`.  Variables project by their derivation type.  `Der.proj_bot` **(Lean)**: `r ∉ part(d) → ⟦d⟧_r = ⊥`. |
| `Deriv/Annots.lean` | `OkP_evolve` **(Lean)**: no real network step and no prophecy step ever *invents* a type annotation (other than `⊥`) |
| `Deriv/SlackResolved.lean` | counterexample 1, re-examined |
| `Deriv/Obstruction.lean` | the main result |

The network language and the prophecy relation are the existing ones, unchanged.

## Findings

### 1. Counterexample 1 goes away, but not because of derivations

**(Lean)** `SlackResolved.com_first`: the choreography can fire `com_{p,s}` first.

**(Lean)** `SlackResolved.proj_p`: *every* derivation projects `p` to the bare
`send_s true`, even one that types `M₁` with the slack type `Bool@r →_{[p]} Bool@r`.

The repair here is the annotation-free side condition (in `Step` and in the
in/obs split of `let`).  This is fix A, and it works just as well with the
annotation kept.

### 2. One derivation for all processes: a precise obstruction

With the annotation gone, `x`'s type comes from the derivation.  An observer `p`
(`p ∉ part(M₁)`) then needs `p ∉ pn(t₁)`.

**(Lean)** `obs_needs_x`: otherwise `p`'s projection of the body uses `x`, which `p`
never binds.  Dropping the binder is then a real substitution of `⊥`, which is
ghosting reintroduced.

So a single derivation must *track* `pn(M₁)` as it shrinks, and re-choose `t₁`.
That re-choice changes what *other* processes see.  The concrete program is open in
`f : Bool@q →^{E(p,q)} Bool@q`:

    M   = let x = if_p false@p then select_{p,q} L (λy:Bool@q. f y)
                               else select_{p,q} R (λy:Bool@q. y)
          in x (true@q)
    M  →τ    let x = select_{p,q} R (λy. y) in x (true@q)              (step₁)
       →sel  M'' = let x = λy:Bool@q. y in x (true@q)                  (step₂)

- **(Lean)** `forced`: every derivation of `M` gives `x` a type whose row
  contains `E(p,q)`.  So `q`'s projected `let`-λ is annotated with a row
  containing `E₁(p)`.
- In `M''`, `p` has left `M₁` (`p_left`).  A derivation `p` can use has
  `p ∉ pn(t₁'')`, so its `q`-annotation has no `E₁(p)` (`not_OE`).  This is
  `EraseSlack`'s observation, now forced on us.
- **(Lean) `no_move`**: take any derivation `d` of `M` and any `p`-usable derivation
  `d''` of `M''`.  No sequence of real network steps and prophecy steps takes
  `⟦d⟧_q` to `⟦d''⟧_q`.  The theorem is non-vacuous (`no_move_nonvacuous`).

So no relation built from `⇝*` and real steps can relate the network to a
single-derivation projection across `step₂`.  Projection completeness fails for this
design unless the prophecy relation gains a rule that **rewrites λ-annotations**,
e.g. `(λx:τ. P) Q ⇝ (λx:τ'. P) Q` with typing side conditions.  That rule would have
to be threaded through `Par.lean`, `Completeness.lean` and `Soundness.lean`.  It
would also bring along a derivation-tightening lemma and a "junk collapse" lemma,
which is `ProjSubst`-sized work.

### 3. Per-process derivations escape, and that *is* ghosting

**(Lean)** `per_process`: along `M → M'''`, the two processes end up needing
different derivations:
- `q`'s network moves to `q`'s projection of the derivation that **keeps**
  `x : T₁` (`proj_dM_q`, `proj_dM''E_q`);
- `p`'s network moves to `p`'s projection of a derivation that gives `x` a
  **`p`-free** type (`proj_dM_p`, `proj_dM''T_p`).

So EPP on derivations works only if each process may choose its own derivation.
The only difference that choice makes at `p` is that `x`'s type at `p` loses `p`,
so `x` projects to `⊥`: exactly A's ghost.

It also costs more than A:
- EPP is non-unique per process, so lemmas relating different admissible
  derivations are needed;
- a `p`-strengthening lemma is needed: if `p ∉ part(M₁)`, then `M₁` has a type
  without `p`.  Not proved here, and not needed in A;
- preservation is needed as a *function* on derivations to compute projections after
  a step (Type-level `Der` instead of Prop-level `TypedC`).

## Verdict

Dropping the annotation and projecting derivations does **not** resolve the problem
better.
- **One global derivation:** hits a machine-checked obstruction.  A participant's
  projected `let` annotation must change, and nothing in the network can change it.
- **One derivation per process:** is a heavier encoding of A.

The annotation was never the problem.  *Using* it (in `step_p` and in the in/obs
split of `let`) was.  Recommendation: implement A on the main development:
- `Steppable`'s `letA` blocks on `pn(M₁)`;
- `letVal`'s label is `pn(V)`;
- `letIn_in`/`letIn_obs` split on `p ∈ pn(M₁)`;
- a ghost context (`List (Option Ty)`) for the observer case.

That repair is the same one `SlackResolved` exercises.  The early-return
counterexample is unaffected by this choice: its fix (`handle M with H ↦ let x = M
in H.retBody` when `p̄ ⊄ pn(M)`) builds on the `let` repair either way.

Useful by-products for A:
- `OkP_evolve` (annotation provenance) is language-independent;
- it gives a cheap way to refute candidate relations: any projection whose
  annotations are not already in the network is unreachable.
