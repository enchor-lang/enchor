# Deferred changes

Clean-ups that are correct to make but were postponed until the main theorems
(projection completeness and soundness) are done. Each entry says what to
change, why, which proofs it touches, and roughly what it saves.

## 1. `ProjHandlerOutOfScope`: annotate the dummy continuation with `⊥`

**Where.** `Choreff/Projection/Defs.lean`, constructor `ProjHandlerOutOfScope.mk`:

```lean
(.fix (projTy contVarTy p) (projTy retVarTy p)
      (.app (.val (.lam (projTy contVarTy p) merged))
            (.val (.lam (projTy effVarTy p) (.app (.val (.var 2)) (.val .bot))))))
--                    ^^^^^^^^^^^^^^^^^^^ should be .bot
```

**Why.** The inner `λ z. f ⊥` is the dummy continuation passed for `k`. The type
of `k` is `contVarTy = T' →ē t`, where `T'` is the effect's resumed type
(`substPNamesTy qs eff.params sig.retType`). So `z` should be annotated with
`projTy T' p`, not `projTy effVarTy p`, which is the type of the effect's
*argument* `x`.

Both project to `⊥` whenever this constructor is used, so nothing is wrong
today:

- `p` is out of scope: `p ∉ eff.params`.
- By `WFEffSig`, `pn(sig.argType)` and `pn(sig.retType)` are contained in
  `sig.params`. After renaming, `pn(effVarTy)` and `pn(T')` are contained in
  `eff.params`.

That reasoning depends on well-formedness, though. The literal `.bot` is the
right type unconditionally. The same argument makes the fix's argument
annotation `projTy retVarTy p` always `⊥` too (the handled body is typed at
`Θ = eff.params`). That one may be changed to `.bot` as well.

**What it saves.** No typing argument disappears: `projTy effVarTy p = ⊥` is
still needed for the effect clause, whose body lives under `x : effVarTy`. The
savings are the places that only match the annotation:

| File | Proof | Saving |
|---|---|---|
| `Projection/TypePreservation.lean` | `proj_type_preservation`, `handle_handler` case | the `hAbsPn2` rewrite and part of the type-widening around the inner λ (~10–20 lines) |
| `Projection/Completeness/Redex.lean` | `proj_handle_redex` (out of scope) | `hb1` (3 lines); `outScopeKont` loses its type parameter |
| `Projection/Rename.lean` | `proj_substPNames`, out-of-scope handler case | the `projTy_substPNames` rewrite for `tx` |
| `Projection/Shift.lean`, `Projection/Substitution.lean` | `ProjHandlerOutOfScope.shift`, `proj_handler_out_subst_*` | mechanical: `.bot` is shift/subst/rename-invariant |

The net saving is roughly 20–30 lines. The main gain is that the definition
states the intended type instead of one that is only propositionally equal to
it.

## 2. Out-of-scope handler observer: drop the `λk` layer (design decision pending)

**Where.** `Choreff/Projection/Defs.lean`, `ProjHandlerOutOfScope.mk`, and the paper's
projection of `H` at an out-of-scope participant.

**Now.** The observer's handler projects (in plain text) to

    fix f. λy. (λk. ⟦M₁⟧ ⊔ ⟦M₂⟧) (λz. f ⊥)

**Candidate.** The outer `λk` layer is behaviourally redundant:

    fix k. λy. ⟦M₁⟧ ⊔ ⟦M₂⟧

**Why it was kept.** The layer makes the observer's continuation `k` a `λ`
(`λz. F ⊥`, `outScopeKont`).  That is *syntactically* the projection of the
choreography's continuation at the observer (`λy. ⟦handle ℰ[y] with H⟧ = λy. F ⊥`),
which completeness uses after a `handle` step (`outScope_handler_chain`).  With the
candidate, `k` is the `fix` value `F` itself, and relating `F` to that `λ` is
η-expansion / unfolding of a bare `fix` — not a prophecy step today (`fix` is a value;
`pFix` fires only when it is applied).

**What the candidate needs.** One value-to-value prophecy rule, the paper's named-fix
rule read as a prophecy step:

    fix k. λy. P  ⇝  λy. P[k := fix k. λy. P]

with the usual obligations of a rule with a value on the left (`from_val`, the strip
lemma, Lemma R), as for `botLam` / `botVar`.  Then, for the unrolled projection used in
proofs, `⟦handle M with H⟧'_s = merged[k := F]` and `F` unfolds to exactly `⟦cont⟧'_s`.

**Decide** whether the paper presentation should switch (cleaner rule, one more
prophecy rule) or keep the layer (no new rule).  Discussed on branch `global-tight`,
see `history/GLOBAL_TIGHT.md` stage 8.

## 3. Network handlers: drop the continuation annotation `tk` (design decision pending)

**Where.** `Network.Handler` (`Network/Syntax.lean`), `TypedN.handle`, `ProcRed.pHandle`,
the handler projections in `Projection/Defs.lean`; everything that builds or matches
`Handler.mk`.

**Observation.** The network `tk` is redundant.  `TypedN.handle` forces
`h.contVarTy = retType →ē τ`, where `τ | ē` is the handle's own type and row, and
(p-handle) takes the continuation λ's annotation from the effect signature, not from `tk`.
Its only role is to be copied: (p-handle) reinstalls `h` inside the continuation.

**Why it matters.** Re-tightening a choreography handler's `tk` (branch `handler-tight`,
`history/GLOBAL_TIGHT.md` stage 8) is in effect removing that annotation on the choreography side.
With `tk` gone from network handlers, the in-scope shared case needs no prophecy rule at
all: narrowing the handle's type is subsumption.  The branch instead uses a whole-term
retyping prophecy rule (option A), which also covers the other copied annotation below.

**What remains.** The out-of-scope observer's `fix` is annotated with `projTy tk s`
(`ProjHandlerOutOfScope.mk`), and (p-fix) copies it too.  Option B alone therefore still
needs either retyping restricted to that `fix`, or an observer projection whose
annotations do not depend on `tk`.

**Cost.** A syntax change to `Handler.mk` (one field fewer) across the whole development;
mechanical.

**Decide** after the handler soundness experiment, whether the paper and the formalization
switch to (B).

## 4. Leftovers from the 2026-10 reorganization

- **Unused members of mutual blocks.**  `scripts/Reach.lean` reports 70 declarations that
  no main result uses.  Each sits in a `mutual` block whose other members are used (for
  example `substVal_comp` beside `substProc_comp`, or the `ProjVal`/handler companions of a
  `ProjChoreo` lemma), so removing it means restructuring that block's proof.
- **`Choreo.Choreo` / `Network.Network`.**  The term type and the network type are named
  after their namespaces; the `dupNamespace` linter is silenced on them
  (`Choreo/Syntax.lean`, `Network/Syntax.lean`).  Renaming either touches almost every file.
- **Proof golfing and `explicitVarsOfIff`**: see `GOLFING.md`.
