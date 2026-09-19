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
| `Projection/Properties.lean` | `proj_type_preservation`, `handle_handler` case | the `hAbsPn2` rewrite and part of the type-widening around the inner λ (~10–20 lines) |
| `Prophecy/ProjCompleteness.lean` | `proj_handle_redex` (out of scope) | `hb1` (3 lines); `outScopeKont` loses its type parameter |
| `Projection/Rename.lean` | `proj_substPNames`, out-of-scope handler case | the `lem_projTy_substPNames` rewrite for `tx` |
| `Projection/Properties.lean`, `Prophecy/ProjSubst.lean` | `ProjHandlerOutOfScope.shift`, `proj_handler_out_subst_*` | mechanical: `.bot` is shift/subst/rename-invariant |

The net saving is roughly 20–30 lines. The main gain is that the definition
states the intended type instead of one that is only propositionally equal to
it.
