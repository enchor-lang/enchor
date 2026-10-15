# pn-tight typing: making `pn(V) = pn(T)`

Branch `pn-tight` (from `add-botVar-prophecy-rule`).  Option 1 was explored on
`pn-tight-rowfree` and abandoned there (it does not build past effect erasure).

**Option 2 was adopted** and ported onto `handler-muoffer` as branch `pn-tight-muoffer`.
The port, its one extra rule change (`TkTight` in `THandle`, below), and what it removed
are in `history/PN_TIGHT_PORT.md`.  The rest of this file is the original experiment's write-up.

**Goal.**  In the Choreo type system, `V : T` implied only `pn(V) ⊆ pn(T)`.  The slack
came from subtyping (and from λ annotations).  The canonical case: in `M₁ M₂` with
`pn(M₁) = {p}` and `M₂` raising `F(p,q)`, `TApp` forces `M₁`'s latent row to be the
ambient row, so `M₁` is widened to `A →^{F(p,q)} B`, whose `pn` is `{p,q}`.  Can the
system be restricted so that `pn(V) = pn(T)`?

## Result: option 2 works (algorithmic application, `pnTy` keeps rows)

Three typing-rule changes (`Choreo/Typing.lean`), plus the matching `TypedEC.appR`:

| rule | change |
|---|---|
| `TySub.arrow` | new premise `pnTy right ⊆ pnTy left`, so subtyping preserves `pnTy` (`TySub.pnTy_eq`) |
| `TypedC.abs` | new premise `p̄ ∪ pn(ē) ⊆ pn(t) ∪ pn(body)`: no slack in the arrow's `p̄` or latent row |
| `TypedC.app` | `v : t →_p̄^{ē₁} t'`, **`ē₁ ⊆ ē`**, `m : t \| ē` (instead of `ē₁ = ē`) |

`THandle` needs no change *on this experiment's base*.  The handle rule's continuation
`λy. handle ℰ[y] with H` has to satisfy the new `TAbs` premise.  That holds because the
handler's clauses only involve `pnTy H.contVarTy`, which follows from `THandle`'s
existing premises (`handler_pn_tight`).

**On `pn-tight-muoffer`, `THandle` gains one premise, `TkTight`:**
`pn(tk) ⊆ p̄ ∪ pn(effBody) ∪ pn(retBody)`.  This rules out slack in the continuation
annotation `tk`, which the handler-annotation re-tightening of `handler-muoffer` used to
remove.

**New theorems** (`Choreo/Typing/PNames.lean`, `Choreo/Typing/Inversion.lean`, `Choreo/Preservation.lean`):

- `pnTy_sub_pnChoreo`: `Θ;Γ ⊢ M : T | ē → pn(T) ⊆ pn(M)`.  This holds for every
  term, not just values.
- `TypedC.pnVal_eq_pnTy`: `Θ;Γ ⊢ V : T | ē → pnVal Γ V = pnTy T`.
- `letIn_annotation_tight`: `let x : T = M₁ in M₂` typed gives `pn(T) ⊆ pn(M₁)`.
- `pnTy_inner_sub_pnChoreo` and `pnTy_dom_sub_pnChoreo` become one-line corollaries.

**Status.**  `lake build` succeeds (720 jobs, no `sorry`).  `ChoreoStep.preservation`,
`TypedC.progress`, `proj_type_preservation`, `projection_completeness` and the rest are
all re-proved.  Downstream changes were mechanical, with one exception: the projected
application widens `⟦ē₁⟧ ⊆ ⟦ē⟧` by network subtyping (`proj_latent_widen`).  This
is unrestricted on the network side, because network types carry no participants.
(`proj_type_preservation` needed `maxHeartbeats 400000` at the time; it no longer does.)

**Counterexamples** (`Counterexamples/PnTight.lean`):

- The motivating `M₁ M₂` types (`app_example`).  The widened typing of `M₁` is now
  impossible (`no_widened_typing`), as is `p̄`-slack (`no_ps_slack`).
- The let-slack counterexample to projection soundness (old `SlackSoundness.lean`,
  first part) is untypable (`Counterexamples.PnTight.SlackSoundness.untypable`).  So is the `EraseSlack.lean`
  instance (`Counterexamples.PnTight.EraseSlack.untypable`).  `BotSlack.lean`'s witness is again a slack λ.
  These files are deleted on `pn-tight-muoffer`.
- The **early-return** example (formerly `SlackSoundness.Early`) involves no slack.  It
  refutes only the strict form `𝒩' = ⟦M'⟧`; projection soundness up to `⇝*`
  (`projection_soundness`) matches it by `retEarly` + `handleRet`, so the file is deleted.

**Expressivity cost.**

- A function type can only carry effects of its own participants.  Passing
  `f : A →_{p} B` where `A →_{p}^{F(p,q)} B` is expected is rejected; eta-expansion
  does not help.  Direct calls are fine, via `TApp`.
- `if` branches returning functions must have functions with the same participants.

## Option 1 (ignore rows in `pnTy`): works for the invariant, breaks commute

Branch `pn-tight-rowfree`, WIP.  With a row-free `pnTy` and pn-preserving `TySub`,
`pnTy_sub_pnChoreo` goes through the same way.  Two problems appeared:

1. **Scoping needs rows anyway.**  `Θ` must still bound the names in effect sets.
   Process-name renaming needs this for `EffSetNodup` (`F(q,r)[q:=r]`).  The network
   side's `EffSet.Sub` needs it too.  So every type needs two name sets, a row-free
   `pnTy` (participation) and `pnTyAll` (scope).  The `TAbs` body context has to be
   `pnTyAll` for scope, plus a separate tightness side condition.
2. **"Dead" effects break the handler commute rule.**  Take
   `f : A →_{p}^{F(p,q)} B` in `Γ`.  Its type is row-free `{p}`, so the effect can
   never actually fire.  The term `handle (let x = f v in M) with H_{F(p,q)}` satisfies
   commute's side condition `¬({p,q} ⊆ pn(f v) = {p})`.  But after the commute, `f v`
   has to be typed without `F(p,q)` in its row, which is impossible because the row
   comes from `f`'s type.  `TypedC.effectErase_strong` fails at exactly this point.  The
   same applies to the `return` normalizing step (`lem_handle_to_let_typed`).
   - Repair: state commute's side condition with a row-inclusive "may raise" pn on
     terms, i.e. a second `pnChoreoAll`.  This is the "who must wait ≠ who could raise"
     distinction.
   - This is argued on paper, not machine-checked.

Option 1 is more expressive: it accepts the higher-order example above.  It costs a
doubled pn infrastructure for types *and* terms, and a Semantics change.

## A third variant (not built)

Annotate λ with its participant set and define `pn(λ)` from the annotation (EPP by
annotation, as in Chor λ).  `pn(V) = pn(T)` then holds by definition, and `p̄`-slack
becomes "real": the λ projects to `λx.⊥` at the extra processes.  This avoids option 2's
`TAbs` side condition and the `if`-branch restriction.  It still needs pn-preserving
`TySub`, so it keeps the higher-order limitation.
