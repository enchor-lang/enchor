# Choreff Module Reference

Quick-lookup guide for definitions and theorems. For the project overview see `../CLAUDE.md`.

## Import / Dependency Order

```
Common
  └─ Choreo/Syntax ──── Choreo/Subst ──── Choreo/Typing ──── Choreo/Semantics ──── Choreo/Properties
  └─ Network/Syntax ─── Network/Subst ─── Network/Typing ─── Network/Semantics
                                          Projection/Defs  (needs Choreo/Semantics + Network/Subst)
                                          Projection/Properties (needs all of the above + Choreo/Properties)
                                          Prophecy/Defs → Ctx → Preservation → Substitution → ProjCtx → Projection
                                          Steps            (needs Choreo/Properties + Projection/Properties)
```

---

## Common.lean

Primitive sorts shared by both languages:

| Name | Type | Meaning |
|---|---|---|
| `PName` | `String` | process name |
| `BrLabel` | `String` | branch label |
| `ProcName` | `String` | procedure name |
| `EffName` | `String` | effect name |
| `BaseTy` | `String` | base type name |
| `Const` | inductive | `bool b` or `unit` |
| `Effect` | structure | `{ name : EffName; params : List PName }` |

---

## Choreo/

### Syntax.lean

Core AST in namespace `Choreff.Choreo`.

**Types** (`Ty`): `arrow T ps ē T'` (function type annotated with participant set `ps` and effect row `ē`), `baseat α p` (base type located at process `p`).

**Terms** (mutually inductive `Val` / `Choreo` / `CHandler`):
- `Val`: `var` (de Bruijn), `lam`, `com p q` (communication primitive), `const c p`
- `Choreo`: `val`, `app`, `letIn`, `ite p cond thenB elseB` (owner `p` decides branch), `select p q l body`, `handle body h`, `raise eff V` (the argument is a *value*), `call f ps`
- `CHandler.mk eff tx tk effBody tr retBody` — in `effBody`: idx 0 = `k` (continuation), idx 1 = `x`; in `retBody`: idx 0 = `x`

**Global environments**: `CProcDef` (procedure definition), `CEffSig` (effect signature).

### Subst.lean

- `substChoreo i v M`, `substVal i v V` — substitute `Val` for de Bruijn index `i`
- `substPNamesChoreo qs ps M` — simultaneously replace process names `qs` with `ps`
- Shift helpers: `shiftChoreo c d M`, `shiftVal c d V`

### Typing.lean

**Key judgments** (namespace `Choreff.Choreo`):

- `TypedC F D Θ Γ M T ē` — main typing judgment (`Θ ; Γ ⊢_{F,D} M : T | ē`)
- `TySub Θ t1 t2` — subtyping (contravariant in domain, covariant in codomain, effect row subset)
- `EffRow.sub Θ ē1 ē2` — `ē1 ⊆ ē2` with `pn(ē2) ⊆ Θ`

**Well-formedness**: `WFEffSigs F`, `WFProcDefs F D` — require distinct names and well-typed bodies.

**Process-name helpers**: `pnTy`, `pnVal Γ`, `pnChoreo Γ`, `pnCHandler Γ`, `pnEffRow`, `pnTy_inner` (strips arrows to reach inner `baseat`).

### Semantics.lean

Evaluation is left-to-right with commute rules to reorder independent subexpressions.

**Structural types**:
- `Frame` — one-hole contexts wrapping one subterm: `appL`, `appR`, `ite`, `letL`, `handle`
  (Choreo has no `raise` frame: `raise eff V` takes a value, so its argument never steps.)
- `AnsCtx` — answering contexts (hole at continuation position): `letA t m`, `selA p q l`
- `EvalCtx` — sequence of `Frame` and `AnsCtx` layers (outermost first)

**Key predicates**:
- `Steppable p Γ ctx` — process `p` can step inside context `ctx` (blocked by `AnsCtx` whose `pn` contains `p`)
- `SteppableAll ps Γ ctx` — all processes in `ps` are steppable in `ctx`

**Reduction**:
- `ChoreoRed F D Γ M lbl M'` — notions of reduction with label `CLabel` (`.norm`, `.parts ps`, `.com p q`, `.sel p q l`)
- `ChoreoStep F D Γ M evlbl M'` — applies `ChoreoRed` under a steppable `EvalCtx`; labels are `EvalLabel` (`.tau`, `.com p q`, `.sel p q l`)
- `ChoreoNormRed F D Γ M M'` — "`M` reaches `M'` by zero or more `.norm` steps".
  Two constructors only: `base` (reflexivity) and `step`, which folds the evaluation
  context into the step exactly as `ChoreoStep.tau_norm` does:
  `ChoreoRed … (ctx.boundVariables ++ Γ) m .norm m'` plus
  `ChoreoNormRed … Γ (ctx.fill m') m''` gives `ChoreoNormRed … Γ (ctx.fill m) m''`.
  Congruence and transitivity are *derived* — `ChoreoNormRed.normRed` (the `ctx = •`
  case), `ChoreoNormRed.lift` and `ChoreoNormRed.trans` are theorems right below the
  inductive, with the same signatures the old constructors had, so call sites are
  unchanged.  `lift` goes through `EvalCtx.comp`.

**`EvalCtx` helpers**: `fill`, `comp` (nest one context in another's hole, with
`fill_comp` and `boundVariables_comp`), `pn`, `boundVariables`, `boundHandlers`, `depth`.

**Theorem** `evalCtx_fill_pn` — sandwich property: `pn(ctx) ⊆ pn(ctx[M]) ⊆ pn(ctx) ∪ pn(M)`.

### Properties.lean

Structural lemmas used throughout the rest of the formalization, plus the two main
theorems of the Choreo language.

**Main theorems**:
- `thm_preservation` — a `ChoreoStep` preserves typing (any label, under a steppable evaluation context)
- `thm_progress` — a closed, well-typed, effect-free choreography is a value or can step
- `lem_progressEff` — progress with ambient effects: value, steps, or stuck on an unhandled `raise`
- `lem_preservationSmall` — preservation for a single unlabeled `ChoreoRed` step (no evaluation context)

**Type infrastructure**:
- `TySub.refl`, `TySub.trans` — subtyping is a preorder
- `eraseEffTy eff T` — remove one effect from all rows in `T`
- `IsChoreoCommuteStep`, `ChoreoCommuteRed` — commute-only reduction (used in normal-form existence arguments)

**Evaluation context typing** (`TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē`) — types a context as a "function" from a hole of type `τ₁` in inner context `Θ'` to a whole expression of type `τ₂` in outer context `Θ`.

**Weakening**: `lem_weakening_choreo`, `lem_weakening_val`, `lem_weakening_general`, `lem_pctx_extend`, `lem_pctx_narrow_val`

**Inversion lemmas** (chase through `TypedC.sub` wrappers): `lem_inv_app`, `lem_inv_ite`, `lem_inv_letIn`, `lem_inv_sel`, `lem_inv_handle`, `lem_inv_lam`, `lem_inv_com`, `lem_inv_raise`

**Process-name helpers**: `lem_pnTy_nonempty`, `lem_pnChoreo_nonempty`, `lem_pn_in_pctx`, `lem_pnTy_inner_sub_pnChoreo`, `lem_pnTy_inner_unique`

**Substitution lemmas**: `lem_varSub_choreo`, `lem_varSub_pn_choreo`, `lem_procsub_in_choreo`, `lem_pnTy_substPNames`, `lem_TySub_substPNames`

---

## Network/

### Syntax.lean

Namespace `Choreff.Network`.

**Types** (`Ty`): `arrow τ ē τ'`, `base α`, `bot` (diverging/⊥ process; treated equirecursively as `⊥ ≅ ⊥ → ⊥`).

**Terms** (mutually inductive `Val` / `Proc` / `Handler`):
- `Val`: `var`, `lam`, `fix τ body` (fixpoint; idx 0 = arg, idx 1 = self in body), `send p`, `recv p`, `const c`, `bot`
- `Proc`: `val`, `app`, `ite`, `select p l body`, `offer p branches`, `handle`, `raise eff P` (argument is an arbitrary `Proc`, evaluated under the `raise` frame), `call f ps`, `mu τk P` (branch `handler-muoffer`: recursive offer, binds `k` idx 0 and `x` idx 1; `P` is an offer or `⊥`, `MuBody`)
- `Handler` — same structure as `CHandler`

**Network**: `abbrev Network := Finmap (fun _ : PName => Proc)` — unordered parallel composition.

### Subst.lean

Same pattern as `Choreo/Subst.lean`: `substProc`, `substVal`, `shiftProc`, `shiftVal`, `substPNamesProc`.

### Typing.lean

- `TypedN F D Θ Γ P τ ē` — per-process typing judgment
- `TySub` — includes `bot_unfold : ⊥ ≤ (⊥ → ⊥)` and `trans` (explicit transitivity rule) in addition to standard arrow/base rules
- `TySub.refl` — proved by structural induction in this file

### Semantics.lean

- `EvalCtx := List Frame` — `Frame` is `appL`/`appR`/`ite`/`handle`/`raise` (simpler than
  Choreo: no `AnsCtx` layer).  The `raise e •` frame is what lets a network `raise`'s
  argument reduce, and is what gives `sub_prophecy` a context to step under.
- `ProcRed D P lbl P'` — single-process reduction with `PLabel` (`.sendL p c`, `.recvL p c`, `.selectL p l`, `.offerL p l`, `.silent`); `muOffer` (unroll with the offer) and `muBot` (`μk.⊥ ↦ ⊥`) on branch `handler-muoffer`
- `ProcStep D` — `ProcRed` under an `EvalCtx`
- `NetStep D N lbl N'` — network reduction: `.tau` (silent), `.com p q` (send/recv sync), `.sel p q l` (select/offer sync)
- `NetStepSilent_Star` — reflexive-transitive closure of silent `NetStep`

### Properties.lean

Structural lemmas, mirroring `Choreo/Properties.lean`'s shape, culminating in preservation.

**Main theorems**:
- `procRed_preservation` — subject reduction for `.silent` `ProcRed` (a single process's pure reduction)
- `procStep_preservation` — subject reduction for `.silent` `ProcStep` (built from `procRed_preservation` plus context typing)

Scoped to `.silent` labels only: `send`/`recv`/`select`/`offer` preservation is a
network-level (`NetStep`) question, not a single-process fact — see
`lem_effectsToContexts`/`lem_contextSub` (evaluation-context typing) below.

**Shared infrastructure** (same role as the Choreo analogues): `lem_weakening_general`/
`lem_weakening_val`/`lem_weakening_TypedEC`, `lem_inv_*` inversion lemmas
(app/ite/bot/lam/fix/call/raise/handle/offer), `lem_varSub_proc`, `lem_procsub_in_proc`
(process-name substitution preserves typing), `EffRow_sub_mono`/`TySub_mono`/
`lem_pctx_extend` (Θ-monotonicity).

---

## Projection/Defs.lean

Namespace `Choreff`. EPP definitions.

**`MergeProc P1 P2 P`** — merge two projected processes for observer processes in `ite`/`offer`. Only two cases: both `⊥` merges to `⊥`; disjoint `offer` branches merge to their concatenation.

**Type/effect projection**:
- `projTy : Choreo.Ty → PName → Network.Ty` — project a choreography type to a network type for participant `p`; returns `⊥` if `p` is not involved
- `projEffect : Effect → PName → Option Effect` — project one effect to a local effect for `p` (renames it to `F_i` where `i` is `p`'s position in `eff.params`); returns `none` if `p` ∉ `eff.params`
- `projEffRow : List Effect → PName → List Effect`

**Main projection** (mutually inductive, namespace `Choreff`):
- `ProjVal F D hWFF hWFD p Γ V v` — project choreography value `V` to network value `v` for participant `p`
- `ProjChoreo F D hWFF hWFD p Γ M P` — project choreography `M` to network process `P` for `p`
- `ProjHandlerInScope` / `ProjHandlerOutOfScope` — handler projection when `p` is/isn't a handler participant

Each constructor has two variants: `*_in` (p is a participant, produces real code) and `*_bot` (p is not a participant, produces `⊥`). The `WFEffSigs`/`WFProcDefs` witnesses are carried in the relation so that recursion on a `Proj*` derivation always has well-formedness available.

---

## Projection/Properties.lean

References: §5.2/§5.3 of `choreo-par.lyx`. Fully proved, no `sorry`s.

**Uniqueness**:
- `ProjChoreo.inj_eq` — projection determines a unique result
- `ProjVal.inj_eq`, `ProjHandlerInScope.inj_eq`, `ProjHandlerOutOfScope.inj_eq`, `MergeProc.inj_eq`

**§5.2 Lemma 2**: `lem_proj_bot` — `P = ⊥ ↔ p ∉ pnChoreo Γ M`; likewise `lem_proj_bot_val`

**§5.2 Lemma 4**: `lem_proj_modularity` — if `p ∉ pn(M1)` and `p ∉ pn(M2)`, then `C[M1]` and `C[M2]` project identically for `p`.
Requires auxiliary types `Context` / `HdlContext` (full choreography contexts with a hole), and helper theorems `context_fill_pn`, `lem_ctx_pnTy_inner`.

**§5.3 Theorem — projection preserves typing** (the headline result of this file):
- `proj_type_preservation` — if `M` is typed `T | ē`, then for every participant `p`, `M`'s projection is a well-typed Network process at `projTy T p | projEffRow ē p`
- `proj_WFDef_preservation` — EPP preserves procedure-definition well-formedness (`Choreo.WFProcDefs → Network.WFProcDefs` under `IsProjProcDefs`)
- `lem_MergeProc_typed` — `MergeProc` preserves typing (needed for the `ite`/`offer` cases of `proj_type_preservation`)

---

## Prophecy/

Namespace `Choreff.Prophecy` (definitions) and `Choreff` (theorems). The auxiliary
reduction the completeness argument runs through, plus its substitution and preservation
theory. Corresponds to the `lem:prophecy-*` / `lem:*-prophecy` lemmas of `appendices.tex`.

**The relation is *typed***: `ProphecyRed FSig D Θ Γ ē`, with `ProphecyProcRed`/`Star`
also carrying the result type `τ`. This is not cosmetic — see "Why typed" below.

### Defs.lean

- `DegenerateFrame` — `select p l`, `offer p l`, `lamapp τ Q`; with `fill`, `pn`,
  `binderCount`, `tyCtx`.
- `DegenerateCtx` / `DegenerateHdlCtx` (mutual) — one-hole contexts over `Proc`; `fill`,
  `tyCtx` (the types bound on the path to the hole, innermost first).
  `offer` carries `before`/`after` branch lists, so the hole may sit at *any* branch.
- `TypedDegenerateCtx F D Θ Γ O τ₁ ē₁ τ₂ ē₂` — "plugging `τ₁ | ē₁` (in `O.tyCtx ++ Γ`)
  into `O` gives `τ₂ | ē₂` in `Γ`". Deliberately a **single, non-mutual** inductive (the
  two `DegenerateHdlCtx` shapes appear as `handleEff`/`handleRet`) because Lean's
  `induction` tactic does not support mutual inductives. Reuses `Network.TypedEC` for the
  pure-`Frame` layer.
- `ProphecyRed` — `compute` (silent `ProcRed`), `prune` (keep a *sublist* of the branches,
  at least one — sublist, not subset, so that distinct labels stay distinct; soundness
  needs it),
  `commute` (swap a `Frame` past a `DegenerateFrame`, shifting the frame past its
  binders), `bottom` (unfold `⊥` in `⊥ P`), `botLam` (fold `λ x:⊥. ⊥` back to `⊥`),
  `botVar` (a variable bound at `⊥` in Γ becomes `⊥`), `handleRet` (an inert handler is its
  return clause), `narrow` (branch `global-tight`: `(λx:τ.B) Q ⇝ (λx:τ'.B) Q` for `τ' ≤ τ`,
  `Q : τ'`; follows a re-tightened `let` annotation, see `../GLOBAL_TIGHT.md`).
  `botLam` and `botVar` are the only rules with a value on the left — see
  `ProphecyRed.from_val` in `Ctx.lean`; `Choreff/BotSlack.lean` for why `botLam` has
  to exist.  `botVar` exists for projection completeness: the network's (p-handle)
  continuation is `λ x:⊥. handle ℰ[x] with h`, while projecting the choreography's
  continuation at a handler participant absent from the resumed type gives
  `λ x:⊥. handle ℰ'[⊥] with h` (the variable projects to `⊥`, and `ℰ` collapses).
- `ProphecyProcRed` / `ProphecyProcRedStar` / `ProphecyStep`.  `ProphecyProcRed.retype`
  (branch `handler-tight`): `P ⇝ P'` when `Network.eraseProc P = eraseProc P'` (arrow
  annotations collapsed, base/`⊥` kept) and both are typed at the ambient `τ | ē`.  It is the
  one rule not built from `ProphecyRed`.  Needed because real steps copy handler/`fix`
  annotations; see `../GLOBAL_TIGHT.md` stage 8 for why only arrows may change.

### Why typed (do not "simplify" this away)

`commute`'s side condition blocks swapping a handler for `F(p̄)` past `(λ x:t. •) Q`
unless `Q` can be typed *without* `F(p̄)`:

```
∃ ē', ē' ⊆ ē ∧ h.eff ∉ ē' ∧ TypedN FSig D Θ Γ Q t ē'
```

- The earlier `pn`-based proxy is **not stable under substitution** at the network level:
  `pn` grows when a value replaces a variable. Choreo escapes this because its types are
  located (`baseat α p`) and satisfy `pn(V) ⊆ pn(τ)`; that lemma is *false* for the network
  language (`send`/`recv`, `abs`/`fix` and `TySub` each fail it — `Network.Ty.base` carries
  no location, and `projTy` erases both the location and the arrow's participant list).
- The condition must be **existential**: a universal form ("every row of `Q` omits
  `h.eff`") is false for every typeable `Q`, since `TypedN.sub` can always widen a row.
- It must be **relative to the ambient row** (`ē' ⊆ ē`): preservation needs `Q : t | ē`, and
  without the inclusion there is no way to subsume the witness up. The alternative is an
  effect-intersection theorem the development does not have. This is why `ProphecyRed`
  carries `ē`.
- Equivalent to `TypedN … Q t (ē.filter (· ≠ h.eff))`. Stable under substitution because
  `lem_varSub_proc_generalized` preserves the effect row *exactly*.

### Ctx.lean

Two namespaces. In `Choreff.Network` (helpers that belong in `Network/Properties.lean`
but live here to keep rebuilds cheap):

- `Frame.subst` / `substEvalCtx`, `substProc_frame_fill`, `substProc_evalCtx_fill`,
  `EvalCtx.boundHandlers_substEvalCtx`, `Frame.subst_shift_comm`, `shiftFrame_zero`
- **`substVal_comp` / `substProc_comp` / `substHandler_comp` / `substBrs_comp`** — the de
  Bruijn substitution lemma, `P[j := u][j+k := w] = P[j+k+1 := w][j := u[k := w]]`.
  Note `u` lives in the context *after* the slot it fills (matching
  `lem_varSub_proc_generalized`), so on the right it is substituted at `k`, not `j+k`.
  Auxiliaries: `lem_subst_shift_comm_zero{,_val}`, `lem_subst_shift_drop`, `substVal_var`.
- `lem_varSub_TypedEC`, `lem_weakening_TypedEC_general` (the existing
  `lem_weakening_TypedEC` only covers the outermost prefix)
- `lem_inv_choose`, `lem_TySub_bot_domain`, `lem_TypedEC_effRow` (an evaluation context
  only adds effects at its `handle` frames)

In `Choreff.Prophecy`:

- `comp` / `fill_comp` / `tyCtx_comp`, `depth` (= `tyCtx.length`), `subst`/`shift` for
  contexts with their `fill` lemmas, `tyCtx_subst`/`tyCtx_shift`
- `TypedDegenerateCtx.comp` (needs `pn` hypotheses for its `sub` case — get them from
  `lem_pn_in_pctx` on the redex's own typing) and `TypedDegenerateCtx.fill_typed`
- `ProphecyProcRed.under` / `.sub`, `ProphecyProcRedStar.single`/`.append`/`.under`/`.sub`

### Preservation.lean

`prophecyRed_preservation` (one notion of reduction) and `preservation_prophecy` (under a
context). The `commute` case is direct: inversion puts the handled body at `h.eff :: ē`,
the target needs the argument at `ē`, and that is exactly the side condition.

### Substitution.lean

`Network.ClosedVal`/`ClosedProc` (shift-invariance) and `ClosedProc.of_typed_nil`;
`substBrs_eq_map`/`shiftBrs_eq_map`; **`ProcRed_subst`** (mirror of `ProcRed_shift`;
`pDef` uses `WFProcDefs` for closedness, `pHandle` needs `substEvalCtx_shift_comm`).

Then the appendix lemmas, **all four proved**: `prophecy_sub` (`lem:prophecy-sub`;
because of `botVar` it is *step or equal* — substituting `⊥` into `x ⇝ ⊥` gives `⊥ = ⊥`,
and so is `prophecyRed_subst`),
`sub_prophecy` (`lem:sub-prophecy`), `raise_prophecy` and `raise_prophecy_converse`.
Supporting: `prophecyRed_subst`, `typedDegCtx_subst`/`typedDegCtx_weaken`,
`prophecyRed_shift`/`prophecyProcRed_shift`, `sub_prophecy_brs`, `raise_in_effRow`,
`prophecy_closed`, `raise_fill_typed`.

The two `raise_*` lemmas share one auxiliary shape, `raise_prophecy{,_converse}_aux`,
which is structural recursion on the `DegenerateCtx` `O` deciding how `O` and the
evaluation context `ctx` can decompose the same term.  Every case is one of three:
RECURSE (they agree on the outermost layer), v-STEP (`ctx = []`, the step is inside the
raise's argument — this is what produces `v ⇝ v'`), or SIDE BRANCH (the step is off the
evaluation path).  The converse adds a fourth: where `O`'s hole sits directly under an
evaluation frame, `O` *is* an evaluation context and `P₀` simply takes a silent step —
the left disjunct.  Those same sub-cases are impossible in `raise_prophecy`, because
there a value would have to step.

`sub_prophecy` inducts on `P`'s **typing derivation**, not on `P`, because every
congruence step needs a `TypedDegenerateCtx` witness; it therefore depends on
`preservation_prophecy` (the intermediates mix `v`- and `v'`-substituted subterms).

The `raise_*` lemmas' continuation clause is stated at exactly the instance
`ProcRed.pHandle` builds — the *shifted* contexts filled with `.var 0` at `τret :: Γ`.
The shift is not optional: the evaluation context binds nothing, but the continuation λ
does. Generalising to an arbitrary filler under an arbitrary weakening is the same proof
with `shiftEvalCtx 0 Δ.length`.

### Network/Erase.lean (branch `handler-tight`)

`eraseTy` (arrows collapse), `eraseVal`/`eraseProc`/`eraseHandler`/`eraseBrs`,
`eraseFrame`/`eraseCtx`; commutation with shift/subst/fill; shape inversions
(`eraseProc_eq_*`, `eraseVal_eq_*`); `eraseProc_eq_ctx_fill` (a context is determined up to
erasure); **`ProcRed.erase_lockstep` / `ProcStep.erase_lockstep`** (erasure-equal terms take
the same real steps).

### Par.lean

`ParRed` — typed *parallel* prophecy reduction, plus Crary's standardization development
(CMU-CS-09-137, after Takahashi), which is what makes the network-level completeness
induction terminate (see the file header for the counterexample it avoids).  **No
`sorry`s.**

Congruence rules mirror `TypedN`'s.  There is no parallel version of each notion of
reduction, just one `step` constructor (a top-level `ProphecyRed`, then a parallel step),
so `commute`, `prune`, `bottom`, `botLam` and `botVar` are reused unchanged.  `ParRedInt`
is the internal relation (no contraction at the active position); unlike Crary's it keeps a
root constructor, since those five rules fire at the root yet are never real steps
(`ProphecyRedNC` collects them).

| Crary | here |
|---|---|
| Lemma 1 (substitution) | `ParRed.subst` |
| Lemmas 2, 3 (`⇓` congruence) | `StrongPar.appL`/`.app`/`.ite`/`.raise`/`.handle` |
| Lemmas 4, 5 | not needed — `step` contracts first, so the IH applies directly |
| — | `ncStep_postpone` (Lemma R) |
| Lemma 6 | `ParRed.toStrong` |
| Lemma 7 (postponement) | `ParRedInt.postpone` |
| Corollary 8 | `postpone_int` / `postpone_star` |
| Lemma 9 (bifurcation) | `ParStar.bifurcate` |

Two lemmas have no Crary analogue, both because his `int⇛` cannot contract at the root:

- **`ncStep_postpone` (Lemma R)** — a root rule commutes with the evaluation steps after
  it and comes back as a root rule.  Needs typing *and* closedness (`⊥ Q` steps only when
  `Q` is literally `⊥`, which follows from `Q : ⊥` only for closed `Q`), so Lemma 6 upward
  is stated at `Γ = []`.  That costs nothing: every recursive call sits at an evaluation
  position, and those never bind.
- **`ParRedInt.raise_inv`** — `raise_prophecy_converse` at `ParRed`.  Postponement's
  conclusion must be ONE parallel step, where the existing lemma's continuation clause
  yields `⇝*`.  Used for the (p-handle) case of `postpone`.

`ann` (both `ParRed` and `ParRedInt`, branch `handler-tight`): retyping as a *prefix*,
like `step`.  Every lemma treats it by erasure lockstep; the value inversions return the
source up to erasure.

Supporting: `toStar` (`⇛ ⊆ ⇝*`), `shift`, `refl`, `typed_left`/`typed_right`,
`ParRedInt.isVal_iff`, the `ParRed`-into-a-value inversions (`val_target_lam`/`_fix`/`_bot`/
`_const`, all resting on `ProphecyRed.from_val`), `effRow_nil_of_isVal`, and the
step-decomposition lemmas (`ProcStep.app_decomp` and friends).

### Completeness.lean

`thm:prophecy-completeness` — **fully proved, no `sorry`s**.

- **`net_completeness`**: if `𝒩 ⇝* 𝒩₁` (pointwise, `NetProphecyStar` at a fixed per-process
  type assignment `T`) and `𝒩₁ →μ Ñ` with `Ñ` typed at `T`, then
  `𝒩 →τ* 𝒩₂ →μ 𝒩'` with `𝒩' ⇝* Ñ`.  Generalises the appendix's `⟦M⟧` to any `𝒩₁`.
- **`proc_completeness`**: the single-process version, for a whole `⇝*` chain — convert the
  chain to `ParStar` (`ParStar.ofProphecyStar`), bifurcate, then push the internal part past
  the real step (`ParIntStar.push`).  Each postponement leaves one parallel step AFTER the
  real step, so the induction terminates (the appendix's does not).

**Gap 1 (typing after `recv`).**  `NTRecv` types `recv p : ⊥ → τ` for any τ, so the
typing premise on `Ñ` is necessary.  Downstream, `NetProphecyStar.typed_of_target`
discharges it: projection completeness gives `Ñ ⇝* ⟦M₂⟧` with `⟦M₂⟧` typed.  Machinery:
`recv_retype` (same evaluation context), `step_result_typed` (one exception: a bare `recv`
redex, handled from the enclosing frame), `val_arrow_domain_swap` / `ParRed.val_domain_swap`
(the one frame whose cap is not syntactic is `v •`), `ParRedInt.recv_redex_source`.

**Labelled steps.**  `ParRedInt.postpone_label` and `ncStep_postpone_label` are Lemma 7 and
Lemma R for `send`/`recv`/`select`/`offer`.

**Network relation.**  `NetProphecyStar` (pointwise, fixed `T`) is used rather than chains
of `ProphecyStep` (Defs.lean), whose `∃ τ ē` per step would not fix the types a chain is
bifurcated at.  `EvalCtx.leaf_unique` rules out a process communicating with itself.

### Soundness.lean

`thm:prophecy-soundness` — **fully proved, no `sorry`s**.  Unlike completeness, no
standardization is needed: pushing one prophecy step past one real step leaves at most
one real step, and the `⇝*` residue lands on the *result* side, where it is only composed.
So the chain is consumed one step at a time (a strip-lemma induction).

- **`ParRed.strip`** (`lem:soundness-step`, generalised to `⇛`): `P ⇛ P₂`, `P →μ P₁` gives
  `StripConcl`: `μ = τ ∧ P₁ ⇝* P₂`, or `P₂ →μ P₃ ∧ P₁ ⇝* P₃`, or `OfferFail` (the prophecy
  side pruned the fired label).  Induction on the `ParRed` derivation at `Γ = []`; root
  rules via `root_strip` (forward Lemma R); (p-handle) via **`ParRed.raise_fwd`** (forward
  mirror of `ParRedInt.raise_inv`, needed because `raise_prophecy`'s value clause is at an
  arbitrary `τarg`, which `sub_prophecy` cannot use).  `soundness_step` is the `⇝` instance.
- **`proc_soundness`**: over a whole `⇝*` chain.
- **`net_soundness`**: pointwise at `T`, mirroring `net_completeness`.

Three repairs relative to the appendix, each a premise:
- *recv typing* (`hP₁` / `hTy`): the real step's result must be typed at `T`.  Without it
  the lemma is false: `(λz:Bool. M)(recv ⊥)` receiving `()` gives an untypable `P₁`, from
  which no typed `⇝` step starts.
- *distinct labels* (`OfferNodup` / `hNodup`): with `&{(l,A),(l,B)} ⇝ &{(l,B)}` and the real
  step picking `A`, nothing relates `A` to `B`.  Pruning keeps a sublist, so this persists.
- *Prune position*: the appendix states the Prune hypothesis only for a root offer.
  Here it is an outcome (`OfferFail`), refuted at network level by **`SelectCoherent 𝒩₀`**
  (if `p` can select `l` towards `q` and `q` offers from `p`, the offer has `l`).
  `SelectCoherent.of_star` transports it backwards along `⇝*` (the appendix's step (i)),
  so for `⟦M⟧` it suffices to prove it for the projection of a normal form — the
  appendix's steps (ii)–(viii).  Beware its step (v): `redexAt.ite` lets `q`'s redex be an
  `ite` observed by `q` (a merged offer), not a select; unique decomposition still gives
  `Δ = Δ'` since that `ite` is a redex at its owner `p`.

Supporting: `ParRed.offer_track` (`lem:prophecy-select` (1)), `val_source_{rigid,bot,lam,fix}`,
`val_domain_swap_src`, `recv_redex_target`, `ProcStep.root_silent_det`,
`ProcStep.raise_stuck`, `star_{app,ite,raise,handle}`.

### ProjCtx.lean

Congruence infrastructure for `projection_normal`, one Choreo context layer at a time.
The indices are **pinned** to projections of Choreo typings rather than quantified as in
`RedStarAt`: `commute`'s side condition is relative to the ambient row, and network
inversion of a `handle` frame gives no lower bound on the hole's row.  (Choreo's
`lem_inv_app`/`_ite`/`_letIn`/`_sel` return sub-terms at exactly the outer `T | ē`,
which is what makes pinning workable.)

- `proj_frame_pair_typed` (Lemma A): if `p ∈ pn(N)`, `⟦f[N]⟧ = nf[⟦N⟧]` with
  `TypedEC [nf]` from the projected hole indices to the projected outer ones, and
  `nf[⟦N'⟧] →τ* ⟦f[N']⟧` for the other side of the step.  It builds `nf` itself rather
  than taking it from `lem_proj_frame`: `v v` fits both `v •` and `• v`.  The `handle`
  case (`proj_handle_frame_typedEC`) reads the hole indices off the projected handler's
  own annotations via `Network.lem_inv_handle`.
- `proj_ansCtx_pair_typed` (Lemma B): if `p ∈ 𝒜.pn`, `𝒜` projects to a
  `DegenerateFrame` typed with the hole at the outer indices.
- `prophecyStar_unshiftBot` (Lemma C): the pinned-index `RedStarAt.unshiftBot`, for
  dropped `let` layers.
- `evalCtxToContext`, `proj_evalCtx_modularity` (Lemma D): `lem_proj_modularity`
  through a Choreo `EvalCtx`.

A single "global" `DegenerateCtx` for the whole `EvalCtx` is the wrong shape: dropped
and kept `letA` layers interleave, so the hole's projection would be an interleaved
shift of the context's hole.

### Projection.lean

`projection_normal_step` / `projection_normal` — the bridge from `ChoreoNormRed` to
`ProphecyProcRedStar` on projections.  **Fully proved.**  `projection_normal_ctx` lifts
`projection_normal_step` through an evaluation context by induction on it (frames via
Lemma A, kept answering contexts via Lemma B, dropped ones via Lemma C) when `p` occurs
in the redex; otherwise the two projections coincide (Lemma D).

`projection_normal_ctx` is now the `.norm` instance of **`proj_ctx_lift_star`**, the same
induction for any label: the redex-level chain is a hypothesis (`hBase`, at the hole's
pinned indices), and `Choreo.StepOK` (the steppability the label needs, in
`Choreo/Semantics.lean`) is what lets `thm_preservation` type the after-step term.

### ProjCompleteness.lean

`thm:projection-completeness` — **fully proved, no `sorry`s**.

- **`projection_completeness_red`**: a step by `ChoreoRed … m lbl m'` with `lbl ≠ .norm`
  at the hole of a `StepOK` context gives `⟦M₁⟧ →lbl 𝒩' ⇝* ⟦M₂⟧` (`NetStep` then
  `NetProphecyStar` at `Θ \ {r}` per process — `NetProphecyStar` takes a per-process `Θn`).
  For `.parts` one real step, at the process `ChoreoStep.tau` picks.
- **`projection_completeness`**: over any `ChoreoStep`; a `tau_norm` step gives
  `⟦M₁⟧ ⇝* ⟦M₂⟧` instead (via `projection_normal`).
- Context level: `proj_ctx_lift_step` lifts a real step through a context the acting
  process is steppable in (frames via Lemma A; every answering context is dropped, and a
  dropped `let` is undone by substituting `⊥` into the step, `Network.ProcStep_subst`);
  `proj_proc_passive` is `proj_ctx_lift_star` or modularity.
- Redex level: `proj_letVal_redex`, `proj_ite_redex` (observers `prune` the merge),
  `proj_def_redex` (`proj_substPNames` + closedness), `proj_return_redex`,
  `proj_handle_redex`, dispatched by `proj_parts_redex`; `proj_com_redex`,
  `proj_sel_redex`.  Stated with `RedStarAt` except `handle`, which is pinned:
  substituting the continuation into a chain needs the binder's type.
- `outScope_handler_chain`: an out-of-scope handler projection `μk. (⟦eff⟧ ⊔ ⟦ret⟧)`
  `muUnfold`s and `prune`s to either clause (branch `handler-muoffer`; the unrolled `k` is
  `⟦cont⟧_r`), or `muBot`s to `⊥`.  No unique decomposition needed:
  the handled body is typed at `Θ = params`, so its projection outside is `⊥`.
- **`proj_handle_cont_in`** — the gap: the network continuation is
  `K = λτ. handle (shift ℰ)[#0] (shift h)`, but if `r ∉ pn(T')` (resumed type) the
  choreography's continuation projects with the variable collapsed to `⊥` and the
  frames around it collapsed.  `botVar` rewrites `#0`, `lem_proj_evalCtx`'s silent-steps
  clause collapses the frames; then `sub_prophecy_star` substitutes the chain.  The
  shifted context's projection is the shifted projection by `EvalCtx.fill_raise_inj`.
- Helpers: `Network.lem_pHandle_typed` (factored out of `procRed_preservation`: the
  (p-handle) continuation typed at `contVarTy`), `ProjHandlerInScope.inv`,
  `Choreo.Steppable.shift`, `prophecy_of_rootRed_under`, `RedStarAt.lam_of`,
  `Projection.lookup_some`/`lookup_none_iff`/`exists_lookup`/`exists`.

## Steps.lean

Namespace `Choreff`. Top-level results connecting all three components. Fully proved,
no `sorry`s — but this is *infrastructure* toward projection completeness/soundness, not
those theorems themselves (see `../CLAUDE.md`'s Proof Status table; those two are not yet
started).

**Auxiliary definitions**:
- `pnLbl : CLabel → Finset PName`
- `normalForm`, `commuteNormalForm`, `maximalCtx`, `commuteNF` — normal-form predicates
- `redexAt F D Γ p M` — `M` contains a redex that process `p` must participate in

**§5.1 structural lemmas — normal-form existence**:
- `lem_existenceCommuteNF` — every choreography can be rewritten to `commuteNF` (no commute-redex left anywhere) using only commute steps
- `lem_existenceNormalForm` — every choreography reduces to `normalForm` via commute and `.norm` (app-beta) steps

**Progress-like lemmas** (case-complete "what can `M` do next" analysis, feeding the
future simulation argument):
- `lem_chorNextStepEff` — for a typed choreography `M` with `p ∈ pn(M)`, exactly one of four cases holds: a `p`-redex exists under a steppable context, `M` is a value stack (answering contexts around a value), `M` is stuck on an unhandled `raise`, or `M` is stuck at a free variable
- `lem_chorNextStep` — closed/effect-free specialization (just the first two cases)

**§5.2 Lemma 9 — redex maps to redex**:
- `lem_proj_redex_to_redex` — if `Δ` is a redex at participant `r`, its projection `Pδ` can itself take a `Network.ProcRed` step (the core simulation-step lemma)

**Uniqueness of normal-form decomposition**:
- `lem_normalForm_unique_decomp` — in a `normalForm` choreography, the context/redex decomposition exposing a redex shared by two participants is unique

**Not yet present**: the actual `projection_completeness`/`projection_soundness` theorems,
and anything consuming `Prophecy.lean`'s `ProphecyRed`/`ProphecyProcRed`/`ProphecyStep`
relations (defined but currently unused) — this is the natural next work.

## Bisim/Global.lean (branch `global-tight`)

One spine-tight official term instead of per-process views; write-up `../GLOBAL_TIGHT.md`.
`ProjChoreo.agree` (projection reads the context only via names), `SpineTight`,
`spineRetight(All)`, `TypedC.narrowCtx`, `projection_completeness_spine`,
`proj_spineRetight_other` (narrow steps at `r ≠ q`, pinned indices), `proj_spineRetight_self`
(collapses at `q`), `GOfficial`/`GRel`, **`global_simulation`** (completeness half, handlers
included), `GRel.init`.
`GlobalSound.lean`/`GlobalBisim.lean`: the soundness half and the packaged bisimulation
(`gbisim_complete/_sound/_normalize/_init`), handler-free.
`GlobalRet.lean`: `retEarly` has no `T_ret` side condition; the successor is the *tight*
`let x : eraseAll_A T_ret` (`proj_retEarly_redex_tight`, `projection_completeness_retEarly`),
and **`global_simulation_tight`** is completeness with no `StepRetTight` premise.
`GlobalAhead.lean` / `GlobalAheadSound.lean` (stage 7, fix 2b): `GRelA` lets the network run
ahead of the projection by silent steps (`P ⇝* X`, `⟦M⟧_r →τ* X`); `push_ahead(_n)`,
`net_ahead_complete`, **`global_simulation_ahead`** (handlers included); `ga_catch_up`,
**`ga_sound`** (handler-free; τ absorbed, visible steps after the choreography catches up).

Branch `handler-muoffer` (`../GLOBAL_TIGHT.md` stage 9), plain `GRel` with handlers:
`HandlerGSound.lean` (`admin_silent_absurd`, `g_redex_label_h`, `tight_successor_at`,
**`g_soundness_rel_h`**), `HandlerGBisim.lean` (`GBisimH`, `OStepH`, `gbisimH_complete/
_normalize/_sound/_init`), `RecvTrack.lean` (`recv_track`: a pending receive persists along
`⇝*`), `HandlerGTyped.lean` (**`gbisimH_step_typed`**: the typed-result premise),
`HandlerGDF.lean` (`GRelH`, **`gbisimH_weak_complete` / `gbisimH_weak_sound`**,
`tight_successor_nf`, **`deadlock_freedom_h`**).  `HandlerSound.lean` is not built there.
`HandlerErase.lean` / `HandlerTight.lean` / `HandlerSound.lean` (branch `handler-tight`,
`../GLOBAL_TIGHT.md` stage 8): handler `tk` re-tightening on the spine (`eraseH`,
`handle_erase_typed`, `proj_handle_eraseH` via `retype`), and **soundness with handlers**:
`redex_label` with `AdminAt`, `admin_run`, `tight_successor_at`, `ga_catch_up_h`,
`ga_normalize_h`, **`ga_sound_h`**, `gabisim_complete_h`, `gabisim_init_h`.

## Deriv/ (experiment, branch `derivation-epp`)

Self-contained fragment (no handlers) testing "drop the `let` annotation, define EPP
by recursion on typing derivations".  Verdict and theorem list: `../DERIVATION_EPP.md`.

- `Syntax`/`Typing`/`Semantics`: `Tm` with unannotated `letIn`; `Der … : Type`
  (derivations as data), `Der.part`; annotation-free `Steppable` via footprints.
- `Projection`: `Der.proj` (a function; `merge` is the only partiality), `Der.proj_bot`.
- `Annots`: `OkP O` (all type annotations satisfy `O`) is preserved by every real
  step and prophecy step when `O ⊥` (`OkP_evolve`) — annotations are never invented.
- `Obstruction`: `forced`, `obs_needs_x`, **`no_move`** (a single derivation cannot
  follow a shrinking `let`), `per_process` (per-process derivations can = ghosting).
- `SlackResolved`: `SlackSoundness`'s first counterexample under the new semantics.
- `ProjT` (branch `derivation-combos`): `Der.projT`, `let` in iff `p ∈ pn(t₁) ∪ part(M₁)`;
  `Der.projT_eq_proj` on `let`-free terms.
- `Combos`: that reading fails with one derivation under both semantics — `no_follow`
  (S-M, completeness), `stm_unsound` (S-TM, soundness), `halves` (non-vacuity);
  `ghost_single` (with ghosting one derivation suffices).  See `../DERIVATION_COMBOS.md`.
- `Narrow`: a candidate prophecy rule `(λx:τ.P) Q ⇝ (λx:τ'.P) Q` (τ' ≤ τ, `Q : τ'`):
  network `narrowing` lemma, `NarrowRed.preservation`, `lam_retype_step` (root
  strip / Lemma R), `narrow_dissolves`; `expansion_breaks_strip` (⊥-expansion fails).
- `EraseProj`: copies `derivation-bisim`'s `eraseP`; `projTy_eraseP` — re-tightening at `q`
  changes `⟦T⟧_r` only via effects mentioning both `q` and `r`; `shared_changes` (sharp).

Proof idiom used throughout: invert a `Der` of a fixed term with
`generalize hm : <term> = m at d; induction d with | <ctor> => cases hm; … | sub … ih => …
| _ => cases hm` (also `generalize` a concrete `Γ`).  After rewriting a sub-projection
to `some _`, `dsimp only [bind, Option.bind] at h` exposes the `if`.

## DF/ (deadlock freedom, branch `derivation-epp`)

`deadlock_freedom` for the full language, from projection completeness and network
confluence — no soundness.  Write-up: `../DF_EXPERIMENTS.md` (Attempt 1).

- `Determinism`: `SameAct`, `root_det`, `ProcStep.det` (needs `OfferNodup`, `WFEffSigs`,
  `WFProcDefs`).
- `Nodup`: `NdP`/`NdV`/`NdH`/`NdB` (deep distinct offer labels), preservation
  (`NdP_procStep`), `ProjChoreo.nd`, `MergeProc.nd`, `NdP.offerNodup`.
- `Diamond`: `Local`, `Shape`, `applyMoves`, `NetStep.toMoves`/`Shape.toNetStep`,
  `applyMoves_comm`, `shared_eq`, **`net_diamond`**.
- `RandomDescent`: `NSteps`, **`random_descent`** (abstract rewriting).
- `DeadlockFreedom`: `NStep`, `AllVal`, `NetNd`, `to_values_net`, `silent_to_value`,
  `NetProphecyStar.refl/trans`, `normRed_typed/proj`, **`deadlock_freedom`**.

Gotcha: in `Diamond`, `hL _ (by simp)` for a list-of-moves hypothesis leaves the tuple
unresolved — pass the tuple explicitly and ascribe the `Local …` type.
