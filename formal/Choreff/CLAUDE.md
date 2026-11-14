# Choreff module guide

Directory by directory: what each file holds and the design decisions behind it.  For the
overview, the main results and the conventions see `../CLAUDE.md`.  Every file also opens
with a `/-! -/` module docstring.

Dependencies run `Common → Choreo, Network → Projection → Prophecy → Projection/Completeness
→ Bisim`; imports are minimal (computed from use), so a file imports only what it needs.

---

## Common.lean

Primitive sorts: `PName`, `BrLabel`, `ProcName`, `EffName`, `BaseTy` (all `String`),
`Const` (`bool b` / `unit`), `Effect = { name : EffName; params : List PName }`, and effect
rows `EffSet := Finset Effect` with a few short lemma names in namespace `EffSet`
(`mem_insert`, `insert_subset_iff`, …; `Finset` lemmas apply directly).  The handled body's
row in [THandle]/[NTHandle] is `insert h.eff ē`, [NTRaise]'s is `insert eff ē`, a value's is
`∅`.  `pnEffSet ē = ē.biUnion pnEff` (both languages), `projEffSet` is a
`Finset.filterMap` (by `projEffect_injective`), `substPNamesEffSet` a `Finset.image`.
The only file that imports Mathlib.

---

## Choreo/ — choreographies (namespace `Choreff.Choreo`)

**Syntax.lean.**  Types `Ty`: `arrow T ps ē T'` (participants `ps : Finset PName`, latent row `ē`),
`baseat α p`.  Terms (mutual) `Val` (`var`, `lam`, `com p q`, `const c p`), `Choreo` (`val`,
`app`, `letIn`, `ite p`, `select p q l`, `handle`, `raise eff V` — the argument is a
*value* —, `call f ps`) and `CHandler.mk eff tx tk effBody tr retBody` (in `effBody`, index 0
is `k` and 1 is `x`; in `retBody`, 0 is `x`).  Environments `CProcDef`, `CEffSig`.  The term
type is `Choreo.Choreo`; the `dupNamespace` linter is silenced there.

**Subst.lean.**  `substChoreo`/`substVal` (de Bruijn), `shiftChoreo`/`shiftVal`,
`substPNamesChoreo` (simultaneous process-name renaming).

**Typing.lean.**  `TypedC F D Θ Γ M T ē`; `TySub Θ t₁ t₂`; `EffSet.Sub Θ ē₁ ē₂` (`ē₁ ⊆ ē₂`,
`pn(ē₂) ⊆ Θ`); `WFEffSigs`, `WFProcDefs`; process-name collectors `pnTy`, `pnVal`, `pnChoreo`,
`pnCHandler`, `pnEffSet`, `pnTyInner`.  **pn-tight typing** (`../docs/PN_TIGHT.md`) differs
from the paper in three rules, so that a value mentions exactly its type's processes:
`app` is algorithmic (`v : t →^{ps, ē₁} t' | ē`, `ē₁ ⊆ ē`, `m : t | ē`); `abs` requires
`ps ∪ pn(ē) ⊆ pn(t) ∪ pn(body)`; `handle` has a last premise `TkTight`:
`pn(tk) ⊆ params ∪ pn(effBody) ∪ pn(retBody)`, with `k` measured in `effBody` at the stub
`CHandler.contStub = T₂ →_params^∅ T` (the form the paper states; `TkTight.measured_at_tx`
converts it to `k` at `tx`, the form `HSlack` uses).  Arrow subtyping keeps `pnTy`.
`TypedC.handle` (and its mirror `TypedEC.hdl`) refers to the signature's parameters as
`sig.params` and states its scope premises as one conjunction `p̄ ⊆ pn(tk) ∧ pn(tk) ⊆ Θ`;
proofs that build it usually go through `TypedC.handle_qs` / `TypedEC.hdl_qs`, which take
the parameters as `qs` (with `sig.params = qs`) and the two scope premises separately.

**Semantics.lean.**  Left-to-right evaluation with commute rules.  `Frame` (`appL`, `appR`,
`ite`, `letL`, `handle`; no `raise` frame, since `raise` takes a value), answering contexts
`AnsCtx` (`letA`, `selA`), `EvalCtx` (layers, outermost first) with `fill`, `comp`,
`pn`, `boundVariables`, `boundHandlers`, `depth`.  `Steppable p Γ ctx` (blocked by an
`AnsCtx` whose `pn` contains `p`, as in the paper), `SteppableAll`, and `StepOKA` (which
contexts a redex with a given label may fire under).  `ChoreoRed` (labels `CLabel`: `.norm`,
`.parts ps`, `.com`, `.sel`), `ChoreoStep` (labels `EvalLabel`), and `ChoreoNormRed`
("zero or more `.norm` steps"), which has only `base` and `step` constructors, the latter
folding the evaluation context in as `ChoreoStep.tau_norm` does; `ChoreoNormRed.normRed`,
`.lift` and `.trans` are derived right below it.  `evalCtx_fill_pn`:
`pn(ctx) ⊆ pn(ctx[M]) ⊆ pn(ctx) ∪ pn(M)`.

**EvalCtxShift.lean.**  Shifting through evaluation contexts.

**Typing/** — structural facts about `TypedC`:

| File | Contents |
|---|---|
| `Subtyping` | `TySub.refl`, `TySub.trans`, `TySub.mono`; `EffSet.Sub.mono`; effect erasure on types (`eraseEffSet`, `eraseEffTy`) |
| `EvalCtxBasic` | `ChoreoCommuteRed` (commute-only reduction); `TypedEC`, typing a context as a map from its hole's type to the whole term's |
| `RenamePNames` | process-name renaming preserves typing: `TypedC.substPNames`, `TySub.substPNames` |
| `PNames` | `TypedC.pn_subset_pctx`; **pn-tight**: `TypedC.pnVal_eq_pnTy` (`pn(V) = pn(T)`) |
| `Weakening` | `TypedC.weaken`, `TypedC.weaken_general`, `TypedC.weaken_val`, `TypedC.mono_pctx`, `TypedC.narrow_pctx_val` |
| `Inversion` | `TypedC.inv_*` (`app`, `ite`, `letIn`, `sel`, `handle`, `lam`, `com`, `raise`, …): each chases `TypedC.sub` wrappers by induction on the derivation |
| `Substitution` | `TypedC.subst`, `TypedC.subst_general`; process names under substitution |
| `EvalCtx` | `TypedC.decompose_fill` (type the context and the hole of `ctx[M]`), `TypedEC.fill_typed` (recompose), `TypedEC.weaken` |
| `EffectErase` | removing a handled effect from a typing: `typeEffectErase`, `TypedC.effectErase_strong` |

**Progress.lean.**  Canonical forms, `TypedC.handle_continuation` (typing of the `handle`
rule's continuation and raised value), `TypedC.progress_eff` and `TypedC.progress`.

**Preservation.lean.**  `ChoreoRed.preservation` (one notion of reduction),
`ChoreoRed.preservation_fill` (at the hole of a context), `ChoreoStep.preservation`;
`HoleTyped`.

**PnTight.lean.**  Typed terms are spine-tight: `TypedC.spineTight`.  At an outside observer of
a typed handler some clause mentions the observer (`TypedC.handle_observer_clause`).

**NormalForm.lean.**  `pnLbl`, `NormalForm`, `CommuteNF`, `RedexAt F D Γ p M` (`M` contains a
redex `p` must take part in); `exists_commuteNF` (commute steps reach a commute normal form)
and `exists_normalForm`.

**NextStep.lean.**  `TypedC.next_step_eff`: for typed `M` with `p ∈ pn(M)`, a `p`-redex under a
steppable context, a value stack, a stuck `raise`, or a free variable;
`TypedC.next_step` is the closed, effect-free case.

**UniqueDecomp.lean.**  `NormalForm.unique_decomp`: in a normal form, the decomposition
exposing a redex shared by two participants is unique.

---

## Network/ — per-process networks (namespace `Choreff.Network`)

**Syntax.lean.**  Types `arrow τ ē τ'`, `base α`, `bot` (the projection of anything a process
has no part in).  Terms (mutual) `Val` (`var`, `lam`, `fix τ body` — index 0 the argument,
1 the function —, `send p`, `recv p`, `const c`, `bot`), `Proc` (`val`, `app`, `ite`,
`select p l`, `offer p branches`, `handle`, `raise eff P` — an arbitrary `Proc`, evaluated
under a `raise` frame —, `call f ps`, `mu τk P`: a recursive offer binding only `k`, `P` an offer,
see `MuBody`) and `Handler`.  `Network := PName → Proc` (total: `⊥` at a process that takes no part).

**Subst.lean** (`substProc`, `shiftProc`, `substPNamesProc`, …) and **Subst/**: `Shift`
(the shift/substitution commutation algebra) and `Comp` (`Frame.subst`, `substEvalCtx`, and
the **substitution lemma** `substProc_comp` with its `Val`/`Handler`/`Brs` companions:
`P[j := u][j+k := w] = P[j+k+1 := w][j := u[k := w]]`; `u` lives in the context *after* the
slot it fills, matching `TypedN.subst_general`, so on the right it is substituted at `k`).

**Typing.lean.**  `TypedN F D Θ Γ P τ ē`, `TySub` (with an explicit `trans` rule; `⊥` is
related only to itself: `TySub.bot_left`/`_right`), `WFEffSigs`, `WFProcDefs`.  `TypedN.appBot`
types `P₁ P₂ : ⊥` from `P₁ : ⊥`, `P₂ : ⊥`; under pn-tight typing a projected application whose
function is `⊥` always has argument and result `⊥`, so no arrow type has `⊥` as a value.
`TypedEC`, `Network.TypedContext`, `ParRed` and `ParRedInt` carry matching `…Bot` constructors.
`TypedN.handle` refers to the signature's parameters as `sig.params` and has no premise
`p̄ ⊆ Θ`: it follows from the body's typing (`TypedN.handle_params_subset`, needs
`WFEffSigs`/`WFProcDefs`).  The mirrors `TypedContext.handleEff`/`handleRet`, `ParRed.handle`
and `ParRedInt.handle` match it; `Network.TypedEC.handle` drops `qs` too but keeps `p̄ ⊆ Θ`,
since its hole (the handled body) carries no typing to derive it from.  Each has a
`…_qs` helper constructor taking the parameters as `qs` (with `sig.params = qs`).

**Semantics.lean.**  `EvalCtx := List Frame` (`appL`, `appR`, `ite`, `handle`, `raise`; no
answering contexts).  `ProcRed D P lbl P'` (labels `PLabel`: `.sendL`, `.recvL`, `.selectL`,
`.offerL`, `.silent`; `muOffer` unrolls a recursive offer),
`ProcStep` (under an `EvalCtx`), `NetStep` (labels `NLabel`: `.tau`, `.com`, `.sel`),
`NetStepSilentStar`.

**Shift.lean.**  A typed term is unchanged by shifting past its context (`TypedN.shift_eq`);
`ProcRed.shift`, `ProcStep.shift`.

**Typing/**: `Basic` (`TypedEC`, effect-free values, process names of types and rows),
`Inversion` (`TypedN.pn_subset_pctx`, the `TypedN.inv_*` lemmas; `TypedN.inv_app` returns
the arrow case *or* the `appBot` case, `TypedN.inv_app_val` is the arrow-only form),
`Weakening` (`TypedN.weaken_general`, `TypedN.weaken_val`, `TypedEC.weaken`),
`Substitution` (`TypedN.subst`, `TypedN.subst_general`, which keeps the effect set
*exactly*), `EvalCtx` (`TypedN.decompose_fill`, `TypedEC.fill_typed`, `TypedN.mono_pctx`),
`RenamePNames` (`TypedN.substPNames`).

**EvalCtx.lean.**  `TypedEC.weaken_general`, `TypedEC.subst`, `TypedEC.effSet` (a context
only adds effects at its `handle` frames), `TypedN.inv_choose`, and how an evaluation
context can decompose a `raise`.

**Determinism.lean.**  `ProcStep.det` (needs `OfferNodup`, `WFEffSigs`, `WFProcDefs`),
`SameAct`, `root_det`.

**Preservation.lean.**  `ProcRed.preservation` / `ProcStep.preservation` for `.silent`
steps only: preservation for `send`/`recv`/`select`/`offer` is a network-level question.
`TypedN.pHandle_continuation` (the (p-handle) continuation, typed), `μ`-unfolding typing
(`TypedN.inv_mu`, `mu_unfold_typed`, `muOffer_typed`).

---

## Projection/ — endpoint projection (namespace `Choreff`)

**Defs.lean.**  `MergeProc P₁ P₂ P` (merging observer branches: both `⊥`, or disjoint `offer`
branches concatenated), `projTy`, `projEffect` (renames an effect to `F_i` = `mangle F i`, injective by `mangle_inj`, `i` the
position of `p` in its parameters; `none` if `p` is not a parameter), `projEffSet`.
The projection relation (mutual) `ProjVal`, `ProjChoreo`, `ProjHandlerInScope`,
`ProjHandlerOutOfScope`, each constructor in an `_in` (`p` takes part) and a `_bot` (`p`
does not: `⊥`) form.  The relation is purely syntactic: no typing premises and no
well-formedness witnesses.  Lemmas that need well-formedness take `hWFF`/`hWFD` as explicit
hypotheses (first among the explicit arguments); `scripts/NeededWF.lean` checks that each one
is needed.  `IsProjProcDefs`, `Projection M N` (a whole network: `N p` is `p`'s projection
for every `p`).

| File | Contents |
|---|---|
| `Determinism` | `ProjChoreo.inj_eq` (+ `ProjVal`, handler, `MergeProc` variants) |
| `Shift` | `ProjChoreo.shift` (+ variants and `_nil` corollaries); `ProcSilentSteps` |
| `Bot` | `ProjChoreo.eq_bot_iff`, `ProjVal.eq_bot_iff` (§5.2 Lemma 2); `ProjChoreo.bot_of_not_mem` |
| `FreeVars` | a projection's free variables are the choreography's (`fv_proj_choreo_mem_pnTy`) |
| `Modularity` | `ProjChoreo.modularity` (§5.2 Lemma 4), with full contexts `Context` / `HdlContext` and `context_fill_pn` |
| `EvalCtx` | `proj_frame`: a Choreo frame projects to a network frame |
| `EvalCtxShift` | `proj_frame_shift`, `proj_frame_shift_bot`, `proj_evalCtx` |
| `Types` | `projTy` / `projEffSet` against subtyping and renaming; `MergeProc.typed` |
| `TypePreservation` | `proj_type_preservation` (§5.3), `proj_wfProcDefs`, `proj_wfEffSigs` |
| `Substitution` | `proj_choreo_subst_total` (`M[x := V]` still projects, keeping `offer` heads: `SameOffer`), `MergeProc.subst_lift` |
| `SubstEq` | **`proj_subst_eq`**: `⟦M[x := V]⟧_p = ⟦M⟧_p[x := ⟦V⟧_p]` (pn-tight: by `TypedC.pnVal_eq_pnTy`, substituting `V` changes no subterm's `pn`, so every `_in`/`_bot` decision and every merge is the same on both sides) |
| `Rename` | `proj_substPNames` |
| `Preservation` | projectability is preserved by every `ChoreoStep`: `proj_step_preserves` |
| `RedexToRedex` | `proj_redex_to_redex` (§5.2 Lemma 9) |

### Projection/Completeness/ and Completeness.lean — `thm:projection-completeness`

- **`RedStarAt`** (`RedStarAt.lean`): `X ⇝* Y` at whatever indices `X` is typed at, so it
  composes through congruence layers; `prophecy_sub_star`.
- **`Ctx.lean`** — one Choreo context layer at a time, at indices **pinned** to the
  projected Choreo typings (not quantified as in `RedStarAt`: `commute`'s side condition is
  relative to the ambient row, and network inversion of a `handle` frame gives no lower bound
  on the hole's row).  `proj_frame_pair_typed` (Lemma A: a frame projects to a typed network
  frame; `v v` fits both `v •` and `• v`, so it builds the frame itself;
  `proj_handle_frame_typedEC` reads the hole indices off the projected handler),
  `proj_ansCtx_pair_typed` (Lemma B: a kept answering context projects to a typed
  `Network.DegenerateFrame`), `prophecyStar_unshiftBot` (Lemma C: a dropped `let` layer),
  `evalCtxToContext` / `proj_evalCtx_modularity` (Lemma D).  A single `Network.Context` for the
  whole `EvalCtx` is the wrong shape: dropped and kept `letA` layers interleave.
- **`Normal.lean`** — `projection_normal_step` (a `.norm` step is matched by prophecy steps on
  the projections), `proj_ctx_lift_star` (lift a hole-level `⇝*` through a context, any
  label; `StepOKA` keeps the after-step term typed) and `projection_normal_ctx` /
  `projection_normal`.
- **`Lift.lean`** — `proj_ctx_lift_step` (a real step through a context the acting process is
  steppable in; a dropped `let` is undone by substituting `⊥` into the step), `proj_proc_passive`,
  `Projection.exists`, `prophecy_of_rootRed_under`, `RedStarAt.lam_of`.
- **`Redex.lean`, `Parts.lean`** — the redex level: `proj_letVal_redex`, `proj_ite_redex`
  (observers `prune` the merge), `proj_def_redex`, `proj_return_redex`, `proj_handle_redex`,
  `proj_retEarly_redex`, dispatched by `proj_parts_redex`; `proj_com_redex`, `proj_sel_redex`.
  Every substitution of a value into a projection is an equation (`proj_choreo_subst_redAt`,
  i.e. `proj_subst_eq`).  `outScope_handler_chain`: an out-of-scope handler projection
  `μk. (⟦eff⟧ ⊔ ⟦ret⟧)` unrolls and prunes to either clause.  The merge is never
  `⊥ ⊔ ⊥` (`ProjHandlerOutOfScope` requires `merged ≠ ⊥`; `MergeProc.observer_ne_bot`
  shows typed handlers satisfy it, by `TypedC.handle_observer_clause`).
  `proj_handle_cont_in` closes the gap between the network continuation
  `λτ. handle (shift ℰ)[#0] (shift h)` and the projected Choreo continuation when the
  participant is absent from the resumed type: `botVar` rewrites `#0`, then
  `sub_prophecy_star` substitutes the chain.
- **`Completeness.lean`** — `projection_completeness_red` (a non-`.norm` step gives
  `⟦M₁⟧ →lbl 𝒩' ⇝* ⟦M₂⟧`) and `projection_completeness` (any `ChoreoStep`; a `.norm` step gives
  `⟦M₁⟧ ⇝* ⟦M₂⟧`).
- **`CompletenessTyped.lean`** — `projection_completeness_typed`: the two tightness premises
  discharged by typing (`stepRetTight_of_typed`, `retEarly_absent_not_in_retTy`).

---

## Prophecy/ — the prophecy relation (namespace `Choreff.Prophecy`)

The network contexts the relation works under, and their algebra, are in namespace
`Choreff.Network` although they are defined here (`Defs.lean`, `Ctx.lean`).

**Defs.lean.**  `Network.DegenerateFrame` (`select p l`, `offer p l`, `lamapp τ Q`),
`Network.Context` / `Network.HdlContext` (mutual one-hole contexts; `offer` keeps
`before`/`after` lists so the hole may be at any branch), `Network.TypedContext` (a single,
non-mutual inductive, since `induction` does not support mutual inductives; the handler shapes
are its `handleEff`/`handleRet` cases).  **`ProphecyRed`** — `compute` (a silent `ProcRed`),
`prune` (keep a nonempty *sublist* of the branches, so distinct labels stay distinct),
`commute` (swap a `Frame` past a `Network.DegenerateFrame`), `bottom` (`⊥ P ⇝ ⊥`), `botVar` (a
variable bound at `⊥` becomes `⊥`; the only rule with a value on the left, see
`ProphecyRed.from_val`), `handleRet` (an inert handler is its return clause), `muUnfold`.
`ProphecyProcRed`, `ProphecyProcRedStar`.

**Why the relation is typed** (`ProphecyRed FSig D Θ Γ ē`; do not simplify this away).
`commute` may swap a handler for `F(p̄)` past `(λ x:t. •) Q` only if `Q` can be typed without
`F(p̄)`: `∃ ē', ē' ⊆ ē ∧ h.eff ∉ ē' ∧ TypedN FSig D Θ Γ Q t ē'`.
- A `pn`-based proxy is not stable under substitution at the network level (`pn` grows when
  a value replaces a variable; the Choreo fact `pn(V) ⊆ pn(τ)` is false for networks, whose
  types carry no locations).
- The condition must be **existential**: "every row of `Q` omits `h.eff`" is false for every
  typeable `Q`, since subsumption can always widen a row.
- It must be **relative to the ambient row** (`ē' ⊆ ē`), or preservation could not subsume
  the witness up.  It is stable under substitution because `TypedN.subst_general` keeps the
  row exactly.

**Ctx.lean.**  Context algebra (`comp`, `depth`, `tyCtx`, `subst`, `shift` with their `fill`
lemmas), `Network.TypedContext.comp` (its `sub` case needs `pn` hypotheses: get them from
`TypedN.pn_subset_pctx` on the redex), `Network.TypedContext.fill_typed`,
`ProphecyProcRed.under`/`.sub`, `ProphecyProcRedStar.single`/`.append`/`.under`/`.sub`.

**Preservation.lean.**  `prophecyRed_preservation`, `preservation_prophecy`.  The `commute`
case is direct: inversion puts the handled body at `insert h.eff ē`, and the side condition is
exactly what the target needs.

**Substitution.lean** (+ **Substitution/Step.lean**: `ClosedProc`, `ProcRed.subst`,
`prophecyRed_subst`, `typedDegCtx_subst`/`_weaken`, `prophecyRed_shift`).  `prophecy_sub`
(`lem:prophecy-sub`; *step or equal*, because substituting `⊥` into `x ⇝ ⊥` gives `⊥ = ⊥`)
and `sub_prophecy` (`lem:sub-prophecy`), which inducts on the **typing derivation** of `P`
(every congruence step needs a `Network.TypedContext` witness) and so depends on
`preservation_prophecy`.

### Par.lean and Par/ — Crary's standardization

`ParRed`, typed *parallel* prophecy reduction, and Crary's development (CMU-CS-09-137, after
Takahashi), which makes the completeness induction terminate (see the header of
`Par/Basic.lean` for the counterexample it avoids).  There is no parallel version of each
rule: one `step` constructor (a top-level `ProphecyRed`, then a parallel step) reuses them.
`ParRedInt` is the internal relation; unlike Crary's it keeps a root constructor, since the
root rules (`ProphecyRedNC`) fire at the root yet are never real steps.

| Crary | here | file |
|---|---|---|
| Lemma 1 (substitution) | `ParRed.subst` | `Par/Basic` |
| Lemmas 2, 3 (`⇓` congruence) | `StrongPar.appL` and friends | `Par/Internal` |
| — (Lemma R) | `ncStep_postpone` | `Par/Internal` |
| Lemma 6 | `ParRed.toStrong` | `Par/ToStrong` |
| Lemma 7 (postponement) | `ParRedInt.postpone` | `Par` |
| Corollary 8 | `postpone_int`, `postpone_star` | `Par` |
| Lemma 9 (bifurcation) | `ParStar.bifurcate` | `Par` |

Two lemmas have no Crary analogue, both because his internal relation cannot contract at the
root: **`ncStep_postpone`** (a root rule commutes with the evaluation steps after it; needs
typing *and* closedness, so Lemma 6 upward is stated at `Γ = []`) and
**`ParRedInt.raise_inv`** (raise inversion at `ParRed`, for the (p-handle) case of
postponement).  Also: `ParRed.toStar` (`⇛ ⊆ ⇝*`), `ParRed.shift`, `ParRed.refl`,
`ParRed.typed_left`/`_right`, `ParRedInt.isVal_iff`, the inversions into values
(`ParRed.val_target_lam`/`_fix`/`_bot`/`_const`, resting on `ProphecyRed.from_val`),
`ParRed.effSet_nil_of_isVal`, and the step decompositions (`ProcStep.app_decomp`, …).

### Completeness.lean and Completeness/ — `thm:prophecy-completeness`

`Prophecy.completeness`: if `𝒩 ⇝* 𝒩₁` pointwise (`NetProphecyStar`, at a fixed per-process type
assignment `T`) and `𝒩₁ →μ Ñ` with `Ñ` typed at `T`, then `𝒩 →τ* 𝒩₂ →μ 𝒩'` with `𝒩' ⇝* Ñ`.
`proc_completeness` is the single-process version over a whole chain: convert to `ParStar`
(`ParStar.ofProphecyStar`), bifurcate, then push the internal part past the real step
(`ParIntStar.push`); each postponement leaves one parallel step *after* the real step, so the
induction terminates.

- **Typing after `recv`** (`Completeness/Retype.lean`).  `recv p : ⊥ → τ` types at any `τ`, so
  the typing premise on `Ñ` is necessary; downstream, `NetProphecyStar.typed_of_target`
  discharges it.  Machinery: `recv_retype`, `step_result_typed`, `val_arrow_domain_swap` /
  `ParRed.val_domain_swap`, `ParRedInt.recv_redex_source`.
- **Labelled steps** (`Completeness/Postpone.lean`): `ParRedInt.postpone_label`,
  `ncStep_postpone_label`.
- `NetProphecyStar` is pointwise at a fixed `T`, because per-step existential types would not
  fix the indices a chain is bifurcated at.  `EvalCtx.leaf_unique` rules out a process
  communicating with itself.

### Soundness.lean and Soundness/ — `thm:prophecy-soundness`

No standardization needed: pushing one prophecy step past one real step leaves at most one real
step, and the `⇝*` residue lands on the *result* side.  So the chain is consumed one step at
a time (a strip-lemma induction).

- **`ParRed.strip`** (`lem:soundness-step`, generalized to `⇛`): from `P ⇛ P₂` and `P →μ P₁`,
  `StripConcl`: `μ = τ ∧ P₁ ⇝* P₂`, or `P₂ →μ P₃ ∧ P₁ ⇝* P₃`, or `OfferFail` (the prophecy side
  pruned the fired label).  Root rules via `root_strip` (`Soundness/RootStrip.lean`); the
  (p-handle) case via `ParRed.raise_fwd` (`Soundness/RaiseFwd.lean`, the forward mirror of
  `ParRedInt.raise_inv`).  `proc_soundness` iterates it; `Prophecy.soundness` is the network
  version, pointwise at `T`.
- **Three premises**, each a repair of the appendix: the real step's result is typed at `T`
  (else `(λz:Bool. M)(recv ⊥)` receiving `()` is a counterexample); offers in evaluation
  position have distinct labels (`OfferNodup`; pruning keeps a sublist, so this persists);
  and the network is `SelectCoherent` (if `p` can select `l` towards `q` and `q` offers from
  `p`, the offer has `l`), which refutes the `OfferFail` outcome.
- Supporting: `ParRed.offer_track` (`Soundness/OfferTrack.lean`), `ParRed.val_source_*`,
  `ParRed.val_domain_swap_src`, `ParRed.recv_redex_target`, `ProcStep.root_silent_det`,
  `ProcStep.raise_stuck`, `star_app`/`_ite`/`_raise`/`_handle`.

---

## Bisim/ — weak bisimulation and deadlock freedom

Namespace `Choreff`, except `OfferNe`, `Nodup` and `NetRun` (`Choreff.Bisim`).

Write-up: `../docs/history/GLOBAL_TIGHT.md`, stages 9–10.  The choreography side is the typed
term itself (`GOfficial`), the relation is plain `GRel` (`𝒩 ⇝* ⟦M⟧` pointwise), and successors
are the choreography's own `M'`.

| File | Contents |
|---|---|
| `Decomp` | shared decompositions (`decomp_shared`), `redex_label` (with `AdminAt`), `proj_offer_partner`, `sel_positions_agree`, `proj_succ_exists` |
| `Relation` | `GOfficial`, `GRel` (`.init`, `.ofProjection`, `.toStar`, `.projection`, `.norm`); **`global_simulation`** (the completeness half), `g_active`, `g_passive`, `gfinish` |
| `Soundness` | `admin_silent_absurd`, `g_redex_label`, `successor_at`, **`projection_soundness`** (`thm:projection-soundness`, at a normal form) with its cases `_com`/`_sel`/`_tau`, `g_selectCoherent`, **`g_soundness_rel`** (any related network, through `Prophecy.soundness`) |
| `Bisimulation` | `GBisim`, `ChoreoTauStar`, `gbisim_complete`, `gbisim_normalize`, `gbisim_sound`, `gbisim_init` |
| `Typed` | **`gbisim_step_typed`** (the typed-result premise of `Prophecy.soundness`) |
| `DeadlockFreedom` | `GRelNd` (the relation plus distinct offer labels), `successor_nf`, **`weak_bisim_complete`**, **`weak_bisim_sound`**, `grelNd_step`, **`deadlock_freedom`** |
| `RecvTrack` | `recv_track`: a pending receive persists along `⇝*` |
| `OfferNe`, `Nodup` | every `offer` in a projection is non-empty (`NeP`, needed by `SelectCoherent`); deep distinct offer labels (`NdP`/`NdV`/`NdH`/`NdB`, preserved by steps: `NdP.procStep`; `ProjChoreo.nd`, `MergeProc.nd`, `NdP.offerNodup`) |
| `NetRun` | `NStep`, `AllVal`, `NetNd`, `silent_to_value`, `Projection.typed` |
| `Measure` | `norm_step_measure` |
| `ProphecyProj` | **`Prophecy.completeness_proj`**, **`Prophecy.soundness_proj`**: the prophecy theorem for `𝒩 ⇝* ⟦M⟧`, premises discharged by `gbisim_step_typed` and `g_selectCoherent` |

Deadlock freedom needs no confluence: soundness along the run, normalization, progress, and
completeness at a normal form.  `ProcStep.det` replays a typed receive.

---

## Counterexamples/

- **`PnTight`** (namespace `Counterexamples.PnTight`): the motivating example of pn-tight
  typing (`app_example`), and the earlier slack witnesses are untypable
  (`SlackSoundness.untypable`, `EraseSlack.untypable`, `no_widened_typing`, `no_ps_slack`).
