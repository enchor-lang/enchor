# EnChor module guide

Directory by directory: what each file holds and the design decisions behind it.  For the
overview, the main results and the conventions see `../CLAUDE.md`.  Every file also opens
with a `/-! -/` module docstring.

Dependencies run `Common → Choreo, Network → Projection → Prophecy → Projection/Completeness
→ Bisim`, except that the paper's prophecy theorems (`Prophecy/Completeness.lean`,
`Prophecy/Soundness.lean`) need the projection lemmas and so sit between `Bisim/Typed` and
`Bisim/Bisimulation`; imports are minimal (computed from use), so a file imports only what it needs.

---

## Common.lean

Primitive sorts: `PName`, `BrLabel`, `ProcName`, `EffName` (all `String`); constants are
Lean's `Bool` (the draft's `true`/`false`).  `Observable` (`tau`, `com p q`, `select p q l`):
what an outside observer sees of a step, shared by both languages.
`Effect = { name : EffName; params : List PName }`, and effect
rows `EffSet := Finset Effect` with a few short lemma names in namespace `EffSet`
(`mem_insert`, `insert_subset_iff`, …; `Finset` lemmas apply directly).  The handled body's
row in [THandle]/[NTHandle] is `insert h.eff ē`, [NTRaise]'s is `insert eff ē`, a value's is
`∅`.  `pnEffSet ē = ē.biUnion pnEff` (both languages), `projEffSet` is a
`Finset.filterMap` (by `projEffect_injective`), `substPNamesEffSet` a `Finset.image`.
The only file that imports Mathlib.

---

## Choreo/ — choreographies (namespace `EnChor.Choreo`)

**Syntax.lean.**  Types `Ty`: `arrow T ps ē T'` (participants `ps : Finset PName`, latent row `ē`),
`boolAt p` (`Bool@p`).  Terms (mutual) `Val` (`var`, `lam`, `com p q`, `const b p`), `CExp` (`val`,
`app`, `letIn`, `ite p`, `select p q l`, `handle`, `raise eff V` — the argument is a
*value* —, `call f ps`) and `CHandler.mk eff tx tk effBody tr retBody` (in `effBody`, index 0
is `k` and 1 is `x`; in `retBody`, 0 is `x`).  Environments `CProcDef`, `CEffSig`.
Expressions are `CExp` here and `Network.Exp` on the network side (the draft calls both
"expressions"); the choreography side carries the `C` prefix.

**Subst.lean.**  `substCExp`/`substVal` (de Bruijn), `shiftCExp`/`shiftVal`,
`substPNamesCExp` (simultaneous process-name renaming).

**Typing.lean.**  `TypedC 𝔽 𝔻 Θ Γ M τ ē`; `TySub Θ t₁ t₂`; `EffSet.Sub Θ ē₁ ē₂` (`ē₁ ⊆ ē₂`,
`pn(ē₂) ⊆ Θ`); `WFEffSigs`, `WFProcDefs`; process-name collectors `pnTy`, `pnVal`, `pnCExp`,
`pnCHandler`, `pnEffSet`, `pnTyInner`.  **Tight typing** (`../docs/PN_TIGHT.md`) differs
from the paper in three rules, so that a value mentions exactly its type's processes:
`app` is algorithmic (`v : t →^{ps, ē₁} t' | ē`, `ē₁ ⊆ ē`, `m : t | ē`); `abs` requires
`ps ∪ pn(ē) ⊆ pn(t) ∪ pn(body)`; `handle` has a last premise `TkTight`:
`pn(tk) ⊆ params ∪ pn(effBody) ∪ pn(retBody)`, with `k` measured in `effBody` at the stub
`CHandler.contStub = T₂ →_params^∅ T` (the form the paper states; `TkTight.measured_at_tx`
converts it to `k` at `tx`, the form `HandlerAbsent` uses).  Arrow subtyping keeps `pnTy`.
`TypedC.handle` (and its mirror `TypedEC.hdl`) refers to the signature's parameters as
`sig.params` and states its scope premises as one conjunction `p̄ ⊆ pn(tk) ∧ pn(tk) ⊆ Θ`;
proofs that build it usually go through `TypedC.handle_qs` / `TypedEC.hdl_qs`, which take
the parameters as `qs` (with `sig.params = qs`) and the two scope premises separately.

**Semantics.lean.**  Left-to-right evaluation with commute rules.  `Frame` (`appR`,
`ite`, `letL`, `handle`; no `raise` frame, since `raise` takes a value), answering contexts
`AnsCtx` (`letA`, `selA`), `EvalCtx` (layers, outermost first) with `fill`, `comp`,
`pn`, `boundVariables`, `boundHandlers`, `depth`.  `Steppable p Γ ℰ` (blocked by an
`AnsCtx` whose `pn` contains `p`, as in the paper), `SteppableAll`, and `ActionSteppable` (which
contexts a redex with a given label may fire under).  `ChoreoRed` (actions `CAction`: `.ε`,
`.parts ps`, `.com`, `.select`; `CAction.toObservable`), `ChoreoStep` (observables
`Observable`), `ChoreoNormStep` (one normalizing step: an `.ε` notion of reduction under
an evaluation context, as in `ChoreoStep.tau_norm`) and `ChoreoNormStar`, its
`ReflTransGen`, with `ChoreoNormStar.normRed` and `.lift`.  `evalCtx_fill_pn`:
`pn(ℰ) ⊆ pn(ℰ[M]) ⊆ pn(ℰ) ∪ pn(M)`.

**EvalCtxShift.lean.**  Shifting through a frame or an evaluation context
(`shiftCExp_frame_fill`, `shiftCExp_evalCtx_fill`, `shiftEvalCtx_boundVariables`).

**Typing/** — structural facts about `TypedC`:

| File | Contents |
|---|---|
| `Subtyping` | `TySub.refl`, `TySub.trans`, `TySub.mono`; `EffSet.Sub.mono`; effect erasure on types (`eraseEffSet`, `eraseEffTy`) |
| `EvalCtxBasic` | `ChoreoCommuteStep`/`ChoreoCommuteStar` (commute-only reduction); `TypedEC`, typing a context as a map from its hole's type to the whole term's |
| `RenamePNames` | process-name renaming preserves typing: `TypedC.substPNames`, `TySub.substPNames` |
| `PNames` | `TypedC.pn_subset_pctx`; **tightness**: `TypedC.pnVal_eq_pnTy` (`pn(V) = pn(T)`) |
| `Weakening` | `TypedC.weaken`, `TypedC.weaken_general`, `TypedC.weaken_val`, `TypedC.mono_pctx`, `TypedC.narrow_pctx_val` |
| `Inversion` | `TypedC.inv_*` (`app`, `ite`, `letIn`, `sel`, `handle`, `lam`, `com`, `raise`, …): each chases `TypedC.sub` wrappers by induction on the derivation |
| `Substitution` | `TypedC.subst`, `TypedC.subst_general`; process names under substitution |
| `EvalCtx` | `TypedC.decompose_fill` (type the context and the hole of `ℰ[M]`), `TypedEC.fill_typed` (recompose), `TypedEC.weaken` |
| `EffectErase` | removing a handled effect from a typing: `typeEffectErase`, `TypedC.effectErase_strong` |

**Progress.lean.**  Canonical forms, `TypedC.handle_continuation` (typing of the `handle`
rule's continuation and raised value), `TypedC.progress_eff` and `TypedC.progress`.

**Preservation.lean.**  `ChoreoRed.preservation` (one notion of reduction),
`ChoreoRed.preservation_fill` (at the hole of a context), `ChoreoStep.preservation`;
`HoleTyped`.

**Tightness.lean.**  Typed terms are spine-tight: `TypedC.spineTight`.  At an outside observer of
a typed handler some clause mentions the observer (`TypedC.handle_observer_clause`).

**NormalForm.lean.**  `pnLbl`, `NormalForm`, `CommuteNF`, `RedexAt 𝔽 𝔻 Γ p M` (`M` contains a
redex `p` must take part in); `exists_commuteNF` (commute steps reach a commute normal form)
and `exists_normalForm`.

**NextStep.lean.**  `TypedC.next_step_eff`: for typed `M` with `p ∈ pn(M)`, a `p`-redex under a
steppable context, a value stack, a stuck `raise`, or a free variable;
`TypedC.next_step` is the closed, effect-free case.

**UniqueDecomp.lean.**  `NormalForm.unique_decomp`: in a normal form, the decomposition
exposing a redex shared by two participants is unique.

---

## Network/ — per-process networks (namespace `EnChor.Network`)

**Syntax.lean.**  Types `arrow τ ē τ'`, `bool`, `bot` (the projection of anything a process
has no part in).  Terms (mutual) `Val` (`var`, `lam`, `send p`, `recv p`, `const b`, `bot`),
`Exp` (`val`, `app`, `ite`, `select p l`, `offer p branches`, `handle`, `raise eff P` — an
arbitrary `Exp`, evaluated under a `raise` frame —, `call f ps`, `fix τk p branches`: the
draft's `fix k:τk. &_p{…}`, a recursive offer binding only `k`, syntactically an offer) and
`Handler`.  `Network := PName → Exp` (total: `⊥` at a process that takes no part).

**Subst.lean** (`substExp`, `shiftExp`, `substPNamesExp`, …) and **Subst/**: `Shift`
(the shift/substitution commutation algebra) and `Comp` (`Frame.subst`, `substEvalCtx`, and
the **substitution lemma** `substExp_comp` with its `Val`/`Handler`/`Brs` companions:
`P[j := u][j+k := w] = P[j+k+1 := w][j := u[k := w]]`; `u` lives in the context *after* the
slot it fills, matching `TypedN.subst_general`, so on the right it is substituted at `k`).

**Typing.lean.**  `TypedN 𝔽 𝔻 Θ Γ P τ ē`, `TySub` (with an explicit `trans` rule; `⊥` is
related only to itself: `TySub.bot_left`/`_right`), `WFEffSigs`, `WFProcDefs`.  `TypedN.appBot`
types `P₁ P₂ : ⊥` from `P₁ : ⊥`, `P₂ : ⊥`; under tight typing a projected application whose
function is `⊥` always has argument and result `⊥`, so no arrow type has `⊥` as a value.
`TypedEC`, `Network.TypedContext`, `ParRed` and `ParRedInt` carry matching `…Bot` constructors.
`TypedN.handle` refers to the signature's parameters as `sig.params` and has no premise
`p̄ ⊆ Θ`: it follows from the body's typing (`TypedN.handle_params_subset`, needs
`WFEffSigs`/`WFProcDefs`).  The mirrors `TypedContext.handleEff`/`handleRet`, `ParRed.handle`
and `ParRedInt.handle` match it; `Network.TypedEC.handle` drops `qs` too but keeps `p̄ ⊆ Θ`,
since its hole (the handled body) carries no typing to derive it from.  Each has a
`…_qs` helper constructor taking the parameters as `qs` (with `sig.params = qs`).

**Semantics.lean.**  `EvalCtx := List Frame` (`appL`, `appR`, `ite`, `handle`, `raise`; no
answering contexts).  `ProcRed D P a P'` (actions `Action`: `.send`, `.recv`, `.select`,
`.offer`, `.ε`; `fixOffer` unrolls a recursive offer together with its offer),
`ProcStep` (under an `EvalCtx`), `NetStep` (observables `Observable`: `.tau`, `.com`,
`.select`); `ProcEpsStar` (zero or more `ε` process steps) and `NetTauStar` (zero or more
τ network steps), both `ReflTransGen`.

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

**Preservation.lean.**  `ProcRed.preservation` / `ProcStep.preservation` for `.ε`
steps only: preservation for `send`/`recv`/`select`/`offer` is a network-level question.
`TypedN.pHandle_continuation` (the (p-handle) continuation, typed), `fix`-unfolding typing
(`TypedN.inv_fix`, `fix_unfold_typed`, `fixOffer_typed`).

---

## Projection/ — endpoint projection (namespace `EnChor`)

**Defs.lean.**  `MergeExp P₁ P₂ P` (merging observer branches: both `⊥`, or disjoint `offer`
branches concatenated), `projTy`, `projEffect` (renames an effect to `F_i` = `mangle F i`, injective by `mangle_inj`, `i` the
position of `p` in its parameters; `none` if `p` is not a parameter), `projEffSet`.
The projection relation (mutual) `ProjVal`, `ProjCExp`, `ProjHandlerInScope`,
`ProjHandlerOutOfScope`, each constructor in an `_in` (`p` takes part) and a `_bot` (`p`
does not: `⊥`) form.  The relation is purely syntactic: no typing premises and no
well-formedness witnesses.  Lemmas that need well-formedness take `hWFF`/`hWFD` as explicit
hypotheses (first among the explicit arguments); `scripts/NeededWF.lean` checks that each one
is needed.  `IsProjProcDefs`, `Projection M N` (a whole network: `N p` is `p`'s projection
for every `p`).

| File | Contents |
|---|---|
| `Determinism` | `ProjCExp.inj_eq` (+ `ProjVal`, handler, `MergeExp` variants) |
| `Shift` | `ProjCExp.shift` (+ variants and `_nil` corollaries) |
| `Bot` | `ProjCExp.eq_bot_iff`, `ProjVal.eq_bot_iff`; `ProjCExp.bot_of_not_mem` |
| `FreeVars` | a projection's free variables are the choreography's (`fv_proj_cexp_mem_pnTy`) |
| `Modularity` | `ProjCExp.modularity` (Theorem 3), with full contexts `Context` / `HdlContext` and `context_fill_pn` |
| `EvalCtx` | `proj_frame`: a Choreo frame projects to a network frame |
| `EvalCtxShift` | `proj_frame_shift`, `proj_frame_shift_bot`, `proj_evalCtx` |
| `Types` | `projTy` / `projEffSet` against subtyping and renaming; `MergeExp.typed` |
| `TypePreservation` | `proj_type_preservation` (Theorem 4), `proj_wfProcDefs` (Corollary 2), `proj_wfEffSigs` (Lemma 4) |
| `Substitution` | `proj_cexp_subst_total` (`M[x := V]` still projects, keeping `offer` heads: `SameOffer`), `MergeExp.subst_lift` |
| `SubstEq` | **`proj_subst_eq`**: `⟦M[x := V]⟧_p = ⟦M⟧_p[x := ⟦V⟧_p]` (by `TypedC.pnVal_eq_pnTy`, substituting `V` changes no subterm's `pn`, so every `_in`/`_bot` decision and every merge is the same on both sides) |
| `Rename` | `proj_substPNames` |
| `Preservation` | projectability is preserved by every `ChoreoStep`: `proj_step_preserves` |
| `RedexToRedex` | `proj_redex_to_redex` (a redex projects to a process that can step) |

### Projection/Completeness/ and Completeness.lean — Projection Theorem, completeness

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
- **`Normal.lean`** — `projection_normal_step` (a `.ε` step is matched by prophecy steps on
  the projections), `proj_ctx_lift_star` (lift a hole-level `⇝*` through a context, any
  label; `ActionSteppable` keeps the after-step term typed) and `projection_normal_ctx` /
  `projection_normal`.
- **`Lift.lean`** — `proj_ctx_lift_step` (a real step through a context the acting process is
  steppable in; a dropped `let` is undone by substituting `⊥` into the step), `proj_proc_passive`,
  `Projection.exists`, `prophecy_of_rootRed_under`, `RedStarAt.lam_of`.
- **`Redex.lean`, `Parts.lean`** — the redex level: `proj_letVal_redex`, `proj_ite_redex`
  (observers `prune` the merge), `proj_def_redex`, `proj_return_redex`, `proj_handle_redex`,
  `proj_retEarly_redex`, dispatched by `proj_parts_redex`; `proj_com_redex`, `proj_sel_redex`.
  Every substitution of a value into a projection is an equation (`proj_cexp_subst_redAt`,
  i.e. `proj_subst_eq`).  `outScope_handler_chain`: an out-of-scope handler projection
  `fix k. (⟦eff⟧ ⊔ ⟦ret⟧)` unrolls and prunes to either clause.  The merge is never
  `⊥ ⊔ ⊥` (`ProjHandlerOutOfScope` requires it to be an offer; `MergeExp.observer_ne_bot`
  shows typed handlers satisfy it, by `TypedC.handle_observer_clause`).
  `proj_handle_cont_in` closes the gap between the network continuation
  `λτ. handle (shift ℰ)[#0] (shift h)` and the projected Choreo continuation when the
  participant is absent from the resumed type: `botVar` rewrites `#0`, then
  `sub_prophecy_star` substitutes the chain.
- **`Completeness.lean`** — `projection_completeness_red` (a non-`.ε` step gives
  `⟦M₁⟧ →μ 𝒩' ⇝* ⟦M₂⟧`) and `projection_completeness` (any `ChoreoStep`; a `.ε` step gives
  `⟦M₁⟧ ⇝* ⟦M₂⟧`).
  The tightness premise `StepRetTight` is discharged by typing inside
  (`stepRetTight_of_typed`, by `retEarly_absent_not_in_retTy`).

---

## Prophecy/ — the prophecy relation (namespace `EnChor.Prophecy`)

The network contexts the relation works under, and their algebra, are in namespace
`EnChor.Network` although they are defined here (`Defs.lean`, `Ctx.lean`).

**Defs.lean.**  `Network.DegenerateFrame` (`select p l`, `offer p l`, `lamapp τ Q`),
`Network.Context` / `Network.HdlContext` (mutual one-hole contexts; `offer` keeps
`before`/`after` lists so the hole may be at any branch), `Network.TypedContext` (a single,
non-mutual inductive, since `induction` does not support mutual inductives; the handler shapes
are its `handleEff`/`handleRet` cases).  **`ProphecyRed`** — `compute` (a silent `ProcRed`),
`prune` (keep a nonempty *sublist* of the branches, so distinct labels stay distinct),
`commute` (swap a `Frame` past a `Network.DegenerateFrame`), `bottom` (`⊥ P ⇝ (λ_:⊥. ⊥) P`, the paper's Bottom2), `botVar` (a
variable bound at `⊥` becomes `⊥`; the only rule with a value on the left, see
`ProphecyRed.from_val`), `handleRet` (an inert handler is its return clause), `fixUnfold`.
`ProphecyProcRed`, `ProphecyProcRedStar`.

**Why the relation is typed** (`ProphecyRed 𝔽 𝔻 Θ Γ ē`; do not simplify this away).
`commute` may swap a handler for `F(p̄)` past `(λ x:t. •) Q` only if `Q` can be typed without
`F(p̄)`: `∃ ē', ē' ⊆ ē ∧ h.eff ∉ ē' ∧ TypedN 𝔽 𝔻 Θ Γ Q t ē'`.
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
`ProphecyProcRed.under`/`.sub`, `ProphecyProcRedStar.under`/`.sub` (`ProphecyProcRedStar`
is the `ReflTransGen` of `ProphecyProcRed`).

**Preservation.lean.**  `prophecyRed_preservation`, `preservation_prophecy`.  The `commute`
case is direct: inversion puts the handled body at `insert h.eff ē`, and the side condition is
exactly what the target needs.

**Substitution.lean** (+ **Substitution/Step.lean**: `ClosedExp`, `ProcRed.subst`,
`prophecyRed_subst`, `typedDegCtx_subst`/`_weaken`, `prophecyRed_shift`).  `prophecy_sub`
(*step or equal*, because substituting `⊥` into `x ⇝ ⊥` gives `⊥ = ⊥`)
and `sub_prophecy`, which inducts on the **typing derivation** of `P`
(every congruence step needs a `Network.TypedContext` witness) and so depends on
`preservation_prophecy`.

### Par.lean and Par/ — Crary's standardization

`ParRed`, typed *parallel* prophecy reduction, and Crary's development (CMU-CS-09-137, after
Takahashi), which makes the completeness induction terminate (see the header of
`Par/Basic.lean` for the counterexample it avoids).  There is no parallel version of each
rule: one `step` constructor (a top-level `ProphecyRed`, then a parallel step) reuses them.
`ParRedInt` is the internal relation; unlike Crary's it keeps a root constructor, since the
root rules (`ProphecyRedNC`) fire at the root yet are never real steps.

Comments cite the paper's appendix numbers (`trdraft.pdf`, appendix A); Crary's only where the
paper has no counterpart.

| Paper (appendix A) | Crary | here | file |
|---|---|---|---|
| Lemma 6 (`⇝* = ⇒*`) | — | `ParStar.ofProphecyStar`, `ParStar.toStar` | `Completeness/Retype` |
| Lemma 7 (Substitution) | Lemma 1 | `ParRed.subst` | `Par/Basic` |
| — | Lemmas 2, 3 (`⇓` congruence) | `StrongPar.appL` and friends | `Par/Internal` |
| Lemma 8 | — | `ncStep_postpone` (any action), from `ncStep_postpone_eps` (silent) and `ncStep_postpone_label` (other actions) | `Completeness/Postpone`; halves in `Par/Internal`, `Completeness/Postpone` |
| Lemma 9 (Main Lemma) | Lemma 6 | `ParRed.toStrong` | `Par/ToStrong` |
| Lemma 10 (Postponement) | Lemma 7 | `ParRedInt.postpone` (any action), from `ParRedInt.postpone_eps` (silent) and `ParRedInt.postpone_label` (other actions) | `Completeness/Postpone`; halves in `Par`, `Completeness/Postpone` |
| Lemma 11 (Raise inversion) | — | `ParRedInt.raise_inv` (continuation at `z : effRetTy sig eff`, the paper's `τ₂`; `raise_var_typed` lets `z` stand in for the raise) | `Par` |
| Corollary 3 | Corollary 8 | `ParRedInt.postpone_int`, `ParRedInt.postpone_star` | `Par` |
| Lemma 12 (Bifurcation) | Lemma 9 | `ParStar.bifurcate` | `Par` |
| Lemma 13 | — | `ParIntStar.push` | `Completeness/Net` |
| Theorem 9 (Single-process completeness) | — | `proc_completeness` | `Completeness/Net` |

Two lemmas have no Crary analogue, both because his internal relation cannot contract at the
root: **`ncStep_postpone_eps`** / **`ncStep_postpone_label`** (Lemma 8: a root rule commutes with the evaluation steps after it;
needs typing *and* closedness, so the Main Lemma upward is stated at `Γ = []`) and
**`ParRedInt.raise_inv`** (raise inversion at `ParRed`, for the (p-handle) case of
postponement).  Also: `ParRed.toStar` (`⇛ ⊆ ⇝*`), `ParRed.shift`, `ParRed.refl`,
`ParRed.typed_left`/`_right`, `ParRedInt.isVal_iff`, the inversions into values
(`ParRed.val_target_lam`/`_bot`/`_const`, resting on `ProphecyRed.from_val`),
`ParRed.effSet_nil_of_isVal`, and the step decompositions (`ProcStep.app_decomp`, …).

### Completeness.lean and Completeness/ — Prophecy Theorem, completeness

`Prophecy.completeness` (`Completeness.lean`) is the paper's theorem, for `𝒩 ⇝* ⟦M⟧`
(`ProjStar`, in `Bisim/Relation.lean`): `net_completeness` with the typing premise discharged
by `TypedRel.step_typed`.  It imports `Bisim/Typed`, so it comes after `Bisim/` in the import
order; the rest of this section is `Completeness/Net.lean` and its supporting files.

`net_completeness`: if `𝒩 ⇝* 𝒩₁` pointwise (`NetProphecyStar`, at a fixed per-process type
assignment `T`) and `𝒩₁ →μ Ñ` with `Ñ` typed at `T`, then `𝒩 →τ* 𝒩₂ →μ 𝒩'` with `𝒩' ⇝* Ñ`.
`proc_completeness` is the single-process version over a whole chain: convert to `ParStar`
(`ParStar.ofProphecyStar`), bifurcate, then push the internal part past the real step
(`ParIntStar.push`); each postponement leaves one parallel step *after* the real step, so the
induction terminates.

- **Typing after `recv`** (`Completeness/Retype.lean`).  `recv p : ⊥ → τ` types at any `τ`, so
  the typing premise on `Ñ` is necessary; for `⟦M⟧`, `TypedRel.step_typed` discharges it.  Machinery: `recv_retype`, `step_result_typed`, `val_arrow_domain_swap` /
  `ParRed.val_domain_swap`, `ParRedInt.recv_redex_source`.
- **Labelled steps** (`Completeness/Postpone.lean`): `ParRedInt.postpone_label`,
  `ncStep_postpone_label`, and the paper's Lemmas 8 and 10 for any action, `ncStep_postpone`
  and `ParRedInt.postpone`, which split on `a = ε`.
- `NetProphecyStar` is pointwise at a fixed `T`, because per-step existential types would not
  fix the indices a chain is bifurcated at.  `EvalCtx.leaf_unique` rules out a process
  communicating with itself.

### Soundness.lean and Soundness/ — Prophecy Theorem, soundness

`Prophecy.soundness` (`Soundness.lean`) is the paper's theorem, for `𝒩 ⇝* ⟦M⟧` with `M` in
normal form: `net_soundness` with the typing and `SelectCoherent` premises discharged
(`TypedRel.step_typed`, `proj_selectCoherent`).  As for completeness, it comes after `Bisim/`;
the rest of this section is `Soundness/Net.lean` and its supporting files.

No standardization needed: pushing one prophecy step past one real step leaves at most one real
step, and the `⇝*` residue lands on the *result* side.  So the chain is consumed one step at
a time (a strip-lemma induction).

- **`ParRed.strip`** (the strip lemma, generalized to `⇛`): from `P ⇛ P₂` and `P →a P₁`,
  `StripConcl`: `a = ε ∧ P₁ ⇝* P₂`, or `P₂ →a P₃ ∧ P₁ ⇝* P₃`, or `OfferFail` (the prophecy side
  pruned the fired label).  Root rules via `root_strip` (`Soundness/RootStrip.lean`); the
  (p-handle) case via `ParRed.raise_fwd` (`Soundness/RaiseFwd.lean`, the forward mirror of
  `ParRedInt.raise_inv`).  `proc_soundness` iterates it; `net_soundness` is the network
  version, pointwise at `T`.
- **Three premises**: the real step's result is typed at `T`
  (else `(λz:Bool. M)(recv ⊥)` receiving `()` is a counterexample); offers in evaluation
  position have distinct labels (`OfferNodup`; pruning keeps a sublist, so this persists);
  and the network is `SelectCoherent` (if `p` can select `l` towards `q` and `q` offers from
  `p`, the offer has `l`), which refutes the `OfferFail` outcome.
- Supporting: `ParRed.offer_track` (`Soundness/OfferTrack.lean`), `ParRed.val_source_*`,
  `ParRed.val_domain_swap_src`, `ParRed.recv_redex_target`, `ProcStep.root_silent_det`,
  `ProcStep.raise_stuck`, `star_app`/`_ite`/`_raise`/`_handle`.

---

## Bisim/ — weak bisimulation and deadlock freedom

Namespace `EnChor`, except `OfferNe`, `Nodup` and `NetRun` (`EnChor.Bisim`).

Write-up: `../docs/history/GLOBAL_TIGHT.md`, stages 9–10.  The choreography side is the typed
term itself, the relation is `ProjRel` (`𝒩 ⇝* ⟦M⟧` pointwise), and successors are the
choreography's own `M'`.

| File | Contents |
|---|---|
| `Decomp` | shared decompositions (`decomp_shared`), `redex_label` (with `AdminAt`), `proj_offer_partner`, `sel_positions_agree`, `proj_succ_exists` |
| `Relation` | `ProjStar` (`𝒩 ⇝* ⟦M⟧` at the projected types), `ProjRel` (`.ofProjection`, `.pre`, `.toStar`, `.projection`, `.norm`); `proj_step_active`, `proj_step_passive`; `TypedRel` (a typed choreography and a related network), `ChoreoTauStar`, `TypedRel.normalize`, `TypedRel.init` |
| `Soundness` | `admin_silent_absurd`, `proj_redex_label`, `successor_at`, **`projection_soundness`** (Projection Theorem, soundness, at a normal form) with its cases `_com`/`_sel`/`_tau`, `proj_selectCoherent` |
| `Typed` | **`TypedRel.step_typed`** (the typed-result premise of `net_soundness`/`net_completeness`, for `𝒩 ⇝* ⟦M⟧`) |
| `Bisimulation` | `BisimRel` (the relation plus distinct offer labels), **`weak_bisim_complete`** (`projection_completeness` then `Prophecy.completeness`), **`weak_bisim_sound`** (`Prophecy.soundness` then `projection_soundness`) |
| `DeadlockFreedom` | `successor_nf`, **`deadlock_freedom`** |
| `RecvTrack` | `recv_track`: a pending receive persists along `⇝*` |
| `OfferNe`, `Nodup` | every `offer` in a projection is non-empty (`NeP`, needed by `SelectCoherent`); deep distinct offer labels (`NdP`/`NdV`/`NdH`/`NdB`, preserved by steps: `NdP.procStep`; `ProjCExp.nd`, `MergeExp.nd`, `NdP.offerNodup`) |
| `NetRun` | `NetStepAny`, `NetValues`, `NetNd`, `silent_to_value` |
| `Measure` | `norm_step_measure` |

Deadlock freedom needs no confluence: soundness along the run, normalization, progress, and
completeness at a normal form.  `ProcStep.det` replays a typed receive.

---

## Examples/

- **`Tightness`** (namespace `Examples.Tightness`): what tight typing allows (`app_example`:
  a function keeps its own latent row) and rules out (`no_widened_typing`, `no_ps_slack`,
  `LetSlack.untypable`, `LetEffectSlack.untypable`).
