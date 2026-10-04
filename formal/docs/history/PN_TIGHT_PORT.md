# Porting pn-tight typing to `handler-muoffer`

Branch `pn-tight-muoffer`, from `handler-muoffer`.  The design is described in `../PN_TIGHT.md`
(branch `pn-tight`).  This file records what is done here and the plan for the rest.

## The design, as ported

In `Choreo/Typing.lean`, four rules change:

| rule | change |
|---|---|
| `TySub.arrow` | `pnTy right ⊆ pnTy left`: subtyping keeps `pnTy` (rows included) |
| `TypedC.abs` | `p̄ ∪ pn(ē) ⊆ pn(t) ∪ pn(body)`: no slack in a λ's annotation |
| `TypedC.app` | latent row `ē₁ ⊆ ē` (algorithmic), instead of `ē₁ = ē` |
| `TypedC.handle` (and `TypedEC.hdl`) | **new:** `TkTight Γ h`, i.e. `pnTy tk ⊆ p̄ ∪ pn(effect clause, k at tx) ∪ pn(return clause)`, which is `¬HSlack` as a typing premise |

`TkTight` only constrains `tk`'s participant list `rs`.  The rest of `tk` is already
covered: its row is the handle's row, which is `⊆ p̄`; its codomain is the clauses' type;
its domain is the effect's return type, which is `⊆ p̄`.

## Done on this branch (commit `fce2569` and after)

Everything outside `Bisim/` builds, `sorry`-free: Choreo, Network, Projection,
Prophecy (incl. `projection_completeness`, `net_completeness`, `net_soundness`) and `Steps`.
The new results:

| name | file | statement |
|---|---|---|
| `lem_pnTy_sub_pnChoreo` | `Choreo/Properties` | `M : T` gives `pn(T) ⊆ pn(M)` |
| `lem_pn_eq_val` | `Choreo/Properties` | `V : T` gives `pn(V) = pn(T)` |
| `TkTight.rename/.shift/.subst` | `Choreo/Properties` | the new `THandle` premise is stable under renaming, weakening and substitution |
| **`lem_typed_spineTight`**, **`lem_typed_tightC`** | `Choreo/Properties` | **every typed term is (spine-)tight at every process** |
| `lem_retEarly_absent_not_in_retTy` | `Choreo/Properties` | an absent parameter is not in the return type, so `retEarly`'s tight successor is its plain one |
| **`proj_subst_eq`** | `Prophecy/ProjSubstEq` | **`⟦M[x := V]⟧_p = ⟦M⟧_p[x := ⟦V⟧_p]`, exactly** (needs only `V : T`) |
| `stepRetTight_of_typed`, **`projection_completeness_typed`** | `PnTight` | `projection_completeness` with no tightness premises; the network reaches the step's *own* successor |

These settle the three pieces that were unverified in the estimate:
- **Handler `tk` re-tightening is unnecessary.**  `TkTight` is a typing premise stable
  under every operation, so `HSlack Γ r h → r ∉ pnTy tk` always holds
  (`lem_typed_spineTight`).
- **`botLam` and the `⇝*` half of projection-vs-substitution are unnecessary.**  The
  equality `proj_subst_eq` holds.  Its proof mirrors `proj_choreo_subst_red` with every
  collapse case turned into a contradiction, plus `MergeProc.subst_eq`.
- **The tight `retEarly` successor is the plain successor** (`projection_completeness_typed`).

Not building yet:
- `Bisim/Tighten.lean`, and everything under it (all of `Bisim/`, `DF/Measure`,
  `DF/DeadlockFreedom`).  `eraseP_sub` is false now: erasing a participant from a type
  shrinks its pn, which subtyping no longer allows.
- `BotSlack`, `EraseSlack`, `Deriv/Obstruction` and `SlackSoundness`'s first part.  Their
  witnesses are λs with annotation slack, which is now untypable (as intended).

## What the final theorems use today

Computed from the `handler-muoffer` build: the closure of `gbisimH_weak_complete`,
`gbisimH_weak_sound` and `deadlock_freedom_h`.

- **Re-tightening (goes away):**
  - `Tighten` (71 decls: `eraseP`, `strengthen`, `Avoid`, `CtxSub`, …) and `Collapse`
    (`CtxPnSub`, `pnTy_eraseP_sub`, …);
  - `HandlerErase` (`eraseH`, `handle_erase_typed`, …);
  - most of `Global` (`spineRetight*`, `eraseAll*`, `strengthenAll`, `absentOf`,
    `proj_spineRetight_other/_self`, `let_retighten_narrow`, `proj_handle_eraseH`,
    `retightAll_chain`, `spine_frame_lift`);
  - all of `GlobalRet` (`TightSucc`, `tight_successor`, `proj_retEarly_redex_tight`, …);
  - in `HandlerGBisim`: `measure_spineRetightAll`, `lambdaCount_spineRetight`,
    `commutePotentialAux_spineRetight`;
  - `Transport`'s `mem_pnTy_eraseP_iff`, `pnTy_eraseP_lower`.
- **Core (stays, restated where it mentions the official term):**
  - `Soundness`'s generic lemmas: `AdminAt`, `redex_label`, `decomp_shared`,
    `proj_offer_partner`, `sel_positions_agree`, `pnCore*`, `Frame/AnsCtx.fill_inj`,
    `proj_ansStack_isVal`, `ProcRed.handle_silent`, …;
  - `Simulation`: `proj_succ_exists`, `NetStep.lookup_none_iff`;
  - `GlobalSound`: `g_active`, `g_passive`, `GRel.ofProjection/projection/toStar`;
  - `GlobalBisim`: `GRel.norm`;
  - `Global`: `GRel`, `GRel.pre`, `GRel.init`, `ProjChoreo.agree`;
  - `Transport`: `CtxAgree`;
  - all of `OfferNe`, `RecvTrack`, `HandlerGSound`, `HandlerGTyped`, `HandlerGDF`, and `DF/*`.

## Phase A: done

`lake build` is green (741 jobs).  `gbisimH_weak_complete`, `gbisimH_weak_sound` and
`deadlock_freedom_h` use standard axioms only.  The theorems are now about the choreography
itself:

- a step `M →μ M'` is matched and the relation holds at `M'`;
- a network step is matched by `ChoreoTauStar` steps and one `ChoreoStep`;
- there is no official copy, `spineRetightAll`, `TightSucc` or `OStepH`.

`Bisim/` now has seven files (2.4k lines, down from 10.8k):

| file | contents |
|---|---|
| `Core` (new) | `GRel`, `GOfficial` (+ `GOfficial.of_typed`), `global_simulation` (successor `M'`), `g_active`/`g_passive`, and the kept generic lemmas of `Simulation`/`Soundness`/`GlobalSound`/`GlobalBisim`: `decomp_shared`, `redex_label`, `proj_offer_partner`, `sel_positions_agree`, … |
| `HandlerGSound` | `successor_at` replaces `tight_successor_at`: `projection_completeness_parts_at` with `stepRetTight_of_typed` |
| `HandlerGBisim` | normalization by `norm_step_measure` alone; `ChoreoTauStar` |
| `HandlerGDF` | `successor_nf` replaces `tight_successor_nf`: `projection_completeness_typed` minus its `.norm` case |
| `HandlerGTyped`, `RecvTrack`, `OfferNe` | unchanged apart from one line |

**Deleted:**
- the re-tightening files: `Tighten`, `Collapse`, `HandlerErase`, `Global`, `GlobalRet`;
- the views-era files: `Transport`, `NoHandle`, `Simulation`, `Soundness`, `Bisimulation`,
  `GlobalSound`, `GlobalBisim`;
- the superseded network-ahead files: `GlobalAhead`, `GlobalAheadSound`, `HandlerSound`,
  `HandlerTight`.

Also:
- `DF/DeadlockFreedom` keeps only its network-side helpers.  The handler-free views-based
  `DF.deadlock_freedom` is gone; `deadlock_freedom_h` supersedes it.
- `DF/Measure` keeps `norm_step_measure`.
- Out of the root import, as phase C planned: `BotSlack`, `EraseSlack`, `SlackSoundness`,
  and `Deriv/{Obstruction, Combos, Narrow, EraseProj}`.

Of the ~9.6k lines removed, the re-tightening share on the final theorems' path is about
3.3k lines (`Tighten`, `Collapse`, `HandlerErase`, most of `Global`, `GlobalRet`, and the
re-tightening measure lemmas).  The rest was already superseded (views, network-ahead) and
only kept alive by imports.

## Phase B: done

The build is green (740 jobs).  The final theorems still use standard axioms only.  The
prophecy relation is down to `compute`, `prune`, `commute`, `handleRet`, `bottom`,
`botVar` and `muUnfold`.  Net −2.7k lines.

| step | commit | what went |
|---|---|---|
| B1 `narrow` | `8aa60fa` | the constructor, its `ProphecyRedNC` twin, the `NCtx`/narrowing section of `Ctx` (−339) |
| B2 `retype` | `9ece261` | reverse of `3d803b1` (the retype/ann rules, erasure lockstep, value inversions up to erasure) and `Network/Erase.lean`; `step_result_typed_of` kept for `HandlerGTyped` (−1.3k) |
| B3 `botLam` | `1f39a18` | `proj_choreo_subst_red`/`proj_val_subst_red` and the whole collapse toolkit (`ProjSubst.lean` is now ~100 lines: `RedStarAt`, `.rfl'`/`.trans`/`.ofRed`/`.lam`, `prophecy_sub_star`); the constructor and its `ProphecyRedNC` twin (−1.35k) |

B3 details:
- `ProjCompleteness` uses `proj_choreo_subst_redAt` (`ProjSubstEq.lean`).  This is
  `proj_subst_eq` stated as a `RedStarAt` by reflexivity, at the five former
  `proj_choreo_subst_red` sites.
- `projection_normal_step` needed no change: it never used the `⇝*` lemma.
- `ProphecyRed.from_val` now says "only `botVar` fires on a value", and so do
  `ParRed.val_target_bot`/`val_source_lam`.  Their `λ⊥.⊥` branches are gone.
  `ProphecyRed.from_val_lam` was unused and is deleted.

**`muBot` stays.**  It is a real network rule, not a prophecy rule.  Its only use,
`outScope_handler_chain`'s `merge_bot` case, is unreachable for typed choreographies:
- `p ∉ pn(M)` and pn-tightness give `p ∉ pnTy tr`;
- `TkTight` handles `tk`;
- `tx` is the signature's argument type.

Removing `muBot` would still mean:
- threading typing into `outScope_handler_chain`;
- a reachable-network invariant ("no `μk.⊥`") on the soundness side (`Core`'s
  observer case), because networks are only `⇝*`-related to projections.

That is new work in the network language for no gain in the final theorems, so it is left
as is.

## Phases C and D: done

**C** (`0d071e2`, plus the DF clean-up in the docs commit):
- `PnTightExamples.lean` copied from branch `pn-tight`.
- `SlackSoundness.lean` keeps only the early-return counterexample.  Its witness needed
  the new `TypedC.app` arity and a `TkTight` proof.
- Deleted: `BotSlack`, `EraseSlack`, `Deriv/{Obstruction, Combos, Narrow, EraseProj}`.
  The other `Deriv` files are marked historical.
- Deleted `DF/Diamond` and `DF/RandomDescent`.  They only served the handler-free
  `DF.deadlock_freedom` removed in phase A; `deadlock_freedom_h` needs no confluence.

**D:** `CLAUDE.md` and `Choreff/CLAUDE.md` describe the pn-tight development.
`GLOBAL_TIGHT.md` has a stage 10, and `../PN_TIGHT.md` is merged in from `pn-tight`.

## Plan

### Phase A: the bisimulation without re-tightening (`Bisim/`)

1. **Definitions.**
   - `GOfficial Θ T ē M := TypedC F D Θ [] M T ē`.  Drop the `SpineTight` conjunct, and
     get it from `lem_typed_spineTight` where it is used.
   - `OStepH Θ M μ M' := ChoreoStep F D [] M μ M'`.
   - Delete `TightSucc`, `StepMatched`'s separate `Mt`, and every `spineRetightAll`.
   - The statements of `gbisimH_weak_complete`/`_sound` then say "`M →μ M'` and the
     network matches it, related to `M'`".  The paper's `thm:bisimulation` needs no
     "official term" at all.
2. **Completeness.**  Replace `global_simulation(_tight)`, `gsim_core` and
   `tight_successor(_at/_nf)` by `projection_completeness_typed`, and by a
   `_parts_at` variant built on `projection_completeness_parts_at` with the same two
   discharges.  `GRel` is preserved because the successor is `M'` itself.
3. **Soundness.**  `g_soundness_rel_h` and the catch-up keep their structure.  Their
   uses of `SpineTight` (e.g. `admin_involved`) take `lem_typed_spineTight`.  The
   successor is `M'` wherever it was `spineRetightAll Θ Mt`.
4. **Normalization.**
   - `gbisimH_normalize`/`grelH_normalize` become plain `.norm` reduction to a normal
     form (`lem_existenceNormalForm`).  Re-tightening no longer interleaves, so the
     `(lambdaCount, commutePotential)` measure is only needed through
     `norm_step_measure`, if at all.
   - Drop the `*_same` and `eraseAnn` parts of `DF/Measure`.
5. **Delete** `Tighten`, `Collapse` and `HandlerErase`, plus the re-tightening halves
   of `Global`, `Transport` and `GlobalRet`.  Move the kept generic lemmas of
   `Soundness`/`Simulation`/`GlobalSound`/`GlobalBisim` into one file, say
   `Bisim/Core.lean`, so that the views-era files (`Simulation`, `Soundness`,
   `Bisimulation`, `NoHandle`, `GlobalSound`, `GlobalBisim`) can be dropped.
   `DF/DeadlockFreedom` imports `Bisim.Bisimulation`; repoint it to `Bisim/Core`.

Expected removal: about 3–3.5k lines.

### Phase B: the prophecy relation (after A, since `Global` is `narrow`/`retype`'s only user)

1. **`narrow`.**  Remove the constructor and its cases in `Preservation`, `Substitution`,
   `Ctx`, `Par`, `Completeness` and `Soundness`.  Commit `0302520` (branch `global-tight`)
   added them and serves as the checklist.  ~350 lines.
2. **`retype`.**  Remove `ProphecyProcRed.retype`, `ParRed.ann`/`ParRedInt.ann` and
   `Network/Erase.lean`, and revert the erasure-lockstep threading (branch
   `handler-tight`, GLOBAL_TIGHT stage 8).  Also revert the value inversions "up to
   erasure", and `val_domain_swap`'s base-type restriction if nothing else needs it.
   ~1–1.3k lines.
3. **`botLam`.**
   - Replace the uses of `proj_choreo_subst_red`/`proj_val_subst_red` by
     `proj_subst_eq`: the `letVal`/β cases of `projection_normal_step`,
     `proj_letVal_redex`, and the continuation substitution in `proj_handle_redex` (its
     `sub_prophecy_star` part stays).
   - Then delete the collapse lemmas (`RedStarAt.lamCollapse`/`appCollapse`/
     `lamappCollapse*`, `merge_redStar`, `BranchSim`, `unshiftBot`, …) and the `botLam`
     constructor, keeping whatever of the `RedStarAt` toolkit `proj_ctx_lift_star` still
     needs.
   - ~0.5–1k lines.
4. **Keep:**
   - `botVar`: it comes from a raise mentioning more processes than the resumed type,
     `pn(M) ⊋ pn(T)`, which pn-tight still allows.
   - `bottom`, `handleRet`, `muUnfold`, `commute`, `prune`, `compute`.
5. **Candidate, to check:** the network rule `muBot` (`μk.⊥ ↦ ⊥`).  It exists for an
   observer occurring in a handler only through `tk`.  `TkTight` forbids that (an
   outside observer must occur in a clause, so its merged projection is an offer).  If
   no typed projection produces `μk.⊥`, `muBot` and its cases can go too.

### Phase C: counterexample and experiment files

- `BotSlack`, `EraseSlack` and `Deriv/Obstruction`: remove from `Choreff.lean`.  Their
  witnesses are untypable; branch `pn-tight` states that as theorems in
  `PnTightExamples.lean`, to be copied here.
- `SlackSoundness`: drop the first (slack) part; keep `Early`, which only needs the new
  `TypedC.app` arity.
- `Deriv/` is a self-contained old experiment.  Its other files still build, but its
  conclusions are about the old type system.  Keep it out of the root import, or mark it
  as historical.

### Phase D: docs

`CLAUDE.md` and `Choreff/CLAUDE.md` (theorem table, prophecy rules), a GLOBAL_TIGHT.md
"stage 10" note, and `../PN_TIGHT.md` (merge in from branch `pn-tight`).

## Order and checkpoints

A1 → A2 → A3 → A4 → A5 (full build green, `sorry`-free final theorems) → B1 → B2 → B3 (green
after each) → C → D.  Phase A is the only step that restates theorems; B and C only delete.
