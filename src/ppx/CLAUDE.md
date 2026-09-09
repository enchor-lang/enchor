# ChorEff PPX — developer guide

This directory is the ChorEff "compiler": a ppxlib rewriter that adds
choreographic typechecking and endpoint projection (EPP) to OCaml 5.
`[%%choreff ... ]` blocks are typechecked, projected once per participant, and
replaced by ordinary OCaml bindings that call the `choreff_runtime` library.

Read this file before changing anything under `src/ppx/`. For the paper-facing
narrative (why a PPX, prose on the annotation table) see
[implementation.md](../../implementation.md); for user-facing surface syntax see
[syntax.md](syntax.md) (incomplete — it still ends in a `TODO`).

## Build, run, inspect

Everything is one dune workspace rooted at the repo root.

```sh
dune build                                   # builds ppx + runtime + case studies
dune exec case-studies/search/main.exe       # run a case study
dune exec case-studies/file/main.exe
dune describe pp case-studies/search/main.ml # THE debugging tool: see projected OCaml
```

`dune describe pp <file.ml>` prints the post-expansion source. Use it constantly
— nearly every bug in this codebase is best diagnosed by reading the generated
code rather than by reasoning about the AST builders. Note dune must have built
the file at least once, and dune ignores directories starting with `_` or `.`
(so a scratch case study must not be named `_scratch`).

There is **no test suite**. `case-studies/file` and `case-studies/search` are the
de facto regression tests: after any change, build them and diff the `describe pp`
output. Adding a real test directory would be a genuine improvement.

A client of the ppx needs, in its `dune`:

```
(preprocess (pps choreff_ppx))
(libraries choreff_runtime)
(ocamlopt_flags (:standard -rectypes -w -5-27-32-38-39))
(ocamlc_flags  (:standard -rectypes -w -5-27-32-38-39))
```

`-rectypes` is **mandatory**: the projected code's placeholder value has type
`bot = bot -> bot` ([runtime.ml:10](../../runtime/runtime.ml#L10)). The warning
suppressions cover partial applications, unused variables and unused
constructors that projection routinely produces. Client files also need
`open Runtime`, `open Effect` and `open Effect.Deep` in scope.

## Module map

Modules are listed in [dune](dune) in a load order that is *not* the dependency
order. The actual layering, lowest first:

| Module | Depends on | Role |
|---|---|---|
| [ast_of_ocaml.ml](ast_of_ocaml.ml) | ppxlib | Front end. `Ast_pattern` matchers that recognise choreographic idioms inside the OCaml AST, plus the `choreff_def` / `choreff_effect_def` / `choreff_adt_def` records and `deconstruct_choreff_module`. |
| [choreo_types.ml](choreo_types.ml) | `Ast_of_ocaml` | `choreo_ty`, subtyping/lub/glb, `Type_error`, and the `tc_annot` table type shared by the two passes. |
| [ppx_helpers.ml](ppx_helpers.ml) | `Choreo_types`, `Ast_of_ocaml` | AST-building helpers: `merge`, `project_type`, `project_pattern`, `project_adt_def`, name mangling. |
| [choreo_epp.ml](choreo_epp.ml) | the above | The EPP pass: `epp_expr`. |
| [choreo_tc.ml](choreo_tc.ml) | all of the above | The TC pass plus the top-level driver (`typecheck_module`, `tc_def`, `bindings_of_def`). |
| [choreff_ppx.ml](choreff_ppx.ml) | `Ast_of_ocaml`, `Choreo_tc` | ppxlib registration; wraps output in `include struct ... end`. |

Two module headers are stale and will mislead you: `ppx_helpers.ml` claims "no
dependency on choreographic types" (it opens `Choreo_types`), and the `merge`
documentation lives in `choreo_types.ml` while the implementation is in
`ppx_helpers.ml`.

## Pipeline

`[%%choreff items]` and `let%choreff ...` share one expander,
[choreff_ppx.ml:35](choreff_ppx.ml#L35):

1. Strip a leading `[@@@effects_check]` attribute → the `effects_check` flag.
2. [`Ast_of_ocaml.deconstruct_choreff_module`](ast_of_ocaml.ml#L456) classifies
   each structure item into `ChoreffDefs | ChoreffEffectDefs | ChoreffADTDefs |
   ChoreffPassthrough`. A `Parse_error` here aborts the **entire block** and
   replaces it with a single `[%%ocaml.error]`.
3. [`Choreo_tc.typecheck_module`](choreo_tc.ml#L1138) folds left over the items,
   threading `topdefs`, `effectdefs` and `adtdefs` so each item sees everything
   declared before it (mirroring OCaml scoping). For `ChoreffDefs`, a `rec` group
   also sees itself.
4. Per definition, [`tc_def`](choreo_tc.ml#L1007) runs TC, then — only if TC found
   no errors — EPP, then [`bindings_of_def`](choreo_tc.ml#L924) assembles one
   `value_binding` per participant.
5. The resulting `structure_item list` is wrapped in `include struct ... end`
   because a ppxlib structure-item expander may return only one item.

TC and EPP are two separate traversals of the *same in-memory AST*, communicating
through a `(Location.t, tc_annot) Hashtbl.t` created fresh per definition
([choreo_tc.ml:1043](choreo_tc.ml#L1043)).

## Core data structures

**`choreo_ty`** ([choreo_types.ml:16](choreo_types.ml#L16)) tracks *process
ownership only* — base types are left entirely to the OCaml compiler downstream.

```
TyAt p                                   (* value owned by p *)
TyFun (param, proxy_procs, effs, ret)    (* proxy_procs: mentioned in the body but
                                            in neither param nor ret *)
TyTuple tys
TyADT (name, proc_args)
```

`TyAt "_error"` is a sentinel for a failed subexpression; `is_error_type` /
`is_error_res` test for it and callers propagate it instead of cascading errors.

**`tc_res`** ([choreo_tc.ml:96](choreo_tc.ml#L96)) = `{ expr_ty; mentioned_procs;
raised_effects }`. TC produces no code.

**`tc_env`** ([choreo_tc.ml:31](choreo_tc.ml#L31)) = participants in scope, var
types, `topdefs`, `effectdefs`, `adtdefs`, the `effects_check` flag, the annots
table, and an `errors : (Location.t * string) list ref` shared by every derived
environment.

**`tc_annot`** ([choreo_types.ml:240](choreo_types.ml#L240)) is the TC→EPP
channel: `TCError`, `VarProcs`, `BindTy`, `CondOwner`, `MatchScrut`,
`HandlerScrut`, `HandlerArgTy`. If you add an EPP case that needs type
information, add a variant here rather than re-deriving types in EPP.

**`epp_res`** ([choreo_epp.ml:19](choreo_epp.ml#L19)) = one projected expression
per participant plus `epp_mentioned`, which is recomputed *syntactically* by
checking which projections are not the literal identifier `bottom`
([`make_epp`](choreo_epp.ml#L46)). Anything that emits a non-`bottom` placeholder
therefore silently marks a process as participating.

## Generated-code conventions

Getting these wrong is the usual cause of "the ppx runs but OCaml won't compile
the output".

- **Names.** For a definition `f (P0, P1, ...)`, participant at index `i` gets
  `f_i`. Same scheme for ADT types, ADT constructors and effect constructors
  (`Yield_0`, `Ok_1`, ...). See [`projected_name`](ppx_helpers.ml#L17).
  Indices are positions in the *definition's* process list, so reordering the
  process parameters renames every projected binding.
- **Calling convention.** `f_i` takes the channel variables for the *other*
  participants in declaration order, then the value parameters:
  `f_1 (proc_P : process) (target : string)`. With a single participant the
  channel list collapses to `()`. Channel variables are named `proc_<P>`
  ([`proc_var`](ppx_helpers.ml#L14)).
- **`bottom`.** Sub-expressions a participant does not take part in project to
  `bottom`, and value parameters they do not own are typed `bot` and matched by
  `_`. Callers from plain OCaml must pass `bottom` for those slots — this is why
  the case studies read `find_record_0 "C" bottom`.
- **Effects.** A choreographic effect `Eff` with n process params becomes n
  extension constructors `Eff_i : (procs, args) -> ret t`, where `procs` is the
  tuple of *other* participants' channels (or `unit` when n = 1). Handler cases
  are emitted with the guard `when __procs = <expected tuple>`, so the runtime
  distinguishes instances of the same effect at different process sets
  ([choreo_epp.ml:325](choreo_epp.ml#L325)).
- **Non-owners of a branch point** get `merge`d branches
  ([ppx_helpers.ml:45](ppx_helpers.ml#L45)): the two projections must be both
  `bottom`, or both `match (branch proc_P) with ...` from the same `P`, in which
  case case lists are concatenated. Anything else is a projection-time error
  telling the user to add `select`. Handler non-owners additionally get the
  merged body wrapped in a self-referential `let rec <cont> _ = ... in <cont> bottom`.

## Dispatch order is a shared invariant

Both [`typecheck_expr`](choreo_tc.ml#L630) and [`epp_expr`](choreo_epp.ml#L86)
dispatch through the same cascade of `deconstruct_*` matchers *in the same order*
before falling through to structural `pexp_desc` cases:

```
[%at P e]  →  com (P,Q) …  →  <topdef> (P,…) …  →  perform ((Eff(P,…)) …)
           →  (Ctor(P,…)) …  →  select (P,Q) "l"; rest  →  match/handler  →  structural
```

**If you add or reorder a case in one pass you must mirror it in the other.**
They are two long `match … | None ->` chains written in deliberately parallel
shape; keep them aligned so a side-by-side diff stays readable.

Consequences of this order worth remembering:

- [`deconstruct_toplevel_fun`](ast_of_ocaml.ml#L249) matches *any* application
  whose head is a plain identifier and whose first argument parses as a tuple of
  capitalised constructors. So `g (A, B) x` is always read as a choreographic
  call; if `g` is a local variable you get "Top-level function g not found".
- `select` is only recognised as the left half of a `Pexp_sequence`. A bare
  `select (P, Q) "l"` falls through to structural application and fails with
  "Unbound variable: select".
- A `[@at P]` attribute on an expression is handled by the same
  `deconstruct_at_ext` as `[%at P e]` ([ast_of_ocaml.ml:196](ast_of_ocaml.ml#L196)),
  so `1 [@at P]` and `[%at P 1]` are equivalent.

## Error reporting: two mechanisms, different blast radius

- **`make_error_res ~loc env msg`** ([choreo_tc.ml:120](choreo_tc.ml#L120)) —
  the localized path. Writes a `TCError` annotation, pushes onto `env.errors`,
  and returns a `tc_res` typed `TyAt "_error"` so enclosing forms can propagate
  rather than cascade. Prefer this.
- **`type_error fmt`** ([choreo_types.ml:11](choreo_types.ml#L11)) — raises
  `Type_error`, caught by `tc_def`, which discards the whole definition and emits
  `error_bindings_of_def`: correct per-process headers with an `[%ocaml.error]`
  body. Use only for malformed declarations (bad parameter annotation, undeclared
  process in a signature) where no meaningful `tc_res` exists.

`tc_def` skips EPP entirely whenever `env.errors` is non-empty and reports
`List.hd` of it — errors are pushed on the front, so the user sees one error per
definition per compile.

Note also that **`ChoreffPassthrough` items are dropped, not passed through**,
despite the constructor's name and doc comment
([choreo_tc.ml:1194](choreo_tc.ml#L1194)): a plain `type t = int` inside
`[%%choreff]` is replaced by a `[@@@ocaml.ppwarning]` and vanishes from the
output. Put non-choreographic definitions outside the block.

## Effect checking

Off by default; enabled per block by making `[@@@effects_check]` the first item.
When on:

- `let [@effects [Eff(P, Q); ...]] f (P, Q) ... = ...` declares the effect set.
  The declared set lands on the **innermost** arrow of the curried signature
  ([`def_signature`](choreo_tc.ml#L900)); zero-parameter (deferred) definitions
  instead store it in the third component of the `topdefs` entry and raise it at
  invocation time ([`tc_toplevel_fun`](choreo_tc.ml#L428)).
- `tc_def` verifies `res.raised_effects ⊆ def.def_effects` and errors listing the
  undeclared ones.
- Handler matches subtract handled effects from the body's set
  ([`tc_handler_match`](choreo_tc.ml#L523)).
- Effects whose process-argument count differs from the definition's participant
  count are flagged "unhandleable" with a `ppwarning` on the projected binding
  ([choreo_tc.ml:954](choreo_tc.ml#L954)).

When `effects_check = false`, every effect set is forced to `[]` and
`is_subtype` / `least_common_supertype` skip the effect comparison — so a program
that typechecks without the flag may fail with it.

## Handler matches

The trickiest form; both passes special-case it.

- A `match` is a handler match iff at least one case is
  `| effect (Eff arg), k [@procs (P, ...)] [@multishot]? -> body`
  ([`deconstruct_match_with`](ast_of_ocaml.ml#L294)). At least one ordinary
  pattern case (the return clause) is required.
- The handler's owner set is `body_res.mentioned_procs`, and **every branch's
  `[@procs ...]` must equal it exactly**, and all branches must use the same
  continuation name.
- TC runs the handler branches **twice** ([choreo_tc.ml:726](choreo_tc.ml#L726)
  and [:755](choreo_tc.ml#L755)): the first pass computes the handler's own
  result so the second can give the continuation variable its real type
  `TyFun (eff_ret, mentioned_procs, unhandled_effects, ret_ty)`. Only the second
  pass writes the `HandlerArgTy` / `HandlerScrut` annotations. If you change the
  continuation typing, change both copies — they are near-duplicates.
- `[@multishot]` emits `clone_continuation __cont`. **`choreff_runtime` does not
  define `clone_continuation`** — `multicont` is listed in `dune-project`'s
  depends but is not wired into the runtime, so multishot handlers currently
  produce code that does not compile unless the client defines it. This is a real
  gap, not a subtlety.

## Recipe: adding a new expression form

1. If it has bespoke syntax, add a `deconstruct_*` matcher to `ast_of_ocaml.ml`
   returning an option; keep it total (`~on_error:(fun () -> None)`).
2. Add a `tc_<form>` helper in the "Per-case helpers" section of `choreo_tc.ml`
   that takes already-computed `tc_res` values for subexpressions and returns the
   `tc_res` for the whole form. Recursion stays in `typecheck_expr`.
3. Wire it into `typecheck_expr`'s cascade at the right position; if EPP will
   need type information, define a `tc_annot` variant and write it here.
4. Mirror the case in `epp_expr` **at the same position in the cascade**.
5. Rebuild both case studies and diff `dune describe pp` output.

## Known rough edges

- `Pexp_let (Recursive, …)`, `function | … -> …`, labelled/optional parameters,
  and record patterns in choreographic ADTs are all rejected.
- Curried application where fewer arguments are supplied than parameters is a
  standing `TODO` in [`tc_apply`](choreo_tc.ml#L315).
- Recursive choreographic ADTs parse and project but correctness is not
  established (per [syntax.md](syntax.md)).
- `[@via [P; Q]]` on arrow types is parsed
  ([`get_via_attribute`](ast_of_ocaml.ml#L157)) and feeds `TyFun`'s proxy set,
  but no case study exercises it.
- `merge` drops wildcard cases from the left branch when concatenating
  ([ppx_helpers.ml:63](ppx_helpers.ml#L63)) — deliberate, but surprising if you
  are chasing a missing branch in generated code.
