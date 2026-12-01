# Choreff PPX — developer guide

This directory is the Choreff "compiler": a ppxlib rewriter that adds
choreographic typechecking and endpoint projection (EPP) to OCaml 5.
`[%%choreff ... ]` blocks are typechecked, projected once per participant, and
replaced by ordinary OCaml bindings that call the `choreff_runtime` library.

Read this file before changing anything under `src/ppx/`. For the paper-facing
narrative (why a PPX, prose on the annotation table) see
[implementation.md](../../implementation.md); for user-facing surface syntax see
[syntax.md](syntax.md); for census polymorphism (process-set parameters, the
paper's §2.6) see [census.md](census.md), the design record for everything the
two passes do with censuses; for the user-facing overview (build, tests,
paper ↔ code) see [../README.md](../README.md).

## Build, run, inspect

Everything is one dune workspace rooted at the repo root.

```sh
dune build                                     # ppx, runtime, case studies, tests
dune test                                      # all snapshot tests (see below)
dune exec case-studies/search/main.exe         # run a case study
dune exec case-studies/file/main.exe
dune exec case-studies/specdec/main.exe
dune exec choreff-epp -- FILE.ml               # THE debugging tool: see projected OCaml
dune describe pp case-studies/search/search.ml # same, for files inside the project
```

`choreff-epp` ([../bin/choreff_epp.ml](../bin/choreff_epp.ml)) prints the
post-expansion source of any `.ml` file, with no dune stanza needed; `--errors`
prints only the diagnostics. Use it constantly
— nearly every bug in this codebase is best diagnosed by reading the generated
code rather than by reasoning about the AST builders. (`dune describe pp`
needs dune to have built the file at least once, and dune ignores directories
starting with `_` or `.`, so a scratch case study must not be named
`_scratch`.)

Each case study is split into the choreography (`search.ml`, `file.ml`,
`specdec.ml`, a library of the same name) and a plain-OCaml driver (`main.ml`)
that runs the projections with inputs from the command line (for `specdec`,
from the environment variables `WINDOW`, `MAX_LEN` and `PROMPT`).

### Tests

`dune test` runs snapshot tests under [tests/](../../tests); every check is a
`diff` against a checked-in `*.expected` file. After an intended change to the
output, review the diff and accept it with `dune promote`.

| Directory | Snapshots |
|---|---|
| `tests/case-studies/` | case-study output (`search.expected`, `file.expected`, `specdec.expected`) and projections (`projections.expected`) |
| `tests/accept/` | small programs for features the case studies miss or use only in a larger program (a minimal `[@multishot]` handler, a two-process effect, a proxy process with `[@via]`, local library calls and type parameters, `[@@@flexible_subtyping]`, the paper's Figure 18): projections, and output of `run.exe` |
| `tests/examples/` | output and projections of `examples/` (the introductory example, the guide's examples, the census examples of §2.6) |
| `tests/reject/` | one mistake per file; the ppx's diagnostics (`diagnostics.expected`) |

The projection and diagnostic snapshots come from `choreff-epp`, which runs
this ppx in-process (`choreff-epp FILE...` prints the projected OCaml, as
`dune describe pp` would; `--errors` prints only `[%ocaml.error]` /
`[@@@ocaml.ppwarning]` nodes, tagged with the definition they occur in). A
change to EPP therefore shows up as a diff in `projections.expected`, and a
change to an error message as a diff in `diagnostics.expected`.

To add a test: drop a file into `tests/reject/` (picked up automatically), or
into `tests/accept/` and add it to that directory's `dune` (library modules and
the `projections.output` rule); then `dune test` and `dune promote`.

### Clients

A client of the ppx needs, in its `dune`:

```
(preprocess (pps choreff_ppx))
(libraries choreff_runtime)
(flags (:standard -rectypes -w -5-27-32-38-39))
```

The runtime has an interface, [runtime.mli](../../runtime/runtime.mli): anything
generated code calls (`select_all`, `census_of`, …) must be declared there, or
clients fail with `Unbound value`, which reads like a ppx bug but is not one.

`-rectypes` is **mandatory**, also for plain-OCaml code that merely calls the
projections: the placeholder value has type `bot = bot -> bot`
([runtime.ml:10](../../runtime/runtime.ml#L10)). The warning suppressions cover
partial applications, unused variables, values, constructors and `rec` flags
that projection routinely produces. Client files also need `open Runtime`,
`open Effect` and `open Effect.Deep` in scope. A caller that discards a
projection returning `bot` must bind it (`let (_ : Runtime.bot) = ...`):
`ignore` on a function type trips warning 5.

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

## Pipeline

`[%%choreff items]` and `let%choreff ...` share one expander,
[choreff_ppx.ml:75](choreff_ppx.ml#L75):

0. Drop every `merlin.*` attribute (`strip_merlin_attributes`). Merlin's parser,
   which ocamllsp runs in editors, adds some (`[@merlin.loc]` on parenthesized
   expressions); the compiler's never does. Without this step the editor shows
   "attribute not allowed" errors that `dune build` does not
   (`tests/accept/editor_attributes.ml`).
1. Strip the leading block attributes, in any order: `[@@@effects_check]` → the
   `effects_check` flag, `[@@@flexible_subtyping]` → the `flexible_subtyping`
   flag (whose default the driver flag `-flexible-subtyping` sets).
2. [`Ast_of_ocaml.deconstruct_choreff_module`](ast_of_ocaml.ml#L752) classifies
   each structure item into `ChoreffDefs | ChoreffEffectDefs | ChoreffADTDefs |
   ChoreffPassthrough`. A `Parse_error` here aborts the **entire block** and
   replaces it with a single `[%%ocaml.error]`.
3. [`Choreo_tc.typecheck_module`](choreo_tc.ml#L1365) folds left over the items,
   threading `topdefs`, `effectdefs` and `adtdefs` so each item sees everything
   declared before it (mirroring OCaml scoping). For `ChoreffDefs`, a `rec` group
   also sees itself.
4. Per definition, [`tc_def`](choreo_tc.ml#L1200) runs TC, then — only if TC found
   no errors — EPP, then [`bindings_of_def`](choreo_tc.ml#L1129) assembles one
   `value_binding` per participant.
5. The resulting `structure_item list` is wrapped in `include struct ... end`
   because a ppxlib structure-item expander may return only one item.

TC and EPP are two separate traversals of the *same in-memory AST*, communicating
through a `(Location.t, tc_annot) Hashtbl.t` created fresh per definition
([choreo_tc.ml:1255](choreo_tc.ml#L1255)).

## Core data structures

**`choreo_ty`** ([choreo_types.ml:33](choreo_types.ml#L33)) tracks *process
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

**`tc_res`** ([choreo_tc.ml:168](choreo_tc.ml#L168)) = `{ expr_ty; mentioned_procs;
raised_effects }`. TC produces no code.

**`tc_env`** ([choreo_tc.ml:52](choreo_tc.ml#L52)) = concrete processes in
scope (`procs`), census parameters (`census_vars`), var types, `topdefs`,
`effectdefs`, `adtdefs`, the `effects_check` and `flexible_subtyping` flags, the
annots table, and an `errors : (Location.t * string) list ref` shared by every
derived environment. `participants env` is `procs @ census_vars`, the order
that fixes projection indices. `procs` holds concrete processes only, on
purpose: an unaudited `List.mem p env.procs` rejects a census by default; use
`in_scope` where a census is legitimate. `empty_env` is a *function* so that
each `tc_def` gets a fresh
`errors` ref; when it was a value, one definition's error was reported again on
every later definition (`tests/reject/error_isolation.ml` guards this).

**`proc_args`** ([ast_of_ocaml.ml](ast_of_ocaml.ml)) = `{ pa_procs; pa_census }`,
the process arguments of a use site; the two fields enforce "concrete before
census" structurally. Parsing yields a `proc_slot list` instead, because a bare
capitalised name denotes a census only if it is *bound* as one:
`resolve_proc_slots ~census_vars` classifies the slots at a use site, and
`split_proc_params` at a binder. `eff_call.eff_proc_args` is a `proc_args`, so
`Eff(C, Rest)` and `Eff(C, [B; D])` are distinct effects.

**`participant`** = `PSProc of string | PSCensus of census_arg`.
`participant_index parts proc` generalises "position of `proc` in the process
list" to census slots, and is the one place projection indices are computed: a
process takes part in a census slot by being a member of a literal set, or by
*being* the census variable.

**`tc_annot`** ([choreo_types.ml:349](choreo_types.ml#L349)) is the TC→EPP
channel: `TCError`, `VarProcs`, `BindTy`, `CondOwner`, `MatchScrut`,
`HandlerScrut`, `HandlerArgTy`. If you add an EPP case that needs type
information, add a variant here rather than re-deriving types in EPP.

**`epp_res`** ([choreo_epp.ml:19](choreo_epp.ml#L19)) = one projected expression
per participant plus `epp_mentioned`, which is recomputed *syntactically* by
checking which projections are not the literal identifier `bottom`
([`make_epp`](choreo_epp.ml#L51)). Anything that emits a non-`bottom` placeholder
therefore silently marks a process as participating.

## Generated-code conventions

Getting these wrong is the usual cause of "the ppx runs but OCaml won't compile
the output".

- **Names.** For a definition `f (P0, P1, ...)`, participant at index `i` gets
  `f_i`. Same scheme for ADT types, ADT constructors and effect constructors
  (`Yield_0`, `Ok_1`, ...). See [`projected_name`](ppx_helpers.ml#L23).
  Indices are positions in the *definition's* participant list, concrete
  processes first, then censuses, so reordering the parameters renames every
  projected binding. A census parameter yields exactly **one** binding, shared
  by every member of the census.
- **Calling convention.** `f_i` takes the channel variables for the *other*
  participants in declaration order, then the value parameters:
  `f_1 (proc_P : process) (target : string)`. A census participant contributes
  `census_<X> : census` instead of `proc_<P> : process`. With a single
  participant the channel list collapses to `()`. Channel variables are named
  `proc_<P>` ([`proc_var`](ppx_helpers.ml#L16)). Use
  [`other_participant_pats`](ppx_helpers.ml#L89) and
  [`other_participant_exps`](ppx_helpers.ml#L54) rather than rebuilding the
  convention by hand, which is how the two sides drift apart.
- **`bottom`.** Sub-expressions a participant does not take part in project to
  `bottom`, and value parameters they do not own are typed `bot` and matched by
  `_`. Callers from plain OCaml must pass `bottom` for those slots — this is why
  the case studies read `find_record_0 "C" bottom`.
- **Effects.** A choreographic effect `Eff` with n participants becomes n
  extension constructors `Eff_i : (procs, args) -> ret t`, where `procs` is the
  tuple of *other* participants' channels (or `unit` when n = 1): `process` for
  a concrete participant, `census` for a census. Handler cases are emitted with
  the guard `when __procs = <expected tuple>`, so the runtime distinguishes
  instances of the same effect at different process sets
  ([choreo_epp.ml:344](choreo_epp.ml#L344)). Because `=` on lists is
  order-sensitive, a `census` value must be canonical (sorted, no duplicates):
  every construction site goes through `Runtime.census_of`.
- **Selection to a census** projects to `select_all census_X "l"` at the
  sender and, at each member, to the *same* `match branch proc_P with ...` as
  for a concrete recipient, so `merge` needs no census case.
- **Non-owners of a branch point** get `merge`d branches
  ([ppx_helpers.ml:142](ppx_helpers.ml#L142)): the two projections must be both
  `bottom`, or both `match (branch proc_P) with ...` from the same `P`, in which
  case case lists are concatenated, provided their labels are disjoint (the
  paper's merge; `tests/reject/duplicate_label.ml`). Anything else is a
  projection-time error telling the user to add `select` (or, for a branch
  point owned by a census, which cannot select, that no other process may take
  part: `merge_hint`). Handler non-owners additionally get the
  merged body wrapped in a self-referential `let rec <cont> _ = ... in <cont> bottom`.

## Dispatch order is a shared invariant

Both [`typecheck_expr`](choreo_tc.ml#L779) and [`epp_expr`](choreo_epp.ml#L96)
dispatch through the same cascade of `deconstruct_*` matchers *in the same order*
before falling through to structural `pexp_desc` cases:

```
[%at P e]  →  com (P,Q) …  →  <topdef> (P,…) …  →  M.f (P) …  →  perform ((Eff(P,…)) …)
           →  (Ctor(P,…)) …  →  select (P,Q) "l"; rest  →  match/handler  →  structural
```

**If you add or reorder a case in one pass you must mirror it in the other.**
They are two long `match … | None ->` chains written in deliberately parallel
shape; keep them aligned so a side-by-side diff stays readable.

Consequences of this order worth remembering:

- [`deconstruct_toplevel_fun`](ast_of_ocaml.ml#L458) matches *any* application
  whose head is a plain identifier and whose first argument parses as a tuple of
  capitalised constructors. So `g (A, B) x` is always read as a choreographic
  call; if `g` is a local variable you get "Top-level function g not found".
- [`deconstruct_local_call`](ast_of_ocaml.ml) matches an application whose
  head is a *qualified* identifier (`List.iter`) and whose first argument is a
  single process: `M.f (P) args` is typechecked and projected exactly as
  `[%at P M.f] args`. Unqualified heads stay with `deconstruct_toplevel_fun`.
- Applying a value of type `TyAt p` (a local function, e.g. `[%at S List.iter]`)
  is a case of `tc_apply`: each argument's *type* must involve only `p`, and
  the result is `TyAt p`. EPP needs no special case, since `epp_apply` already
  emits `f_p arg_p` at `p` and `bottom` elsewhere.
- `select` is only recognised as the left half of a `Pexp_sequence`. A bare
  `select (P, Q) "l"` falls through to structural application and fails with
  "Unbound variable: select".
- A `[@at P]` attribute on an expression is handled by the same
  `deconstruct_at_ext` as `[%at P e]` ([ast_of_ocaml.ml:402](ast_of_ocaml.ml#L402)),
  so `1 [@at P]` and `[%at P 1]` are equivalent.

## Error reporting: two mechanisms, different blast radius

- **`make_error_res ~loc env msg`** ([choreo_tc.ml:192](choreo_tc.ml#L192)) —
  the localized path. Writes a `TCError` annotation, pushes onto `env.errors`,
  and returns a `tc_res` typed `TyAt "_error"` so enclosing forms can propagate
  rather than cascade. Prefer this.
- **`type_error fmt`** ([choreo_types.ml:28](choreo_types.ml#L28)) — raises
  `Type_error`, caught by `tc_def`, which discards the whole definition and emits
  `error_bindings_of_def`: correct per-process headers with an `[%ocaml.error]`
  body. Use only for malformed declarations (bad parameter annotation, undeclared
  process in a signature) where no meaningful `tc_res` exists.

`tc_def` skips EPP entirely whenever `env.errors` is non-empty and reports the
*first* error found (errors are pushed on the front, so it takes the last
element): later errors are often consequences of it, e.g. a `let` whose
right-hand side failed leaves its variable unbound, giving "Unbound variable"
further down (`tests/reject/unlocated_constant.ml` guards this). The user sees
one error per definition per compile.

## Non-choreographic items inside a block

Items that are not choreographic definitions — a plain `type`, an `open`, an
ordinary `let` — become `ChoreffPassthrough` and are emitted **verbatim**,
preceded by a floating `[@@@ocaml.ppwarning]` located on the item itself.
They are not typechecked or projected, but they are usable by the rest of the
program.

Whether a `let` group is choreographic at all is decided by
[`vb_looks_choreographic`](ast_of_ocaml.ml#L673): a binding counts as
choreographic iff its first parameter parses as a process list (`(A, B)` or
`A`). This is what separates "ordinary OCaml sharing the block" from "a
choreographic definition that is malformed in some other way" — the latter
still gets its precise `Parse_error` (missing return annotation, and so on)
rather than being silently waved through. A group counts as choreographic if
*any* of its `and`-bindings does, so errors in siblings still surface.

The consequence to remember: a definition that forgets its process list
entirely is passed through rather than rejected, and the resulting failure is a
downstream OCaml error (`Unbound value com`). The warning on that line is the
clue, and its text names the missing process-parameter list for exactly this
reason.

Warning 22 is fatal under dune's dev profile, so a block containing passthrough
items needs `-w -22` in the consuming `dune` stanza (or `--profile release`) to
build.

## Effect checking

Off by default; enabled per block by making `[@@@effects_check]` the first item.
When on:

- `let [@effects [Eff(P, Q); ...]] f (P, Q) ... = ...` declares the effect set.
  The declared set lands on the **innermost** arrow of the curried signature
  ([`def_signature`](choreo_tc.ml#L1103)); zero-parameter (deferred) definitions
  instead store it in the third component of the `topdefs` entry and raise it at
  invocation time ([`tc_toplevel_fun`](choreo_tc.ml#L556)).
- `tc_def` verifies `res.raised_effects ⊆ def.def_effects` and errors listing the
  undeclared ones.
- Handler matches subtract handled effects from the body's set
  ([`tc_handler_match`](choreo_tc.ml#L655)).
- Effects whose process-argument count differs from the definition's participant
  count are flagged "unhandleable" with a `ppwarning` on the projected binding
  ([choreo_tc.ml:1153](choreo_tc.ml#L1153)).
- Plain OCaml can call a choreographic function it is handed — a free
  variable of `[%at P e]`, or an argument of a local function (`List.iter(S)
  f xs`). The ppx cannot see those calls, so `tc_at_ext` and the `TyAt` case
  of `tc_apply` add the effects in that value's type (`latent_effects`) to the
  raised set.

When `effects_check = false`, every effect set is forced to `[]` and
`is_subtype` / `least_common_supertype` skip the effect comparison — so a program
that typechecks without the flag may fail with it.

## Subtyping

`is_subtype`, `least_common_supertype` and `greatest_common_subtype` take
`~flexible`; in `choreo_tc.ml` always go through `subtype env` / `lub env`,
which pass the block's settings. Only arrows have proper subtypes.

- **Strict (default, the paper's rule):** the two arrows must have equal
  `mentioned_procs_of_ty`, i.e. the same pn(τ). The effect set may still grow,
  but only by effects whose processes the arrow already mentions.
- **Flexible (`[@@@flexible_subtyping]`):** the supertype may mention more
  processes (`pn(τ₁) ⊆ pn(τ₂)`).

`mentioned_procs_of_ty` includes the processes of an arrow's effects, as the
paper's pn does. For inferred lambda types this changes nothing (performing an
effect mentions its processes in the body, so they are already proxies); it
matters for declared arrow types carrying `[@effects ...]`.

## Handler matches

The trickiest form; both passes special-case it.

- A `match` is a handler match iff at least one case is
  `| effect (Eff arg), k [@procs (P, ...)] [@multishot]? -> body`
  ([`deconstruct_match_with`](ast_of_ocaml.ml#L534)). At least one ordinary
  pattern case (the return clause) is required.
- **Every branch's `[@procs ...]` must contain `body_res.mentioned_procs`**,
  and all branches must use the same continuation name, except branches that
  write `_` (parsed as `wildcard_cont`; `common_cont_name` picks the shared
  name, which processes outside the scrutinee use for their recursive
  wrapper). 
  Containment is the invariant EPP relies on: 
  if this invariant is broken, a process
  involved in the scrutinee but absent from the handler would keep running the
  body while the others jumped to the handler — a deadlock.
- TC runs the handler branches **twice**, through one helper `tc_handle_cases
  ~refine` ([choreo_tc.ml:961](choreo_tc.ml#L961)): the first pass
  (`~refine:None`) computes the handler's own result so the second
  (`~refine:(Some initial_res)`) can give the continuation variable its real
  type `TyFun (eff_ret, mentioned_procs, unhandled_effects, ret_ty)`. Only the
  refining pass writes the `HandlerArgTy` annotation.
- Censuses are restricted to what [census.md](census.md) lists: not in a
  signature type, not a `com` endpoint, not a `select` *sender*, not in an ADT,
  and never a definition's only parameter. Each restriction has its own error
  message and a test in `tests/reject/census_*.ml`; to relax one, change it
  there rather than by deleting a check.
- `[@multishot]` projects the continuation as `continue (clone_continuation
  __cont) __arg` — the clone happens *inside* the lambda, so each call clones
  afresh and leaves `__cont` intact. `clone_continuation` is re-exported from
  `Runtime` ([runtime.ml](../../runtime/runtime.ml)) as
  `Multicont.Deep.clone_continuation`, so a client needs no dependency beyond
  `choreff_runtime`. Without the attribute a second resume raises
  `Continuation_already_resumed`, as OCaml's continuations are linear.

## Recipe: adding a new expression form

1. If it has bespoke syntax, add a `deconstruct_*` matcher to `ast_of_ocaml.ml`
   returning an option; keep it total (`~on_error:(fun () -> None)`).
2. Add a `tc_<form>` helper in the "Per-case helpers" section of `choreo_tc.ml`
   that takes already-computed `tc_res` values for subexpressions and returns the
   `tc_res` for the whole form. Recursion stays in `typecheck_expr`.
3. Wire it into `typecheck_expr`'s cascade at the right position; if EPP will
   need type information, define a `tc_annot` variant and write it here.
4. Mirror the case in `epp_expr` **at the same position in the cascade**.
5. Add a program using the form to `tests/accept/` (and, if it can be misused,
   one to `tests/reject/`); run `dune test`, review the diffs, `dune promote`.

## Known rough edges

- `Pexp_let (Recursive, …)`, `function | … -> …`, labelled/optional parameters,
  and record patterns in choreographic ADTs are all rejected.
- Effect constructors with type parameters (`Yield : ('a [@at S]) -> ...`) are
  not supported; type parameters are supported on choreographic ADTs
  (`adt_type_params`, copied to every projected declaration) and anywhere a
  located type is written (`'a [@at P]`).
- Curried application where fewer arguments are supplied than parameters is a
  standing `TODO` in [`tc_apply`](choreo_tc.ml#L417).
- Recursive choreographic ADTs parse and project but correctness is not
  established (per [syntax.md](syntax.md)).
- `merge` drops wildcard cases from the left branch when concatenating
  ([ppx_helpers.ml:161](ppx_helpers.ml#L161)) — deliberate, but surprising if you
  are chasing a missing branch in generated code.
