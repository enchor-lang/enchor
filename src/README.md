# EnChor: OCaml implementation

This part of the repository implements EnChor as an extension of OCaml 5. A ppx
rewriter typechecks choreographies written inside ordinary `.ml` files and
projects each one into a separate OCaml program per process (endpoint
projection, EPP). The projected programs talk to each other through a small
runtime library. Each process runs in its own OCaml Domain.

The implementation covers the paper's introductory example and its three case
studies. It is independent of the Lean formalization in `formal/`.

## Building

Requirements: OCaml ≥ 5.3, dune ≥ 3.0, ppxlib ≥ 0.38 and multicont ≥ 1.0.3.
The tested versions are OCaml 5.4.1, dune 3.21.1, ppxlib 0.38.0 and multicont
1.0.3. With Nix, `nix develop` at the repository root provides all of them.
With opam:

```sh
opam switch create enchor 5.4.1
opam install dune ppxlib multicont
```

For errors shown as you type in an editor, also install `ocaml-lsp-server`
(`nix develop` has it).

Then, from the repository root:

```sh
dune build      # the ppx, the runtime, the case studies and the tests
dune test       # every test; prints nothing when all pass
```

Both commands should finish without output.

## The introductory example

[`examples/bookseller/bookseller.ml`](../examples/bookseller/bookseller.ml) is
the book-selling choreography of the paper's Section 2 (Figure 1), and
[`examples/bookseller/main.ml`](../examples/bookseller/main.ml) its driver. A
buyer `B` orders a book from a seller `S` and first transfers its budget to a
bank `K`. If the book is out of stock or over budget, `B` or `S` performs the
effect `Abort(B, S)`, and the handler tells `K` to refund the budget; otherwise
`K` settles the payment. `K` takes no part in the handled transaction, only in
the handler. The bank's wallet starts at 1000 for every order.

```console
$ dune exec examples/bookseller/main.exe
"Types and Programming Languages" with budget 100: shipped, wallet 1000 -> 910
"Practical Foundations" with budget 100: aborted, wallet 1000 -> 1000
"The Art of Computer Programming" with budget 300: aborted, wallet 1000 -> 1000
$ dune exec examples/bookseller/main.exe -- "Practical Foundations" 150
"Practical Foundations" with budget 150: shipped, wallet 1000 -> 880
```

Its projections (`dune exec enchor-epp -- examples/bookseller/bookseller.ml`)
correspond to the local programs of Figure 1 (lines 29–73): `bookseller_0`,
`bookseller_1` and `bookseller_2` are the buyer, the seller and the bank. The
bank's projection is the general form for a peripheral process, a recursive
function (`let rec _k _ = match branch proc_B with ...`), where Figure 1 shows
the simplified single `recv` described in §2.5. The comment at the top of
`bookseller.ml` lists where the code differs from Figure 1.

## Census polymorphism (§2.6)

[`examples/census/`](../examples/census) shows the limited census polymorphism
of §2.6 and §8. A census parameter, written in brackets where it is declared
(`[@procs (A, [C])]`, `let f (C, [Ws])`), stands for a set of any number of
processes; at a use site it is written bare (`select (C, Ws) "l"`), or
instantiated with a literal set (`f (C, [W1; W2])`).

- [`bookseller_census.ml`](../examples/census/bookseller_census.ml) is the
  §2.6 version of Figure 1: the effect is `Abort : ... [@procs (A, [C])]`,
  raised and handled at `Abort(B, [S])`, the paper's `Abort(B | {S})`. As §2.6
  says, its projections are those of `examples/bookseller/bookseller.ml`, except
  that the effect constructors carry a census where they carried a process.
- [`notify.ml`](../examples/census/notify.ml) has a coordinator select to,
  and raise an effect with, a census of workers, whose size the driver chooses
  at run time.

```console
$ dune exec examples/census/main.exe
```

The supported positions are those §2.6 lists: top-level definitions (and effect
signatures), calls, local computations (`[%at Ws e]`, run at every member),
handlers, raise sites and `select` targets. A census may not appear in the type
of a definition's parameters or result or of an effect's argument or result,
send a selection, be an endpoint of `com`, or appear in a choreographic data
type, and there are no subset or membership constraints. A census parameter
projects to a single binding shared by all its members.
[`ppx/census.md`](ppx/census.md) has the design, and
[`ppx/syntax.md`](ppx/syntax.md#census-parameters) the syntax.

## The case studies

| Paper | Choreography | Driver |
|---|---|---|
| Case Study 1 (§9.1, Figure 13): Inversion of Control | [`case-studies/search/search.ml`](../case-studies/search/search.ml) | [`case-studies/search/main.ml`](../case-studies/search/main.ml) |
| Case Study 2 (§9.2, Figure 14): Exception Propagation | [`case-studies/file/file.ml`](../case-studies/file/file.ml) | [`case-studies/file/main.ml`](../case-studies/file/main.ml) |
| Case Study 3 (§9.3, Figure 15): Speculation with Rollback | [`case-studies/specdec/specdec.ml`](../case-studies/specdec/specdec.ml) | [`case-studies/specdec/main.ml`](../case-studies/specdec/main.ml) |

Each choreography file contains the case study's `[%%enchor ...]` block,
as in the figure; the comment at the top of the file says what the figure
omits. Figure 18 (§B.1), which shows the surface syntax, is
[`tests/accept/bookseller_simple.ml`](../tests/accept/bookseller_simple.ml).
Its driver is plain OCaml: it starts one Domain per process and runs that
process's projection.

**Case Study 1.** A server `S` performs the effect `Yield(S)` for each record
in a database (`Record 0` to `Record 9`). The handler in `find_record` sends
each record to the client `C`, which either stops the search, returning
`true`, or resumes it. `find_record` returns `false` if no record matches, and
the driver prints the result.

```console
$ dune exec case-studies/search/main.exe
Found record: Record 5
Record not found
$ dune exec case-studies/search/main.exe -- "Record 2" "Record 77"
Found record: Record 2
Record not found
```

With no arguments, the driver searches for `Record 5` and `Record 10`.

**Case Study 2.** A client `C` checks with a server `S` that a path exists,
then reads the file. `print_file` passes failures back by hand through a
choreographic `result` type. `print_file2` raises them as the effect
`Error(C, S)` and handles them in one place. The server accepts only
`/valid/path`.

```console
$ dune exec case-studies/file/main.exe
print_file  /valid/path: File content
print_file  /invalid/path: File does not exist
print_file2 /valid/path: File content
print_file2 /invalid/path: File does not exist
```

Pass paths as arguments to try others. The two versions behave the same on
every path.

**Case Study 3.** Speculative decoding: a device `D` runs a small draft model
and a server `T` runs a large target model, both greedy n-gram models over a
tiny corpus. `generate` is a plain decoding loop at `D` that performs
`Next(D)` for each drafted token. `speculate` handles `Next` at `D` alone in a
`[@multishot]` handler case: it lets the drafter run ahead and performs
`Check(D)` at the end of each window of 4 tokens. If `T` rejects a token, the
handler resumes the continuation at that position a second time, with `T`'s
token. `decode` handles `Check` by sending the text to `T`, which verifies the
last window. `T` prints each window it verifies. The driver then compares the
result with what the target model produces on its own.

```console
$ dune exec case-studies/specdec/main.exe
  T: verify sat on                       accept
  T: verify the cat sat on               reject "cat" at 5, use "mat"
  T: verify the mat . the                accept
  T: verify cat sat on the               accept
  T: verify cat sat on the               reject "cat" at 12, use "mat"
  T: verify mat . the cat                accept
  T: verify sat on the cat               reject "cat" at 19, use "mat"
result:      the cat sat on the mat . the cat sat on the mat . the cat sat on the mat
target only: the cat sat on the mat . the cat sat on the mat . the cat sat on the mat
draft only:  the cat sat on the cat sat on the cat sat on the cat sat on the cat sat on
same text as the target alone; 18 tokens with 7 target-model passes (one per window, instead of one per token)
(the 7 passes checked 21 positions in all)
```

The environment variables `WINDOW`, `MAX_LEN` and `PROMPT` change the window
size, the length of the text in words (default 20) and the prompt (default
`the cat`), as in `WINDOW=3 PROMPT="a dog" dune exec
case-studies/specdec/main.exe`. The prompt should use words from the corpus
in `specdec.ml`. In the projection, `decode_1` (the code at `T`) is a loop that
answers one `check` per window until `D` selects `done`.

## Inspecting the projected code

`enchor-epp` prints the OCaml code that the ppx generates from a file: the file
with each `[%%enchor ...]` block replaced by its projection. This is the code
the OCaml compiler then compiles. Run it from the repository root:

```sh
dune exec enchor-epp -- case-studies/search/search.ml             # print it
dune exec enchor-epp -- -o search_epp.ml case-studies/search/search.ml  # save it
dune exec enchor-epp -- --errors my_choreography.ml              # only the errors
```

It works on any `.ml` file, including one outside the project. The file is not
compiled, and it needs no `dune` file of its own. If the ppx rejects a
definition, the projection contains `[%ocaml.error "..."]` in its place;
`--errors` lists just those errors and the ppx's warnings. A syntax error is
reported as the OCaml compiler reports it. The exit status is 1 if there is
any error.

A definition `find_record (S, C)` becomes one OCaml function per process:
`find_record_0` for `S` and `find_record_1` for `C`. Each takes the names of the
other processes, then the value parameters. Code that a process does not take
part in becomes the placeholder `bottom`.
[`ppx/syntax.md`](ppx/syntax.md#using-the-projected-code) describes these
conventions in detail.

You can also read the projections without building anything: the full
projections of all three case studies are checked in at
[`tests/case-studies/projections.expected`](../tests/case-studies/projections.expected),
those of the introductory example at
[`tests/examples/projections.expected`](../tests/examples/projections.expected),
and `dune test` checks that they are still current. For files inside the dune
project, `dune describe pp FILE.ml` prints the same code, preceded by a
ppx-context header.

## Tests

`dune test` compares outputs with the checked-in `*.expected` files:

| Directory | What is checked |
|---|---|
| [`tests/case-studies/`](../tests/case-studies) | output of all three case studies (on their default inputs and on a few more), and their projections |
| [`tests/examples/`](../tests/examples) | output of the introductory example (on its default orders and one more), and its projections; output and projections of the census examples; output of the guide's examples, starter code and solutions, and projections of its basic examples |
| [`tests/accept/`](../tests/accept) | programs that use features the case studies do not, or use only in a larger program: a minimal `[@multishot]` handler that resumes a continuation twice, an effect involving two processes, handled at both, a function with a proxy process (`[@via]`), constant, `()` and `_` patterns in matches and handler cases, a `merlin.*` attribute such as editors add, library functions called locally with choreographic arguments, type parameters, `[@@@flexible_subtyping]`, and Figure 18. They must be accepted, their projections must compile, and running them must give the expected output |
| [`tests/reject/`](../tests/reject) | programs with one mistake each that the ppx must reject: a missing `select`, communicating a value from the wrong process, a local computation using another process's variable, an undeclared process, an undeclared effect, a handler that leaves out a process, a constant without a location, a function type without its proxy process, `perform` with a `[@procs]` attribute, an effect hidden in a local computation, a local function given another process's value, branches returning functions that involve different processes, two branches selecting the same label, and each census restriction (a census in a type, as a `com` endpoint, as a `select` sender, as a definition's only parameter, overlapping with another argument, owning a branch others take part in). The ppx's error messages are compared |

The projection and error snapshots are produced by `enchor-epp` (see
[Inspecting the projected code](#inspecting-the-projected-code)).

## Writing a choreography

[`../examples/README.md`](../examples/README.md) is a guide to writing your
own choreographies, with small examples and a task to try.
[`ppx/syntax.md`](ppx/syntax.md) describes the surface syntax and how to call
the projected code.

## Paper ↔ code

The ppx follows the paper's two-step structure: first typechecking, then
projection of the well-typed program. The two steps are separate passes over
the same OCaml AST. They communicate through a table of type annotations keyed
by source location (`tc_annot` in `choreo_types.ml`).

| Paper | Code |
|---|---|
| choreographic types `τ` (located values `t@p`, functions with effect sets, data types at processes) | `choreo_ty` in [`ppx/choreo_types.ml`](ppx/choreo_types.ml); a located value `t@p` is `TyAt p`, without `t` |
| subtyping (both sides involve the same processes) | `is_subtype`, `least_common_supertype` in `choreo_types.ml`; `[@@@flexible_subtyping]` relaxes it |
| `pn(τ)` of a type, including the processes of an arrow's effects | `mentioned_procs_of_ty` in `choreo_types.ml` |
| typing judgment `Θ;Γ ⊢ M : τ ∣ ē` | `typecheck_expr` in [`ppx/choreo_tc.ml`](ppx/choreo_tc.ml), with one `tc_*` function per rule (`tc_com`, `tc_select`, `tc_if`, `tc_perform`, `tc_handler_match`, ...) |
| `pn(M)`, the processes involved in `M` | the `mentioned_procs` field of TC results |
| effect sets `ē` and effect signatures `𝔽` | `raised_effects`, the `[@effects ...]` annotation, the `effectdefs` environment |
| endpoint projection `⟦M⟧ₚ` | `epp_expr` in [`ppx/choreo_epp.ml`](ppx/choreo_epp.ml) |
| projection of types, patterns and data types | `project_type`, `project_pattern`, `project_adt_def` in [`ppx/ppx_helpers.ml`](ppx/ppx_helpers.ml) |
| merging of branches at processes that do not decide them | `merge` in `ppx_helpers.ml` |
| `⊥` | `Runtime.bottom`, a value that absorbs every application |
| network communication (send/receive values, select/offer labels) | `send`/`recv`, `select`/`branch` in [`../runtime/runtime.mli`](../runtime/runtime.mli): synchronous, one channel per ordered pair of processes |
| procedure definitions `𝔻`, parameterised by processes and instantiated at each call ([TDef]) | `let f (P, Q) … = …` and calls `f (Q, P) …`; `tc_toplevel_fun` in `choreo_tc.ml` |
| proxy processes `r̄` of a function type `τ →_r̄^ē τ'` | inferred for `fun`; written `[@via [R]]` on a parameter's arrow type (`tests/accept/proxy.ml`) |
| projected procedure definitions `⟦𝔻⟧` | `bindings_of_def` in `choreo_tc.ml`: one OCaml function `f_i` per process |
| census variables (§2.6), not in the calculus | `census_vars` in `tc_env`, `proc_args` and `participant_index` in `ast_of_ocaml.ml`/`ppx_helpers.ml`; see [`ppx/census.md`](ppx/census.md) |

[`ppx/CLAUDE.md`](ppx/CLAUDE.md) is the maintainer's guide to the code: the
module structure, the order in which the passes dispatch on expression forms,
and the conventions of the generated code.

## Differences from the core calculus

- **Base types.** The ppx's type system tracks only the process part of a
  type: for `int@P` it keeps `@P` and drops `int`. The OCaml compiler checks
  the base types after the transformation, when it compiles the projected
  code. A local computation `[%at P e]` may therefore be any OCaml expression.
- **Effect checking is opt-in.** Effect sets are checked only in blocks that
  start with `[@@@effects_check]`; all three case studies do.
- **Subtyping.** By default the ppx uses the paper's subtyping, where a
  function type and its supertype involve the same processes. A block that
  starts with `[@@@flexible_subtyping]` (or the ppx flag `-flexible-subtyping`)
  also lets the supertype involve more processes. The formal results cover
  only the default. No example or case study needs the flexible mode.
- **Local library calls.** An OCaml function can be applied to choreographic
  arguments at one process `P`, as `List.iter (S) f xs` or
  `[%at S List.iter] f xs`, provided every argument's type involves only `P`
  (Figure 13 uses this). The calculus has no counterpart; it is sound for the
  same reason as `[%at P e]`: a value whose type involves only `P` projects to
  `⊥` at every other process.
- **Type parameters.** Located types may be any OCaml type (`'a [@at P]`,
  `int list [@at P]`), and choreographic data types may have OCaml type
  parameters (`'a result`, Figure 14). These concern only base types, which
  the calculus leaves out (it has only `Bool`).
- **Multi-shot continuations.** Continuations are one-shot, as in OCaml, unless
  the handler case is marked `[@multishot]`, as in Case Study 3. Such a case
  copies the continuation (using the `multicont` library) before each
  resumption. The ppx does not
  check that a one-shot continuation is called at most once: a second call
  fails at run time.
- **Census polymorphism.** As in §2.6, the calculus has none; the ppx
  projects a census parameter like a process parameter, to one binding shared
  by the census's members (see [above](#census-polymorphism-26)).
- **Not supported:** local recursive `let`, `function | ...`, labelled and
  optional parameters, partial application of choreographic definitions,
  records in choreographic data types, and type parameters on effect
  constructors. Recursive data types are accepted, but their projection is not
  validated.

## Layout

```
src/ppx/              the ppx rewriter
  enchor_ppx.ml        registration with ppxlib; entry point for [%%enchor ...]
  ast_of_ocaml.ml       front end: recognises choreographic syntax in the OCaml AST
  choreo_types.ml       choreographic types, subtyping, the TC → EPP annotation table
  choreo_tc.ml          typechecking, and the driver for a whole block
  choreo_epp.ml         endpoint projection
  ppx_helpers.ml        projection of types and patterns, merging, naming
  syntax.md             surface syntax
  census.md             design of census polymorphism
src/bin/enchor_epp.ml enchor-epp: prints the projection of a file, or its errors
runtime/              enchor_runtime: Domains, channels, send/recv, select/branch
examples/bookseller/  the paper's introductory example
examples/census/      census polymorphism (§2.6)
examples/README.md    guide to writing choreographies (examples/basics, starter, solution)
case-studies/         the paper's case studies
tests/                snapshot tests (dune test)
```
