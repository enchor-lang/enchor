# Choreff surface syntax

Choreff is embedded in OCaml 5 as a ppx. Choreographic code is ordinary OCaml
syntax plus a few attributes (`[@at P]`, `[@procs ...]`, `[@effects ...]`) and
a few function-call idioms (`com`, `select`, `perform`) that the ppx recognises.
This document describes what may appear inside a choreography and how to call
the projected code from plain OCaml. For complete programs, see the paper's
introductory example (`examples/bookseller/bookseller.ml`), the case studies
(`case-studies/search/search.ml`, `case-studies/file/file.ml`) and the tests
(`tests/accept/`).

Throughout, *process names* are capitalised identifiers (`P`, `Q`, `Alice`).
They name roles, not running processes: each definition binds its own, and they
are instantiated at every call.

## Blocks

Choreographic code lives in a `[%%choreff ...]` block inside an ordinary `.ml`
file:

```ocaml
open Runtime
open Effect
open Effect.Deep

[%%choreff
[@@@effects_check]          (* optional; must be the first item *)

type _ Effect.t += ...      (* choreographic effects *)
type [@procs (A, B)] t = ...  (* choreographic data types *)
let f (P, Q) ... = ...      (* choreographic definitions *)
]
```

The ppx typechecks the block and replaces it with the projected OCaml code
(see [Using the projected code](#using-the-projected-code)). Items are checked
in order, and each item sees only the items before it, as in OCaml. A single
definition can also be written as `let%choreff f (P, Q) ... = ...`.

The three `open`s are needed because the projected code calls `send`, `recv`,
`select` and `branch` from `Runtime` and uses OCaml's effect primitives.

**Effect checking.** If the block starts with `[@@@effects_check]`, every
definition must declare the effects it may perform (see
[Effects](#effects)), and handled effects are checked. Without it, effect
annotations are ignored.

**Other items.** An item that is not a choreographic definition, effect or
data type (an `open`, a plain `type`, an ordinary `let`) is copied to the output
unchanged. The ppx flags it with a warning, because a definition that only
*forgot* its process list ends up here too. Under dune's default profile this
warning is an error, so blocks that mix in plain OCaml need `-w -22`. Plain
OCaml helpers are usually best defined outside the block, as `found` and
`not_found` are in `case-studies/search/search.ml`.

## Types

Choreographic types record *where* a value lives. The base types themselves are
checked by OCaml after projection.

| Syntax | Meaning |
|---|---|
| `int [@at P]` | an `int` located at `P` |
| `(int [@at P]) * (string [@at Q])` | a tuple whose components live at different processes |
| `(t1 -> t2)` | a choreographic function; its argument and result types are annotated as above |
| `(t1 -> t2) [@effects [Eff(P); ...]]` | a function that may perform the listed effects |
| `(t1 -> t2) [@via [R; S]]` | a function whose body also involves `R` and `S`, which appear in neither `t1` nor `t2` |
| `t [@procs (P, Q)]` | the choreographic data type `t` instantiated at `P` and `Q` |

Every value-carrying type in a choreography needs one of these annotations.
A located type must be a type constructor without parameters (`int`, `string`,
`M.t`, or a type you define). `int list [@at P]` is rejected, so define
`type int_list = int list` outside the block and use `int_list [@at P]`.

## Definitions

```ocaml
let rec iter (S) (f : (string [@at S]) -> (unit [@at S])) (records : string_list [@at S]) : unit [@at S] =
  ...
```

- The first parameter is the definition's **process list**, `(P, Q, ...)`, or a
  single name, `(P)`. Every process the body involves must be listed.
- The value parameters follow. Each one is a variable with a type annotation:
  `(x : int [@at P])`. Labelled, optional and pattern parameters are not
  supported.
- The return type annotation is mandatory.
- `[@effects ...]` after `let` declares the effects the definition may perform.
  It is checked only under `[@@@effects_check]`. Write `[@effects Eff(P)]` for
  one effect, or `[@effects [Eff1(P); Eff2(P, Q)]]` for several.
- `let rec ... and ...` defines mutually recursive choreographies.

A definition is always a function of its process list. A definition with no
value parameters, such as `search_db (S)`, is therefore evaluated when it is
called, not when it is defined.

### Calling a definition

```ocaml
iter (S) f [%at S (List.tl records)]
sum_to (W, L) [%at W (n - 1)]
program (B, A) x            (* roles can be swapped at a recursive call *)
```

The process arguments must be processes of the enclosing definition. They are
substituted for the callee's process parameters, so a call may permute them.
Any application whose head is an identifier and whose first argument is a
tuple of capitalised names is read as such a call.

## Expressions

| Syntax | Meaning |
|---|---|
| `[%at P e]` or `e [@at P]` | evaluate the plain OCaml expression `e` at `P` |
| `com (P, Q) e` | send the value of `e` (located at `P`) to `Q`; the result is located at `Q` |
| `select (P, Q) "l"; rest` | `P` tells `Q` it chose branch `"l"`, then both continue with `rest` |
| `f (P, ...) e1 ... en` | call a choreographic definition (above) |
| `perform ((Eff(P, ...)) e)` | perform a choreographic effect |
| `(Ctor(P, ...)) e`, `(Ctor(P, ...))` | build a value of a choreographic data type |
| `match e with ...` | pattern matching (on variables, `_`, tuples, constants, `()` and data constructors), or an effect handler |
| `if c then e1 else e2` | branch on a condition `c` located at one process |
| `let x = e1 in e2`, `let (x, y) = e1 in e2` | binding, including tuple patterns |
| `fun (x : t) -> e`, `e1 e2` | choreographic functions and their application |
| `(e1, e2)`, `e1; e2` | tuples and sequencing |

**Local computation.** Inside `[%at P e]`, `e` is plain OCaml, run only at `P`.
It may use choreographic variables located at `P`, plus any OCaml value in
scope outside the choreography (`Printf.printf`, helper functions, ...). Using
a variable located at another process is an error. Constants must be located
explicitly: `1 [@at P]`, `() [@at P]`, `[%at P "text"]`.

**Branching and knowledge of choice.** A condition `if c then ...` (or a
`match` on a located value) is decided by the process `P` that holds `c`. Every
other process whose behaviour differs between the branches must be told which
branch was taken, using `select (P, Q) "label"` at the start of each branch:

```ocaml
if [%at C (record_C = target)] then
  (select (C, S) "found"; [%at C true])
else
  (select (C, S) "continue"; cont (() [@at S]))
```

If a process's projections of the two branches differ and it receives no
`select`, projection fails with "cannot merge branches".
`select` is only recognised in sequence position, `select (P, Q) "l"; rest`.

## Effects

Effects are declared by extending `Effect.t`, with process parameters attached
to each constructor:

```ocaml
type _ Effect.t += Yield : (string [@at A]) -> (unit [@at A]) t [@procs A]
type _ Effect.t += Log : (string [@at P]) -> (unit [@at P]) t [@procs (P, Q)]
```

The argument and result types are located at the effect's process parameters.
An instance of the effect names concrete processes: `Yield(P)`, `Log(W, L)`.

**Performing.** `perform ((Yield(P)) record)`. The effect instance must be in
the enclosing definition's `[@effects ...]` set when effect checking is on.
The processes go on the constructor; the form `perform (Yield record) [@procs P]`
is rejected.

**Handling.** A `match` with at least one `effect` case is a handler:

```ocaml
match search_db (S) with
| effect (Yield record), cont [@procs S] ->
    ... cont (() [@at S]) ...
| v -> ...
```

- `[@procs (P, ...)]` gives the processes at which the handler runs. They must
  include every process involved in the handled expression. Otherwise a process
  could keep running the body while the others jump to the handler. All `effect`
  cases of one `match` use the same continuation name, except those that write
  `_`.
- The effect's argument is matched by a pattern, as above. If a case does not
  use the continuation, write `_` for it:
  `| effect (Abort ()), _ [@procs (B, S)] -> ...`.
- At least one ordinary case (the return case) is required.
- The continuation is called like a choreographic function, with a value of the
  effect's result type. It may be called at most once, unless the case is marked
  `[@multishot]` (`| effect (Flip _), k [@procs P] [@multishot] -> ...`), which
  copies the continuation before each resumption (see `tests/accept/multishot.ml`).
  The ppx does not check this: without `[@multishot]`, a second call is accepted
  and fails at run time with OCaml's `Continuation_already_resumed`.
- Handled effect instances are removed from the expression's effect set. The
  rest must be declared by the enclosing definition.

## Choreographic data types

```ocaml
type [@procs (A, B)] result = Ok of (string [@at A]) | Error of (string [@at A])
```

A variant type with process parameters. Constructors are applied to concrete
processes, `(Ok(C, S)) ("File exists\n" [@at C])`, or `(Nil(P))` without data.
Patterns use the bare constructor: `match r with Ok x -> ... | Error e -> ...`.
The type is written `result [@procs (C, S)]`. Recursive data types are accepted,
but their projection is not validated. Record constructors are not supported.

## Using the projected code

For each definition `f (P0, P1, ...)`, the ppx generates one OCaml function per
process: `f_0` for `P0`, `f_1` for `P1`, and so on, by position in the process
list. Effects and constructors are renamed the same way (`Yield_0`, `Ok_1`).
Inspect the generated code with `dune describe pp file.ml`.

`f_i` takes:

1. the names of the *other* processes, in process-list order (`()` if `f` has
   only one process), then
2. the value parameters. A parameter located at another process is a
   placeholder: pass `Runtime.bottom`.

It returns its part of the result, or `Runtime.bottom` if the result is located
elsewhere. To run a choreography, start every projection in its own Domain:

```ocaml
let () =
  Runtime.setup [ "S"; "C" ];
  Runtime.run "S" (fun () -> let (_ : Runtime.bot) = Search.find_record_0 "C" Runtime.bottom in ());
  Runtime.run "C" (fun () -> ignore (Search.find_record_1 "S" "Record 5"));
  Runtime.wait_all ()
```

The process names given to `setup` and `run` must match the names passed to
the projections. Communication is synchronous: `com` and `select` block until
the receiver takes the message.

## Build setup

A library or executable containing choreographies needs:

```
(preprocess (pps choreff_ppx))
(libraries choreff_runtime)
(flags (:standard -rectypes -w -5-27-32-38-39))
```

`-rectypes` is required because the placeholder type is `bot = bot -> bot`. The
warnings disabled are ones the projected code routinely triggers: partial
application, and unused variables, values, constructors and `rec` flags. Code
that calls the projections, such as a driver, needs `-rectypes` too.

## Limitations

- Not supported: `let rec` inside expressions, `function | ...`, labelled and
  optional parameters, record types in choreographic data types, type
  parameters on choreographic data types (`type [@procs (A, B)] 'a result`),
  and partial application of choreographic definitions.
- Outside `[%at P ...]`, choreographic code calls only choreographic
  definitions, choreographic functions and continuations. An OCaml library
  function such as `List.iter` cannot be applied to a choreographic function;
  write a recursive choreographic definition instead, as
  `case-studies/search/search.ml` does.
- The ppx reports only the first error in each definition, so fixing an error may
  reveal another.
