# Choreff surface syntax

Choreff is embedded in OCaml 5 as a ppx. Choreographic code is ordinary OCaml
syntax plus a few attributes (`[@at P]`, `[@procs ...]`, `[@effects ...]`) and
a few function-call idioms (`com`, `select`, `perform`) that the ppx recognises.
This document describes what may appear inside a choreography and how to call
the projected code from plain OCaml. For complete programs, see the paper's
introductory example (`examples/bookseller/bookseller.ml`), the case studies
(`case-studies/search/search.ml`, `case-studies/file/file.ml`,
`case-studies/specdec/specdec.ml`) and the tests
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
[@@@effects_check]          (* optional; must come first *)
[@@@flexible_subtyping]     (* optional; must come first *)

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

**Subtyping.** A function type may be used where a function type that may
raise more effects is expected. By default, as in the paper, both function
types must involve exactly the same processes, so an `if` cannot return a
function that involves `B` from one branch and a function that does not from
the other (`tests/reject/strict_subtyping.ml`). If the block starts with
`[@@@flexible_subtyping]`, or the ppx is run with `-flexible-subtyping`
(`(preprocess (pps choreff_ppx -- -flexible-subtyping))`), a function type may
also be used where one involving more processes is expected
(`tests/accept/flexible_subtyping.ml`). The formal results cover only the
default.

**Other items.** An item that is not a choreographic definition, effect or
data type (an `open`, a plain `type`, an ordinary `let`) is copied to the output
unchanged. The ppx flags it with a warning, because a definition that only
*forgot* its process list ends up here too. Under dune's default profile this
warning is an error, so blocks that mix in plain OCaml need `-w -22`. Plain
OCaml helpers are usually best defined outside the block, as `check_inventory`
and `get_price` are in `examples/bookseller/bookseller.ml`.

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
| `t [@procs (P, Q)]`, `int t [@procs (P, Q)]` | the choreographic data type `t` instantiated at `P` and `Q` (with OCaml type arguments if `t` has type parameters) |

Every value-carrying type in a choreography needs one of these annotations.
A located type can be any OCaml type that is not an arrow or a tuple:
`int [@at P]`, `int list [@at P]`, `M.t [@at P]`, or a type variable,
`'a [@at P]`.

## Definitions

```ocaml
let rec iter (S) (f : (string [@at S]) -> (unit [@at S])) (records : string list [@at S]) : unit [@at S] =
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
| `M.f (P) e1 ... en`, `[%at P f] e1 ... en` | call the OCaml function `M.f` (or `f`) locally at `P` (below) |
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

A choreographic function in scope whose type involves only `P` counts as a
variable located at `P`, so local code may call it:

```ocaml
let f = fun (record : string [@at S]) -> perform ((Yield(S)) record) in
[%at S (List.iter f records)]
```

Under `[@@@effects_check]`, the effects such a function may perform count as
performed by `[%at P e]`.

**Local library calls.** An OCaml function can also be applied directly to
choreographic arguments, as a function located at one process: `M.f (P) e1 ...
en`, for a qualified name `M.f`, is short for `[%at P M.f] e1 ... en`. For an
unqualified name, write `[%at P f] e1 ... en` or qualify it (`Stdlib.f (P)`);
`f (P)` alone is a call to a choreographic definition.

```ocaml
List.iter (S)
  (fun (record : string [@at S]) -> perform ((Yield(S)) record))
  (all_records (S) (() [@at S]))
```

Only `P` runs the call. Each argument `ei` is an ordinary choreographic
expression, which other processes may take part in (`String.length (P) (com
(Q, P) s)`), but its *type* must involve only `P`: a value at `P`, or a
choreographic function that involves no other process. The result is located
at `P`. Under `[@@@effects_check]`, the effects of a function argument count as
performed by the call, since `M.f` may call it.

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
  copies the continuation before each resumption (see `tests/accept/multishot.ml`
  and Case Study 3, `case-studies/specdec/specdec.ml`).
  The ppx does not check this: without `[@multishot]`, a second call is accepted
  and fails at run time with OCaml's `Continuation_already_resumed`.
- Handled effect instances are removed from the expression's effect set. The
  rest must be declared by the enclosing definition.

## Choreographic data types

```ocaml
type [@procs (A, B)] 'a result = Ok of ('a [@at A]) | Error of (string [@at A])
```

A variant type with process parameters. Constructors are applied to concrete
processes, `(Ok(C, S)) ("File exists\n" [@at C])`, or `(Nil(P))` without data.
Patterns use the bare constructor: `match r with Ok x -> ... | Error e -> ...`.
The type is written `string result [@procs (C, S)]`; OCaml type parameters,
like `'a` here, are only for base types. Recursive data types are accepted,
but their projection is not validated. Record constructors are not supported.

## Census parameters

A *census* is a set of processes that a definition or an effect takes as one
parameter (the census polymorphism of the paper's §2.6), so that one
choreography serves any number of processes that all do the same thing. The
design is in [census.md](census.md); `examples/census/` has two examples.

**Brackets mark a census.** Where it is declared, in a definition's process
list or an effect's `[@procs ...]`, `[X]` makes `X` a census parameter:

```ocaml
type _ Effect.t += Reject : (string [@at C]) -> (unit [@at C]) t [@procs (C, [Ws])]

let [@effects [Reject (C, Ws)]] notify (C, [Ws]) (ok : bool [@at C]) : unit [@at C] = ...
```

Where it is used, in a call, a `select`, a `perform`, a handler's `[@procs ...]`
or an `[@effects ...]` entry, a census parameter in scope is written bare, and
a bracketed list of processes is a literal set:

```ocaml
select (C, Ws) "reject";                        (* the census Ws *)
perform ((Reject (C, Ws)) ("batch too large" [@at C]));
match notify (C, [W1; W2]) ok with              (* the set {W1, W2} *)
| effect (Reject msg), _ [@procs (C, [W1; W2])] -> ...
```

Concrete processes come first, censuses after, both where a census is declared
and where it is used. All members of a census run the same code: `[%at Ws e]`
runs `e` at each of them (`Runtime.self ()` gives a member its own name).

Restrictions, each reported with its own error:

- a census may not appear in a parameter or return type, or in an effect's
  argument or result type: no value is located at a census;
- a census may receive a `select`, but not send one, and may not be an
  endpoint of `com`;
- a definition needs at least one concrete process, and the processes and
  censuses of one call must be disjoint;
- choreographic data types cannot have census parameters.

A conditional owned by a census can therefore not steer anyone: no other
process may take part in its branches.

## Using the projected code

For each definition `f (P0, P1, ...)`, the ppx generates one OCaml function per
process: `f_0` for `P0`, `f_1` for `P1`, and so on, by position in the process
list. Effects and constructors are renamed the same way (`Yield_0`, `Ok_1`).
Inspect the generated code with `dune describe pp file.ml`.

`f_i` takes:

1. the names of the *other* processes, in process-list order (`()` if `f` has
   only one process); a census parameter takes a `Runtime.census`, built with
   `Runtime.census_of [ ... ]`. A census parameter `[X]` has a single
   projection, run by every member of the census, which does not take `X`
   itself; then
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
  optional parameters, record types in choreographic data types, and partial
  application of choreographic definitions.
- An OCaml function applied to choreographic arguments runs at one process
  (see [Local library calls](#expressions)); its arguments may not involve
  other processes.
- Effect constructors cannot have type parameters.
- The ppx reports only the first error in each definition, so fixing an error may
  reveal another.
