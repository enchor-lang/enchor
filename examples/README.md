# Writing Choreff programs

This guide is for writing your own choreographies with the OCaml
implementation. It has three small examples that each add one feature, a
fourth (the paper's introductory example) that combines them, and a task to
try with starter code and a solution. [`src/ppx/syntax.md`](../src/ppx/syntax.md)
is the reference for everything shown here.

| Directory | Contents |
|---|---|
| [`basics/`](basics) | the three small examples, each followed by the code that runs it |
| [`bookseller/`](bookseller) | the paper's introductory example (§2, Figure 1) |
| [`census/`](census) | census polymorphism (§2.6): the introductory example with a census, and a census of workers whose size is chosen at run time |
| [`starter/`](starter) | starter code for [the task](#a-task-an-approval-workflow), and a template for new programs |
| [`solution/`](solution) | solutions to the task |

`dune test` runs all of them and checks their output, so they stay up to date.

## Setting up

Build the repository as described in [`src/README.md`](../src/README.md#building).
To start a program of your own, copy the starter code into a new directory
under the repository root, `cp -r examples/starter/. mine/`, and edit it in any
editor; `dune build --watch` rebuilds on every save and prints the errors. With
`ocaml-lsp-server` installed, editors such as VS Code (with the *OCaml
Platform* extension) underline choreographic errors as you type, once `dune
build` has built the ppx.

## The workflow

A Choreff program is an ordinary `.ml` file in the dune project, built by an
ordinary `dune` stanza ([`starter/dune`](starter/dune)). Any new directory
under the repository root is picked up by `dune build`.

1. **Write** the choreography inside a `[%%choreff ... ]` block, and after it
   (or in another file) the plain OCaml code that runs it.
2. **Build** with `dune build`. Choreographic type errors (a missing `select`,
   a value used at the wrong process, an undeclared effect) are reported like
   OCaml errors, at the offending code:

   ```
   File "mine/approval.ml", lines 55-62, characters 6-27:
   Error: Choreff: cannot merge branches.
          Hint: add explicit select annotations to guide non-owning participants
   ```

   The ppx reports the first error in each definition, so fixing one may
   reveal another.
3. **Read the projection** with `dune exec choreff-epp -- mine/approval.ml`:
   this is the OCaml code, one function per process, that the block turns into.
   `--errors` prints only the errors.
4. **Run** with `dune exec mine/main.exe`.

## The examples

```console
$ dune exec examples/basics/main.exe -- ping_pong     # or guess, or ask; all three without an argument
```

### 1. Communication: [`basics/ping_pong.ml`](basics/ping_pong.ml)

```ocaml
[%%choreff
let ping_pong (A, B) (n : int [@at A]) : int [@at A] =
  let n_B = com (A, B) n in
  let m_B = [%at B (Printf.printf "B received %d\n%!" n_B; n_B + 1)] in
  com (B, A) m_B
]
```

- A definition starts with its **processes**, `(A, B)`. They are roles, bound
  anew at each call.
- Every parameter and the result have a **location**: `int [@at A]` is an
  `int` at `A`. The ppx checks locations; OCaml checks the base types after
  projection.
- `com (A, B) e` sends the value of `e` from `A` to `B`, and `[%at B e]` runs
  plain OCaml at `B`. It may use only variables located at `B` (and any OCaml
  value defined outside the block).

The block becomes `ping_pong_0` (the code of `A`) and `ping_pong_1` (of `B`):

```ocaml
let ping_pong_0 (proc_B : process) (n : int) =
  (let _ = send proc_B n in recv proc_B bottom : int)
and ping_pong_1 (proc_A : process) (_ : bot) =
  (let n_B = recv proc_A bottom in
   let m_B = Printf.printf "B received %d\n%!" n_B; n_B + 1 in
   send proc_A m_B : bot)
```

Each takes the names of the other processes, then the parameters. A parameter
or result located at another process is the placeholder `Runtime.bottom`. The
`run` function at the end of the file starts each projection in its own
Domain:

```ocaml
Runtime.setup [ "A"; "B" ];
Runtime.run "A" (fun () -> let m = ping_pong_0 "B" 41 in Printf.printf "A received %d\n%!" m);
Runtime.run "B" (fun () -> let (_ : Runtime.bot) = ping_pong_1 "A" Runtime.bottom in ());
Runtime.wait_all ()
```

### 2. Choice: [`basics/guess.ml`](basics/guess.ml)

`A` holds a secret number and `B` finds it by binary search, in a recursive
definition:

```ocaml
let g_A = com (B, A) g in
if [%at A (g_A = secret)] then
  (select (A, B) "correct"; g)
else if [%at A (g_A < secret)] then
  (select (A, B) "higher"; guess (A, B) secret [%at B (g + 1)] hi)
else
  (select (A, B) "lower"; guess (A, B) secret lo [%at B (g - 1)])
```

Only `A` can evaluate the conditions. `B` behaves differently in each branch,
so `A` must tell it which branch it took: `select (A, B) "label"` at the start
of each branch. Delete one of the `select`s and run `choreff-epp --errors` on
the file to see the error ("cannot merge branches"). A process that behaves
the same in every branch needs no `select`. Write the parentheses around
`(select ...; ...)`: without them, OCaml parses `if c then e1; e2` as
`(if c then e1); e2`.

### 3. Effects and handlers: [`basics/ask.ml`](basics/ask.ml)

```ocaml
[%%choreff
[@@@effects_check]

type _ Effect.t += Ask : (string [@at P]) -> (int [@at P]) t [@procs P]

let [@effects [Ask(W)]] order (W) : int [@at W] =
  let price = perform ((Ask(W)) [%at W "unit price"]) in
  let qty = perform ((Ask(W)) [%at W "quantity"]) in
  [%at W (price * qty)]

let with_config (W, C) : int [@at W] =
  match order (W) with
  | effect (Ask key), k [@procs W] ->
      select (W, C) "ask";
      let key_C = com (W, C) key in
      let v = [%at C (Printf.printf "C looks up %S\n%!" key_C; List.assoc key_C config)] in
      k (com (C, W) v)
  | total ->
      select (W, C) "done";
      total
]
```

- An **effect** declares its processes with `[@procs P]`; `Ask(W)` is an
  instance at `W`. Under `[@@@effects_check]`, a definition declares the
  effects it may perform, `[@effects [Ask(W)]]`.
- A `match` with an `effect` case is a **handler**. The case's `[@procs W]`
  repeats the processes of the handled instance, `Ask(W)`. They must include
  every process of the handled expression, `order (W)`. The handler code may
  involve more processes, here `C`.
- `k` is the continuation. Calling it resumes `order` with the answer.
- `W` decides which case runs, so it `select`s, as in example 2.

The file also has a second handler, `with_defaults (W)`, that answers at `W`
from a table without communicating. `order` is the same under both handlers:
the handler alone decides whether, and with whom, `W` communicates. In the
projection, `C`'s part of `with_config` is a loop that answers questions until
it receives `"done"`.

Files whose block uses effects need `open Effect` and `open Effect.Deep`.
Files without effects must leave them out, because dune's default profile
rejects unused `open`s.

### 4. Combining them: [`bookseller/bookseller.ml`](bookseller/bookseller.ml)

The paper's introductory example has three processes and an *abortive* effect.
The buyer or the seller performs `Abort(B, S)`, an effect at two processes.
The handler never calls the continuation, so the transaction stops, and it
tells the bank `K`, which took no part in the transaction, to refund the
buyer. Run it with `dune exec examples/bookseller/main.exe`;
[`src/README.md`](../src/README.md#the-introductory-example) describes it.

## A task: an approval workflow

[`starter/approval.ml`](starter/approval.ml) has a worker `W` that runs a batch
of jobs. Jobs costing more than 100 need approval, so `process_jobs` performs
`Approve(W)` for each of them and runs the job only if the answer is `true`.
As given, the handler in `run_batch (W, M)` approves at `W` itself, up to a
cost of 1000, and the manager `M` takes no part:

```ocaml
let run_batch (W, M) : unit [@at W] =
  match process_jobs (W) (0 [@at W]) with
  | effect (Approve c), k [@procs W] ->
      (* TODO: send [c] to [M], let [M] decide, and resume with its answer. *)
      k [%at W (c <= 1000)]
  | () -> () [@at W]
```

```console
$ dune exec examples/starter/main.exe
W: skipping laptop
W: skipping server
ran: pens, chair, desk
```

Copy `starter/` (see [Setting up](#setting-up)) and change only `run_batch`
and the plain OCaml helpers above the block. The driver `main.ml` already runs
`M`.

**Part 1.** Let `M` decide: `M` approves a job if it costs at most 2000.
Send the cost to `M`, decide at `M`, and resume `process_jobs` with `M`'s
answer. Follow `with_config` in example 3, and remember that `M` must learn
which case of the handler runs. Expected output: `ran: pens, laptop, chair,
desk`.

**Part 2.** Let `M` also cancel the rest of the batch when a job costs more
than 5000. Now `M` makes a decision that `W` must learn. To cancel, don't
call `k`, as in example 4. Expected output: `ran: pens, laptop, chair`.

The solutions are [`solution/task1.ml`](solution/task1.ml) and
[`solution/task2.ml`](solution/task2.ml) (`dune exec examples/solution/main.exe`).

## Starting your own program

Copy `starter/` to a new directory, and rename the module if you like (also in
`dune` and `main.ml`). A new program needs:

- in the `.ml` file: `open Runtime` (and the `Effect` opens if it uses
  effects), the `[%%choreff ...]` block, and plain OCaml helpers *outside* the
  block. Plain OCaml inside the block gets a warning that dune treats as an
  error.
- a driver that calls `Runtime.setup` with every process name, then
  `Runtime.run` for each process, then `Runtime.wait_all`. The names passed to
  the projections must match those given to `setup`.
- the `dune` stanza from [`starter/dune`](starter/dune). `-rectypes` is
  required, both for the choreography and for code that calls its projections.

Common errors:

| Error | Usual cause |
|---|---|
| `cannot merge branches` (or `... of different forms`) | a process behaves differently in two branches (of an `if`, a `match`, or a handler's cases) and receives no `select` |
| `argument type mismatch`, `expected: @W`, `actual: @M` | a value at one process used where another's is expected: move it with `com` |
| `raises undeclared effects: [Approve(W)]` | a definition performs an effect missing from its `[@effects ...]` |
| `effect Approve expected 1 arguments, got 2` | a handler case's `[@procs ...]` differs from the handled effect instance |
| `bare constructor (e.g. (), true) — annotate with [@at P]` | a constant without a location: write `true [@at W]` |
| `argument of a local function at W has type ...` | a library function called at `W` (`List.iter (W) f xs`) is given a value that involves another process |
| `Branches of if-then-else have mismatched types`, with two function types | the branches return functions that involve different processes; see [Subtyping](../src/ppx/syntax.md#blocks) |

[`tests/reject/`](../tests/reject) has one program for each of several more
mistakes, with the ppx's messages in
[`diagnostics.expected`](../tests/reject/diagnostics.expected).
[`tests/accept/`](../tests/accept) shows features not used here: a
`[@multishot]` handler that resumes twice, an effect handled at two processes,
library functions called with choreographic arguments, type parameters, and
more patterns. What the ppx does not support is listed in
[`syntax.md`](../src/ppx/syntax.md#limitations).
