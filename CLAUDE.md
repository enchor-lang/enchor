This project attempts to implement a choreographic programming language with effect handlers, Choreff. There are two parts to this project:

### "Compiler" for Choreff

The compiler is implemented as a PPX rewriter that adds choreographic
typechecking and endpoint projection (EPP) to OCaml 5. Choreographic code lives
inside `[%%choreff ... ]` blocks in ordinary `.ml` files; the rewriter replaces
each block with one set of projected OCaml bindings per participant, which call
a small runtime library for communication.

Repository layout for this part:

- `src/ppx/` — the rewriter itself. **See `src/ppx/CLAUDE.md`** for the module
  map, the TC→EPP pass structure, generated-code conventions, and the invariants
  to respect when editing. Read it before touching anything in that directory.
- `src/ppx/syntax.md` — user-facing surface syntax (incomplete; ends in a TODO).
- `runtime/` — `choreff_runtime`, the library the projected code depends on:
  `send`/`recv`, `select`/`branch`, the `bottom` placeholder,
  `clone_continuation` (re-exported from `multicont`, for `[@multishot]`
  handlers), and `setup`/`run`/`wait_all` for launching one Domain per process.
- `case-studies/{file,search}/` — the worked examples, which double as the only
  regression tests. There is no test suite.
- `implementation.md` — draft prose (for the paper) on why a PPX, the two-pass
  structure, and the annotation table.

Everything is one dune workspace rooted here:

```sh
dune build
dune exec case-studies/search/main.exe
dune describe pp case-studies/search/main.ml   # inspect the projected OCaml
```

Note that the earlier transpiler from a custom `*.cf` source language has been
deleted; `src/` now contains only `ppx/`. Ignore references to it in older
commits or documents.

### Formalization of Core Choreff (Ongoing)

The second part involves a Lean formalization of a core language for Choreff.
The is located in the formal/ directory.

The formalization is written as a Lyx file in lyx/choreo-par.lyx.
The concrete formalization is subject to change;
hence, when provided with contradicting details, treat the user-provided deatils as priority.

The formalization and the compiler implementation are independent: work on one
does not require reading the other.
