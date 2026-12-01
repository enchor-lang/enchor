This project attempts to implement a choreographic programming language with effect handlers, EnChor. There are two parts to this project:

### "Compiler" for EnChor

The compiler is implemented as a PPX rewriter that adds choreographic
typechecking and endpoint projection (EPP) to OCaml 5. Choreographic code lives
inside `[%%enchor ... ]` blocks in ordinary `.ml` files; the rewriter replaces
each block with one set of projected OCaml bindings per participant, which call
a small runtime library for communication.

Repository layout for this part:

- `src/README.md` — user-facing guide to the implementation: build, run,
  tests, the case studies, and how the code corresponds to the paper.
- `src/ppx/` — the rewriter itself. **See `src/ppx/CLAUDE.md`** for the module
  map, the TC→EPP pass structure, generated-code conventions, the invariants
  to respect when editing, and how the tests work. Read it before touching
  anything in that directory.
- `src/ppx/syntax.md` — user-facing surface syntax and how to call the
  projected code.
- `runtime/` — `enchor_runtime`, the library the projected code depends on:
  `send`/`recv`, `select`/`branch`, the `bottom` placeholder,
  `clone_continuation` (re-exported from `multicont`, for `[@multishot]`
  handlers), `census`/`census_of`/`select_all`/`self` for census parameters,
  and `setup`/`run`/`wait_all` for launching one Domain per process.
- `examples/bookseller/` — the paper's introductory example (§2, Figure 1):
  choreography `bookseller.ml` and driver `main.ml`.
- `examples/census/` — census polymorphism (§2.6): `bookseller_census.ml` (Figure 1
  with `Abort(A, [C])`, the paper's `Abort(A | C)`), `notify.ml`, and a driver
  `main.ml`; design in `src/ppx/census.md`.
- `case-studies/search/` (paper: Case Study 1, Inversion of Control),
  `case-studies/file/` (Case Study 2, Exception Propagation) and
  `case-studies/specdec/` (Case Study 3, Speculation with Rollback: speculative
  decoding with a `[@multishot]` handler) — each split into the choreography
  (`search.ml` / `file.ml` / `specdec.ml`) and a driver (`main.ml`). The code
  in `specdec.ml`'s `[%%enchor ...]` block is the paper's figure verbatim;
  keep the two in sync.
- `src/bin/enchor_epp.ml` — `enchor-epp`, which runs the ppx on a file and
  prints the projected code (`-o OUT` to save it) or, with `--errors`, only the
  diagnostics: `dune exec enchor-epp -- FILE.ml`.
- `tests/` — snapshot tests run by `dune test` (case-study output and
  projections, programs that must be accepted, programs that must be rejected),
  produced with `enchor-epp`.
- `README.md` — the reviewer-facing artifact guide (claims, Docker steps);
  `LICENSE.md` — the MIT license; `CONTRIBUTING.md` — building and publishing
  the artifact: `Dockerfile` and `docker/` (`package.sh` for the image
  tarballs, `source.sh` for the source archive, both checking that
  `LICENSE.md` is included; `push.sh`, `upload.sh`). Blocks marked
  `<!-- errata -->` in `README.md` are author notes, stripped from the images
  and the archive.
- `implementation.md` — draft prose (for the paper) on why a PPX, the two-pass
  structure, and the annotation table.

Everything is one dune workspace rooted here:

```sh
dune build
dune test                                        # review diffs, then `dune promote`
dune exec case-studies/search/main.exe
dune exec enchor-epp -- case-studies/search/search.ml   # the projected OCaml
```

Note that the earlier transpiler from a custom `*.cf` source language has been
deleted; `src/` now contains only `ppx/`, `bin/` and `README.md`. Ignore
references to it in older commits or documents.

### Formalization of Core EnChor (Ongoing)

The second part involves a Lean formalization of a core language for EnChor.
The is located in the formal/ directory.

The formalization is written as a Lyx file in lyx/choreo-par.lyx.
The concrete formalization is subject to change;
hence, when provided with contradicting details, treat the user-provided deatils as priority.

The formalization and the compiler implementation are independent: work on one
does not require reading the other.
