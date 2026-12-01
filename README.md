# EnChor: Artifact

<!-- errata:begin -->
> **Note for the authors (removed from the Docker images).** Lines ending in
> `<!-- errata -->` and blocks between `<!-- errata:begin -->` and
> `<!-- errata:end -->` are notes for the authors. `docker/strip-errata.sh`
> removes them from the README in the Docker images and in the source archive
> (`docker/source.sh`). Before the final version, resolve each one and delete it.
>
> - The images are now named `enchor-ocaml` and `enchor-lean`; the Docker Hub
>   repositories `nether0615/enchor-{ocaml,lean}` do not exist yet. Create them
>   with `docker/push.sh` (see `CONTRIBUTING.md`) before giving reviewers this
>   README, and add the version and digests to [Getting started](#getting-started).
<!-- errata:end -->

This is the artifact for the paper

> **Choreographing Effects**<br>
> Jonghyun Jung, Cong Ma, Yizhou Zhang<br>
> Proc. ACM Program. Lang. 11, POPL, Article 66 (January 2027).
> <https://doi.org/10.1145/3871768>

and its extended version (Technical Report CS-2026-05, University of Waterloo),
whose appendices contain Figures 16–18 and the results of Appendix A. The
artifact is archived at <https://doi.org/10.5281/zenodo.23330590>.

EnChor is a choreographic programming language with effect handlers. The artifact has two independent
parts:

1. **An implementation of EnChor as an extension of OCaml 5** (`src/`,
   `runtime/`). A ppx rewriter typechecks choreographies written inside
   ordinary `.ml` files and projects each one into one OCaml program per
   process (endpoint projection, EPP). It runs the paper's introductory
   example, its census-polymorphic variant (§2.6) and the three case studies
   (§9).
2. **A Lean 4 mechanization of the core calculus** (`formal/`): the
   choreographic and network languages, endpoint projection, and every result
   of §7 and Appendix A, up to deadlock freedom. It contains no `sorry` and
   uses only Lean's standard axioms.

Each part can be evaluated on its own, with its own Docker image.

## Contents

- [Claims supported by the artifact](#claims-supported-by-the-artifact)
- [Requirements](#requirements)
- [Getting started](#getting-started)
- [Step-by-step evaluation](#step-by-step-evaluation)
- [Reusability guide](#reusability-guide)
- [Other ways to build](#other-ways-to-build)
- [Repository layout](#repository-layout)
- [License](#license)

## Claims supported by the artifact

| Paper | Supported by | Where |
|---|---|---|
| §2, Figure 1: the book-selling example | written in EnChor's surface syntax, it typechecks, projects to OCaml code that corresponds to the local programs of Figure 1 (lines 29–73), and runs | `examples/bookseller/` |
| §2.6: census polymorphism | the census-polymorphic version of Figure 1 (`Abort(A \| C)`, instantiated with `{S}`) typechecks, projects as §2.6 describes, and runs; the restrictions of §2.6 are enforced | `examples/census/` |
| §8, §B.2: a PPX rewriter with a typechecking pass and an EPP pass, communicating through an annotation table | implemented as described | `src/ppx/` |
| §8: one-shot continuations by default, multi-shot with `[@multishot]`, using MultiCont | implemented as described; Case Study 3 uses it | `src/ppx/`, `runtime/` |
| §8: a runtime library with rendezvous channels, one Domain per process | implemented as described | `runtime/` |
| §B.1, Figure 18: the surface syntax | the program of Figure 18 is accepted as printed | `tests/accept/bookseller_simple.ml` |
| §9.1, Figure 13: Case Study 1 (Inversion of Control) | the choreography of the figure, verbatim, typechecks, projects to OCaml and runs | `case-studies/search/` |
| §9.2, Figure 14: Case Study 2 (Exception Propagation) | both choreographies of the figure typecheck, project to OCaml and run; the one with effects is named `print_file2` (and so on), since both are in one file | `case-studies/file/` |
| §9.3, Figure 15: Case Study 3 (Speculation with Rollback) | the choreography of the figure, verbatim, typechecks, projects to OCaml and runs, producing the target model's own output with one target-model pass per window | `case-studies/specdec/` |
| §6, §7: Lemmas 1–5, Theorems 1–8, Corollaries 1–2 | mechanized in Lean | `formal/EnChor/Results.lean` |
| Appendix A: Lemmas 6–13, Corollary 3, Theorem 9 | mechanized in Lean | `formal/EnChor/Results.lean` |

[`formal/README.md`](formal/README.md#paper--lean) maps each result to its Lean
statement and lists where the Lean definitions differ from the paper's. The
OCaml implementation also differs from the core calculus in documented ways
(for example, base types are checked by OCaml after projection); see
[Differences from the core calculus](src/README.md#differences-from-the-core-calculus).
The case-study files contain, outside the figures' `[%%enchor ...]` blocks, the
OCaml definitions that the figures omit (models, helpers, auxiliary
functions); the comment at the top of each file lists them.

## Requirements

**Platforms.** The Docker images are provided for `linux/amd64` (x86-64) and
`linux/arm64` (64-bit ARM, including Apple Silicon Macs). They run on:

| Host | How | Status |
|---|---|---|
| Linux, x86-64 | Docker Engine | tested |
| Linux, ARM64 | Docker Engine | expected to work (same image as on Apple Silicon) |
| macOS, Apple Silicon | Docker Desktop, `arm64` image | tested |
| macOS, Intel | Docker Desktop, `amd64` image | expected to work, untested |
| Windows, x86-64 | Docker Desktop (WSL 2 backend), `amd64` image | expected to work, untested |

Nothing in the artifact is specific to an operating system or CPU: the OCaml
code uses no OS-specific libraries, and Lean 4.30.0, OCaml 5.4 and the
`multicont` library are all available for Linux and macOS on both x86-64 and
ARM64. So the artifact can also be built without Docker on Linux or macOS; see
[Other ways to build](#other-ways-to-build).

**Resources.**

| | OCaml image | Lean image |
|---|---|---|
| Download (compressed) | 0.9 GB | 1.1 GB |
| Disk space (loaded image) | 1.8 GB | 3.9 GB |
| Memory | 2 GB | 4 GB |
| `dune build && dune test` / `lake build` | 2 s | 1 min |

The times were measured on an AMD Ryzen 7 7700X with 8 cores available; a Lean
process uses up to 2.2 GB of memory. On macOS and Windows, Docker Desktop runs
containers in a virtual machine whose memory and disk are limited in
*Settings → Resources*; make sure they are at least the numbers above.

No network access is needed once the images are loaded, except to attach VS
Code to a container (optional; see the [Reusability guide](#reusability-guide)).

## Getting started

These steps take about 5 minutes, most of it loading the images. They check
that both parts build and run.

**1. Get the images.** Pull them from Docker Hub, or load them from the
artifact's tarballs. Either way you get the images `enchor-ocaml` and
`enchor-lean`, which the rest of this guide uses.

*From Docker Hub.* Pull the latest version, and give the images the short
names used below. Docker picks the image for your machine's architecture.

```sh
for part in ocaml lean; do
  docker pull nether0615/enchor-$part
  docker tag nether0615/enchor-$part enchor-$part
done
```

If you were given a specific version, add it as a tag in both commands, for
example `nether0615/enchor-${part}:1.0.0` (with the braces, which zsh, the
default shell on macOS, needs before `:`). If you were given digests
(`sha256:…`), use them the same way, as in
`nether0615/enchor-ocaml@sha256:…`: a digest always names the same image,
whereas a tag can be moved.

*From the tarballs.* The artifact consists of

| File | Contents |
|---|---|
| `enchor-ocaml-amd64.tar.gz`, `enchor-ocaml-arm64.tar.gz` | the OCaml image: this README, `LICENSE.md`, `src/`, `runtime/`, `examples/`, `case-studies/`, `tests/` |
| `enchor-lean-amd64.tar.gz`, `enchor-lean-arm64.tar.gz` | the Lean image: this README, `LICENSE.md` and `formal/` |
| `enchor-source.tar.gz` | the whole source, including what the images leave out: `Dockerfile`, `docker/`, `CONTRIBUTING.md` and `flake.nix`, used by [Other ways to build](#other-ways-to-build) |
| `SHA256SUMS-*` | checksums |

Download the two image tarballs matching your machine (`amd64` for x86-64,
`arm64` for ARM64 and Apple Silicon) and load them:

```sh
ARCH=amd64                                    # or ARCH=arm64
docker load -i enchor-ocaml-$ARCH.tar.gz
docker load -i enchor-lean-$ARCH.tar.gz
```

This creates the images `enchor-ocaml` and `enchor-lean`, whatever the
architecture.

Either way, `docker image inspect enchor-ocaml --format '{{.Architecture}}'`
shows which architecture you have. To build the images from source instead,
which needs network access, run `docker build --target ocaml -t enchor-ocaml .`
and `docker build --target lean -t enchor-lean .` at the root of the source
archive; its `CONTRIBUTING.md` has the details.

**2. Check the OCaml implementation.** Start a shell in the OCaml image:

```sh
docker run -it --rm enchor-ocaml
```

The shell starts in `/home/opam/enchor`, which holds the OCaml part of the
artifact (the Lean part, `formal/`, is in the other image). Run

```sh
dune build      # the ppx, the runtime, the examples, the case studies and the tests
dune test       # every test
```

Both commands should finish **without printing anything**: `dune test` prints
only the differences between the actual and the expected outputs. Then run the
first case study:

```console
$ dune exec case-studies/search/main.exe
Found record: Record 5
Record not found
```

**3. Check the Lean formalization.** Start a shell in the Lean image:

```sh
docker run -it --rm enchor-lean
```

The shell starts in `/home/opam/enchor/formal`. Mathlib is already compiled in
the image; the development itself is not. Run

```sh
lake build
```

It checks every proof and should end with `Build completed successfully` and
print no warnings. Before that, it prints the statements and axioms of the
mechanized results (a few hundred lines, from `EnChor/Results.lean`; see
[step 6](#step-by-step-evaluation) below): this output is expected.

## Step-by-step evaluation

Each part has its own guide, which is the reference for the evaluation:

- **OCaml implementation: [`src/README.md`](src/README.md)**, in the
  `enchor-ocaml` image. It walks through the examples and the case studies and
  the inputs they accept, `enchor-epp` (which prints the OCaml code projected
  from a choreography), the test suite (accepted programs, rejected programs
  and their error messages), and how the code corresponds to the paper's typing
  rules and EPP.
- **Lean formalization: [`formal/README.md`](formal/README.md)**, in the
  `enchor-lean` image (it is not in `enchor-ocaml`). It maps each result of the
  paper to its Lean statement and file, explains how the Lean statements relate
  to the paper's, and lists the conventions of the development.

In short, the evaluation consists of:

1. **The introductory example.** `examples/bookseller/bookseller.ml` is the
   book-selling choreography of Figure 1, written in EnChor's surface syntax.
   In `enchor-ocaml`, run it on its three default orders (one bought, one too
   expensive, one out of stock):

   ```console
   $ dune exec examples/bookseller/main.exe
   "Types and Programming Languages" with budget 100: shipped, wallet 1000 -> 910
   "Practical Foundations" with budget 100: aborted, wallet 1000 -> 1000
   "The Art of Computer Programming" with budget 300: aborted, wallet 1000 -> 1000
   ```

   Then compare its projections with the local programs of Figure 1
   (lines 29–73):

   ```sh
   dune exec enchor-epp -- examples/bookseller/bookseller.ml
   ```

   `bookseller_0`, `bookseller_1` and `bookseller_2` are the projections onto
   the buyer `B`, the seller `S` and the bank `K`. They perform the same
   sends, receives, selections and effects as `buyer`, `seller` and `bank` in
   Figure 1. Parameters located at another process become placeholders of type
   `bot` (Figure 1's `_ : ⊥`), and labels are sent with `select` and received
   with `branch`. The bank, a peripheral process, gets the recursive projection
   of §2.5 (`let rec _k _ = match branch proc_B with ...`), of which Figure 1
   shows the simplified form. The comment at the top of `bookseller.ml` lists
   the two places where it differs from Figure 1 (no `void` type in OCaml, and
   the wallet is returned rather than updated in place).

2. **Census polymorphism (§2.6).** `examples/census/bookseller_census.ml` is the
   same choreography with the effect signature `Abort` parameterized by a
   census `C`, written `[@procs (A, [C])]`, and instantiated with the singleton
   set `[S]` at the raise sites and the handler, the paper's `Abort(B | {S})`.
   Run it, and a second example whose census of workers has a size chosen at
   run time:

   ```sh
   dune exec examples/census/main.exe
   dune exec enchor-epp -- examples/census/bookseller_census.ml
   ```

   As §2.6 says, the projections are those of the introductory example, except
   that the effect's projected constructors carry a census where they carried a
   process. [`src/README.md`](src/README.md#census-polymorphism-26) lists the
   supported positions and restrictions, which `tests/reject/census_*.ml`
   check.

3. **Case studies.** `case-studies/search/search.ml`,
   `case-studies/file/file.ml` and `case-studies/specdec/specdec.ml` contain the
   choreographies of Figures 13, 14 and 15. Compare them with the paper, then
   run them:

   ```sh
   dune exec case-studies/search/main.exe
   dune exec case-studies/file/main.exe
   dune exec case-studies/specdec/main.exe
   ```

   The file case study prints failures on stderr. Run it in the container's
   shell, as above: with `docker run` but without `-t`, Docker forwards stdout
   and stderr separately, and the lines may appear out of order. The
   speculative-decoding case study ends by comparing its result with greedy
   decoding by the target model alone (the same text) and counting the
   target-model passes (one per window).

   [`src/README.md`](src/README.md#the-case-studies) describes their output
   and the inputs the drivers accept. `dune exec enchor-epp -- FILE` prints the
   projections.

4. **Surface syntax.** `tests/accept/bookseller_simple.ml` is the program of
   Figure 18, as printed, with OCaml definitions of the helper functions it
   calls. `dune test` checks that it is accepted, that its projections compile,
   and that it runs.

5. **Tests.** `dune test` (see step 2 above). The tested programs are in
   `tests/`; [`src/README.md`](src/README.md#tests) describes what each
   directory checks.

6. **Mechanized results.** In `enchor-lean`, after `lake build`, run

   ```sh
   lake env lean EnChor/Results.lean
   ```

   For each result of the paper, in paper order, this prints its Lean statement
   and the axioms it depends on. Every axiom line should read

   ```
   '…' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

   A `sorry` would show up as `sorryAx`. Compare the statements with the
   paper using the table in
   [`formal/README.md`](formal/README.md#paper--lean).

   To keep the image small, it contains compiled files only for the Mathlib
   modules that the development imports. Importing any other Mathlib module,
   for example in an experiment of your own, fails with
   `object file ... does not exist` until you run `lake exe cache get`, which
   downloads the rest of Mathlib (about 5 GB, needs network access).

To copy files out of a container (for example a saved projection), use
`docker cp`, or start the container with a bind mount such as
`docker run -it --rm -v "$PWD/out:/home/opam/out" enchor-ocaml`. Both images
have the `nano` editor and `less`. In `enchor-ocaml`, `sudo apt-get install`
adds other tools.

## Reusability guide

**[`examples/README.md`](examples/README.md)** explains how to write your own
EnChor programs, in the `enchor-ocaml` image. It walks through three small
examples (communication, choice, and effects with handlers), each a complete
runnable program in `examples/basics/`, then the introductory example. It
ends with a task to try: [`examples/starter/`](examples/starter) is a
choreography to extend, and a template for new programs, and
[`examples/solution/`](examples/solution) solves the task. The guide also
explains how to keep your files outside the container, and how to edit them in
VS Code attached to the container, which shows errors as you type (the image
includes the OCaml language server). [`src/ppx/syntax.md`](src/ppx/syntax.md)
is the reference for the surface syntax, including census parameters. To
start:

```sh
dune exec examples/basics/main.exe
```

## Other ways to build

The Docker images are the supported way to evaluate the artifact. The two
parts can also be built directly on Linux or macOS:

- **Nix.** `nix develop` at the repository root provides OCaml, dune, ppxlib,
  multicont and `elan` (tested on `x86_64-linux` only). Then follow the steps
  above from the repository root and from `formal/`. In `formal/`, run
  `lake exe cache get` before the first `lake build`, to download the prebuilt
  Mathlib.
- **By hand.** [`src/README.md`](src/README.md#building) lists the OCaml
  dependencies and how to install them with opam;
  [`formal/README.md`](formal/README.md#building) explains how to install Lean
  with `elan`.

The versions used by the images are OCaml 5.4.1, dune 3.21.1, ppxlib 0.38.0,
multicont 1.0.3, ocaml-lsp-server 1.25.0, Lean 4.30.0 and Mathlib v4.30.0.

## Repository layout

The source archive contains the following. Each image contains only its part
(see [Getting started](#getting-started)).

```
README.md          this file
LICENSE.md         the MIT license
src/               the ppx rewriter (src/ppx/) and the enchor-epp tool (src/bin/)
  README.md          guide to the OCaml implementation
runtime/           enchor_runtime, the library the projected code calls
examples/          the introductory example (bookseller/), its census-polymorphic
                   version (census/), and the reusability guide's examples
                   (basics/), starter code (starter/) and solutions (solution/)
  README.md          the reusability guide: writing your own choreographies
case-studies/      the paper's three case studies
tests/             snapshot tests, run by `dune test`
formal/            the Lean formalization
  README.md          guide to the formalization
Dockerfile         the Docker images
docker/            packaging (package.sh, source.sh) and Mathlib pruning for the Lean image
CONTRIBUTING.md    building the images and the archives
flake.nix          Nix development shell
```

## License

The artifact is released under the MIT license; see [`LICENSE.md`](LICENSE.md).
