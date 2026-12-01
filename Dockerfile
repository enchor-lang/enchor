# syntax=docker/dockerfile:1
#
# Docker images for the EnChor artifact. See README.md.
#
# Three targets, one per part of the artifact plus a combined one:
#
#   docker build --target ocaml -t enchor-ocaml .   # OCaml implementation (src/, runtime/, ...)
#   docker build --target lean  -t enchor-lean  .   # Lean formalization (formal/)
#   docker build                -t enchor       .   # both
#
# The base images are multi-architecture and pinned by digest, so the same file
# builds natively on linux/amd64 and linux/arm64 (including Apple Silicon Macs).
# Inside every image the repository is at /home/opam/enchor, owned by the
# unprivileged user `opam`.

ARG OPAM_IMAGE=ocaml/opam:debian-13-ocaml-5.4@sha256:d47fb37ea63cc14147b8ca5f70e0aaef54d57ba9cd2c41cca4ec28daa3bcdd21
ARG DEBIAN_IMAGE=debian:13-slim@sha256:a29215f6a35e51e22adffa17f89e9d2ef06214e64a2bad10d765c46aea49f11f

# ---------------------------------------------------------------------------
# README.md without the authors' notes (docker/strip-errata.sh)
# ---------------------------------------------------------------------------
FROM ${DEBIAN_IMAGE} AS readme

COPY README.md docker/strip-errata.sh /
RUN sh /strip-errata.sh /README.md

# ---------------------------------------------------------------------------
# ocamllsp, the OCaml language server, for editors attached to the container
# (examples/README.md). It is built in its own stage so that the image gets
# only its binary (about 50 MB), not the libraries it is built from (about
# 200 MB more).
# ---------------------------------------------------------------------------
FROM ${OPAM_IMAGE} AS ocamllsp

RUN opam install -y ocaml-lsp-server.1.25.0 \
 && opam clean -a -c -s --logs

# ---------------------------------------------------------------------------
# OCaml implementation: OCaml 5.4.1 (from the base image), dune, ppxlib,
# multicont, and ocamllsp
# ---------------------------------------------------------------------------
FROM ${OPAM_IMAGE} AS ocaml

RUN opam install -y dune.3.21.1 ppxlib.0.38.0 multicont.1.0.3 \
 && opam clean -a -c -s --logs
COPY --from=ocamllsp --chown=opam:opam /home/opam/.opam/5.4/bin/ocamllsp /home/opam/.opam/5.4/bin/

# Put the opam switch on PATH so that `dune` works without `opam exec`.
ENV OPAM_SWITCH_PREFIX=/home/opam/.opam/5.4 \
    CAML_LD_LIBRARY_PATH=/home/opam/.opam/5.4/lib/stublibs:/home/opam/.opam/5.4/lib/ocaml/stublibs:/home/opam/.opam/5.4/lib/ocaml \
    OCAML_TOPLEVEL_PATH=/home/opam/.opam/5.4/lib/toplevel \
    OCAMLTOP_INCLUDE_PATH=/home/opam/.opam/5.4/lib/toplevel \
    PATH=/home/opam/.opam/5.4/bin:$PATH

WORKDIR /home/opam/enchor
COPY --from=readme --chown=opam:opam /README.md ./
COPY --chown=opam:opam LICENSE.md dune-project ./
COPY --chown=opam:opam runtime      runtime
COPY --chown=opam:opam src          src
COPY --chown=opam:opam case-studies case-studies
COPY --chown=opam:opam examples     examples
COPY --chown=opam:opam tests        tests
# Check that everything builds and the tests pass, then remove the build output
# so that the reviewer's own `dune build` / `dune test` do the work again.
RUN dune build && dune test && dune clean

ENTRYPOINT []
CMD ["bash"]

# ---------------------------------------------------------------------------
# Lean formalization: elan, Lean 4.30.0 and Mathlib v4.30.0 (prebuilt cache)
# ---------------------------------------------------------------------------
FROM ${DEBIAN_IMAGE} AS lean-base

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git less nano \
 && rm -rf /var/lib/apt/lists/* \
 && useradd --create-home --shell /bin/bash opam
USER opam
ENV PATH=/home/opam/.elan/bin:$PATH
# Login shells (bash -l, some editor terminals) reset PATH in /etc/profile.
RUN echo 'PATH="$HOME/.elan/bin:$PATH"' >> /home/opam/.profile
WORKDIR /home/opam/enchor/formal

# Builds and checks the development, then prunes what the image does not need.
FROM lean-base AS lean-build

# elan installs the Lean version named in formal/lean-toolchain on first use.
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --no-modify-path --default-toolchain none

# Fetch Mathlib and its prebuilt .olean files first, in a layer that only
# depends on the dependency pins, so that editing the Lean sources does not
# download Mathlib again.
COPY --chown=opam:opam formal/lean-toolchain formal/lakefile.toml formal/lake-manifest.json ./
RUN lake exe cache get
COPY --from=readme --chown=opam:opam /README.md /home/opam/enchor/README.md
COPY --chown=opam:opam LICENSE.md /home/opam/enchor/LICENSE.md
COPY --chown=opam:opam formal/ ./
RUN lake build

# Keep only the dependencies' compiled modules that EnChor imports (the full
# Mathlib cache is about 6 GB), then check offline that `lake build` still
# succeeds without rebuilding any of them. Finally remove EnChor's own build
# output, so that the reviewer's `lake build` checks every proof again.
COPY --chown=opam:opam docker/lean-closure.lean docker/prune-lake.sh /tmp/prune/
RUN lake env lean --run /tmp/prune/lean-closure.lean > /tmp/prune/closure.txt \
 && sh /tmp/prune/prune-lake.sh /tmp/prune/closure.txt \
 && rm -rf .lake/build
RUN --network=none lake build && rm -rf .lake/build

FROM lean-base AS lean

COPY --from=lean-build --chown=opam:opam /home/opam/.elan    /home/opam/.elan
COPY --from=lean-build --chown=opam:opam /home/opam/enchor  /home/opam/enchor

CMD ["bash"]

# ---------------------------------------------------------------------------
# Both parts (the default target)
# ---------------------------------------------------------------------------
FROM ocaml AS all

COPY --from=lean --chown=opam:opam /home/opam/.elan          /home/opam/.elan
COPY --from=lean --chown=opam:opam /home/opam/enchor/formal /home/opam/enchor/formal
ENV PATH=/home/opam/.elan/bin:$PATH
RUN echo 'PATH="$HOME/.elan/bin:$PATH"' >> /home/opam/.profile
