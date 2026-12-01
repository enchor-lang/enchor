#!/bin/sh
# Build the artifact's two Docker images for one architecture and save each as
# a compressed tarball in dist/, with SHA-256 checksums:
#
#   dist/enchor-ocaml-<arch>.tar.gz    (image tag enchor-ocaml)
#   dist/enchor-lean-<arch>.tar.gz     (image tag enchor-lean)
#
# Usage, from the repository root:
#
#   docker/package.sh            # the Docker host's own architecture
#   docker/package.sh arm64      # another one (amd64 or arm64)
#
# Building for an architecture other than the host's needs QEMU emulation
# registered with the Docker host and is much slower than a native build.
# Running the script once on an x86-64 machine and once on an ARM machine (for
# example an Apple Silicon Mac) gives all four tarballs.
set -eu

cd "$(dirname "$0")/.."

arch=${1:-$(docker version --format '{{.Server.Arch}}')}
case $arch in
  amd64 | arm64) ;;
  *) echo "unsupported architecture: $arch (expected amd64 or arm64)" >&2; exit 1 ;;
esac

if command -v pigz > /dev/null; then gzip=pigz; else gzip=gzip; fi
if command -v sha256sum > /dev/null; then sha="sha256sum"; else sha="shasum -a 256"; fi

# The commit the images are built from, as a label that docker/push.sh checks.
rev=$(git rev-parse HEAD)
# The images' creation date. Docker uses SOURCE_DATE_EPOCH when it is set, and
# some environments (nix develop) set it to 1980; use the commit's date.
export SOURCE_DATE_EPOCH=$(git log -1 --format=%ct)
if [ -n "$(git status --porcelain --untracked-files=no)" ]; then rev="$rev-dirty"; fi

mkdir -p dist
for part in ocaml lean; do
  echo "==> building enchor-$part for linux/$arch"
  docker build --platform "linux/$arch" --target "$part" -t "enchor-$part" \
    --label "org.opencontainers.image.revision=$rev" .
  # Every image must carry the license next to the README.
  docker run --rm --platform "linux/$arch" "enchor-$part" \
    test -f /home/opam/enchor/LICENSE.md -a -f /home/opam/enchor/README.md \
    || { echo "error: enchor-$part lacks LICENSE.md or README.md" >&2; exit 1; }
  echo "==> saving dist/enchor-$part-$arch.tar.gz"
  docker save "enchor-$part" | $gzip > "dist/enchor-$part-$arch.tar.gz"
done

cd dist
$sha "enchor-ocaml-$arch.tar.gz" "enchor-lean-$arch.tar.gz" > "SHA256SUMS-$arch"
cat "SHA256SUMS-$arch"
