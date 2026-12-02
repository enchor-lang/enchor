#!/bin/sh
# Saves the committed source of the artifact as dist/enchor-source.tar.gz,
# with its SHA-256 checksum in dist/SHA256SUMS-source. Development files are
# left out (they are marked export-ignore in .gitattributes), and the authors'
# notes are stripped from README.md (docker/strip-errata.sh).
#
#   docker/source.sh          # the current commit
#   docker/source.sh REV      # another commit
set -eu

cd "$(dirname "$0")/.."

rev=${1:-HEAD}
if [ "$rev" = HEAD ] && [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  echo "warning: uncommitted changes are not included" >&2
fi
if command -v sha256sum > /dev/null; then sha="sha256sum"; else sha="shasum -a 256"; fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git archive --format=tar --prefix=enchor/ "$rev" | tar -x -C "$tmp"
sh docker/strip-errata.sh "$tmp/enchor/README.md"
# The archive must carry the license (LICENSE.md, not export-ignored).
if [ ! -f "$tmp/enchor/LICENSE.md" ]; then
  echo "error: LICENSE.md is missing from the archive" >&2; exit 1
fi

mkdir -p dist
tar -C "$tmp" -czf dist/enchor-source.tar.gz enchor
echo "==> dist/enchor-source.tar.gz from $(git rev-parse --short "$rev^{commit}")"
cd dist
$sha enchor-source.tar.gz > SHA256SUMS-source
cat SHA256SUMS-source
