#!/bin/sh
# Uploads the tarballs in dist/ to the GitLab project's generic package
# registry, as package `enchor-artifact` at the version named by the
# `artifact-v<VERSION>` tag on HEAD. Each machine uploads what it built, so
# the amd64 and arm64 tarballs end up in the same version. See CONTRIBUTING.md.
#
#   docker/upload.sh             # dist/enchor-{ocaml,lean}-<arch>.tar.gz and SHA256SUMS-<arch>,
#                                #   for the Docker host's own architecture
#   docker/upload.sh arm64       # the same, for another architecture (amd64 or arm64)
#   docker/upload.sh source      # dist/enchor-source.tar.gz and SHA256SUMS-source
#
# Needs a personal access token with `api` scope in GITLAB_TOKEN. GITLAB_URL
# and GITLAB_PROJECT default to this repository's GitLab project.
set -eu

cd "$(dirname "$0")/.."

: "${GITLAB_TOKEN:?set GITLAB_TOKEN to a personal access token with api scope}"
gitlab_url=${GITLAB_URL:-https://git.uwaterloo.ca}
project=${GITLAB_PROJECT:-m5jung/choreff}

what=${1:-$(docker version --format '{{.Server.Arch}}')}
case $what in
  amd64 | arm64) files="enchor-ocaml-$what.tar.gz enchor-lean-$what.tar.gz SHA256SUMS-$what" ;;
  source) files="enchor-source.tar.gz SHA256SUMS-source" ;;
  *) echo "expected amd64, arm64 or source, not: $what" >&2; exit 1 ;;
esac

# The version comes from a tag on HEAD, so that both machines upload builds of
# the same commit to the same version.
if [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  echo "uncommitted changes: the tarballs may not match HEAD" >&2; exit 1
fi
tag=$(git tag --points-at HEAD --list 'artifact-v*' | head -n 1)
if [ -z "$tag" ]; then
  echo "HEAD has no artifact-v* tag; tag it first, e.g. git tag artifact-v1.0.0-rc.1" >&2; exit 1
fi
version=${tag#artifact-v}

# Refuse tarballs built before HEAD was committed: they are from older source.
stamp=$(mktemp)
trap 'rm -f "$stamp"' EXIT
touch -t "$(git log -1 --format=%cd --date=format-local:%Y%m%d%H%M.%S)" "$stamp"
for f in $files; do
  [ -f "dist/$f" ] || { echo "missing dist/$f" >&2; exit 1; }
  [ "dist/$f" -nt "$stamp" ] || { echo "dist/$f is older than HEAD; rebuild it" >&2; exit 1; }
done

if command -v sha256sum > /dev/null; then sha="sha256sum"; else sha="shasum -a 256"; fi
sums=$(echo "$files" | tr ' ' '\n' | grep SHA256SUMS)
(cd dist && $sha -c "$sums")

encoded=$(printf %s "$project" | sed 's|/|%2F|g')
base="$gitlab_url/api/v4/projects/$encoded/packages/generic/enchor-artifact/$version"
echo "==> uploading to enchor-artifact $version ($tag, $(git rev-parse --short HEAD))"
for f in $files; do
  echo "    $f"
  curl --fail --silent --show-error --output /dev/null \
    --header "PRIVATE-TOKEN: $GITLAB_TOKEN" --upload-file "dist/$f" "$base/$f"
done
echo "==> done; files are listed under Deploy > Package registry, and download from"
echo "    $base/<file>"
