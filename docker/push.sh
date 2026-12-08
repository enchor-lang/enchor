#!/bin/sh
# Pushes the artifact's Docker images to Docker Hub as
# <namespace>/enchor-{ocaml,lean}, at the version named by the
# `artifact-v<VERSION>` tag on HEAD. Each machine pushes the images it built
# (docker/package.sh), under a tag per architecture; `join` then combines the
# two architectures under one tag, which `docker pull` resolves to the
# puller's architecture. See CONTRIBUTING.md.
#
#   docker/push.sh          # enchor-{ocaml,lean} -> <namespace>/enchor-<part>:<VERSION>-<arch>
#   docker/push.sh join     # <VERSION>-amd64 + <VERSION>-arm64 -> <namespace>/enchor-<part>:<VERSION>
#   docker/push.sh popl27   # <VERSION> -> <namespace>/enchor-<part>:popl27, the tag README.md pulls
#
# `popl27` names the version that accompanies the paper. Only this command sets
# it, only to a release that `join` has made, and it does not move an existing
# `popl27` unless OVERWRITE=1, so later releases leave it alone.
#
# `join` also moves the `latest` tag, which `docker pull` uses when no version
# is given, to a release; to a release candidate only with LATEST=1.
#
# Run `docker login` first. The namespace is DOCKER_NAMESPACE, by default
# nether0615. A release candidate (a version with a `-`, such as 1.0.0-rc.1)
# may be pushed again, which moves its tags; a release (1.0.0) is not
# overwritten unless OVERWRITE=1.
set -eu

cd "$(dirname "$0")/.."

ns=${DOCKER_NAMESPACE:-nether0615}
mode=${1:-push}

if [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  echo "uncommitted changes: the images may not match HEAD" >&2; exit 1
fi
tag=$(git tag --points-at HEAD --list 'artifact-v*' | head -n 1)
if [ -z "$tag" ]; then
  echo "HEAD has no artifact-v* tag; tag it first, e.g. git tag artifact-v1.0.0-rc.1" >&2; exit 1
fi
version=${tag#artifact-v}
head=$(git rev-parse HEAD)

exists() { docker buildx imagetools inspect "$1" > /dev/null 2>&1; }

# Refuses to overwrite a release.
guard() {
  case $version in *-*) return 0 ;; esac
  if [ "${OVERWRITE:-0}" != 1 ] && exists "$1"; then
    echo "$1 already exists; a release is not overwritten (OVERWRITE=1 to force it)" >&2; exit 1
  fi
}

case $mode in
  push)
    for part in ocaml lean; do
      image=enchor-$part
      if ! docker image inspect "$image" > /dev/null 2>&1; then
        echo "no image $image; build it with docker/package.sh" >&2; exit 1
      fi
      rev=$(docker image inspect --format '{{ index .Config.Labels "org.opencontainers.image.revision" }}' "$image")
      if [ "$rev" != "$head" ]; then
        echo "$image was built from ${rev:-an unknown commit}, not HEAD ($head); rebuild it with docker/package.sh" >&2
        exit 1
      fi
      arch=$(docker image inspect --format '{{.Architecture}}' "$image")
      target=$ns/$image:$version-$arch
      guard "$target"
      echo "==> pushing $target ($tag, $(git rev-parse --short HEAD))"
      docker tag "$image" "$target"
      docker push "$target"
    done
    echo "==> done; once both architectures are pushed, run: docker/push.sh join"
    ;;
  join)
    for part in ocaml lean; do
      target=$ns/enchor-$part:$version
      for arch in amd64 arm64; do
        exists "$target-$arch" || { echo "missing $target-$arch; push it first" >&2; exit 1; }
      done
      guard "$target"
      echo "==> $target = $target-amd64 + $target-arm64"
      docker buildx imagetools create -t "$target" "$target-amd64" "$target-arm64"
      digest=$(docker buildx imagetools inspect "$target" | awk '$1 == "Digest:" { print $2; exit }')
      echo "    $ns/enchor-$part@$digest"
      case $version in
        *-*) latest=${LATEST:-0} ;;
        *) latest=1 ;;
      esac
      if [ "$latest" = 1 ]; then
        echo "==> $ns/enchor-$part:latest = $target"
        docker buildx imagetools create -t "$ns/enchor-$part:latest" "$target"
      fi
    done
    ;;
  popl27)
    case $version in
      *-*) echo "$version is a release candidate; popl27 must name a release" >&2; exit 1 ;;
    esac
    # Check both images first, so that the two tags are not left out of step.
    for part in ocaml lean; do
      exists "$ns/enchor-$part:$version" \
        || { echo "missing $ns/enchor-$part:$version; run docker/push.sh join first" >&2; exit 1; }
      if [ "${OVERWRITE:-0}" != 1 ] && exists "$ns/enchor-$part:popl27"; then
        echo "$ns/enchor-$part:popl27 already exists (OVERWRITE=1 to move it)" >&2; exit 1
      fi
    done
    for part in ocaml lean; do
      echo "==> $ns/enchor-$part:popl27 = $ns/enchor-$part:$version"
      docker buildx imagetools create -t "$ns/enchor-$part:popl27" "$ns/enchor-$part:$version"
    done
    ;;
  *) echo "usage: docker/push.sh [join | popl27]" >&2; exit 1 ;;
esac
