#!/bin/sh
# Shrinks formal/.lake/packages for the Lean Docker image (see Dockerfile).
#
#   prune-lake.sh CLOSURE    run in formal/; CLOSURE lists the modules to keep
#
# `lake build` only checks the modules that EnChor imports, so the compiled
# files of every other module of the dependencies are deleted: about 95% of
# Mathlib. Their sources stay. The git history of each dependency is cut down
# to the commit pinned in lake-manifest.json.
set -eu
closure=$1

for pkg in .lake/packages/*; do
  # Executables built by `lake exe cache get`.
  rm -rf "$pkg/.lake/build/bin"
  for dir in "$pkg/.lake/build/lib/lean" "$pkg/.lake/build/ir"; do
    [ -d "$dir" ] || continue
    # A/B/C.olean, A/B/C.olean.hash, A/B/C.c, ... belong to module A.B.C.
    find "$dir" -type f -printf '%P\n' \
    | awk -v d="$dir" 'NR == FNR { keep[$0] = 1; next }
        { n = split($0, a, "/"); m = ""
          for (i = 1; i < n; i++) m = m a[i] "."
          b = a[n]; sub(/\..*/, "", b); m = m b
          if (!(m in keep)) print d "/" $0 }' "$closure" - \
    | tr '\n' '\0' | xargs -0 -r rm -f
    find "$dir" -type d -empty -delete
  done
done

# Lake checks dependencies out at a detached commit, so every ref can go.
for pkg in .lake/packages/*; do
  ( cd "$pkg"
    if git symbolic-ref -q HEAD > /dev/null; then
      echo "$pkg: HEAD is not detached" >&2; exit 1
    fi
    git rev-parse HEAD > .git/shallow
    rm -rf .git/refs/heads/* .git/refs/remotes .git/refs/tags .git/packed-refs .git/logs
    git gc --prune=now --quiet )
done
