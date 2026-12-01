#!/bin/sh
# Removes the authors' notes about the submitted draft from a Markdown file, in
# place: lines ending in `<!-- errata -->`, and blocks from a line
# `<!-- errata:begin -->` to a line `<!-- errata:end -->`. Fails if any is
# left. The Dockerfile and docker/source.sh run it on README.md.
#
#   strip-errata.sh FILE
set -eu
f=$1
sed -e '/^<!-- errata:begin -->$/,/^<!-- errata:end -->$/d' \
    -e '/<!-- errata -->$/d' "$f" > "$f.tmp"
mv "$f.tmp" "$f"
if grep -qi 'errat' "$f"; then
  echo "$f: errata left after stripping" >&2
  exit 1
fi
