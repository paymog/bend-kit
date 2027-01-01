#!/usr/bin/env bash
# Local feedback only. The package gate and BendTT do not use traces.
set -euo pipefail
if [[ $# != 1 || $1 != *.bend || ! -f $1 ]]; then
  echo 'usage: scripts/check-cached.sh <file.bend>' >&2
  exit 2
fi
if [[ -n ${CI:-} && ${BEND_CACHE_ADVISORY:-} != 1 ]]; then
  exec bend "$1" --check-only
fi

# The binary distribution omits the TypeScript checker that bend-cache loads.
version=2.0.40
rev=624dd9f4607cd29b0871a9b96d413bfb11e92f52
sha=9ccf56837e6399181934c3f152679c34c32d2d3ea4d91e05bece99023f69c67d
if ! grep -Fxq "VER=$version" "$(dirname "$0")/install-bend.sh"; then
  echo 'Update the bend-cache source pin to match scripts/install-bend.sh.' >&2
  exit 2
fi

exec 9>>/tmp/bend-kit-bend.lock
flock 9
root=${XDG_CACHE_HOME:-$HOME/.cache}/bend-kit
src=$root/bend-$rev
if [[ ! -d $src ]]; then
  mkdir -p "$root"
  tmp=$(mktemp -d "$root/install.XXXXXXXX")
  trap 'rm -rf "$tmp"' EXIT
  curl --proto '=https' --proto-redir '=https' --tlsv1.2 -fsSL \
    --connect-timeout 15 --max-time 120 -o "$tmp/source.tar.gz" \
    "https://codeload.github.com/bendlang/bend/tar.gz/$rev"
  (cd "$tmp" && echo "$sha  source.tar.gz" | shasum -a 256 -c - >&2)
  tar -xzf "$tmp/source.tar.gz" -C "$tmp" "bend-$rev/bend2" "bend-$rev/tools/bend-cache/src/cache.ts"
  mv "$tmp/bend-$rev" "$src"
  rm -rf "$tmp"
  trap - EXIT
fi

# Bend keys traces by definition name, so distinct entry files can overwrite one another.
dir=$(cd "$(dirname "$1")" && { git rev-parse --show-prefix 2>/dev/null || pwd -P; })
entry=${dir%/}/${1##*/}
ulimit -Ss 6144
exec timeout 300 bun "$src/tools/bend-cache/src/cache.ts" "$1" \
  --bend "$src/bend2" --cache "$root/traces/${entry#/}.json" --stats
