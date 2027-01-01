#!/usr/bin/env bash
# Run the macOS native checks of the named packages in turn, on one runner.
# A failed package does not stop the others; the script fails at the end.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ "${1:-}" != --one ]; then
  failed=
  for pkg in "$@"; do
    echo "::group::native-macos $pkg"
    code=0
    scripts/native-macos.sh --one "$pkg" || code=$?
    echo "::endgroup::"
    if [ "$code" != 0 ]; then
      echo "::error::native-macos $pkg failed with status $code"
      failed="$failed $pkg"
    fi
  done
  [ -z "$failed" ] || { echo "failed:$failed" >&2; exit 1; }
  exit 0
fi

pkg=$2
case "$pkg" in
  websocket)
    python3 -B websocket/occupied-run.py scripts/native-check.sh websocket
    bend websocket/check.bend -o "$RUNNER_TEMP/websocket-check.js"
    python3 -B websocket/occupied-run.py bun "$RUNNER_TEMP/websocket-check.js"
    ;;
  dns)
    scripts/native-check.sh dns
    bend dns/check.bend -o "$RUNNER_TEMP/dns-check.js"
    bun "$RUNNER_TEMP/dns-check.js"
    ;;
  process)
    scripts/native-check.sh process
    bend process/check.bend -o "$RUNNER_TEMP/process-check.js"
    bun "$RUNNER_TEMP/process-check.js"
    process/ownership-check.sh
    ;;
  secp256k1)
    brew install secp256k1
    scripts/native-check.sh secp256k1
    ;;
  *) scripts/native-check.sh "$pkg" ;;
esac
