#!/usr/bin/env bash
# Print the named packages whose changes can alter runtime behavior. Read changed paths on stdin.
# Laws, proofs, docs, and VERSION cannot, so the macOS and live lanes skip them.
set -euo pipefail
changed=$(cat)
for pkg in "$@"; do
  grep -E "^$pkg/" <<<"$changed" | grep -qvE '(^|/)(LAWS|PROOF)\.bend$|-proof\.bend$|\.md$|/VERSION$' && echo "$pkg"
done || true
