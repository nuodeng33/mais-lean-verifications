#!/usr/bin/env bash
set -euo pipefail
math=$(realpath "$1"); old=$(realpath "$2"); new=$(realpath -m "$3")
lean="${4:-lean}"
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
test "$(git -C "$math" rev-parse HEAD)" = 31ce06eaadf4a200c0e1407c5f10953cf606b8f8
"$lean" --version | grep -q 0b77e12952ad39077d80d8bd6b66d601f225c321
test -f "$old/O53OriginalPDFCorollary.olean"
mkdir "$new"
export LEAN_NUM_THREADS=1 LEAN_PATH="$old:$math/.lake/build/lib/lean"
for p in "$math"/.lake/packages/*/.lake/build/lib/lean; do
  test ! -d "$p" || LEAN_PATH="$LEAN_PATH:$p"
done
"$lean" --trust=0 -j1 -o "$new/O54OriginalNonApplicability.olean" O54OriginalNonApplicability.lean | tee "$new/replay.log"
grep -q "original_O54_no_normalized_selection_constants' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$new/replay.log"
