#!/usr/bin/env bash
set -euo pipefail
base=$(cd -- "$(dirname -- "$0")" && pwd)
mathlib=$(cd -- "${1:?Usage: bash replay.sh /path/to/pinned/mathlib [optional-O3-donor-source-dir]}" && pwd)
donor=${2:-}
if test -n "$donor"; then donor=$(cd -- "$donor" && pwd); fi
test "$(git -C "$mathlib" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
cmp "$mathlib/lake-manifest.json" "$base/mathlib-pinned-lake-manifest.json"
lean_path=$(cd "$mathlib" && lake env printenv LEAN_PATH)
lean_bin=$(cd "$mathlib" && lake env sh -c 'command -v lean')
"$lean_bin" --version | grep -F '797c613eb9b6d4ec95db23e3e00af9ac6657f24b'
run=$(mktemp -d)
echo "Clean project source replay: $run"
cp "$base/order" "$base/SHA256SUMS" "$run/"
source_url=https://raw.githubusercontent.com/nuodeng33/open-math-lean-studies/942a443e9148528cafe9153993db879b139eb929/NeuralNetworkResearch/Formal
while IFS= read -r f; do
  if test -f "$base/src/$f"; then
    cp "$base/src/$f" "$run/"
  elif test -n "$donor"; then
    cp "$donor/$f" "$run/"
  else
    curl -fsSL --retry 2 "$source_url/$f" -o "$run/$f"
  fi
done < "$run/order"
cd "$run"
sha256sum -c SHA256SUMS
export LEAN_PATH="$run:$lean_path" LEAN_NUM_THREADS=1
while IFS= read -r f; do
  echo "=== $f"
  "$lean_bin" --trust=0 -o "${f%.lean}.olean" "$f"
done < order | tee proof-replay.log
python3 - <<'PY'
import pathlib, re
p = pathlib.Path("proof-replay.log").read_text()
reports = re.findall(r"depends on axioms: \[([^\]]*)\]", p)
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert len(reports) == 182 and all(set(re.findall(r"[^,\s]+", r)) <= allowed for r in reports)
assert len(list(pathlib.Path(".").glob("*.olean"))) == 73
assert "sorryAx" not in p and "uses 'sorry'" not in p
print("73 source objects, 182 standard-only axiom reports")
PY
