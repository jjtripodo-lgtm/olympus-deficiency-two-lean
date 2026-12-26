#!/usr/bin/env bash
# Clean independent direct source replay, NOT protected Comparator.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
: "${LEAN_BIN:=lean}"
: "${EXTERNAL_LEAN_PATH:?pinned external Mathlib/dependency paths only}"
: "${REPLAY_OUT:?new writable evidence directory}"
(cd "$src" && sha256sum -c SHA256SUMS)
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/solution" "$scratch/challenge" "$REPLAY_OUT"
while IFS= read -r mod; do
  f="${mod//.//}.lean"
  mkdir -p "$scratch/solution/$(dirname "$f")"
  cp "$src/$f" "$scratch/solution/$f"
done < "$src/SOURCE_ORDER.txt"
cp "$src/Challenge.lean" "$src/ChallengeSignatures.lean" "$scratch/challenge/"
cp "$src/SolutionSignatures.lean" "$scratch/solution/"
(
  cd "$scratch/solution"
  export LEAN_PATH="$PWD:$EXTERNAL_LEAN_PATH"
  while IFS= read -r mod; do
    f="${mod//.//}"
    echo "=== $mod ==="
    "$LEAN_BIN" --trust=0 -DwarningAsError=true -j1 -t0 -o "$f.olean" "$f.lean"
  done < "$src/SOURCE_ORDER.txt"
  "$LEAN_BIN" --trust=0 -DwarningAsError=true -j1 -t0 SolutionSignatures.lean > "$scratch/solution_signatures.txt"
) > "$REPLAY_OUT/fresh_solution_stdout.txt" 2> "$REPLAY_OUT/fresh_solution_stderr.txt"
test ! -s "$REPLAY_OUT/fresh_solution_stderr.txt"
(
 cd "$scratch/challenge"
 LEAN_PATH="$EXTERNAL_LEAN_PATH" "$LEAN_BIN" --trust=0 -DwarningAsError=false -j1 -t0 -o Challenge.olean Challenge.lean
 LEAN_PATH="$PWD:$EXTERNAL_LEAN_PATH" "$LEAN_BIN" --trust=0 -DwarningAsError=true -j1 -t0 ChallengeSignatures.lean > "$scratch/challenge_signatures.txt"
) > "$REPLAY_OUT/challenge_stdout.txt" 2> "$REPLAY_OUT/challenge_stderr.txt"
test ! -s "$REPLAY_OUT/challenge_stderr.txt"
cp "$scratch/challenge_signatures.txt" "$scratch/solution_signatures.txt" "$REPLAY_OUT/"
cmp "$scratch/challenge_signatures.txt" "$scratch/solution_signatures.txt"
echo STANDALONE_V7_MODERN_FRESH_STRICT_REPLAY_PASS
