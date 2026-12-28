#!/opt/homebrew/bin/bash
# Builds the replay harness (lower.c on the crate's tests/ref/ref.c, with UBSan and the operator asserts
# of the encoder's C twin) and replays the oracle's vectors natively. Arguments go to replay.py.
#   tools/x86-oracle/replay/run.sh                      # every vectors/*.jsonl, a table per family
#   tools/x86-oracle/replay/run.sh vectors/add.jsonl    # some files
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="${REPLAY_OUT:-/Volumes/StorSSD/rattle/scratch/w3-oracle/replay}"
mkdir -p "$out"
src="${REPLAY_LOWER:-$here/lower.c}"
nice -n 10 clang -std=c11 -O1 -g -Wall -Wno-unused-function \
  -fsanitize=undefined,unsigned-integer-overflow,implicit-conversion -fno-sanitize-recover=all \
  -include "$src" -DREPLAY_LOWER_INCLUDED "$here/harness.c" -o "$out/harness"
exec nice -n 10 python3 -B "$here/replay.py" --harness "$out/harness" "$@"
