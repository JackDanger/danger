#!/usr/bin/env bash
set -euo pipefail

usage="usage: rattle-verdict.sh [-O3] [--release] [--feature NAME]... SOURCE.rs OUTPUT

Proves a single-file Danger native program safe with the Rattle fork, on the build host, and
writes the executable that the verdict compiles. A failed proof fails the script. The steps are
Bazel's for a program: the crate's bodies, its theorem against the proved standard library's
contracts, and the verdict that links every crate's theorem and compiles their MIR. A .rs file has
no contracts, so the theorem says only that the program is safe. The crate's proofs/Lib.antt makes
Rattle's auto the default tactic, which closes the range goals of the shifts that --release masks.

Every step reads the kit that scripts/rattle-proof-kit.sh pins, never the shared checkout. It runs
from the kit's src/ with the logic's roots as Bazel gives them, and starts with an empty cache of
its own. The script runs under the host's \`light\`, beside any lane job, in 2 GiB of memory with
no swap and 10 minutes: each example's verdict takes 5 to 8 s and fits.
  RATTLE_PROOFS   the kit (default ~/dg/proofs/current, or with --release ~/dg/proofs/current-release,
                  whose standard library Bazel proved without debug assertions)"

arguments=("$@") level=() options_in=() positional=()
while [ $# -gt 0 ]; do
  case $1 in
    -O3) level=(-O3); shift ;;
    --release) options_in+=(release); shift ;;
    --feature) options_in+=("feature=$2"); shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) positional+=("$1"); shift ;;
  esac
done
[ ${#positional[@]} -eq 2 ] || { echo "$usage" >&2; exit 2; }

if [ -z "${RATTLE_VERDICT_SCOPED:-}" ]; then
  exec env RATTLE_VERDICT_SCOPED=1 "$HOME/bin/light" 10m bash "$0" "${arguments[@]}"
fi

source_file=$(realpath "${positional[0]}") output=$(realpath "${positional[1]}")
name=$(basename "$source_file" .rs)
default_kit=current
[[ " ${options_in[*]} " == *" release "* ]] && default_kit=current-release
kit=${RATTLE_PROOFS:-$HOME/dg/proofs/$default_kit}
[ -s "$kit/linux_logic.list" ] || { echo "no proof kit at $kit; run scripts/rattle-proof-kit.sh on this host, with --release-library for a release kit" >&2; exit 1; }
kit=$(realpath "$kit")
rattle=$kit/rattle
crates=(core os access global alloc heap std)

options=(--edition "$name/2021")
for option in "${options_in[@]}"; do
  case $option in
    release) options+=(--no-debug-assertions "$name") ;;
    feature=*) options+=(--feature "$name/${option#feature=}") ;;
  esac
done
theorem_logic=() verdict_logic=()
while read -r root; do theorem_logic+=(--logic "$root"); done < "$kit/logic.list"
while read -r root; do verdict_logic+=(--logic "$root"); done < "$kit/linux_logic.list"

work=$(mktemp -d "$output.proof.XXXXXX")
trap 'find "$work" -type f -delete; find "$work" -depth -type d -empty -delete' EXIT
mkdir "$work/theorem.cache" "$work/verdict.cache"
printf '%s\n' "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic" > "$work/Lib.antt"
interfaces=() contracts=() bodies=() theorems=()
for crate in core std; do
  interfaces+=(--interface "$kit/library/$crate/$crate.rti" --codegen-interface "$kit/library/$crate/$crate.rtc")
done
for crate in "${crates[@]}"; do
  contracts+=(--contracts "$kit/library/$crate/$crate.contracts")
  bodies+=(--bodies "$kit/library/$crate/$crate.rtb")
  theorems+=("$kit/library/$crate/$crate.theorem")
done
export GLIBC_TUNABLES=glibc.malloc.top_pad=67108864:glibc.malloc.hugetlb=1:glibc.malloc.tcache_count=1000
in_kit() { env -C "$kit/src" "$rattle" "$@"; }

started=$SECONDS
in_kit bodies --crate-name "$name" "${options[@]}" --threads 1 --output "$work/$name.rtb" \
  --export-output "$work/$name.rtg" "${interfaces[@]}" "$source_file"
in_kit theorem --crate-name "$name" "${options[@]}" --output "$work/theorem" --threads 12 \
  --logic-hashes "$kit/bazel/logic.hashes" "${theorem_logic[@]}" --checked-logic "$kit/bazel/checked_logic" \
  "${interfaces[@]}" "${contracts[@]}" --antt "Lib.antt=$work/Lib.antt" --untracked "$source_file"
in_kit verdict --crate-name "$name" "${options[@]}" --output "$work/verdict" --threads 12 \
  --logic-hashes "$kit/bazel/linux_logic.hashes" "${verdict_logic[@]}" --checked-logic "$kit/bazel/checked_linux_logic" \
  "${level[@]}" --no-fallback "${bodies[@]}" --bodies "$work/$name.rtb" "${theorems[@]}" "$work/theorem"
mv -- "$work/verdict" "$output"
echo "rattle-verdict: $name proved in $((SECONDS - started)) s with kit $(basename "$kit")" >&2
