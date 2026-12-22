#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/cargo-survey.sh [--timeout SECONDS] PREPARED [REPORT]

Compiles every crate of a Cargo build that \`danger build\` prepared, through its interface and MIR,
on the build host, and goes on past a crate that fails, so one run names every crate the Rust
dialect refuses instead of the first. PREPARED is the prepared/ folder a Cargo build leaves under
its work folder (\`danger build -v\` prints it; it holds crates.tsv, options.txt and units/).
Prints one line per crate, tab-separated: its name, compiled, failed or blocked, and for a failure
its first error and where it is, or for a blocked crate the dependencies that failed. REPORT, if
given, also receives each failed crate's first 60 lines of diagnostics.
Nothing is linked and no proof runs. --timeout caps each compiler step (default 600).
  DANGER_BUILD_HOST as in \`danger build\`; RATTLE, RATTLE_SOURCES, RATTLE_LIBRARY and MIR_CACHE
  there as in cargo-build.sh."

limit=600 positional=()
while [ $# -gt 0 ]; do
  case $1 in
    --timeout) limit=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    -*) echo "$usage" >&2; exit 2 ;;
    *) positional+=("$1"); shift ;;
  esac
done
[ ${#positional[@]} -ge 1 ] && [ ${#positional[@]} -le 2 ] || { echo "$usage" >&2; exit 2; }
[[ $limit =~ ^[0-9]+$ ]] || { echo "$usage" >&2; exit 2; }
prepared=${positional[0]} report=${positional[1]:-}
[ -f "$prepared/crates.tsv" ] && [ -f "$prepared/options.txt" ] && [ -d "$prepared/units" ] ||
  { echo "$prepared is not a prepared Cargo build: it needs crates.tsv, options.txt and units/" >&2; exit 2; }

root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
source "$root/scripts/build-host.sh"

inner=$(cat <<'INNER'
set -euo pipefail
work=$(mktemp -d "${TMPDIR:-/tmp}/danger-survey.XXXXXX")
trap 'rm -rf "$work"' EXIT
base64 -d | tar -C "$work" -xz
dir=$work/prepared
fork_root=${DANGER_FORK_ROOT:-$HOME/danger-fork}
rattle=${RATTLE:-$fork_root/rattle/rattle/build/rattle}
sources=${RATTLE_SOURCES:-$fork_root/rattle/rattle}
bazel_library=${RATTLE_LIBRARY:-$sources/bazel-bin/library}
if [ -n "${MIR_LLVM:-}" ]; then
  mir_llvm=$MIR_LLVM
elif [ -x "$sources/tools/mir-llvm/target/release/mir-llvm" ]; then
  mir_llvm=$sources/tools/mir-llvm
else
  mir_llvm=$fork_root/mir-llvm
fi
[ -x "$rattle" ] || { echo "no Rattle compiler at $rattle. Set RATTLE on the build host." >&2; exit 1; }
panic_options=() build_mode=debug backend=llvm
source "$work/rattle-library.sh"
options=()
while IFS= read -r word; do [ -z "$word" ] || options+=("${word//@DIR@/$dir}"); done < "$dir/options.txt"
out=$dir/out
mkdir -p "$out"
library_interfaces=()
for crate in core std; do
  library_interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
done
declare -A status
while IFS=$'\t' read -r name root deps; do
  failed=()
  interfaces=("${library_interfaces[@]}")
  if [ "$deps" != - ]; then
    IFS=, read -r -a below <<< "$deps"
    for dep in "${below[@]}"; do
      [ "${status[$dep]:-}" = compiled ] || failed+=("$dep")
      interfaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc")
    done
  fi
  if [ ${#failed[@]} -gt 0 ]; then
    status[$name]=blocked
    printf '%s\tblocked\t%s\n' "$name" "$(IFS=,; echo "${failed[*]}")"
    continue
  fi
  common=(--crate-name "$name" --library-crates "$crate_list" ${options[@]+"${options[@]}"} "${interfaces[@]}")
  log=$out/$name.log
  if (cd -- "$dir" && timeout "$LIMIT" "$rattle" interface "${common[@]}" --output "$out/$name.rti" --codegen-output "$out/$name.rtc" "$dir/$root" &&
      timeout "$LIMIT" "$rattle" mir "${common[@]}" --output "$out/$name.rtm" "$dir/$root") > "$log" 2>&1; then
    status[$name]=compiled
    printf '%s\tcompiled\t\n' "$name"
  else
    status[$name]=failed
    first=$(grep -m1 -E '^error' "$log" || tail -n1 "$log")
    where=$(grep -m1 -E '^ *--> ' "$log" | sed -E 's/^ *--> //; s#.*/registry/src/[^/]*/##; s#.*/prepared/##' || true)
    first=${first%$'\r'}
    printf '%s\tfailed\t%s\t%s\n' "$name" "$first" "$where"
    { printf '==> %s\n' "$name"; head -n 60 "$log"; } >&2
  fi
done < "$dir/crates.tsv"
INNER
)

stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
cp "$root/scripts/rattle-library.sh" "$stage/"
ln -s "$(realpath "$prepared")" "$stage/prepared"
payload=$(tar -C "$stage" -chz rattle-library.sh prepared | base64 -w0)
script="LIMIT=$limit bash -c $(printf '%q' "$inner") <<'PAYLOAD'
$payload
PAYLOAD"
if [ -n "$report" ]; then
  printf '%s\n' "$script" | sh -c "$host" 2> "$report"
else
  printf '%s\n' "$script" | sh -c "$host" 2> /dev/null
fi
