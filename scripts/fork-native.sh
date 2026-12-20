#!/usr/bin/env bash
set -uo pipefail

usage="usage: scripts/fork-native.sh [EXAMPLE.dg]...

Builds each example twice with the Rattle fork, on the build host: once from the .dg itself, which
the fork lowers natively, and once from the Rust that \`danger emit\` writes. Both run with no
variant and then with each variant the file declares, and every pair must agree on exit status and
observable output. A variant is a bug whose output may differ from run to run, so a variant whose
output differs in its numbers alone agrees in shape. Each variant runs three times
(VARIANT_ROUNDS), and two builds agree when some run of each does. The examples default to examples/*.dg.
  DANGER_BUILD_HOST  the build host's shell, as in \`danger build\`
  RATTLE             the fork's compiler on the host (default ~/f2/rattle/build/fast/rattle)
  RATTLE_SOURCES     the fork's rattle/ directory on the host, whose library both builds compile
                     from source (default ~/f2/rattle)
  FORK_NATIVE_DIR    the host directory it works in (default ~/fork-native)
The whole job on the host runs under ~/bin/lane when the host has it."

root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
examples=()
while [ $# -gt 0 ]; do
  case $1 in
    -h|--help) echo "$usage"; exit 0 ;;
    *) examples+=("$1"); shift ;;
  esac
done
[ ${#examples[@]} -gt 0 ] || examples=("$root"/examples/*.dg)
host=${DANGER_BUILD_HOST:-"ssh -o BatchMode=yes diligence \"pct exec 222 -- su - builder -c 'bash -s'\""}
rattle=${RATTLE:-'$HOME/f2/rattle/build/fast/rattle'}
sources=${RATTLE_SOURCES:-'$HOME/f2/rattle'}
remote=${FORK_NATIVE_DIR:-'$HOME/fork-native'}
run_limit=${RUN_LIMIT:-60}
variant_rounds=${VARIANT_ROUNDS:-3}

work="$root/target/fork-native"
mkdir -p "$work/src" "$work/out"
find "$work/src" "$work/out" -type f -delete
CARGO_TARGET_DIR="$root/target" cargo build -q --release --manifest-path "$root/Cargo.toml" -p dangerc || exit 1
danger="$root/target/release/danger"

plan=()
for example in "${examples[@]}"; do
  name=$(basename "${example%.dg}")
  "$danger" emit "$example" > /dev/null || { echo "$name: danger emit failed" >&2; exit 1; }
  cp -- "$example" "$work/src/$name.dg"
  cp -- "$root/target/danger/$name/$name.rs" "$work/src/$name.rs"
  plan+=("$name:")
  for variant in $(sed -n 's/^variant \([A-Za-z_][A-Za-z0-9_]*\);.*/\1/p' "$example"); do
    plan+=("$name:$variant")
  done
done

{ printf 'set -e; mkdir -p %s/src; find %s -type f -delete; exec tar -C %s/src -x\n' "$remote" "$remote" "$remote"
  tar -C "$work/src" -c .; } | timeout 600 sh -c "$host" || { echo "cannot send the sources to the build host" >&2; exit 1; }

run_script=$(cat <<EOF
set -uo pipefail
builtin cd "$sources"
source bootstrap/steps.sh
library=core,os,access,heap,global,alloc,std
inputs=()
for crate in \$(crates library/std); do
  names=\$(name "\$crate")
  for dependency in \$(dependencies "\$crate"); do names+=,\$(name "\$dependency"); done
  inputs+=("\$(name "\$crate")=$sources/\$(root "\$crate")\${names#"\$(name "\$crate")"}")
done
builtin cd "$remote"
mkdir -p bin out
for entry in ${plan[*]}; do
  name=\${entry%%:*} variant=\${entry#*:}
  features=() rounds=1
  [ -n "\$variant" ] && features=(--feature "\$name/\$variant") rounds=$variant_rounds
  for form in dg rs; do
    label=\$name.\${variant:-none}.from-\$form
    if timeout 1200 "$rattle" build --unproved --edition "\$name/2021" "\${features[@]}" --library-crates \$library \
      --crate-name "\$name" --output "bin/\$label" "\${inputs[@]}" "\$name=src/\$name.\$form,core,std" > "out/\$label.build" 2>&1; then
      for round in \$(seq 1 \$rounds); do
        timeout $run_limit "bin/\$label" > "out/\$label.\$round.out" 2> "out/\$label.\$round.err" < /dev/null
        echo \$? > "out/\$label.\$round.status"
      done
    fi
  done
done
EOF
)
{ printf 'cat > %s/run.sh << '"'"'__RUN__'"'"'\n%s\n__RUN__\n' "$remote" "$run_script"
  printf 'if [ -x ~/bin/lane ]; then ~/bin/lane 3h bash %s/run.sh; else bash %s/run.sh; fi > %s/run.log 2>&1\n' "$remote" "$remote" "$remote"
  printf 'builtin cd %s && tar -c out\n' "$remote"; } \
  | timeout 4h sh -c "$host" | tar -C "$work" -x || { echo "the builds on the build host failed" >&2; exit 1; }

observable() {
  awk '
    /value [0-9]+ chosen at ballot [0-9]+/ {
      match($0, /value [0-9]+/)
      value = substr($0, RSTART + 6, RLENGTH - 6)
      if (agreed == "") agreed = value
      else if (value != agreed) print "DISAGREEMENT: " value " and " agreed
      sub(/value [0-9]+ chosen at ballot [0-9]+/, "value V chosen at ballot B")
    }
    /newest version seen [0-9]+/ { sub(/seen [0-9]+/, "seen N") }
    { print }' "$1" | sort
}

shape() {
  sed 's/[0-9][0-9]*/N/g' "$1" | sort
}

statuses_of() {
  local found=()
  for file in "$1".*.status; do [ -f "$file" ] && found+=("$(cat "$file")"); done
  if [ ${#found[@]} -eq 0 ]; then echo no-build; else printf '%s\n' "${found[@]}" | sort -un | paste -sd, -; fi
}

agreement() {
  local dg=$1 rs=$2 variant=$3 best=NO
  for dg_status in "$dg".*.status; do
    [ -f "$dg_status" ] || continue
    for rs_status in "$rs".*.status; do
      [ -f "$rs_status" ] && [ "$(cat "$dg_status")" = "$(cat "$rs_status")" ] || continue
      local dg_out=${dg_status%.status}.out rs_out=${rs_status%.status}.out
      if [ "$(observable "$dg_out")" = "$(observable "$rs_out")" ] && ! grep -q DISAGREEMENT <(observable "$dg_out"); then
        echo yes; return
      fi
      if [ -n "$variant" ] && [ "$(shape "$dg_out")" = "$(shape "$rs_out")" ]; then best=shape; fi
    done
  done
  echo $best
}

failures=0
printf '%-18s %-16s %-9s %-9s %s\n' example variant dg rs agrees
for entry in "${plan[@]}"; do
  name=${entry%%:*} variant=${entry#*:}
  base=$work/out/$name.${variant:-none}
  dg=$(statuses_of "$base.from-dg") rs=$(statuses_of "$base.from-rs")
  agrees=$(agreement "$base.from-dg" "$base.from-rs" "$variant")
  [ "$agrees" = NO ] && failures=$((failures + 1))
  printf '%-18s %-16s %-9s %-9s %s\n' "$name" "${variant:-none}" "$dg" "$rs" "$agrees"
  for form in dg rs; do
    if [ "$(statuses_of "$base.from-$form")" = no-build ]; then
      grep -v "^lane:" "$base.from-$form.build" | sed 's/^/    /' | head -20
    fi
  done
done
echo "disagreements: $failures"
[ $failures -eq 0 ]
