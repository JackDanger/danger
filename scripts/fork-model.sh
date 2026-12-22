#!/usr/bin/env bash
set -uo pipefail

usage="usage: scripts/fork-model.sh [EXAMPLE.dg]...

Checks each example's model build with the Rattle fork's explorer, on the build host, and sets
each verdict beside the file's own \`expect\` line and \`danger check\`'s verdict. Each \`expect\`
line that names no model is one run, with the variants it lists. On the host, \`rattle mir --danger-model\`
lowers the file as its model, a plain run of it prints the explorer options its invariants,
properties and fairness ask for, and \`rattle interpret --explore\` judges it with those options; a
\`--daemon\` option is dropped while the explorer doesn't list it in its help.
A verdict agrees when it is the \`expect\` line's; an explorer search that stopped at its bound is
INCOMPLETE, which agrees with nothing. The examples default to examples/*.dg.
  DANGER_BUILD_HOST  the build host's shell, as in \`danger build\`
  RATTLE             the fork's compiler on the host (default DANGER_FORK_ROOT/rattle/rattle/build/fast/rattle)
  RATTLE_SOURCES     the fork's rattle/ directory on the host, whose library the model builds use
                     (default DANGER_FORK_ROOT/rattle/rattle)
  FORK_MODEL_DIR     the host directory it works in (default DANGER_FORK_ROOT/fork-model)
  PREEMPTIONS        the explorer's --preemptions (default 2)
  MAX_STATES         optional per-search --max-states limit
  EXPLORE_LIMIT      seconds each exploration may take (default 900)
  CHECK_LIMIT        seconds each \`danger check\` may take (default 600)
  EXTRA_OPTIONS      more explorer options for every run, such as --sequential
The whole job on the host runs as \`DANGER_LANE 4h bash ...\` (default timeout); give the job a
lane with more than 2 GB if the host has lanes, since an exploration of 100000 states can pass that."

root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
examples=()
while [ $# -gt 0 ]; do
  case $1 in
    -h|--help) echo "$usage"; exit 0 ;;
    *) examples+=("$1"); shift ;;
  esac
done
[ ${#examples[@]} -gt 0 ] || examples=("$root"/examples/*.dg)
source "$root/scripts/build-host.sh"
rattle=${RATTLE:-$remote_root/rattle/rattle/build/fast/rattle}
sources=${RATTLE_SOURCES:-$remote_root/rattle/rattle}
remote=${FORK_MODEL_DIR:-$remote_root/fork-model}
preemptions=${PREEMPTIONS:-2}
max_states=${MAX_STATES:-}
explore_limit=${EXPLORE_LIMIT:-900}
check_limit=${CHECK_LIMIT:-600}
extra_options=${EXTRA_OPTIONS:-}

work="$root/target/fork-model"
mkdir -p "$work/src" "$work/out" "$work/check"
find "$work/src" "$work/out" "$work/check" -type f -delete
CARGO_TARGET_DIR="$root/target" cargo build -q --release --manifest-path "$root/Cargo.toml" -p dangerc || exit 1
danger="$root/target/release/danger"

expectations_of() {
  sed -n 's/^expect \[\([^]]*\)\] *=> *\([a-z]*\) *\([A-Za-z_0-9]*\) *;.*/\1|\2 \3/p' "$1" | while IFS='|' read -r variants verdict; do
    echo "$(echo "$variants" | tr -d ' ' | tr ',' '+')|${verdict% }"
  done
}

verdict_of() {
  local log=$1 line
  line=$(grep -a -m1 -E '^(INVARIANT|TRANSITION|REFINEMENT|LIVENESS) VIOLATED: `' "$log")
  if [ -n "$line" ]; then
    local name=${line#*\`}
    name=${name%%\`*}
    name=$(echo "$name" | sed -E 's/^.*__dg_(invariant|from|to)__//; s/,.*$//; s/__[0-9]+$//; s/\[.*$//')
    echo "violates $name"
    return
  fi
  if grep -a -q -E '^BARRIER ABORT' "$log"; then echo barrier; return; fi
  if grep -a -q -E '^OVERFLOW|Overflow|attempt to (add|subtract|multiply|negate|shift left|shift right) with overflow|overflowed' "$log"; then echo overflow; return; fi
  if grep -a -q -E '^ASSERTION FAILED|panicked|Panic|aborted' "$log"; then echo assertion; return; fi
  if grep -a -q -E '^DEADLOCK|BLOCKED FOREVER|deadlocked' "$log"; then echo deadlock; return; fi
  if grep -a -q -E '^LEAK' "$log"; then echo leak; return; fi
  if grep -a -q 'RESULT: PASS' "$log"; then echo pass; return; fi
  if grep -a -q 'RESULT: INCOMPLETE' "$log"; then echo incomplete; return; fi
  echo error
}

plan=()
declare -A expected
for example in "${examples[@]}"; do
  name=$(basename "${example%.dg}")
  cp -- "$example" "$work/src/$name.dg"
  while IFS='|' read -r variants verdict; do
    plan+=("$name:$variants")
    expected[$name:$variants]=$verdict
  done < <(expectations_of "$example")
done

for entry in "${plan[@]}"; do
  name=${entry%%:*} variant=${entry#*:}
  arguments=()
  for one in ${variant//+/ }; do arguments+=(--variant "$one"); done
  timeout "$check_limit" "$danger" check "$work/src/$name.dg" "${arguments[@]}" > "$work/check/$name.${variant:-none}.log" 2>&1 &
done

{ printf 'set -e; mkdir -p %s/src; find %s -type f -delete; exec tar -C %s/src -x\n' "$remote" "$remote" "$remote"
  tar -C "$work/src" -c .; } | timeout 600 sh -c "$host" || { echo "cannot send the sources to the build host" >&2; exit 1; }

run_script=$(cat <<EOF
set -uo pipefail
library=core,os,access,heap,global,alloc,std
crates=(core os access heap global alloc std)
declare -A below=([core]="" [os]="core" [access]="core os" [heap]="core access os" [global]="core"
  [alloc]="core global" [std]="core access alloc global heap os")
builtin cd "$remote"
mkdir -p lib bin out
interfaces() { for c in "\$@"; do echo --interface lib/\$c.rti --codegen-interface lib/\$c.rtc; done; }
for c in "\${crates[@]}"; do
  root=$sources/library/\$c/src/lib.rt
  common="--library-crates \$library --crate-name \$c \$(interfaces \${below[\$c]})"
  timeout 1200 $rattle interface \$common --output lib/\$c.rti \$root > out/library.log 2>&1 || { cat out/library.log; exit 1; }
  timeout 1200 $rattle codegen-interface \$common --output lib/\$c.rtc \$root > out/library.log 2>&1 || { cat out/library.log; exit 1; }
  timeout 1200 $rattle mir \$common --output lib/\$c.rtm \$root > out/library.log 2>&1 || { cat out/library.log; exit 1; }
done
mirs=()
for c in "\${crates[@]}"; do mirs+=(lib/\$c.rtm); done
for entry in ${plan[*]}; do
  name=\${entry%%:*} variant=\${entry#*:}
  features=()
  for one in \${variant//+/ }; do features+=(--feature "\$name/\$one"); done
  label=\$name.\${variant:-none}
  if ! timeout 1200 $rattle mir --danger-model --library-crates \$library --crate-name "\$name" \$(interfaces "\${crates[@]}") \
    "\${features[@]}" --edition "\$name/2021" --output "bin/\$label.rtm" "src/\$name.dg" > "out/\$label.build" 2>&1; then
    echo "MODEL BUILD FAILED" > "out/\$label.log"
    continue
  fi
  timeout 120 $rattle interpret --explore --replay 0 --model-heap --crate-name "\$name" --output "bin/\$label.end" "\${mirs[@]}" "bin/\$label.rtm" \
    > "out/\$label.run" 2> "out/\$label.start" < /dev/null || true
  options=\$(sed -n 's/^danger: explore //p' "out/\$label.run" "out/\$label.start" | head -1)
  if [ -z "\$options" ]; then
    echo "MODEL OPTIONS MISSING" > "out/\$label.log"
    continue
  fi
  if ! $rattle --help 2>&1 | grep -q -- --daemon; then
    options=\$(echo "\$options" | sed -E 's/--daemon [^ ]+//')
  fi
  echo "\$options" > "out/\$label.options"
  start=\$SECONDS
  timeout $explore_limit $rattle interpret --explore --model-heap --preemptions $preemptions \
    ${max_states:+--max-states $max_states} $extra_options \$options --crate-name "\$name" --output "bin/\$label.end" "\${mirs[@]}" "bin/\$label.rtm" \
    > "out/\$label.log" 2>&1 < /dev/null
  echo "exit \$? in \$((SECONDS - start)) s" >> "out/\$label.log"
done
EOF
)
{ printf 'cat > %s/run.sh << '"'"'__RUN__'"'"'\n%s\n__RUN__\n' "$remote" "$run_script"
  printf '"${DANGER_LANE:-timeout}" 4h bash %s/run.sh > %s/run.log 2>&1\n' "$remote" "$remote"
  printf 'builtin cd %s && tar -c out run.log\n' "$remote"; } \
  | timeout 5h sh -c "$host" | tar -C "$work" -x || { echo "the model checks on the build host failed" >&2; exit 1; }
wait

mismatches=0
printf '%-18s %-30s %-26s %-26s %-26s %-10s %s\n' example variant expect "danger check" "fork model" states time
for entry in "${plan[@]}"; do
  name=${entry%%:*} variant=${entry#*:}
  label=$name.${variant:-none}
  expected=${expected[$entry]}
  checked=$(verdict_of "$work/check/$label.log")
  explored=$(verdict_of "$work/out/$label.log")
  states=$(grep -a -o -E 'RESULT: [A-Z]+, [0-9]+ states' "$work/out/$label.log" | grep -o -E '[0-9]+' | tail -1)
  seconds=$(grep -a -o -E 'in [0-9]+ s$' "$work/out/$label.log" | tail -1)
  [ "$explored" = "$expected" ] || mismatches=$((mismatches + 1))
  printf '%-18s %-30s %-26s %-26s %-26s %-10s %s\n' "$name" "${variant:-none}" "${expected:-none}" "$checked" "$explored" "${states:--}" "${seconds#in }"
done
grep -h -A8 -E '^error' "$work"/out/*.build 2>/dev/null | head -40 | sed 's/^/    /'
echo "mismatches with expect lines: $mismatches"
[ $mismatches -eq 0 ]
