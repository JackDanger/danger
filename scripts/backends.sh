#!/usr/bin/env bash
set -uo pipefail

usage="usage: scripts/backends.sh [--rounds N] [--release [--unproved]] [--variant NAME]... [EXAMPLE.dg]...

Builds each example's native program with every available back end (remote: rustc, Rattle dev,
Rattle O3, LLVM on x86-64 and LLVM on AArch64; local ARM64/Apple Silicon: rustc, plus rattle,
rattle-o3, and llvm when present), runs every build (on DANGER_BUILD_HOST, or locally on an
arm64/aarch64 host when DANGER_BUILD_HOST is unset), and compares each build's observable output,
with the variants given, and exit status with the rustc build's. The examples default to
examples/*.dg. With --rounds N, every build runs N times, interleaved, under DANGER_HEAVY_LOCK
(default ~/.cache/danger/heavy.lock), and the table gives the median, minimum and maximum of the
time each run reports. --release builds every back end as a release build, whose overflow wraps;
the Rattle builds then carry verdicts, unless --unproved is also given. DANGER_BUILD_HOST is the
build host's shell, as in \`danger build\`."

root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
rounds=1 examples=() variants=() modes=()
while [ $# -gt 0 ]; do
  case $1 in
    --rounds) rounds=$2; shift 2 ;;
    --variant) variants+=(--variant "$2"); shift 2 ;;
    --release|--unproved) modes+=("$1"); shift ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) examples+=("$1"); shift ;;
  esac
done
[ ${#examples[@]} -gt 0 ] || examples=("$root"/examples/*.dg)

host_arch=$(uname -m)
local_mode=0
if [ -n "${DANGER_BUILD_HOST:-}" ]; then
  source "$root/scripts/build-host.sh"
  backends=(rustc rattle rattle-o3 llvm llvm-aarch64)
elif [ "$host_arch" = "arm64" ] || [ "$host_arch" = "aarch64" ]; then
  local_mode=1
else
  source "$root/scripts/build-host.sh"
fi
run_limit=${RUN_LIMIT:-300}

work="$root/target/backends"
mkdir -p "$work/bin" "$work/out"
CARGO_TARGET_DIR="$root/target" cargo build -q --release --manifest-path "$root/Cargo.toml" -p dangerc || exit 1
danger="$root/target/release/danger"

if [ "$local_mode" -eq 1 ]; then
  backends=(rustc)
  has_local_rattle() {
    [ -n "${DANGER_RATTLE:-}" ] && [ -x "${DANGER_RATTLE}" ] && return 0
    for candidate in \
      "$root/rattle/rattle/build/aarch64/rattle" \
      "$root/rattle/rattle/build/rattle" \
      "$root/rattle/rattle/build/fast/rattle" \
      "$HOME/.local/share/danger/toolchain/rattle" \
      "$HOME/.cache/danger/toolchain/rattle" \
      "$HOME/Library/Application Support/danger/toolchain/rattle"; do
      [ -x "$candidate" ] && return 0
    done
    command -v rattle >/dev/null 2>&1
  }
  has_local_llvm() {
    has_local_rattle || return 1
    (command -v llc >/dev/null 2>&1 || command -v clang >/dev/null 2>&1) || return 1
    for candidate in \
      "$root/rattle/rattle/tools/mir-llvm/target/release/mir-llvm" \
      "$root/target/release/mir-llvm" \
      "$HOME/.local/share/danger/toolchain/mir-llvm" \
      "$HOME/.cache/danger/toolchain/mir-llvm" \
      "$HOME/Library/Application Support/danger/toolchain/mir-llvm"; do
      [ -x "$candidate" ] && return 0
    done
    command -v mir-llvm >/dev/null 2>&1
  }
  if has_local_rattle; then
    backends+=(rattle rattle-o3)
  fi
  if has_local_llvm; then
    backends+=(llvm)
  fi
fi

rm -f -- "$work"/bin/* "$work"/out/*.build "$work"/out/*.out "$work"/out/*.err "$work"/out/*.status

names=()
for example in "${examples[@]}"; do
  name=$(basename "${example%.dg}")
  names+=("$name")
  for backend in "${backends[@]}"; do
    options=(--backend "${backend%-aarch64}" "${variants[@]}")
    if [ "$backend" = llvm-aarch64 ]; then
      options+=(--target aarch64)
      [[ " ${modes[*]} " == *" --release "* ]] && options+=(--release)
    else
      options+=("${modes[@]}")
    fi
    if ! "$danger" build "$example" "${options[@]}" --output "$work/bin/$name.$backend" > /dev/null 2> "$work/out/$name.$backend.build"; then
      echo "$name: the $backend build failed:" >&2
      cat "$work/out/$name.$backend.build" >&2
      rm -f -- "$work/bin/$name.$backend"
    fi
  done
done

if [ "$local_mode" -eq 1 ]; then
  timeout_cmd=()
  if command -v timeout >/dev/null 2>&1; then
    timeout_cmd=(timeout "$run_limit")
  elif command -v gtimeout >/dev/null 2>&1; then
    timeout_cmd=(gtimeout "$run_limit")
  fi
  run_local_all() {
    for round in $(seq 1 "$rounds"); do
      for name in "${names[@]}"; do
        for backend in "${backends[@]}"; do
          [ -x "$work/bin/$name.$backend" ] || continue
          "${timeout_cmd[@]}" "$work/bin/$name.$backend" > "$work/out/$name.$backend.$round.out" 2> "$work/out/$name.$backend.$round.err"
          echo $? > "$work/out/$name.$backend.$round.status"
        done
      done
    done
  }
  if [ "$rounds" -gt 1 ] && command -v flock >/dev/null 2>&1; then
    lock=${DANGER_HEAVY_LOCK:-$HOME/.cache/danger/heavy.lock}
    mkdir -p "$(dirname "$lock")"
    (
      flock 9
      run_local_all
    ) 9>"$lock"
  else
    run_local_all
  fi
else
  remote_dir="$remote_root/backends"
  { printf 'set -e; mkdir -p %s/bin %s/out; find %s/bin %s/out -type f -delete; exec tar -C %s/bin -x\n' \
      "$remote_dir" "$remote_dir" "$remote_dir" "$remote_dir" "$remote_dir"; tar -C "$work/bin" -c .; } \
    | timeout 600 sh -c "$host" || { echo "cannot send the builds to the build host" >&2; exit 1; }

  run_script=$(cat <<EOF
set -uo pipefail
dir=$remote_dir
builtin cd "\$dir"
mkdir -p out
run_all() {
  for round in \$(seq 1 $rounds); do
    for name in ${names[*]}; do
      for backend in ${backends[*]}; do
        [ -x "bin/\$name.\$backend" ] || continue
        case \$backend in *-aarch64) runner=qemu-aarch64 ;; *) runner= ;; esac
        timeout $run_limit \$runner "bin/\$name.\$backend" > "out/\$name.\$backend.\$round.out" 2> "out/\$name.\$backend.\$round.err"
        echo \$? > "out/\$name.\$backend.\$round.status"
      done
    done
  done
}
if [ $rounds -gt 1 ]; then
  export -f run_all
  lock=\${DANGER_HEAVY_LOCK:-\$HOME/.cache/danger/heavy.lock}
  mkdir -p "\$(dirname "\$lock")"
  timeout 3h flock "\$lock" bash -c run_all >&2
else
  run_all >&2
fi
tar -c out
EOF
  )
  printf '%s\n' "$run_script" | timeout 4h sh -c "$host" | tar -C "$work" -x || { echo "the runs on the build host failed" >&2; exit 1; }
fi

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

milliseconds() {
  sed -nE 's/.*finished in ([0-9.]*)(µs|ms|s|ns)$/\1 \2/p' "$1" \
    | awk '{ scale = ($2 == "s") ? 1000 : ($2 == "ms") ? 1 : ($2 == "µs") ? 0.001 : 0.000001; printf "%.1f\n", $1 * scale }'
}

failures=0
printf '%-18s %-13s %-7s %-9s' example back-end status agrees
[ "$rounds" -gt 1 ] && printf ' %10s %10s %10s' median min max
printf '\n'
for name in "${names[@]}"; do
  for backend in "${backends[@]}"; do
    agrees=yes status=
    times=()
    for round in $(seq 1 "$rounds"); do
      base=$work/out/$name.$backend.$round
      if [ ! -f "$base.status" ]; then status=no-build agrees=NO; break; fi
      status=$(cat "$base.status")
      reference=$work/out/$name.rustc.$round
      if [ "$status" != "$(cat "$reference.status" 2>/dev/null)" ] \
        || [ "$(observable "$base.out")" != "$(observable "$reference.out")" ] \
        || grep -q DISAGREEMENT <(observable "$base.out"); then
        agrees=NO
      fi
      times+=("$(milliseconds "$base.err")")
    done
    [ "$agrees" = yes ] || failures=$((failures + 1))
    printf '%-18s %-13s %-7s %-9s' "$name" "$backend" "$status" "$agrees"
    if [ "$rounds" -gt 1 ] && [ ${#times[@]} -gt 0 ]; then
      printf '%s\n' "${times[@]}" | sort -n | awk '{ t[NR] = $1 } END { printf " %10.1f %10.1f %10.1f", t[int((NR + 1) / 2)], t[1], t[NR] }'
    fi
    printf '\n'
  done
done
echo "disagreements with rustc: $failures"
[ $failures -eq 0 ]
