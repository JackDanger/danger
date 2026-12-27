#!/usr/bin/env bash
# test-toolchain-builds.sh DANGER: build and run a program with each Rattle back end of the installed
# toolchain, and on x86-64 build it for ARM64 too, which takes the library that the scripts keep.
set -euo pipefail
danger=${1:?usage: test-toolchain-builds.sh DANGER}
values=$(dirname "${BASH_SOURCE[0]}")/large-values.rs
work=$(mktemp -d)
trap 'find "$work" -depth -delete' EXIT
cat > "$work/smoke.rs" <<'RS'
use std::collections::HashMap;

fn main() {
    let words = ["lock", "wait", "lock"];
    let mut counts: HashMap<&str, u32> = HashMap::new();
    for word in words {
        *counts.entry(word).or_insert(0) += 1;
    }
    let at = std::env::args().count() + 1;
    println!("{} {}", counts["lock"], words[at]);
    println!("{}", words[at + 1]);
}
RS
for backend in rattle rattle-o3; do
  for mode in '' '--release --unproved'; do
    # shellcheck disable=SC2086
    if "$danger" run "$work/smoke.rs" --backend "$backend" $mode > "$work/out" 2> "$work/err"; then
      echo "$backend $mode: an index past the end did not stop the program" >&2
      exit 1
    fi
    if [[ $(cat "$work/out") != "2 lock" ]] || ! grep -q 'index out of bounds' "$work/err"; then
      echo "$backend $mode: the program did not build, or ran wrong" >&2
      cat "$work/out" "$work/err" >&2
      exit 1
    fi
    # shellcheck disable=SC2086
    sums=$("$danger" run "$values" --backend "$backend" $mode)
    if [[ $sums != "860570201654474912 16777402497033199385 11959985408107848477 13785849589095411510" ]]; then
      echo "$backend $mode: large values changed: $sums" >&2
      exit 1
    fi
    echo "$backend ${mode:-debug}: ok"
  done
  if [[ $(uname -m) == x86_64 ]]; then
    "$danger" build "$work/smoke.rs" --backend "$backend" --target aarch64 -o "$work/arm64"
    [[ -s $work/arm64 ]]
    echo "$backend for aarch64: ok"
  fi
done
