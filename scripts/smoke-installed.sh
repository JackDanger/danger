#!/usr/bin/env bash
# Exercise a clean installation away from both the checkout and its cache.
set -euo pipefail
prefix=$(cd "${1:?supply a Danger install prefix}" && pwd -P)
cli="$prefix/bin/danger"
work=$(mktemp -d "${TMPDIR:-/tmp}/danger-installed.XXXXXXXX")
trap 'cd /; find "$work" -depth -delete' EXIT
cd "$work"
unset DANGER_HOME DANGER_BUILD_HOST RATTLE RATTLE_SOURCES DANGER_TOOLCHAIN
export CARGO_NET_OFFLINE=true DANGER_TARGET_DIR="$work/cache" CARGO_TARGET_DIR="$work/target"
"$cli" --version
"$cli" completions bash > "$work/danger.bash"
bash -n "$work/danger.bash"
(
    source "$work/danger.bash"
    COMP_WORDS=(danger build --backend ra)
    COMP_CWORD=3
    _danger
    [[ "${COMPREPLY[*]}" == 'rattle rattle-o3' ]]
    COMP_WORDS=(danger +stable b --ba)
    _danger
    [[ "${COMPREPLY[*]}" == '--backend' ]]
    COMP_WORDS=(danger +stable c --explorer m)
    COMP_CWORD=4
    _danger
    [[ "${COMPREPLY[*]}" == 'mir' ]]
)
if command -v zsh >/dev/null; then "$cli" completions zsh | zsh -n; fi
if command -v fish >/dev/null; then "$cli" completions fish | fish --no-execute; fi
"$cli" build --help | grep -F "Usage: danger build"
"$cli" doctor --json | grep -F '"ok":true'
# Exercise the unpacked checkers before any Cargo invocation can hide a
# missing binary. Git Bash's launcher needs env and bash, so use its exe.
offline="$cli"
if [[ -f "$prefix/bin/danger.cmd" ]]; then
    installed=("$prefix"/versions/*/bin/danger.exe)
    [[ ${#installed[@]} == 1 ]]
    offline=${installed[0]}
fi
PATH='' "$offline" demo --trace > offline-demo
grep -F 'The atomic counter passed' offline-demo
grep -F 'Counterexample' offline-demo >/dev/null
test ! -e "$DANGER_TARGET_DIR"
# Verify the bundled Go concurrency checker runs completely offline (no Go toolchain needed).
if [[ -x "$(dirname "$offline")/danger-go-check" || -x "$(dirname "$offline")/danger-go-check.exe" ]]; then
  cat > race.go <<'GO'
package main
import "sync"
func main() {
	var wg sync.WaitGroup
	x := 0
	wg.Add(2)
	go func() { x++; wg.Done() }()
	go func() { x++; wg.Done() }()
	wg.Wait()
}
GO
  if PATH='' "$offline" check race.go --json > go-race.json; then
    echo "expected bundled danger-go-check to catch data race" >&2
    exit 1
  fi
  grep -F '"verdict":"data_race"' go-race.json >/dev/null
  test ! -e "$DANGER_TARGET_DIR"
fi
"$cli" demo --source > counter-source
"$cli" example counter -o "my counter.dg"
cmp counter-source "my counter.dg"
"$cli" test "my counter.dg" --list --json | grep -F '"planned":4' >/dev/null
test ! -e "$DANGER_TARGET_DIR"
"$cli" test "my counter.dg" --json | grep -F '"passed":4,"failed":0'
if "$cli" check "my counter.dg" --variant racy --json > result.json; then
  echo "expected the racy counter to fail" >&2
  exit 1
fi
grep -F '"verdict":"violates nothing_lost"' result.json >/dev/null
"$cli" new --rattle "rattle app"
grep -F "fn main()" "rattle app/src/main.rt"
"$cli" new --rattle --lib "rattle library"
test -s "rattle library/src/lib.rt"
(cd "rattle library" && "$cli") > library-help
grep -F 'Rattle library' library-help >/dev/null
grep -F 'danger check' library-help >/dev/null
"$cli" b --help | grep -F -- '--rattle-deps' >/dev/null
"$cli" c --help | grep -F -- '--rattle-deps' >/dev/null
"$cli" new --vcs none rust-app
"$cli" b rust-app --offline
"$cli" c --json rust-app --locked --offline > cargo-types.json
grep -F '"compiler":"cargo"' cargo-types.json >/dev/null
grep -F '"outcome":"type_checked"' cargo-types.json >/dev/null
grep -F '"verdict":null' cargo-types.json >/dev/null
"$cli" r rust-app --offline --quiet | grep -F 'Hello, world!'
"$cli" cargo metadata --manifest-path rust-app/Cargo.toml --no-deps --format-version 1 > metadata
grep -F 'rust-app' metadata >/dev/null
echo 'pub fn answer() -> i32 { 42 }' > helpers.rs
"$cli" build helpers.rs --lib --edition 2024 -o libhelpers.rlib
test -s libhelpers.rlib
"$cli" check helpers.rs --lib --json > types.json
grep -F '"outcome":"type_checked"' types.json >/dev/null
grep -F '"verdict":null' types.json >/dev/null
echo 'fn main() { let value: u32 = false; }' > broken.rs
if "$cli" c broken.rs --json > type-error.json; then
  echo "accepted a Rust type error" >&2
  exit 1
else
  [[ $? == 4 ]]
fi
grep -F '"outcome":"error"' type-error.json >/dev/null
grep -F 'E0308' type-error.json >/dev/null
mkdir -p app/src
cat > app/src/main.rs <<'RS'
fn main() { println!("arg={}", std::env::args().nth(1).unwrap()); }
#[test] fn two_plus_two() { assert_eq!(2 + 2, 4); }
RS
printf '%s\n' '[package]' 'name="example-app"' 'version="0.1.0"' 'edition="2021"' > app/Cargo.toml
"$cli" check app/src/main.rs
"$cli" test app/src/main.rs -- --exact two_plus_two | grep -F '1 passed'
"$cli" run app/src/main.rs -- --help | grep -F 'arg=--help'
cd app
"$cli" > welcome
grep -F 'danger build' welcome >/dev/null
grep -F 'danger check' welcome >/dev/null
"$cli" check --offline
"$cli" build --backend=rustc --locked
"$cli" run --quiet -- 'hello world' | grep -F 'arg=hello world'
"$cli" run --quiet first --help | grep -F 'arg=first'
"$cli" test two_plus_two -- --exact | grep -F '1 passed'

# A fresh package should explain the coverage of its Rust-only check.
# Adding standalone models should work without Rattle on every platform.
"$cli" check 2>rust-check
grep -F 'No thread schedules were checked' rust-check >/dev/null
"$cli" example counter -o src/first.dg
"$cli" example counter -o src/second.dg
"$cli" > models
grep -F '2 concurrency models' models >/dev/null
"$cli" check --json > checks.json
grep -F '"kind":"model_checks"' checks.json >/dev/null
grep -F '"passed":2,"failed":0,"complete":true' checks.json >/dev/null
"$cli" test --list --json > cases.json
grep -F '"explorer":"local","outcome":"planned","exit_code":0,"planned":8' cases.json >/dev/null

# Compile the SAME path module in Cargo and the checker. A policy edit
# must reach a repeat check even if the model itself hasn't changed.
echo 'pub fn first() -> usize { 1 }' > src/priority.dg
cat > src/dispatch.dg <<'MODEL'
#[path = "priority.dg"] mod policy;
shared dispatched: usize = 0;
proc Worker { store dispatched = policy::first(); }
invariant priority: dispatched < 2;
expect [] => pass;
MODEL
printf '%s\n' '#[path = "priority.dg"] mod policy;' 'fn main() { assert_eq!(policy::first(), 1); }' > src/main.rs
"$cli" check --cargo
"$cli" check --module dispatch --json | grep -F '"verdict":"pass"' >/dev/null
echo 'pub fn first() -> usize { 2 }' > src/priority.dg
if "$cli" check --module dispatch --json > mutation.json; then
    echo "The checker ignored a change to the shared helper" >&2
    exit 1
else
    test "$?" = 1
fi
grep -F 'priority' mutation.json >/dev/null
