#!/usr/bin/env bash
# Runs every test that `cargo test` runs, with the parts of scripts/test-part.sh side by side.
# Prints a line for each part, and the whole output of a part that fails.
# A part that passed with exactly these files, tools and settings is not run again. `--again` runs all.
set -euo pipefail
root=$(git -C "$(dirname -- "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
again=${1:-}
[[ -z $again || $again == --again ]] || { echo "usage: scripts/test.sh [--again]" >&2; exit 2; }
parts=(prover soundness units long cli saved rest)
passed=${CARGO_TARGET_DIR:-$root/target}/passed-parts
out=$(mktemp -d)
trap 'rm -f -- "$out"/*; rmdir -- "$out"' EXIT

# Portable SHA-256 helpers (work on Linux sha256sum and stock macOS shasum / Bash 3.2).
if command -v sha256sum >/dev/null 2>&1; then
    sha256_cmd=(sha256sum)
else
    sha256_cmd=(shasum -a 256)
fi

hash_nul_files() {
    local -a batch=()
    local f
    while IFS= read -r -d '' f; do
        batch+=("$f")
        if ((${#batch[@]} >= 200)); then
            "${sha256_cmd[@]}" -- "${batch[@]}" 2>&1 || true
            batch=()
        fi
    done
    if ((${#batch[@]} > 0)); then
        "${sha256_cmd[@]}" -- "${batch[@]}" 2>&1 || true
    fi
}

# Prints a line for each part: its name, and a hash of all that its result may depend on.
inputs() {
    local all tools rattle part of
    all=$(
        (command cd "$root" && git ls-files -z -co --exclude-standard --deduplicate -- ':!rattle' | hash_nul_files) || true
        git -C "$root" ls-files -s -- ':!rattle' | awk '$1 != 100644 { print $1, $4 }'
        git -C "$root" diff --summary HEAD -- ':!rattle' | grep 'mode change' || true
    )
    tools=$(rustc -vV; "${DANGER_Z3:-z3}" --version 2>&1 || true; go version 2>&1 || true
        cat "${CARGO_HOME:-$HOME/.cargo}"/config{,.toml} 2>/dev/null || true
        env | grep -E '^(DANGER_|RATTLE|RUST|CC=|CFLAGS|GOFLAGS|CARGO_(PROFILE|BUILD|ENCODED|TARGET_.*_))' | grep -vE '^(RUST_TEST_THREADS|CARGO_TARGET_DIR)=' | sort || true)
    rattle=$(git -C "$root" rev-parse HEAD:rattle; git -C "$root" diff HEAD -- rattle; (command cd "$root" && git ls-files -z -o --exclude-standard -- rattle | hash_nul_files); ls -lR "$root/rattle/rattle/build" 2>&1 || true)
    for part in "${parts[@]}"; do
        # A test file matters to the part that runs it, and what the compiler port holds to two parts.
        of=$all
        case $part in
            prover | soundness | units) of=$(grep -vE '  crates/dangerc/tests/[a-z_]+\.rs$' <<<"$all") ;;
            long) of=$(grep -vE '  crates/dangerc/tests/[a-z_]+\.rs$' <<<"$all"; grep -E '/tests/(claims|soundness|audit)\.rs$' <<<"$all") ;;
            cli) of=$(grep -vE '  crates/dangerc/tests/[a-z_]+\.rs$' <<<"$all"; grep -E '/tests/cli\.rs$' <<<"$all") ;;
            saved) of=$(grep -vE '  crates/dangerc/tests/[a-z_]+\.rs$' <<<"$all"; grep -E '/tests/saved\.rs$' <<<"$all") ;;
        esac
        case $part in units | rest) of+=$rattle ;; esac
        echo "$part $(printf '%s\n' "$of" "$tools" | "${sha256_cmd[@]}" | cut -d' ' -f1)"
    done
}

inputs >"$out/before"
run=()
for part in "${parts[@]}"; do
    if [[ -z $again && -f $passed ]] && grep -qxFf <(grep "^$part " "$out/before") "$passed"; then
        echo "$part: ok, nothing that it depends on has changed since it passed"
    else
        run+=("$part")
    fi
done
((${#run[@]})) || exit 0

cargo test --quiet --manifest-path "$root/Cargo.toml" --workspace --no-run
cores=$(getconf _NPROCESSORS_ONLN)
export RUST_TEST_THREADS=${RUST_TEST_THREADS:-$(((cores + 1) / 2))}
pids=()
for part in "${run[@]}"; do
    (
        SECONDS=0
        code=0
        "$root/scripts/test-part.sh" "$part" >"$out/$part.txt" 2>&1 || code=$?
        ((code == 0)) && said=ok || said=FAILED
        echo "$part: $said, $SECONDS s, $(awk '/^test result/ { n += $4 } END { print n + 0 }' "$out/$part.txt") tests passed"
        exit "$code"
    ) &
    pids+=($!)
done
failed=0
good=()
for k in "${!pids[@]}"; do
    if wait "${pids[$k]}"; then good+=("${run[$k]}"); else failed=1; cat "$out/${run[$k]}.txt"; fi
done
# What was edited while the tests ran may not be what they tested.
inputs >"$out/after"
touch "$passed"
for part in "${good[@]}"; do
    grep -xFf <(grep "^$part " "$out/before") "$out/after" >>"$passed" || true
done
tail -n 200 "$passed" >"$passed.$$" && mv -- "$passed.$$" "$passed"
exit "$failed"
