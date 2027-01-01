#!/usr/bin/env bash
# Package the same platform CLI and demo binaries we test. Run at the
# repository root after cargo build --release -p dangerc.
set -euo pipefail

: "${VERSION:?set VERSION}" "${TARGET:?set TARGET}"
[[ $VERSION =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || { echo "Expected VERSION=X.Y.Z" >&2; exit 2; }
ext=
if [[ $TARGET == *windows* ]]; then ext=.exe; fi
stage="danger-$VERSION"
lib="$stage/lib/danger"
cli="$stage/bin/danger$ext"
[[ ! -e $stage ]] || { echo "$stage already exists. Use a fresh staging directory." >&2; exit 1; }
mkdir -p "$stage/bin" "$lib/crates" "$lib/examples" "$lib/demo"
cp "target/release/danger$ext" "$cli"
if command -v go >/dev/null && [[ -f tools/danger-go-check/go.mod ]]; then
  goos=
  case "$TARGET" in
    *linux*) goos=linux ;;
    *darwin*) goos=darwin ;;
    *windows*) goos=windows ;;
  esac
  goarch=
  case "$TARGET" in
    x86_64-*) goarch=amd64 ;;
    aarch64-*) goarch=arm64 ;;
  esac
  go_env=(CGO_ENABLED=0)
  [[ -n $goos ]] && go_env+=("GOOS=$goos")
  [[ -n $goarch ]] && go_env+=("GOARCH=$goarch")
  go_checker="$PWD/$stage/bin/danger-go-check$ext"
  (
    cd tools/danger-go-check
    env "${go_env[@]}" go build -trimpath -ldflags="-s -w" -o "$go_checker" .
  )
elif [[ ${REQUIRE_GO_CHECKER:-0} == 1 ]]; then
  echo "REQUIRE_GO_CHECKER=1 but go or tools/danger-go-check/go.mod is missing" >&2
  exit 1
else
  echo "warning: go not found; staging without prebuilt danger-go-check" >&2
fi
cp -R crates/danger-rt "$lib/crates/"
sed -e 's/"crates\/danger-rt", "crates\/dangerc"/"crates\/danger-rt"/' -e '/package\.z3-dg\]/,/^$/d' Cargo.toml > "$lib/Cargo.toml"
cp examples/*.dg bench/agent/counter/counter.dg "$lib/examples/"
mkdir -p "$lib/examples/network"
cp examples/network/adversary.rs "$lib/examples/network/"
work=$(mktemp -d "$PWD/target/stage.XXXXXXXX")
trap 'find "$work" -depth -delete' EXIT
unset DANGER_HOME DANGER_TOOLCHAIN DANGER_BUILD_HOST
export CARGO_NET_OFFLINE=true DANGER_TARGET_DIR="$work/models"
"$cli" --version | grep -F "Danger $VERSION "
"$cli" example gst_link -o "$work/link.dg"
"$cli" emit "$work/link.dg" >/dev/null
"$cli" emit "$lib/examples/counter.dg" >/dev/null
manifest=("$work"/models/danger/counter-*/Cargo.toml)
[[ ${#manifest[@]} == 1 && -f ${manifest[0]} ]]
for variant in atomic racy; do
  # Apple ships Bash 3.2, where nounset treats an empty array as unbound.
  args=(--quiet --release --offline --manifest-path "${manifest[0]}" --target-dir "$work/checkers")
  [[ $variant == atomic ]] || args+=(--features racy)
  CARGO_PROFILE_RELEASE_STRIP=debuginfo cargo build "${args[@]}"
  cp "$work"/checkers/release/counter-*-check"$ext" "$lib/demo/$variant$ext"
done
# Run real checks with the compiler and cache unavailable. A missing or
# stale bundled checker must fail the release before it reaches anyone.
PATH='' DANGER_TARGET_DIR="$work/unused" "$cli" demo --trace > "$work/demo"
grep -F "nothing_lost" "$work/demo" >/dev/null
grep -F "Counterexample" "$work/demo" >/dev/null
[[ ! -e $work/unused ]]
if [[ -x $stage/bin/danger-go-check$ext && -f examples/go_bugs/race_counter.go ]]; then
  if PATH='' DANGER_TARGET_DIR="$work/unused" "$cli" check examples/go_bugs/race_counter.go --json > "$work/go-check.json"; then
    echo "expected bundled danger-go-check to catch data race" >&2
    exit 1
  fi
  grep -F '"verdict":"data_race"' "$work/go-check.json" >/dev/null
  [[ ! -e $work/unused ]]
fi
"$cli" build "$lib/examples/counter.dg" --release --backend rustc -o "$lib/counter$ext"
"$lib/counter$ext" | grep -F 'observed 4000000'
