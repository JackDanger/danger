#!/usr/bin/env bash
# Unit tests for scripts/lib-aarch64-verdicts.sh. They run without a compiler, an
# interpreter or a git checkout: every fixture is a BUILD.bazel written to a tempdir, so
# the whole file finishes in well under a second. Run it from the repository root:
#
#   bash scripts/test-aarch64-verdicts.sh
set -uo pipefail
root=$(cd -P -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
. "$root/scripts/lib-aarch64-verdicts.sh"

plan=0 failures=0
ok()   { plan=$((plan + 1)); }
fail() { plan=$((plan + 1)); failures=$((failures + 1)); echo "FAIL: $*" >&2; }

assert_eq() {
    local what=$1 want=$2 got=$3
    if [ "$want" = "$got" ]; then ok; else fail "$what: wanted [$want], got [$got]"; fi
}

work=$(mktemp -d "${TMPDIR:-/tmp}/danger-lib-verdicts.XXXXXX")
trap 'chmod -R u+w "$work" 2>/dev/null; rm -rf -- "$work"' EXIT
sources=$work/lib
mkdir -p "$sources/library/core/src"
printf 'x\n' > "$sources/library/core/src/lib.rt"
printf 'rattle_library(name = "core")\n' > "$sources/library/core/BUILD.bazel"

# A one-line deps list, the form access's BUILD.bazel uses.
mkdir -p "$sources/library/os/src"
printf 'y\n' > "$sources/library/os/src/lib.rt"
printf 'load("//bazel:rules.bzl", "rattle_library")
rattle_library(
    name = "os",
    deps = ["//library/core"],
)
' > "$sources/library/os/BUILD.bazel"
deps=$(deps_of "$sources/library/os/BUILD.bazel" | tr '\n' ' ')
assert_eq "deps_of one-line array" "core " "$deps"

# Multi-line deps, the form heap's BUILD.bazel uses.
mkdir -p "$sources/library/access/src"
printf 'z\n' > "$sources/library/access/src/lib.rt"
printf 'rattle_library(
    name = "access",
    sliced = True,
    deps = [
        "//library/core",
        "//library/os",
    ],
)
' > "$sources/library/access/BUILD.bazel"
deps=$(deps_of "$sources/library/access/BUILD.bazel" | tr '\n' ' ')
deps=${deps% }
assert_eq "deps_of multi-line list" "core os" "$deps"

# No deps line at all still yields core.
mkdir -p "$sources/library/global/src"
printf 'g\n' > "$sources/library/global/src/lib.rt"
printf 'rattle_library(name = "global")\n' > "$sources/library/global/BUILD.bazel"
deps=$(deps_of "$sources/library/global/BUILD.bazel" | tr '\n' ' ')
deps=${deps% }
assert_eq "deps_of without deps" "core" "$deps"

# A missing BUILD.bazel has a verdict: exit 2, not core-only silence.
rm -f "$sources/library/global/BUILD.bazel"
deps_of "$sources/library/global/missing.bazel" > /dev/null 2>&1
assert_eq "deps_of missing BUILD exits 2" "2" "$?"

# The order holds over the tree; optional crates that exist follow, ones that
# do not exist are skipped without an error.
rm -f "$sources/library/access/BUILD.bazel"
printf 'rattle_library(name = "access", deps = ["//library/os"])\n' > "$sources/library/access/BUILD.bazel"
order=$(assert_order "$sources" core os access)
assert_eq "ordered_check accepts the true order" "core
os
access" "$order"

reversed=$(assert_order "$sources" access os core 2>&1 > /dev/null); rc=$?
assert_eq "order_check rejects a reversed order" "2" "$rc"
case $reversed in
    *"needs library/core before it"*) ok ;;
    *) fail "the message should name the dependency: [$reversed]" ;;
esac

# A dep can name a crate, //library/access, with a colon suffix; it joins clean.
printf 'rattle_library(name = "access", deps = ["//library/os:os"])\n' > "$sources/library/access/BUILD.bazel"
assert_order "$sources" core os access > /dev/null 2>&1
assert_eq "deps with a :label trailing still parse" "0" "$?"
printf 'rattle_library(name = "access", deps = ["//library/os"])\n' > "$sources/library/access/BUILD.bazel"

# Nonexistent BUILD.bazel in an ordered list position is not itself a failure when the
# crate dir is missing (e.g. arena not vendored): the order skips the crate entirely.
mkdir -p "$sources/library/arena/src"
printf 'a\n' > "$sources/library/arena/src/lib.rt"
order=$(assert_order "$sources" core os access arena alloc)
assert_eq "crates present are all ordered" "core
os
access
arena" "$order"

rm -rf -- "$work"
echo "$plan tests, $failures failures"
[ "$failures" -eq 0 ]
