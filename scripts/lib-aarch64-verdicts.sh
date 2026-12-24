#!/usr/bin/env bash
# lib-aarch64-verdicts: the pure pieces of scripts/aarch64-verdicts.sh, in a form that
# scripts/test-aarch64-verdicts.sh can drive without an interpreter, a compiler or a disk
# tree: reading a rattle_library's dependencies out of its BUILD.bazel, and checking the
# fixed crate order against every crate's deps.
#
# Both functions are quiet and exit 0 on success. Order problems exit 2 with a message
# on stderr, so the caller never gets a partially ordered list to lower.

# deps_of BUILD_FILE: the crate's dependencies from BUILD.bazel, in BUILD's own form
# (library/core). A rattle_library that names no deps still sees core, once. The BUILD
# line may carry a //library/os:os label; the label is not a name.
deps_of() {
  local build_file=$1
  [ -f "$build_file" ] || { echo "lib-aarch64-verdicts: no BUILD.bazel at $build_file" >&2; return 2; }
  {
    {
      echo core
      sed -En 's|^ *(deps = \[)?"//([^"]*).*|\2|p' "$build_file"
    } | sed -E 's|^library/||; s|:[^/]*$||'
  } | awk '!seen[$0]++'
}

# check_order SOURCES BUILD_ORDER...: for every crate in BUILD_ORDER, every dependency in
# its BUILD.bazel must already have been listed above it. Prints the order; exits 2 on a
# disagreement, naming the crate and the dependency that runs ahead of it.
assert_order() {
  local sources=$1; shift
  local candidate dependency done_list=()
  for candidate in "$@"; do
    [ -f "$sources/library/$candidate/src/lib.rt" ] || continue
    while read -r dependency; do
      [ -n "$dependency" ] || continue
      [ "$dependency" = "$candidate" ] && continue
      [ -f "$sources/library/$dependency/src/lib.rt" ] || continue
      case " ${done_list[*]-} " in
        *" $dependency "*) : ;;
        *) echo "lib-aarch64-verdicts: library/$candidate needs library/$dependency before it; BUILD_ORDER disagrees with the BUILD files" >&2
           return 2 ;;
      esac
    done < <(deps_of "$sources/library/$candidate/BUILD.bazel")
    done_list+=("$candidate")
    printf '%s\n' "$candidate"
  done
}
