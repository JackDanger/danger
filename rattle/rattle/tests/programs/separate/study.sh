#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Shows, from Bazel's own log of actions, that these crates build separately, in a pipeline, and stop early.
# Run it from the workspace's root. It edits the sources in place, and puts them back.
set -euo pipefail

here=tests/programs/separate
work=$(mktemp -d)
cp -r $here "$work/original"
trap 'cp -r "$work"/original/[abc] $here; rm -rf "$work" $here/compiler.path' EXIT

built() {
    bazel --quiet build "//$1:$2" >&2 && cp "bazel-bin/$1/$2" "$work" && echo "$work/$2"
}
rattle=${RATTLE:-$(built compiler/cli/rattle rattle)}
reruns=${RERUNS:-$(built compiler/driver/tests/reruns reruns)}
echo "$rattle" > $here/compiler.path

build() {
    bazel build "${1:-//$here/c}" --//bazel:rattle="//$here:pausing_rattle" --execution_log_json_file="$work/log" \
        --spawn_strategy=local --disk_cache= --noremote_accept_cached 2> "$work/errors" ||
        { cat "$work/errors" >&2; return 1; }
}

# Applies a filter to each action that the last build ran for these crates.
actions() {
    jq --raw-output --arg package "//$here/" '
        select(.targetLabel // "" | startswith($package))
        | .name = (.targetLabel | sub(".*:"; "")) + " " + (.mnemonic | ltrimstr("Rattle"))
        | '"$1" "$work/log" | sort
}

checksums() {
    (cd "bazel-bin/$here" && find [abc] -maxdepth 1 -type f | sort | xargs sha256sum)
}

# edit TITLE FILE [OLD NEW]...
edit() {
    local title=$1 file=$here/$2 text
    text=$(< "$file")
    for ((i = 3, j = 4; j <= $#; i += 2, j += 2)); do
        [[ $text == *"${!i}"* ]] || { echo "$file doesn't have: ${!i}" >&2; return 1; }
        text=${text/"${!i}"/"${!j}"}
    done

    checksums > "$work/before"
    printf '%s\n' "$text" > "$file"
    build || title+=" (the build failed)"

    echo "$title"
    echo "  reran:   $(actions .name | paste -sd, | sed 's/,/, /g')"
    echo "  changed: $(checksums | grep -vxFf "$work/before" | sed 's|.*/||' | paste -sd' ')"

    # The engine has no disk cache yet, so a process that stays up shows what reruns inside a crate.
    $reruns library "$work/original" $here | sed 's/^/  /'

    cp -r "$work"/original/[abc] $here
    build
}

# The pause below would time out while the library builds.
build //library/std

echo "## Pipelined: the theorem of a is held up until those of b and c are done"
rm -rf bazel-bin/$here/[abc]/[abc].*
build
actions '"\(.metrics.startTime[11:23])  \(.metrics.totalTime)  \(.name)"'

echo
echo "## Separate: what each action can read"
actions '"\(.name): \([.inputs[].path | select(test("/separate/[abc]/")) | sub(".*/separate/"; "")] | join(" "))"'

echo
echo "## Stops early"
build
source $here/edits.sh
