#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that a link of many objects works where a process may open few files.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

below=(--interface "$core.rti" --codegen-interface "$core.rtc")
all=("${below[@]}") objects=("$core.rto") sum=0u8
for crate in c{1..20}; do
    echo '#[inline(never)] pub fn one() -> u8 { 1 }' > $crate.rt
    "$rattle" interface --crate-name $crate "${below[@]}" --output $crate.rti --codegen-output $crate.rtc $crate.rt
    "$rattle" object --baseline --crate-name $crate "${below[@]}" --output $crate.rto $crate.rt
    all+=(--interface $crate.rti --codegen-interface $crate.rtc)
    objects+=($crate.rto)
    sum+=".wrapping_add($crate::one())"
done
echo "fn main() -> u8 { $sum }" > app.rt
"$rattle" object --baseline --crate-name app "${all[@]}" --output app.rto app.rt

(ulimit -n 12 && "$rattle" link --unproved --threads 1 --crate-name app --output app "${objects[@]}" app.rto)
status=0
./app || status=$?
[[ $status == 20 ]]
