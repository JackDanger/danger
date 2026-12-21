#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
cd "$(dirname "$0")" || exit
. ../common.sh
prepare
lean=$(cd "$top/x86/lean" && lean --print-prefix)
environment="LEAN_PATH=$lean/lib/lean:$top/x86/lean/.lake/build/lib/lean"
echo "Checking Jump.lean. Lean prints nothing until near the end."
status run "$lean/bin/lean" -j1 Jump.lean | sed 's/^Jump.lean:[0-9:]* //' | expect
