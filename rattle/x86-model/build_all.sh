#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
set -e
cd "$(dirname "$0")"

(cd x86/lean && lake build)
(cd x86-user/lean && lake build)
[[ $(uname -sm) != "Linux x86_64" ]] || (cd x86-run && lake build)
(cd x86-demo && lake build)
antt check x86/antt/X86
antt check x86-user/antt/X86User
echo "All builds and checks passed."
