#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# If b or c needed a's theorem, this would time out and fail the build.
case "$1 $3" in
    "theorem a") extension=theorem ;;
    *) exec RATTLE "$@" ;;
esac

crates=$(echo "$@" | sed 's|.*--output \([^ ]*\)/a/a\..*|\1|')
timeout 120 sh -c "until [ -f $crates/b/b.$extension ] && [ -f $crates/c/c.$extension ]; do sleep 0.1; done" &&
    exec RATTLE "$@"
