#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# smalltt-load.sh FILE — what run.sh's SMALLTT= should point at (via a one-line wrapper fixing
# SMALLTT_BIN, or with SMALLTT_BIN exported). smalltt is interactive only: this pipes ":l FILE"
# to it, echoes its output, and exits 0 iff the file elaborated (smalltt itself exits 1 at end of
# input; a failed elaboration prints an error instead of the "elaborated in" line). Extra
# arguments go to smalltt, e.g. +RTS -N1 -RTS for the one-core control.
f=$1; shift
out=$(printf ':l %s\n' "$f" | "${SMALLTT_BIN:?set SMALLTT_BIN to the smalltt binary}" "$@" 2>&1)
printf '%s\n' "$out"
case $out in *"$f elaborated in"*) exit 0 ;; *) ;; esac
exit 1
