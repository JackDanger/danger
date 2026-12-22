#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Runs checked.sh on a made-up step, whose output is a folder of two files.
set -euo pipefail

script=$(realpath bazel/checked.sh)
cd "$(mktemp -d)"
mkdir bin checked
echo compiler > rattle
echo source > lib.rt
echo lib.rt > inputs
echo bin/out > outputs

# run MODE COMMAND ARGUMENT..
run() {
  rm -rf bin/out
  bash "$script" "$1" bin "" rattle inputs outputs "$2" checked "${@:3}" 2> errors
}

# refuses MESSAGE MODE COMMAND ARGUMENT..
refuses() {
  ! run "${@:2}" && grep -qF "$1" errors || { echo "should say: $1"; cat errors; exit 1; }
}

two_files='mkdir bin/out; echo a > bin/out/a; echo b > bin/out/b'
run record "$two_files; touch checked/extra.tar" step
entry=$(echo checked/*)
[ -f "$entry" ]
run take false step
[ "$(cat bin/out/*)" = $'a\nb' ]
refuses 'has no' take false another
refuses "another's hash" take false BIN/x

# planted TAR_OPTION..: the entry has these members too.
planted() {
  cp whole "$entry"
  tar --absolute-names -rf "$entry" "$@"
  refuses 'a link' take false step
  [ ! -e escaped ] && [ ! -e bin/out ]
}

cp "$entry" whole
echo planted > new
ln -s "$PWD" link
ln new hard
planted --transform 's|^|out/../../escaped/|' new
planted --transform "s|^|$PWD/escaped/|" new
planted --transform 's|^link|out/link|S' --transform 's|^new|out/link/escaped|' link new
planted --transform 's|^|out/|' new hard
planted --transform 's|^/dev|out|' /dev/null

# What was unpacked is checked too. This stand-in leaves a link there.
tar() {
  command tar "$@" && { [[ $* != *-mxf* ]] || ln -s .. "$6/out/c"; }
}
export -f tar
cp whole "$entry"
refuses 'hides a link' take false step
[ ! -e bin/out ]
unset -f tar

# A member that is no result stays in the archive.
cp whole "$entry"
tar -rf "$entry" new
run take false step
[ ! -e bin/new ]

head -c 1536 whole > "$entry"
refuses damaged take false step
run record "$two_files" another
cp whole checked/*
refuses damaged take false another

mkdir outside
run record "$two_files; rm -r checked; ln -s outside checked" step
[ -z "$(ls outside)" ]

refuses 'a link' record "$two_files; ln -s .. bin/out/c" step
