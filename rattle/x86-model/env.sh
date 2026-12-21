#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# env.sh [COMMAND...] runs a command, or else a shell, with the antt in ANTT_HOME, a folder with lib
# and either bin/antt or target/release/antt.
# Sourcing this file would end or replace the caller's shell.
(return 0 2> /dev/null) && { echo "Run env.sh as a command, not with source or sh." >&2; return 1; }
set -eo pipefail

# The antt projects mount their libraries through this link.
link=$(dirname "$0")/antt.lib
if [[ -n $ANTT_HOME ]]; then
  bin=$ANTT_HOME/bin
  [[ -x $bin/antt ]] || bin=$ANTT_HOME/target/release
  [[ $ANTT_HOME == /* && -x $bin/antt && -d $ANTT_HOME/lib/native ]] ||
    { echo "ANTT_HOME is $ANTT_HOME. Unset it, or give the absolute path of a folder with lib/native, and bin/antt or target/release/antt." >&2; exit 1; }
  PATH=$bin:$PATH
  [[ $link -ef $ANTT_HOME/lib ]] || { rm -f "$link"; ln -sfn "$ANTT_HOME/lib" "$link"; }
elif [[ ! -e $link && ${1:-antt} == antt ]]; then
  echo "antt will not find its libraries: set ANTT_HOME and run env.sh again to link them." >&2
fi

if (($#)) && ! type -P -- "$1" > /dev/null; then
  echo "There is no command $1. For Lean, install elan. For antt, set ANTT_HOME." >&2
  echo "usage: env.sh [COMMAND...]" >&2
  exit 127
fi
(($#)) || echo "New shell with antt from ${ANTT_HOME:-PATH}. Type exit to leave." >&2
exec "${@:-${SHELL:-sh}}"
