#!/bin/sh
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0

set -eu
program=$1
directory=$TEST_TMPDIR

perl -e '
    my ($program, $directory) = @ARGV;
    $SIG{INT} = "DEFAULT";
    my $pid = fork;
    if ($pid == 0) {
        open STDOUT, ">", "$directory/output" or exit 120;
        exec $program, $directory;
        exit 121;
    }
    for (1 .. 3000) {
        last if -s "$directory/output";
        select undef, undef, undef, 0.01;
    }
    kill "INT", $pid;
    waitpid $pid, 0;
    printf "%d %d\n", $? & 127, $? >> 8;
' "$program" "$directory" > "$directory/status"

echo "signal and exit code: $(cat "$directory/status")"
[ "$(cat "$directory/status")" = "2 0" ]
[ "$(cat "$directory/output")" = "ready" ]
[ ! -e "$directory/partial" ]
