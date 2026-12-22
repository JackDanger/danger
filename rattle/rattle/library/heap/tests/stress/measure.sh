#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# measure.sh SEED COMMAND..  runs each scenario of the stress test, which COMMAND starts.
# It fails on a fault, or if peak RSS passes the scenario's limit. A small leak can stay under that.
# A fifth column limits the address space, in KiB.
seed=$1; shift
peak=$(mktemp); trap 'rm -f $peak' EXIT
status=0
while read -r scenario threads rounds limit space; do
  input="$scenario $seed $threads $rounds"
  output=$(ulimit -v ${space:-unlimited}; /usr/bin/time -f %M -o $peak "$@" <<< "$input") || { echo "$input: failed: $output"; status=1; continue; }
  # Arithmetic can run a command, so it gets only digits.
  [[ $output =~ ^B[[:blank:]]*[0-9]+$ ]] || { echo "$input: bad output"; status=1; continue; }
  rss=$(( $(< $peak) / 1024 ))
  echo "$input: allocated $(( ${output#B} >> 20 )) MiB, peak RSS $rss MiB"
  [ $rss -le $limit ] || { echo "  peak RSS went over $limit MiB"; status=1; }
done <<EOF
0 4 300000 120
1 4 300000 120
2 4 300000 120
3 8 50000 60
4 5 300000 60
5 4 200000 40
6 4 20000 40
7 4 2000 40
8 2 300 40
9 2 300 40
10 1 20 110 400000
11 1 20 40 400000
12 1 16000 20
13 1 8000 280 900000
14 1 40 140 720000
15 1 48 60
16 1 600 40
17 1 100 40
18 1 100 80
19 1 1200 100
20 1 40 60
21 1 1000 200
22 1 20 80
23 1 1000 60
EOF
exit $status
