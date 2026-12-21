#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# listed_test.sh PROGRAM FOLDER: checks that each entry that the program prints is in the file that it names.
set -euo pipefail

"$1" | awk -v folder="$2" '
  function squeezed(text) {
    gsub(/[ _]/, "", text)
    gsub(/,\]/, "]", text)
    return text
  }

  /^[^ ]/ {
    file = folder "/" $0
    source = ""
    while ((getline line < file) > 0) source = source line
    close(file)
    source = squeezed(source)
  }

  /^    / {
    entry = squeezed($0)
    gsub(/^-|,$/, "", entry)
    if (!index(source, entry)) { print file " lacks " entry; failed = 1 }
    count++
  }

  END {
    print count + 0 " entries"
    exit failed || !count
  }'
