#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Usage: build.sh DIR. Assembles every example into DIR.
set -e
mkdir -p "${1:?name the folder to write to}"
out=$(realpath "$1")
cd "$(dirname "$0")"
for source in *.S; do
  binary="$out/${source%.S}"
  as -o "$binary" "$source"
  objcopy -O binary "$binary"
  chmod +x "$binary"
done
