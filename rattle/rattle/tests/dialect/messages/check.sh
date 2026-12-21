#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Runs each build of the program in each way that it panics.
for program; do
  for way in add borrow divide index key radix range remove sum unwrap within zero; do
    "$program" $way 2>&1 | cat
  done 2> /dev/null | diff "$(dirname "$0")/messages.txt" - || exit
done
