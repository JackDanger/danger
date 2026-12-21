#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Each build prints its panic's text, and only to standard error.
for program; do
  text=$("$program" 2>&1 > /dev/null)
  [ $? = 132 ] && [ "$text" = "panicked: there is no seven" ] || exit 1
done
