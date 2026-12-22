#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Print a program with one N-constructor data type, one ℕ field per constructor: the shape a
generated opcode table has. Admission time and memory against N are what it measures
(bench/README.md). Usage: bench/wide-data.py N > WideN.core.antt"""

import sys

n = int(sys.argv[1])
print("-- expect: accept")
print(
    f"-- resource: a {n}-constructor data type with one field each — admission time vs constructor count"
)
print("data ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n")
print("data D : Type 0 where")
for i in range(n):
    print(f"  c{i} : ℕ → D")
