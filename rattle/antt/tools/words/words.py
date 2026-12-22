#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Runs tools/antt_words.py: --write or --check."""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# (importing must leave no __pycache__ in the source tree)
sys.dont_write_bytecode = True
try:
    from ..antt_words import main
except ImportError:  # run by its path
    from antt_words import main

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
