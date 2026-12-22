-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A `--` inside a quoted name starts no comment, so the `{-` after it opens one, which runs over the
-- line end: `b -}` is comment text, in column 0 or not. A cut into declarations that takes the quoted
-- `--` for a line comment starts a declaration at `b` and refuses the file.

data "--" : Type 0 where {- a
b -}
  c : "--"
