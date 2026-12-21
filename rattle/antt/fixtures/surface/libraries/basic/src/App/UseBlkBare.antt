-- expect: reject [ConstructorOfWrongType] bare
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Module App.UseBlkBare: the twin of App.UseBlk — inside this file's own block, `B.untag` is NOT
-- applied to this block's `z` (that would be another file's block parameter): left bare it is
-- still the two-argument function, so its first argument is `k : ℕ` and `tag z` there is refused.
from basic.Data.Nat use ℕ, zero, suc
use basic.Data.Blk as B
from basic.Data.Blk use tag

mod _ (z : ℕ) where
  abbrev bare : ℕ
  bare = B.untag (tag z)
