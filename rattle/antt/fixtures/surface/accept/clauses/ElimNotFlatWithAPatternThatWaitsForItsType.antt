-- expect: accept
-- nf: use
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `mk zero tn`: the first field's type, `El u`, is a data type only once the second pattern has said that `u` is `nat`. The
-- statement of the case walks such a pattern when its type has become one (matches §13), and its variables (`n`) are
-- variables of the case like any other.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data U : Type 0 where
  nat bool : U

abbrev El : U → Type 0
El nat = ℕ
El bool = Bool

data Tag : U → Type 0 where
  tn : Tag nat
  tb : Tag bool

data Box : Type 0 where
  mk : {u : U} → El u → Tag u → Box

abbrev f : Box → ℕ
f w = elim w [ mk zero tn ↦ zero | mk (suc n) tn ↦ n | mk x tb ↦ zero ]

abbrev «use» : ℕ × ℕ × ℕ
«use» = (f (mk zero tn) , f (mk (suc (suc zero)) tn) , f (mk true tb))
