-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A clause body of twenty-two nested `let`s (p0–p21), each after the first binding a pair built
-- from the previous one's components, so that each pₖ is used four times (
-- matches §13).
-- The body mentions no induction hypothesis, so matches §13 would read both sides back and compare them
-- as terms — but a value keeps a `let`'s sharing and its read-back does not: on the read-back
-- route this `f` exhausts the default step limit (twenty-one `let`s take 8.4 M steps). The
-- shortcut steps aside when the product of the `let`-bound variables' use counts
-- passes 2^12 and the kernel's conversion decides (264 k steps here) — the same verdict by either
-- route, up to the step limit; crates/antt/tests/nested_let_readback_cost.rs holds the count.
data Bool : Type 0 where
  true false : Bool

abbrev f : (A : Type 0) (a : A) (op : A → A → A) → Bool → A × A
f A a op true =
  let p0 : A × A = (a , a) in
  let p1 : A × A = (op p0.0 p0.1 , op p0.1 p0.0) in
  let p2 : A × A = (op p1.0 p1.1 , op p1.1 p1.0) in
  let p3 : A × A = (op p2.0 p2.1 , op p2.1 p2.0) in
  let p4 : A × A = (op p3.0 p3.1 , op p3.1 p3.0) in
  let p5 : A × A = (op p4.0 p4.1 , op p4.1 p4.0) in
  let p6 : A × A = (op p5.0 p5.1 , op p5.1 p5.0) in
  let p7 : A × A = (op p6.0 p6.1 , op p6.1 p6.0) in
  let p8 : A × A = (op p7.0 p7.1 , op p7.1 p7.0) in
  let p9 : A × A = (op p8.0 p8.1 , op p8.1 p8.0) in
  let p10 : A × A = (op p9.0 p9.1 , op p9.1 p9.0) in
  let p11 : A × A = (op p10.0 p10.1 , op p10.1 p10.0) in
  let p12 : A × A = (op p11.0 p11.1 , op p11.1 p11.0) in
  let p13 : A × A = (op p12.0 p12.1 , op p12.1 p12.0) in
  let p14 : A × A = (op p13.0 p13.1 , op p13.1 p13.0) in
  let p15 : A × A = (op p14.0 p14.1 , op p14.1 p14.0) in
  let p16 : A × A = (op p15.0 p15.1 , op p15.1 p15.0) in
  let p17 : A × A = (op p16.0 p16.1 , op p16.1 p16.0) in
  let p18 : A × A = (op p17.0 p17.1 , op p17.1 p17.0) in
  let p19 : A × A = (op p18.0 p18.1 , op p18.1 p18.0) in
  let p20 : A × A = (op p19.0 p19.1 , op p19.1 p19.0) in
  let p21 : A × A = (op p20.0 p20.1 , op p20.1 p20.0) in
  p21
f A a op false = (a , a)
