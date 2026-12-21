-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Demo.Compiler
open X86.Demo

/-- Reads postfix notation, in which operands come before their operator. -/
def parse : List Expr → List String → Option Expr
  | [e], [] => e
  | e :: stack, "neg" :: rest => parse (.un .neg e :: stack) rest
  | e :: stack, "not" :: rest => parse (.un .not e :: stack) rest
  | b :: a :: stack, "add" :: rest => parse (.bin .add a b :: stack) rest
  | b :: a :: stack, "sub" :: rest => parse (.bin .sub a b :: stack) rest
  | b :: a :: stack, "mul" :: rest => parse (.bin .mul a b :: stack) rest
  | b :: a :: stack, "and" :: rest => parse (.bin .and a b :: stack) rest
  | b :: a :: stack, "or" :: rest => parse (.bin .or a b :: stack) rest
  | b :: a :: stack, "xor" :: rest => parse (.bin .xor a b :: stack) rest
  | stack, word :: rest => do
    let n ← word.toInt?
    guard (-2 ^ 63 ≤ n ∧ n < 2 ^ 63)
    parse (.const (.ofInt n) :: stack) rest
  | _, [] => none

def main (args : List String) : IO UInt32 := do
  let some e := parse [] args
    | IO.eprintln "usage: compile EXPRESSION > program\n\
        EXPRESSION is in postfix, as in 1 2 add 7 mul neg. It has signed 64-bit integers and\n\
        neg, not, add, sub, mul, and, or, xor."
      return 1
  let file := executable e
  unless fits file.length do
    IO.eprintln "The expression is too large."
    return 1
  let out ← IO.getStdout
  out.write (file.map (⟨·⟩)).toByteArray
  out.flush
  return 0
