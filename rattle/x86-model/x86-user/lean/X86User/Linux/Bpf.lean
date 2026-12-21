-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Bpf
public import X86User.Machine.Interface

/-! An interpreter for classic BPF. A program reads words of its input by offset (`word`), jumps
only forwards and returns a word. There is no result where the model leaves the outcome out, as on a
division by zero or a word that is not known. -/

@[expose] public section
namespace X86.User.Linux

/-- An accumulator `a` and a second register `x`. -/
structure BpfRegs where
  (a x : Bits 32)
  /-- The words stored so far, newest first. -/
  scratch : List (Bits 32 × Bits 32)
  /-- The instructions to jump over. -/
  skip : Nat

/-- A word of the input, a stored word, the constant, or the length of the input of a filter. -/
def bpfLoad (word : Nat → Option (Bits 32)) (r : BpfRegs) (mode : Nat) (k : Bits 32) :
    Option (Bits 32) :=
  if mode == BPF_ABS then word k.toNat
  else if mode == BPF_MEM then r.scratch.lookup k
  else [(BPF_IMM, k), (BPF_LEN, 64#32)].lookup mode

/-- Arithmetic on the accumulator, with operand `v`. -/
def bpfChanges (v : Bits 32) : List (Nat × (Bits 32 → Bits 32)) :=
  [(BPF_ADD, (· + v)), (BPF_SUB, (· - v)), (BPF_MUL, (· * v)),
   (BPF_DIV, fun a => Bits.ofNat 32 (a.toNat / v.toNat)), (BPF_OR, (· ||| v)), (BPF_AND, (· &&& v)),
   (BPF_LSH, (· <<< v.field 0 5)), (BPF_RSH, (· >>> v.field 0 5)), (BPF_NEG, (0#32 - ·)),
   (BPF_XOR, (· ^^^ v))]

/-- Conditions of jumps, which compare the accumulator with `v`. -/
def bpfTests (v : Bits 32) : List (Nat × (Bits 32 → Bool)) :=
  [(BPF_JEQ, (· == v)), (BPF_JGT, v.ult), (BPF_JGE, v.ule), (BPF_JSET, (· &&& v != 0#32))]

/-- From its low bits up, an instruction has a class, a source of the operand, an operation, two
jump lengths and a constant. -/
def bpfStep (word : Nat → Option (Bits 32)) (r : BpfRegs) (w : U64) : Option BpfRegs :=
  let kind := w.field 0 3
  let op := 16 * w.field 4 4
  let k := w.slice 32 32
  let v := if w.bit 3 then r.x else k
  if r.skip != 0 then some { r with skip := r.skip - 1 }
  else if kind == BPF_LD then (bpfLoad word r op k).map fun a => { r with a := a }
  else if kind == BPF_LDX then (bpfLoad word r op k).map fun x => { r with x := x }
  else if kind == BPF_ST then some { r with scratch := (k, r.a) :: r.scratch }
  else if kind == BPF_STX then some { r with scratch := (k, r.x) :: r.scratch }
  else if kind == BPF_ALU then
    if op == BPF_DIV && v == 0#32 then none
    else ((bpfChanges v).lookup op).map fun f => { r with a := f r.a }
  else if kind == BPF_JMP then
    if op == BPF_JA then some { r with skip := k.toNat }
    else ((bpfTests v).lookup op).map fun f =>
      { r with skip := w.field (if f r.a then 16 else 24) 8 }
  else if op == BPF_TXA then some { r with a := r.x } else some { r with x := r.a }

def runBpf (word : Nat → Option (Bits 32)) (r : BpfRegs) : (program : List U64) → Option (Bits 32)
  | [] => none
  | w :: rest =>
    if r.skip == 0 && w.field 0 3 == BPF_RET then some (if w.bit 4 then r.a else w.slice 32 32)
    else (bpfStep word r w).bind fun s => runBpf word s rest

end X86.User.Linux
