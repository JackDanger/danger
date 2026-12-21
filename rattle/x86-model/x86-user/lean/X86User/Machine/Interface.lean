-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address

/-! The types that an operating system supplies, and the events of a trace. -/

@[expose] public section
namespace X86.User

abbrev U64 := Bits 64

inductive OrError (α : Type)
  | error (number : Nat)
  | ok (a : α)

/-- What a kernel exchanges with the world, and what its specification leaves open. -/
structure Interface where
  /-- What the kernel asks of the world for a thread. -/
  Request : Type
  Reply : Request → Type
  /-- Others may have written buffers of the thread that awaits a reply to the request. `input` is
  what the call now finds in the data that it reads (`Pin.isLooseInput`). No reply follows. -/
  changed : Request → (input : List Byte) → Request
  /-- What the kernel tells the world. -/
  Notice : Type
  /-- What the world does unasked. -/
  Act : Type
  /-- The acts that the model covers. Nothing is claimed after any other. -/
  modelled : Act → Bool
  /-- How a run ends. -/
  Status : Type
  /-- What a thread may load in place of its program. -/
  Program : Type
  /-- What the specification leaves to the kernel. -/
  Choice : Type
  Answer : Choice → Type
  allows : (c : Choice) → Answer c → Bool

/-- What RDTSC and RDTSCP read, and what RDRAND and RDSEED draw from. -/
inductive SampleSource | tsc | random

abbrev SampleSource.Value : SampleSource → Type
  | .tsc => U64
  | .random => Option U64

/-- One entry of a trace. Threads are numbered from zero, across processes. -/
inductive Event (I : Interface)
  | request (thread : Nat) (q : I.Request)
  | notice (thread : Nat) (what : I.Notice)
  | reply (thread : Nat) (q : I.Request) (a : I.Reply q)
  /-- The answer to an instruction. -/
  | sample (thread : Nat) (x : SampleSource) (v : x.Value)
  | act (a : I.Act)

end X86.User
