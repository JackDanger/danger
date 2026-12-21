-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Interface

/-! The outside world as an I/O automaton with state `ω`. Requests and notices are its inputs,
replies, samples and acts its outputs. -/

@[expose] public section
namespace X86.User

/-- A world with state `ω`. -/
structure World (I : Interface) (ω : Type) where
  /-- The first states, if the first process has this number. -/
  Initial : (process : U64) → ω → Prop
  /-- It takes in requests and notices. -/
  input : ω → Event I → ω
  /-- It describes what this request may lead to. This must hold whenever the thread waits for a
  reply, which may be before the request shows or with no request at all. -/
  describes : ω → (thread : Nat) → I.Request → Bool
  Replies : ω → (thread : Nat) → (q : I.Request) → I.Reply q → ω → Prop
  /-- A reply is sure to come. -/
  willReply : ω → (thread : Nat) → I.Request → Bool
  /-- The values that it may give an instruction. -/
  Samples : ω → (thread : Nat) → (x : SampleSource) → x.Value → ω → Prop
  /-- A step of its own, which may act on the processes. It belongs to a task. -/
  Moves : ω → (task : Nat) → Option I.Act → ω → Prop
  /-- A step of the task is sure to come. -/
  willMove : ω → (task : Nat) → Bool

variable {I : Interface} {ω : Type}

/-- A label has the task and the event, if any. -/
inductive World.Step (W : World I ω) (w : ω) : Option Nat × Option (Event I) → ω → Prop
  | request {i : Nat} {q : I.Request} :
      Step W w (none, some (.request i q)) (W.input w (.request i q))
  | notice {i : Nat} {x : I.Notice} : Step W w (none, some (.notice i x)) (W.input w (.notice i x))
  | reply {i : Nat} {q : I.Request} {a : I.Reply q} {w' : ω} (replies : W.Replies w i q a w') :
      Step W w (none, some (.reply i q a)) w'
  | sample {i : Nat} {x : SampleSource} {v : x.Value} {w' : ω} (samples : W.Samples w i x v w') :
      Step W w (none, some (.sample i x v)) w'
  | act {task : Nat} {a : I.Act} {w' : ω} (moves : W.Moves w task (some a) w') :
      Step W w (some task, some (.act a)) w'
  | internal {task : Nat} {w' : ω} (moves : W.Moves w task none w') : Step W w (some task, none) w'

end X86.User
