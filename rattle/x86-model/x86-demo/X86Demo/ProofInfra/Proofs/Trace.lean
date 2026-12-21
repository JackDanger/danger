-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.Output
public import X86Demo.ProofInfra.Proofs.Calls

/-! What one `write` adds to a trace. -/

@[expose] public section
namespace X86.User.Linux
variable {κ : Type} {v : View interface κ} {i : Nat} {q : Request} {a : SyscallReply}
  {fd count : U64}
  {bytes : List Byte}

theorem flatMap_note (f : Event interface → List Byte) (e : Event interface) :
    (v.note e).trace.flatMap f = v.trace.flatMap f ++ f e := by
  rw [View.note, List.flatMap_append, List.flatMap_singleton]

theorem all_note (test : Event interface → Bool) (e : Event interface) :
    (v.note e).trace.all test = (v.trace.all test && test e) := by
  rw [View.note, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

theorem output_asked : output fd (v.asked i q).trace = output fd v.trace :=
  (flatMap_note (bytesWritten fd) _).trans (List.append_nil _)

theorem output_answered {a} :
    output fd (v.answered i q a).trace = output fd v.trace ++ bytesWritten fd (.reply i q a) :=
  (flatMap_note (bytesWritten fd) _).trans (congrArg (· ++ _) output_asked)

theorem taken_write :
    bytesWritten 1#64
      (.reply i (.syscall .write [.value 1#64, .input bytes, .value count] false) a) =
      if !isErrno a.result then bytes.take a.result.toNat else [] :=
  rfl

end X86.User.Linux
