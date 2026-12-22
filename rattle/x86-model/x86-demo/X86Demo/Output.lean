-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal
public import X86User.Machine.World

/-! What a program prints, and a world that always accepts it.
A descriptor is only a number here, whatever it stands for at the time. -/

@[expose] public section
namespace X86.User.Linux

/-- The filter lets the call through, whatever its arguments. -/
def SeccompFilter.Passes (filter : SeccompFilter) (call : Sysno) : Prop :=
  ∀ args, filter call.number args = none

def writeCalls : List Sysno := [.write, .writev]

/-- One of these calls, on this descriptor. -/
def isCallOn (calls : List Sysno) (fd : U64) : Request → Bool
  | .syscall call (.value file :: _) _ => calls.contains call && file == fd
  | _ => false

/-- As `isCallOn`, for at least one byte. -/
def transfers (calls : List Sysno) (fd : U64) (q : Request) : Bool :=
  match q with
  | .syscall _ (_ :: .input contents :: _) _ => isCallOn calls fd q && contents.length != 0
  | .syscall _ (_ :: .output size :: _) _ => isCallOn calls fd q && size != 0
  | _ => false

def isTransfer (calls : List Sysno) (fd : U64) : Event interface → Bool
  | .request _ q | .reply _ q _ => transfers calls fd q
  | _ => false

/-- A call returns zero or an error. -/
def movedNothing : Event interface → Bool
  | .reply _ (.syscall _ _ _) a => a.result == 0#64 || isErrno a.result
  | _ => false

def raisedSignal : Event interface → Option Signo
  | .reply _ (.syscall _ _ _) a => a.signal
  | _ => none

/-- The bytes that a reply says were taken from a buffer. -/
def bytesWritten (fd : U64) : Event interface → List Byte
  | .reply _ (.syscall call (.value file :: .input contents :: _) _) a =>
    if writeCalls.contains call && file == fd && !isErrno a.result then
      contents.take a.result.toNat
    else []
  | _ => []

/-- The bytes that `write` and `writev` wrote, in the order of the replies, if the trace has no
`Request.changed`. -/
def output (fd : U64) (trace : List (Event interface)) : List Byte :=
  trace.flatMap (bytesWritten fd)

/-- The program has written `text` to standard output, shown nothing else, not even a sample, and
exited with zero. -/
def Prints (text : List Byte) (trace : List (Event interface)) (status : ExitStatus) : Prop :=
  trace.all (isTransfer writeCalls 1#64) ∧ output 1#64 trace = text ∧ status = .exited 0#8

end Linux
open Linux
variable {I : Interface} {ω : Type}

/-- A world that never acts: signals come only with replies, and mapped files do not change. It
describes only the requests that are `due`, which are sure to get a reply. Any sample may come. -/
def World.ofReplies (first : ω) (Replies : ω → Nat → (q : I.Request) → I.Reply q → ω → Prop)
    (due : I.Request → Bool) : World I ω where
  Initial _ w := w = first
  input w _ := w
  describes _ _ := due
  Replies := Replies
  willReply _ _ := due
  Samples w _ _ _ w' := w' = w
  Moves _ _ _ _ := False
  willMove _ _ := false

/-- Writes of some bytes to `fd` are sure to get a reply, which takes at least one byte and raises
no signal. -/
def World.reliableOutput (fd : U64) : World interface Unit :=
  ofReplies ()
    (fun _ i q a _ => transfers writeCalls fd q →
      movedNothing (.reply i q a) = false ∧ raisedSignal (.reply i q a) = none)
    (transfers writeCalls fd)

end X86.User
