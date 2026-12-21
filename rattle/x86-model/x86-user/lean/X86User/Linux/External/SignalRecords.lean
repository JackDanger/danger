-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Descriptors
public import X86User.Linux.Signal.Pending

/-! Reading signals from a descriptor. -/

@[expose] public section
namespace X86.User.Linux

/-- Where details go: the offset in the record, that in `SigInfo.fields`, and the size. Those of
faults are left out. -/
def recordLayout (signo : Signo) (code : Bits 32) : List (Nat × Nat × Nat) :=
  let sender := [(12, 0, 8)]
  let value := [(44, 8, 4), (48, 8, 8)]
  let poll := [(20, 8, 4), (28, 0, 4)]
  if code == SI_TIMER then (24, 0, 4) :: value
  else if code == SI_SIGIO then poll
  else if code.msb then sender ++ value
  else if code == SI_USER then sender
  else if [SIGILL, SIGTRAP, SIGBUS, SIGFPE, SIGSEGV, SIGSYS].contains signo then []
  else if NSIGPOLL <ᵇ code.toNat then sender
  else if signo == SIGCHLD then (40, 8, 4) :: (56, 16, 16) :: sender else poll

/-- The bytes start with the 128 of `signalfd_siginfo`. -/
def isRecord (g : SigInfo) (bytes : List Byte) : Bool :=
  128 ≤ᵇ bytes.length && bytes.take 12 == (siginfoBytes g).take 12
    && (recordLayout g.signo (g.code.getD SI_USER)).all fun y =>
      (bytes.drop y.1).take y.2.2 == (g.fields.toBytes.drop y.2.1).take y.2.2

/-- One record for each signal taken. That of a timer may be missing. -/
def reports (bytes : List Byte) : (taken : List SigInfo) → Bool
  | [] => bytes.isEmpty
  | g :: rest =>
    (isRecord g bytes && reports (bytes.drop 128) rest)
      || ((timerOf g).isSome && reports bytes rest)

/-- The kind of file, if that has held since the read began. -/
def Reading.kind (r : Reading) (x : State) : Option FileKind :=
  ((x.since r.thread r.table).fdInfo r.fd).kind

/-- The thread may be reading a `signalfd`, and has room left. -/
def State.mayTake (x : State) (i : Nat) : Bool :=
  x.readings.any fun r => r.thread == i && (r.kind x).all (· == .signalfd)
    && r.room.all (r.taken.countP (timerOf · == none) <ᵇ ·)

def noteTaken (i : Nat) (taken : Option SigInfo) (x : State) : State :=
  { x with
    readings := x.readings.map fun r =>
      if r.thread == i then { r with taken := r.taken ++ taken.toList } else r }

def setReading (i : Nat) (new : List Reading) (x : State) : State :=
  { x with readings := new ++ x.readings.filter (·.thread != i) }

/-- A read of a known `signalfd` gives the records of the signals taken. -/
def Reading.fits (r : Reading) (x : State) (a : SyscallReply) : Bool :=
  r.kind x != some .signalfd
    || reports (if isErrno a.result then [] else (a.outputs.headD []).take a.result.toNat) r.taken

def readingSignals (i fd : Nat) (x : State) (room : Option Nat) (c : M SyscallReply) :
    M SyscallReply :=
  let new : Reading := ⟨i, fd, x.fds, room, []⟩
  let fits := fun (y : State) (a : SyscallReply) =>
    ((y.readings.find? (·.thread == i)).getD new).fits y a || room.isNone || y.dying
      || y.refuses a.result
  atRequest (setReading i [new])
    (c.interpret (onReply fun a y => admitIf (fits y) a (setReading i [] y)))

end X86.User.Linux
