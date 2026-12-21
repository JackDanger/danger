-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Commands
public import X86User.Linux.Descriptors
public import X86User.Linux.Monad

/-! How the result and the bytes written depend on each other and on the arguments. These rules are
part of the rows. They hold if no buffer faults and those written lie apart in private memory. -/

@[expose] public section
namespace X86.User.Linux

/-- A call and its reply. Bytes are listed by argument. -/
structure Answered where
  /-- The state at the start or, for `FileUse.ends`, at the reply with the table that held since. -/
  before : State
  words : List U64
  inputs : List (List Byte)
  outputs : List (List Byte)
  result : U64

namespace Answered
variable (r : Answered)

def word (arg : Nat) : U64 := r.words.getD arg 0#64

def number (arg : Nat) : Nat := (r.word arg).toNat

def flag (arg mask : Nat) : Bool := has (r.word arg) (Bits.ofNat 64 mask)

def failed : Bool := isErrno r.result

def input (arg : Nat) : List Byte := r.inputs.getD arg []

def output (arg : Nat) : List Byte := r.outputs.getD arg []

/-- What was read, with the output in its place. -/
def after (arg : Nat) : List Byte := r.output arg ++ (r.input arg).drop (r.output arg).length

def kept (arg : Nat) : Bool := r.after arg == r.input arg

/-- An `int` of `after`. -/
def int (arg offset : Nat) : Nat := (u64At (r.after arg) offset).field 0 32

def long (arg offset : Nat) : Nat := (u64At (r.after arg) offset).toNat

/-- If `done`, a buffer that is not null gets this many bytes and they fit. Else it is kept. -/
def fills (done : Bool) (arg bytes : Nat) (fits : Bool) : Bool :=
  if done && r.word arg != 0#64 then (r.output arg).length == bytes && fits else r.kept arg

/-! ## Times -/

/-- Seconds that are not negative, then a fraction below `parts`. -/
def normalTime (parts : Nat) (time : List Byte) : Bool :=
  !(u64At time 0).msb && (u64At time 8).toNat <ᵇ parts

/-- What is left of a sleep is written if it is to go on, perhaps at an earlier start. -/
def sleepLeft (arg : Nat) : Bool :=
  r.fills (!r.kept arg || errnoOf r.result == ERESTART_RESTARTBLOCK) arg 16
    (normalTime (10 ^ 9) (r.output arg))

/-- No limit means no result of zero. A valid limit stays valid. -/
def timeLeft (arg parts : Nat) : Bool :=
  if r.word arg == 0#64 then r.result != 0#64
  else !normalTime parts (r.input arg) || normalTime parts (r.after arg)

/-- A negative number of milliseconds means no limit. -/
def timesOut (arg : Nat) : Bool := r.result != 0#64 || !(r.word arg).bit 31

/-! ## Waits for descriptors -/

def count : Nat := if r.failed then 0 else r.result.toNat

/-- Pieces of one size, each as a number. -/
def pieces (size : Nat) (bytes : List Byte) : (count : Nat) → List U64
  | .zero => []
  | .succ count => u64At (bytes.take size) 0 :: pieces size (bytes.drop size) count

/-- Nothing for a negative descriptor. `POLLNVAL` alone for one that is not found. Else what was
asked, errors and hang-ups. -/
def answers (asked found : U64) : Bool :=
  let n := asked.field 0 32
  if asked.bit 31 then found == 0#64
  else if r.before.notFound n false then found.toNat == POLLNVAL
  else (found.toNat == POLLNVAL && (r.before.fdInfo n).access.isNone)
    || Bits.subsetOf found ((asked >>> 32) ||| Bits.ofNat 64 (POLLERR + POLLHUP))

/-- No one else can change the entries of a poll, each page of which the call writes. -/
def steady : Bool := r.before.spaceThreads.length == 1 && r.number 0 % pageBytes + 8 ≤ᵇ pageBytes

/-- The result counts the entries with events. -/
def polled : Bool :=
  let found := pieces 2 (r.output 0) (((r.output 0).length + 1) / 2)
  found.countP (· != 0#64) == r.count && (r.failed || !r.steady
    || ((pieces 8 (r.input 0) found.length).zip found).all fun x => r.answers x.1 x.2)

def members (set : List Byte) : List Nat :=
  set.zipIdx.flatMap fun x => x.1.onePositions.map (8 * x.2 + ·)

/-- The result counts the bits written. Linux writes as far as the table of descriptors reaches. -/
def selected : Bool :=
  let sets := [1, 2, 3]
  let ready := sets.flatMap fun k => members (r.output k)
  let skipped := sets.flatMap fun k => (members (r.after k)).filter (8 * (r.output k).length ≤ᵇ ·)
  if r.failed then sets.all r.kept
  else ready.length == r.count && ready.all (· <ᵇ r.number 0)
    && skipped.all fun n => NR_OPEN_DEFAULT ≤ᵇ n && r.before.fds.all (·.slots.get n != .live)

def eventsFound : Bool := (pieces 12 (r.output 1) r.count).all (·.field 0 32 != 0)

/-! ## Sockets -/

/-- The next argument gets the length of the address, of which as much is written as fits. -/
def address (arg : Nat) : Bool :=
  let size := r.int (arg + 1) 0
  r.fills (!r.failed) arg (min size (u64At (r.input (arg + 1)) 0).toNat) true
    && if r.failed then r.kept (arg + 1) || [ENOMEM, EFAULT].contains (errnoOf r.result)
      else size ≤ᵇ SS_MAXSIZE

/-- At most `left` control messages. Each starts with its length, and is padded to a multiple of
8. -/
def areMessages (bytes : List Byte) (total : Nat) : (left : Nat) → Bool
  | .zero => total == 0
  | .succ left =>
    let size := (u64At bytes 0).toNat
    let step := (size + 7) / 8 * 8
    total == 0 || (16 ≤ᵇ size && size ≤ᵇ min total bytes.length
      && areMessages (bytes.drop step) (total - step) left)

/-- Argument 8 gets the length of the control data. -/
def received : Bool :=
  r.address 4 && (r.failed || (r.long 8 0 ≤ᵇ r.number 7
    && areMessages (r.output 6) (r.long 8 0) ((r.output 6).length + 1)))

/-- A list of interfaces has 40 bytes for each, and a name ends in zero. -/
def interfaceFits : Bool :=
  if r.number 1 == SIOCGIFCONF then r.int 3 0 % 40 == 0 && r.fills true 2 (r.int 3 0) true
  else r.number 1 != SIOCGIFNAME || ((r.after 2).take IFNAMSIZ).contains 0#8

/-! ## Files -/

/-- The offset moves by the result. -/
def advances (arg : Nat) : Bool :=
  r.word arg == 0#64 || u64At (r.after arg) 0 == u64At (r.input arg) 0 + Bits.ofNat 64 r.count

/-- Only the type changes if no lock is in the way. Else the start is from the start of the file. -/
def lockFound : Bool :=
  if r.failed then r.kept 2
  else if r.int 2 0 % 2 ^ 16 == F_UNLCK then (r.after 2).drop 2 == (r.input 2).drop 2
  else r.int 2 0 ≤ᵇ F_WRLCK

def endsInZero (arg : Nat) : Bool := (r.output arg).getLast?.all (· == 0#8)

/-- It starts with `/`, or with `(` as in `(unreachable)`. -/
def isAbsolute : Bool := (r.output 0).head?.all [0x2F#8, 0x28#8].contains

end Answered
open Answered

/-- The rule of a call, if any. Exempt are the model's own `select`, whose sixth argument is odd,
and a sleep on a negative clock, which may be that of a process that ends. -/
def replyRule : Sysno → Option (Answered → Bool)
  | .poll => some fun r => r.polled && r.timesOut 2
  | .ppoll => some fun r => r.polled && r.timeLeft 2 (10 ^ 9)
  | .select => some fun r => r.flag 5 1 || (r.selected && r.timeLeft 4 (10 ^ 6))
  | .pselect6 => some fun r => r.selected && r.timeLeft 4 (10 ^ 9)
  | .epoll_wait | .epoll_pwait => some fun r => r.eventsFound && r.timesOut 3
  | .epoll_pwait2 => some fun r => r.eventsFound && r.timeLeft 3 (10 ^ 9)
  | .accept | .accept4 | .getsockname | .getpeername => some (·.address 1)
  | .recvfrom => some (·.address 4)
  | .recvmsg | .recvmmsg => some received
  | .ioctl => some fun r => r.failed || r.interfaceFits
  | .sendfile => some fun r => errnoOf r.result != EAGAIN || r.kept 2
  | .copy_file_range => some fun r => r.advances 1 && r.advances 3
  | .fcntl => some fun r => ![F_GETLK, F_OFD_GETLK].contains (r.number 1) || r.lockFound
  | .listxattr | .llistxattr | .flistxattr => some (·.endsInZero 1)
  | .listxattrat => some (·.endsInZero 3)
  | .getcwd => some isAbsolute
  | .time => some fun r => r.fills true 0 8 (r.long 0 0 == r.result.toNat)
  | .nanosleep => some (·.sleepLeft 1)
  | .clock_nanosleep => some fun r => r.flag 0 (2 ^ 31) || r.sleepLeft 3
  | .getcpu => some fun r => r.int 0 0 ≤ᵇ r.before.boot.maxCpu
  | .sched_getaffinity => some fun r => (members (r.output 2)).all (· ≤ᵇ r.before.boot.maxCpu)
  | _ => none

end X86.User.Linux
