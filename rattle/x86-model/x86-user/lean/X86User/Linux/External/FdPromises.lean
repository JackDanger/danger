-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Replies
public import X86User.Linux.External.Signature

/-! What the table of descriptors promises of a reply. A file opened by name may be served by code
that gives any error, so most promises are about files that Linux makes itself. The state has
the table that held all through the call (`State.since`). -/

@[expose] public section
namespace X86.User.Linux

/-! ## New descriptors -/

def accessOf (flags : U64) : Nat :=
  if has flags (Bits.ofNat 64 O_PATH) then O_PATH else flags.field 0 2

def Mark.value (word : Nat → U64) : Mark → Bool
  | .no => false
  | .yes => true
  | .ifFlag arg mask => has (word arg) (Bits.ofNat 64 mask)

def NewFile.info (word : Nat → U64) (original : FdInfo) (place : Nat) : NewFile → FdInfo
  | .other | .taken => .unknown
  | .made kind access => ⟨some kind, some access, none⟩
  | .opened arg => ⟨some .named, some (accessOf (word arg)), none⟩
  | .pipeEnds => ⟨some .pipe, some (if place == 0 then O_RDONLY else O_WRONLY), none⟩
  | .copy => original

def newFd (word : Nat → U64) (file : NewFile) (mark : Mark) (x : State) (place : Nat) : FdInfo :=
  { file.info word (x.fdInfo (word 0).toNat) place with cloexec := some (mark.value word) }

/-! ## Descriptors that are refused -/

def FileKind.missing (kind : FileKind) : Errno := if kind == .socket then ENOTSOCK else EINVAL

def FdInfo.lacks (f : FdInfo) (access : Nat) : Option Errno :=
  if f.access.all [access, O_RDWR].contains then none else some EBADF

def FdNeed.refusal (f : FdInfo) : FdNeed → Option Errno
  | .entry | .start | .any | .file => none
  | .readable => f.lacks O_RDONLY
  | .writable => f.lacks O_WRONLY
  | .seekable => if f.kind.any [.pipe, .socket].contains then some ESPIPE else none
  | .ofKind kind => if f.kind.all (· == kind) then none else some kind.missing

def FdNeed.takesPath : FdNeed → Bool
  | .entry | .start | .any => true
  | _ => false

variable (x : State)

/-- The error for argument `k`, and whether it is early. -/
def Param.fdRefusal (word : Nat → U64) (input : Nat → List Byte) (k : Nat) :
    Param → Option (Errno × Bool)
  | .descriptor needs early =>
    if needs == .start && (word k == AT_FDCWD || (input (k + 1)).head? == some slash) then none
    else if x.notFound (word k).toNat needs.takesPath then some (EBADF, early)
    else (needs.refusal (x.fdInfo (word k).toNat)).map (·, early)
  | _ => none

/-! ## Descriptors that are good -/

/-- The lookup succeeds, and no code of a file system or driver runs. -/
def State.goodFd (n : Nat) : FdNeed → Bool
  | .entry => x.fdState n == .live
  | _ => (x.fdInfo n).kind.any (· != .named)

def Param.goodFd (word : Nat → U64) (input : Nat → List Byte) (k : Nat) : Param → Bool
  | .descriptor needs _ => x.goodFd (word k).toNat needs
  | .fdSet arg =>
    (Answered.members (input k)).all fun n => (word arg).toNat ≤ᵇ n || x.goodFd n .entry
  | _ => true

def Param.kindError : Param → Option Errno
  | .descriptor (.ofKind kind) true => some kind.missing
  | _ => none

def Param.isEntry : Param → Bool
  | .descriptor needs _ => needs == .entry
  | _ => false

/-- The call gives `EBADF` and `kindError` only for the arguments of its row. -/
def Signature.namesAllFds (word : Nat → U64) (c : Signature) : Bool :=
  match c.fds with
  | .replaces arg _ => x.fdLimit.any ((word arg).toNat <ᵇ min NR_OPEN_DEFAULT ·)
  | .uses => true
  | _ => c.params.any Param.isEntry

def FdUse.closesOne : FdUse → Bool
  | .closes first last => first == last
  | _ => false

/-- The results of `read` with room of this size, other than errors. -/
def FileKind.reads (size : Nat) : FileKind → Option (Nat → Bool)
  | .eventfd => some (· == 8)
  | .timerfd => some fun result => 8 ≤ᵇ size && [0, 8].contains result
  | .signalfd => some fun result => result != 0 && result % 128 == 0
  | .inotify => some fun result => result != 0 && result % 16 == 0
  | .epoll | .pidfd => some fun _ => false
  | _ => none

def FileKind.writes (size : Nat) : FileKind → Option (Nat → Bool)
  | .eventfd => some (· == 8)
  | .pipe => some fun result => if size ≤ᵇ PIPE_BUF then result == size else result != 0
  | .named | .socket | .memfd => none
  | _ => some fun _ => false

/-- What the first argument stands for decides a result that is no error. -/
def Signature.success (word : Nat → U64) (c : Signature) : Option (Nat → Bool) :=
  let f := x.fdInfo (word 0).toNat
  match c.fds with
  | .getsMark => f.cloexec.map fun set result => result == if set then 1 else 0
  | .getsAccess => f.access.map fun access result => accessOf (Bits.ofNat 64 result) == access
  | .reads => f.kind.bind (·.reads (word 2).toNat)
  | .writes => f.kind.bind (·.writes (word 2).toNat)
  | _ => none

/-- Tests of the result. `excused` are the errors for other arguments. -/
def Signature.fdPromises (c : Signature) (words : List U64) (inputs : List (List Byte))
    (excused : U64 → Bool) : List (U64 → Bool) :=
  let word := fun arg => words.getD arg 0#64
  let input := fun arg => inputs.getD arg []
  let refused := c.params.zipIdx.filterMap fun y => y.1.fdRefusal x word input y.2
  let good := c.params.zipIdx.all fun y => y.1.goodFd x word input y.2
  let barred := EBADF :: c.params.filterMap Param.kindError
  if !refused.isEmpty then
    [fun result => refused.any (negErrno ·.1 == result) || excused result
      || (!refused.any (·.2) && isErrno result)]
  else if c.fds.closesOne then if good then [(!isErrno ·)] else []
  else (if good && c.namesAllFds x word then
      [fun result => excused result || !barred.contains (errnoOf result)] else [])
    ++ (c.success x word).toList.map fun fits result => isErrno result || fits result.toNat

/-- At most `left` events. Each has 16 bytes, which end in the length of a name that follows. -/
def areEvents (bytes : List Byte) : (left : Nat) → Bool
  | .zero => bytes.isEmpty
  | .succ left =>
    let size := (u64At bytes 12).field 0 32
    let name := (bytes.drop 16).take size
    bytes.isEmpty || (name.length == size && size % 16 == 0 && name.getLast?.all (· == 0#8)
      && areEvents (bytes.drop (16 + size)) left)

/-- `SA_RESTART` works on known kinds but `named`, `socket` and `memfd`. `inotify` gives whole
events to a buffer that is `apart`. -/
def Signature.transferPromises (c : Signature) (n : Nat) (apart : Bool) :
    List (SyscallReply → Bool) :=
  let kind := (x.fdInfo n).kind
  let restarts := fun (a : SyscallReply) =>
    ![EINTR, ERESTARTNOINTR, ERESTARTNOHAND, ERESTART_RESTARTBLOCK].contains (errnoOf a.result)
  if kind.all [.named, .socket, .memfd].contains then []
  else if [.read, .readv, .pread64, .preadv, .preadv2].contains c.call then
    [restarts, fun a => kind != some .inotify || !apart || isErrno a.result
      || a.outputs.all fun y => areEvents (y.take a.result.toNat) y.length]
  else if [.write, .writev].contains c.call then [restarts] else []

/-- The reply keeps the promises, if there are any as the call starts in `x`. -/
def keepingPromises (promises : State → List (SyscallReply → Bool)) (c : M SyscallReply) :
    M SyscallReply :=
  if (promises x).isEmpty then c
  else c.interpret (onReply fun a y => admitIf (·.all fun fits => fits a) (promises y) y)

end X86.User.Linux
