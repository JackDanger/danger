-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.UserMachine

/-! The kernel keeps a buffer pinned until it unpins it or the thread leaves the kernel. A race on a
pinned buffer is outside the model, with two exceptions.
- Bytes that the kernel may be filling, perhaps in pieces, may be read by a load, a locked update
  that keeps every value or a loose pin, which get any value.
- Bytes under a pin that `yields` may be written, and may then be contested, but a locked update
  may change only input.

A change of the frames under a pinned buffer is outside the model too. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ : Type} (K : Kernel I κ) (s : UserMachine I κ)

def Buffer.pin (x : Buffer) (space : AddressSpace) : Pin := ⟨x, x.loc space, false⟩

/-- The space still grants the buffer, at the same physical addresses. -/
def Pin.intact (x : Pin) (space : AddressSpace) : Bool :=
  x.buffer.accessible space && x.buffer.loc space == x.loc

abbrev Pins.intact (pins : Pins) (space : AddressSpace) : Bool := pins.held.all (·.intact space)

/-- What is pinned after a request. -/
def KernelReq.pinnedAfter (space : AddressSpace) (before : List Pin) : KernelReq I κ → List Pin
  | .pinRead buffer | .pin buffer => buffer.pin space :: before
  | .pinLoose buffer => { buffer.pin space with loose := true } :: before
  | .unpin kept => before.filter (kept ·.buffer)
  | _ => before

/-- A new loose pin has no contested bytes. -/
def KernelReq.contestedAfter (space : AddressSpace) (before : Loc) : KernelReq I κ → Loc
  | .pinLoose buffer => before.filter (!(buffer.loc space).contains ·)
  | _ => before

abbrev KernelReq.pinsAfter (space : AddressSpace) (pins : Pins) (q : KernelReq I κ) : Pins :=
  ⟨q.pinnedAfter space pins.held, pins.written, q.contestedAfter space pins.contested⟩

def Thread.pinned : Thread I κ → List Pin
  | .inKernel pins _ => pins.held
  | _ => []

/-! ## Bytes being filled -/

/-- The bytes that the kernel may be filling for a thread. -/
def Thread.pinnedForWrite (t : Thread I κ) : Loc :=
  (t.pinned.filter (·.buffer.kind == .write)).flatMap (·.loc)

def UserMachine.pinnedForWrite : Loc := s.threads.flatMap Thread.pinnedForWrite

/-- The kernel may be filling the byte, or it is outside the space in a frame that the kernel
`forgets`. Otherwise a load under way when its page is taken away finds the bytes of that page. -/
def UserMachine.Unknown (a : PAddr) : Prop :=
  a ∈ s.pinnedForWrite ∨ (s.space K).Unreachable a ∧ K.forgets s.kernel (a / pageBytes) = true

/-- The thread sees more than zeros in the frame, outside bytes pinned for writing. -/
def UserMachine.nonzero (i : Nat) (frame : Nat) : Bool :=
  let seen := (List.range' (frame * pageBytes) pageBytes).filter ((s.memView i).get · != 0#8)
  !seen.isEmpty && !seen.all (s.pinnedForWrite.filter (· / pageBytes == frame)).contains

/-- What the thread sees in a buffer that is within reach and not pinned for writing. -/
def UserMachine.peek (i : Nat) (x : Buffer) : Option (List Byte) :=
  if x.accessible (s.reach K) && !overlap (s.loc K x) s.pinnedForWrite then
    some ((s.loc K x).map (s.memView i).get)
  else none

def dropLoc (loc : Loc) (bytes : Bytes) : Bytes := bytes.filter (!loc.contains ·.1)

abbrev UserMachine.holdsUnpinned (bytes : Bytes) : Bool :=
  s.mem.contents.holds (dropLoc s.pinnedForWrite bytes)

/-- Memory and the kernel hold what the act finds, except in bytes pinned for writing. -/
def UserMachine.accepts (a : I.Act) : Bool :=
  s.holdsUnpinned (K.effectOf s.kernel a).reads && !(K.effectOf s.kernel a).next.isEmpty

/-! ## Races -/

def Pin.isLooseInput (x : Pin) : Bool := x.loose && x.buffer.kind == .read

/-- Others may store to it: loose input, or loose output that no thread holds as fetched code. -/
def UserMachine.yields (x : Pin) : Bool :=
  x.isLooseInput || (x.loose && (List.range s.threads.length).all fun j =>
    (s.threads.get j).isAbsent
      || (s.mem.prefetched.get (.thread j)).all (!overlap x.loc ·.bytes.loc))

/-- As `ranges`, but a loose pin counts only once it is held. -/
def KernelProg.uses : KernelProg I κ UserRegs → List Buffer
  | .ask (.pinLoose _) _ => []
  | rest => rest.ranges

/-- The bytes a thread is about to use or has pinned, for one kind of access. In user code only
fetches count, as reads. Loose input does not count. -/
def Thread.accesses (space : AddressSpace) : Thread I κ → AccessKind → Loc
  | .running _ _ (.ask (.fetch loc) _), .read => loc
  | .inKernel pins rest, kind =>
    let all := rest.uses.map (·.pin space) ++ pins.held.filter (!·.isLooseInput)
    (all.filter (·.buffer.kind == kind)).flatMap (·.loc)
  | _, _ => []

/-- The bytes of a locked update that is next, unless user code keeps what it has `seen`. -/
def Thread.updates (space : AddressSpace) (seen : Contents) : Thread I κ → Loc
  | .running _ _ (.ask (.rmw _ loc f) _) =>
    let old := seen.read (8 * loc.length) loc
    if f old == old then [] else loc
  | .inKernel _ (.ask (.rmw a _) _) => (Buffer.word32 a .write).loc space
  | _ => []

/-- Thread `j` has buffered a store to a pin that does not yield, writes one that is not loose, or
reads one that the kernel may be filling. A locked update reads and writes, and may find `junk` in
such bytes. -/
def UserMachine.racesWith (j : Nat) (junk : Contents) (x : Pin) : Bool :=
  let seen := if x.buffer.kind == .write then junk else s.memView j
  let space := (s.seenBy K j).reach K
  let uses := fun kind =>
    overlap x.loc ((s.threads.get j).updates space seen ++ (s.threads.get j).accesses space kind)
  (!s.yields x && !s.mem.avoids (.thread j) x.loc) || (!x.loose && uses .write)
    || (x.buffer.kind == .write && uses .read)

/-! ## Loose pins -/

/-- Thread `j` has buffered a store to this byte of a loose pin or, if it is input, may write it. -/
def UserMachine.contests (j : Nat) (a : PAddr) (x : Pin) : Bool :=
  let t := s.threads.get j
  let writes := t.updates ((s.seenBy K j).reach K) (s.memView j) ++ t.pinnedForWrite
  x.loose && x.loc.contains a
    && (!s.mem.avoids (.thread j) [a] || (x.isLooseInput && writes.contains a))

def Pins.underLoose (pins : Pins) (loc : Loc) : Loc :=
  loc.filter fun a => pins.held.any fun x => x.loose && x.loc.contains a

/-- Those of the bytes that are under a loose pin become contested. -/
def Thread.contest (loc : Loc) : Thread I κ → Thread I κ
  | .inKernel pins rest =>
    .inKernel { pins with contested := pins.underLoose loc ++ pins.contested } rest
  | t => t

/-- The contested bytes that are still under a loose pin. -/
def Thread.contested : Thread I κ → Loc
  | .inKernel pins _ => pins.underLoose pins.contested
  | _ => []

/-- The input among these pins of thread `i`, with `junk` where others may be filling it. -/
def UserMachine.input (i : Nat) (junk : Bytes) (pins : List Pin) : List Byte :=
  let filled := junk.filter ((s.setThread i .absent).pinnedForWrite.contains ·.1)
  ((pins.filter (·.isLooseInput)).flatMap (·.loc)).map ((s.memView i).write filled).get

/-- The request whose reply the thread waits for, with contested bytes. -/
def UserMachine.disturbed (i : Nat) : Option I.Request :=
  match s.threads.get i with
  | .inKernel _ (.ask (.receive q _ _) _) =>
    if (s.threads.get i).contested.isEmpty then none else some q
  | _ => none

end X86.User
