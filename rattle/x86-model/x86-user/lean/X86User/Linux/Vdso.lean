-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Signal.Fault

/-! The functions of the vDSO, the library that Linux maps into a process. Each counts as a stay in
the kernel, from its first instruction to its return. -/

@[expose] public section
namespace X86.User.Linux
open Insn

/-- The upper half of the result is lost. -/
def asInt (c : M U64) : M U64 := do
  let result ← toWord c
  pure ((← anyBits 32) ++ result.slice 0 32)

def returnWritten (pages : List Nat) : M Unit := forM (returnFreed fun _ => true) pages

/-- A failure comes from a system call, which does not return in a dying process. -/
def returning (i : Nat) (taken : List Nat) (c : M U64) : M U64 :=
  onFail (ensuring c (returnWritten taken)) fun _ => void (unlessGroupExit i)

/-! ## Random bytes -/

/-- The size of a seed, the state that `getrandom` keeps in memory of the process. -/
def seedBytes : Nat := 144

/-- A call for random bytes, which has the size of a seed in R8. -/
def drawsRandom (u : UserRegs) (call : Sysno) : Bool :=
  call == .getrandom && (u.gpr.get .r8).toNat == seedBytes

/-- All ones in R8 asks for the size of a seed, and the rights and flags with which to map it. -/
def describeSeed (u : UserRegs) : M U64 := do
  let r := u.gpr.get
  let told := [Bits.ofNat 64 seedBytes, readWrite, MAP_DROPPABLE ||| MAP_ANONYMOUS]
  demand (r .rdi == 0#64 && r .rsi == 0#64 && (r .rdx).field 0 32 == 0 && ~~~r .r8 == 0#64)
  returnZero (copyOut (r .rcx) (told.flatMap (·.toBytes.take 4) ++ Bits.toBytes 0#416))

/-- The place of a seed that lies within a droppable page. -/
def State.seed (x : State) (a : Nat) : Option Nat :=
  let holds := fun (m : UserPage) =>
    m.state == .droppable && m.writable && a % pageBytes + seedBytes ≤ᵇ pageBytes
  ((x.pages.get (a / pageBytes)).filter holds).map (·.frame * pageBytes + a % pageBytes)

/-- The seed overlaps no other and serves one thread at a time. -/
def withSeed (u : UserRegs) (c : M U64) : M U64 := do
  let a := u.gpr.get .rcx
  let place ← orUnmodelled ((← get).seed a.toNat)
  let mark := fun user (x : State) =>
    { x with seeds := (place, user) :: x.seeds.filter (·.1 != place) }
  demand ((← getModifyState (mark (some a.toNat))).seeds.all fun s =>
    if s.1 == place then s.2.isNone else PageRange.disjoint ⟨s.1, seedBytes⟩ ⟨place, seedBytes⟩)
  ensuring c (modifyState (mark none))

/-- More may be written than the result says. -/
def drawRandom (a size flags : U64) : M U64 := do
  let room ← Param.marshal [a, size] a ⟨a, size.toNat, .write⟩ (.outReceived 1)
  let args := [room, .value size, .value (Param.int.truncate flags)]
  let row := Signature.lockless .getrandom (.cutWith [EINTR] (.sameOrPages 1)) []
  let reply ← fillingFreed (← getMm) (outputs args) (row.filled args) do
    pinOutputs args
    askUninterruptibly .getrandom (row.result.allows [a, size]) args
  ofWord reply.result

/-- Drawing uses XMM0 to XMM9. -/
def loseVectors (u : UserRegs) (call : Sysno) : M UserRegs := do
  if drawsRandom u call then
    let lost ← anyBits 1280
    let low := fun (v : VReg) => (u.vec.get v).splice 0 (lost.slice (128 * v.toNat) 128)
    pure { u with vec := .ofFn fun v => if v.toNat <ᵇ 10 then low v else u.vec.get v }
  else pure u

/-! ## Calls -/

/-- The buffers that a function fills. Null is no buffer, but for `clock_gettime`. -/
def vdsoBuffers (u : UserRegs) (call : Sysno) : Option (List Buffer) :=
  let given := fun (sizes : List (Gpr × Nat)) =>
    some ((sizes.map fun x => Buffer.mk (u.gpr.get x.1) x.2 .write).filter (·.start != 0#64))
  match call with
  | .gettimeofday => given [(.rdi, 16), (.rsi, 8)]
  | .time => given [(.rdi, 8)]
  | .clock_gettime => some [⟨u.gpr.get .rsi, 16, .write⟩]
  | .clock_getres => given [(.rsi, 16)]
  | .getcpu => given [(.rdi, 4), (.rsi, 4)]
  | .getrandom =>
    given [if drawsRandom u call then (.rdi, (u.gpr.get .rsi).toNat) else (.rcx, 64)]
  | _ => none

def vdsoBody (i : Nat) (u : UserRegs) (call : Sysno) (taken : List Nat) : M U64 :=
  let r := u.gpr.get
  let ask := returning i taken (external i call [r .rdi, r .rsi])
  match call with
  | .time | .getcpu => ask
  | .getrandom =>
    if drawsRandom u call then
      returning i taken (withSeed u (drawRandom (r .rdi) (r .rsi) (r .rdx)))
    else describeSeed u
  | _ => asInt ask

def clobberRegs (u : UserRegs) : List Gpr → M UserRegs
  | [] => pure u
  | g :: rest => do clobberRegs { u with gpr := u.gpr.set g (← anyBits 64) } rest

def apxGprs : List Gpr := (List.range 16).map extendedGpr

def anyFlags : M Flags := do return { Flags.ofBits (← anyBits 64) with df := false }

/-- The arithmetic flags and the registers that a callee need not keep are lost. This is user code,
so it returns even in a dying process. -/
def vdsoReturn (i : Nat) (u : UserRegs) (rip result : U64) : M UserRegs := do
  let gpr := (u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).set .rax result
  let v ← clobberRegs { u with rip := rip, gpr := gpr, flags := (← anyFlags) }
    ([.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] ++ apxGprs)
  returnLive i v (← get)

/-- The parts that lie in other pages. -/
def outsidePages (pages : List Nat) (buffers : List Buffer) : List Buffer :=
  if pages.isEmpty then buffers
  else (buffers.flatMap splitByPage).filter fun r => !pages.contains (pageOf r.start)

/-- What a stopped function needs to go on: its registers `v`, its buffers outside the pages that it
`spared`, and its stack within the `room` below that of its caller `u`. The first words are `room`,
the number of those pages, and the pages. -/
def vdsoSnapshot (u v : UserRegs) (room : Nat) (spared : List Nat) (x : State) : M (List Byte) := do
  let top := (u.gpr.get .rsp).toNat + 8
  let low := max ((v.gpr.get .rsp).toNat - redZone.toNat) (top - 8 - room)
  let steady := { v with systemFlags.rf := false }
  let buffers := outsidePages spared (((x.vdsoEntries.lookup u.rip).bind (vdsoBuffers u)).getD [])
  let bytes ← mapM pinReadBuffer (⟨Bits.ofNat 64 low, top - low, .write⟩ :: buffers)
  let words := (room :: spared.length :: spared).map (Bits.ofNat 64) ++ sigcontextWords steady
    ++ apxGprs.map v.gpr.get
  pure (words.flatMap Bits.toBytes ++ bytes.flatten)

def calleeSaved : List Gpr := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- If the stack is aligned, each value that the caller `u` gets back is in a register of `v` or in
a word of the stack `used` so far, or else none has moved. -/
def keepCalleeSaved (u v : UserRegs) (used : List Byte) : UserRegs :=
  let words := (List.range (used.length / 8)).map fun k => u64At used (used.length % 8 + 8 * k)
  let found := fun g => (sigcontextGprs.map v.gpr.get ++ words).contains (u.gpr.get g)
  if (u.gpr.get .rsp).field 0 3 != 0 || calleeSaved.all found then v
  else { v with gpr := calleeSaved.foldl (fun t g => t.set g (u.gpr.get g)) v.gpr }

/-- A signal finds the thread anywhere in the pages of the vDSO, with the buffers half written and
almost anything in the general registers but RSP. The trace shows that the call has begun. At an
entry point it has not, and the signal finds the registers of the caller. -/
def interruptVdso (u : UserRegs) (call : Sysno) (buffers : List Buffer) (room : Nat)
    (spared : List Nat) (x : State) (signal : UserRegs → M UserRegs) : M UserRegs := do
  let depth ← choose (.upTo x.boot.vdsoStack)
  let sp := u.gpr.get .rsp - Bits.ofNat 64 depth
  let rip := x.vdso.address + Bits.ofNat 64 (← choose (.upTo (x.vdso.count * pageBytes - 1)))
  let inside := { u with rip := rip, gpr := u.gpr.set .rsp sp, flags := (← anyFlags) }
  if (x.vdsoEntries.lookup rip).isSome then signal u
  else
    notify (.vdsoInterrupted call)
    when (drawsRandom u call) (void (withSeed u (pure 0#64)))
    forM (fun b => copyOutAny b.start b.size) (outsidePages spared buffers)
    let any ← clobberRegs inside (sigcontextGprs.dropLast ++ apxGprs)
    let used := min depth room
    let v := keepCalleeSaved u any (← pinRead (u.gpr.get .rsp - Bits.ofNat 64 used) used)
    let bytes ← vdsoSnapshot u v room spared x
    modifyState fun y => { y with interruptedVdso := insertSaved ⟨sp, bytes, u⟩ y.interruptedVdso }
    signal v

/-- A function that has kept to `room` bytes above a freed page may now write that page, from `low`
up. The result is the new room. -/
def growVdsoStack (low : U64) (room most : Nat) : M Nat := do
  if room == most then pure room
  else if ← chance .partialWrite then
    reuseFreed (pageOf low)
    copyOutAny low (most - room)
    pure most
  else pure room

/-- Borrow some of these pages, which then count as written. The result is the others. -/
def takeFreed (pages : List Nat) : (left : Nat) → M (List Nat)
  | .zero => pure pages
  | .succ left => do
    let page := pages.getD (← choose (.index (pages.length - 1))) 0
    forM borrowFreed (pages.filter (· == page))
    takeFreed (pages.filter (· != page)) left

def spareFreed (pages : List Nat) : M (List Nat) := do
  if pages.isEmpty then pure [] else takeFreed pages (← choose (.upTo pages.length))

/-- The freed pages under buffers that can be filled to their end. -/
def MmState.freedToFill (x : MmState) (buffers : List Buffer) : List Nat :=
  (buffers.filter (·.size ≤ᵇ MAX_RW_COUNT)).flatMap x.freedUnder

/-- A function other than `time` and `getcpu` may make the call that it stands for, which filters
must pass whatever its arguments. A clock up to `CLOCK_AUX_LAST` is passed on as it is. -/
def demandUnfiltered (call : Sysno) (first : U64) (t : KernelTask) : M Unit := do
  let any ← mapM (fun _ => anyBits 64) (List.range 6)
  let clock := [Sysno.clock_gettime, .clock_getres].contains call && first.toNat ≤ᵇ CLOCK_AUX_LAST
  let args := if clock then first :: any.drop 1 else any
  demand ([Sysno.time, .getcpu].contains call || (t.seccomp call.number args).isNone)

/-- The buffers avoid the function's stack and the `rseq` area. Both are private, and apart. -/
def MmState.vdsoApart (x : MmState) (stack : Buffer) (area : U64) (buffers : List Buffer) : Bool :=
  let avoid := fun (start : U64) (size : Nat) =>
    !x.sharedAt start.toNat size && buffers.all (disjointFrom start size)
  avoid stack.start stack.size && avoid area rseqAreaBytes && disjointFrom area rseqAreaBytes stack

/-- Freed pages may lie under the stack or else, but for `describeSeed`, under buffers. In a dying
process, a function returns only if it writes the latter. A signal does not stop it every time.
One that asks for time and zone may use more stack between the two. If the lower page of its stack
refuses, and goes on doing so, it keeps to the upper one or faults. It may reach new stack late. -/
def enterVdso (i : Nat) (caller : UserRegs) (x : State) : M UserRegs := do
  let call ← orUnmodelled (x.vdsoEntries.lookup caller.rip)
  let u ← loseVectors caller call
  let buffers ← orUnmodelled (vdsoBuffers u call)
  let stack : Buffer :=
    ⟨u.gpr.get .rsp - Bits.ofNat 64 x.boot.vdsoStack, x.boot.vdsoStack + 8, .write⟩
  let area := (x.task i).rseq
  demand (x.vdsoApart stack area buffers && !(u.flags.df || u.systemFlags.tf || u.systemFlags.ac))
  let pages := x.freedToFill buffers
  let freed := x.lazyFree (pageOf stack.start) && pages.isEmpty
    && !(call == .gettimeofday && buffers.length == 2)
  let refused := x.mustFault .write stack.start && !x.unreached stack
  let above := if freed || refused then (u.gpr.get .rsp).field 0 12 else x.boot.vdsoStack
  let most := if refused then above else x.boot.vdsoStack
  let start := u.gpr.get .rsp - Bits.ofNat 64 above
  let rip := u64At (← request (.pinRead ⟨start, above + 8, .write⟩)) above
  demand (x.isUserAddress rip)
  forM (fun b => pin b.start b.size) (outsidePages pages buffers)
  when (area != 0#64) (pinRseqArea i area (x.task i).rseqLen)
  let spared ← spareFreed pages
  let taken := pages.filter (!spared.contains ·)
  store start (← choose (.bytes above))
  let room ← growVdsoStack stack.start above most
  let y ← get
  demand (!refused || y.mustFault .write stack.start)
  demandUnfiltered call (u.gpr.get .rdi) (y.task i)
  if (← boundedChance i call .insideVdso) && y.signalPending i then
    returnWritten taken
    interruptVdso u call buffers room spared y (deliverSignal i)
  else if refused && (← chance .partialWrite) then
    let la := stack.start + Bits.ofNat 64 (← choose (.upTo (x.boot.vdsoStack - above - 1)))
    returnWritten taken
    interruptVdso u call buffers room spared y (signalPageFault i · la .write y.mm)
  else
    let result ← toWord (vdsoBody i u call taken)
    when (!spared.isEmpty) (void (unlessGroupExit i))
    void (growVdsoStack stack.start room most)
    when (x.unreached stack) do store start (← choose (.bytes above))
    when refused do demand ((← get).mustFault .write stack.start)
    vdsoReturn i u rip result

/-- The thread must enter a function or go on with a stopped one, which counts as calling it again,
once. -/
def runVdso (i : Nat) (v : UserRegs) (x : State) : M UserRegs := do
  if (x.vdsoEntries.lookup v.rip).isSome then enterVdso i v x
  else
    let s ← orUnmodelled (x.interruptedVdso.find? (·.address == v.gpr.get .rsp))
    let word := fun k => (u64At s.bytes (8 * k)).toNat
    demand ((← vdsoSnapshot s.regs v (word 0) ((List.range' 2 (word 1)).map word) x) == s.bytes)
    modifyState fun y =>
      { y with interruptedVdso := y.interruptedVdso.filter (·.address != s.address) }
    enterVdso i { v with rip := s.regs.rip, gpr := s.regs.gpr } x

end X86.User.Linux
