-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Pages
public import X86User.Linux.Signal.Pending
public import X86User.Machine.UserMachine
public import X86User.Linux.Execve.Stack

/-! A process just after `execve` of a file. -/

@[expose] public section
namespace X86.User.Linux

def Vdso.entriesAt (v : Vdso) (start : Nat) : List (U64 × Sysno) :=
  v.entries.map fun x => (Bits.ofNat 64 (start + x.1), x.2)

/-- What the process is given, as it sees it. -/
structure Launch where
  /-- The name by which the program was started (`AT_EXECFN`). -/
  path : List Byte
  (args env : List (List Byte))
  /-- The soft limit (`RLIMIT_STACK`), in bytes. -/
  stackLimit : U64
  /-- The entries for users, groups, secure mode and features (see `auxvOn`). -/
  auxv : Auxv
  /-- Sets of signals. -/
  (blocked ignored : U64)
  seccomp : SeccompFilter
  /-- The interpreter that Linux loads. Not used if the program names none. -/
  interpreter : File
  /-- No ASLR and not the legacy layout, so that `ProcessImage.Fixed` holds. False says nothing. -/
  fixedLayout : Bool
  /-- The descriptors that are open. -/
  descriptors : List Nat
  /-- New ones are the lowest, free numbers are known, and `openFiles` are followed. False says
  nothing. -/
  lowestFds : Bool
  /-- The soft limit on new ones (`RLIMIT_NOFILE`), if it is to be followed. -/
  fdLimit : Option U64
  /-- Errors that a call with a row may get, as from a filter or a kernel built without it. -/
  refusals : List Errno
  /-- Users and groups are followed (`Linux/Attr`). False says nothing. -/
  keepsIds : Bool

/-- No optional promise about replies is asked, and EPERM may refuse a call. -/
def Launch.loose (l : Launch) : Bool :=
  !l.lowestFds && l.fdLimit.isNone && l.refusals.contains EPERM && !l.keepsIds

/-- The bytes of the arguments, the environment and the path. -/
def Launch.strings (l : Launch) : Nat := (Stack.cStrings (l.args ++ l.env ++ [l.path])).length

/-- The most that lies above the first stack pointer: a word, the strings, a random gap, the
platform name and the random bytes, the vectors, and two alignments. -/
def Launch.aboveRsp (l : Launch) : Nat :=
  8 + l.strings + (stackJitter - 1) + 23 + 8 * ((l.args ++ l.env).length + 3)
    + 16 * (loaderAuxKeys.length + l.auxv.length) + 2 * 15

/-- The stack that `AT_MINSIGSTKSZ` asks for holds a signal frame with this XSAVE area. The rest of
the frame has 440 bytes, and alignment takes up to 78. -/
def Launch.minSigstackFits (l : Launch) (xsaveSize : Nat) : Bool :=
  l.auxv.all fun y => y.1 != AT_MINSIGSTKSZ || xsaveSize + 518 ≤ᵇ y.2.toNat

/-- The entries as the process finds them. Bit 1 of `AT_HWCAP2` says whether FSGSBASE is on. -/
def Launch.auxvOn (l : Launch) (fsgsbase : Bool) : Auxv :=
  l.auxv.map fun y => (y.1, if y.1 == AT_HWCAP2 then y.2.setBit 1 fsgsbase else y.2)

/-- The pages to which the stack can grow, counted from its top, while nothing takes the room. -/
def Launch.stackPages (l : Launch) (c : Settings) : Nat :=
  min l.stackLimit.toNat c.stackRoom / pageBytes

/-- The pages of stack that `execve` is sure to map. -/
def Launch.mappedPages (l : Launch) : Nat :=
  min (l.stackLimit.toNat / pageBytes) (pagesFor (8 + l.strings) + stackExpand)

/-- The bytes below the first stack pointer that are sure to be mapped. With many arguments there
are none. -/
def Launch.stackBytes (l : Launch) : Nat := l.mappedPages * pageBytes - l.aboveRsp

/-- The bytes below the first stack pointer to which the stack can grow. -/
def Launch.stackDepth (l : Launch) (c : Settings) : Nat := l.stackPages c * pageBytes - l.aboveRsp

/-- The room for strings and pointers (`bprm_stack_limits`). In secure mode the limit may have been
capped since. -/
def Launch.argRoom (l : Launch) : Nat :=
  let most := STK_LIM.toNat / 4 * 3
  if l.auxv.contains (AT_SECURE, 1#64) && l.stackLimit == STK_LIM then most
  else max (min most (l.stackLimit.toNat / 4)) ARG_MAX

/-- Linux counts pointers before it adds up to `addedArgs` arguments. -/
def Launch.argsFit (l : Launch) : Bool :=
  l.strings + 8 * ((l.args ++ l.env).length - addedArgs) ≤ᵇ l.argRoom
    && l.auxv.length <ᵇ auxvEntries

/-- The launches that the model covers: the limit leaves room below the first stack pointer. Linux
meets the other conditions. -/
def Launch.valid (l : Launch) : Bool :=
  l.aboveRsp <ᵇ l.stackLimit.toNat / pageBytes * pageBytes
    && l.argsFit && l.minSigstackFits 512 && !l.path.contains 0#8
    && !l.args.isEmpty && !(l.args ++ l.env).any (·.contains 0#8)
    && l.auxv.all (!loaderAuxKeys.contains ·.1)

/-- The page of `mmap_base` before ASLR lowers it. Linux keeps room for the limit, the gap and
`shift`, from 128 MiB to five sixths of the space. -/
def Launch.baseBelow (l : Launch) (c : Settings) (shift : Nat) : Nat :=
  let room := l.stackLimit.toNat + c.guard * pageBytes + shift
  pagesFor (taskSize - min (max room minStackRoom) (taskSize / 6 * 5))

abbrev Launch.fixedBase (l : Launch) (c : Settings) : Nat := l.baseBelow c 0

/-- The address of the random bytes without ASLR. The strings end a word below the top, and below
them lie the platform name (7 bytes) and the 16 random bytes. -/
def Launch.fixedRandom (l : Launch) : Nat := (taskSize - 8 - l.strings) / 16 * 16 - 23

def Launch.actions (l : Launch) : Table Signo Sigaction :=
  .ofFn fun signo => .initial (sigismember (blockable l.ignored) signo)

def Launch.task (l : Launch) (c : Settings) (id : U64) (flags : Bits 32) : KernelTask :=
  { KernelTask.new 0 id 0#64 (blockable l.blocked) with
    altStack := ⟨0#64, flags, 0#64⟩, seccomp := l.seccomp
    attrs := if l.keepsIds then .atStart c l.auxv else [] }

/-- The file parses, as does its interpreter if it names one, they fit, and the launch is valid. -/
def loadable (f : File) (launch : Launch) : Bool :=
  (Elf.parse f).any (fun e => e.interpreter.isNone
      || (Elf.parseInterpreter launch.interpreter).any fun i =>
        if i.kind == .exec then e.sparedBy f i launch.interpreter
        else e.fitsWith i.needs && e.leavesRoom i)
    && launch.valid

/-- The interpreter that is loaded for `e`. -/
def Launch.InterpreterFor (l : Launch) (e : Elf) : Option Image → Prop
  | none => e.interpreter = none
  | some i => e.interpreter.isSome ∧ i.file = l.interpreter ∧
    Elf.parseInterpreter l.interpreter = some i.elf

structure EntryRegs (entry : Nat) (u : UserRegs) : Prop where
  rip : u.rip = Bits.ofNat 64 entry
  zeroed : ∀ g, g ≠ .rsp → u.gpr.get g = 0#64
  flags : u.flags = .ofBits 0#64
  systemFlags : u.systemFlags = .ofBits X86_EFLAGS_IF
  cs : u.cs = .flatCode64 (.ofBits USER_CS) ring3
  ss : u.ss = .flatData (.ofBits USER_DS) ring3
  data : nullDataSegments u ∧ u.fs.base = 0#64 ∧ u.gs.base = 0#64
  floats : u.x87 = .initial ∧ u.mxcsr = .initial
  vectors : u.vec = .const 0#512 ∧ u.mask = .const 0#64 ∧ u.tiles = .initial
  pkru : u.pkru.slice 0 2 = 0#2

/-- The heap starts up to `brkShift` above this. -/
def minBrk (program : Image) : Nat :=
  if program.elf.kind == .dyn && program.elf.interpreter.isNone then ELF_ET_DYN_BASE + pageBytes
  else program.stop

/-- The pages from the first segment to the last. -/
def imageSpan (i : Image) : PageRange := .between i.start i.stop

/-- The pages that Linux may leave unused when it finds room for a file. It counts empty segments,
and may align a large file. -/
def spareFor (i : Image) : Nat :=
  i.elf.totalSize / pageBytes - (imageSpan i).count
    + if i.elf.totalSize <ᵇ hugePage then 0 else hugePage / pageBytes

/-- `count` pages in a row from `low` up to `high` are outside `taken`. It is enough to try the
places that end at `high` or where a range starts. -/
def roomAmong (taken : List PageRange) (low high count : Nat) : Bool :=
  (high :: taken.map (·.first)).any fun stop =>
    low + count ≤ᵇ stop && stop ≤ᵇ high && taken.all (·.disjoint ⟨stop - count, count⟩)

/-- What Linux chooses when it loads a program. -/
structure ProcessImage where
  program : Image
  interpreter : Option Image
  pages : PageMap
  /-- The number of frames in use. -/
  frames : Nat
  contents : Contents
  regs : UserRegs
  auxv : Auxv
  /-- The address just above the stack. -/
  stackTop : Nat
  /-- The lowest page of the stack. -/
  stackLow : Nat
  brk : Nat
  /-- The pages from which Linux searches for room, first down and then up. The first is zero if it
  only searches up. -/
  (mmapBase legacyBase : Nat)
  vdso : PageRange
  vdsoEntries : List (U64 × Sysno)
  pid : U64
  /-- The flags of the stack for handlers. -/
  altStackFlags : Bits 32
  xsaveSize : Nat

namespace ProcessImage
variable (x : ProcessImage) (boot : Boot) (f : File) (launch : Launch)

/-! ## The process that starts -/

def imagePages : Table Nat Bool := .ofFn fun page =>
  x.program.contains (page * pageBytes) || x.interpreter.any (·.contains (page * pageBytes))

/-- The pages of segments that show nothing of the file. -/
def bss : List PageRange :=
  (x.program :: x.interpreter.toList).flatMap fun i => i.elf.segments.map fun g =>
    .between (i.base + if g.fileSize == 0 then g.pageStart else g.addr + g.fileSize)
      (i.base + g.pageEnd)

def state : State where
  mm :=
    { pages := x.pages, maybeMapped := [], runEnds := (x.vdso :: x.bss).map (·.stop - 1)
      remapping := [], expectedFaults := []
      borrowed := .const false, hasFreed := false
      rightsExact := .ofFn fun p => (x.pages.get p).any fun m =>
        m.writable || (x.imagePages.get p && (m.readable || !m.executable))
      forkAdvice := .const ⟨false, false⟩, bss := x.bss
      nextFrame := x.frames + x.stackLow, initialFrames := ⟨0, x.frames⟩
      immovable := [⟨x.frames, x.stackLow⟩, ⟨0, x.frames⟩], sealed := .const false
      locked := .const false, locksNew := false
      files := [], nextMapping := 0, lastMapping := .const 0
      shared := .const false, pageCache := [], startBrk := x.brk, brk := x.brk
      stack :=
        { low := x.stackLow, top := pagesFor x.stackTop, seam := pagesFor x.stackTop
          frames := [⟨x.frames, x.stackLow⟩]
          mmapBase := x.mmapBase, legacyBase := x.legacyBase, limit := launch.stackLimit }
      savedAuxv := x.auxv, futexQueue := [], piLocks := [], barriers := []
      waitingOnMany := [], touched := .const false, mapped := 0, resident := 0
      allocHistory := [], boot := boot }
  signals :=
    { actions := launch.actions, pending := [], timers := .const .once, spuriouslyWoken := []
      picked := none, wokenFor := [], halting := [], stopped := false
      unkillable := x.pid == 1#64, xsaveSize := x.xsaveSize, savedXsave := [] }
  group :=
    { pid := x.pid, isRoot := true, threads := [0]
      tasks := [launch.task boot.settings x.pid x.altStackFlags]
      unborn := [], lastMasks := [], lastStacks := [], groupExit := none
      addingFilter := [], tileGrant := none, inVfork := false, madeBy := 0#64, unshared := 0#64
      firstThread := 0, parent := none, ending := [], wakeFirst := [], endsLate := false
      fds := some (.of (launch.descriptors.foldr (fun n t => t.set n .live) (.const .free))
        (.of (.const ⟨none, none, some false⟩) (launch.descriptors.foldr max 0 + 1)))
      openFiles := .empty
      lowestFds := launch.lowestFds, fdLimit := launch.fdLimit.map (·.toNat)
      refusals := launch.refusals, keepsIds := launch.keepsIds, readings := [] }
  vdsoMap := { vdso := x.vdso, vdsoEntries := x.vdsoEntries, interruptedVdso := [], seeds := [] }
  sharers := []
  otherSpaces := []
  rootStatus := none
  family := .empty

def machine : UserMachine interface State where
  threads := [.ready x.regs]
  kernel := x.state boot launch
  mem := .initial x.contents
  status := none

/-! ## The choices that Linux may make -/

def rsp : Nat := (x.regs.gpr.get .rsp).toNat

def byteAt (la : Nat) : Option Byte := (x.pages.space.lookup .read la).map x.contents.get

def MappedAs (la : Nat) (writable executable : Bool) : Prop :=
  ∃ frame, x.pages.get (la / pageBytes) =
    some { frame, readable := true, writable, executable, state := .normal }

abbrev NoRights (page : Nat) : Prop :=
  ∃ frame, x.pages.get page =
    some { frame, readable := false, writable := false, executable := false, state := .normal }

/-- The stack can reach its limit above `mmap_base`, unless the room for it is capped. -/
def highestBase : Nat :=
  max (x.stackTop / pageBytes - launch.stackLimit.toNat / pageBytes - boot.guard)
    (pagesFor (taskSize - taskSize / 6 * 5))

/-- Linux takes the highest room below `mmapBase`, or else the lowest from `legacyBase` up. It may
look for `spare` pages more than it uses. -/
def foundAt (taken : List Image) (p : PageRange) (spare : Nat) : Bool :=
  let room := fun low high => roomAmong (taken.map imageSpan) low high (p.count + spare)
  (p.stop ≤ᵇ x.mmapBase && !room (p.first + 1) x.mmapBase)
    || (x.legacyBase ≤ᵇ p.first + spare && !room boot.lowestPage x.mmapBase
      && !room x.legacyBase (p.stop - 1))

/-- The segments are in place, below the stack. -/
def SegmentsMapped (i : Image) : Prop :=
  ∀ g a, g ∈ i.elf.segments → g.contains a → ∃ frame,
    x.pages.get ((i.base + a) / pageBytes) =
        some ⟨frame, g.readable, g.writable, g.executable, .normal⟩ ∧
      x.contents.get (frame * pageBytes + (i.base + a) % pageBytes) = g.byte i.file a ∧
      i.base + a < x.stackLow * pageBytes

/-- Under a fixed program, Linux takes the start of a movable interpreter as a hint, and raises a
low one. -/
def atHint (i : Image) : Bool :=
  x.program.elf.kind == .exec && i.elf.start != 0
    && (i.base == 0 || i.start ≤ᵇ boot.lowestPage * pageBytes)

structure InterpreterAt (i : Image) : Prop where
  placed : i.base % pageBytes = 0 ∧ (i.elf.kind = .exec → i.base = 0)
  /-- At its hint or placed like the vDSO, even between segments of the program. -/
  found : i.elf.kind = .dyn →
    x.atHint boot i ∨ x.foundAt boot [x.program] (imageSpan i) (spareFor i)
  segments : x.SegmentsMapped i
  apart : ∀ a, i.start ≤ a → a < i.stop → x.program.contains a = false
  /-- A movable program is then moved up from `ELF_ET_DYN_BASE` at random, and down to its
  alignment. -/
  movable : x.program.elf.kind = .dyn →
    ELF_ET_DYN_BASE < x.program.place + x.program.elf.maxAlignment ∧
      x.program.place < ELF_ET_DYN_BASE + maxShift

/-- The image starts at `page`, just above its data, which the space does not grant. -/
structure VdsoAt (v : Vdso) (page : Nat) : Prop where
  told : x.auxv.Maps AT_SYSINFO_EHDR (page * pageBytes)
  image : ∀ i, i < v.image.size →
    x.MappedAs (page * pageBytes + i) (writable := false) (executable := false) ∧
    x.byteAt (page * pageBytes + i) = some (v.image.byte i)
  pages : x.vdso.first ≤ page ∧ x.vdso.stop = page + pagesFor v.image.size
  /-- The data comes first, and all is apart from the stack. -/
  placed : page ≤ x.vdso.first + boot.vvar ∧ (x.vdso.stop ≤ x.stackLow ∨
    v.aboveStack ∧ x.stackTop ≤ x.vdso.first * pageBytes)
  data : ∀ p, x.vdso.first ≤ p → p < page → x.NoRights p
  entries : x.vdsoEntries = v.entriesAt (page * pageBytes)

def HasVdso : Option Vdso → Prop
  | none => (∀ y, y ∈ x.auxv → y.1 ≠ AT_SYSINFO_EHDR) ∧ x.vdso = nowhere ∧ x.vdsoEntries = []
  | some v => ∃ page, x.VdsoAt boot v page

/-- The places without ASLR. -/
structure Fixed : Prop where
  stackTop : x.stackTop = taskSize
  random : x.auxv.Maps AT_RANDOM launch.fixedRandom
  rsp : x.rsp =
    (launch.fixedRandom - (Stack.argBlock 0 launch.args launch.env x.auxv).length) / 16 * 16
  program : x.program.elf.kind = .dyn → x.interpreter.isSome →
    x.program.place = ELF_ET_DYN_BASE / x.program.elf.maxAlignment * x.program.elf.maxAlignment
  heap : x.brk = minBrk x.program
  bases : x.mmapBase = launch.fixedBase boot.settings ∧
    x.legacyBase = TASK_UNMAPPED_BASE / pageBytes

/-- What is not bounded here may be anything. -/
structure Valid : Prop where
  loads : loadable f launch
  settings : boot.settings.valid
  parsed : x.program.file = f ∧ Elf.parse f = some x.program.elf
  interpreter : launch.InterpreterFor x.program.elf x.interpreter
  placed : x.program.base % pageBytes = 0 ∧ (x.program.elf.kind = .exec → x.program.base = 0)
  /-- Linux finds room for a movable file with no interpreter, then lowers it to its alignment. -/
  found : x.program.elf.kind = .dyn → x.interpreter = none →
    x.foundAt boot [] (imageSpan x.program)
      (spareFor x.program + (x.program.elf.maxAlignment + x.program.elf.skew f) / pageBytes - 1)
  aligned : x.program.elf.kind = .dyn → x.program.place % x.program.elf.maxAlignment = 0
  segments : x.SegmentsMapped x.program
  linked : ∀ i, x.interpreter = some i → x.InterpreterAt boot i
  stack : ∀ a, x.stackLow * pageBytes ≤ a → a < x.stackTop →
    x.MappedAs a (writable := true) x.program.elf.executableStack
  only : ∀ p, (x.pages.get p).isSome → x.imagePages.get p ∨ x.vdso.contains p ∨
    x.stackLow ≤ p ∧ p * pageBytes < x.stackTop
  low : ∀ p, (x.pages.get p).isSome → p + 1 < userPages
  stackHigh : taskSize ≤ x.stackTop + stackShift + stackJitter
  stackAbove : x.stackTop ≤ x.rsp + launch.aboveRsp
  /-- A zero byte and a word follow. -/
  path : x.auxv.Maps AT_EXECFN (x.stackTop - 9 - launch.path.length)
  /-- `execve` may have mapped more, as for the vectors. -/
  stackSize : x.stackTop % pageBytes = 0 ∧ x.stackLow ≤ x.rsp / pageBytes ∧
    x.stackLow + launch.mappedPages ≤ x.stackTop / pageBytes ∧
    x.stackTop / pageBytes ≤ x.stackLow + launch.stackPages boot.settings ∧
    (x.stackLow = x.rsp / pageBytes ∨
      x.stackTop / pageBytes ≤ x.stackLow + launch.mappedPages + boot.extraStack)
  /-- Nothing else is mapped in `stackPages` or the gap below them. -/
  stackRoom : ∀ p, (x.pages.get p).isSome → p < x.stackLow →
    p + boot.guard + launch.stackPages boot.settings < x.stackTop / pageBytes
  argBlock : Stack.Initial (fun a => if a.toNat <ᵇ x.stackTop then x.byteAt a.toNat else none)
    (x.regs.gpr.get .rsp) launch.path launch.args launch.env x.auxv
  describes : x.auxv.Describes x.program x.interpreter
  givenAuxv : x.auxv.filter (!loaderAuxKeys.contains ·.1) = launch.auxvOn boot.fsgsbase
  vdso : x.HasVdso boot boot.vdsoFile
  vdsoApart : ∀ p, x.vdso.contains p → x.imagePages.get p = false
  vdsoFound : ∀ p, x.vdso.contains p → p < x.stackLow →
    x.foundAt boot (x.program :: x.interpreter.toList) x.vdso 0
  regs : EntryRegs (x.interpreter.getD x.program).entry x.regs
  pid : isTaskId x.pid
  /-- A new program has no tile data. A marker of four bytes may follow the area. -/
  xsaveSize : 512 ≤ x.xsaveSize ∧ x.xsaveSize ≤ tileConfigEnd + 4 ∧
    launch.minSigstackFits x.xsaveSize
  heap : x.brk % pageBytes = 0 ∧ minBrk x.program ≤ x.brk ∧
    x.brk ≤ minBrk x.program + brkShift
  /-- ASLR moves both bases by the same distance. -/
  mmapBase : x.mmapBase = 0 ∨ x.mmapBase ≤ x.highestBase boot launch ∧
    (x.mmapBase = launch.fixedBase boot.settings ∨ x.mmapBase + x.legacyBase =
      launch.baseBelow boot.settings stackShift + TASK_UNMAPPED_BASE / pageBytes)
  legacyBase : TASK_UNMAPPED_BASE ≤ x.legacyBase * pageBytes ∧
    x.legacyBase * pageBytes < TASK_UNMAPPED_BASE + maxShift
  fixed : launch.fixedLayout → x.Fixed boot launch
  /-- The other frames, with those for the stack to gain, are unused and hold zeros. -/
  unused : (∀ p m, x.pages.get p = some m → m.frame < x.frames) ∧
    ∀ a, x.frames * pageBytes ≤ a → x.contents.get a = 0#8

end ProcessImage
variable (s : UserMachine interface State)

def State.pageIn (x : State) (space page : Nat) : Option UserPage :=
  x.spaces[space]?.bind (·.vm.pages.get page)

/-- Private pages have frames of their own, and unused frames hold zeros. -/
structure WellFormed : Prop where
  pages : ∀ k p m, s.kernel.pageIn k p = some m →
    PageRange.valid ⟨p, 1⟩ ∧ m.frame < s.kernel.nextFrame
  privateApart : ∀ k l p q m m', s.kernel.pageIn k p = some m → s.kernel.pageIn l q = some m' →
    m.frame = m'.frame → k = l ∧ p = q ∨ s.kernel.shared.get m.frame
  zeros : ∀ a, s.kernel.nextFrame * pageBytes ≤ a →
    s.mem.contents.get a = 0#8 ∧ ∀ i : Nat, s.mem.avoids (.thread i) [a]

/-- The process is one that `execve` of `f` may produce. -/
def Loaded (boot : Boot) (f : File) (launch : Launch) : Prop :=
  ∃ x : ProcessImage, x.Valid boot f launch ∧ s = x.machine boot launch ∧ WellFormed s

end X86.User.Linux
