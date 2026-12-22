-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Exec.Stack
public import X86User.Linux.Execve.Loaded

/-! One way to load a file. Searches for room go up if `mmapBase` is zero. Only what
`Loaded` promises is mapped, and each page has the frame of the same number. -/

@[expose] public section
namespace X86.User.Linux

/-- The inputs of this loader. -/
structure LoaderChoices where
  random : Bits 128
  pid : U64

namespace Load
variable (p : Image) (l : Option Image) (boot : Boot) (launch : Launch) (x : LoaderChoices)

/-- A random shift of under 16 GiB. -/
def slide : Nat := x.random.toNat % 2 ^ 22 * pageBytes

def stackTop : Nat :=
  if launch.fixedLayout then taskSize else taskSize - x.random.toNat / 2 ^ 64 % 2 ^ 22 * pageBytes

/-- Zero if searches only go up. -/
def mmapBase : Nat := if launch.fixedLayout then launch.fixedBase boot.settings else 0

def legacyBase : Nat :=
  TASK_UNMAPPED_BASE / pageBytes + if launch.fixedLayout then 0 else x.random.toNat / 2 ^ 96

/-- The first of `count` free pages: the highest below `down`, or else the lowest from `up`. -/
def findRoom (taken : List PageRange) (down up count : Nat) : Nat :=
  let free := fun first => taken.all (·.disjoint ⟨first, count⟩)
  let below := (down :: taken.map (·.first)).filter fun stop =>
    1 + count ≤ᵇ stop && stop ≤ᵇ down && free (stop - count)
  let above := (up :: taken.map (·.stop)).filter fun first => up ≤ᵇ first && free first
  if below.isEmpty then above.foldl min ((taken.map (·.stop)).foldl max up)
  else below.foldl max 0 - count

def place (taken : List Image) (count : Nat) : Nat :=
  findRoom (taken.map imageSpan) (mmapBase boot launch) (legacyBase launch x) count * pageBytes

/-- Where a movable file starts, before it is aligned. -/
def wanted (e : Elf) : Nat :=
  if e.interpreter.isSome then ELF_ET_DYN_BASE + if launch.fixedLayout then 0 else slide x * 64
  else place boot launch x [] ((e.stop - e.start) / pageBytes)

def program (f : File) (e : Elf) : Image :=
  let start := wanted boot launch x e / e.maxAlignment * e.maxAlignment - e.skew f
  ⟨f, e, if e.kind == .exec then 0 else start - e.start⟩

def interpreter : Option Image :=
  if p.elf.interpreter.isNone then none
  else (Elf.parseInterpreter launch.interpreter).map fun i =>
    let start := place boot launch x [p] ((i.stop - i.start) / pageBytes)
    ⟨launch.interpreter, i, if i.kind == .exec then 0 else start - i.start⟩

def vdsoCount : Nat := (boot.vdsoFile.map (pagesFor ·.image.size)).getD 0

def vdso : Nat := place boot launch x (p :: l.toList) (vdsoCount boot)

def stack : Stack.Args :=
  let described :=
    [(AT_PHDR, p.base + p.elf.phdr), (AT_PHENT, Elf.phentsize), (AT_PHNUM, p.elf.phnum),
     (AT_PAGESZ, pageBytes), (AT_BASE, (l.map (·.base)).getD 0), (AT_ENTRY, p.entry)]
      ++ boot.vdsoFile.toList.map fun _ => (AT_SYSINFO_EHDR, vdso p l boot launch x)
  { path := launch.path, args := launch.args, env := launch.env, random := x.random
    auxv := described.map (fun y => (y.1, Bits.ofNat 64 y.2)) ++ launch.auxvOn boot.fsgsbase }

def segmentAt (a : Nat) : Option Elf.Segment :=
  if p.base ≤ᵇ a then p.elf.segments.find? (·.contains (a - p.base)) else none

def mappingAt (page : Nat) : Option UserPage :=
  (segmentAt p (page * pageBytes)).map fun g =>
    ⟨page, g.readable, g.writable, g.executable, .normal⟩

def byteOf (a : Nat) : Byte := ((segmentAt p a).map (·.byte p.file (a - p.base))).getD 0#8

def rsp : Nat := (stack p l boot launch x).rsp (stackTop launch x)

def stackLow : Nat :=
  min (rsp p l boot launch x / pageBytes) (stackTop launch x / pageBytes - launch.mappedPages)

def vdsoPages : PageRange :=
  (boot.vdsoFile.map fun v => ⟨vdso p l boot launch x / pageBytes, pagesFor v.image.size⟩).getD
    nowhere

def pagesWith (promised library : PageRange) : PageMap :=
  .ofFn fun page =>
    if promised.contains page then some ⟨page, true, true, p.elf.executableStack, .normal⟩
    else if library.contains page then some ⟨page, true, false, false, .normal⟩
    else (mappingAt p page).or (l.bind (mappingAt · page))

def pages : PageMap :=
  pagesWith p l (.span (stackLow p l boot launch x) (stackTop launch x / pageBytes))
    (vdsoPages p l boot launch x)

def imageWith (main library : PageRange) : Contents := .ofFn fun a =>
  if main.contains (a / pageBytes) then byteOf p a
  else if library.contains (a / pageBytes) then
    (boot.vdsoFile.map (·.image.get (a - library.first * pageBytes))).getD 0#8
  else (l.map (byteOf · a)).getD 0#8

def image : Contents := imageWith p l boot (imageSpan p) (vdsoPages p l boot launch x)

def contents : Contents :=
  let pieces := (stack p l boot launch x).pieces (stackTop launch x)
  (image p l boot launch x).write (pieces.flatMap fun y => (List.range' y.1 y.2.length).zip y.2)

def regs : UserRegs where
  gpr := (Table.const 0#64).set .rsp (Bits.ofNat 64 (rsp p l boot launch x))
  rip := Bits.ofNat 64 (l.getD p).entry
  flags := .ofBits 0#64
  systemFlags := .ofBits X86_EFLAGS_IF
  cs := .flatCode64 (.ofBits USER_CS) ring3
  ss := .flatData (.ofBits USER_DS) ring3
  es := .null ring0
  ds := .null ring0
  fs := .null ring0
  gs := .null ring0
  vec := .const 0#512
  mask := .const 0#64
  x87 := .initial
  mxcsr := .initial
  tiles := .initial
  pkru := 0#32
  ssp := 0#64

def processImage : ProcessImage where
  program := p
  interpreter := l
  pages := pages p l boot launch x
  frames := userPages
  contents := contents p l boot launch x
  regs := regs p l boot launch x
  auxv := (stack p l boot launch x).fullAuxv (stackTop launch x)
  stackTop := stackTop launch x
  stackLow := stackLow p l boot launch x
  brk := minBrk p + if launch.fixedLayout then 0 else pageBytes + slide x % brkShift
  mmapBase := mmapBase boot launch
  legacyBase := legacyBase launch x
  vdso := vdsoPages p l boot launch x
  vdsoEntries := boot.vdsoFile.toList.flatMap (·.entriesAt (vdso p l boot launch x))
  pid := x.pid
  altStackFlags := SS_DISABLE
  xsaveSize := 512

end Load

def load (boot : Boot) (f : File) (launch : Launch) (x : LoaderChoices) :
    Option (UserMachine interface State) :=
  if loadable f launch && boot.settings.valid && isTaskId x.pid then
    (Elf.parse f).map fun e =>
      let p := Load.program boot launch x f e
      (Load.processImage p (Load.interpreter p boot launch x) boot launch x).machine boot launch
  else none

end X86.User.Linux
