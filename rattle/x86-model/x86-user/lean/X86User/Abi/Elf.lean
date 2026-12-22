-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address
public import X86User.Abi.ElfNumbers
public import X86User.Abi.Limits

/-! Executable files, as Linux loads them. -/

@[expose] public section
namespace X86.User

structure File where
  size : Nat
  byte : Nat → Byte

def File.ofList (bytes : List Byte) : File := ⟨bytes.length, fun i => bytes.getD i 0#8⟩

/-- Zero past the end. -/
def File.get (f : File) (i : Nat) : Byte := if i <ᵇ f.size then f.byte i else 0#8

def File.bytes (f : File) (offset len : Nat) : List Byte := (List.range' offset len).map f.get

/-- The little-endian number in `len` bytes, at most eight. -/
def File.uint (f : File) (offset len : Nat) : Nat := (Bits.ofBytes 64 (f.bytes offset len)).toNat

/-- `fileSize` bytes of the file from `offset`, then zeros up to `memSize`. -/
structure Elf.Segment where
  addr : Nat
  memSize : Nat
  offset : Nat
  fileSize : Nat
  readable : Bool
  writable : Bool
  executable : Bool
  deriving DecidableEq

/-- Whether addresses are final (ET_EXEC) or relative to a page the kernel picks (ET_DYN). -/
inductive Elf.Kind
  | exec
  | dyn
  deriving DecidableEq

structure Elf where
  kind : Elf.Kind
  entry : Nat
  /-- What stays mapped (`mappings`), in address order, sharing no page. -/
  segments : List Elf.Segment
  /-- Segments of no size, but for the first. They count when Linux looks for room. -/
  emptySegments : List Elf.Segment
  /-- What the segments, empty ones too, ask of the address of the first one. -/
  alignments : List Nat
  /-- Where the last segment with the program headers puts them; zero if there is none. -/
  phdr : Nat
  phnum : Nat
  executableStack : Bool
  /-- The path of the program that runs first and links this one. -/
  interpreter : Option (List Byte)
  deriving DecidableEq

namespace Elf

/-- The start of the first page. -/
def Segment.pageStart (s : Segment) : Nat := s.addr / pageBytes * pageBytes

/-- The end of the last page. -/
def Segment.pageEnd (s : Segment) : Nat :=
  (s.addr + s.memSize + pageBytes - 1) / pageBytes * pageBytes

def Segment.contains (s : Segment) (a : Nat) : Bool := s.pageStart ≤ᵇ a && a <ᵇ s.pageEnd

/-- The byte at a covered address. Whole pages of the file are mapped, so the segment's neighbours
in the file show around it, except that zeros, if there are any, run to the end of the page. -/
def Segment.byte (s : Segment) (f : File) (a : Nat) : Byte :=
  let zeroed := s.fileSize <ᵇ s.memSize && s.addr + s.fileSize ≤ᵇ a
  if s.fileSize == 0 || zeroed then 0#8 else f.get (s.offset + a - s.addr)

def start (e : Elf) : Nat := (e.segments.map (·.pageStart)).headD 0

def stop (e : Elf) : Nat := e.segments.foldl (fun a g => max a g.pageEnd) 0

/-- The bytes from the lowest segment to the highest, empty ones too. -/
def totalSize (e : Elf) : Nat :=
  e.emptySegments.foldl (fun a g => max a g.pageEnd) e.stop
    - e.emptySegments.foldl (fun a g => min a g.pageStart) e.start

/-- The largest alignment asked for. Only powers of two from a page up count. -/
def maxAlignment (e : Elf) : Nat :=
  (e.alignments.filter fun a => 2 ^ 63 % a == 0 && a % pageBytes == 0).foldl max pageBytes

/-- The bytes below a base that a movable file needs, so that it never lands below its own
addresses. -/
def needs (e : Elf) : Nat := e.start + e.totalSize + e.maxAlignment + hugePage

/-- Movable files and the vDSO fit below the lowest `mmap_base`. A fixed file, with these above it,
ends no higher than a movable one can. -/
def fitsWith (e : Elf) (interpreter : Nat) : Bool :=
  let more := interpreter + vdsoRoom
  (if e.kind == .dyn then e.needs else 0) + more + maxShift ≤ᵇ taskSize / 6
    && e.stop + more ≤ᵇ taskSize / 6 * 5

/-- The movable interpreter `i` finds room from its own addresses up. A fixed program leaves it
below itself, or between itself and the lowest `mmap_base`. -/
def leavesRoom (e i : Elf) : Bool :=
  e.kind == .dyn || i.start == 0 || i.needs ≤ᵇ e.start
    || e.stop + i.needs + maxShift ≤ᵇ taskSize / 6 + i.start

/-! ## Parsing -/

structure ProgramHeader where
  type : Nat
  alignment : Nat
  segment : Segment

abbrev phentsize : Nat := 56

/-- What may be written may be read. -/
def ProgramHeader.parse (f : File) (offset : Nat) : ProgramHeader where
  type := f.uint offset 4
  alignment := f.uint (offset + 48) 8
  segment :=
    { addr := f.uint (offset + 16) 8
      memSize := f.uint (offset + 40) 8
      offset := f.uint (offset + 8) 8
      fileSize := f.uint (offset + 32) 8
      readable := (f.get (offset + 4)).bit 2 || (f.get (offset + 4)).bit 1
      writable := (f.get (offset + 4)).bit 1
      executable := (f.get (offset + 4)).bit 0 }

def ProgramHeader.isLoad (h : ProgramHeader) : Bool := h.type == PT_LOAD
def ProgramHeader.isInterpreter (h : ProgramHeader) : Bool := h.type == PT_INTERP
def ProgramHeader.isStack (h : ProgramHeader) : Bool := h.type == PT_GNU_STACK

/-- It asks for a power of two above a page. -/
def ProgramHeader.isAligned (h : ProgramHeader) : Bool :=
  2 ^ 63 % h.alignment == 0 && pageBytes <ᵇ h.alignment

/-- The magic number, 64-bit, little-endian, x86-64. -/
def isElf (f : File) : Bool :=
  64 ≤ᵇ f.size && f.uint 0 6 == 0x0102464C457F && f.uint 18 2 == EM_X86_64

def Kind.parse (f : File) : Option Kind :=
  if f.uint 16 2 == ET_EXEC then some .exec
  else if f.uint 16 2 == ET_DYN then some .dyn else none

def phoff (f : File) : Nat := f.uint 32 8

/-- The program headers, at most 64 KiB of them. -/
def programHeaders (f : File) : Option (List ProgramHeader) :=
  let count := f.uint 56 2
  let size := count * phentsize
  if f.uint 54 2 == phentsize && size ≤ᵇ 2 ^ 16 && phoff f + size ≤ᵇ f.size then
    some ((List.range count).map fun i => ProgramHeader.parse f (phoff f + i * phentsize))
  else none

def Kind.lowest : Kind → Nat
  | .exec => pageBytes
  | .dyn => 0

def Segment.inFile (s : Segment) (f : File) : Bool := s.offset + s.fileSize ≤ᵇ f.size

/-- Offset and address agree within a page. -/
def Segment.valid (s : Segment) (f : File) : Bool :=
  let mappable := s.inFile f && s.offset % pageBytes == s.addr % pageBytes
  s.memSize != 0 && s.fileSize ≤ᵇ s.memSize && (s.fileSize == 0 || mappable)

/-- Linkers leave such headers for empty sections. They map nothing. -/
def Segment.isEmpty (s : Segment) : Bool := s.memSize == 0 && s.fileSize == 0

/-- The part below `limit`, the start of a page. -/
def Segment.below (s : Segment) (limit : Nat) : Segment :=
  if s.pageEnd ≤ᵇ limit then s
  else { s with memSize := limit - s.addr, fileSize := min s.fileSize (limit - s.addr) }

/-- The part from `limit`, the start of a page. -/
def Segment.above (s : Segment) (limit : Nat) : Segment :=
  if limit ≤ᵇ s.addr then s
  else
    { s with
      addr := limit, memSize := s.addr + s.memSize - limit
      offset := s.offset + limit - s.addr, fileSize := s.addr + s.fileSize - limit }

/-- Linux cannot zero the last page of the file unless it is writable. Pages of zeros always are. -/
def Segment.parts (s : Segment) : List Segment :=
  let file := { s with memSize := s.fileSize }
  let zeros := if s.fileSize == 0 then s.pageStart else file.pageEnd
  if s.writable || s.memSize ≤ᵇ s.fileSize then [s]
  else [file, ⟨zeros, s.pageEnd - zeros, 0, 0, true, true, s.executable⟩]

/-- The same pages of the file, from the start of the first. -/
def Segment.widened (s : Segment) : Segment :=
  let more := if s.fileSize == 0 then 0 else min (s.addr % pageBytes) (s.offset % pageBytes)
  { s with
    addr := s.addr - more, memSize := s.memSize + more
    offset := s.offset - more, fileSize := s.fileSize + more }

/-- A segment replaces what was on its pages. -/
def Segment.over (s : Segment) (old : List Segment) : List Segment :=
  (old.map (·.below s.pageStart) ++ s.parts ++ old.map (·.above s.pageEnd)).filter (·.memSize != 0)

def mappings (segments : List Segment) : List Segment := segments.foldl (fun old s => s.over old) []

/-- The segments lie in order from `low` up, on pages of their own. -/
def ordered (low : Nat) : List Segment → Bool
  | [] => true
  | s :: rest => low ≤ᵇ s.pageStart && ordered s.pageEnd rest

/-- The first segment places the program and maps the file. If Linux searches for room, the segment
has the lowest page, and starts at its first byte unless the place is then `aligned`: the search
could go past 47 bits. -/
def firstSegmentOk (searched aligned : Bool) : List Segment → Bool
  | [] => false
  | s :: rest => s.fileSize != 0
    && (!searched || ((s.addr % pageBytes == 0 || aligned) && rest.all (s.pageStart ≤ᵇ ·.addr)))

def Segment.isPath (s : Segment) (f : File) : Bool :=
  s.inFile f && 2 ≤ᵇ s.fileSize && s.fileSize ≤ᵇ PATH_MAX
    && f.get s.offset != 0#8 && f.get (s.offset + s.fileSize - 1) == 0#8

def Segment.path (s : Segment) (f : File) : List Byte :=
  (f.bytes s.offset s.fileSize).takeWhile (· != 0#8)

/-- The address of a byte of the file, if the segment has it. -/
def Segment.addrOfOffset (s : Segment) (offset : Nat) : Option Nat :=
  if s.offset ≤ᵇ offset && offset <ᵇ s.offset + s.fileSize then some (s.addr + offset - s.offset)
  else none

/-- The first interpreter header counts, and the last stack header. Without one the stack is not
executable. The entry point is below the end of the last page. Where the heap follows the file, no
empty segment lies above the others. -/
def ofHeaders (f : File) (kind : Kind) (headers : List ProgramHeader) : Option Elf :=
  let all := headers.filter ProgramHeader.isLoad
  let loads := all.take 1 ++ (all.drop 1).filter (!·.segment.isEmpty)
  let segments := loads.map (·.segment)
  let interpreter := headers.find? ProgramHeader.isInterpreter
  let heapApart := kind == .dyn && interpreter.isNone
  let aligned := all.any ProgramHeader.isAligned
  let entry := f.uint 24 8
  if loads.all (·.segment.valid f) && ordered kind.lowest (mappings segments)
      && firstSegmentOk heapApart aligned segments && interpreter.all (·.segment.isPath f)
      && (mappings segments).any (entry <ᵇ ·.pageEnd)
      && (heapApart || all.all fun h => segments.any (h.segment.pageEnd ≤ᵇ ·.pageEnd)) then
    some
      { kind := kind
        entry := entry
        segments := mappings segments
        emptySegments := ((all.drop 1).map (·.segment)).filter (·.isEmpty)
        alignments := all.map (·.alignment)
        phdr := (segments.reverse.findSome? (·.addrOfOffset (phoff f))).getD 0
        phnum := headers.length
        executableStack := (headers.reverse.find? ProgramHeader.isStack).any (·.segment.executable)
        interpreter := interpreter.map (·.segment.path f) }
  else none

/-- `none` for files not described here. Linux may still refuse to start the others. -/
def parse (f : File) : Option Elf :=
  if isElf f then (Kind.parse f).bind fun kind =>
    ((programHeaders f).bind (ofHeaders f kind)).filter (·.fitsWith 0) else none

/-- As `parse`, but only the pages of loaded segments count. -/
def parseInterpreter (f : File) : Option Elf :=
  let pages := fun (headers : List ProgramHeader) =>
    (headers.filter ProgramHeader.isLoad).map fun h => { h with segment := h.segment.widened }
  if isElf f then (Kind.parse f).bind fun kind =>
    (((programHeaders f).map pages).bind (ofHeaders f kind)).filter (·.fitsWith 0) else none

/-- The address of the segment that Linux maps first. -/
def firstAddr (f : File) : Nat :=
  (((programHeaders f).bind (·.find? ProgramHeader.isLoad)).map (·.segment.addr)).getD 0

/-- How far a movable program starts below its place. Linux subtracts the first address from the
place, then rounds down. If no power of two is asked for, the place is inside a page. -/
def skew (e : Elf) (f : File) : Nat :=
  let inside := if e.alignments.any (2 ^ 63 % · == 0) then 0 else taskSize / 3 * 2 % pageBytes
  (firstAddr f - inside + pageBytes - 1) / pageBytes * pageBytes - e.start

/-- Linux puts the fixed interpreter `i` over whatever is there, and first clears `totalSize` bytes
from its first segment up. True if that spares the stack, and the program wherever it may be. -/
def sparedBy (e : Elf) (f : File) (i : Elf) (g : File) : Bool :=
  let reach := max i.stop (firstAddr g / pageBytes * pageBytes + i.totalSize)
  let low := if e.kind == .dyn then ELF_ET_DYN_BASE - e.maxAlignment - e.skew f else e.start
  let high := if e.kind == .dyn then ELF_ET_DYN_BASE + maxShift + e.stop - e.start else e.stop
  reach ≤ᵇ low || (high ≤ᵇ i.start && reach ≤ᵇ taskSize / 6 * 5)

/-! ## Symbols of a library whose addresses are offsets in the file -/

/-- The tags and values of the dynamic section. -/
def dynamic (f : File) : List (Nat × Nat) :=
  let found := (programHeaders f).bind (·.find? (·.type == PT_DYNAMIC))
  ((found.map (·.segment)).filter fun s => s.inFile f && s.addr == s.offset).toList.flatMap fun s =>
    let pair := fun k => (f.uint (s.offset + 16 * k) 8, f.uint (s.offset + 16 * k + 8) 8)
    ((List.range (s.fileSize / 16)).map pair).takeWhile (·.1 != DT_NULL)

/-- Names with their addresses, if the tables lie in the file. The hash table has the count. -/
def symbols (f : File) : List (List Byte × Nat) :=
  let tag := fun t => ((dynamic f).lookup t).getD f.size
  let count := f.uint (tag DT_HASH + 4) 4
  let name := fun n => (f.bytes (tag DT_STRTAB + n) (tag DT_STRSZ - n)).takeWhile (· != 0#8)
  let symbol := fun a => (name (f.uint a 4), f.uint (a + 8) 8)
  if isElf f && tag DT_HASH + 8 ≤ᵇ f.size && tag DT_SYMTAB + 24 * count ≤ᵇ f.size
      && tag DT_STRTAB + tag DT_STRSZ <ᵇ f.size then
    (List.range count).map fun k => symbol (tag DT_SYMTAB + 24 * k)
  else []

/-- The first symbol of that name. -/
def findSymbol (f : File) (name : List Byte) : Option Nat := (symbols f).lookup name

end Elf

/-- A file in memory, `base` bytes above the addresses it names. -/
structure Image where
  file : File
  elf : Elf
  base : Nat

def Image.start (i : Image) : Nat := i.base + i.elf.start
def Image.stop (i : Image) : Nat := i.base + i.elf.stop
def Image.entry (i : Image) : Nat := i.base + i.elf.entry

/-- The address that Linux aligned for a movable program. -/
def Image.place (i : Image) : Nat := i.start + i.elf.skew i.file

def Image.contains (i : Image) (a : Nat) : Bool :=
  i.base ≤ᵇ a && i.elf.segments.any (·.contains (a - i.base))

end X86.User
