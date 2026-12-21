-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Boot.Board
import X86Run.Fast.Block

/-! The machine at reset, with firmware, a kernel and its parameters in memory. -/
namespace X86.Boot

/-- At FFFFFF80H. It enters 64-bit mode and follows the 64-bit boot protocol of Linux. -/
def firmware : List Byte :=
  [0x66, 0xB9, 0x1B, 0, 0, 0,                 -- mov ecx, APIC_BASE
   0x0F, 0x32,                                -- rdmsr
   0x80, 0xCC, 4,                             -- or ah, 4: x2APIC mode
   0x0F, 0x30,                                -- wrmsr
   0x66, 0xB9, 0x80, 0, 0, 0xC0,              -- mov ecx, EFER
   0x0F, 0x32,                                -- rdmsr
   0x80, 0xCC, 1,                             -- or ah, 1: long mode
   0x0F, 0x30,                                -- wrmsr
   0x66, 0xB8, 0x20, 0, 0, 0,                 -- mov eax, PAE
   0x0F, 0x22, 0xE0,                          -- mov cr4, eax
   0x66, 0xB8, 0, 0x90, 0, 0,                 -- mov eax, 9000H
   0x0F, 0x22, 0xD8,                          -- mov cr3, eax
   0x0F, 0x01, 0x16, 0, 5,                    -- lgdt [500H]
   0x66, 0xB8, 0x11, 0, 0, 0x80,              -- mov eax, PG | ET | PE
   0x0F, 0x22, 0xC0,                          -- mov cr0, eax
   0x66, 0xEA, 0xC2, 0xFF, 0xFF, 0xFF, 16, 0, -- jmp 10H:FFFFFFC2H, the next line
   0xB8, 0x18, 0, 0, 0,                       -- mov eax, 18H
   0x8E, 0xD8, 0x8E, 0xC0, 0x8E, 0xD0,        -- mov ds, eax; mov es, eax; mov ss, eax
   0xBE, 0, 0x70, 0, 0,                       -- mov esi, 7000H
   0xFF, 0x24, 0x25, 8, 5, 0, 0].rightpad     -- jmp [508H]
  0x70 0 ++ [0xEB, 0x8E]                      -- reset: jmp FF80H

def rom : Contents := .ofFn fun a => if a < 0xFFFFFF80 then 0 else firmware.getD (a - 0xFFFFFF80) 0

/-- Numbers with their sizes, lowest byte first. -/
def bytes (numbers : List (Nat × Nat)) : ByteArray :=
  List.toByteArray <| numbers.flatMap fun (size, v) =>
    (List.range size).map fun k => (v >>> (8 * k)).toUInt8

def number (file : ByteArray) (a size : Nat) : Nat :=
  (file.extract a (a + size)).toList.foldr (fun x v => x.toNat + 256 * v) 0

/-- Bytes at an address. -/
abbrev Piece := Nat × ByteArray

structure Kernel where
  entry : Nat
  /-- The end of the memory it needs to start. -/
  past : Nat
  pieces : List Piece
  /-- The setup header of the boot protocol. -/
  header : ByteArray

/-- A 64-bit vmlinux (ELF) or bzImage file. -/
def Kernel.parse (file : ByteArray) : Option Kernel :=
  let word (a) := number file a 8
  if number file 0 5 == 0x2464C457F then
    let headers := (List.range (number file 56 2)).map (word 32 + number file 54 2 * ·)
    if headers.any (file.size < · + 56) then none else
    let loaded := headers.filter (number file · 4 == 1)
    let stop (h) := word (h + 8) + word (h + 32)
    if loaded.any (file.size < stop ·) then none else
    some ⟨word 24, (loaded.map fun h => word (h + 24) + word (h + 40)).foldl max 0,
      loaded.map fun h => (word (h + 24), file.extract (word (h + 8)) (stop h)),
      bytes [(13, 0), (4, 0xAA55)] ++ "HdrS".toUTF8 ++ bytes [(2, 0x20F)]⟩
  else if file.extract 0x202 0x206 == "HdrS".toUTF8 && (word 0x236).testBit 0 then
    let (target, code) := (word 0x258, file.extract (512 * (number file 0x1F1 1 + 1)) file.size)
    if code.size + 16 ≤ 16 * number file 0x1F4 4 then none else
    some ⟨target + 0x200, target + number file 0x260 4, [(target, code)],
      file.extract 0x1F1 (0x202 + number file 0x201 1)⟩
  else none

structure Files where
  kernel : Kernel
  initrd : ByteArray
  command : String

/-- The processors and the external interrupt, in Intel's MultiProcessor Specification. -/
def processorTable (a cores : Nat) : ByteArray :=
  let checked (k) (x : ByteArray) := x.set! k (-x.foldl (· + ·) 0)
  let entry (i) := [(1, 0), (1, i), (1, 0x14), (17, if i == 0 then 3 else 1)]
  let entries := bytes ((List.range cores).flatMap entry ++ [(6, 0x303), (2, 0xFF)])
  checked 10 ("_MP_".toUTF8 ++ bytes [(4, a + 16), (1, 1), (7, 4)]) ++
    checked 7 ("PCMP".toUTF8 ++ bytes [(2, 44 + entries.size), (2, 4)] ++
      "x86-run x86-model   ".toUTF8 ++ bytes [(6, 0), (2, cores + 1), (8, 0xFEE00000)] ++ entries)

namespace Board
variable (b : Board) (files : Files)

def size : Nat := b.megabytes * 2 ^ 20

def initrdAt : Nat := (b.size - files.initrd.size) / pageBytes * pageBytes

def holds : Bool :=
  let room (a) := 2 ^ 20 ≤ a && a ≤ b.initrdAt files
  room files.kernel.past && files.kernel.pieces.all fun (a, x) => room a && room (a + x.size)

def pieces : List Piece :=
  let (params, command, low) := (0x7000, 0x20000, 0x9FC00)
  files.kernel.pieces ++
  [(b.initrdAt files, files.initrd), (command, files.command.toUTF8),
   (low, processorTable low b.cores), (0x413, bytes [(2, low / 1024)]),
   -- For the firmware: descriptors, with GDTR and the entry point in free slots, and page tables.
   (0x500, bytes [(2, 31), (6, 0x500), (8, files.kernel.entry)]),
   (0x510, bytes [(8, 0xAF9B000000FFFF), (8, 0xCF93000000FFFF)]),
   (0x9000, bytes [(8, 0xA003)]), (0xA000, bytes ([0, 1, 2, 3].map fun k => (8, k <<< 30 + 0x83))),
   -- hdr, type_of_loader, ramdisk_image, cmd_line_ptr, e820_entries and e820_table
   (params + 0x1F1, files.kernel.header), (params + 0x210, bytes [(1, 0xFF)]),
   (params + 0x218, bytes [(4, b.initrdAt files), (4, files.initrd.size)]),
   (params + 0x228, bytes [(4, command)]), (params + 0x1E8, bytes [(1, 2)]),
   (params + 0x2D0, bytes [(8, 0), (8, low), (4, 1), (8, 2 ^ 20), (8, b.size - 2 ^ 20), (4, 1)])]

def memory : Fast.Block :=
  let megabyte : ByteArray := ⟨.replicate (2 ^ 20) 0⟩
  let zeros := b.megabytes.repeat (· ++ megabyte) (.emptyWithCapacity b.size)
  let ram := (b.pieces files).foldl (fun ram (a, x) => x.copySlice 0 ram a x.size) zeros
  ⟨0, ram, ⟨.replicate (b.size / pageBytes) 1⟩, rom⟩

/-- What a reset keeps, as at power-on but with caches on and x87 as after FNINIT.
SDM 3A Table 12-1. -/
def kept : Regs :=
  let none := Segment.initial (.null 0) 0
  { gpr := .const 0, vec := .const 0, mask := .const 0, x87 := .initial, tiles := .initial
    mxcsr := .initial, xcr0 := (Xcr0.ofBits 1).get rfl, xss := 0, xfd := 0, xfdErr := 0
    cr0 := .ofBits 0x10, pat := 0x0007040600070406, pkru := 0, pkrs := 0, debug := .initial
    star := .ofBits 0, lstar := 0, cstar := 0, fmask := 0, kernelGsBase := 0
    sysenter := ⟨.null 0, 0, 0, 0⟩, tscAux := 0, tscAdjust := 0, pasid := 0, userMsrCtl := 0
    ssp := 0, cet := .initial, fred := .initial, uintr := .initial, virt := .initial
    rip := 0, flags := .ofBits 0, systemFlags := .ofBits 0, cpl := 0, hidden := .initial
    cs := none, ss := none, ds := none, es := none, fs := none, gs := none
    gdtr := ⟨0, 0⟩, idtr := ⟨0, 0⟩, ldtr := ⟨.null 0, ⟨0, 0⟩, 0⟩, tr := ⟨⟨.null 0, ⟨0, 0⟩, 0⟩, .b32⟩
    cr2 := 0, cr3 := .ofBits 0, cr4 := .ofBits 0, cr8 := 0, efer := .initial }

def reset (contents : Contents) : X86Machine b.cores :=
  let held := Table.ofFn fun index => ((msrs b.vendor).lookup index.toNat).getD 0
  Machine.reset b.config 0 (fun _ => kept) contents ⟨.const held, .const 0, [], []⟩

def start : X86Machine b.cores := b.reset (b.memory files).contents

end Board
end X86.Boot
