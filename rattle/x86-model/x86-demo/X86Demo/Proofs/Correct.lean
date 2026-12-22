-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.Proofs.Logic
public import X86Demo.ProofInfra.Proofs.Start
public import X86User.Proofs.Load

/-! The compiler is correct. -/

@[expose] public section
namespace X86.Demo
open User Linux WpEnv
variable {X : Setting} {rest : Code} {g : Table Gpr U64} {stack : List U64}
  {out : Traces}

/-! ## The code -/

theorem Ends.expr {e : Expr} (rsp : g.get .rsp = pointer stack)
    (room : stack.length + (assemble e.code).length ≤ X.file.length)
    (k : ∀ g, g.get .rsp = pointer stack → g.get .rax = e.eval.toBitVec → Ends X rest g stack out) :
    Ends X (e.code ++ rest) g stack out := by
  induction e generalizing rest g stack with
  | const n => exact .movImm (k _ rsp rfl)
  | un op e ih =>
    simp only [Expr.code, List.append_assoc, assemble_append, List.length_append] at room ⊢
    exact ih rsp (by omega) fun g rsp rax => .unary (k _ rsp (by erw [rax]; rfl))
  | bin op left right ihLeft ihRight =>
    simp only [Expr.code, List.append_assoc, assemble_append, List.length_append] at room ⊢
    have : (assemble [Demo.push .rax]).length = 1 := by decide +kernel
    exact ihRight rsp (by omega) fun g rsp second => .push second rsp (by omega) <|
      ihLeft rfl (by simp; omega) fun g rsp first => .pop rsp <| .binary <|
        k _ rfl (by erw [first]; rfl)

def word (c : Char) : U64 := .ofNat 64 c.toNat

theorem Ends.pushChar {c} (rsp : g.get .rsp = pointer stack) (room : stack.length < X.file.length)
    (k : Ends X rest ((g.set .rdx (word c)).set .rsp (pointer (word c :: stack))) (word c :: stack)
      out) : Ends X (pushChar c ++ rest) g stack out :=
  .movImm (.push rfl rsp room k)

theorem word_digit {d} (digit : d < 10) : Bits.ofNat 64 d + word '0' = word d.digitChar := by
  rw [word, word, Nat.toNat_digitChar_of_lt_ten digit, Nat.add_comm]
  exact (BitVec.ofNat_add ..).symm

theorem Ends.digits {n sign} (small : n < 2 ^ 64) (rax : g.get .rax = .ofNat 64 n)
    (rbx : g.get .rbx = sign) (rsp : g.get .rsp = pointer stack)
    (room : stack.length + (Nat.toDigits 10 n).length ≤ X.file.length)
    (k : ∀ g, g.get .rbx = sign → g.get .rsp = pointer ((Nat.toDigits 10 n).map word ++ stack) →
      Ends X rest g ((Nat.toDigits 10 n).map word ++ stack) out) :
    Ends X (Demo.repeatUntilZero .rax pushDigit ++ rest) g stack out := by
  induction n using Nat.strongRecOn generalizing g stack with | ind n ih => ?_
  rw [Nat.toDigits_eq_if (by omega)] at room k
  refine .repeatUntilZero (by decide +kernel) fun tail again => ?_
  refine .movImm <| .movImm <| .divTen small rax rfl rfl <| .movImm <| .alu <|
    .push (word_digit (d := n % 10) (by omega)) rsp ?_ ?_
  · split at room <;> simp at room <;> omega
  have zero : Bits.ofNat 64 (n / 10) = 0#64 ↔ n < 10 := by simp [← BitVec.toNat_inj]; omega
  refine again _ _ _ (fun more => ?_) fun done => ?_
  · rw [if_neg (mt zero.2 more)] at room k
    have := mt zero.2 more
    exact ih (n / 10) (by omega) (by omega) rfl rbx rfl
      (by simp at room ⊢; omega) (by simpa using k)
  · rw [if_pos (zero.1 done)] at k
    rw [Nat.mod_eq_of_lt (zero.1 done)]
    exact k _ rbx rfl

theorem abs_eq {n : Int64} : n.toBitVec.abs = .ofNat 64 n.toInt.natAbs := by
  simp [← BitVec.toNat_inj, BitVec.toNat_abs, BitVec.msb_eq_decide, ← Int64.toInt_toBitVec,
    BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

theorem toList_toString {n : Int64} : (toString n).toList =
    (if n.toBitVec.msb then ['-'] else []) ++ Nat.toDigits 10 n.toInt.natAbs := by
  rw [show toString n = n.toInt.repr from rfl, Int.repr_eq_if, BitVec.msb_eq_toInt,
    Int64.toInt_toBitVec]
  split
  · simp [show n.toInt.toNat = n.toInt.natAbs by omega, *]
  · simp [show (-n.toInt).toNat = n.toInt.natAbs by omega, show n.toInt < 0 by omega]

theorem Ends.pushNumber {n : Int64} (rax : g.get .rax = n.toBitVec)
    (rsp : g.get .rsp = pointer stack) (room : stack.length + 20 < X.file.length)
    (k : ∀ g, g.get .rsp = pointer ((toString n).toList.map word ++ stack) →
      Ends X rest g ((toString n).toList.map word ++ stack) out) :
    Ends X (pushNumber ++ rest) g stack out := by
  have range := And.intro n.le_toInt n.toInt_lt
  have short := (Nat.length_toDigits_le_iff (b := 10) (n := n.toInt.natAbs) (k := 20) (by omega)
    (by omega)).2 (by omega)
  simp only [Demo.pushNumber, List.append_assoc]
  suffices positive : ∀ g : Table Gpr U64, g.get .rax = n.toBitVec.abs → g.get .rbx = n.toBitVec →
      g.get .rsp = pointer stack → Ends X _ g stack out from
    .mov <| .ifNegative
      (fun yes => .unary (positive _ (rax ▸ (if_pos yes).symm) rax rsp))
      fun no => positive _ (rax ▸ (if_neg (ne_true_of_eq_false no)).symm) rax rsp
  refine fun g rax rbx rsp => .digits (n := n.toInt.natAbs) (by omega)
    (rax.trans abs_eq) rbx rsp (by omega) fun g rbx rsp =>
      .ifNegative (fun yes => .pushChar rsp (by simp; omega) ?_) fun no => ?_
  · erw [toList_toString, if_pos (rbx ▸ yes :)] at k
    exact k _ rfl
  · erw [toList_toString, if_neg (ne_true_of_eq_false (rbx ▸ no :))] at k
    exact k _ rsp

theorem Ends.printStack {text : List Char} {bytes} (some : text ≠ [])
    (rsp : g.get .rsp = pointer (text.map word))
    (due : (bytes ++ text.map fun c => (word c).zext 8) = X.text)
    (k : ∀ g, Ends X rest g [] (Wrote X.text)) :
    Ends X (printStack ++ rest) g (text.map word) (Wrote bytes) := by
  induction text generalizing g bytes with | nil => contradiction | cons c text ih => ?_
  refine fun here _ _ m => repeatUntilZero (by decide +kernel) (fun tail again => ?_) here _ _ m
  have room := And.intro m.room X.small
  have empty : pointer [] - pointer (text.map word) = 0#64 ↔ text = [] := by
    rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add, ← BitVec.toNat_inj, ← List.length_eq_zero_iff]
    simp only [toNat_pointer, stackTop, ELF_ET_DYN_BASE,
      List.length_map, List.length_nil] at room ⊢
    omega
  simp only [List.append_assoc]
  refine .movImm <| .movImm <| .mov <| .movImm <| .write rfl rfl rsp rfl
    fun g kept fine => .alu <| .ifNegative (fun failed => nomatch fine.symm.trans failed) fun _ =>
      .pop (kept.trans rsp) <| .movImm <| .alu <| again _ _ _ (fun more => ?_) fun done => ?_
  · exact ih (mt empty.2 more) rfl ((List.append_assoc ..).trans due)
  · cases empty.1 done
    exact (due ▸ k _ :)

theorem Ends.program {e : Expr} (text : X.text = ascii s!"{e.eval}\n")
    (room : headerSize + (assemble (program e)).length ≤ X.file.length) :
    Ends X (program e) g [] (Wrote []) := by
  simp only [Demo.program, print, List.append_assoc, assemble_append, List.length_append,
    headerSize] at room ⊢
  refine .movImm <| .expr rfl (by simp; omega) fun g rsp rax => .pushChar rsp (by simp; omega) <|
    .pushNumber rax rfl (by simp; omega) fun g rsp => ?_
  rw [← List.map_singleton, ← List.map_append] at rsp ⊢
  exact .printStack (by simp) rsp (by simp [text, toString, ascii, word, Bits.zext]) fun g =>
    .exit (rest := []) fun _ wrote => ⟨wrote.1, wrote.2, rfl⟩

theorem encodes_movImm (n : U64) : encodes (movImm .rax n) = true :=
  Option.isSome_iff_exists.2
    (Encode.best_some (List.mem_filter.2 ⟨.head _, rfl⟩) (by kernel_rfl))

theorem encodes_program {e : Expr} : (program e).all encodes = true := by
  have code : e.code.all encodes = true := by
    induction e with
    | const n => simp [Expr.code, encodes_movImm]
    | un op | bin op =>
      simp only [Expr.code, List.all_append, *]
      cases op <;> decide +kernel
  simp only [program, List.all_append, code]
  decide +kernel

/-! ## The file -/

def stackSegment (size : Nat) : Elf.Segment :=
  ⟨stackTop - stackSize size, stackSize size, 0, 0, true, true, false⟩

def image (f : File) : Elf :=
  ⟨.exec, base + headerSize, [codeSegment f, stackSegment f.size], [], [4096, 4096], base + 64, 2,
    false, none⟩

theorem get_ofList (bytes : List Byte) (i) : (File.ofList bytes).get i = bytes.getD i 0#8 := by
  simp only [File.get, File.ofList, ltb_iff]
  split <;> simp_all

theorem parse_image {size code} {f : File} (is : f = .ofList (header size ++ code))
    (whole : size = f.size) (small : fits size) : Elf.parse f = some (image f) := by
  unfold fits base stackTop ELF_ET_DYN_BASE at small
  have top : ELF_ET_DYN_BASE = 0x555555554000 := rfl
  have big : size = 176 + code.length := whole.trans (is ▸ List.length_append)
  have stack : stackSize size = (8 * size / 4096 + 1) * 4096 := rfl
  have words : [24, 32, 72, 80, 96, 104, 112, 128, 136, 152, 160, 168].map (f.bytes · 8) =
      [base + headerSize, 64, 0, base, size, size, 4096, 0, stackTop - stackSize size, 0,
        stackSize size, 4096].map fun v => (Bits.ofNat 64 v).toBytes := by
    simp only [is, File.bytes, funext (get_ofList _)]
    kernel_rfl
  have others : ([f.uint 0 6, f.uint 16 2, f.uint 18 2, f.uint 54 2, f.uint 56 2, f.uint 64 4,
      f.uint 120 4], f.get 68, f.get 124) = ([0x0102464C457F, 2, 62, 56, 2, 1, 1], 5#8, 6#8) := by
    simp only [is, File.uint, File.bytes, funext (get_ofList _)]
    kernel_rfl
  simp only [File.uint, List.map_cons, List.cons.injEq, Prod.mk.injEq] at words others
  have headers : Elf.programHeaders f =
      some [⟨1, 4096, codeSegment f⟩, ⟨1, 4096, stackSegment f.size⟩] := by
    simp [Elf.programHeaders, Elf.phoff, Elf.ProgramHeader.parse, File.uint, List.range_succ,
      words, others, ofBytes_toBytes, codeSegment, stackSegment, ← whole, Bits.bit,
      Elf.phentsize, base, stackTop]
    omega
  have ordered : Elf.ordered Elf.Kind.exec.lowest [codeSegment f, stackSegment f.size] = true := by
    simp only [Elf.ordered, Elf.Segment.pageStart, Elf.Segment.pageEnd, Elf.Kind.lowest, leb_iff,
      and_true, codeSegment, stackSegment, stackTop, pageBytes, Bool.and_eq_true, ← whole]
    omega
  have plain : Elf.mappings [codeSegment f, stackSegment f.size] =
      [codeSegment f, stackSegment f.size] := by
    have apart := (Elf.ordered_cons.1 (Elf.ordered_cons.1 ordered).2).1
    have gone : ((codeSegment f).above (stackSegment f.size).pageEnd).memSize = 0 := by
      simp only [Elf.Segment.above, Elf.Segment.pageEnd, codeSegment, stackSegment, leb_iff,
        stackTop, pageBytes, ← whole]
      rw [if_neg (by omega)]
      exact Nat.sub_eq_zero_of_le (by omega)
    have code : (codeSegment f).over [] = [codeSegment f] := by
      simp [Elf.Segment.over, Elf.Segment.parts, codeSegment, ← whole, show size ≠ 0 by omega]
    simp only [Elf.mappings, List.foldl, code]
    simp only [Elf.Segment.over, List.map, Elf.Segment.below, leb_iff, apart, List.filter_append]
    rw [List.filter_cons_of_neg (a := Elf.Segment.above ..) (by simp [gone])]
    simp [Elf.Segment.parts, codeSegment, stackSegment, ← whole, stack, show size ≠ 0 by omega]
  have filled : (stackSegment f.size).isEmpty = false := by
    simp [Elf.Segment.isEmpty, stackSegment, ← whole]
    omega
  have room : (image f).fitsWith 0 := by
    have : vdsoRoom + maxShift ≤ taskSize / 6 ∧ vdsoRoom + stackTop ≤ taskSize / 6 * 5 := by decide
    simp only [Elf.fitsWith, Bool.and_eq_true, leb_iff, beq_iff_eq]
    simp only [Elf.stop, image, reduceCtorEq, if_false, codeSegment, stackSegment,
      Elf.Segment.pageEnd, List.foldl, stackTop, pageBytes, ← whole] at this ⊢
    omega
  simp only [Elf.parse, Option.ite_none_right_eq_some, Option.bind_eq_some_iff,
    Option.filter_eq_some_iff, room, and_true]
  simp [Elf.isElf, Elf.Kind.parse, Elf.ofHeaders, Elf.phoff, File.uint, image,
    Elf.ProgramHeader.isLoad, Elf.ProgramHeader.isInterpreter, Elf.ProgramHeader.isStack,
    PT_INTERP, PT_GNU_STACK, ofBytes_toBytes, words, others, headers, ordered, plain, filled]
  simp [Elf.Segment.valid, Elf.Segment.inFile, Elf.Segment.addrOfOffset, Elf.firstSegmentOk,
    codeSegment, stackSegment, ← whole, show 64 < size by omega, pageBytes, base,
    headerSize, Elf.Segment.pageEnd, stackTop, ELF_ET_DYN_BASE]
  omega

theorem compilerCorrect : CompilerCorrect := by
  rintro e small h launch _ ⟨good, valid, writes, exits, output, rfl⟩
  unfold compile executable elf at small ⊢
  generalize is : header _ ++ assemble (program e) = file at small ⊢
  have size : file.length = headerSize + (assemble (program e)).length :=
    is ▸ List.length_append
  have parsed := parse_image (congrArg File.ofList is.symm) size.symm (size ▸ small)
  have ok : loadable (.ofList file) launch = true := by rw [loadable, parsed, valid]; rfl
  refine ⟨(startExists _ _ _ _ _ 1#64 () good ok (by decide) rfl).imp fun _ => And.left, ?_⟩
  rintro ⟨s, _, _⟩ ⟨⟨⟨⟨g, _, _⟩, _, pages, _⟩, l, rfl, wellFormed⟩, -, ⟨⟩⟩
  obtain rfl : File.ofList file = g := l.parsed.1.symm
  cases parsed.symm.trans l.parsed.2
  cases l.interpreter.static rfl
  cases l.placed.2 rfl
  have apart := wellFormed.spaceApart rfl
  simp only [fits, base, stackSize, stackTop, ELF_ET_DYN_BASE, pageBytes, File.ofList] at small
  refine Halts.total (X := ⟨h.config, .alone, _, file, by omega, _⟩) ?_
    pages.space.footprint_valid (ProcessImage.alone _ ()) ProcessImage.ready l.regs.plain
    (ProcessImage.plain ⟨writes, exits⟩ output)
  have entry : 0 + (base + headerSize) = base + file.length - (assemble (program e)).length :=
    by omega
  rw [intRegs, l.regs.rip.trans (congrArg _ entry)]
  refine Ends.program rfl (Nat.le_of_eq size.symm) ⟨⟨_, is⟩, encodes_program⟩ _ _
    ⟨apart, ?_, ⟨.replicate (8 * file.length) 0#8, by simp, fun kind use => ?_⟩, rfl, rfl⟩
  · refine l.holds (la := base) apart rfl (.head _) rfl rfl fun k b found => ?_
    have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 found
    exact ⟨covers_offset within, (code_byte within).trans (by simp [get_ofList, found])⟩
  · refine l.holds apart rfl (.tail _ (.head _)) rfl ?_ fun k b found => ?_
    · rcases use with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> rfl
    have ⟨within, value⟩ := List.getElem?_eq_some_iff.1 found
    simp only [List.flatMap_nil, List.append_nil, List.length_replicate,
      List.getElem_replicate] at within value
    refine ⟨?_, value⟩
    simp only [Elf.Segment.contains, Elf.Segment.pageStart, Elf.Segment.pageEnd, stackSegment,
      stackSize, stackTop, ELF_ET_DYN_BASE, pageBytes,
      Bool.and_eq_true, leb_iff, ltb_iff, File.ofList]
    omega

end X86.Demo
