-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Portable
public import X86Demo.Output
public import X86User.Correct

/-! A compiler from expressions to Linux programs that compute and print their values. -/

@[expose] public section
namespace X86.Demo
open User Linux

/-! ## The language -/

inductive UnOp | neg | not
inductive BinOp | add | sub | mul | and | or | xor

inductive Expr
  | const (n : Int64)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (left right : Expr)

def UnOp.eval : UnOp → Int64 → Int64
  | neg => (-·)
  | not => (~~~·)

def BinOp.eval : BinOp → Int64 → Int64 → Int64
  | add => (· + ·)
  | sub => (· - ·)
  | mul => (· * ·)
  | and => (· &&& ·)
  | or => (· ||| ·)
  | xor => (· ^^^ ·)

def Expr.eval : Expr → Int64
  | const n => n
  | un op e => op.eval e.eval
  | bin op left right => op.eval left.eval right.eval

/-! ## Instructions -/

abbrev Code := List Instr

/-- Bytes that every 64-bit processor decodes alike. All that the compiler emits has them. -/
def assemble (code : Code) : List Byte :=
  code.flatMap fun i => (encodePortably (Encode.baseline .long64 []) i).getD []

def codeSize (code : Code) : U64 := .ofNat 64 (assemble code).length

def alu (op : Insn.AluOp) (dst src : Gpr) : Instr :=
  .arithmetic (.alu op .b64 (.inPlace (.reg (.low dst) (.reg (.low src)))) .set)

def UnOp.instr (r : Gpr) : UnOp → Instr
  | neg => .arithmetic (.unary .neg .b64 (.inPlace (.reg (.low r))) .set)
  | not => .arithmetic (.not .b64 (.inPlace (.reg (.low r))))

def BinOp.instr (dst src : Gpr) : BinOp → Instr
  | add => alu .add dst src
  | sub => alu .sub dst src
  | mul => .arithmetic (.imul .b64 (.inPlace dst) (.reg (.low src)) .set)
  | and => alu .and dst src
  | or => alu .or dst src
  | xor => alu .xor dst src

def mov (dst src : Gpr) : Instr := .move (.mov .b64 (.reg (.low dst) (.reg (.low src))))
def movImm (dst : Gpr) (n : U64) : Instr := .move (.mov .b64 (.reg (.low dst) (.imm n)))
def div (src : Gpr) : Instr := .arithmetic (.div .unsigned .b64 (.reg (.low src)) .set)
def test (r : Gpr) : Instr := .arithmetic (.test .b64 (.reg (.low r)) (.reg (.low r)))
def push (r : Gpr) : Instr := .stack (.push .b64 (.reg (.low r)))
def pop (r : Gpr) : Instr := .stack (.pop .b64 (.reg (.low r)))
def jumpIf (cond : Insn.Cond) (offset : U64) : Instr := .branch (.jcc cond .b64 offset)
def syscall : Instr := .far .syscall

def ifNegative (r : Gpr) (body : Code) : Code :=
  [test r, jumpIf .nonNegative (codeSize body)] ++ body

/-- For short bodies, where the jump back takes two bytes. -/
def repeatUntilZero (r : Gpr) (body : Code) : Code :=
  let loop := body ++ [test r]
  loop ++ [jumpIf .notEqual (-(codeSize loop + 2))]

/-! ## The compiler -/

open Gpr

/-- Leaves the value in `rax`. -/
def Expr.code : Expr → Code
  | const n => [movImm rax n.toBitVec]
  | un op e => e.code ++ [op.instr rax]
  | bin op left right => right.code ++ [push rax] ++ left.code ++ [pop rcx, op.instr rax rcx]

def movChar (dst : Gpr) (c : Char) : Instr := movImm dst (.ofNat 64 c.toNat)
def pushChar (c : Char) : Code := [movChar rdx c, push rdx]

/-- Divides `rax` by ten and pushes the digit that is left over. -/
def pushDigit : Code :=
  [movImm rdx 0, movImm rcx 10, div rcx, movChar rcx '0', alu .add rdx rcx, push rdx]

/-- Pushes the characters of the signed number in `rax`, last first. -/
def pushNumber : Code :=
  [mov rbx rax] ++ ifNegative rbx [UnOp.neg.instr rax] ++
  repeatUntilZero rax pushDigit ++ ifNegative rbx (pushChar '-')

/-- The file has its own stack. It ends where Linux starts to place movable programs that have
a dynamic linker. -/
abbrev stackTop : Nat := ELF_ET_DYN_BASE

def movSysno (call : Sysno) : Instr := movImm rax (.ofNat 64 call.number)

/-- `exit_group(status)` -/
def exit (status : U64) : Code := [movSysno .exit_group, movImm rdi status, syscall]

/-- `write(1, rsp, 1)` -/
def printTop : Code := [movSysno .write, movImm rdi 1, mov rsi rsp, movImm rdx 1, syscall]

/-- Prints and pops characters until the stack is empty. Exits with 1 if a write returns less
than its count, which is still in `rdx`. -/
def printStack : Code :=
  repeatUntilZero rax (printTop ++ [alu .sub rax rdx] ++ ifNegative rax (exit 1) ++
    [pop rcx, movImm rax (.ofNat 64 stackTop), alu .sub rax rsp])

def print : Code := pushChar '\n' ++ pushNumber ++ printStack

def program (e : Expr) : Code := [movImm rsp (.ofNat 64 stackTop)] ++ e.code ++ print ++ exit 0

/-! ## The file -/

abbrev base : Nat := 0x400000
abbrev headerSize : Nat := 64 + 2 * 56

def ascii (s : String) : List Byte := s.toList.map fun c => .ofNat 8 c.toNat

/-- Little-endian numbers, each `width` bytes long. -/
def fields (width : Nat) (values : List Nat) : List Byte :=
  values.flatMap fun v => (Bits.ofNat (8 * width) v).toBytes

def segment (flags address fileSize memSize : Nat) : List Byte :=
  fields 4 [PT_LOAD, flags] ++ fields 8 [0, address, address, fileSize, memSize, pageBytes]

/-- Whole pages, with room for one push for each byte of the file. -/
def stackSize (fileSize : Nat) : Nat := (8 * fileSize / pageBytes + 1) * pageBytes

/-- The file ends below its stack. -/
abbrev fits (fileSize : Nat) : Prop := base + fileSize + stackSize fileSize ≤ stackTop

def header (size : Nat) : List Byte :=
  0x7F :: ascii "ELF" ++ [2, 1, 1] ++ .replicate 9 0 ++  -- 64-bit, little-endian, version 1
  fields 2 [ET_EXEC, EM_X86_64] ++ fields 4 [1] ++
  fields 8 [base + headerSize, 64, 0] ++ fields 4 [0] ++  -- entry, where the segments are listed
  fields 2 [64, 56, 2, 0, 0, 0] ++  -- sizes of headers, two segments
  segment 0b101 base size size ++  -- the whole file: read and execute
  segment 0b110 (stackTop - stackSize size) 0 (stackSize size)  -- the stack: read and write

def elf (code : List Byte) : List Byte := header (headerSize + code.length) ++ code

def executable (e : Expr) : List Byte := elf (assemble (program e))

def compile (e : Expr) : File := .ofList (executable e)

/-! ## The theorem -/

/-- What the theorem assumes about Linux, how the program is started and the world around it. -/
structure Ready (h : Host) (launch : Launch) (world : World interface Unit) : Prop where
  settingsValid : h.settings.valid
  launchValid : launch.valid
  mayWrite : launch.seccomp.Passes .write
  mayExit : launch.seccomp.Passes .exit_group
  outputOpen : 1 ∈ launch.descriptors
  /-- Writes to standard output never fail, and the world does nothing else, such as send a
  signal. -/
  writesSucceed : world = .reliableOutput 1#64

/-- Every fair run of `file` prints `text`, does nothing else and exits with zero. -/
def PrintsWhenRun (file : File) (text : String) : Prop :=
  ∀ h launch world, Ready h launch world →
    Correct x86Isa h .any .alone world file launch fun _ => Prints (ascii text)

def CompilerCorrect : Prop :=
  ∀ e, fits (compile e).size → PrintsWhenRun (compile e) s!"{e.eval}\n"

end X86.Demo
