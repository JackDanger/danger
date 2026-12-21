-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Linux.Execve.Call
import X86Run.Run.Engine.Setup
import X86Run.Run.Words

/-! Finding the file to load for a path. -/
namespace X86.User.Runner
open Linux

def fileOf (data : ByteArray) : File := ⟨data.size, fun i => data[i]!.toBitVec⟩

/-- The interpreter of a script, with its argument if any. Its name ends within 256 bytes. -/
def shebang (f : File) : Option (List (List Byte)) :=
  let blank := fun b => b == 32 || b == 9
  let trim := fun (text : List Byte) => ((text.dropWhile blank).reverse.dropWhile blank).reverse
  let line := trim ((f.bytes 2 254).takeWhile fun b => b != 10 && b != 0)
  let words := [line.takeWhile (!blank ·), trim (line.dropWhile (!blank ·))]
  let whole := ((f.bytes 2 254).dropWhile blank).any ([0, 9, 10, 32].contains ·)
  if f.uint 0 2 == 0x2123 && whole then some (words.filter (!·.isEmpty)) else none

def isProgram (data : ByteArray) : Bool :=
  let f := fileOf data
  Elf.isElf f && (Elf.Kind.parse f).isSome && (Elf.programHeaders f).isSome

def ENOEXEC := 8
def ELOOP := 40
def ELIBBAD := 80

/-- The file, its dynamic linker or nothing, and the arguments. -/
def resolveExecutable (line : Outside.Line) (path : List Byte) (args : List (List Byte)) :
    (depth : Nat := 6) → ExceptT U64 BaseIO (ByteArray × ByteArray × List (List Byte))
  | 0 => throw (negErrno ELOOP)
  | depth + 1 => do
    let data ← Outside.readExecutable line path
    if let some (next :: more) := shebang (fileOf data) then
      return ← resolveExecutable line next (next :: more ++ path :: args.tail) depth
    unless isProgram data do throw (negErrno ENOEXEC)
    let linker ← ((Elf.parse (fileOf data)).bind (·.interpreter)).mapM
      (Outside.readExecutable line ·)
    unless linker.all isProgram do throw (negErrno ELIBBAD)
    Outside.selectExecutable line path
    return (data, linker.getD .empty, args.headD [] :: args.tail)

def unpackStrings (data : List Byte) : List (List Byte) := (data.splitOn 0).dropLast

/-- The path to open. An empty one names no file without `AT_EMPTY_PATH`. -/
def pathToOpen (path : List Byte) (more : List U64) : List Byte :=
  if path.isEmpty && !more.tail.any (has · (.ofNat 64 AT_EMPTY_PATH)) then path
  else execPath path more

/-- Answers a request for `execve`. Strings and pointers may fill a quarter of the stack limit,
from 128 KiB up to 6 MiB, and a string is shorter than 128 KiB. Descriptors that a call may still be
`closing` are not kept. -/
def answerExecve (line : Outside.Line) (auxv path : List Byte) (args env : List (List Byte))
    (stack : Nat) (closing : Nat → Bool) (forced : Option U64) : BaseIO Outside.Pending := do
  let long := (args ++ env).any (MAX_ARG_STRLEN ≤ ·.length)
  let checked := do
    forced.forM throw
    let found ← resolveExecutable line path args
    let most := max (Stack.cStrings found.2.2).length (Stack.cStrings args).length
    let size := most + (Stack.cStrings (path :: env)).length + 8 * (args.tail ++ env).length + 8
    if long || max ARG_MAX (min (stack / 4) (6 <<< 20)) < size then throw (negErrno E2BIG)
    pure (found, ← Outside.descriptors line)
  match ← checked.run with
  | .error e => return ⟨line, .execve, [], e, [], none, fun _ => true⟩
  | .ok ((file, linker, args), kept) =>
    let fixed := Bits.ofBool 64 (← Outside.fixedLayout line)
    let kept :=
      ((numbersIn (bytesOf kept)).filter (!closing ·)).flatMap (Bits.ofNat 32 · |>.toBytes)
    let parts := bytesOf file :: bytesOf linker :: auxv :: kept :: args
    return ⟨line, .execve, [], fixed, parts, none, fun _ => true⟩

end X86.User.Runner
