-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Run.Host.Outside

/-! Messages, and the words that pass to and from the host. -/
namespace X86.User.Runner
open Linux

def say (message : String) : BaseIO Unit := discard (IO.eprintln s!"x86-run: {message}").toBaseIO

def die (message : String) : IO α := do
  say message
  Outside.finish 125 0
  IO.Process.exit 125

def bytesOf (text : ByteArray) : List Byte := text.toList.map (·.toBitVec)

def packWords (words : List Nat) : ByteArray :=
  ⟨(words.flatMap (Bits.ofNat 64 · |>.toBytes.map .ofBitVec)).toArray⟩

def unpackWord (data : ByteArray) (offset : Nat) : Nat :=
  (u64At (bytesOf (data.extract offset (offset + 8))) 0).toNat

/-- Parts, each of which follows its size. -/
partial def unbundle (data : ByteArray) (offset := 0) (parts : List ByteArray := []) :
    List ByteArray :=
  let stop := offset + 8 + unpackWord data offset
  if data.size < stop then parts.reverse
  else unbundle data stop (data.extract (offset + 8) stop :: parts)

end X86.User.Runner
