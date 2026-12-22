-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Zip.Native.Gzip
open Zip.Native

@[noinline] def code (task : String) (level : UInt8) (input : ByteArray) (size : Nat) : IO ByteArray :=
  match task with
  | "compress-zlib" => pure (ZlibEncode.compress input level)
  | "decompress-zlib" => IO.ofExcept (ZlibDecode.decompress input)
  | "compress-raw" => pure (Deflate.deflateRaw input level)
  | _ => IO.ofExcept (Inflate.inflateSized input (sizeHint := size) (exact := true))

def pairs : List String → List (Nat × String)
  | size :: path :: rest => (size.toNat!, path) :: pairs rest
  | _ => []

def main (arguments : List String) : IO Unit := do
  let task :: level :: files := arguments | throw (.userError "too few arguments")
  let level := level.toNat!.toUInt8

  -- time-batch.js puts files to warm up on first, and repeats the whole process.
  for (size, path) in pairs files do
    let input ← IO.FS.readBinFile path
    let start ← IO.monoNanosNow
    let output ← code task level input size
    let time := (← IO.monoNanosNow) - start
    (← IO.getStdout).write output
    -- The last field keeps the input alive, so that freeing it isn't timed.
    IO.eprintln s!"{time} {output.size} {input.size}"
