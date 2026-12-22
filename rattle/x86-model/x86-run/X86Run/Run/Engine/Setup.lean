-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Linux.Monad
import X86User.Exec.Interp

/-! What is fixed during a run, and how numbers are drawn from a seed. -/
namespace X86.User
open Linux

/-- The call that makes the request. -/
def Linux.Request.call : Request → Sysno
  | .syscall call .. => call
  | .execve .. => .execve
  | .openMapping .. | .openSegment .. | .readMapping .. => .mmap
  | .releaseMappings _ => .munmap
  | .syncAtExit | .abandon => .exit_group
  | .timeout .. => .futex
  | .threadId => .clone
  | .changed q _ => q.call

def Linux.Request.cut : Request → Bool
  | .syscall _ _ cut | .execve _ _ _ _ cut => cut
  | _ => false

/-- Four bytes each. -/
def numbersIn (bytes : List Byte) (found : List Nat := []) : List Nat :=
  match bytes with
  | a :: b :: c :: d :: rest => numbersIn rest ((Bits.ofBytes 32 [a, b, c, d]).toNat :: found)
  | _ => found.reverse

/-- The host replies as for a system call. This is its reply as an answer to `q`, if it fits. For
`execve` the result is `fixedLayout`. A mapping may fail late, unless with EBADF or EPERM. -/
def Linux.SyscallReply.answer (a : SyscallReply) (q : Request) : Option q.Reply :=
  let orError {α} (y : Option α) : Option (OrError α) :=
    if isErrno a.result then some (.error (-a.result).toNat) else y.map .ok
  match q, a.outputs with
  | .syscall .., _ => a
  | .execve .., file :: linker :: bytes :: kept :: args =>
    let auxv := (List.range (bytes.length / 16)).map fun k =>
      (u64At bytes (16 * k), u64At bytes (16 * k + 8))
    orError (some ⟨file, linker, auxv, args, false, a.result == 1, numbersIn kept⟩)
  | .execve .., _ => orError none
  | .openMapping .., [] =>
    let late := isErrno a.result && ![EBADF, EPERM].contains (-a.result).toNat
    (orError (some a.result)).map (·, late)
  | .threadId, [] => orError (some a.result)
  | .openSegment .., [size] => orError (some (a.result, u64At size 0))
  | .readMapping .., [bytes] => guardThen (a.result.toNat == bytes.length) bytes
  | .releaseMappings _, _ | .syncAtExit, _ | .abandon, _ | .timeout .., _ | .changed .., _ =>
    some ()
  | _, _ => none

namespace Runner

structure Setup (κ : Type) where
  host : UserConfig
  valid : host.Valid .manual
  kernel : Kernel interface κ
  system : (hasTiles : Option Bool) → SystemRegs
  userMode : ∀ x, ThreadMode host x (system x)
  /-- The answer to a choice of the kernel, given the steps taken so far. -/
  pick : κ → (time : Nat) → (seed : UInt64) → (c : KernelChoice) → c.Ans
  /-- The choices of the processor to take where the manuals allow both. -/
  wish : Choice → Bool
  /-- The state without the signals that are left to other threads. -/
  ownSignals : (thread : Nat) → κ → κ
  /-- A thread or process has this ID. -/
  inUse : κ → U64 → Bool
  /-- The host serves this many threads at a time. -/
  maxThreads : Nat
  /-- Run whole instructions and write stores at once, where possible. This field and those
  below let a caller of `runCommand` explore other runs. -/
  fast : Bool := true
  /-- A step to take in place of the usual one of the interpreter. -/
  divert : Option (∀ s : UserMachine interface κ, (thread : Nat) → (seed : UInt64) →
    Option { a : UserMachineAction host.lastCore interface κ // a.Valid host kernel s }) := none
  /-- A further reason to stop the run before the next step of the thread. -/
  objects : Option (UserMachine interface κ → (thread : Nat) → Option String) := none
  /-- The thread, in this state, ends its turn early. -/
  lingers : κ → (thread : Nat) → Thread interface κ → (seed : UInt64) → Bool := fun _ _ _ _ => false
  /-- An error to give without asking the host. -/
  fail : Request → (time : Nat) → (seed : UInt64) → Option U64 := fun _ _ _ => none

def Setup.takes {κ : Type} (setup : Setup κ) (d : Choice) : Bool :=
  (setup.host.cfg.profile d).pick (setup.wish d)

def emptyOracle : KernelOracle interface := ⟨fun _ => none, 0, fun _ => none, none, []⟩

def splitmix64 (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
  x ^^^ (x >>> 31)

def nextSeed (seed : UInt64) : UInt64 := seed + 0x9E3779B97F4A7C15

def randomNat (seed : UInt64) : (words : Nat) → Nat
  | 0 => 0
  | words + 1 => randomNat seed words <<< 64 + (splitmix64 (seed + words.toUInt64)).toNat

def uniform (bound : Nat) (seed : UInt64) : Nat :=
  (if bound < 2 ^ 30 then (splitmix64 seed >>> 2).toNat else randomNat seed (bound.log2 / 64 + 1))
    % (bound + 1)

theorem uniform_le (bound seed) : uniform bound seed ≤ bound :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

end Runner
end X86.User
