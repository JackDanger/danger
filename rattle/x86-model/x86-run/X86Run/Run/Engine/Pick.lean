-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Linux.Kernel
import X86Run.Run.Engine.Setup

/-! Answers to the choices of the kernel. -/
namespace X86.User.Runner
open Linux

/-- The same kernel, quicker when the process of the thread is current already. -/
def quickKernel (A : Allocator) (scope : Scope) : Kernel interface State :=
  { kernel A scope with
    viewOf i x := if x.alone || x.threads.contains i then x else switchTo i x }

theorem quickKernel_eq (A scope) : quickKernel A scope = kernel A scope := by
  have (i) (x : State) (quick : (x.alone || x.threads.contains i) = true) : switchTo i x = x := by
    cases own : x.threads.contains i <;>
      simp_all [switchTo, onProcessOf, onProcess, State.focus, State.spaces, State.alone]
  simp only [quickKernel, kernel]
  congr
  funext i x
  split
  next quick => exact (this i x quick).symm
  next => rfl

/-- The thread that Linux wakes for a signal: the one it names, if that one can take it. -/
def recipient (x : State) (g : SigInfo) : Option KernelTask :=
  let able :=
    x.tasks.filter fun t => isFor t.tid g && sigismember (~~~t.blocked ||| t.sigwaitSet) g.signo
  (able.find? (·.tid == g.target)).or able.getLast?

def ownSignals (i : Nat) (x : State) : State :=
  if x.pending.isEmpty then x
  else { x with pending := x.pending.filter fun g => (recipient x g).any (·.thread == i) }

/-- The state as the first process sees it, until it ends. -/
def rootOf (x : State) : Option State := x.focus x.spaces (·.isRoot)

/-- The first of the last `count` free pages in a row below `stop`, within `left` tries. -/
def highestFit (pages : Linux.PageMap) (count stop : Nat) : (left : Nat) → Option Nat
  | 0 => none
  | left + 1 =>
    match lastFit (fun k => (pages.get (stop - k)).isSome) count with
    | 0 => stop - count
    | skip => highestFit pages count (stop - skip) left

/-- If searches go down, the highest room with 64 pages to spare replaces `place`, unless that is
the hint, is fixed or must be low. -/
def searchDown (x : State) (limit : Option Nat) (hint : PageRange) (place : Nat) : Option Nat :=
  if x.stack.mmapBase == 0 || place == hint.first || limit.all (· < x.stack.legacyBase) then place
  else (highestFit x.pages (hint.count + 64) x.stack.mmapBase (2 ^ 24)).map (· + 64)

/-- A signal is about to kill the process. -/
def fatalSignalPending (x : State) : Bool :=
  x.pending.any fun g =>
    x.disposition g.signo == .kill && (recipient x g).any (!sigismember ·.blocked g.signo)

/-- The first of `count` free pages in a row from `page` on, within `left` tries. -/
def firstFit (pages : Linux.PageMap) (count page : Nat) : (left : Nat) → Option Nat
  | 0 => none
  | left + 1 =>
    match lastFit (fun k => (pages.get (page + k - 1)).isSome) count with
    | 0 => page
    | skip => firstFit pages count (page + skip) left

/-- The first page that is used for mappings. -/
def lowest (x : State) : Nat := x.stack.legacyBase

def free (x : State) (hint : PageRange) : Bool :=
  x.boot.lowestPage ≤ hint.first && x.allPages hint Option.isNone
    && hint.disjoint (.span (x.stack.low - x.boot.guard) x.stack.low)

/-- The largest mapping, 16 GiB. More would be slow. -/
def maxMappingPages : Nat := 2 ^ 22

/-- At a free hint, in the second GiB under a low `limit`, or else up to 16 pages into the first
room with 64 to spare, for up to `maxMappingPages`. With no `limit` the place is fixed. -/
def placeMapping (x : State) (unused : Nat) (limit : Option Nat) (hint : PageRange) :
    Option Nat :=
  if limit.isNone then unused
  else if maxMappingPages < hint.count then none
  else if free x hint && limit.all (hint.first + hint.count ≤ ·) then hint.first
  else if limit.any (· < lowest x) then
    (firstFit x.pages hint.count gibPages gibPages).filter (· + hint.count ≤ 2 * gibPages)
  else (firstFit x.pages (hint.count + 64) (lowest x) (2 ^ 24)).map (· + 1 + unused % 16)

def pick (user : U64) (x : State) (time : Nat) (seed : UInt64) (c : KernelChoice) : c.Ans :=
  let unused := lowest x + x.nextFrame % 2 ^ 35 + time % 2 ^ 31
  match c with
  | .chance (.immediate g) => fatalSignalPending (postSignal g false x)
  | .chance other => other == .orphaned
  | .errno usual _ => usual
  | .anyErrno => EAGAIN
  | .verdict hint count limit =>
    ((placeMapping x unused limit ⟨hint, count⟩).bind (searchDown x limit ⟨hint, count⟩)).elim
      (.refuse ENOMEM) .allow
  | .upTo _ => 0
  | .cpu last | .index last => randomNat (seed + 6) 1 % (last + 1)
  | .uid => user.zext 32
  | .retries => unused
  | .growth lowest => [lowest]
  | .faultCode la => .ofBool 64 ((x.space.lookup .read la.toNat).isSome || taskSize ≤ la.toNat)
  | .bits width => Bits.ofNat width (if 64 ≤ width then unused else 0)
  | .bytes size => .replicate size 0

/-- `mprotect` stops with EACCES where it would make a `sealed` mapping writable, or with ENOMEM
at a hole before that. -/
def overrule (sealed : List Nat) (x : State) (last : Thread interface κ) (c : KernelChoice) :
    Option c.Ans := do
  let .running r _ (.ret entered) := last | none
  if entered.inUserMode then none
  unless callNumber r.user == Sysno.mprotect.number && has (r.gpr.get .rdx) PROT_WRITE do none
  let p := PageRange.of (r.gpr.get .rdi) (r.gpr.get .rsi)
  let closed := x.files.filter fun v => !p.disjoint v.pages && sealed.contains v.number
  if closed.isEmpty then none
  let pages := List.range' p.first p.count
  let stop ← pages.findIdx? fun page => x.surelyUnmapped page || closed.any (x.stillMaps · page)
  match (dependent := true) c with
  | .verdict .. => return .refuse (if x.surelyUnmapped (p.first + stop) then ENOMEM else EACCES)
  | .upTo most => guardThen (most + 1 == p.count) stop
  | _ => none

end X86.User.Runner
