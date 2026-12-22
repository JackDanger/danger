-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.SignalRecords
public import X86User.Linux.Mm.FileMap
public import X86User.Linux.Mm.Stack
public import X86User.Linux.Signal.Pending

/-! What acts of the world do. -/

@[expose] public section
namespace X86.User.Linux

/-- Bytes of a file, in the frames of their pages. -/
def inFrames (frames : (source : Nat) → List Nat) (bytes : Bytes) : Bytes :=
  bytes.flatMap fun y => (frames (y.1 / pageBytes)).map fun frame =>
    (frame * pageBytes + y.1 % pageBytes, y.2)

def actionReads : WorldAction → State → Bytes
  | .fileAccess file old _, x => inFrames (fun source => (x.pageCacheFrame file source).toList) old
  | _, _ => []

def State.view (x : State) (i : Nat) (asked : U64) (signo : Signo) : TaskView :=
  let queue := fun shared => blockable (asked &&& sigset ((x.pending.filter fun g =>
    isFor (x.task i).tid g && g.processDirected == shared).map (·.signo)))
  ⟨(x.task i).blocked, asked, queue false, queue true,
    ((x.nextSignal i (blockable (sigset [signo]))).filter (·.signo == signo)).map siginfoBytes⟩

/-- In a dying process only the mask counts. -/
def State.shows (x : State) (i : Nat) (signo : Signo) (found : TaskView) : Bool :=
  x.tasks.any (·.thread == i) && found.blocked == (x.task i).blocked
    && (x.dying || found == x.view i found.asked signo)

/-- Linux may have the page mapped with these rights, or free. -/
def MmState.mayHave (x : MmState) (prot : Option U64) (page : Nat) : Bool :=
  match x.pages.get page, prot with
  | none, none => true
  | none, some _ => !x.surelyUnmapped page && !x.mustFault .read (inBytes page)
  | some _, none => false
  | some m, some given =>
    let found := (mappingOf given 0 .normal).rights
    if x.rightsExact.get page then m.rights == found else hasFlags m.rights 0#64 found

/-- Linux may have one such mapping at `p`, or a gap. A stack that is `whole` is one mapping. -/
def MmState.mayShow (x : MmState) (p : PageRange) (prot : Option U64) : Bool :=
  let s := x.stack
  p.toList.all (x.mayHave prot)
    && (prot.isNone || !s.whole || p.disjoint s.pages || (p.first == s.low && p.stop == s.top))

def actionFinds : WorldAction → State → Bool
  | .dropWakes id calm, x =>
    (x.focus x.spaces (·.pid == id)).all fun y => calm != y.tasks.any (y.signalPending ·.thread)
  | .take i found signo, x =>
    found.all ((switchTo i x).shows i signo) && (signo == 0 || (switchTo i x).mayTake i)
  | .pagingError _ signo _ _, _ => [SIGBUS, SIGSEGV].contains signo
  | .findPages i a size prot, x =>
    (x.focus x.spaces (·.threads.contains i)).all (·.mayShow (.of a size) prot)
  | .wakeOrder _ threads, _ => threads.all fun j => threads.countP (· == j) == 1
  | _, _ => true

def actionWrites : WorldAction → State → Bytes
  | .fileAccess file _ new, x =>
    let followers := x.pageCache ++ x.allFiles.filter (·.tracksFile)
    inFrames (fun source => followers.filterMap (·.frameOf file source)) new
  | _, _ => []

/-- An act with a number that is no signal does nothing. -/
def ifSignal (signo : Signo) (f : State → State) (x : State) : State :=
  if validSigno signo then f x else x

/-- A page is promised no more if it is cut off, or is written and may be a copy. -/
def applyAction : WorldAction → (atOnce : Bool) → State → State
  | .signal id g, atOnce => onPid id (ifSignal g.signo (postExternal g atOnce))
  | .setTimer id timer state, _ => onPid id (setTimer timer state)
  | .expire id timer state g, atOnce =>
    onPid id (ifSignal g.signo fun x => postExternal g atOnce (setTimer timer state x))
  | .dropPick id, _ => onPid id unpick
  | .dropWakes id calm, _ => onPid id fun x =>
    { x with spuriouslyWoken := if calm then [] else x.spuriouslyWoken }
  | .take i _ signo, _ =>
    let set := blockable (sigset [signo])
    onProcessOf i (ifSignal signo fun x => noteTaken i (x.nextSignal i set) (dequeueSignal i set x))
  | .spuriousWake i, atOnce => onProcessOf i fun x =>
    let woken := { x with spuriouslyWoken := i :: x.spuriouslyWoken }
    if atOnce then woken else setSigpending i woken
  | .wakeOrder id threads, _ => onPid id ({ · with wakeFirst := threads })
  | .lateEnd id, _ => onPid id ({ · with endsLate := true })
  | .forgetFds id, _ => onPid id fun x =>
    { x with lowestFds := false, fdLimit := none, openFiles := x.openFiles.lose }
  | .pagingError i signo code detail, _ => onProcessOf i (forceSignal i signo code detail)
  | .growStack i a, _ => onProcessOf i (onMm (extendStack (pageOf a)))
  | .findPages _ _ _ _, _ | .unmodelled, _ => fun x => x
  | .fileAccess file _ new, _ =>
    onEachVm (setFilePageStates (fun v => v.file == file && !v.tracksFile) fun _ source old =>
      if old.settled == .normal && new.any (·.1 / pageBytes == source) then .lost else old)
  | .truncate file size, _ =>
    onEachVm (setFilePageStates (·.file == file) fun v source old =>
      if pagesFor size ≤ᵇ source then .pastEnd
      else if old != .pastEnd then old else if v.tracksFile then .normal else .lost)

/-- The values of `atOnce`: a signal may take effect as it arrives, and a wake may be over. -/
def WorldAction.timings : WorldAction → List Bool
  | .signal _ _ | .expire _ _ _ _ | .spuriousWake _ => [false, true]
  | _ => [false]

def actionNext (a : WorldAction) (x : State) : List State :=
  if actionFinds a x then a.timings.map (applyAction a · x) else []

end X86.User.Linux
