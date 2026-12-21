-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Correct
import X86Run.Run.Engine.Look
import X86Run.Run.Proofs.BurstSteps

/-! The pure part of the runner: the ways to get from one reached state to another. -/
namespace X86.User.Runner
open Linux
variable {κ : Type} (setup : Setup κ)

/-- Undefined bits take any value, but batches of a string instruction stay short. -/
def choiceBound (bound : Nat) : Nat := if bound &&& (bound + 1) == 0 then bound else min bound 255

def userOracle (s : RunState κ) (i time : Nat) (seed : UInt64) : Prog Regs → UserOracle
  | .ask (.any bound) _ => ⟨uniform (choiceBound bound) seed, false, none, none⟩
  | .ask (.choice d) _ => ⟨0, setup.takes d, none, none⟩
  | .ask (.fetch a) _ => ⟨0, false, s.mem.fetched (.processor i) a, none⟩
  | .ask (.load loc) _ | .ask (.rmw _ loc _) _ =>
    ⟨((s.mem.view (.processor i)).read (8 * loc.length) loc).toNat, false, none, none⟩
  | .ask (.platform (.readMsr index)) _ =>
    ⟨0, false, none, (setup.host.fixedMsr index).map (·.value)⟩
  | _ => ⟨time, false, none, some (splitmix64 seed).toBitVec⟩

def Split.full (s : RunState κ) : Bool := setup.maxThreads ≤ s.threads.numbers.length

def kernelOracle (s : RunState κ) (i time : Nat) (seed : UInt64) :
    KernelProg interface κ UserRegs → KernelOracle interface
  | .ask (.choose _) _ =>
    let x := s.seen setup.kernel i
    { emptyOracle with choice c := setup.pick x time seed c }
  | .ask (.load a _) _ | .ask (.rmw a _) _ =>
    let loc := (Buffer.word32 a .read).loc (setup.kernel.reach (s.seen setup.kernel i))
    { emptyOracle with number := ((s.mem.view (.processor i)).read 32 loc).toNat }
  | .ask (.receive .threadId ..) _ =>
    let ids := (List.range' time (setup.maxThreads + 2)).map
      (.ofNat 64 <| · % (PID_MAX_LIMIT - 1) + 1)
    let id := (ids.find? (!s.full setup && !setup.inUse s.kernel ·)).getD (negErrno EAGAIN)
    { emptyOracle with reply := SyscallReply.answer ⟨id, [], none⟩ }
  | _ => emptyOracle

def defaultAction (s : RunState κ) (i time : Nat) (seed : UInt64) :
    UserMachineAction setup.host.lastCore interface κ :=
  match s.threads.get i with
  | .absent => .stutter
  | .ready _ =>
    .start i 0 (setup.system (setup.kernel.hasTiles (s.seen setup.kernel i) i)) .initial
  | .running _ _ rest => .execute i (userOracle setup s i time seed rest)
  | .inKernel _ rest => .kernel i (kernelOracle setup s i time seed rest)

@[noinline] def nextAction (s : @& RunState κ) (i time : Nat) (seed : UInt64) :
    UserMachineAction setup.host.lastCore interface κ :=
  let due := fun _ => setup.kernel.signalPending (setup.ownSignals i (s.seen setup.kernel i)) i
  if s.threads.get i matches .ready _ && due () then .signal i
  else if s.threads.get i matches .running _ _ (.ask (.translate ..) _) && due () then
    .pageFault i .notPresent
  else match setup.divert.bind (· s.machine i seed) with
    | some a => a
    | none => defaultAction setup s i time seed

theorem nextAction_valid {s : RunState κ} {i time seed} :
    (nextAction setup s i time seed).Valid setup.host setup.kernel s.machine := by
  simp only [nextAction, defaultAction, kernelOracle]
  repeat' split
  all_goals first | exact ⟨setup.userMode _, rfl⟩ | trivial | exact Subtype.property _

/-- The planned step, or a step of the store buffer of thread `i` if it is not possible. -/
def step (s : RunState κ) (i time : Nat) (seed : UInt64) : RunState κ :=
  if let some t := s.look i setup.kernel then t else
  match s.act setup.host setup.kernel (nextAction setup s i time seed) with
  | (true, t) => t
  | (false, t) => t.dequeue setup.host.cfg.profile i 0

theorem Steps.step {s : RunState κ} {i time seed} :
    Steps setup.host setup.kernel s (step setup s i time seed) := by
  have := Steps.act (nextAction_valid setup (s := s) (i := i) (time := time) (seed := seed))
  unfold Runner.step
  split
  · exact .look _ _ ‹_›
  split <;> rename_i e <;> rw [e] at this
  · exact this
  · exact this.trans .dequeue

/-- Now and then a buffered store leaves, more often one of thread `i`. -/
def background (s : RunState κ) (i : Nat) (seed : UInt64) : RunState κ :=
  let x := (splitmix64 (seed + 1) >>> 2).toNat
  let j := if x % 2 == 0 then i else s.threads.number (x / 8 % setup.maxThreads)
  s.dequeue setup.host.cfg.profile j (x / 2 % 4)

/-- Why a run has to stop. -/
inductive StopReason
  | stuck (gap : Unmodelled)
  | privileged
  | undefined
  | badBuffer (x : Buffer)
  | other (what : String)

/-- The request is for the tables or registers of the system. -/
def privileged : Req → Bool
  | .translate _ acc => !acc.isUser
  | .platform q => !(q matches .readMsr _ | .random | .clock)
  | .readApic | .writeApic _ => true
  | _ => false

def Thread.stop (K : Kernel interface κ) (y : κ) : Thread interface κ → Option StopReason
  | .running _ _ (.exit (.stuck gap)) => some (.stuck gap)
  | .running _ _ (.exit (.stop _)) => some .privileged
  | .running _ _ (.ask q _) => guardThen (privileged q && !Req.isEmulatedAccess K y q) .privileged
  | .inKernel _ (.exit (.fail _)) | .inKernel _ (.exit .unmodelled) => some .undefined
  | .inKernel _ rest => (rest.ranges.find? fun x => (located x (K.reach y)).isNone).map .badBuffer
  | _ => none

def Split.stop (s : RunState κ) (i : Nat) : Option StopReason :=
  Thread.stop setup.kernel (s.seen setup.kernel i) (s.threads.get i)
    <|> (setup.objects.bind (· s.machine i)).map .other

/-- The thread can go on without the outside world or another thread. -/
def Split.runnable (s : RunState κ) (i : Nat) : Bool :=
  match s.threads.get i with
  | .absent => false
  | .inKernel _ (.ask (.receive .threadId ..) _) => true
  | .inKernel _ (.ask (.block ready) _) | .inKernel _ (.ask (.receive _ _ ready) _) =>
    ready (setup.ownSignals i (s.seen setup.kernel i))
  | .inKernel _ (.ask (.drainOther other) _) => !(s.threads.get other).isRunning
  | _ => true

/-- The request that the thread has just sent, if it waits for a reply. -/
def Split.sent (s : RunState κ) (i : Nat) : Option Request :=
  match s.lastEvent, (s.threads.get i).awaited with
  | _, some .threadId => none
  | some (.request j q), some awaited => guardThen (j == i && q.call == awaited.call) q
  | _, _ => none

/-- The process has not ended, and every thread sleeps until another wakes it. -/
def Split.deadlocked (s : RunState κ) : Bool :=
  s.status.isNone && s.threads.numbers.all fun i =>
    match s.threads.get i with
    | .inKernel _ (.ask (.block ready) _) => !ready (s.seen setup.kernel i)
    | _ => false

/-- Where a turn may end. -/
def preemptible : Thread interface κ → Bool
  | .running .. | .inKernel _ (.ask .drain _) => !setup.fast
  | .inKernel .. => false
  | _ => true

/-- The thread is about to make a process that is part of the world. -/
def isForking : Thread interface κ → Bool
  | .inKernel _ (.ask (.fork b) _) => !b.inModel
  | _ => false

/-- The next step of thread `i` ends its process like this. -/
def ending (K : Kernel interface κ) (x : κ) (i : Nat) : Thread interface κ → Option ExitStatus
  | .inKernel _ (.exit (.thread last)) =>
    let y := last (K.viewOf i x)
    if let some (.finished status) := y.notice then status else y.status
  | _ => none

def Split.ending (s : RunState κ) (i : Nat) : Option ExitStatus :=
  Runner.ending setup.kernel s.kernel i (s.threads.get i)

/-- A process that meets `Start` reaches `s` by steps of the model. -/
def Reachable (Start : UserMachine interface κ → Prop) (s : RunState κ) : Prop :=
  ∃ start, Start start ∧ Lts.Reachable (Step x86Isa setup.host setup.kernel) start s.machine

theorem Reachable.extend {setup : Setup κ} {Start} {s t : RunState κ} :
    Reachable setup Start s → Steps setup.host setup.kernel s t → Reachable setup Start t
  | ⟨start, started, path⟩, more => ⟨start, started, path.trans more⟩

structure Reached (Start : UserMachine interface κ → Prop) where
  state : RunState κ
  reachable : Reachable setup Start state
  memo : DecodeCache setup
  /-- Steps taken, counting a fast instruction as one. -/
  time : Nat
  /-- How each thread last left user mode, until it ends. -/
  last : Table Nat (Thread interface κ)

namespace Reached
variable {setup} {Start : UserMachine interface κ → Prop}

/-- The same table. Compiled code finds threads in it by their numbers. -/
def hashed {α : Type} (t : Table (Agent Nat) α) : Table (Agent Nat) α :=
  @Table.set _ _ _ ⟨fun | .processor i | .device i => hash i⟩ t (.processor 0)
    (t.get (.processor 0))

def first (start : UserMachine interface κ) (started : Start start)
    (bare : start.mem.prefetched = .const []) (ram : Ram)
    (holds : ram.contents = start.mem.contents) (memo : DecodeCache setup) (time : Nat) :
    Reached setup Start where
  state := ⟨ram, .of start.threads, start.kernel, hashed start.mem.buffer, #[], none,
    start.status⟩
  reachable := by
    have : copiesOf #[] = .const [] := Table.ext _ _ fun a => by cases a <;> rfl
    simp only [Reachable, Split.machine, Split.with, Split.mem, Live.expand_of, holds, this, ← bare,
      hashed, Table.set_get]
    exact ⟨start, started, .start⟩
  memo
  time
  last := .const .absent

variable (x : Reached setup Start)

/-- An answer that depends on how the thread left user mode. -/
abbrev Overrule (κ : Type) := κ → Thread interface κ → (c : KernelChoice) → Option c.Ans

def stepSlow (i : Nat) (seed : UInt64) (over : Overrule κ := fun _ _ _ => none) :
    Reached setup Start :=
  let ⟨s, reachable, memo, time, last⟩ := x
  let now := s.threads.get i
  let ruled : Setup κ := { setup with
    pick y time seed c := (over y (last.get i) c).getD (setup.pick y time seed c) }
  { state := step ruled (background setup s i seed) i time seed
    reachable := reachable.extend (Steps.trans .dequeue (.step ruled))
    memo, time := time + 1
    last := match now with
      | .inKernel _ (.exit _) => last.set i .absent
      | .inKernel .. => last
      | _ => last.set i now }

def stepFast (i : Nat) (seed : UInt64) (deadline : Nat) : Reached setup Start :=
  let ⟨s, reachable, memo, time, last⟩ := x
  let y := runFast setup s i memo seed (max 1 (deadline - time))
  ⟨y.state, reachable.extend Steps.hurry, y.memo, max time (deadline - y.left), last⟩

/-- Run thread `i` until it needs the host, waits, has to stop, lingers, or may pause after the
deadline, which `sched_yield` brings forward. It does not pause between getting a thread ID and
using it, so `Split.full` stays true to the count. -/
partial def runSlice (x : Reached setup Start) (i : Nat) (seed : UInt64) (deadline : Nat)
    (over : Overrule κ) : Reached setup Start :=
  let x := if setup.fast then x.stepFast i seed deadline else x
  let now := x.state.threads.get i
  let starting := x.state.lastEvent matches some (.reply _ .threadId _)
  let late := deadline ≤ x.time && !starting && preemptible setup now
  let waits := (x.state.sent i).isSome || !x.state.runnable setup i
    || x.state.lastEvent.any needsHost || isForking now || (x.state.ending setup i).isSome
  if late || waits || (x.state.stop setup i).isSome then x
  else if !starting && setup.lingers (x.state.seen setup.kernel i) i now seed then
    { x with time := x.time + 1 }
  else
    let yields := now matches .inKernel _ (.ask (.notify (.answered .sched_yield _)) _)
    runSlice (x.stepSlow i seed over) i (nextSeed seed) (if yields then x.time else deadline) over

/-- Thread `i` goes on, by default without a reply. -/
partial def release (x : Reached setup Start) (i : Nat)
    (held : Thread interface κ → Bool := (·.awaited.isSome)) : Reached setup Start :=
  if held (x.state.threads.get i) then release (x.stepSlow i x.time.toUInt64) i held else x

/-- Hand thread `i` a reply, if it waits for one to `q` and this one fits. -/
def receive (i : Nat) (q : Request) (reply : SyscallReply) : Option (Reached setup Start) :=
  let ⟨s, reachable, memo, time, last⟩ := x
  match now : s.threads.get i with
  | .inKernel pins (.ask (.receive asked admit _) k) => (reply.answer asked).bind fun a =>
    (admit a (s.seen setup.kernel i)).attach.bind fun ⟨kernel, admitted⟩ =>
    have := quickEq asked q
    if ok : asked = q ∧ s.mem.fenced (.processor i) = false then
      have step := Step.kernel (s.get_machine.trans now) (.answer (.receive admitted)) ok.2
      let t := { s with kernel }.set i (.inKernel pins (k a))
      some ⟨t, reachable.extend (.head step (by rw [Split.set_machine]; exact .start)),
        memo, time, last⟩
    else none
  | _ => none

/-- The world acts, if it can. -/
def applyAction (a : WorldAction) (atOnce : Bool) : Reached setup Start :=
  let ⟨s, reachable, memo, time, last⟩ := x
  let y := setup.kernel.effectOf s.kernel a
  if ok : s.status.isNone ∧ s.ram.contents.holds y.reads ∧ atOnce.toNat < y.next.length then
    let copies := s.missing y.writes
    let t := { s with ram := s.ram.write y.writes, kernel := y.next[atOnce.toNat]'ok.2.2, copies }
    ⟨t, reachable.extend <| by
      have running := Option.isNone_iff_eq_none.1 ok.1
      simp only [Steps, t, copies, Split.missing_eq, Split.machine, Split.with, Split.mem,
        Ram.contents_write]
      conv => rhs; rw [← List.map_id'' Thread.contest_nil s.threads.expand]
      exact .step .start <| .act (I := interface) (a := a) (hit := []) (List.getElem_mem _)
        running <|
        Bool.and_eq_true_iff.2
        ⟨List.all_eq_true.2 fun y found => List.all_eq_true.1 ok.2.1 y (List.mem_filter.1 found).1,
          by simpa using List.ne_nil_of_length_pos (Nat.zero_lt_of_lt ok.2.2)⟩, memo, time, last⟩
  else ⟨s, reachable, memo, time, last⟩

def forget : Reached setup Start := { x with state.lastEvent := none }

end Reached
end X86.User.Runner
