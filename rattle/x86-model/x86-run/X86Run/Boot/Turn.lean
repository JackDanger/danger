-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Boot.Devices
import X86Run.Fast.Block
import X86Run.Fast.Engine

/-! The pure part of the runner: the ways to get from one reached state to another. -/
namespace X86.Boot
variable {n : Nat}

/-- The devices after a step of the machine, if they can take part in it. -/
def Devices.follow (d : Devices) (now : Nat) : Label n → Option Devices
  | .processor _ (.platform (.portIn port) v) =>
    let (answer, d) := d.read now port
    guardThen (Bits.toNat v == answer) d
  | .processor _ (.platform (.portOut port v) _) => d.write now port v
  | .deviceInterrupt ⟨.extInt v, _⟩ => (d.acknowledge.filter (v == .ofNat 8 ·.1)).map (·.2)
  | .device .. | .deviceInterrupt _ => none
  | _ => d

/-- The machine with its devices. Their clock and what is typed take any value. -/
inductive Wired (cfg : Config n) : Lts Unit (X86Machine n × Devices)
  | step {s l t d e} (now) (step : x86 cfg s l t) (follow : d.follow now l = some e) :
      Wired cfg (s, d) () (t, e)
  | tick {s d} (now) : Wired cfg (s, d) () (s, d.tick now)
  | type {s d} (typed) : Wired cfg (s, d) () (s, { d with serial.input := d.serial.input ++ typed })

theorem Wired.internal {cfg : Config n} {s t d} (h : (Fast.system cfg).Reachable s t) :
    Lts.Reachable (Wired cfg) (s, d) (t, d) := by
  induction h with
  | start => exact .start
  | @step _ _ l _ x ih =>
    refine .step ih (.step 0 x.1 ?_)
    have := x.2
    unfold Devices.follow
    split <;> first | rfl | cases this

structure Reached (cfg : Config n) (Start : X86Machine n → Prop) where
  state : Fast.State n Fast.Block
  devices : Devices := {}
  reachable : ∃ start, Start start ∧ Lts.Reachable (Wired cfg) (start, {}) (state.machine, devices)
  /-- Empty if the interpreter takes every step. -/
  memo : Fast.Memo cfg
  /-- One clock for all: an instruction takes one tick. APIC timers have counted up to `pulsed`. -/
  (time pulsed count : Nat := 0)
  /-- The turn is over, since the processor has used its APIC or the platform. -/
  yields : Bool := false

namespace Reached
variable {cfg : Config n} {Start : X86Machine n → Prop} (x : Reached cfg Start) (i : Fin n)

def core : Processor := x.state.cores.get i

theorem extend {t} (more : Lts.Reachable (Wired cfg) (x.state.machine, x.devices) t) :
    ∃ start, Start start ∧ Lts.Reachable (Wired cfg) (start, {}) t :=
  let ⟨start, started, path⟩ := x.reachable
  ⟨start, started, path.trans more⟩

@[inline] def steps (f : Fast.State n Fast.Block → Fast.State n Fast.Block)
    (sound : ∀ s, Fast.State.Reaches cfg s (f s)) : Reached cfg Start :=
  { x with state := f x.state, reachable := x.extend (Wired.internal (sound _)) }

def take (plan : X86Machine n → List (Action n)) : Reached cfg Start :=
  match found : Fast.firstStep cfg x.state.machine (plan x.state.machine) with
  | none => x
  | some (l, t) =>
    match follow : x.devices.follow x.time l with
    | none => x
    | some devices =>
      { x with
        state := x.state.install t, devices
        reachable := x.extend (.step .start (.step _ (Fast.firstStep_sound cfg _ found) follow)) }

def type (typed : List UInt8) : Reached cfg Start :=
  { x with
    devices.serial.input := x.devices.serial.input ++ typed
    reachable := x.extend (.step .start (.type _)) }

def act (a : Action n) : Reached cfg Start := x.take fun _ => [a]

def setClock : Reached cfg Start :=
  let time := x.time
  x.steps (·.tickTo i time) (Fast.tickTo_reaches cfg · i time)

def drain : Reached cfg Start :=
  (x.state.mem.queue.get (.processor i)).foldl (fun x _ => x.act (.propagate (.processor i) 0)) x

/-- The answer from outside. Reading the clock takes 100 ticks, which shortens delay loops. -/
def serve : PlatformReq → Nat × Reached cfg Start
  | .portIn port => ((x.devices.read x.time port).1, x)
  | .random => (2 * (Fast.mix x.time.toUInt64).toNat + 1, x)
  | .clock => (0, { x with time := x.time + 100 }.setClock i)
  | _ => (0, x)

/-- One step of the interpreter. It takes no optional choice, and its answers other than those of
`serve` are 0. -/
def step : Reached cfg Start :=
  let revision := (cfg.cpu i).vendor == .intel &&
    (x.core i).status matches .running _ (.ask (.platform (.readMsr 0x8B)) _)
  let (value, x) := match (x.core i).status with
    | .running _ (.ask (.platform q) _) => { x with yields := true }.serve i q
    | .running _ (.ask (.writeApic _) _) => (0, { x with yields := true })
    | .running _ (.ret _) | .running _ (.exit (.stop _)) | .running _ (.exit .resume)
    | .running (.exception _) (.exit (.raise _)) =>
      (0, { x with time := x.time + 1, count := x.count + 1 }.drain i)
    | _ => (0, x)
  let calm := { cfg with profile d := if cfg.profile d matches .always then .always else .never }
  let x := x.take (Interp.progress calm · i value)
  if revision then x.take (Interp.progress calm · i microcode) else x

/-- Many steps of the fast engine. An instruction takes two units of fuel or more. -/
def burst (last : Nat) : Reached cfg Start :=
  let policy := { wild _ := 0, drain := 0, depth := 16, walks := 64, calm := true }
  let y := Fast.advance policy i (2 * (last - x.time)) 0 x.state x.memo
  { x with
    state := y.state, reachable := x.extend (Wired.internal (Fast.advance_reaches ..))
    memo := y.memo
    time := x.time + y.retired.toNat, count := x.count + y.retired.toNat }

/-- Run processor `i` up to time `last`. -/
partial def turn (x : Reached cfg Start) (i : Fin n) (last : Nat) : Reached cfg Start :=
  let x := if x.memo.isEmpty then x else x.burst i last
  if (x.core i).outcome != .running then x.drain i else
  let x := x.step i
  if x.yields || last ≤ x.time then x.drain i else x.turn i last

/-- Clock ticks in one count of the APIC timer. -/
def divisor : Nat :=
  let code := (x.core i).apic.divider.toNat
  2 ^ ((code % 4 + code / 8 * 4 + 1) % 8)

/-- When the timers of the processor are due. -/
def deadlines : List Nat :=
  let c := x.core i
  (if let .due time := c.apic.preemptionTimer then [time] else []) ++
    match c.apic.timer.countdown with
    | .deadline 0 | .counting _ _ 0 => []
    | .deadline time => [x.time + (time.toNat - c.regs.timerTime x.time)]
    | .counting _ _ left => [(x.pulsed / x.divisor i + left.toNat) * x.divisor i]

def soonest : Option Nat :=
  (x.devices.timer.due.toList ++ (List.finRange n).flatMap x.deadlines).min?

def fireTimers : Reached cfg Start :=
  let pulses := x.time / x.divisor i - x.pulsed / x.divisor i
  let x := x.steps (·.countDown i pulses) (Fast.countDown_reaches cfg · i pulses)
  if ({ x with pulsed := x.time }.deadlines i).any (· ≤ x.time) then
    let x := (x.setClock i).act (.timer i .preemption)
    if (x.core i).apic.timer.countdown.hasDeadline then x.act (.timer i .apic) else x
  else x

/-- LINT0 of processor `i` is open to the 8259, and no interrupt from it is pending. -/
def wired : Bool :=
  let a := (x.core i).apic
  let pin := a.lvt.get .lint0
  pin.mode == .extInt && !pin.masked && a.extIntPending.isNone

def interrupt : Reached cfg Start :=
  match x.devices.acknowledge.filter fun _ => x.wired i with
  | some (vector, _) =>
    x.act (.deviceInterrupt ⟨.extInt (.ofNat 8 vector), .one (cfg.cpu i).apicId⟩)
  | none => x

/-- Fire the timers that are due and deliver every message. -/
def deliver : Reached cfg Start :=
  let x := (List.finRange n).foldl fireTimers x
  let x := { x with
    devices := x.devices.tick x.time, reachable := x.extend (.step .start (.tick _))
    pulsed := x.time, yields := false }
  let x := (List.finRange n).foldl interrupt x
  x.state.platform.inFlight.foldl (fun x m => x.act (.processor m.1 (.receive m.2) 0)) x

/-- The turn left the general registers as they were, as when the processor stops or spins. -/
@[noinline] def waits (before : Regs) : Bool :=
  let same (k) := before.gpr.get k == (x.core i).regs.gpr.get k
  !x.yields && (List.range 16).all fun k => same (.ofBits (.ofNat 5 k))

/-- Each processor takes a turn. The result says whether all of them wait. -/
def round : Reached cfg Start × Bool :=
  (List.finRange n).foldl (init := (x, true)) fun (x, idle) i =>
    let x := x.deliver
    let before := (x.core i).regs
    let x := x.turn i (x.soonest.toList.foldl min (x.time + 200))
    (x, x.waits i before && idle)

end Reached
end X86.Boot
