-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Proofs.Interp
import X86Run.Fast.Queue

/-! A machine that keeps its memory contents in a `Ram`, and the steps a driver takes on it. -/
namespace X86.Fast
variable {n : Nat} {σ : Type}

theorem Reaches.step {σ : Type} {S : Lts (Label n) σ} {s l t u} (h : S s l t) (same : t = u) :
    S.Reachable s u := .step .start (same ▸ h)

export Table (get_set_self set_set set_get)

structure Store (n : Nat) (σ : Type) where
  ram : σ
  queue : Table (Agent (Fin n)) (List BufferEntry)
  prefetched : Table (Agent (Fin n)) (List Prefetched)

structure State (n : Nat) (σ : Type) where
  cores : Table (Fin n) Processor
  mem : Store n σ
  platform : Platform n

/-- `s` with `ram` in place of its contents. -/
@[inline] def State.of (s : X86Machine n) (ram : σ) : State n σ :=
  ⟨s.processors, ⟨ram, s.mem.buffer, s.mem.prefetched⟩, s.platform⟩

def updated : MemEvent → Bytes
  | .rmw _ changes | .walkUpdate changes => newBytes changes
  | _ => []

/-- The bytes a step writes to memory. -/
def writtenBy (m : Memory (Fin n)) : Action n → Label n → Bytes
  | .propagate a k, _ | .repeatStore a k, _ => (m.buffer.get a)[k]?.elim [] (·.bytes)
  | _, .processor _ e => e.access.elim [] updated
  | _, .device _ e => updated e.event
  | _, _ => []

variable (cfg : Config n)

def internal : Label n → Bool
  | .device .. | .deviceInterrupt _ | .processor _ (.platform ..) => false
  | _ => true

/-- The steps that involve no device and no request to the platform. -/
abbrev system : Lts (Label n) (X86Machine n) := fun s l t => x86 cfg s l t ∧ internal l

/-- The first legal action's step, with the bytes written in place of the contents. The result
does not refer to the old contents, so that they can be overwritten. -/
@[noinline] def firstStep (s : X86Machine n) (plan : List (Action n)) :
    Option (Label n × State n Bytes) :=
  plan.findSome? fun a => (Interp.next x86Isa cfg s a).map fun (l, t) =>
    (l, .of t (writtenBy s.mem a l))

theorem serveMemory_contents {p i k e} {m m' : Memory (Fin n)}
    (h : Interp.serveMemory p m i k e = some m') : m'.contents = m.contents.write (updated e) := by
  cases serveMemory_iff.1 ⟨_, h⟩ <;> rfl

theorem next_contents {isa s a l t} (h : Interp.next isa cfg s a = some (l, t)) :
    t.mem.contents = s.mem.contents.write (writtenBy s.mem a l) := by
  cases a <;> simp only [Interp.next, Interp.propagate, Interp.repeatStore, bind, pure,
    Option.bind_eq_some_iff, provided_some, Option.some.injEq, Prod.mk.injEq] at h
  case processor =>
    obtain ⟨⟨e, _⟩, _, u, served, rfl, rfl⟩ := h
    cases e <;> simp only [Interp.serve, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at served
    case memory | speculative => obtain ⟨_, h, rfl⟩ := served; exact serveMemory_contents h
    case platform => obtain ⟨_, _, rfl⟩ := served; rfl
    case receive => obtain ⟨_, rfl⟩ := provided_some.1 served; rfl
    all_goals cases served; rfl
  case propagate | repeatStore =>
    obtain ⟨_, ⟨e, queued, _, rfl⟩, rfl, rfl⟩ := h
    rw [writtenBy, queued]
    rfl
  case device => obtain ⟨_, h, rfl, rfl⟩ := h; exact serveMemory_contents h
  case shootdown =>
    obtain ⟨_, _, _, code, _, rfl, rfl⟩ := h
    obtain ⟨⟨⟩⟩ | _ := refetched_iff.2 ⟨_, code⟩ <;> rfl
  case skipShootdown | splitShootdown => obtain ⟨_, _, _, rfl, rfl⟩ := h; rfl
  all_goals obtain ⟨rfl, rfl⟩ := h; rfl

variable [Ram σ] (s : State n σ) (i : Fin n)

@[inline] def State.machine : X86Machine n :=
  ⟨s.cores, ⟨Ram.contents s.mem.ram, s.mem.queue, s.mem.prefetched⟩, s.platform⟩

abbrev State.Reaches (s t : State n σ) : Prop := (system cfg).Reachable s.machine t.machine

@[inline] def State.install (t : State n Bytes) : State n σ :=
  { t with mem.ram := Ram.write s.mem.ram t.mem.ram }

/-- One step of the interpreter: the first legal action of the plan, if any. -/
@[inline] def State.take (plan : X86Machine n → List (Action n)) : Option (Label n) × State n σ :=
  let whole := s.machine
  match firstStep cfg whole (plan whole) with
  | some (l, t) => (some l, s.install t)
  | none => (none, s)

@[specialize] def State.act (a : Action n) : State n σ := (s.take cfg fun _ => [a]).2

theorem firstStep_sound {plan l t} (found : firstStep cfg s.machine plan = some (l, t)) :
    x86 cfg s.machine l (s.install t).machine := by
  obtain ⟨a, -, h⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨⟨l, t⟩, legal, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
  have := next_contents cfg legal
  have step := (interpreterExact ..).2 ⟨a, legal⟩
  simp only [State.machine, State.of, State.install, Ram.write_eq] at this ⊢
  rw [← this]
  exact step

theorem take_reaches (plan) : (x86 cfg).Reachable s.machine (s.take cfg plan).2.machine := by
  unfold State.take
  dsimp only
  split
  next found => exact .step .start (firstStep_sound cfg s found)
  next => exact .start

/-- Tick until the clock of processor `i` shows `time` or more. -/
def State.tickTo (time : Nat) : State n σ :=
  { s with platform.time := s.platform.time.set i (max time (s.platform.time.get i)) }

theorem tickTo_reaches (time) : s.Reaches cfg (s.tickTo i time) := by
  have ticks (k) : s.Reaches cfg
      { s with platform.time := s.platform.time.set i (s.platform.time.get i + k) } := by
    induction k with
    | zero => rw [Nat.add_zero, set_get]; exact .start
    | succ k ih =>
      refine Lts.Reachable.trans ih (Reaches.step ⟨.tick (i := i), rfl⟩ ?_)
      simp only [State.machine, Platform.tick, set_set, get_set_self, Nat.add_assoc]
  have := ticks (time - s.platform.time.get i)
  rwa [Nat.add_comm, Nat.sub_add_eq_max] at this

private def State.setCountdown (x : Countdown) : State n σ :=
  { s with cores := s.cores.set i { s.cores.get i with apic.timer.countdown := x } }

private def State.pulse : State n σ :=
  let t := s.machine.timerStep i .apic
  { s with cores := t.processors, platform := t.platform }

/-- Pulse a counting timer `pulses` times, or until it expires. -/
def State.countDown (pulses : Nat) : State n σ :=
  match (s.cores.get i).apic.timer.countdown with
  | .counting periodic initial current =>
    if current == 0#32 || pulses == 0 then s else
    let left := Bits.ofNat 32 (current.toNat - pulses + 1)
    (s.setCountdown i (.counting periodic initial left)).pulse i
  | _ => s

theorem countDown_reaches (pulses) : s.Reaches cfg (s.countDown i pulses) := by
  unfold State.countDown
  split
  case h_2 => exact .start
  rename_i periodic initial current now
  split
  · exact .start
  rename_i running
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at running
  have silent (k) (h : k < current.toNat) : s.Reaches cfg
      (s.setCountdown i (.counting periodic initial (.ofNat 32 (current.toNat - k)))) := by
    induction k with
    | zero =>
      have : Bits.ofNat 32 (current.toNat - 0) = current := by simp
      simp only [State.setCountdown, this, ← now]
      erw [set_get]
      exact .start
    | succ k ih =>
      refine Lts.Reachable.trans (ih (by omega))
        (Reaches.step ⟨.timer (i := i) (which := .apic), rfl⟩ ?_)
      have next : Bits.ofNat 32 (current.toNat - (k + 1)) =
          Bits.ofNat 32 (current.toNat - k) - 1#32 := by bv_omega
      have more (x : BitVec 32) (small : x.toNat ≤ 1) :
          (Bits.ofNat 32 (current.toNat - k) == x) = false :=
        beq_false_of_ne (by unfold Bits.toNat at *; bv_omega)
      simp [State.setCountdown, State.machine, Machine.timerStep, Apic.timerStep, Apic.timerSignal,
        Apic.pulse, Countdown.step, Countdown.expires, Platform.post, get_set_self,
        set_set, more, next]
  unfold Bits.toNat at *
  have := silent (min pulses (BitVec.toNat current) - 1) (by bv_omega)
  rw [show _ - _ = BitVec.toNat current - pulses + 1 by bv_omega] at this
  exact Lts.Reachable.trans this (Reaches.step ⟨.timer (i := i) (which := .apic), rfl⟩ rfl)

end X86.Fast
