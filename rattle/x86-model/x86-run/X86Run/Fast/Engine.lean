-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Fast.Guest
import X86Run.Fast.SplitMix64

/-! Advance one processor by many steps of the machine. A step here answers one request, retires
an instruction, or fetches and decodes a whole one. What is rare is left to the interpreter. -/
namespace X86.Fast
open Decode
variable {n : Nat} {cfg : Config n} {σ : Type} [Ram σ]

structure Policy where
  /-- How many times in 1000 a choice is taken. -/
  wild : Choice → Nat
  /-- How many steps in 1000 empty the oldest place of the queue. -/
  drain : UInt64
  /-- How long the store buffer may grow, and how many page walks are kept. -/
  (depth walks : Nat)
  /-- Every choice is 0. -/
  calm : Bool := false

/-- A value for a number that the model leaves open. One that may be a length is kept under 16. -/
def number (x : UInt64) (bound : Nat) (small : Bool) : Nat :=
  if small || (256 ≤ bound && bound < 4095) then (x % 16).toNat
  else if bound < 2 ^ 30 then (x >>> 2).toNat
  else (List.range (bound.log2 / 64)).foldl (fun v k => v <<< 64 + (mix (x + k.toUInt64)).toNat)
    x.toNat

@[specialize] def parse (ram : σ) (a : Nat) : Parser Instr → Nat → Option (List Byte × Instr)
  | .ret x, _ => some ([], x)
  | .next k, left + 1 =>
    let b := Ram.get ram a
    (parse ram (a + 1) (k b) left).map fun y => (b :: y.1, y.2)
  | _, _ => none

theorem parse_sound {ram : σ} {a p left y} (h : parse ram a p left = some y) :
    p.run y.1 = some y.2 := by
  induction left generalizing a p y with
  | zero => cases p <;> cases h; rfl
  | succ left ih =>
    cases p with
    | ret => cases h; rfl
    | next k =>
      obtain ⟨z, g, rfl⟩ := Option.map_eq_some_iff.1 h
      exact @ih _ _ z g
    | _ => cases h

variable (policy : Policy) (i : Fin n) (cpu : CpuModel)

@[specialize] def decodeAt (cfg : Config n) (ram : σ) (mode : Mode) (apx : Bool) (a : Nat) :
    Option (Decoded cfg) :=
  match h : parse ram a (decode ⟨cfg.cpu i, mode, apx, false⟩) maxLength with
  | some y => some ⟨i, mode, apx, y.1, y.2, y.1.length, rfl, parse_sound h⟩
  | none => none

@[inline] def Decoded.fits (d : Decoded cfg) (v : View cfg σ) (a : Nat) : Bool :=
  d.core == i && d.mode == v.regs.mode && d.apx == apxOn v.regs && holds v.ram a d.bytes

/-- Start the model's instruction cycle, which fetches one byte at a time. -/
@[inline] def View.startSlowly (v : View cfg σ) : View cfg σ :=
  { v with status := .running .instruction (x86Isa cpu v.regs .instruction) }

/-- Run the instruction at physical address `a` if the memo has it, or else decode it. -/
@[inline] def View.startAt (v : View cfg σ) (a : Nat) (mapped : Nat → Bool) : View cfg σ :=
  let place := (a + i.val * 40503) % v.memo.size
  match (v.memo.getD place none).filter (·.fits i v a) with
  | some d =>
    if v.regs.rip.toNat % 4096 + d.length ≤ 4096 && mapped d.length && v.settled a d.length then
      let rest := afterFullFetch cpu v.regs d.instr (Bits.ofNat 64 d.length)
      { v with status := .running .instruction rest }
    else v.startSlowly cpu
  | none =>
    match decodeAt i cfg v.ram v.regs.mode (apxOn v.regs) a with
    | some d => { v with memo := v.memo.setIfInBounds place (some d) }
    | none => v.startSlowly cpu

/-- The processor can take an event before its next instruction. The first test only saves
time. -/
@[inline] def interrupted (c : Processor) : Bool :=
  let a := c.apic
  (a.irr != 0#256 || a.extIntPending.isSome || a.priorityRaced || a.nmiPending || a.initPending ||
    a.doorbell || c.regs.cr4.uintr) &&
    (c.nmiOrInitReady || c.interruptReady || (c.regs.takesUser a && c.regs.uintr.pending))

/-- `interrupted` is true whenever the processor may take an event between instructions. -/
theorem interrupted_of_accept {c : Processor} {p e a} (ready : c.status = .ready)
    (allowed : c.status.accepts e) (h : Accept p c.regs c.apic e a) : interrupted c := by
  have busy {v} (h : c.apic.deliverable = some v) : c.apic.irr ≠ 0#256 := fun zero => by
    simp [Apic.deliverable, VectorSet.highest, zero] at h
  unfold interrupted Processor.nmiOrInitReady Processor.initOrDivertedReady
    Processor.interruptReady
  cases h
  case diverted x on =>
    have : Arrival.all.any fun x => c.status.accepts (.diverted x) && c.regs.diverts c.apic x :=
      List.any_eq_true.2 ⟨x, by cases x <;> decide, by simp [allowed, on]⟩
    rw [ready] at allowed
    cases found : c.apic.deliverable <;> cases x <;> cases allowed <;>
      simp only [Regs.diverts, Regs.arrived, Apic.raced] at on <;> grind
  all_goals grind [Apic.raced, Regs.takesUser, Status.accepts]

@[inline] def View.start (v : View cfg σ) : View cfg σ :=
  if interrupted v.core then { v with blocked := true }
  else if plain v.regs && flatAt v.regs v.regs.rip && owesNothing v.regs v.apic then
    match held v.tlb v.regs v.regs.rip (codeAccess v.regs) with
    | some w =>
      match address cfg.isRam v.regs.rip w with
      | .ok a => v.startAt i cpu a (a % 4096 + · ≤ 4096)
      | _ => v.startSlowly cpu
    | none =>
      match pair cpu v.guest v.regs.paging v.regs.rip (codeAccess v.regs) with
      | some p =>
        match through cpu cfg.isRam v.regs.paging v.regs.rip (codeAccess v.regs) p with
        | some a => v.startAt i cpu a (spans cpu cfg.isRam v.regs.paging (codeAccess v.regs) p v.regs.rip a)
        | none => v.startSlowly cpu
      | none => v.startSlowly cpu
  else v.startSlowly cpu

def marked (copies : List Prefetched) (kind : StoreKind) (loc : Unit → Loc) : List Prefetched :=
  if copies.isEmpty then copies else
    let loc := loc ()
    copies.map (·.note kind loc)

@[inline] def View.answer (v : View cfg σ) (seed : UInt64) (entry : EntryPoint) :
    (q : Req) → (q.Ans → Prog Regs) → View cfg σ
  | .any bound, k =>
    let n := if policy.calm then 0 else number (mix seed) bound v.small
    { v with status := .running entry (k (n % (bound + 1)))
             small := false }
  | .choice x, k =>
    let b := (cfg.profile x).pick ((mix seed % 1000).toNat < policy.wild x)
    { v with status := .running entry (k b), small := true }
  | .translate la acc, k =>
    match held v.tlb v.regs la acc with
    | some w => { v with status := .running entry (k (address cfg.isRam la w)) }
    | none =>
      match (pair cpu v.guest v.regs.paging la acc).bind (through cpu cfg.isRam v.regs.paging la acc) with
      | some a => { v with status := .running entry (k (.ok a)) }
      | none => v.fill cpu policy.walks la acc
  | .fetch loc, k =>
    if v.settled 0 0 && loc.all (v.settled · 1) then
      { v with status := .running entry (k (some (loc.map (Ram.get v.ram)))) }
    else { v with blocked := true }
  | .load loc, k =>
    let a := loc.headD 0
    let close := near v.queue a loc.length
    if !isRun a loc then { v with blocked := true }
    else if canLoad cfg.profile close loc then
      { v with status := .running entry (k (seen v.ram close a loc.length)) }
    else v.dequeue
  | .store kind bytes, k =>
    if policy.depth < v.queue.length then v.dequeue else
    { v with status := .running entry (k ()), queue := v.queue ++ [.of (.write kind bytes)]
             copies := marked v.copies kind fun _ => bytes.loc }
  | .rmw .lock loc f, k =>
    let a := loc.headD 0
    if !v.queue.isEmpty then v.dequeue
    else if isRun a loc then
      let old := seen v.ram [] a loc.length
      { v with status := .running entry (k old), ram := Ram.write v.ram (loc.place (f old))
               copies := marked v.copies .plain fun _ => loc }
    else { v with blocked := true }
  | .fence (.buffered .endString), k =>
    { v with status := .running entry (k ()), queue := v.queue ++ [.of (.fence .endString)] }
  -- A jump keeps the copies that non-temporal stores outdated. SDM 1 10.4.6.2.
  | .fence .discardRewritten, k =>
    { v with status := .running entry (k ())
             copies := v.copies.filter fun x => !x.rewritten || x.streamed }
  | .persist f, k => { v with status := .running entry (k ()), regs := f v.regs }
  | .virt (.isRam a), k => { v with status := .running entry (k (cfg.isRam a)) }
  | .virt (.notify _), k => { v with status := .running entry (k ()) }
  | _, _ => { v with blocked := true }

@[inline] def View.step (v : View cfg σ) (seed : UInt64) : View cfg σ :=
  if policy.drain != 0 && !v.queue.isEmpty && mix (seed + 1) % 1000 < policy.drain then
    v.dequeue
  else match v.status with
  | .ready => v.start i cpu
  | .running _ (.ret r) =>
    { v with regs := r, status := .ready, retired := v.retired + 1, small := false }
  | .running entry (.ask q k) => v.answer policy cpu seed entry q k
  | _ => { v with blocked := true }

/-- Also returns the fuel left. The view is passed by parts so that it is not allocated. -/
@[specialize] def burst (regs : Regs) (status : Status) (tlb : Tlb) (apic : Apic) (guest : GuestTlb) (ram : σ)
    (queue : List Slot) (copies : List Prefetched) (memo : Memo cfg) (retired : UInt64)
    (small blocked : Bool)
    (seed : UInt64) : (fuel : Nat) → View cfg σ × Nat
  | 0 => (⟨regs, status, tlb, apic, guest, ram, queue, copies, memo, retired, small, blocked⟩, 0)
  | fuel + 1 =>
    if blocked then
      (⟨regs, status, tlb, apic, guest, ram, queue, copies, memo, retired, small, true⟩, fuel + 1)
    else
      match View.step policy i cpu
        ⟨regs, status, tlb, apic, guest, ram, queue, copies, memo, retired, small, false⟩ seed with
      | ⟨regs, status, tlb, apic, guest, ram, queue, copies, memo, retired, small, blocked⟩ =>
        burst regs status tlb apic guest ram queue copies memo retired small blocked
          (seed + 0x9E3779B97F4A7C15) fuel

variable {policy i} {s : X86Machine n} {v : View cfg σ}

theorem Next.startSlowly (ready : v.status = .ready) : Next s i v (v.startSlowly (cfg.cpu i)) :=
  .alone (.start ready) rfl

theorem Next.startAt {a mapped} (ready : v.status = .ready)
    (ok : (plain v.regs && flatAt v.regs v.regs.rip && owesNothing v.regs v.apic) = true)
    (maps : ∀ size, v.regs.rip.toNat % 4096 + size ≤ 4096 → mapped size = true →
      Maps s i v v.regs.rip a size) : Next s i v (v.startAt i (cfg.cpu i) a mapped) := by
  unfold View.startAt
  dsimp only
  split
  next d hit =>
    split
    case isFalse => exact .startSlowly ready
    rename_i room
    have fits := (Option.filter_eq_some_iff.1 hit).2
    have fed := d.fed
    simp only [Decoded.fits, d.counted, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
    rw [fits.1.1.1, fits.1.1.2, fits.1.2] at fed
    exact .trans (.startSlowly ready) (isa_leads ok.1.1 fed (fetches
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (maps _ room.1.1 room.1.2) ok.1.2 fits.2 room.1.1)
      (reads room.2) ok.2
      fun _ _ => .alone (.answer rfl .readApic) rfl).next
  next =>
    split
    · exact .refl
    · exact .startSlowly ready

theorem Next.start (ready : v.status = .ready) : Next s i v (v.start i (cfg.cpu i)) := by
  unfold View.start
  split
  · exact .refl
  split
  case isFalse => exact .startSlowly ready
  rename_i ok
  split
  next found =>
    split
    next mapped =>
      exact .startAt ready ok fun _ room frame =>
        (held_sound found).maps mapped room (of_decide_eq_true frame)
    next => exact .startSlowly ready
  next =>
    split
    next found =>
      split
      · exact .startAt ready ok fun _ _ spans => (pair_sound found).maps spans
      · exact .startSlowly ready
    next => exact .startSlowly ready

theorem marked_eq (copies kind loc) :
    marked copies kind loc = copies.map (·.note kind (loc ())) := by
  cases copies <;> rfl

theorem Next.answer {seed entry q k} (asking : v.status = .running entry (.ask q k)) :
    Next s i v (v.answer policy (cfg.cpu i) seed entry q k) := by
  have quiet {a} (h : Quiet s i v q a) : Next s i v { v with status := .running entry (k a) } := by
    have := h entry k
    rwa [← asking] at this
  unfold View.answer
  split
  · exact .alone (.answer asking (.any (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))))) rfl
  · exact .alone (.answer asking (.choice (Policy.admits_pick _ _))) rfl
  · split
    next h => exact quiet (held_sound h).quiet
    next =>
      split
      next h =>
        obtain ⟨_, found, h⟩ := Option.bind_eq_some_iff.1 h
        exact quiet ((pair_sound found).quiet h)
      next => exact .fill
  · split
    next h =>
      have ⟨keeps, h⟩ := Bool.and_eq_true_iff.1 h
      exact quiet (quiet_fetch (settled_keeps keeps) fun x m =>
        ⟨x, 1, List.all_eq_true.1 h x m, Nat.le_refl _, Nat.lt_succ_self _⟩)
    next => exact .refl
  · extract_lets a close
    split
    · exact .refl
    rename_i run
    have run := isRun_eq (by simpa using run)
    split
    next ok =>
      refine .access (.answer asking .load) rfl (.load _ ?_ ?_)
      · rw [Loc.place_loc, ← run]
        exact canLoad_near View.queue_eq (run.symm ▸ ok)
      · exact (Contents.holds_place rfl).2 ((seen_eq View.queue_eq rfl).trans (by rw [run]))
    next => exact .dequeue
  · split
    · exact .dequeue
    refine .access (.answer asking .store) rfl (.store ..) ?_
    simp [View.memory, Memory.enqueue, Memory.setBuffer, Memory.noteWrites, Memory.setPrefetched,
      set_set, get_set_self, marked_eq, entries, Slot.of]
  · extract_lets a old
    split
    · exact .dequeue
    rename_i empty
    split
    next run =>
      refine .access (.answer asking .rmw) rfl (.rmw _ _ ?_ ?_) ?_
      · simpa [Memory.canRmw, Memory.drained, View.queue_eq, entries] using empty
      · rw [Loc.oldBytes_change]
        exact (Contents.holds_place rfl).2 ((Ram.read_eq ..).trans (by rw [isRun_eq run]; rfl))
      · simp only [View.memory, Memory.land, Memory.overwrite, Memory.noteWrites,
          Memory.setPrefetched, Agent.isProcessor, BEq.rfl, Bool.and_self, if_true, set_set,
          get_set_self, marked_eq, Ram.write_eq, Loc.newBytes_change]
        simp [RmwKind.noticed, Loc.change, Function.comp_def]
    next => exact .refl
  · refine .access (.answer asking .fence) rfl (.buffered _) ?_
    simp [View.memory, Memory.enqueue, Memory.setBuffer, set_set, get_set_self, entries, Slot.of]
  · refine .access (.answer asking .fence) rfl .discardRewritten ?_
    simp [View.memory, Memory.dropRewritten, Memory.setPrefetched, set_set, get_set_self]
  · exact .alone (.answer asking .persist) rfl
  · exact .alone (e := .tau) (.answer asking (.virt (q := .isRam _))) rfl
  · exact .alone (e := .tau) (.answer asking (.virt (q := .notify _))) rfl
  · exact .refl

theorem Next.step {seed} : Next s i v (v.step policy i (cfg.cpu i) seed) := by
  unfold View.step
  split
  · exact .dequeue
  split
  next h => exact .start h
  next h => exact .alone (.commit h) rfl
  next h => exact .answer h
  next => exact .refl

theorem Next.burst (seed fuel) : Next s i v (burst policy i (cfg.cpu i) v.regs v.status v.tlb v.apic
    v.guest v.ram v.queue v.copies v.memo v.retired v.small v.blocked seed fuel).1 := by
  induction fuel generalizing v seed with
  | zero => exact .refl
  | succ fuel ih =>
    unfold Fast.burst
    split
    · exact .refl
    · exact .trans (.step (v := { v with blocked := false })) (ih _)

structure Advanced (cfg : Config n) (σ : Type) where
  state : State n σ
  memo : Memo cfg
  /-- Not zero if the next step of the processor is for the interpreter. -/
  left : Nat
  retired : UInt64

/-- Up to `fuel` steps of processor `i`. The memo must not be empty. -/
@[specialize] def advance (policy : Policy) (i : Fin n) (fuel : Nat) (seed : UInt64)
    (s : State n σ) (memo : Memo cfg) : Advanced cfg σ :=
  if (s.cores.get i).readAhead.isSome then ⟨s, memo, 1, 0⟩ else
  let ⟨cores, ⟨ram, queue, copies⟩, platform⟩ := s
  let (c, a) := (cores.get i, Agent.processor i)
  let (v, left) := burst policy i (cfg.cpu i) c.regs c.status c.tlb c.apic c.guestTlb ram
    ((queue.get a).map .of) (copies.get a) memo 0
    (c.status matches .running _ (.ask (.any _) _)) false seed fuel
  ⟨⟨cores.set i v.core, ⟨v.ram, queue.set a (entries v.queue), copies.set a v.copies⟩, platform⟩,
   v.memo, left + v.blocked.toNat, v.retired⟩

theorem advance_reaches (policy : Policy) (i : Fin n) (fuel seed) (s : State n σ)
    (memo : Memo cfg) : s.Reaches cfg (advance policy i fuel seed s memo).state := by
  unfold advance
  split
  · exact .start
  next none =>
  have : (s.cores.get i).readAhead = .none := by simpa using none
  refine Lts.Reachable.trans ?_
    (Next.burst (s := s.machine) (v := ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩) seed fuel)
  simp only [View.machine, View.memory, State.machine, entries_of, set_get, View.core, ← this]
  erw [set_get s.cores, set_get s.mem.prefetched]
  exact .start

end X86.Fast
