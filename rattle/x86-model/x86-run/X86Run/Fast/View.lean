-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Fast.Fetch
import X86Run.Fast.State

/-! The parts of a machine that one processor uses, laid out flat, and the steps they take. -/
namespace X86.Fast
variable {n : Nat}

structure Decoded (cfg : Config n) where
  core : Fin n
  mode : Mode
  apx : Bool
  bytes : List Byte
  instr : Instr
  length : Nat
  counted : length = bytes.length
  fed : decodeBytes ⟨cfg.cpu core, mode, apx, false⟩ bytes = some instr

abbrev Memo (cfg : Config n) := Array (Option (Decoded cfg))

structure View (cfg : Config n) (σ : Type) where
  regs : Regs
  status : Status
  tlb : Tlb
  apic : Apic
  guest : GuestTlb
  ram : σ
  queue : List Slot
  copies : List Prefetched
  memo : Memo cfg
  retired : UInt64
  /-- A choice was just offered, so the next choice may size a batch. -/
  small : Bool
  /-- The next step needs the interpreter. -/
  blocked : Bool

variable {cfg : Config n} {σ : Type} [Ram σ] (s : X86Machine n) (i : Fin n)

def View.core (v : View cfg σ) : Processor := ⟨⟨v.tlb, v.guest⟩, v.regs, v.status, v.apic, none⟩

@[inline] def View.memory (v : View cfg σ) : Memory (Fin n) :=
  ⟨Ram.contents v.ram, s.mem.buffer.set (.processor i) (entries v.queue),
    s.mem.prefetched.set (.processor i) v.copies⟩

/-- The machine `s` with processor `i` and memory taken from the view. -/
@[inline] def View.machine (v : View cfg σ) : X86Machine n :=
  ⟨s.processors.set i v.core, v.memory s i, s.platform⟩

def Next (v w : View cfg σ) : Prop := (system cfg).Reachable (v.machine s i) (w.machine s i)

variable {s i} {u v w : View cfg σ}

theorem View.queue_eq : (v.memory s i).buffer.get (.processor i) = entries v.queue :=
  get_set_self ..

theorem Next.refl : Next s i v v := .start

theorem Next.trans (h : Next s i u v) (k : Next s i v w) : Next s i u w := Lts.Reachable.trans h k

abbrev CoreStep (cfg : Config n) (i : Fin n) :=
  Processor.Step x86Isa cfg.profile (cfg.cpu i) cfg.isRam

theorem Next.core {e} (step : CoreStep cfg i v.core e w.core)
    (served : Machine.Serve cfg (x86Memory cfg.profile) (v.machine s i) i e
      { v.machine s i with mem := w.memory s i })
    (inside : internal (.processor i e) = true) : Next s i v w := by
  rw [← get_set_self s.processors i v.core] at step
  have := Machine.Step.processor (s := v.machine s i) step served
  simp only [View.machine, set_set] at this
  exact .step .start ⟨this, inside⟩

theorem Next.alone {e} (step : CoreStep cfg i v.core e w.core) (isLocal : e.isLocal = true)
    (same : w.memory s i = v.memory s i := by rfl) : Next s i v w :=
  .core step (same ▸ .alone isLocal) (by cases e <;> first | rfl | cases isLocal)

theorem Next.access {e x m} (step : CoreStep cfg i v.core e w.core) (access : e.access = some x)
    (served : (v.memory s i).Serve cfg.profile (.processor i) x m)
    (result : w.memory s i = m := by rfl) : Next s i v w :=
  .core step (.memory access (result ▸ served)) (by cases e <;> first | rfl | cases access)

/-- The oldest buffered entry leaves. -/
@[inline] def View.dequeue (v : View cfg σ) : View cfg σ :=
  match v.queue with
  | [] => { v with blocked := true }
  | e :: rest => { v with queue := rest, ram := Ram.write v.ram e.entry.bytes }

theorem Next.dequeue : Next s i v v.dequeue := by
  unfold View.dequeue
  split
  · exact .refl
  next e rest h =>
    have := Machine.Step.memory (isa := x86Isa) (cfg := cfg) (s := v.machine s i)
      (M := x86Memory cfg.profile) (a := .processor i)
      (Memory.Internal.propagate [] e.entry (entries rest) (View.queue_eq.trans (h ▸ rfl)) rfl)
    simp only [View.machine, View.memory, Agent.isProcessor, Memory.land_true, Memory.overwrite,
      Memory.setBuffer, set_set, ← Ram.write_eq] at this
    exact .step .start ⟨this, rfl⟩

theorem Next.evict (kept dropped rest : Tlb) :
    Next s i { v with tlb := kept ++ dropped ++ rest } { v with tlb := kept ++ rest } := by
  induction dropped with
  | nil => rw [List.append_nil]; exact .refl
  | cons x more ih =>
    refine .trans (.alone ?_ (e := .evict) rfl) ih
    rw [List.append_assoc, List.append_assoc]
    exact .evict (.host kept (more ++ rest) x rfl)

/-- The machine gives this answer and changes nothing else. -/
def Quiet (s : X86Machine n) (i : Fin n) (v : View cfg σ) (q : Req) (a : q.Ans) : Prop :=
  ∀ x k, Next s i { v with status := .running x (.ask q k) } { v with status := .running x (k a) }

theorem Leads.next {x t t'} (h : Leads (Quiet s i v) t t') :
    Next s i { v with status := .running x t } { v with status := .running x t' } := by
  induction h with
  | refl => exact .refl
  | ask x _ ih => exact (x ..).trans ih

end X86.Fast
