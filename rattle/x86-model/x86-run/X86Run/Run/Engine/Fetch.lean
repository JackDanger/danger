-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Machine.Entry
import X86.Proofs.Monad

/-! Fetching a whole instruction: what the cycle becomes once every byte has been answered. -/
namespace X86.User.Runner
open Decode Sem
variable {α β : Type}

/-- The first tree becomes the second by answers that satisfy `ok`. -/
inductive Leads (ok : (q : Req) → q.Ans → Prop) : Prog α → Prog α → Prop
  | refl (t) : Leads ok t t
  | ask {q k a t} (answer : ok q a) (rest : Leads ok (k a) t) : Leads ok (.ask q k) t

variable {ok : (q : Req) → q.Ans → Prop}

theorem Leads.bind {t : Prog α} {a} {f : α → Prog β} {u} (h : Leads ok t (.ret a))
    (next : Leads ok (f a) u) : Leads ok (t.bind f) u := by
  generalize e : Prog.ret a = d at h
  induction h with
  | refl => subst e; exact next
  | ask x _ ih => exact .ask x (ih e)

/-- The bytes can be fetched from `la` on, in the lower half of the addresses. -/
def Fetches (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) (la : Bits 64) :
    List Byte → Prop
  | [] => True
  | b :: rest =>
    la.toNat < 2 ^ 47 ∧
      (∃ a, ok (.translate la ⟨.execute, .user, .b64⟩) (.ok a) ∧ code (a, b)) ∧
      Fetches ok code (la + 1#64) rest

/-- Bytes that are `code` can be fetched together. -/
def Reads (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) : Prop :=
  ∀ block : Bytes, (∀ y ∈ block, code y) → ok (.fetch block.loc) (some (block.map (·.2)))

variable {code : PAddr × Byte → Prop} {held : Bytes}

theorem wrap64 (x : Bits 64) : Size32Up.wrap .b64 x = x := by simp [Size32Up.wrap, Bits.zext]

theorem nextByte_leads {env} {r : Regs} {b a} (user : r.inUserMode = true) (long : r.mode = .long64)
    (low : r.rip.toNat < 2 ^ 47) (found : ok (.translate r.rip ⟨.execute, .user, .b64⟩) (.ok a))
    (reads : Reads ok code) (new : ∀ y ∈ (a, b) :: held, code y) :
    ∃ block, (∀ y ∈ block, code y) ∧ Leads ok (nextByte held env r)
      (.ret (some (b, block), { r with rip := r.rip + 1#64 })) := by
  have wide : r.in64BitMode = true := beq_iff_eq.2 long
  have width : r.addressWidth = .b64 := if_pos wide
  have canonical : Segmentation.canonical r r.rip = true := by
    cases five : r.cr4.la57 <;>
      simp [Segmentation.canonical, Cr4.linearBits, five, BitVec.toNat_eq,
        Nat.shiftRight_eq_div_pow, Bits.toNat] at * <;> omega
  have e : linearAddress .cs r.rip 1 .execute env r = .ret (r.rip, r) := by
    simp [linearAddress, bind, pure, regs, lift, Prog.bind, when, Segmentation.linear, long,
      Segmentation.flat, Segmentation.checked, Segmentation.start, Segmentation.longModeBase,
      Segmentation.canonicalRange, Segmentation.lastByte, canonical, wide, width, wrap64]
  have access : programAccess .execute env r = .ret (⟨.execute, .user, .b64⟩, r) := by
    simp [programAccess, bind, pure, regs, Prog.bind, user, width]
  have sign : r.rip.msb = false := by
    simp only [Bits.msb, Bits.bit, ← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, Bits.toNat,
      decide_eq_false_iff_not] at *
    omega
  have half : checkLass .cs r.rip 1 .execute env r = .ret ((), r) := by
    simp [checkLass, bind, pure, regs, Prog.bind, access, Segmentation.lassViolation,
      Segmentation.lastByte, Segmentation.wrongHalf, Access.isUser, sign, when, raiseIf]
  rw [← wrap64 r.rip] at found
  have new : ∀ y ∈ (a, b) :: if Physical.aligned a 8 then [] else held, code y := by
    split
    · exact fun y m => new y (List.mem_singleton.1 m ▸ .head _)
    · exact new
  simp only [nextByte, locateCode, translateLinear, fetchCode, bind, regs, Prog.bind, e, access,
    half]
  refine ⟨_, new, .ask found (.ask (reads _ new) ?_)⟩
  simp only [Prog.bind, pure, modifyRegs, List.map_cons, List.drop_one, List.tail_cons, BEq.rfl]
  exact .refl _

theorem fetch_leads {env i} {bytes seen : List Byte} {p} {r : Regs} {la : Bits 64}
    (user : r.inUserMode = true) (long : r.mode = .long64) (fed : p.run bytes = some i)
    (h : Fetches ok code la bytes)
    (reads : Reads ok code) (old : ∀ y ∈ held, code y) :
    Leads ok (fetch (fun _ _ => true) seen held p env { r with rip := la })
      (.ret (some i, { r with rip := la + Bits.ofNat 64 bytes.length })) := by
  induction bytes generalizing seen held p la with
  | nil =>
    cases p <;> cases fed
    simp only [List.length_nil, BitVec.add_zero]
    exact .refl _
  | cons b rest ih =>
    cases p with
    | next k =>
      obtain ⟨c, ⟨a, x, y⟩, h⟩ := h
      have sum : la + Bits.ofNat 64 (rest.length + 1) = la + 1#64 + Bits.ofNat 64 rest.length := by
        rw [Nat.add_comm, Bits.ofNat, BitVec.ofNat_add, BitVec.add_assoc]
      rw [List.length_cons, sum]
      have ⟨_, new, first⟩ := nextByte_leads (env := env) (r := { r with rip := la }) user long c x
        reads (List.forall_mem_cons.2 ⟨y, old⟩)
      rw [fetch]
      exact .bind first (ih fed h new)
    | _ => cases fed

def dialect (cpu : CpuModel) (r : SystemRegs) : Dialect :=
  ⟨cpu, .long64, r.cr4.osxsave && r.xcr0.apx, false⟩

def finish (i : Instr) (env : Env) (x : Unit × Regs) : Prog Regs :=
  if x.2.systemFlags.tf || env.start.systemFlags.tf then
    (singleStep i env.start env x.2).bind fun y => .ret y.2
  else .ret x.2

def advanced (r : Regs) (rip : Bits 64) : Regs :=
  if r.systemFlags.rf then { r with rip := rip, systemFlags.rf := false }
  else { r with rip := rip }

/-- The cycle after its fetch. -/
def afterFetch (cpu : CpuModel) (r : Regs) (i : Instr) (length : Bits 64) : Prog Regs :=
  (i.run ⟨cpu, r⟩ (advanced r (r.rip + length))).bind (finish i ⟨cpu, r⟩)

theorem unwatched {d : Debug} {w} (off : d.dr7.enables = 0#8) (kind : w ≠ .off) :
    d.watching w = [] := by
  simp [Debug.watching, Dr7.kind, off, Bits.lane, Bits.slice, Bits.zext, kind.symm]

theorem cycle_leads {host : UserConfig} {cpu} {r : Regs} {i bytes}
    (mode : UserMode host r.system)
    (settled : NothingPending r.hidden) (size : r.cs.codeSize = .code64)
    (fed : decodeBytes (dialect cpu r.system) bytes = some i)
    (h : Fetches ok code r.rip bytes) (reads : Reads ok code) :
    Leads ok (instructionCycle.run cpu r) (afterFetch cpu r i (Bits.ofNat 64 bytes.length)) := by
  have off := mode.noBreakpoints
  have shadow : r.interruptShadow = .none := congrArg (·.interruptShadow) settled
  have touched : r.trapPending = false := by rw [Regs.trapPending, settled]; rfl
  have active : r.efer.lma = true := by have := mode.longMode; simp_all
  have long : r.mode = .long64 := by rw [Regs.mode, mode.cr0, active, size, Bool.and_comm]; rfl
  have untagged : r.efer.uaie = false := by have := mode.noPointerMasking; simp_all
  have vip : virtualInterruptDue r = false := by
    have := mode.noExtensions
    simp_all [virtualInterruptDue, Regs.in64BitMode, Mode.is64Bit]
  have parser : dialectOf r ⟨cpu, r⟩ r = .ret (dialect cpu r.system, r) := by
    simp [dialectOf, dialect, untagged, long, bind, pure, X86.Sem.cpu, Prog.bind]
  have before : beforeFetch r ⟨cpu, r⟩ r = .ret ((), r) := by
    simp [beforeFetch, checkBreakpoints, memoryBreakpoint, codeBreakpoint, bind, pure, regs,
      dropUndefined, codeHits, breakpoints, comparedSlots, off,
      showsIf, quirkIf, hitsAt, X86.Sem.cpu,
      Prog.bind, unwatched off, when, shadow, touched, raiseIf, vip,
      Bits.ofFlags]
  have last (x : Unit × Regs) :
      ((singleStep i r ⟨cpu, r⟩ x.2).bind fun y => .ret y.2) = finish i ⟨cpu, r⟩ x := by
    unfold finish
    split
    · rfl
    next h =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      have : i.stepTrap r ⟨cpu, r⟩ x.2 = .ret (false, x.2) := by
        simp only [Instr.stepTrap, bind, regs, Prog.bind]
        simp only [h.1, h.2]
        rfl
      simp [singleStep, bind, pure, regs, Prog.bind, this, when]
  have same (v : Bits 64) :
      { r with rip := v, interruptShadow := .none, systemFlags.rf := false } =
        advanced r v := by
    unfold advanced
    split
    · rw [← shadow]
    next rf => rw [← shadow, ← Bool.eq_false_iff.2 rf]
  have wide (v : Bits 64) : Regs.addressWidth { r with rip := v } =
      .b64 := if_pos (beq_iff_eq.2 long)
  have watch (v : Bits 64) :
      watchingAccesses i.trapChoice i.run ⟨cpu, r⟩ (advanced r v) =
        i.run ⟨cpu, r⟩ (advanced r v) := by
    have idle (w) (kind : w ≠ .off) : (advanced r v).debug.watching w = [] := by
      rw [← same]; exact unwatched off kind
    have none : (advanced r v).debug.dr7.enables = 0#8 := by rw [← same]; exact off
    have : activeBreakpoints ⟨cpu, r⟩ (advanced r v) = .ret (⟨[], [], []⟩, advanced r v) := by
      simp [activeBreakpoints, breakpoints, comparedSlots, showsIf, quirkIf, none,
            Bits.zext,
        bind, pure, regs, X86.Sem.cpu, Prog.bind, idle]
    simp only [watchingAccesses, bind, this, Prog.bind]
    rfl
  simp only [instructionCycle, cycleWithin, cycleWith, Sem.run, bind, regs, parser,
    Prog.bind, before,
    Prog.bind_assoc]
  refine .bind (fetch_leads (beq_iff_eq.2 mode.ring3) long fed h reads nofun) ?_
  simp only [runFetched, Instr.runWithTraps, Instr.runWithTrapsAs,
    bind, Prog.bind_assoc, modifyRegs, Prog.bind,
    wide, wrap64, same, watch, last]
  exact .refl _

end X86.User.Runner
