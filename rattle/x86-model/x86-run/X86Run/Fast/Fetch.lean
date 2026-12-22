-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Chip.Claim
import X86.Proofs.Bare
import X86.Proofs.Monad

/-! Fetching a whole instruction: what the cycle becomes once every byte has been answered. -/
namespace X86.Fast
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

def codeAccess (r : Regs) : Access :=
  ⟨.execute, if r.inUserMode then .user else .supervisor r.systemFlags.ac, r.addressWidth⟩

/-- The code segment maps this offset to itself. -/
def flatAt (r : Regs) (la : Bits 64) : Bool :=
  Segmentation.canonical r la && !Segmentation.lassViolation r (codeAccess r) la 1 &&
    (r.in64BitMode || (r.cs.base == 0#64 && r.cs.contains 0 (2 ^ 32 - 1) && la.toNat < 2 ^ 32))

/-- The bytes can be fetched from `la` on. -/
def Fetches (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) (r : Regs) (la : Bits 64) :
    List Byte → Prop
  | [] => True
  | b :: rest =>
    flatAt r la = true ∧
      (∃ a, ok (.translate la (codeAccess r)) (.ok a) ∧ code (a, b)) ∧
      Fetches ok code r (la + 1#64) rest

/-- Bytes that are `code` can be fetched together. -/
def Reads (ok : (q : Req) → q.Ans → Prop) (code : PAddr × Byte → Prop) : Prop :=
  ∀ block : Bytes, (∀ y ∈ block, code y) → ok (.fetch block.loc) (some (block.map (·.2)))

variable {code : PAddr × Byte → Prop} {held : Bytes}

theorem wrap64 (x : Bits 64) : Size32Up.wrap .b64 x = x := by simp [Size32Up.wrap, Bits.zext]

theorem nextByte_leads {env r b a} (flat : flatAt r r.rip = true)
    (found : ok (.translate r.rip (codeAccess r)) (.ok a))
    (reads : Reads ok code) (new : ∀ y ∈ (a, b) :: held, code y) :
    ∃ block, (∀ y ∈ block, code y) ∧ Leads ok (nextByte held env r)
      (.ret (some (b, block), { r with rip := r.rip + 1#64 })) := by
  have ⟨reached, mode⟩ := Bool.and_eq_true_iff.1 flat
  have ⟨canonical, allowed⟩ := Bool.and_eq_true_iff.1 reached
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at mode
  have range : Segmentation.canonicalRange r r.rip 1 = true := by
    simp [Segmentation.canonicalRange, Segmentation.lastByte, canonical]
  have wrap : r.addressWidth.wrap r.rip = r.rip := by
    unfold Regs.addressWidth
    split
    · exact wrap64 _
    next h =>
      have := (mode.resolve_left h).2
      simp only [Size32Up.wrap, Bits.zext, BitVec.toNat_eq, BitVec.toNat_setWidth, Bits.toNat,
        Size32Up.size, Size.bits] at *
      omega
  have start : Segmentation.start r .cs r.rip = r.rip := by
    rcases mode with h | h <;> simp [Segmentation.start, wrap, h, Segmentation.longModeBase, Regs.segment]
  have segment : Segmentation.linear r .cs r.rip 1 .execute = .ret r.rip := by
    unfold Segmentation.linear
    split
    · simp [Segmentation.flat, Segmentation.checked, start, range]
    next h =>
      have ⟨⟨_, whole⟩, low⟩ := mode.resolve_left fun long => h (beq_iff_eq.1 long)
      have : r.cs.contains r.rip.toNat r.rip.toNat = true := by
        unfold Segment.contains at *
        split at whole <;> simp at * <;> omega
      simp [Segmentation.segmented, Prog.showsIf, Regs.segment, this, Segment.allows, start, bind,
        pure, Prog.bind]
  have e : linearAddress .cs r.rip 1 .execute env r = .ret (r.rip, r) := by
    simp [linearAddress, bind, pure, regs, lift, Prog.bind, segment, when]
  have access : programAccess .execute env r = .ret (codeAccess r, r) := rfl
  have half : checkLass .cs r.rip 1 .execute env r = .ret ((), r) := by
    simp only [checkLass, bind, regs, Prog.bind, access, Bool.not_eq_true' _ ▸ allowed]
    rfl
  rw [← wrap] at found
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
    (fed : p.run bytes = some i) (h : Fetches ok code r la bytes)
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
      have ⟨_, new, first⟩ := nextByte_leads (env := env) (r := { r with rip := la }) c x reads
        (List.forall_mem_cons.2 ⟨y, old⟩)
      rw [fetch]
      exact .bind first (ih fed h new)
    | _ => cases fed

/-- Nothing to check before the fetch. -/
def plain (r : Regs) : Bool :=
  r.interruptShadow == .none && r.debug.dr7.enables == 0#8 && !r.trapPending &&
    !r.systemFlags.vip && !r.efer.uaie && !r.virt.injected.isSome

def apxOn (r : Regs) : Bool := r.cr4.osxsave && r.xcr0.apx

def finish (i : Instr) (env : Env) (x : Unit × Regs) : Prog Regs :=
  if x.2.systemFlags.tf || env.start.systemFlags.tf then
    (singleStep i env.start env x.2).bind fun y => .ret y.2
  else .ret x.2

def advanced (r : Regs) (rip : Bits 64) : Regs :=
  if r.systemFlags.rf then { r with rip := rip, systemFlags.rf := false }
  else { r with rip := rip }

/-- The cycle after its fetch. -/
@[inline] def afterFetch (run : Instr → Sem Unit) (cpu : CpuModel) (r : Regs) (i : Instr)
    (length : Bits 64) : Prog Regs :=
  (run i ⟨cpu, r⟩ (advanced r (r.addressWidth.wrap (r.rip + length)))).bind (finish i ⟨cpu, r⟩)

theorem unwatched {d : Debug} {w} (off : d.dr7.enables = 0#8) (kind : w ≠ .off) :
    d.watching w = [] := by
  simp [Debug.watching, Dr7.kind, off, Bits.lane, Bits.slice, Bits.zext, kind.symm]

theorem cycle_leads {run cpu r i bytes} (quiet : plain r = true)
    (fed : decodeBytes ⟨cpu, r.mode, apxOn r, false⟩ bytes = some i)
    (h : Fetches ok code r r.rip bytes) (reads : Reads ok code)
    {finish' : Regs → Option Instr → Sem Unit}
    (runs : ∀ start, finish' start (some i) = i.runWithTrapsAs start (run i)) :
    Leads ok ((cycleWith finish' fun _ _ _ => true).run cpu r)
      (afterFetch run cpu r i (Bits.ofNat 64 bytes.length)) := by
  simp only [plain, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at quiet
  obtain ⟨⟨⟨⟨⟨shadow, off⟩, touched⟩, vip⟩, untagged⟩, -⟩ := quiet
  have parser : dialectOf r ⟨cpu, r⟩ r = .ret (⟨cpu, r.mode, apxOn r, false⟩, r) := by
    simp [dialectOf, untagged, apxOn, bind, pure, X86.Sem.cpu, Prog.bind]
  have before : beforeFetch r ⟨cpu, r⟩ r = .ret ((), r) := by
    simp [beforeFetch, checkBreakpoints, memoryBreakpoint, codeBreakpoint, bind, pure, regs,
      dropUndefined, codeHits, breakpoints, comparedSlots, off,
      showsIf, quirkIf, hitsAt, X86.Sem.cpu,
      Prog.bind, unwatched off, when, shadow, touched, raiseIf, virtualInterruptDue, vip,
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
  have wide (v : Bits 64) : Regs.addressWidth { r with rip := v } = r.addressWidth := rfl
  have watch (v : Bits 64) :
      watchingAccesses i.trapChoice (run i) ⟨cpu, r⟩ (advanced r v) =
        run i ⟨cpu, r⟩ (advanced r v) := by
    have idle (w) (kind : w ≠ .off) : (advanced r v).debug.watching w = [] := by
      rw [← same]; exact unwatched off kind
    have none : (advanced r v).debug.dr7.enables = 0#8 := by rw [← same]; exact off
    have : activeBreakpoints ⟨cpu, r⟩ (advanced r v) = .ret (⟨[], [], []⟩, advanced r v) := by
      simp [activeBreakpoints, breakpoints, comparedSlots, showsIf, quirkIf, none,
        bind, pure, regs, X86.Sem.cpu, Prog.bind, idle]
    simp only [watchingAccesses, bind, this, Prog.bind]
    rfl
  simp only [cycleWith, Sem.run, bind, regs, parser, Prog.bind, before,
    Prog.bind_assoc]
  refine .bind (fetch_leads fed h reads nofun) ?_
  simp only [runs, Instr.runWithTrapsAs, bind, Prog.bind_assoc, modifyRegs, Prog.bind,
    wide, same, watch, last]
  exact .refl _

/-- Nothing is owed to a guest or its host before the instruction. -/
def owesNothing (r : Regs) (a : Apic) : Bool :=
  match r.virt.mode with
  | .vmxGuest g =>
    !g.awaitsNmiWindow r && !g.beforeInterrupt r a.preemptionTimer && a.preemptionTimer != .expired &&
      g.deepWait.isNone && !g.vmcs.has .instructionTimeout && g.timeout.isNone
  | .svmGuest g => !g.owesEvent && !g.nmiDue r && !g.interruptDue r && !(r.mode == .wideV86)
  | _ => true

/-- Requests that guest mode only passes on. -/
def passes : Req → Bool
  | .translate _ _ | .fetch _ | .readApic => true
  | _ => false

theorem Fetches.passes {r la bytes} (h : Fetches ok code r la bytes) :
    Fetches (fun q a => ok q a ∧ passes q = true) code r la bytes := by
  induction bytes generalizing la with
  | nil => trivial
  | cons _ _ ih => exact have ⟨x, ⟨_, y, z⟩, h⟩ := h; ⟨x, ⟨_, ⟨y, rfl⟩, z⟩, ih h⟩

theorem regs_bind {k : Regs → Sem α} {env r} : (regs >>= k) env r = k r env r := rfl

theorem bind_apply {m : Sem α} {k : α → Sem β} {env r} :
    (m >>= k) env r = (m env r).bind fun x => k x.1 env x.2 := rfl

theorem supervise_leads {t u d env r a} {f : _ → Prog α} (calm : owesNothing r a = true)
    (h : Leads (fun q a => ok q a ∧ passes q = true) t u) :
    Leads ok ((Virt.supervise d t env r).bind f) ((Virt.supervise d u env r).bind f) := by
  induction h with
  | refl => exact .refl _
  | @ask q k a _ x _ ih =>
    have idle : Virt.onRequest d q env r = .ret ((), r) ∧
        d.after q = d ∧ Virt.savedAfter r q = r := by
      have := x.2
      unfold passes at this
      rw [Virt.onRequest, Virt.byGuest, regs_bind]
      split at this <;> cases this <;> cases r.virt.mode <;> exact ⟨rfl, rfl, rfl⟩
    have plain : Virt.answer q env r = ask q env r := by
      unfold Virt.answer
      split
      · rw [regs_bind]
        unfold owesNothing at calm
        cases o : r.virt.mode <;> simp only [o, Bool.and_eq_true, Bool.not_eq_true'] at calm ⊢
        simp only [VmxGuest.translate, Option.isNone_iff_eq_none.1 calm.2]
        rfl
      · rfl
    rw [Virt.supervise, bind_apply, idle.1, idle.2.1, Prog.bind, bind_apply, plain]
    refine .ask x.1 ?_
    show Leads ok ((Virt.supervise d (k a) env (Virt.savedAfter r q)).bind f) _
    rwa [idle.2.2]

theorem started_eq {m env r a} (calm : owesNothing r a = true) :
    Virt.started none m env r = Virt.supervised none m env r := by
  unfold owesNothing at calm
  rw [Virt.started, bind_apply, Virt.whenVmx, Virt.byGuest, regs_bind]
  cases o : r.virt.mode <;> simp only [o, Bool.and_eq_true, Bool.not_eq_true'] at calm ⊢
  case vmxGuest => rw [VmxGuest.startTimeout, regs_bind, calm.1.2]; rfl
  all_goals rfl

theorem boundary_leads {m : Sem Unit} {env} {r : Regs} {a u} {f : _ → Prog α}
    (idle : owesNothing r a = true) (apic : ok .readApic a)
    (h : Leads ok ((m env r).bind f) u) : Leads ok ((Virt.boundary none m env r).bind f) u := by
  unfold owesNothing at idle
  rw [Virt.boundary, Virt.byGuest, regs_bind]
  cases o : r.virt.mode <;> simp only [o] at idle ⊢
  case vmxGuest g =>
    simp only [VmxGuest.beforeInterrupt, VmxGuest.beforeNmi, VmxGuest.beforeTimer,
      VmxGuest.beforeInit, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, bne,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at idle
    rw [VmxGuest.boundary, if_neg (by simp [idle]), regs_bind]
    simp only [idle, Bool.false_eq_true, if_false]
    show Leads ok (((g.exitIfDue >>= fun _ => m) env r).bind f) u
    rw [bind_apply, VmxGuest.exitIfDue, regs_bind]
    simp only [VmxGuest.expired, idle, Bool.and_false, Bool.false_and]
    cases g.vmcs.has .preemption
    · exact h
    · refine .ask apic ?_
      simp only [Prog.bind, pure, idle]
      exact h
  case svmGuest g =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at idle
    rw [SvmGuest.boundary, regs_bind]
    simp only [idle, Bool.false_eq_true, if_false]
    exact h
  all_goals exact h

def afterFullFetch (cpu : CpuModel) (r : Regs) (i : Instr) (length : Bits 64) : Prog Regs :=
  if r.runsPlainly then afterFetch Instr.run cpu r i length
  else if r.virt.inGuest then
    (Virt.supervise (.start .active) (afterFetch Virt.run cpu r i length)).run cpu r
  else afterFetch Virt.run cpu r i length

theorem isa_leads {cpu} {r : Regs} {i bytes a} (quiet : plain r = true)
    (fed : decodeBytes ⟨cpu, r.mode, apxOn r, false⟩ bytes = some i)
    (h : Fetches ok code r r.rip bytes) (reads : Reads ok code)
    (idle : owesNothing r a = true) (apic : ok .readApic a) :
    Leads ok (x86Isa cpu r .instruction) (afterFullFetch cpu r i (Bits.ofNat 64 bytes.length)) := by
  have heard : r.mutesBreakpoints = false := by simp_all [plain, Regs.mutesBreakpoints]
  unfold afterFullFetch
  split
  next bare => rw [x86Isa_plain bare]; exact cycle_leads quiet fed h reads fun _ => rfl
  next other =>
    rw [x86Isa, isaWithin, if_neg other, show r.before .instruction = r from rfl]
    have loud (m : Sem Unit) : (Virt.muteBreakpoints >>= fun _ => m).run cpu r = m.run cpu r := by
      simp only [Sem.run, Virt.muteBreakpoints, bind, regs, Prog.bind, heard]
      rfl
    split
    · rw [Sem.run, Virt.asGuest, started_eq idle, Virt.supervised, bind_apply, Virt.forgetInjected, regs_bind,
        show r.virt.injected.isSome = false by simp_all [plain]]
      refine supervise_leads idle (boundary_leads idle ⟨apic, rfl⟩ ?_)
      simp only [Virt.afresh, bind, X86.Sem.cpu, regs, lift, modifyRegs, Prog.bind, Prog.bind_assoc,
        Prog.bind_done]
      exact (congrArg (Leads _ · _) (loud _)).mpr
        (cycle_leads quiet fed h.passes (fun b x => ⟨reads b x, rfl⟩) fun _ => rfl)
    · exact (congrArg (Leads _ · _) (loud _)).mpr (cycle_leads quiet fed h reads fun _ => rfl)

end X86.Fast
