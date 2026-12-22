-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Execve.Loaded
public import X86User.Proofs.Fair
public import X86User.Proofs.Plain
public import X86Demo.ProofInfra.Proofs.Calls
public import X86Demo.ProofInfra.Proofs.Linear

/-! A program whose every state steps follows its plan. -/

@[expose] public section
namespace X86.User
open Linux
open Insn Sem
variable {σ ω : Type} {h : UserConfig} {r : Regs}

theorem upper_half {a : U64} (high : a.field 47 17 = 0x1FFFF) : 2 ^ 64 - 2 ^ 47 ≤ a.toNat := by
  simp only [Bits.field, Bits.slice, Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Bits.toNat] at high ⊢
  omega

theorem masked_tf (mask : U64) (off : r.systemFlags.tf = false) :
    (SystemFlags.ofBits (r.rflags &&& mask)).tf = false := by
  simp [SystemFlags.ofBits, Regs.rflags, Flags.toBits, SystemFlags.toBits, Bits.ofFlags, off,
    Bits.setBit, Bits.splice, Bits.slice, Bits.zext, Bits.bit, Bits.ofBool]

theorem RestoreKept.same : ∀ x, RestoreKept x x
  | none => trivial
  | some _ => .inr ⟨_, rfl, fun _ => id⟩

/-- The registers on entry to the kernel. -/
def kernelEntry (r : Regs) (ssp : U64) (t : Tracker) (line : Loc) : Regs :=
  { r with
    gpr := (r.gpr.set .rcx r.rip).set .r11 r.rflags, rip := r.lstar, cpl := 0#2
    flags := .ofBits (r.rflags &&& ~~~r.fmask), systemFlags := .ofBits (r.rflags &&& ~~~r.fmask)
    cs := .flatCode64 { r.star.kernel with rpl := 0#2 } 0#2
    ss := .flatData (r.star.kernel.plus 1#13) 0#2, ssp := ssp, monitored := line
    cet.kernel.tracker := t }

theorem Ordinary.called (o : Ordinary h r) {n ssp t line} :
    SyscallEntry r (kernelEntry { r with user := User.fetched r.user n } ssp t line) :=
  ⟨rfl, ⟨(congrArg (fun x : HiddenRegs => { x with monitored := line }) o.hidden :), rfl⟩,
    rfl, rfl, rfl, o.user.data, rfl, rfl, rfl⟩

theorem WpEnv.Runs.systemCall {s : WpEnv} {x Q} (o : Ordinary s.config r)
    (k : ∀ ssp t line, Q () (kernelEntry r ssp t line) x) : s.Runs execSyscall r x Q := by
  have enabled := o.system.syscall
  have long := o.system.longMode
  have entry := o.system.lstar
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at enabled long entry
  have canonical := canonical_high (r := r) (upper_half entry.1)
  have shadow : r.shadowEnabled = false := by
    simp [Regs.shadowEnabled, o.enforcement, CetControl.ofBits, Bits.bit]
  have checked : checkFastTarget r.lstar s.env r = .ret ((), r) :=
    bind_done rfl (when_done (bind_done (o.linearCode canonical) rfl))
  have tracked ssp line :
      s.Runs (setTracker .waiting) (kernelEntry r ssp r.cet.kernel.tracker line) x Q :=
    .bind (.done rfl (.when (fun _ => k _ _ _) fun _ => k _ _ _))
  have ⟨line, noted⟩ :
      ∃ line, noteFarTransfer s.env r = .ret ((), { r with monitored := line }) := by
    cases ends : s.env.cpu.hasQuirk .farTransferEndsMonitor
    · exact ⟨_, bind_done rfl (when_false ends)⟩
    · exact ⟨[], bind_done rfl (ends ▸ rfl)⟩
  refine .bind (.done rfl ?_)
  rw [enabled.1, enabled.2, long.1.1.2]
  refine .bind (.done rfl (.bind (.done o.dropHeldHits (.bind (.done rfl ?_)))))
  rw [stackBits, o.long, if_pos rfl]
  refine .bind (.done checked ?_)
  rw [canonical]
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.bind (.done rfl ?_))))))))
  rw [widenFrom, o.long]
  refine .bind (.bind (.done rfl ?_))
  rw [o.long]
  refine .done (bind_done noted rfl) (.done rfl (.bind ?_))
  rw [enterShadowFast, Regs.shadowActive, shadow]
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.when (fun _ => ?_) fun _ => ?_))))))
  all_goals exact tracked _ _

namespace Linux
variable {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}
  {p : Program σ} {x : σ} {v : View interface State} {subset : InstrSet}

theorem Program.again {u} (now : (p.plan i).Inv x u v) : Resumed ((p.plan i).After x true) u v :=
  fun _ => .inr ⟨rfl, { now.1 with }, now.2⟩

theorem Program.retire {y : InstrState} (user : r.inUserMode = true)
    (kept : CommitsInModel y.saved r true)
    (after : (p.plan i).After x false r.user { v with mem := y.mem }) :
    (p.plan i).Done f p.scope.linux W goal i x v r y := by
  rw [Spec.Done, user]
  exact ⟨kept, after⟩

theorem Program.follows (valid : f.Valid) (quiet : W.Passive)
    (steps : ∀ x a v, p.At x a v → p.Steps subset h f W goal i x a v) :
    Refines (isaWithin subset) h f p.scope.linux W goal i (p.plan i) where
  valid := valid
  quiet := quiet
  answers := answerExists
  calm _ _ _ now := now.2.1.calm
  current _ _ _ now := switchTo_alone now.2.1.stores.2
  interrupt _ _ _ now := paging_wp rfl (interrupt_wp now.2.1 (again now))
  instruction x r v j now mode settled := by
    rw [isaWithin_plain mode.1.runsPlainly]
    let raised := (p.plan i).Raised f p.scope.linux W goal i x v
    let s : WpEnv := ⟨h, v.kernel.space, f, raised, h.cfg.cpu j, r⟩
    have o : Ordinary h r := ⟨now.1, mode.1, settled⟩
    have restarts : s.Restarts ⟨r, v.mem, false⟩ := fun _ _ cause granted =>
      paging_wp rfl
        (pageFault_wp (cause := cause) now.2.1 (Option.some_get granted).symm (again now))
    have cycle {bytes insn next Q} (code : Fetches subset h f (intRegs r.user) v bytes insn next) :=
      WpEnv.Wp.cycle (s := s) (Q := Q) (code.inSubset _ o rfl) rfl o rfl code.low code.code
        (code.decodes j) restarts
    cases steps x _ v now.2.2 with
    | compute fetches computes =>
      refine cycle fetches ?_
      refine (computes _ _ r o rfl restarts _ (o.fetched _) (fetches.next ▸ rfl)).mono ?_
      rintro _ _ ⟨_, m, _⟩ ⟨rfl, b, rfl, y, next, there⟩
      exact ⟨now.1.noStep, retire o.inUser
        ⟨rfl, ⟨settled, .same _⟩, ⟨rfl, rfl, now.1.data⟩, ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
        (.inl ⟨y, next, { now.1 with }, now.2.1, there⟩)⟩
    | call fetches stay =>
      cases fetches.next
      refine cycle fetches ?_
      refine .systemCall (o.fetched _) fun _ _ _ => ⟨masked_tf _ now.1.noStep, o.called, ?_⟩
      exact paging_wp rfl (stay _ _ _ { now.1 with } now.2.1 rfl)

theorem EntryRegs.plain {entry u} (e : EntryRegs entry u) : Plain u :=
  ⟨e.cs ▸ rfl, e.systemFlags ▸ rfl, e.systemFlags ▸ rfl, e.pkru, e.data.1,
    e.data.2.1 ▸ by decide⟩

/-- An instruction in code that starts at `base`. -/
theorem Fetches.inCode {a : IntRegs} {base code insn}
    (held : PointsTo v.kernel.space f v.mem .execute base code) (offset length : Nat)
    (rip : a.rip = Bits.ofNat 64 (base + offset)) (inside : offset + length ≤ code.length)
    (low : base + code.length < 2 ^ 47)
    (decodes : ∀ cpu, Decodes cpu ((code.drop offset).take length) insn)
    (within : ∀ r, Ordinary h r → intRegs r.user = a →
      subset r ((code.drop offset).take length) (some insn)) :
    Fetches subset h f a v ((code.drop offset).take length) insn
      (Bits.ofNat 64 (base + offset + length)) := by
  have address : a.rip.toNat = base + offset := rip ▸ Nat.mod_eq_of_lt (by omega)
  have size : ((code.drop offset).take length).length = length :=
    List.length_take_of_le (List.length_drop ▸ by omega)
  refine ⟨address ▸ (held.drop offset).take length, by omega, fun _ => decodes _, ?_, within⟩
  rw [size, rip]
  exact (BitVec.ofNat_add ..).symm

/-! ## System calls -/

variable {a : IntRegs} {next fd start count : U64} {code bytes : List Byte}

/-- The registers after a call: RCX and R11 are lost. -/
structure Returns (a : IntRegs) (next result : U64) (b : IntRegs) : Prop where
  rip : b.rip = next
  rax : b.gpr.get .rax = result
  kept : ∀ {g v}, a.gpr.get g = v → [.rax, .rcx, .r11].contains g = false → b.gpr.get g = v

theorem Program.back {u rcx r11 result} (plain : Plain u) (idle : v.kernel.Plain i)
    (entry : intRegs u = { (a.set .rcx rcx).set .r11 r11 with rip := next })
    (after : ∀ b, Returns a next result b → p.After x b v) :
    Resumed ((p.plan i).After x false) (returned u result) v := by
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  have ⟨y, step, there⟩ := after (intRegs (returned u result))
    ⟨congrArg IntRegs.rip entry, rfl, fun _ _ => by
      simp_all [intRegs, IntRegs.set, returned, Table.get_set']⟩
  exact fun _ => .inl ⟨y, step, { plain with }, idle, there⟩

theorem Transfer.call {u number rcx r11} (t : Transfer a.gpr number fd start count)
    (entry : intRegs u = { (a.set .rcx rcx).set .r11 r11 with rip := next }) :
    Transfer u.gpr number fd start count := by
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  exact gpr ▸ t.entered rcx r11

theorem Program.Steps.exit (fetches : Fetches subset h f a v code (.far .syscall) next)
    (number : a.gpr.get .rax = 231#64)
    (post : goal.post v.trace (.exited ((a.gpr.get .rdi).slice 0 8))) :
    p.Steps subset h f W goal i x a v := by
  refine .call fetches fun u rcx r11 _ idle entry => ?_
  have gpr : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  exact exitGroup_wp idle (gpr ▸ number) (gpr ▸ post)

theorem Program.Steps.write (fetches : Fetches subset h f a v code (.far .syscall) next)
    (t : Transfer a.gpr 1#64 fd start count) (one : 1#64 = fd)
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (size : count.toNat = bytes.length)
    (exchange : Exchange W goal i (.syscall .write [.value fd, .input bytes, .value count] false)
      (Sent bytes.length) v fun reply after =>
        (∀ number, reply.signal = some number → goal.post after.trace (.killed number)) ∧
        ∀ pending b, Returns a next reply.result b → p.After x b (holding after pending)) :
    p.Steps subset h f W goal i x a v :=
  .call fetches fun _ _ _ plain idle entry => write_wp (t.call entry) idle (one ▸ idle.output)
    buffer size
    { exchange with
      answered := fun reply sent allowed => (exchange.answered reply sent allowed).imp_right
        (.imp_right fun after _ idle => back plain idle entry (after _)) }

end Linux
end X86.User
