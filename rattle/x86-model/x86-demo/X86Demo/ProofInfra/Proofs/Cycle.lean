-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Bytes
public import X86Demo.ProofInfra.Proofs.Rules

/-! Fetching, decoding and the checks around an instruction. -/

@[expose] public section
namespace X86.User
open Decode Sem
variable {h : UserConfig} {r : Regs} {env : Env}

theorem bind_done {α β : Type} {m : Sem α} {g : α → Sem β} {a r' t}
    (first : m env r = .ret (a, r')) (rest : g a env r' = t) : (m >>= g) env r = t :=
  (congrArg (Prog.bind · _) first).trans rest

theorem when_false {b m} (no : b = false) : when b m env r = .ret ((), r) := no ▸ rfl

theorem when_done {b m} (quiet : m env r = .ret ((), r)) : when b m env r = .ret ((), r) := by
  cases b
  · rfl
  · exact quiet

/-! ## The mode -/

theorem Ordinary.mode (o : Ordinary h r) : r.mode = .long64 := by
  have long := o.system.longMode
  simp only [Bool.and_eq_true] at long
  simp only [Regs.mode, o.system.cr0, o.user.code, long.1.1.2, Bool.not_true, Bool.and_false]
  rfl

theorem Ordinary.long (o : Ordinary h r) : r.in64BitMode = true := congrArg Mode.is64Bit o.mode

theorem Ordinary.width (o : Ordinary h r) : r.addressWidth =
    .b64 := by simp [Regs.addressWidth, o.long]

theorem Ordinary.inUser (o : Ordinary h r) : r.inUserMode = true := by
  simp [Regs.inUserMode, o.system.ring3]

theorem Ordinary.enforcement (o : Ordinary h r) : r.cetControl = .ofBits 0#64 := by
  simp [Regs.cetControl, o.inUser, o.system.noCet]

theorem Ordinary.unwatched (o : Ordinary h r) {w} (on : w ≠ .off) : r.debug.watching w = [] := by
  have off i : r.debug.dr7.kind i = .off := by
    simp [Dr7.kind, o.system.noBreakpoints, Bits.lane, Bits.slice, Bits.zext]
  simp [Debug.watching, off, Ne.symm on]

theorem Ordinary.setRip (o : Ordinary h r) (rip : U64) : Ordinary h { r with rip := rip } :=
  ⟨{ o.user with }, o.system, o.hidden⟩

theorem wrap64 (a : U64) : Size32Up.wrap .b64 a = a := by simp [Size32Up.wrap, Bits.zext]

theorem Ordinary.fetched (o : Ordinary h r) (n) : Ordinary h { r with user := fetched r.user n } :=
  ⟨{ o.user with }, o.system, o.hidden⟩

theorem Ordinary.afterFetch (o : Ordinary h r) (n) :
    modifyRegs (fun r => { r with rip := r.addressWidth.wrap r.rip, interruptShadow := .none
                                  systemFlags.rf := false })
      env { r with rip := r.rip + Bits.ofNat 64 n } =
    .ret ((), { r with user := User.fetched r.user n }) := by
  simp only [modifyRegs, (o.setRip _).width, wrap64]
  rw [show InterruptShadow.none = r.interruptShadow by rw [o.hidden]; rfl]
  rfl

/-! ## Addresses in the lower half -/

theorem canonical_low {a : U64} (low : a.toNat < 2 ^ 47) : Segmentation.canonical r a = true := by
  have shifted k (le : 47 ≤ k) : a >>> k = 0#64 := BitVec.eq_of_toNat_eq
    (Nat.shiftRight_eq_zero _ _ (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by omega) le)))
  rw [Segmentation.canonical, canonicalAt, shifted]
  · rfl
  · unfold Cr4.linearBits
    split <;> omega

theorem msb_low {a : U64} (low : a.toNat < 2 ^ 47) : a.msb = false :=
  Nat.testBit_lt_two_pow (Nat.lt_trans low (by omega))

theorem Ordinary.programAccess (o : Ordinary h r) (kind) :
    Sem.programAccess kind env r = .ret (⟨kind, .user, .b64⟩, r) := by
  show Prog.ret (Access.mk _ (if r.inUserMode then _ else _) r.addressWidth, r) = _
  rw [o.inUser, o.width]
  rfl

theorem Ordinary.linearCode (o : Ordinary h r) {a : U64} (ok : Segmentation.canonical r a = true) :
    linearAddress .cs a 1 .execute env r = .ret (a, r) := by
  have found : Segmentation.linear r .cs a 1 .execute = .ret a := by
    simp [Segmentation.linear, o.mode, Segmentation.flat, Segmentation.start, o.long, o.width,
      wrap64, Segmentation.longModeBase, Segmentation.checked, Segmentation.canonicalRange,
      Segmentation.lastByte, ok]
  show Prog.bind (Prog.bind (Segmentation.linear r .cs a 1 .execute) _) _ = _
  rw [found]
  rfl

theorem Ordinary.checkSeparation (o : Ordinary h r) {a : U64} {size : Nat} (seg kind)
    (first : a.msb = false) (last : (a + Bits.ofNat 64 (size - 1)).msb = false) :
    checkLass seg a size kind env r = .ret ((), r) := by
  have near : Segmentation.lassViolation r ⟨kind, .user, .b64⟩ a size = false := by
    simp [Segmentation.lassViolation, Segmentation.wrongHalf, Access.isUser, first, last]
  exact bind_done (o.programAccess kind) (when_false near)

/-! ## Checks that pass -/

theorem Ordinary.breakpoints (o : Ordinary h r) {w} (on : w ≠ .off) :
    Sem.breakpoints w env r = .ret ([], r) := by
  simp [X86.Sem.breakpoints, comparedSlots, showsIf, quirkIf, bind, pure, regs, cpu, Prog.bind,
    o.system.noBreakpoints, o.unwatched on, Bits.zext]

theorem Ordinary.dropUndefined (o : Ordinary h r) : Sem.dropUndefined 0#4 env r =
    .ret (0#4, r) := by
  refine bind_done rfl ?_
  rw [o.unwatched (w := .code) nofun, o.unwatched (w := .port) nofun, ite_self, BitVec.zero_and]
  rfl

theorem Ordinary.codeBreakpoint (o : Ordinary h r) : Sem.codeBreakpoint env r = .ret ((), r) := by
  have none l : hitsAt [] l = 0#4 := rfl
  simp only [X86.Sem.codeBreakpoint, codeHits, bind, regs, Prog.bind,
    o.breakpoints (w := .code) nofun, none, o.dropUndefined, BitVec.zero_and]
  rfl

theorem Ordinary.dropHeldHits (o : Ordinary h r) : Sem.dropHeldHits env r = .ret ((), r) := by
  refine bind_done rfl (when_false ?_)
  rw [Regs.trapDue, o.hidden]
  exact congrArg (fun x => (x != 0#4 || false || false) && true) BitVec.zero_and

theorem Ordinary.beforeFetch (o : Ordinary h r) : X86.beforeFetch r env r = .ret ((), r) := by
  have shadow : (r.interruptShadow == .movSs) = false := by rw [o.hidden]; rfl
  have pending : r.trapPending = false := by rw [Regs.trapPending, o.hidden]; rfl
  have extensions := o.system.noExtensions
  simp only [Bool.or_eq_false_iff] at extensions
  have virtual : virtualInterruptDue r = false := by
    simp [virtualInterruptDue, extensions, o.long]
  refine bind_done (a := ()) (when_false (by rw [virtual]; rfl)) (bind_done rfl ?_)
  rw [shadow]
  exact bind_done (when_false pending) o.codeBreakpoint

theorem Ordinary.dialect (o : Ordinary h r) :
    dialectOf r env r = .ret (⟨env.cpu, .long64, r.cr4.osxsave && r.xcr0.apx, false⟩, r) := by
  have tags := o.system.noPointerMasking
  simp only [Bool.or_eq_false_iff] at tags
  simp only [dialectOf, tags.2, Bool.false_and, o.mode]
  rfl

theorem Ordinary.watching (o : Ordinary h r) (m) {d} : watchingAccesses d m env r = m env r := by
  simp only [watchingAccesses, activeBreakpoints, bind, regs, Prog.bind, pure,
    o.breakpoints (w := .memory) nofun, o.breakpoints (w := .port) nofun]
  rfl

theorem Ordinary.run (o : Ordinary h env.start) (i : Instr) : i.run env r = i.dispatch env r := by
  have landed : env.start.awaitsEndbranch = false := by
    simp [Regs.awaitsEndbranch, o.enforcement, CetControl.ofBits, Bits.bit]
  exact bind_done rfl (bind_done (when_done (m := checkEndbranch) (when_false landed)) rfl)

theorem singleStep_off {start : Regs} (i) (before : start.systemFlags.tf = false)
    (after : r.systemFlags.tf = false) : singleStep i start env r = .ret ((), r) := by
  simp only [singleStep, Instr.stepTrap, bind, regs, Prog.bind, before, after]
  rfl

/-! ## Fetching -/

namespace WpEnv
variable {s : WpEnv} {x : InstrState}

theorem Wp.translate {la : U64} {kind a Q} (saved : Plain x.saved.user) (low : la.toNat < 2 ^ 47)
    (found : s.space.lookup kind la.toNat = some a) (restarts : s.Restarts x) (k : Q a x) :
    s.Wp (Physical.translate la ⟨kind, .user, .b64⟩) x Q := by
  have shadow : Access.isShadow ⟨kind, .user, .b64⟩ = false := by
    cases kind <;> simp_all [AddressSpace.lookup, Mapping.allows, Access.isShadow]
  rw [Physical.translate, wrap64]
  refine ⟨?_, ?_, fun cause => restarts la _ cause (by rw [found]; rfl),
    fun _ beyond => nomatch found.symm.trans beyond.refused⟩
  · simp [Req.Modelled, shadow, saved.keys, canonical_low low, Access.isUser]
  · rw [AddressSpace.translate, found]
    exact k

/-- The bytes are code, and are in memory. -/
def Fetched (s : WpEnv) (x : InstrState) (held : Bytes) : Prop :=
  ∀ y ∈ held, s.space.Permits .execute [y.1] ∧ s.footprint.code y.1 ∧ x.mem.get y.1 = y.2

theorem Runs.nextByte {a held Q} (o : Ordinary s.config r) (saved : Plain x.saved.user)
    (low : r.rip.toNat < 2 ^ 47) (found : s.space.lookup .execute r.rip.toNat = some a)
    (code : s.footprint.code a) (restarts : s.Restarts x) (old : s.Fetched x held)
    (k : ∀ block, s.Fetched x block →
      Q (some (x.mem.get a, block)) { r with rip := r.rip + 1#64 } x) :
    s.Runs (X86.Decode.nextByte held) r x Q := by
  refine .bind (.done rfl (.bind (.bind (.done (o.linearCode (canonical_low low)) (.bind ?_)))))
  refine .done (o.checkSeparation _ _ (msb_low low) (by simpa using msb_low low)) (.bind ?_)
  refine .done (o.programAccess _) (.lift (.translate saved low found restarts ?_))
  have old : s.Fetched x (if Physical.aligned a 8 then [] else held) := by
    split
    · nofun
    · exact old
  generalize (if Physical.aligned a 8 then [] else held) = block at old ⊢
  have new : s.Fetched x ((a, x.mem.get a) :: block) :=
    List.forall_mem_cons.2 ⟨⟨List.forall_mem_singleton.2 ⟨_, found⟩, code, rfl⟩, old⟩
  have same : (Bytes.loc block).map x.mem.get = block.map (·.2) :=
    List.map_map.trans (List.map_congr_left fun y m => (old y m).2.2)
  have all : ∀ b ∈ Bytes.loc ((a, _) :: block), s.space.Permits .execute [b] ∧ s.footprint.code b :=
    List.forall_mem_map.2 fun y m => ⟨(new y m).1, (new y m).2.1⟩
  refine ⟨fun b m => (all b m).1 b (.head _), fun b m => (all b m).2, ?_⟩
  have next := k _ new
  rwa [← if_pos (c := ((Bytes.loc block).map x.mem.get == block.map (·.2)) = true) (e := none)
    (beq_iff_eq.2 same) (t := some _)] at next

theorem Runs.fetch {p : Parser Instr} {bytes seen held i Q allows} (parsed : p.run bytes = some i)
    (within : allows (seen ++ bytes) (some i) = true)
    (o : Ordinary s.config r) (saved : Plain x.saved.user)
      (low : r.rip.toNat + bytes.length ≤ 2 ^ 47)
    (code : PointsTo s.space s.footprint x.mem .execute r.rip.toNat bytes) (restarts : s.Restarts x)
    (old : s.Fetched x held)
    (k : Q (some i) { r with rip := r.rip + Bits.ofNat 64 bytes.length } x) :
    s.Runs (X86.Decode.fetch allows seen held p) r x Q := by
  induction bytes generalizing p r seen held with
  | nil =>
    cases p <;> cases parsed
    rw [X86.Decode.fetch, show allows seen _ = true by simpa using within]
    exact .done rfl (by simpa using k)
  | cons b rest ih =>
    cases p with
    | next =>
      obtain ⟨a, found, rfl, allowed⟩ := code.byte 0 b rfl
      rw [List.length_cons] at low k
      have next : (r.rip + 1#64).toNat = r.rip.toNat + 1 :=
        Nat.mod_eq_of_lt (show r.rip.toNat + 1 < 2 ^ 64 by omega)
      rw [X86.Decode.fetch]
      refine .bind (.nextByte o saved (by omega) found allowed restarts old fun _ new => ?_)
      refine ih parsed (by simpa using within) (o.setRip _) (next ▸ by omega)
        ⟨fun j b is => ?_⟩ new ?_
      · exact next ▸ Nat.add_right_comm .. ▸ code.byte (j + 1) b is
      · rwa [Bits.ofNat, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at k
    | _ => cases parsed

/-- An instruction cycle comes down to the meaning of the instruction. -/
theorem Wp.cycle {bytes i} {Q : Regs → InstrState → Prop} {subset : InstrSet}
    (within : subset r bytes (some i) = true) (start : s.env.start = r)
    (o : Ordinary s.config r) (saved : x.saved = r) (low : r.rip.toNat + bytes.length ≤ 2 ^ 47)
    (code : PointsTo s.space s.footprint x.mem .execute r.rip.toNat bytes)
    (decodes : Decodes s.env.cpu bytes i) (restarts : s.Restarts x)
    (k : s.Runs i.dispatch { r with user := fetched r.user bytes.length } x fun _ r y =>
      r.systemFlags.tf = false ∧ Q r y) :
    s.Wp ((cycleWithin subset).run s.env.cpu r) x Q := by
  have whole : s.Runs (cycleWithin subset) r x fun _ => Q := by
    refine .bind (.done rfl (.bind (.done o.beforeFetch (.bind (.done o.dialect (.bind ?_))))))
    refine .fetch (decodes _) within o (saved ▸ o.user) low code restarts nofun (.bind ?_)
    refine .done (o.afterFetch _) (.bind ?_)
    rw [Runs, (o.fetched _).watching, Ordinary.run (start ▸ o)]
    exact Wp.mono k fun _ _ ok => .done (singleStep_off i o.user.noStep ok.1) ok.2
  subst start
  exact Wp.bind whole

end WpEnv
end X86.User
