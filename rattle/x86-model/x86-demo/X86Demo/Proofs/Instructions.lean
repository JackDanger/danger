-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Holds
public import X86Demo.ProofInfra.Proofs.Insn
public import X86Demo.ProofInfra.Proofs.Linear

/-! Rules for the instructions that `X86Demo.ProofInfra.Proofs.Insn` lacks. -/

@[expose] public section
namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs} {g src : Gpr}

/-! ## Registers -/

/-- The instruction sets `g` to `value` of the registers, and may change the flags. -/
def Sets (i : Instr) (g : Gpr) (value : Table Gpr U64 → U64) : Prop :=
  ∀ (s : WpEnv) a x Q,
    (∀ f, Q { a.set g (value a.gpr) with flags := f } x.mem) → s.Computes i a x Q

theorem Runs.undefine {u n operands flags Q} (k : ∀ f, Q () { r with flags := f } x) :
    s.Runs (Sem.undefine u (n := n) operands flags) r x Q := by
  refine .bind ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine .bind (.done rfl (.bind (.done rfl ?_)))
    generalize Flags.ofBits _ = own
    induction flags generalizing r with
    | nil => exact k _
    | cons _ _ ih => exact ih (r := { r with flags := _ }) k
  · show s.Runs (Sem.forM _ flags) r x Q
    induction flags generalizing r with
    | nil => exact k _
    | cons _ _ ih => exact ⟨trivial, fun _ _ => ih (r := { r with flags := _ }) k⟩

theorem Sets.movImm {v} : Sets (.move (.mov .b64 (.reg (.low g) (.imm v)))) g fun _ => v := by
  rintro _ _ _ _ k r _ rfl
  exact ⟨rfl, _, rfl, k _⟩

theorem Sets.mov : Sets (movReg g src) g (·.get src) :=
  fun _ _ _ _ k => .movReg (k _)

theorem Sets.neg :
    Sets (.arithmetic (.unary .neg .b64 (.inPlace (.reg (.low g))) .set)) g (-·.get g) := by
  rintro _ _ _ _ k r _ rfl
  exact ⟨rfl, _, rfl, k _⟩

theorem Sets.not : Sets (.arithmetic (.not .b64 (.inPlace (.reg (.low g))))) g (~~~·.get g) := by
  rintro _ _ _ _ k r _ rfl
  exact ⟨rfl, _, rfl, k _⟩

theorem Sets.alu (op) : Sets (alu op .b64 g src) g fun t => op.apply (t.get g) (t.get src) := by
  rintro _ _ _ _ k r _ rfl
  cases op
  case add | sub => exact ⟨rfl, _, rfl, k _⟩
  all_goals
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, k _⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _⟩⟩

theorem low_product (a b : U64) : Bits.slice (Sign.product .signed a b) 0 64 = a * b := by
  simp only [Bits.slice, Sign.product, Sign.extend, Bits.sext, Bits.zext, BitVec.ushiftRight_zero]
  rw [BitVec.setWidth_mul _ _ (by omega)]
  congr 1 <;> (ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega)

theorem Sets.imul : Sets (.arithmetic (.imul .b64 (.inPlace g) (.reg (.low src)) .set)) g
    fun t => t.get g * t.get src := by
  rintro _ _ _ _ k r _ rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.bind (.done rfl
    (.undefine fun _ => ?_))))))))
  simp only [← low_product] at k
  exact ⟨rfl, _, rfl, k _⟩

theorem Computes.divTen {n Q} (small : n < 2 ^ 64) (rax : a.gpr.get .rax = .ofNat 64 n)
    (rdx : a.gpr.get .rdx = 0#64) (rcx : a.gpr.get .rcx = 10#64)
    (k : ∀ f, Q { (a.set .rax (.ofNat 64 (n / 10))).set .rdx (.ofNat 64 (n % 10)) with flags := f }
      x.mem) :
    s.Computes (.arithmetic (.div .unsigned .b64 (.reg (.low .rcx)) .set)) a x Q := by
  rintro r _ rfl
  refine .bind (.done rfl ?_)
  have wide : Bits.zext 129 (r.gpr.get .rdx ++ r.gpr.get .rax) = BitVec.ofNat 129 n := by
    rw [show r.gpr.get .rdx = _ from rdx, show r.gpr.get .rax = _ from rax]
    refine BitVec.eq_of_toNat_eq ?_
    rw [Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_append]
    simp
    omega
  have ten : Bits.zext 129 (r.gpr.get .rcx) = 10#129 := congrArg _ rcx
  have quotient : Bits.zext 64 (.ofNat 129 n / 10#129) = .ofNat 64 (n / 10) :=
    BitVec.eq_of_toNat_eq (by simp [Bits.zext]; omega)
  have remainder : Bits.zext 64 (.ofNat 129 n % 10#129) = .ofNat 64 (n % 10) :=
    BitVec.eq_of_toNat_eq (by simp [Bits.zext]; omega)
  have fits : Sign.overflows .unsigned 64 (.ofNat 129 n / 10#129) = false :=
    bne_eq_false_iff_eq.2 (BitVec.eq_of_toNat_eq (by simp [Sign.extend, Bits.zext]; omega))
  rw [← quotient, ← remainder, ← wide, ← ten] at k
  rw [← wide, ← ten] at fits
  have ok := Bool.or_eq_false_iff.2 ⟨congrArg (·.toNat == 0) rcx, fits⟩
  exact .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.done (when_false ok)
    (.bind (.done rfl (.bind (.done rfl (.undefine fun _ => ⟨rfl, _, rfl, k _⟩))))))))))))

/-! ## The stack -/

theorem length_toBytes (v : U64) : v.toBytes.length = 8 := rfl

theorem ofBytes_toBytes (v : U64) : Bits.ofBytes 64 v.toBytes = v :=
  Contents.read_write_place (Table.const 0#8) (loc := List.range 8) rfl List.nodup_range v

/-- Eight aligned bytes are in one page, and are accessed at once. -/
theorem Runs.slot {la : U64} {kind bytes Q} (o : Ordinary s.config r) (plain : Plain x.saved.user)
    (restarts : s.Restarts x) (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = 8) (aligned : la.toNat % 8 = 0) (low : la.toNat < 2 ^ 47)
    (k : ∀ loc, loc = s.space.loc kind la.toNat bytes.length → loc.length = 8 →
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) → Q loc r x) :
    s.Runs (Sem.locate .ss la 8 kind) r x Q := by
  have span : Span la 8 := ⟨by omega, by omega⟩
  have ⟨a, (found : s.space.lookup kind la.toNat = some a), _⟩ := held.at (k := 0) (by omega)
  refine .bind (.done (o.linearAligned (.flat rfl span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [Physical.locate, show min 8 (pageBytes - la.toNat % pageBytes) = 8 by unfold pageBytes; omega,
    if_pos (by rfl), Physical.locateLines, if_pos (leb_iff.2 (by unfold lineBytes; omega))]
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  refine .lift (.bind (.translate plain low found restarts (k _ ?_ rfl fun cpu => ?_)))
  · have next j (within : j < 8) : s.space.lookup kind (la.toNat + j) =
        some (m.frame * pageBytes + la.toNat % pageBytes + j) := by
      have page : (la.toNat + j) / pageBytes = la.toNat / pageBytes := by unfold pageBytes; omega
      rw [AddressSpace.lookup, page, mapped, Option.map_some]
      exact congrArg some (by unfold pageBytes PAddr; omega)
    simp [size, AddressSpace.loc, List.range'_succ, Nat.add_assoc, next, found]
  · have whole : Physical.within 8 (m.frame * pageBytes + la.toNat % pageBytes) 8 = true :=
      leb_iff.2 (by unfold pageBytes; omega)
    simp [Physical.tears, Physical.tearing, List.range'_succ, whole]
    rfl

theorem permits_loc {space : AddressSpace} {kind la size} :
    space.Permits kind (space.loc kind la size) :=
  fun _ inside => (AddressSpace.mem_loc inside).elim fun _ found => ⟨_, found.2⟩

theorem stackOffset {env d} (o : Ordinary s.config r) :
    Sem.stackOffset d env r = .ret (r.gpr.get .rsp + d, r) := by
  refine bind_done rfl ?_
  rw [show Sem.stackBits r = 64 by simp [Sem.stackBits, o.long]]
  simp [pure, Bits.zext, Bits.slice]

theorem moveStack {env d} (o : Ordinary s.config r) : Sem.moveStack d env r =
    .ret ((), { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + d) }) := by
  refine bind_done rfl (bind_done rfl ?_)
  rw [show Sem.stackBits r = 64 by simp [Sem.stackBits, o.long]]
  simp [Bits.splice, Bits.zext, Bits.slice, ← BitVec.xor_assoc]
  rfl

variable {sp v : U64} (plain : Plain x.saved.user) (restarts : s.Restarts x)
  (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
include plain restarts aligned low

theorem Runs.storeSlot {old Q} (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q () r { x with mem := s.space.store x.mem sp.toNat v.toBytes }) :
    s.Runs (Sem.locate .ss sp 8 .write) r x fun loc r y => s.Runs (Sem.store loc v) r y Q := by
  refine .slot o plain restarts held size aligned low fun loc here eight whole => ?_
  refine .bind (.done rfl (.lift ?_))
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, eight]
  have places : (loc.place v).loc = _ := (loc.place_loc v).trans here
  rw [AddressSpace.store, length_toBytes, ← size, ← here, ← zip] at k
  rw [Physical.store, Physical.split, whole]
  exact ⟨(places ▸ permits_loc :), (places ▸ held.writes :), k⟩

theorem Runs.loadSlot {Q} (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes) (k : Q v r x) :
    s.Runs (Sem.locate .ss sp 8 .read) r x fun loc r y => s.Runs (Sem.load 64 loc) r y Q := by
  refine .slot o plain restarts held rfl aligned low fun loc here eight whole => ?_
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.load, Physical.split, whole]
  refine ⟨trivial, .inl ⟨here ▸ permits_loc, fun seen same => ?_⟩⟩
  have value : v = 0#64 ||| Bits.zext 64 (seen.read (8 * loc.length) loc) <<< 0 := by
    rw [Contents.read, eight, here, held.seen same, ofBytes_toBytes]
    simp [Bits.zext]
  rwa [value] at k

theorem Computes.push {old Q} (rsp : a.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q (a.set .rsp sp) (s.space.store x.mem sp.toNat (a.gpr.get g).toBytes)) :
    s.Computes (.stack (.push .b64 (.reg (.low g)))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  obtain rfl : r.gpr.get .rsp + -8#64 = sp := by
    rw [show r.gpr.get .rsp = _ from rsp, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  refine .bind (.done rfl (.bind (.bind (.done (stackOffset o) ?_))))
  refine .mono (.storeSlot plain restarts aligned low o held size ?_) fun _ _ _ => .bind
  exact .done (moveStack o) ⟨rfl, _, rfl, k⟩

theorem Computes.pop {Q} (rsp : a.gpr.get .rsp = sp)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q ((a.set .rsp (sp + 8#64)).set g v) x.mem) :
    s.Computes (.stack (.pop .b64 (.reg (.low g)))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  subst rsp
  refine .bind (.bind (.done (stackOffset o) (.bind ?_)))
  rw [BitVec.add_zero]
  refine .mono (.loadSlot plain restarts aligned low o held ?_) fun _ _ _ => .bind
  exact .bind (.done (moveStack o) ⟨rfl, _, rfl, k⟩)

end X86.User.WpEnv
