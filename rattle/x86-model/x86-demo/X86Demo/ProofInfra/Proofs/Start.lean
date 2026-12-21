-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Execve.Loaded
public import X86User.Proofs.Tidy
public import X86Demo.ProofInfra.Proofs.Calls

/-! What the first thread of a loaded process owns and sees. -/

@[expose] public section
namespace X86.User
open Linux
variable {κ ω : Type} {space : AddressSpace} {kind : AccessKind} {la : Nat} {a : PAddr}

/-- A byte that can be executed but not written. -/
def AddressSpace.IsCode (space : AddressSpace) (a : PAddr) : Prop :=
  (∃ la, space.lookup .execute la = some a) ∧ ∀ la, space.lookup .write la ≠ some a

/-- The rights of a thread that is alone. -/
def AddressSpace.footprint (space : AddressSpace) : Footprint where
  stable _ := True
  writable a := ¬ space.IsCode a
  code := space.IsCode

theorem AddressSpace.footprint_valid : space.footprint.Valid :=
  fun _ code => ⟨trivial, fun other => other code⟩

def UserMachine.view (s : UserMachine interface κ) : View interface κ :=
  ⟨s.kernel, s.mem.contents, []⟩

theorem sees_initial {f : Footprint} {m : Contents} {i : Agent Nat} :
    Sees f (.initial m) i m where
  drained _ _ := rfl
  buffered := nofun
  same _ _ := rfl
  copies := nofun

theorem AddressSpace.mapping_of_address (found : space.lookup kind la = some a) :
    ∃ m, space.get (la / pageBytes) = some m ∧ m.frame * pageBytes + la % pageBytes = a :=
  have ⟨m, mapped, e⟩ := Option.map_eq_some_iff.1 found
  ⟨m, Option.eq_some_of_filter_eq_some mapped, e⟩

theorem AddressSpace.address_allowed {m : Mapping} (mapped : space.get (la / pageBytes) = some m)
    (allowed : m.allows kind = true) :
    space.lookup kind la = some (m.frame * pageBytes + la % pageBytes) := by
  rw [lookup, mapped, Option.filter_some, if_pos allowed]
  rfl

theorem AddressSpace.address_refused {m : Mapping} (mapped : space.get (la / pageBytes) = some m)
    (refused : m.allows kind = false) : space.lookup kind la = none := by
  rw [lookup, mapped, Option.filter_some, refused]
  rfl

theorem AddressSpace.allows_write (found : space.lookup .write la = some a) :
    space.footprint.allows .write a :=
  ⟨trivial, fun code => code.2 la found⟩

theorem AddressSpace.allows_execute (apart : space.Apart)
    (found : space.lookup .execute la = some a)
    (fixed : space.lookup .write la = none) : space.footprint.allows .execute a := by
  refine ⟨⟨la, found⟩, fun other written => ?_⟩
  cases apart _ _ _ _ _ found written
  cases fixed.symm.trans written

namespace Linux
variable {s : UserMachine interface State} {boot : Boot} {f : File} {e : Elf} {launch : Launch}
  {i : Option Image} {x : ProcessImage}

theorem WellFormed.spaceApart (w : WellFormed s) (alone : s.kernel.shared = .const false) :
    s.kernel.space.Apart := by
  intro kind kind' la la' a found found'
  have ⟨m, mapped, e⟩ := AddressSpace.mapping_of_address found
  have ⟨m', mapped', e'⟩ := AddressSpace.mapping_of_address found'
  have ⟨y, held, _⟩ := State.held mapped
  have ⟨y', held', _⟩ := State.held mapped'
  unfold pageBytes at *
  have page := (w.privateApart 0 0 _ _ y y' held held' (by omega)).resolve_right
    (by simp [alone])
  omega

/-- The accesses we use in a segment with these flags. Writable code is not run. -/
def usable (writable executable : Bool) : AccessKind → Bool
  | .read => true
  | .write => writable
  | .execute => executable && !writable
  | .shadowRead | .shadowWrite => false

theorem ProcessImage.MappedAs.address {writable executable : Bool}
    (grants : x.MappedAs la writable executable) (apart : x.pages.space.Apart)
    (use : usable writable executable kind = true) :
    ∃ a, x.pages.space.lookup kind la = some a ∧ x.pages.space.footprint.allows kind a := by
  have ⟨frame, mapped⟩ := grants
  have mapped : x.pages.space.get _ = _ := congrArg (Option.map _) mapped
  match kind with
  | .read => exact ⟨_, AddressSpace.address_allowed mapped use, trivial⟩
  | .write =>
    have found := AddressSpace.address_allowed (kind := .write) mapped use
    exact ⟨_, found, AddressSpace.allows_write found⟩
  | .execute =>
    have ⟨runs, fixed⟩ := Bool.and_eq_true_iff.1 use
    have found := AddressSpace.address_allowed (kind := .execute) mapped runs
    have refused := AddressSpace.address_refused (kind := .write) mapped (Bool.not_inj fixed)
    exact ⟨_, found, AddressSpace.allows_execute apart found refused⟩

theorem Launch.InterpreterFor.static (links : launch.InterpreterFor e i)
    (static : e.interpreter = none) :
    i = none := by
  cases i with
  | none => rfl
  | some _ => exact absurd links.1 (by simp [static])

namespace ProcessImage

theorem ready : (x.machine boot launch).threads.get 0 = .ready x.regs := rfl

theorem alone (y : Footprint) (w : ω) :
    Alone y ⟨x.machine boot launch, w, []⟩ 0 (x.machine boot launch).view where
  others _ other := Threads.get_past (Nat.pos_of_ne_zero other)
  kernel := rfl
  trace := rfl
  running := rfl
  mem := sees_initial

theorem inherited (n : Nat) : (x.state boot launch).Inherits 0 n := by
  unfold State.Inherits State.fdInfo
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem has {n} (given : n ∈ launch.descriptors) (small : n < 2 ^ 31) :
    (x.state boot launch).Has 0 n := by
  have live : (launch.descriptors.foldr (fun n t => t.set n FdState.live) (Table.const .free)).get n
      = .live := by
    generalize launch.descriptors = l at given
    induction given <;> simp_all [Table.get_set]
  simp [State.Has, State.since, State.fdState, state, FdTable.since, FdTable.of, FdTable.steady,
    FdTable.finish, Table.get_ofFn, live, FdState.unless, small, FdTable.mayBeClosed,
    FdTable.closers]

theorem plain (unfiltered : launch.seccomp.Passes .write ∧ launch.seccomp.Passes .exit_group)
    (output : 1 ∈ launch.descriptors) :
    (x.state boot launch).Plain 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun k => ?_, nofun, rfl, rfl, rfl, unfiltered, rfl, rfl,
    inherited, has output (by decide)⟩
  have actions : (x.state boot launch).actions = launch.actions := rfl
  simp only [State.disposition, actions, Launch.actions, Table.get_ofFn]
  cases sigismember _ k <;> repeat' split
  all_goals simp_all

theorem Valid.holds (l : x.Valid boot f launch) (apart : x.pages.space.Apart)
    (fixed : x.program.base = 0) {g : Elf.Segment} {bytes : List Byte}
    (member : g ∈ x.program.elf.segments) (readable : g.readable = true)
    (use : usable g.writable g.executable kind = true)
    (part : ∀ k b, bytes[k]? = some b →
      g.contains (la + k) = true ∧ g.byte x.program.file (la + k) = b) :
    PointsTo x.pages.space x.pages.space.footprint x.contents kind la bytes := by
  refine ⟨fun k b at_k => ?_⟩
  have ⟨covered, value⟩ := part k b at_k
  have ⟨_, mapped, held, _⟩ := l.segments g (la + k) member covered
  rw [fixed, Nat.zero_add] at mapped held
  rw [readable] at mapped
  have ⟨a, found, allowed⟩ := MappedAs.address ⟨_, mapped⟩ apart use
  have promised : x.pages.space.get _ = _ := congrArg (Option.map _) mapped
  have found' := AddressSpace.address_allowed (kind := .read) promised rfl
  cases AddressSpace.address_unique found found'
  exact ⟨_, found, held.trans value, allowed⟩

end ProcessImage
end Linux

/-! ## A file that is all code -/

variable {f : File} {k : Nat}

def codeSegment (f : File) : Elf.Segment := ⟨0x400000, f.size, 0, f.size, true, false, true⟩

theorem covers_offset {g : Elf.Segment} (within : k < g.memSize) : g.contains (g.addr + k) =
    true := by
  rw [Elf.Segment.contains, Bool.and_eq_true, leb_iff, ltb_iff, Elf.Segment.pageStart,
      Elf.Segment.pageEnd]
  unfold pageBytes
  exact ⟨by omega, by omega⟩

theorem code_byte (within : k < f.size) : (codeSegment f).byte f (0x400000 + k) = f.get k := by
  have filled : f.size ≠ 0 := by omega
  simp [Elf.Segment.byte, codeSegment, filled]

end X86.User
