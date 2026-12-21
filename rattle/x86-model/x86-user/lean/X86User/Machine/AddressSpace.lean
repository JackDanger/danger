-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Translation
public import X86User.Machine.Interface

/-! An address space: what the kernel has promised a process, which may be less than it has mapped.
A frame names a page of storage. It is the same whether the page is in memory, on disk or not yet
filled, so paging does not change the space. A kernel may give two pages the same frame. -/

@[expose] public section
namespace X86.User

structure Mapping where
  frame : Nat
  (readable writable executable : Bool)
  /-- An access that is not promised faults, or finds this frame or `frame`. -/
  lingers : Option Nat

/-- By page number. -/
abbrev AddressSpace := Table Nat (Option Mapping)

def Mapping.allows (m : Mapping) : AccessKind → Bool
  | .read => m.readable
  | .write => m.writable
  | .execute => m.executable
  | .shadowRead | .shadowWrite => false

def AddressSpace.lookup (space : AddressSpace) (kind : AccessKind) (la : Nat) : Option PAddr :=
  ((space.get (la / pageBytes)).filter (·.allows kind)).map fun m =>
    m.frame * pageBytes + la % pageBytes

/-- A promised access of this kind reaches each of these physical addresses. -/
def AddressSpace.Permits (space : AddressSpace) (kind : AccessKind) (loc : Loc) : Prop :=
  ∀ a, a ∈ loc → ∃ la, space.lookup kind la = some a

/-- The frame that lingers at a page. -/
abbrev AddressSpace.lingering (space : AddressSpace) (page : Nat) : Option Nat :=
  (space.get page).bind (·.lingers)

/-- A load where a frame lingers finds the page's own frame instead of a fault. Any refusal counts
as not present. -/
def AddressSpace.translate (space : AddressSpace) (la : U64) (acc : Access) : Translation :=
  let left := (space.get (la.toNat / pageBytes)).filter (·.lingers.isSome && acc.kind == .read)
  match space.lookup acc.kind la.toNat, left with
  | some a, _ => .ok a
  | none, some m => .ok (m.frame * pageBytes + la.toNat % pageBytes)
  | none, none => .pageFault .notPresent

/-- No promised access reaches the byte. -/
def AddressSpace.Unreachable (space : AddressSpace) (a : PAddr) : Prop :=
  ∀ kind la, space.lookup kind la ≠ some a

/-- Where an access that is not promised may lead: to the frame of its page, or out of the space,
and then to the frame that lingers there, if one does. -/
structure AddressSpace.MayMap (space : AddressSpace) (kind : AccessKind) (la : Nat) (a : PAddr) :
    Prop where
  refused : space.lookup kind la = none
  offset : a % pageBytes = la % pageBytes
  frame : (space.get (la / pageBytes)).map (·.frame) = some (a / pageBytes) ∨
    space.Unreachable a ∧ ∀ old, space.lingering (la / pageBytes) = some old → old = a / pageBytes

/-- Consecutive bytes, for one kind of access. -/
structure Buffer where
  start : U64
  size : Nat
  kind : AccessKind

abbrev Buffer.word32 (a : U64) (kind : AccessKind) : Buffer := ⟨a, 4, kind⟩

abbrev Buffer.forStore (a : U64) (bytes : List Byte) : Buffer := ⟨a, bytes.length, .write⟩

def Buffer.addresses (x : Buffer) (space : AddressSpace) : List (Option PAddr) :=
  (List.range' x.start.toNat x.size).map (space.lookup x.kind)

def Buffer.accessible (x : Buffer) (space : AddressSpace) : Bool :=
  (x.addresses space).all Option.isSome

def Buffer.loc (x : Buffer) (space : AddressSpace) : Loc := (x.addresses space).filterMap fun a => a

end X86.User
