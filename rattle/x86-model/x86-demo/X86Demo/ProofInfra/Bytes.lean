-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Wp

/-! Memory by linear address. -/

@[expose] public section
namespace X86.User

def Footprint.allows (f : Footprint) (kind : AccessKind) (a : PAddr) : Prop :=
  match kind with
  | .read => f.stable a
  | .write => f.stable a ∧ f.writable a
  | .execute => f.code a
  | .shadowRead | .shadowWrite => False

/-- The bytes from `la` on are these, and the thread may use them for `kind`. -/
structure PointsTo (space : AddressSpace) (f : Footprint) (m : Contents) (kind : AccessKind)
    (la : Nat) (bytes : List Byte) : Prop where
  byte : ∀ k b, bytes[k]? = some b →
    ∃ a, space.lookup kind (la + k) = some a ∧ m.get a = b ∧ f.allows kind a

/-- No byte has two linear addresses. -/
def AddressSpace.Apart (space : AddressSpace) : Prop :=
  ∀ kind kind' la la' a, space.lookup kind la = some a → space.lookup kind' la' = some a →
    la = la'

def AddressSpace.loc (space : AddressSpace) (kind : AccessKind) (la size : Nat) : Loc :=
  (List.range' la size).filterMap (space.lookup kind)

/-- Memory after a store at `la`, if all its bytes are writable. -/
def AddressSpace.store (space : AddressSpace) (m : Contents) (la : Nat) (bytes : List Byte) :
    Contents :=
  m.write ((space.loc .write la bytes.length).zip bytes)

end X86.User
