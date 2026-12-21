-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Interrupt
public import X86User.Machine.KernelProg

/-! The kernel as a specification. It must restart a fault on a promised page, `pin` a buffer before
a wide `store`, lose the registers that a stay in a real kernel loses, and `drain` before others
rely on its stores. Each thread must belong to one process, `viewOf` may only rearrange the state,
and `fork` and `exec` may fill only unused frames. A page `ahead` has a frame of its own, and keeps
it if use brings it in. A new thread gets an index never used before, so any limit on threads
is in the kernel's own state. -/

@[expose] public section
namespace X86.User

/-- What becomes of an access that the space does not promise. -/
inductive Unpromised
  /-- It is sure to fault. -/
  | faults
  /-- The model makes it fault, and the kernel does its work, though processors may allow it. -/
  | emulated
  /-- It may fault or succeed. -/
  | unspecified
  deriving DecidableEq

/-- Why a thread enters the kernel. -/
inductive KernelEntry
  | syscall
  | fault (e : Exception)
  | interrupt
  | signal
  /-- It is new, and was made by the request `fork`. -/
  | forked

/-- What an act of the world does. -/
structure ActionEffect (κ : Type) where
  /-- The bytes that it must find in memory, and those it leaves. -/
  (reads writes : Bytes)
  /-- The states that it may leave. There are none if the state is not as the act says. -/
  next : List κ

/-- A loaded program. The first `frames` frames of `contents` go to those from `firstFrame` on. -/
structure NewImage (κ : Type) where
  state : κ
  regs : UserRegs
  (firstFrame frames : Nat)
  contents : Contents

/-- A kernel with state `κ`. All but `viewOf` and `effectOf` take the state as a thread sees it. -/
structure Kernel (I : Interface) (κ : Type) where
  /-- The state as the thread sees it. -/
  viewOf : (thread : Nat) → κ → κ
  space : κ → AddressSpace
  /-- Pages outside the space that only requests of the kernel may use. -/
  ahead : κ → AddressSpace
  unpromised : κ → AccessKind → U64 → Unpromised
  /-- A load may find anything in the frame while no promised access reaches it. -/
  forgets : κ → (frame : Nat) → Bool
  /-- From the registers with which user code would go on to those with which it does. -/
  enter : (thread : Nat) → UserRegs → KernelEntry → KernelProg I κ UserRegs
  /-- The thread has a signal to take, or acts so. -/
  signalPending : κ → (thread : Nat) → Bool
  /-- The thread uses tile data without a fault. With `none`, each instruction may find either. -/
  hasTiles : κ → (thread : Nat) → Option Bool
  effectOf : κ → I.Act → ActionEffect κ
  /-- The ways to load the next program of a thread. -/
  Loads : κ → (thread : Nat) → I.Program → NewImage κ → Prop

/-- What the requests of the kernel may use. -/
def Kernel.reach {I : Interface} {κ : Type} (K : Kernel I κ) (x : κ) : AddressSpace :=
  .ofFn fun page => ((K.space x).get page).or ((K.ahead x).get page)

/-- An `unspecified` access may reach byte `a`. -/
def Kernel.MayReach {I : Interface} {κ : Type} (K : Kernel I κ) (x : κ) (kind : AccessKind)
    (la : U64) (a : PAddr) : Prop :=
  (K.space x).MayMap kind la.toNat a ∧ K.unpromised x kind la = .unspecified

end X86.User
