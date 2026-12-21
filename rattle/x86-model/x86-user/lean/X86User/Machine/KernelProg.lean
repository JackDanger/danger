-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Regs
public import X86User.Machine.AddressSpace

/-! Kernel code denotes a tree of requests, as an instruction does: each request is one step, and
other threads run between steps. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ α β : Type}

/-- A new process, or a thread that starts in the kernel. -/
structure ForkChild (I : Interface) (κ : Type) where
  regs : UserRegs
  /-- It runs in the model. Otherwise it is part of the world. -/
  inModel : Bool
  /-- Frames below this are copied, each to the frame that is this far above it. -/
  copied : κ → Nat
  /-- The state with the child, given its thread and that distance. -/
  admit : (thread shift : Nat) → κ → Option κ
  /-- What the world is told, given the thread of a child in the model. -/
  notice : (thread : Option Nat) → κ → I.Notice

abbrev ForkChild.join (child : ForkChild I κ) (thread : Nat) (x : κ) : Option κ :=
  child.admit thread (child.copied x) x

/-- The requests of a kernel with state `κ`. -/
inductive KernelReq (I : Interface) (κ : Type)
  | choose (c : I.Choice)
  /-- The answer is the old state. -/
  | getModify (f : κ → κ)
  /-- Change the state by the frames in which the thread sees more than zeros. -/
  | scanNonzero (f : (used : Nat → Bool) → κ → κ)
  /-- Read a buffer. It is pinned until it is unpinned or the thread leaves the kernel. -/
  | pinRead (buffer : Buffer)
  /-- Pin a buffer without reading it. -/
  | pin (buffer : Buffer)
  /-- Pin data that others may write meanwhile, and read it if it is input. -/
  | pinLoose (buffer : Buffer)
  /-- Unpin what is not kept. -/
  | unpin (kept : Buffer → Bool)
  /-- Read a few bytes at once, with no pin, if they are within reach and no call may be filling
  them. The state comes with the answer. -/
  | peek (buffer : Buffer)
  /-- Load four bytes and change the state, in one step. -/
  | load (a : U64) (f : Bits 32 → κ → κ)
  /-- One atomic store. Pinned bytes may be stored in pieces instead (`KernelStep.copyOut`). -/
  | store (a : U64) (bytes : List Byte)
  /-- Change four bytes by a locked instruction, and the state. The answer has the old ones. -/
  | rmw (a : U64) (f : Bits 32 × κ → Bits 32 × κ)
  /-- Wait for the thread's stores to reach memory. -/
  | drain
  /-- Wait until another thread is outside an instruction and its stores have reached memory, as
  after interrupting it. -/
  | drainOther (thread : Nat)
  /-- Drain, then have these threads drop the code they fetched early from these frames. -/
  | flushCode (drops : κ → (thread frame : Nat) → Bool)
  /-- Wait until the state is `ready`. -/
  | block (ready : κ → Bool)
  /-- Start a thread, asleep until `hold` is true if there is one, and tell the world. The answer is
  false if it is not admitted. -/
  | spawn (notice : (thread : Nat) → I.Notice) (admit : (thread : Nat) → κ → Option κ)
      (child : UserRegs) (hold : Option (κ → Bool))
  /-- Make a child. The answer is as for `spawn`. -/
  | fork (child : ForkChild I κ)
  /-- Load another program and tell the world. The answer is the registers it starts with. -/
  | exec (g : I.Program) (notice : I.Notice)
  | notify (what : I.Notice)
  /-- Make a request and change the state, in one step. -/
  | send (q : I.Request) (f : κ → κ)
  /-- Wait for a reply that is admitted, which may change the state. Once the state is `ready` the
  wait is sure to end, perhaps without one. -/
  | receive (q : I.Request) (admit : I.Reply q → κ → Option κ) (ready : κ → Bool)

abbrev KernelReq.Ans : KernelReq I κ → Type
  | .choose c => I.Answer c
  | .getModify _ => κ
  | .pinRead _ | .pinLoose _ => List Byte
  | .peek _ => Option (List Byte) × κ
  | .load _ _ => Bits 32
  | .rmw _ _ => Bits 32 × κ
  | .spawn _ _ _ _ | .fork _ => Bool
  | .exec _ _ => UserRegs
  | .receive q _ _ => Option (I.Reply q)
  | .pin _ | .unpin _ | .store _ _ | .drain | .drainOther _ | .flushCode _ | .block _ => Unit
  | .scanNonzero _ | .notify _ | .send _ _ => Unit

/-- The bytes that a request uses. -/
def KernelReq.ranges : KernelReq I κ → List Buffer
  | .pinRead buffer | .pin buffer | .pinLoose buffer => [buffer]
  | .load a _ => [.word32 a .read]
  | .store a bytes => [.forStore a bytes]
  | .rmw a _ => [.word32 a .write]
  | _ => []

/-- The last step of a thread. -/
structure ThreadEnd (I : Interface) (κ : Type) where
  state : κ
  notice : Option I.Notice
  /-- With a status, every thread ends. -/
  status : Option I.Status

inductive KernelExit (I : Interface) (κ : Type)
  | thread (last : κ → ThreadEnd I κ)
  /-- A call fails with an error number. Nothing is claimed unless `attempt` catches it. -/
  | fail (error : Nat)
  /-- Nothing is claimed about what happens next. -/
  | unmodelled

/-- The free monad over `KernelReq`, with early exits. -/
inductive KernelProg (I : Interface) (κ α : Type)
  | ret (a : α)
  | exit (x : KernelExit I κ)
  | ask (q : KernelReq I κ) (k : q.Ans → KernelProg I κ α)

namespace KernelProg

def bind : KernelProg I κ α → (α → KernelProg I κ β) → KernelProg I κ β
  | .ret a, f => f a
  | .exit x, _ => .exit x
  | .ask q k, f => .ask q fun a => bind (k a) f

instance : Monad (KernelProg I κ) where
  pure := .ret
  bind := bind

/-- Return an error instead of failing with it. -/
def attempt : KernelProg I κ α → KernelProg I κ (OrError α)
  | .ret a => .ret (.ok a)
  | .exit (.fail error) => .ret (.error error)
  | .exit x => .exit x
  | .ask q k => .ask q fun a => attempt (k a)

/-- Replace each request by a computation. -/
def interpret (serve : (q : KernelReq I κ) → KernelProg I κ q.Ans) :
    KernelProg I κ α → KernelProg I κ α
  | .ret a => .ret a
  | .exit x => .exit x
  | .ask q k => do interpret serve (k (← serve q))

/-- The bytes the next step uses. -/
def ranges : KernelProg I κ UserRegs → List Buffer
  | .ask q _ => q.ranges
  | _ => []

end KernelProg
end X86.User
