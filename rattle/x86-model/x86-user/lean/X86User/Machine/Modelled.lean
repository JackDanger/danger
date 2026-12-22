-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Closed

/-! The states about which the model makes a claim. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type}

/-- The record of the last restore is gone, is from user code, or has at most lost components. -/
def RestoreKept (old : Option XrstorInfo) : Option XrstorInfo → Prop
  | none => True
  | some y => y.cpl = ring3 ∨ ∃ all, old = some { y with components := all } ∧
    ∀ k, y.components.bit k → all.bit k

/-- What only the kernel sets is kept, as are the FS and GS bases unless user code may write them.
The data segments are null. -/
structure PrivilegedUnchanged (saved r : Regs) : Prop where
  system : r.system = saved.system
  hidden : NothingPending r.hidden ∧ RestoreKept saved.xrstorInfo r.xrstorInfo
  segments : r.cs = saved.cs ∧ r.ss = saved.ss ∧ nullDataSegments r.user
  flags : r.systemFlags.vm = saved.systemFlags.vm ∧ r.systemFlags.ie = saved.systemFlags.ie ∧
    r.systemFlags.iopl = saved.systemFlags.iopl
  bases : r.cr4.fsgsbase = false → r.fs.base = saved.fs.base ∧ r.gs.base = saved.gs.base

/-- The requests of user code that the model covers. A fetch or write must still have its right.
Supervisor and shadow-stack accesses, enclaves and withdrawing rights to key 0 are left out. -/
def Req.Modelled (space : AddressSpace) (r : Regs) : Req → Prop
  | .translate la acc =>
    (acc.isUser && !acc.isShadow && r.pkru.slice 0 2 == 0#2 && Segmentation.canonical r la)
  | .fetch loc => space.Permits .execute loc
  | .store _ bytes => space.Permits .write bytes.loc
  | .rmw _ loc _ => space.Permits .write loc
  | .persist f => PrivilegedUnchanged r (f r)
  | .changeTlb v => v = .dropFailedWalks
  -- Only ENCLU reads this register in user mode.
  | .platform (.readMsr index) => index.toNat ≠ Insn.IntelMsr.featureControl
  | .platform .random | .platform .clock => True
  | .platform _ | .readApic | .writeApic _ | .translatePhysical _ _ | .virt _ => False
  | .any _ | .choice _ | .load _ | .fence _ => True

/-- INT3, INT 3 or IRET reads its table, under a kernel that intercepts this. -/
def Req.isEmulatedAccess (K : Kernel I κ) (x : κ) : Req → Bool
  | .translate la acc => (readsBreakpointGate la acc || readsUserCodeEntry la acc)
    && K.unpromised x acc.kind la == .emulated
  | _ => false

/-- An instruction stays in user code, or is SYSCALL. -/
def CommitsInModel (saved r : Regs) : (user : Bool) → Prop
  | true => PrivilegedUnchanged saved r
  | false => SyscallEntry saved r

/-- The next step of the thread is defined, the kernel uses only bytes within its reach, and
each pinned buffer still has the physical addresses it was pinned with. -/
def Thread.Modelled (K : Kernel I κ) (x : κ) (i : Nat) : Thread I κ → Prop
  | .absent | .ready _ | .running _ _ (.exit (.raise _)) => True
  | .running _ _ (.exit _) => False
  | .running r _ (.ask q _) => Req.Modelled (K.space x) r q ∨ Req.isEmulatedAccess K x q
  | .running saved _ (.ret r) => CommitsInModel saved r r.inUserMode
  | .inKernel _ (.exit (.fail _)) | .inKernel _ (.exit .unmodelled) => False
  | .inKernel pins (.ask (.choose c) _) => (∃ a, I.allows c a) ∧ pins.intact (K.reach x)
  | .inKernel pins (.ask (.exec g _) _) => (∃ y, K.Loads x i g y) ∧ pins.intact (K.reach x)
  | .inKernel pins rest => (rest.ranges.all (·.accessible (K.reach x)) && pins.intact (K.reach x))

variable (K : Kernel I κ) (W : World I ω)

/-- Each thread is modelled, and none races with the pinned buffers of another. -/
structure UserMachine.Modelled (s : UserMachine I κ) : Prop where
  threads : ∀ i, (s.threads.get i).Modelled K (s.seenBy K i).kernel i
  raceFree : ∀ i j junk, i ≠ j → (s.threads.get i).pinned.any (s.racesWith K j junk) = false

variable (s : Closed I κ ω)

/-- The world can give the replies it calls due, answer instructions, and take the steps it owes. -/
structure Closed.KeepsPromises : Prop where
  replies : ∀ i pins q admit ready k,
    s.threads.get i = .inKernel pins (.ask (.receive q admit ready) k) →
    ready (s.seenBy K i).kernel = false → W.willReply s.world i q →
    ∃ a x w, admit a (s.seenBy K i).kernel = some x ∧ W.Replies s.world i q a w
  samples : ∀ i r d (x : SampleSource) k,
    s.threads.get i = .running r d (.ask (.platform x.req) k) →
    ∃ a w, W.Samples s.world i x (x.value r a) w
  acts : ∀ task, s.status = none → W.willMove s.world task →
    ∃ a w, W.Moves s.world task a w ∧ a.all (s.accepts K)

/-- The processes are modelled, and the world keeps to its part. -/
structure Closed.Modelled : Prop where
  machine : s.machine.Modelled K
  /-- The world writes pinned bytes only under pins that yield. -/
  worldRaceFree : ∀ i task a w, W.Moves s.world task (some a) w → s.accepts K a →
    (s.threads.get i).pinned.any
      (fun x => !s.yields x && overlap x.loc (K.effectOf s.kernel a).writes.loc) = false
  /-- The world cannot leave the model. -/
  defined : ∀ task a w, s.status = none → W.Moves s.world task (some a) w → I.modelled a
  describes : ∀ i pins q admit ready k,
    s.threads.get i = .inKernel pins (.ask (.receive q admit ready) k) →
    W.describes s.world i q
  /-- It also describes whatever a call may find after a race. -/
  describesChange : ∀ i q input, s.disturbed i = some q →
    W.describes s.world i (I.changed q input)
  promises : s.KeepsPromises K W

end X86.User
