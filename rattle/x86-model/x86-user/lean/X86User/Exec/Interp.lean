-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Exec.Interp
public import X86User.Exec.Compiled

/-! An executable form of the steps of a process. A `UserMachineAction` resolves all the
nondeterminism of one step, and `next` checks it and computes the step. -/

@[expose] public section
namespace X86.User

/-- An answer for each kind of request of an instruction. -/
structure UserOracle where
  number : Nat
  flag : Bool
  code : Option (List Byte)
  register : Option U64

/-- An answer for each kind of step in the kernel. -/
structure KernelOracle (I : Interface) where
  choice : (c : I.Choice) → Option (I.Answer c)
  number : Nat
  reply : (q : I.Request) → Option (I.Reply q)
  pieces : Option (List BufferEntry)
  junk : Bytes

inductive UserMachineAction (lastCore : Nat) (I : Interface) (κ : Type)
  | start (i : Nat) (j : Fin (lastCore + 1)) (system : SystemRegs) (hidden : HiddenRegs)
  | execute (i : Nat) (x : UserOracle)
  | pageFault (i : Nat) (cause : PageFaultCause)
  | unpromised (i : Nat) (a : PAddr)
  | loadUnknown (i : Nat) (free : Loc) (v : Nat)
  | interrupt (i : Nat)
  | signal (i : Nat)
  | act (a : I.Act) (k : Nat) (hit : Loc)
  | contest (i j : Nat) (a : PAddr)
  | reread (i : Nat) (junk : Bytes)
  | kernel (i : Nat) (x : KernelOracle I)
  | exec (i : Nat) (y : NewImage κ)
  | propagate (i k : Nat)
  | repeatStore (i k : Nat)
  | prefetch (i : Nat) (la : Nat)
  | forget (i : Nat)
  | stutter

variable {I : Interface} {κ : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (s : UserMachine I κ)

/-- What `next` does not check: the registers the kernel supplies, what lies outside the space,
and new programs. -/
def UserMachineAction.Valid : UserMachineAction h.lastCore I κ → Prop
  | .start i _ system hidden =>
    ThreadMode h (K.hasTiles (s.seenBy K i).kernel i) system ∧ NothingPending hidden
  | .unpromised i a => ∀ r d la acc k, s.threads.get i = .running r d (.ask (.translate la acc) k) →
    K.MayReach (s.seenBy K i).kernel acc.kind la a
  | .loadUnknown i free _ => ∀ a, a ∈ free → (s.seenBy K i).Unknown K a
  | .exec i y => ∀ pins g x k, s.threads.get i = .inKernel pins (.ask (.exec g x) k) →
    K.Loads (s.seenBy K i).kernel i g y
  | _ => True

namespace Interp
variable (i : Nat)

def serve (e : MemEvent) : Option (Memory Nat) :=
  X86.Interp.serveMemory h.cfg.profile s.mem (.thread i) 0 e

def answerPlatform (x : UserOracle) : (q : PlatformReq) → Option q.Ans
  | .readMsr index => guardThen (h.admitsMsr index x.register) x.register
  | _ => none

def answer (r : Regs) (x : UserOracle) : (q : Req) → Option (q.Ans × Regs × Memory Nat)
  | .any bound => guardThen (x.number ≤ᵇ bound) (x.number, r, s.mem)
  | .choice d => guardThen ((h.cfg.profile d).admits x.flag) (x.flag, r, s.mem)
  | .translate la acc => some ((s.space K).translate la acc, r, s.mem)
  | .fetch loc => do
    pure (x.code, r, ← X86.Interp.serveFetch h.cfg.profile s.mem (.thread i) loc x.code x.number)
  | .load loc => do
    let v := Bits.ofNat (8 * loc.length) x.number
    pure (v, r, ← serve h s i (.load (loc.place v)))
  | .store kind bytes => do return ((), r, ← serve h s i (.store kind bytes))
  | .rmw who loc f => do
    let old := s.mem.contents.read (8 * loc.length) loc
    let v := Bits.ofNat (8 * loc.length) x.number
    let m ← serve h s i (.rmw who (loc.change old (f old)))
    guardThen (v == old || s.holdsUnpinned (loc.place v)) (v, r, m)
  | .fence f => do return ((), r, ← serve h s i (.fence f))
  | .persist f => some ((), f r, s.mem)
  | .changeTlb _ => some ((), r, s.mem)
  | .platform q => do return (← answerPlatform h x q, r, s.mem)
  | .readApic | .writeApic _ | .translatePhysical _ _ | .virt _ => none

def sample (r : Regs) (d : Bool) (x : SampleSource) (k : x.req.Ans → Prog Regs) (a : x.req.Ans) :
    StepLabel I × UserMachine I κ :=
  ((.progress i, some (.sample i x (x.value r a))), s.setThread i (.running r d (k a)))

def execute (saved : Regs) (d : Bool) (x : UserOracle) :
    Prog Regs → Option (StepLabel I × UserMachine I κ)
  | .ret r =>
    let call := Thread.entering K i (syscallContext saved r) .syscall
    some ((.commit i, none), s.setThread i (if r.inUserMode then .ready r.user else call))
  | .exit (.raise e) =>
    some ((if d then .delay i else .commit i, none),
          s.setThread i (.entering K i saved.user (.fault e)))
  | .exit _ => none
  | .ask (.platform .clock) k => some (sample s i saved d .tsc k x.number)
  | .ask (.platform .random) k => some (sample s i saved d .random k x.register)
  | .ask q k => do
    let y ← answer h K (s.seenBy K i) i saved x q
    pure ((.progress i, none), { s.setThread i (.running y.2.1 d (k y.1)) with mem := y.2.2 })

def spawn (notice : Nat → I.Notice) (child : Thread I κ) :
    (admitted : Option κ) → Bool × Option (Event I) × UserMachine I κ
  | none => (false, none, s)
  | some x =>
    let j := s.threads.length
    (true, some (.notice i (notice j)),
      { s.setThread j child with kernel := x, mem := s.mem.setPrefetched (.thread j) [] })

def fork (child : ForkChild I κ) (junk : Bytes) :
    (admitted : Option κ) → Option (Bool × Option (Event I) × UserMachine I κ)
  | none => some (false, none, s)
  | some x =>
    let j := s.threads.length
    guardThen (junk.loc.all s.pinnedForWrite.contains)
      (true, some (.notice i (child.notice (some j) s.kernel)),
        s.afterFork K child j x (s.mem.contents.write junk))

def answerKernel (x : KernelOracle I) :
    (q : KernelReq I κ) → Option (q.Ans × Option (Event I) × UserMachine I κ)
  | .choose y => do
    let a ← x.choice y
    guardThen (I.allows y a) (a, none, s)
  | .getModify f => some (s.kernel, none, { s with kernel := f s.kernel })
  | .scanNonzero f => some ((), none, { s with kernel := f (s.nonzero i) s.kernel })
  | .pinRead buffer => some ((s.loc K buffer).map (s.memView i).get, none, s)
  | .pinLoose buffer => some (s.input i x.junk [⟨buffer, s.loc K buffer, true⟩], none, s)
  | .pin _ | .unpin _ => some ((), none, s)
  | .peek buffer => some ((s.peek K i buffer, s.kernel), none, s)
  | .load a f => do
    let v := Bits.ofNat 32 x.number
    let _ ← serve h s i (.load ((s.loc K (.word32 a .read)).place v))
    pure (v, none, { s with kernel := f v s.kernel })
  | .store a bytes => do
    let loc := s.loc K (.forStore a bytes)
    pure ((), none, { s with mem := ← serve h s i (.store .plain (loc.zip bytes)) })
  | .rmw a f => do
    let old := Bits.ofNat 32 x.number
    let new := f (old, s.kernel)
    let m ← serve h s i (.rmw .lock ((s.loc K (.word32 a .write)).change old new.1))
    pure ((old, s.kernel), none, { s with kernel := new.2, mem := m })
  | .drain => guardThen (s.mem.drained (.thread i)) ((), none, s)
  | .drainOther thread => guardThen (s.drained thread) ((), none, s)
  | .flushCode drops =>
    guardThen (s.mem.drained (.thread i))
      ((), none, { s with mem := dropPrefetched s.mem (drops s.kernel) })
  | .block ready => guardThen (ready s.kernel) ((), none, s)
  | .spawn notice admit child hold =>
    some (spawn s i notice (.born child hold) (admit s.threads.length s.kernel))
  | .fork child =>
    if child.inModel then fork K s i child x.junk (child.join s.threads.length s.kernel)
    else some (true, some (.notice i (child.notice none s.kernel)), s)
  | .exec _ _ => none
  | .notify what => some ((), some (.notice i what), s)
  | .send q f => some ((), some (.request i q), { s with kernel := f s.kernel })
  | .receive q admit ready =>
    match x.reply q with
    | none => guardThen (ready s.kernel) (none, none, s)
    | some a =>
      (admit a s.kernel).map fun y => (some a, some (.reply i q a), { s with kernel := y })

def copyOut (pins : Pins) (pieces : List BufferEntry) :
    (q : KernelReq I κ) → (q.Ans → KernelProg I κ UserRegs) → Option (UserMachine I κ)
  | .store a bytes, k =>
    let loc := s.loc K (.forStore a bytes)
    let filled := loc ++ pins.written
    guardThen (isCopy pieces && s.copyingTo i filled (loc.zip bytes) (pieces.flatMap (·.bytes)))
      { s.setThread i (.inKernel { pins with written := filled } (k ())) with
        mem := enqueueAll s.mem (.thread i) pieces }
  | _, _ => none

def kernelStep (pins : Pins) (x : KernelOracle I) :
    KernelProg I κ UserRegs → Option (Option (Event I) × UserMachine I κ)
  | .ret u => some (none, s.setThread i (.ready u))
  | .exit (.thread last) =>
    let y := last s.kernel
    guardThen (y.status.isSome || s.mem.drained (.thread i)) (y.notice.map (.notice i),
      if y.status.isSome then { s with threads := [], status := y.status }
      else { s.setThread i .absent with kernel := y.state })
  | .exit (.fail _) | .exit .unmodelled => none
  | .ask q k =>
    match x.pieces with
    | some pieces => do return (none, ← copyOut K s i pins pieces q k)
    | none => do
      let y ← answerKernel h K s i x q
      pure (y.2.1, y.2.2.setThread i (.inKernel (q.pinsAfter (s.reach K) pins) (k y.1)))

def next : UserMachineAction h.lastCore I κ → Option (StepLabel I × UserMachine I κ)
  | .start i j system hidden =>
    match s.threads.get i with
    | .ready u =>
      let r : Regs := ⟨u, system, hidden⟩
      some ((.progress i, none),
            s.setThread i (.running r (delayed := false) (isa (h.cfg.cpu j) r .instruction)))
    | _ => none
  | .execute i x =>
    match s.threads.get i with
    | .running saved d rest => execute h K s i saved d x rest
    | _ => none
  | .pageFault i cause =>
    match s.threads.get i with
    | .running r _ (.ask (.translate _ _) k) =>
      some ((.delay i, none), s.setThread i (.running r (delayed := true) (k (.pageFault cause))))
    | _ => none
  | .unpromised i a =>
    match s.threads.get i with
    | .running r d (.ask (.translate _ _) k) =>
      some ((.progress i, none), s.setThread i (.running r d (k (.ok a))))
    | _ => none
  | .loadUnknown i free number =>
    match s.threads.get i with
    | .running r d (.ask (.load loc) k) => do
      let v := Bits.ofNat (8 * loc.length) number
      let m ← serve h s i (.load (dropLoc free (loc.place v)))
      pure ((.progress i, none), { s.setThread i (.running r d (k v)) with mem := m })
    | _ => none
  | .interrupt i =>
    match s.threads.get i with
    | .ready u => some ((.delay i, none), s.setThread i (.entering K i u .interrupt))
    | _ => none
  | .signal i =>
    match s.threads.get i with
    | .ready u =>
      guardThen (K.signalPending (s.seenBy K i).kernel i)
        ((.signal i, none), s.setThread i (.entering K i u .signal))
    | _ => none
  | .act a k hit => do
    let y := K.effectOf s.kernel a
    let x ← y.next[k]?
    guardThen (s.status.isNone && s.accepts K a) ((.background, some (.act a)),
      { s with
        threads := s.threads.map (Thread.contest (hit.filter y.writes.loc.contains))
        kernel := x, mem := s.mem.land (noticed := false) y.writes })
  | .contest i j a =>
    guardThen (i != j && (s.threads.get i).pinned.any (s.contests K j a))
      ((.background, none), s.setThread i ((s.threads.get i).contest [a]))
  | .reread i junk => do
    let input := s.input i junk (s.threads.get i).pinned.reverse
    pure ((.background, some (.request i (I.changed (← s.disturbed i) input))), s)
  | .kernel i x =>
    match s.threads.get i with
    | .inKernel pins rest => do
      let y ← kernelStep h K (s.seenBy K i) i pins x rest
      guardThen (!s.mem.fenced (.thread i)) ((.progress i, y.1), y.2)
    | _ => none
  | .exec i y =>
    match s.threads.get i with
    | .inKernel pins (.ask (.exec _ notice) k) =>
      guardThen (s.mem.drained (.thread i)) ((.progress i, some (.notice i notice)),
        (s.afterExec i y).setThread i (.inKernel pins (k y.regs)))
    | _ => none
  | .propagate i k => do
    let m ← X86.Interp.propagate h.cfg.profile s.mem (.thread i) k
    pure ((.background, none), { s with mem := m })
  | .repeatStore i k => do
    let m ← X86.Interp.repeatStore h.cfg.profile s.mem (.thread i) k
    pure ((.background, none), { s with mem := m })
  | .prefetch i la => do
    let a ← ((s.seenBy K i).space K).lookup .execute la
    guardThen (h.cfg.profile.allows .staleCode)
      ((.background, none), { s with mem := s.mem.addPrefetched (.thread i) a })
  | .forget i =>
    some ((.background, none), { s with mem := s.mem.setPrefetched (.thread i) [] })
  | .stutter => some ((.background, none), s)

end Interp
end X86.User
