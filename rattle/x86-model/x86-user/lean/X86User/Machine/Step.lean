-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Pins

/-! Every step. Threads run the machine's instruction trees on the machine's memory, and a thread's
address space answers its translations. This is an open system: its steps show events, and leave
replies, samples and acts to a world. -/

@[expose] public section
namespace X86.User

/-- What a step does for a thread. Fairness counts `commit` and `signal`. -/
inductive Activity
  | progress (i : Nat)
  /-- The end of an instruction, or of one attempt at it. A fault counts unless it is delayed. -/
  | commit (i : Nat)
  /-- An interrupt, or a fault of paging (`UserStep.pageFault`). -/
  | delay (i : Nat)
  /-- Entering the kernel because `Kernel.signalPending` holds. -/
  | signal (i : Nat)
  | background

/-- What a step counts as, and the event it shows, if any. -/
abbrev StepLabel (I : Interface) : Type := Activity × Option (Event I)

variable {I : Interface} {κ : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (s : UserMachine I κ)

/-! ## In user mode -/

/-- The answer to a request of an instruction, with the new saved registers and memory. -/
inductive UserAnswer (i : Nat) (r : Regs) : (q : Req) → q.Ans → Regs → Memory Nat → Prop
  | any {bound v : Nat} (within : v ≤ bound) : UserAnswer i r (.any bound) v r s.mem
  | choice {d : Choice} {b : Bool} (ok : (h.cfg.profile d).admits b) :
      UserAnswer i r (.choice d) b r s.mem
  | translate {la : U64} {acc : Access} :
      UserAnswer i r (.translate la acc) ((s.space K).translate la acc) r s.mem
  /-- An `unspecified` access may succeed. -/
  | unpromised {la : U64} {acc : Access} {a : PAddr} (strays : K.MayReach s.kernel acc.kind la a) :
      UserAnswer i r (.translate la acc) (.ok a) r s.mem
  | fetch {loc : Loc} {b : Option (List Byte)} {m : Memory Nat}
      (served : s.Serves h i (.fetch loc b) m) : UserAnswer i r (.fetch loc) b r m
  /-- The answer is anything in bytes that are `Unknown`. -/
  | load {loc : Loc} {v : loc.Value} {m : Memory Nat} (free : Loc)
      (any : ∀ a, a ∈ free → s.Unknown K a)
      (served : s.Serves h i (.load (dropLoc free (loc.place v))) m) :
      UserAnswer i r (.load loc) v r m
  | store {kind : StoreKind} {bytes : Bytes} {m : Memory Nat}
      (served : s.Serves h i (.store kind bytes) m) : UserAnswer i r (.store kind bytes) () r m
  /-- The answer is anything in bytes that the kernel may be filling. -/
  | rmw {who : RmwKind} {loc : Loc} {f : loc.Value → loc.Value} {v : loc.Value} {m : Memory Nat}
      (old : loc.Value) (served : s.Serves h i (.rmw who (loc.change old (f old))) m)
      (known : s.holdsUnpinned (loc.place v)) : UserAnswer i r (.rmw who loc f) v r m
  | fence {f : Fence} {m : Memory Nat} (served : s.Serves h i (.fence f) m) :
      UserAnswer i r (.fence f) () r m
  | persist {f : Regs → Regs} : UserAnswer i r (.persist f) () (f r) s.mem
  | changeTlb {v : TlbOp} : UserAnswer i r (.changeTlb v) () r s.mem
  | readMsr {index : Bits 32} {v : Option U64} (known : h.admitsMsr index v) :
      UserAnswer i r (.platform (.readMsr index)) v r s.mem

abbrev SampleSource.req : SampleSource → PlatformReq
  | .tsc => .clock
  | .random => .random

/-- The value of the counter, or the draw unless it fails. -/
def SampleSource.value (r : Regs) : (x : SampleSource) → x.req.Ans → x.Value
  | .tsc, time => r.timeStamp time
  | .random, v => v

/-- One step of thread `i` in user mode, with what the thread becomes and the new memory. -/
inductive UserStep (i : Nat) : Thread I κ → StepLabel I → Thread I κ → Memory Nat → Prop
  /-- Each instruction may run on another processor. -/
  | start {r : Regs} (j : Fin (h.lastCore + 1))
      (mode : ThreadMode h (K.hasTiles s.kernel i) r.system) (settled : NothingPending r.hidden) :
      UserStep i (.ready r.user) (.progress i, none)
        (.running r (delayed := false) (isa (h.cfg.cpu j) r .instruction)) s.mem
  | answer {r r' : Regs} {d : Bool} {q : Req} {k : q.Ans → Prog Regs} {a : q.Ans} {m : Memory Nat}
      (answer : UserAnswer h K s i r q a r' m) :
      UserStep i (.running r d (.ask q k)) (.progress i, none) (.running r' d (k a)) m
  /-- The world answers RDTSC and RDRAND. -/
  | sample {r : Regs} {d : Bool} {x : SampleSource} {k : x.req.Ans → Prog Regs} (a : x.req.Ans) :
      UserStep i (.running r d (.ask (.platform x.req) k))
        (.progress i, some (.sample i x (x.value r a))) (.running r d (k a)) s.mem
  /-- Any translation may fault, as when the kernel has paged the memory out. -/
  | pageFault {r : Regs} {d : Bool} {la : U64} {acc : Access} {k : Translation → Prog Regs}
      (cause : PageFaultCause) :
      UserStep i (.running r d (.ask (.translate la acc) k)) (.delay i, none)
        (.running r (delayed := true) (k (.pageFault cause))) s.mem
  | commit {saved r : Regs} {d : Bool} (user : r.inUserMode) :
      UserStep i (.running saved d (.ret r)) (.commit i, none) (.ready r.user) s.mem
  | syscall {saved r : Regs} {d : Bool} (entered : r.inUserMode = false) :
      UserStep i (.running saved d (.ret r)) (.commit i, none)
        (.entering K i (syscallContext saved r) .syscall) s.mem
  | fault {r : Regs} {e : Exception} :
      UserStep i (.running r (delayed := false) (.exit (.raise e))) (.commit i, none)
        (.entering K i r.user (.fault e)) s.mem
  | delayedFault {r : Regs} {e : Exception} :
      UserStep i (.running r (delayed := true) (.exit (.raise e))) (.delay i, none)
        (.entering K i r.user (.fault e)) s.mem
  | interrupt {u : UserRegs} :
      UserStep i (.ready u) (.delay i, none) (.entering K i u .interrupt) s.mem
  | signal {u : UserRegs} (due : K.signalPending s.kernel i) :
      UserStep i (.ready u) (.signal i, none) (.entering K i u .signal) s.mem

/-! ## In the kernel -/

/-- Plain stores, string stores and `endString` fences. The last piece is not a string store. -/
def isCopy (pieces : List BufferEntry) : Bool :=
  pieces.all (fun e => e.isWrite .plain || e.isWrite .string || e.isFence .endString)
    && !pieces.getLast?.any (·.isWrite .string)

def dropPrefetched (m : Memory Nat) (drops : (thread frame : Nat) → Bool) : Memory Nat :=
  let held := m.prefetched
  { m with
    prefetched := .ofFn fun
      | .processor j => (held.get (.thread j)).filter fun x => !drops j (x.addr / pageBytes)
      | .device d => held.get (.device d) }

/-- The first `count` frames of `new` are copied to the frames from `first` on. -/
def fillFrames (m : Memory Nat) (first count : Nat) (new : Contents) : Memory Nat :=
  let old := m.contents
  let filled := fun a => first ≤ᵇ a / pageBytes && a / pageBytes <ᵇ first + count
  { m with
    contents := .ofFn fun a => if filled a then new.get (a - first * pageBytes) else old.get a }

/-- The child runs as thread `j`, with a copy of `source`. -/
def UserMachine.afterFork (child : ForkChild I κ) (j : Nat) (x : κ) (source : Contents) :
    UserMachine I κ :=
  let count := child.copied s.kernel
  { s.setThread j (.inKernel .empty (K.enter j child.regs .forked)) with
    kernel := x, mem := (fillFrames s.mem count count source).setPrefetched (.thread j) [] }

def UserMachine.afterExec (i : Nat) (y : NewImage κ) : UserMachine I κ :=
  { s with
    kernel := y.state
    mem := (fillFrames s.mem y.firstFrame y.frames y.contents).setPrefetched (.thread i) [] }

/-- The answer to a request of kernel code, with the event shown and the new state. -/
inductive KernelAnswer (i : Nat) :
    (q : KernelReq I κ) → q.Ans → Option (Event I) → UserMachine I κ → Prop
  | choose {x : I.Choice} {a : I.Answer x} (allowed : I.allows x a) :
      KernelAnswer i (.choose x) a none s
  | getModify {f : κ → κ} :
      KernelAnswer i (.getModify f) s.kernel none { s with kernel := f s.kernel }
  | scanNonzero {f : (Nat → Bool) → κ → κ} :
      KernelAnswer i (.scanNonzero f) () none { s with kernel := f (s.nonzero i) s.kernel }
  | pinRead {buffer : Buffer} :
      KernelAnswer i (.pinRead buffer) ((s.loc K buffer).map (s.memView i).get) none s
  | pin {buffer : Buffer} : KernelAnswer i (.pin buffer) () none s
  | pinLoose {buffer : Buffer} (junk : Bytes) :
      KernelAnswer i (.pinLoose buffer) (s.input i junk [⟨buffer, s.loc K buffer, true⟩]) none s
  | unpin {kept : Buffer → Bool} : KernelAnswer i (.unpin kept) () none s
  | peek {buffer : Buffer} : KernelAnswer i (.peek buffer) (s.peek K i buffer, s.kernel) none s
  | load {a : U64} {f : Bits 32 → κ → κ} {v : Bits 32}
      (served : s.Serves h i (.load ((s.loc K (.word32 a .read)).place v)) s.mem) :
      KernelAnswer i (.load a f) v none { s with kernel := f v s.kernel }
  | store {a : U64} {bytes : List Byte} {m : Memory Nat}
      (served : s.Serves h i (.store .plain ((s.loc K (.forStore a bytes)).zip bytes)) m) :
      KernelAnswer i (.store a bytes) () none { s with mem := m }
  | rmw {a : U64} {f : Bits 32 × κ → Bits 32 × κ} {old : Bits 32} {m : Memory Nat}
      (served : s.Serves h i
        (.rmw .lock ((s.loc K (.word32 a .write)).change old (f (old, s.kernel)).1)) m) :
      KernelAnswer i (.rmw a f) (old, s.kernel) none
        { s with kernel := (f (old, s.kernel)).2, mem := m }
  | drain (drained : s.mem.drained (.thread i)) : KernelAnswer i .drain () none s
  | drainOther {thread : Nat} (drained : s.drained thread) :
      KernelAnswer i (.drainOther thread) () none s
  | flushCode {drops : κ → Nat → Nat → Bool} (drained : s.mem.drained (.thread i)) :
      KernelAnswer i (.flushCode drops) () none
        { s with mem := dropPrefetched s.mem (drops s.kernel) }
  | wake {ready : κ → Bool} (released : ready s.kernel) :
      KernelAnswer i (.block ready) () none s
  /-- The first return to user code drops what was fetched early. -/
  | spawn {notice : Nat → I.Notice} {admit : Nat → κ → Option κ} {child : UserRegs}
      {hold : Option (κ → Bool)} {j : Nat} {x : κ} (can : s.CanStart admit j x) :
      KernelAnswer i (.spawn notice admit child hold) true (some (.notice i (notice j)))
        { s.setThread j (.born child hold) with
          kernel := x, mem := s.mem.setPrefetched (.thread j) [] }
  | noSpawn {notice : Nat → I.Notice} {admit : Nat → κ → Option κ} {child : UserRegs}
      {hold : Option (κ → Bool)} (cannot : admit s.threads.length s.kernel = none) :
      KernelAnswer i (.spawn notice admit child hold) false none s
  /-- The copy has anything in bytes that a call may be writing. -/
  | fork {child : ForkChild I κ} {j : Nat} {x : κ} (junk : Bytes) (inModel : child.inModel)
      (can : s.CanStart child.join j x) (pinned : junk.loc.all s.pinnedForWrite.contains) :
      KernelAnswer i (.fork child) true (some (.notice i (child.notice (some j) s.kernel)))
        (s.afterFork K child j x (s.mem.contents.write junk))
  | noFork {child : ForkChild I κ} (inModel : child.inModel)
      (cannot : child.join s.threads.length s.kernel = none) :
      KernelAnswer i (.fork child) false none s
  | forkOutside {child : ForkChild I κ} (outside : child.inModel = false) :
      KernelAnswer i (.fork child) true (some (.notice i (child.notice none s.kernel))) s
  /-- The stores of the old program reach memory first. -/
  | exec {g : I.Program} {notice : I.Notice} (y : NewImage κ) (loads : K.Loads s.kernel i g y)
      (drained : s.mem.drained (.thread i)) :
      KernelAnswer i (.exec g notice) y.regs (some (.notice i notice)) (s.afterExec i y)
  | notify {what : I.Notice} : KernelAnswer i (.notify what) () (some (.notice i what)) s
  | send {q : I.Request} {f : κ → κ} :
      KernelAnswer i (.send q f) () (some (.request i q)) { s with kernel := f s.kernel }
  | receive {q : I.Request} {admit : I.Reply q → κ → Option κ} {ready : κ → Bool} {a : I.Reply q}
      {x : κ} (admitted : admit a s.kernel = some x) :
      KernelAnswer i (.receive q admit ready) (some a) (some (.reply i q a)) { s with kernel := x }
  | noReply {q : I.Request} {admit : I.Reply q → κ → Option κ} {ready : κ → Bool}
      (released : ready s.kernel) : KernelAnswer i (.receive q admit ready) none none s

/-- Buffer the pieces. A device may have written them (direct I/O), which is code changed by
another agent. SDM 3A 11.1.3, APM 2 7.6.1. -/
def enqueueAll (m : Memory Nat) (i : Agent Nat) (pieces : List BufferEntry) : Memory Nat :=
  pieces.foldl (fun m e => { m.enqueue i e with prefetched := m.markMissed e.bytes }) m

/-- Both stores are to bytes of `loc` that thread `i` has pinned, and leave the same values, but
that `parts` may leave out contested bytes. -/
def UserMachine.copyingTo (i : Nat) (loc : Loc) (whole parts : Bytes) : Bool :=
  let held := (s.threads.get i).pinnedForWrite
  (whole.loc ++ parts.loc).all fun a =>
    let old := (s.memView i).get a
    held.contains a && loc.contains a && (byteAfter a old parts == byteAfter a old whole
      || ((s.threads.get i).contested.contains a && !parts.loc.contains a))

/-- One step of thread `i` in the kernel, given the code that remains. -/
inductive KernelStep (i : Nat) (pins : Pins) :
    KernelProg I κ UserRegs → Option (Event I) → UserMachine I κ → Prop
  | resume {u : UserRegs} : KernelStep i pins (.ret u) none (s.setThread i (.ready u))
  | endThread {last : κ → ThreadEnd I κ} (goesOn : (last s.kernel).status = none)
      (drained : s.mem.drained (.thread i)) :
      KernelStep i pins (.exit (.thread last)) ((last s.kernel).notice.map (.notice i))
        { s.setThread i .absent with kernel := (last s.kernel).state }
  | endAll {last : κ → ThreadEnd I κ} {status : I.Status}
      (over : (last s.kernel).status = some status) :
      KernelStep i pins (.exit (.thread last)) ((last s.kernel).notice.map (.notice i))
        { s with threads := [], status := some status }
  | answer {q : KernelReq I κ} {k : q.Ans → KernelProg I κ UserRegs} {a : q.Ans}
      {e : Option (Event I)} {t : UserMachine I κ} (answer : KernelAnswer h K s i q a e t) :
      KernelStep i pins (.ask q k) e
        (t.setThread i (.inKernel (q.pinsAfter (s.reach K) pins) (k a)))
  /-- A store to pinned bytes may be made in pieces, which may also write what was filled before.
  Junk may come first, and bytes that keep their value or are contested may be left out. -/
  | copyOut {a : U64} {bytes : List Byte} {k : Unit → KernelProg I κ UserRegs} {loc : Loc}
      (pieces : List BufferEntry) (target : loc = s.loc K (.forStore a bytes))
      (copy : isCopy pieces)
      (same : s.copyingTo i (loc ++ pins.written) (loc.zip bytes) (pieces.flatMap (·.bytes))) :
      KernelStep i pins (.ask (.store a bytes) k) none
        { s.setThread i (.inKernel { pins with written := loc ++ pins.written } (k ())) with
          mem := enqueueAll s.mem (.thread i) pieces }

/-! ## Steps -/

/-- One step. A thread steps in the state that it sees. -/
inductive Step : StepLabel I → UserMachine I κ → Prop
  | user {i : Nat} {old new : Thread I κ} {l : StepLabel I} {m : Memory Nat}
      (now : s.threads.get i = old) (step : UserStep isa h K (s.seenBy K i) i old l new m) :
      Step l { s.setThread i new with mem := m }
  /-- The kernel loads from memory before it acts, so it waits for a buffered MFENCE. -/
  | kernel {i : Nat} {pins : Pins} {rest : KernelProg I κ UserRegs} {e : Option (Event I)}
      {t : UserMachine I κ} (inside : s.threads.get i = .inKernel pins rest)
      (work : KernelStep h K (s.seenBy K i) i pins rest e t)
      (unfenced : s.mem.fenced (.thread i) = false) : Step (.progress i, e) t
  /-- The world acts. Bytes that it writes may be contested. -/
  | act {a : I.Act} {x : κ} (next : x ∈ (K.effectOf s.kernel a).next) (running : s.status = none)
      (admits : s.accepts K a) (hit : Loc) :
      Step (.background, some (.act a)) { s with
        threads :=
          s.threads.map (Thread.contest (hit.filter (K.effectOf s.kernel a).writes.loc.contains))
        kernel := x
        mem := s.mem.land (noticed := false) (K.effectOf s.kernel a).writes }
  /-- Thread `j` may write a byte under a loose pin of thread `i`. -/
  | contest {i j : Nat} (a : PAddr) (other : i ≠ j)
      (race : (s.threads.get i).pinned.any (s.contests K j a)) :
      Step (.background, none) (s.setThread i ((s.threads.get i).contest [a]))
  /-- The world hears what the call now finds, any number of times. -/
  | reread {q : I.Request} (i : Nat) (junk : Bytes) (disturbed : s.disturbed i = some q) :
      Step (.background, some (.request i
        (I.changed q (s.input i junk (s.threads.get i).pinned.reverse)))) s
  /-- A buffered store lands, or a fence leaves the buffer. -/
  | memory {i : Nat} {m : Memory Nat} (step : Memory.Internal h.cfg.profile s.mem (.thread i) m) :
      Step (.background, none) { s with mem := m }
  /-- The processor of a thread fetches code early, and may run it after memory has changed. -/
  | prefetch (i : Nat) (la : Nat) {a : PAddr} (allowed : h.cfg.profile.allows .staleCode)
      (code : ((s.seenBy K i).space K).lookup .execute la = some a) :
      Step (.background, none) { s with mem := s.mem.addPrefetched (.thread i) a }
  /-- A thread drops the code fetched early, as when it moves to another processor. -/
  | forget (i : Nat) :
      Step (.background, none) { s with mem := s.mem.setPrefetched (.thread i) [] }
  | stutter : Step (.background, none) s

end X86.User
