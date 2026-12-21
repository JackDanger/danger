-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Proofs.Reachable
import X86User.Linux.Interface
import X86User.Proofs.Interp
import X86Run.Run.Engine.Live
import X86Run.Run.Engine.Ram

/-! A process whose memory is a `Ram`, and single steps on it. -/
namespace X86.User
open Linux
variable {c : Nat} {κ σ : Type}

/-- The request whose reply the thread waits for. -/
def Thread.awaited : Thread interface κ → Option Request
  | .inKernel _ (.ask (.receive q _ _) _) => some q
  | _ => none

namespace Runner

export Table (get_set_self set_set set_get)

/-- A process with `ram` in place of the contents of its memory, and its last event. -/
structure Split (κ σ : Type) where
  ram : σ
  threads : Live interface κ
  kernel : κ
  queue : Table (Agent Nat) (List BufferEntry)
  /-- Code fetched early, by thread. -/
  copies : Array (List Prefetched)
  lastEvent : Option (Event interface)
  status : Option ExitStatus

abbrev RunState (κ : Type) := Split κ Ram

def copiesOf (held : Array (List Prefetched)) : Table (Agent Nat) (List Prefetched) :=
  .ofFn fun
    | .processor i => held.getD i []
    | .device _ => []

def Split.mem (s : RunState κ) : Memory Nat := ⟨s.ram.contents, s.queue, copiesOf s.copies⟩

def Split.with (s : RunState κ) (threads : Threads interface κ) : UserMachine interface κ :=
  ⟨threads, s.kernel, s.mem, s.status⟩

/-- Slow after many threads have ended. -/
def Split.machine (s : RunState κ) : UserMachine interface κ := s.with s.threads.expand

/-- Only the threads that hold pins, without their numbers. -/
def Split.dense (s : RunState κ) : UserMachine interface κ := s.with s.threads.pinning

def Split.set (s : RunState κ) (i : Nat) (t : Thread interface κ) : RunState κ :=
  { s with threads := s.threads.set i t }

/-- The state of the kernel as thread `i` sees it. -/
def Split.seen (s : RunState κ) (K : Kernel interface κ) (i : Nat) : κ :=
  K.viewOf i s.kernel

/-- Thread `i` has no buffered store and no early copy of code. -/
def Split.clean (s : RunState κ) (i : Nat) : Bool :=
  (s.queue.get (.processor i)).isEmpty && (s.copies.getD i []).isEmpty

variable (h : UserConfig) (K : Kernel interface κ)

def Steps (s t : RunState κ) : Prop :=
  Lts.Reachable (Step x86Isa h K) s.machine t.machine

variable {h K} {s t u : RunState κ} {i : Nat}

theorem Split.get_machine : s.machine.threads.get i = s.threads.get i := s.threads.get_expand i

theorem Split.set_machine {x} : (s.set i x).machine = s.machine.setThread i x := by
  simp only [machine, set, Live.expand_set]; rfl

theorem Split.pinned_machine : s.machine.pinnedForWrite = s.dense.pinnedForWrite :=
  s.threads.pinned_expand

theorem Steps.refl : Steps h K s s := .start

theorem Steps.trans : Steps h K s t → Steps h K t u → Steps h K s u := Lts.Reachable.trans

/-- The buffered entry at position `k` leaves, if it may. -/
def Split.dequeue (s : RunState κ) (p : Profile) (i : Nat) (k : Nat) : RunState κ :=
  let a := Agent.processor i
  let q := s.queue.get a
  match q[k]? with
  | some e =>
    if (q.take k).all (e.passes p) then
      { s with ram := s.ram.write e.bytes, queue := s.queue.set a (q.take k ++ q.drop (k + 1)) }
    else s
  | none => s

theorem Steps.dequeue {k} : Steps h K s (s.dequeue h.cfg.profile i k) := by
  unfold Split.dequeue
  dsimp only
  split
  next found =>
    split
    next ready =>
      refine .head (l := (.background, none)) ?_ .start
      simpa [Split.machine, Split.with, Split.mem, Agent.isProcessor, Memory.land, Memory.overwrite,
        Memory.setBuffer, Ram.contents_write]
        using Step.memory (s := s.machine) (.propagate _ _ _ (split_at found) ready)
    next => exact .refl
  next => exact .refl

def updatedBy (old : Contents) : Req → Bytes
  | .rmw _ loc f => loc.place (f (old.read _ loc))
  | _ => []

/-- The bytes a step writes to memory. -/
def updated (K : Kernel interface κ) (s : UserMachine interface κ)
    (a : UserMachineAction c interface κ) (thread := s.threads.get) : Bytes :=
  match a with
  | .execute i _ =>
    match thread i with
    | .running _ _ (.ask q _) => updatedBy s.mem.contents q
    | _ => []
  | .kernel i x =>
    match thread i with
    | .inKernel _ (.ask (.rmw a f) _) =>
      ((s.seenBy K i).loc K (.word32 a .write)).place
        (f (Bits.ofNat 32 x.number, (s.seenBy K i).kernel)).1
    | _ => []
  | .propagate a k | .repeatStore a k => (s.mem.buffer.get (.processor a))[k]?.elim [] (·.bytes)
  | .act a _ _ => (K.effectOf s.kernel a).writes
  | _ => []

/-- The step fills whole frames, which the runner leaves to a new start. -/
def fills (K : Kernel interface κ) (s : UserMachine interface κ)
    (a : UserMachineAction c interface κ) (thread := s.threads.get) : Bool :=
  match a with
  | .exec .. => true
  | .kernel i _ =>
    match thread i with
    | .inKernel _ (.ask (.fork b) _) => b.inModel && b.copied (s.seenBy K i).kernel != 0
    | .inKernel _ (.ask (.exec ..) _) => true
    | _ => false
  | _ => false

theorem answer_contents {s : UserMachine interface κ} {r x q y}
    (e : Interp.answer h K s i r x q = some y) :
    y.2.2.contents = s.mem.contents.write (updatedBy s.mem.contents q) := by
  cases q <;> simp only [Interp.answer, bind, pure, Option.bind_eq_some_iff, provided_some] at e
  case any | choice => obtain ⟨_, rfl⟩ := e; rfl
  case translate | persist | changeTlb => cases e; rfl
  case readApic | writeApic | translatePhysical | virt => cases e
  case platform => obtain ⟨_, _, ⟨⟩⟩ := e; rfl
  case fetch =>
    obtain ⟨_, served, ⟨⟩⟩ := e
    obtain ⟨_, -, rfl⟩ := (serveFetch_sound served).fetch_kept
    rfl
  case rmw =>
    obtain ⟨_, served, -, rfl⟩ := e
    cases serve_sound served
    exact congrArg _ (Loc.newBytes_change ..)
  all_goals obtain ⟨_, served, ⟨⟩⟩ := e; cases serve_sound served <;> rfl

theorem enqueueAll_contents {m : Memory Nat} {a pieces} :
    (enqueueAll m a pieces).contents = m.contents := by
  induction pieces generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem next_contents {s t : UserMachine interface κ} {a l}
    (e : Interp.next x86Isa h K s a = some (l, t))
    (small : fills K s a = false) : t.mem.contents = s.mem.contents.write (updated K s a) := by
  cases a <;> simp only [Interp.next, Interp.propagate, Interp.repeatStore, updated, bind, pure,
    Option.bind_eq_some_iff, provided_some] at e ⊢
  case propagate | repeatStore => obtain ⟨_, ⟨_, queued, _, rfl⟩, ⟨⟩⟩ := e; rw [queued]; rfl
  case act => obtain ⟨_, _, _, ⟨⟩⟩ := e; rfl
  case contest => cases e.2; rfl
  case reread => obtain ⟨_, _, ⟨⟩⟩ := e; rfl
  case exec => cases small
  case signal =>
    split at e <;> try contradiction
    obtain ⟨_, ⟨⟩⟩ := provided_some.1 e
    rfl
  case prefetch => obtain ⟨_, _, _, ⟨⟩⟩ := e; rfl
  case forget | stutter => cases e; rfl
  case execute =>
    split at e <;> try contradiction
    rename_i now
    rw [now]
    unfold Interp.execute at e
    split at e <;> try (cases e <;> rfl)
    obtain ⟨_, answered, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    exact (answer_contents answered :)
  case loadUnknown =>
    split at e <;> try contradiction
    obtain ⟨_, served, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    cases serve_sound served
    rfl
  case kernel =>
    split at e <;> try contradiction
    obtain ⟨⟨_, _⟩, worked, e⟩ := Option.bind_eq_some_iff.1 e
    cases (provided_some.1 e).2
    simp only [fills, ‹s.threads.get _ = _›] at small ⊢
    split
    next same =>
      cases same
      simp only [Interp.kernelStep] at worked
      split at worked <;> try contradiction
      obtain ⟨_, answered, ⟨⟩⟩ := Option.bind_eq_some_iff.1 worked
      obtain ⟨_, served, ⟨⟩⟩ := Option.bind_eq_some_iff.1 answered
      cases serve_sound served
      exact congrArg _ (Loc.newBytes_change ..)
    next other =>
      cases work_sound worked <;> try rfl
      case copyOut => exact enqueueAll_contents
      cases ‹KernelAnswer ..›
      case rmw => exact absurd rfl (other _ _ _ _)
      case store => cases ‹UserMachine.Serves ..›; rfl
      case exec => cases small
      case fork =>
        simp only [‹ForkChild.inModel _ = true›, Bool.true_and, bne_eq_false_iff_eq] at small
        refine Table.ext _ _ fun a => ?_
        simp [UserMachine.afterFork, UserMachine.setThread, fillFrames, Memory.setPrefetched, small]
        rfl
      all_goals rfl
  all_goals split at e <;> cases e; rfl

/-! ## Copies of code -/

def Bare (a : Agent Nat) (t : Table (Agent Nat) (List Prefetched)) : Prop := t.get a = []

section
variable {b : Agent Nat} {m m' : Memory Nat} (bare : Bare b m.prefetched)
  (other : b ≠ .processor i)
include bare

theorem Bare.land (noticed bytes) : Bare b (m.land noticed bytes).prefetched := by
  rw [Bare, Memory.land_prefetched, bare]; rfl

theorem Bare.enqueueAll {a pieces} : Bare b (User.enqueueAll m a pieces).prefetched := by
  induction pieces generalizing m with
  | nil => exact bare
  | cons _ _ ih => exact ih (bare.land false _)

include other

theorem Bare.set (l) : Bare b (m.setPrefetched (.processor i) l).prefetched :=
  (Table.get_set' ..).trans ((if_neg other).trans bare)

theorem Bare.serve {p e} (served : m.Serve p (.processor i) e m') : Bare b m'.prefetched := by
  cases served <;> first
    | exact bare | exact bare.set other _ | exact bare.land _ _ | exact (bare.land _ _).set other _

end

/-- Only this thread may get its first copy. -/
def actor : UserMachineAction c interface κ → Nat
  | .start i .. | .execute i _ | .pageFault i _ | .loadUnknown i .. | .signal i | .kernel i _
  | .exec i _ | .prefetch i _ | .forget i => i
  | _ => 0

theorem Bare.next {s t : UserMachine interface κ} {a b l} (bare : Bare b s.mem.prefetched)
    (other : b ≠ .processor (actor a)) (e : Interp.next x86Isa h K s a = some (l, t)) :
    Bare b t.mem.prefetched := by
  cases a <;> simp only [Interp.next, Interp.propagate, Interp.repeatStore, bind, pure,
    Option.bind_eq_some_iff, provided_some] at e
  case propagate | repeatStore => obtain ⟨_, ⟨_, _, _, rfl⟩, ⟨⟩⟩ := e; exact bare.land _ _
  case prefetch => obtain ⟨_, _, _, ⟨⟩⟩ := e; exact bare.set other _
  case forget => cases e; exact bare.set other _
  case stutter => cases e; exact bare
  case act => obtain ⟨_, _, _, ⟨⟩⟩ := e; exact bare.land _ _
  case contest => cases e.2; exact bare
  case reread => obtain ⟨_, _, ⟨⟩⟩ := e; exact bare
  case exec =>
    split at e <;> try contradiction
    cases (provided_some.1 e).2
    exact bare.set other _
  case signal =>
    split at e <;> try contradiction
    cases (provided_some.1 e).2
    exact bare
  case execute =>
    split at e <;> try contradiction
    unfold Interp.execute at e
    split at e <;> try (cases e <;> exact bare)
    obtain ⟨⟨_, _, _⟩, answered, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    cases answer_sound answered <;> first | exact bare | exact bare.serve other ‹_›
  case loadUnknown =>
    split at e <;> try contradiction
    obtain ⟨_, served, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    exact bare.serve other (serve_sound served)
  case kernel =>
    split at e <;> try contradiction
    obtain ⟨⟨_, _⟩, worked, e⟩ := Option.bind_eq_some_iff.1 e
    cases (provided_some.1 e).2
    cases work_sound worked <;> try exact bare
    case copyOut => exact bare.enqueueAll
    cases ‹KernelAnswer ..›
    case store | rmw => exact bare.serve other ‹_›
    case spawn | fork | exec =>
      refine (Table.get_set' ..).trans ?_
      split <;> simp_all [Bare, UserMachine.seenBy, fillFrames]
    case flushCode =>
      cases b <;> simp_all [Bare, UserMachine.setThread, UserMachine.seenBy, dropPrefetched]
    all_goals exact bare
  all_goals split at e <;> cases e; exact bare

/-- The copies in `t`, if only thread `i` and those below `size` hold any. -/
def gather (t : Table (Agent Nat) (List Prefetched)) (size i : Nat) :
    Array (List Prefetched) :=
  .ofFn (n := if (t.get (.processor i)).isEmpty then size else max size (i + 1))
    (t.get <| .processor ·)

theorem copiesOf_gather {old t} (kept : ∀ b, Bare b (copiesOf old) → b ≠ .processor i → Bare b t) :
    copiesOf (gather t old.size i) = t := Table.ext _ _ fun
  | .processor j => by
    have := kept (.processor j)
    simp only [Bare, copiesOf, gather, Table.get_ofFn, Array.getD_eq_getD_getElem?] at this ⊢
    rw [Array.getElem?_ofFn]
    grind
  | .device d => (kept (.device d) rfl nofun).symm

/-- `Memory.markMissed`, quick when no thread holds copies. -/
@[noinline] def Split.missing (s : @& RunState κ) (bytes : Bytes) : Array (List Prefetched) :=
  if s.copies.isEmpty then s.copies else gather (s.mem.markMissed bytes) s.copies.size 0

theorem Split.missing_eq (bytes) : copiesOf (s.missing bytes) = s.mem.markMissed bytes := by
  unfold missing
  split
  · exact Table.ext _ _ fun a => by cases a <;> simp_all [Memory.get_missing, mem, copiesOf]
  · exact copiesOf_gather fun _ bare _ => Bare.land (m := s.mem) bare false _

/-! ## Steps of the interpreter -/

section
variable (h K) (l : Live interface κ) (y : UserMachine interface κ) (i)

/-- `Interp.answerKernel`, where `l` has the threads that `y` lacks. -/
def answerKernel (x : KernelOracle interface) : (q : KernelReq interface κ) →
    Option (q.Ans × Option (Event interface) × Live interface κ × UserMachine interface κ)
  | .drainOther j =>
    guardThen (y.mem.drained (.processor j) && !(l.get j).isRunning) ((), none, l, y)
  | .spawn notice admit child hold =>
    start (notice l.next) (.born child hold) y.mem (admit l.next y.kernel)
  | .fork b =>
    if b.inModel then
      start (b.notice l.next y.kernel) (.inKernel .empty (K.enter l.next b.regs .forked))
        (fillFrames y.mem (b.copied y.kernel) (b.copied y.kernel) y.mem.contents)
        (b.join l.next y.kernel)
    else some (true, some (.notice i (b.notice none y.kernel)), l, y)
  | q => (Interp.answerKernel h K y i x q).map fun (a, e, t) => (a, e, l, t)
where
  start notice child mem : Option κ → Option _
    | none => some (false, none, l, y)
    | some kernel => (Interp.serve h { y with mem } l.next (.fence .discardPrefetch)).map fun mem =>
      (true, some (.notice i notice), l.set l.next child, { y with kernel, mem })

/-- `Interp.next`, with the threads apart. The usual steps do not expand them. -/
def next (a : UserMachineAction h.lastCore interface κ) :
    Option (Option (Event interface) × Live interface κ × UserMachine interface κ) :=
  let enter u entry := some (none, l.set i (.inKernel .empty (K.enter i u entry)), y)
  let unfenced := guardThen (!y.mem.fenced (.processor i))
  match a, l.get i with
  | .start _ j system hidden, .ready u =>
    let r : Regs := ⟨u, system, hidden⟩
    some (none, l.set i (.running r false (x86Isa (h.cfg.cpu j) r .instruction)), y)
  | .signal _, .ready u =>
    if K.signalPending (y.seenBy K i).kernel i then enter u .signal else none
  | .pageFault _ cause, .running r _ (.ask (.translate ..) k) =>
    some (none, l.set i (.running r true (k (.pageFault cause))), y)
  | .execute .., .running saved _ (.ret r) =>
    if r.inUserMode then some (none, l.set i (.ready r.user), y)
    else enter (syscallContext saved r) .syscall
  | .execute .., .running saved _ (.exit (.raise e)) => enter saved.user (.fault e)
  | .execute _ x, .running r d (.ask (.platform .clock) k) => sample r d .tsc k x.number
  | .execute _ x, .running r d (.ask (.platform .random) k) => sample r d .random k x.register
  | .execute _ x, .running saved d (.ask q k) =>
    (Interp.answer h K (y.seenBy K i) i saved x q).map fun (v, r, mem) =>
      (none, l.set i (.running r d (k v)), { y with mem })
  | .kernel .., .inKernel _ (.ret u) => unfenced (none, l.set i (.ready u), y.seenBy K i)
  | .kernel .., .inKernel _ (.exit (.thread last)) =>
    let z := last (y.seenBy K i).kernel
    let e := z.notice.map (.notice i)
    if z.status.isSome then unfenced (e, [], { y.seenBy K i with status := z.status })
    else if !y.mem.drained (.processor i) then none
    else unfenced (e, l.set i .absent, { y with kernel := z.state })
  | .kernel _ x@⟨_, _, _, none, []⟩, .inKernel pins (.ask q k) =>
    (answerKernel h K i l (y.seenBy K i) x q).bind fun (v, e, l, t) =>
      unfenced (e, l.set i (.inKernel (q.pinsAfter ((y.seenBy K i).reach K) pins) (k v)), t)
  | a, _ => (Interp.next x86Isa h K { y with threads := l.expand } a).map fun (e, t) =>
    (e.2, .of t.threads, t)
where
  sample r d (x : SampleSource) (k : x.req.Ans → _) v :=
    some (some (.sample i x (x.value r v)), l.set i (.running r d (k v)), y)

variable {h K l y i} (pins : y.pinnedForWrite = l.expand.flatMap Thread.pinnedForWrite)
include pins

theorem answerKernel_eq {x q v e l' t} (plain : x.junk = [])
    (found : answerKernel h K i l y x q = some (v, e, l', t)) :
    Interp.answerKernel h K { y with threads := l.expand } i x q =
      some (v, e, { t with threads := l'.expand }) := by
  have scan : y.nonzero i = UserMachine.nonzero { y with threads := l.expand } i :=
    funext fun _ => by rw [UserMachine.nonzero, pins]; rfl
  cases q <;> simp only [answerKernel, Interp.answerKernel, UserMachine.peek, UserMachine.input,
    UserMachine.drained, scan, pins, plain, l.length_expand, l.get_expand, Option.map_eq_some_iff,
    Option.bind_eq_some_iff, bind, pure, provided_some, List.filter_nil] at found ⊢
  case spawn admit _ _ =>
    cases admitted : admit l.next y.kernel <;> rw [admitted] at found <;> cases found
    all_goals simp only [Interp.spawn, Live.expand_set, l.length_expand, UserMachine.setThread]
  case fork b =>
    split at found <;> simp only [*, reduceIte]
    · cases admitted : b.join l.next y.kernel <;> rw [admitted] at found <;> cases found
      all_goals simp only [Interp.fork, Live.expand_set, l.length_expand] <;> rfl
    · cases found; rfl
  case drainOther => obtain ⟨ok, ⟨⟩⟩ := found; exact ⟨ok, rfl⟩
  all_goals obtain ⟨_, found, ⟨⟩⟩ := found
  case' receive => split at found <;> simp only [provided_some, Option.map_eq_some_iff] at found ⊢
  all_goals first
    | cases found; rfl
    | obtain ⟨ok, ⟨⟩⟩ := found; exact ⟨ok, rfl⟩
    | obtain ⟨_, ok, ⟨⟩⟩ := found; exact ⟨_, ok, rfl⟩
    | obtain ⟨_, chosen, ok, ⟨⟩⟩ := found; exact ⟨_, chosen, ok, rfl⟩
    | cases found

theorem next_eq {a e l' t} (found : next h K (actor a) l y a = some (e, l', t)) :
    ∃ x, Interp.next x86Isa h K { y with threads := l.expand } a =
      some ((x, e), { t with threads := l'.expand }) := by
  have answer (i r x q) : Interp.answer h K (y.seenBy K i) i r x q =
      Interp.answer h K (.seenBy K { y with threads := l.expand } i) i r x q := by
    cases q <;> try rfl
    simp only [Interp.answer, UserMachine.holdsUnpinned,
      show (y.seenBy K i).pinnedForWrite = _ from pins]; rfl
  simp only [next, next.sample, answer] at found
  split at found
  case h_12 =>
    obtain ⟨_, legal, ⟨⟩⟩ := Option.map_eq_some_iff.1 found
    exact ⟨_, by rw [legal, Live.expand_of]⟩
  all_goals dsimp +instances only [actor] at *
  case h_11 now =>
    obtain ⟨⟨_, _, _, _⟩, answered, found⟩ := Option.bind_eq_some_iff.1 found
    have := answerKernel_eq (y := y.seenBy K _) pins rfl answered
    obtain ⟨ok, ⟨⟩⟩ := provided_some.1 found
    simp only [Interp.next, Interp.kernelStep, l.get_expand, now, UserMachine.seenBy] at this ⊢
    simp only [this, Live.expand_set]
    exact ⟨_, provided_some.2 ⟨ok, rfl⟩⟩
  all_goals try simp only [guardThen, Option.map] at found
  all_goals repeat' split at found
  all_goals cases found
  all_goals simp_all [Interp.next, Interp.execute, Interp.kernelStep, Interp.sample, guardThen,
    Live.get_expand, Live.expand_set, UserMachine.setThread, UserMachine.seenBy, Live.expand]

end

/-- The result does not refer to the old contents, so that they can be overwritten. -/
@[noinline] def attempt (h : UserConfig) (K : Kernel interface κ) (s : @& RunState κ)
    (a : UserMachineAction h.lastCore interface κ) : Option (Split κ Bytes) :=
  let y := s.dense
  if fills K y a s.threads.get then none else
  (next h K (actor a) s.threads y a).map fun (e, threads, t) =>
    ⟨updated K y a s.threads.get, threads, t.kernel, t.mem.buffer,
      gather t.mem.prefetched s.copies.size (actor a), e.or s.lastEvent, t.status⟩

/-- One step of the interpreter, if the action is legal. -/
def Split.act (s : RunState κ) (h : UserConfig) (K : Kernel interface κ)
    (a : UserMachineAction h.lastCore interface κ) : Bool × RunState κ :=
  match attempt h K s a with
  | some t => (true, { t with ram := s.ram.write t.ram })
  | none => (false, s)

theorem Steps.act {a} (offered : a.Valid h K s.machine) : Steps h K s (s.act h K a).2 := by
  unfold Split.act
  split
  next found =>
    simp only [attempt, ← funext s.threads.get_expand] at found
    obtain ⟨small, found⟩ := Option.ite_none_left_eq_some.1 found
    obtain ⟨⟨_, _, t⟩, quick, rfl⟩ := Option.map_eq_some_iff.1 found
    have ⟨_, legal⟩ := next_eq s.pinned_machine.symm quick
    have written : t.mem.contents = s.ram.contents.write (updated K s.machine a) :=
      (next_contents legal (Bool.eq_false_iff.2 small) :)
    have copied : _ = t.mem.prefetched := copiesOf_gather fun _ bare other =>
      (Bare.next (s := s.machine) bare other legal :)
    simp only [Steps, Split.machine, Split.with, Split.mem, Ram.contents_write, copied]
    exact .head (next_sound offered legal) (written ▸ .start)
  next => exact .refl

end Runner
end X86.User
