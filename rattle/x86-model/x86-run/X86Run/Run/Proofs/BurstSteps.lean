-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Proofs.Plain
import X86Run.Run.Engine.Burst

/-! The fast engine takes only steps of the process. -/
namespace X86.User.Runner
open Linux
variable {κ : Type} {setup : Setup κ} {i : Nat}

/-! ## The quick tests -/

theorem same_iff {x y} : same x y = true ↔ x = y := @decide_eq_true_iff _ (_)

theorem settled_iff {x} : nothingPending x = true ↔ NothingPending x := by
  refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
  unfold nothingPending at e
  split at e
  · rfl
  · cases e

theorem address_add {space : AddressSpace} {kind la} (k) (room : la % 4096 + k < 4096) :
    space.lookup kind (la + k) = (space.lookup kind la).map (· + k) := by
  have page : (la + k) / 4096 = la / 4096 := by omega
  have offset : (la + k) % 4096 = la % 4096 + k := by omega
  simp [AddressSpace.lookup, page, offset, Function.comp_def, Nat.add_assoc]

theorem locate_eq (space kind la size rest) :
    let all := (List.range' la size).map (space.lookup kind)
    locate space kind la size rest =
      if all.all Option.isSome then some (all.filterMap (fun a => a) ++ rest) else none := by
  fun_induction locate space kind la size rest with
  | case1 => rfl
  | case2 size rest _ part a found ih =>
    have tail : (List.range' (la + size - part) part).map (space.lookup kind) =
        (List.range' a part).map some := by
      refine List.ext_getElem (by simp) fun k _ inside => ?_
      simp only [List.length_map, List.length_range'] at inside
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
      rw [address_add k (by omega), found]
      rfl
    have parts : List.range' la size =
        List.range' la (size - part) ++ List.range' (la + size - part) part := by
      rw [show la + size - part = la + (size - part) by omega, List.range'_append_1]
      rw [Nat.sub_add_cancel (by omega)]
    have whole : ((List.range' a part).map some).all Option.isSome = true := by simp
    simp only [ih, parts, List.map_append, tail, List.all_append, whole, Bool.and_true]
    simp [Function.comp_def]
  | case3 size rest _ part missing =>
    refine (if_neg fun all => ?_).symm
    have inside : la + size - part ∈ List.range' la size := List.mem_range'_1.2 (by omega)
    cases missing ▸ List.all_eq_true.1 all _ (List.mem_map_of_mem inside)

theorem located_eq (x : Buffer) (space) :
    located x space = if x.accessible space then some (x.loc space) else none :=
  (locate_eq ..).trans (by rw [List.append_nil]; rfl)

/-! ## Memory for an agent with nothing buffered or prefetched -/

structure Clean (m : Memory Nat) (a : Agent Nat) : Prop where
  queue : m.buffer.get a = []
  copies : m.prefetched.get a = []

namespace Clean
variable {p : Profile} {m : Memory Nat} {a : Agent Nat} (clean : Clean m a)
include clean

theorem drained : m.drained a = true := Memory.drained_iff.2 clean.queue

theorem unfenced : m.fenced a = false := by rw [Memory.fenced, clean.queue]; rfl

theorem refetch : m.setPrefetched a [] = m := by rw [Memory.setPrefetched, ← clean.copies, set_get]

theorem note (kind loc) : m.noteWrites a kind loc = m := by
  rw [Memory.noteWrites, clean.copies]; exact clean.refetch

theorem jump : m.dropRewritten a = m := by
  rw [Memory.dropRewritten, clean.copies]; exact clean.refetch

theorem fetch (loc : Loc) : m.Serve p a (.fetch loc (some (loc.map m.contents.get))) m := by
  have := Memory.Serve.fetch (p := p) (m := m) (i := a) loc
  rwa [Memory.fetched_fresh fun _ _ => by rw [Memory.stale, clean.copies]; rfl,
    Memory.seenBy_drained clean.drained, clean.copies,
    show m.afterFetch a [] [] = m from clean.refetch] at this

theorem load (loc : Loc) :
    m.Serve p a (.load (loc.place (m.contents.read (8 * loc.length) loc))) m :=
  .load _ (by simp [Memory.canLoad, Memory.fenced, Memory.pending, forwardsWhole, clean.queue])
    ((Contents.holds_place rfl).2 (by rw [Memory.seenBy_drained clean.drained]))

theorem store (kind bytes) : m.Serve p a (.store kind bytes) (m.enqueue a (.write kind bytes)) := by
  have := Memory.Serve.store (p := p) (m := m) (i := a) kind bytes
  rwa [show (m.enqueue a _).noteWrites a _ _ = (m.noteWrites a _ _).enqueue a _ from rfl,
    clean.note] at this

theorem update (own : a.isProcessor) (loc : Loc) (new : loc.Value) :
    m.Serve p a (.rmw .lock (loc.change (m.contents.read _ loc) new))
      (m.overwrite (loc.place new)) := by
  have := Memory.Serve.rmw (p := p) (m := m) (i := a) .lock
    (loc.change (m.contents.read _ loc) new)
    clean.drained
    (by rw [Loc.oldBytes_change]; exact (Contents.holds_place rfl).2 rfl)
  rwa [own, show (m.land _ _).noteWrites a _ _ = (m.noteWrites a _ _).overwrite _ from rfl,
    clean.note, Loc.newBytes_change] at this

theorem flush (own : a.isProcessor) (e) : (m.enqueue a e).Internal p a (m.overwrite e.bytes) := by
  have := Memory.Internal.propagate (p := p) (m := m.enqueue a e) (i := a) [] e []
    (by simp [Memory.enqueue, Memory.setBuffer, get_set_self, clean.queue]) rfl
  simp only [own, Memory.land_true, Memory.enqueue, Memory.setBuffer, Memory.overwrite, set_set,
    List.append_nil] at this ⊢
  rwa [show m.buffer.set a [] = m.buffer by rw [← clean.queue, set_get]] at this

end Clean

/-! ## One thread of a fixed process -/

/-- `s` with another thread `i` and other contents. -/
def alter (s : UserMachine interface κ) (i : Nat) (t : Thread interface κ)
    (contents : Contents) : UserMachine interface κ :=
  { s.setThread i t with mem := { s.mem with contents } }

variable (setup i) in
def Next (s : UserMachine interface κ) (t : Thread interface κ) (ram : Ram)
    (t' : Thread interface κ) (ram' : Ram) : Prop :=
  Lts.Reachable (Step x86Isa setup.host setup.kernel) (alter s i t ram.contents)
    (alter s i t' ram'.contents)

variable {s : UserMachine interface κ} {ram ram' : Ram} {t t' : Thread interface κ} {r : Regs}

theorem alter_get {x} : (alter s i t x).threads.get i = t := Threads.get_set_self ..

theorem Clean.alter (clean : Clean s.mem (.processor i)) {x} :
    Clean { s.mem with contents := x } (.processor i) := ⟨clean.queue, clean.copies⟩

theorem Next.one {l m} (step : Step x86Isa setup.host setup.kernel (alter s i t ram.contents)
    (l, none) { (alter s i t ram.contents).setThread i t' with mem := m })
    (same : m = { s.mem with contents := ram'.contents } := by rfl) :
    Next setup i s t ram t' ram' := by
  refine .step .start (l := (l, none)) ?_
  simpa only [alter, UserMachine.setThread, Threads.set_set, same] using step

/-- A step that buffers a store, which then leaves the store buffer. -/
theorem Next.through {l e} (clean : Clean s.mem (.processor i))
    (step : Step x86Isa setup.host setup.kernel (alter s i t ram.contents) (l, none)
      { (alter s i t ram.contents).setThread i t' with
        mem := (alter s i t ram.contents).mem.enqueue (.processor i) e }) :
    Next setup i s t ram t' (ram.write e.bytes) := by
  have := (Lts.Reachable.start.step step).step (.memory (clean.alter.flush rfl e))
  simpa only [Next, alter, UserMachine.setThread, Threads.set_set, Ram.contents_write,
    Memory.overwrite] using this

theorem Next.translate {la acc a k}
    (found : ((s.seenBy setup.kernel i).space setup.kernel).lookup acc.kind la.toNat = some a) :
    Next setup i s (.running r false (.ask (.translate la acc) k)) ram
      (.running r false (k (.ok a))) ram := by
  have : ((s.seenBy setup.kernel i).space setup.kernel).translate la acc =
      .ok a := by rw [AddressSpace.translate, found]
  rw [← this]
  exact .one (.user alter_get (.answer .translate))

theorem Next.held (same : ram'.contents = ram.contents) : Next setup i s t ram t ram' := by
  rw [Next, same]; exact .start

variable (clean : Clean s.mem (.processor i))
include clean

theorem Next.fence {f k} :
    Next setup i s (.running r false (.ask (.fence f) k)) ram (.running r false (k ())) ram := by
  cases f with
  | buffered x => exact .through clean (.user alter_get (.answer (.fence (.buffered x))))
  | lfence => exact .one (.user alter_get (.answer (.fence (.lfence clean.alter.unfenced))))
  | drain => exact .one (.user alter_get (.answer (.fence (.drain clean.alter.drained))))
  | discardPrefetch =>
    exact .one (.user alter_get (.answer (.fence .discardPrefetch))) clean.alter.refetch
  | discardRewritten =>
    exact .one (.user alter_get (.answer (.fence .discardRewritten))) clean.alter.jump

theorem Next.serve {rest seed} {tlb : Tlb ((s.seenBy setup.kernel i).space setup.kernel)} :
    let v := serve setup.takes r ram tlb seed rest
    Next setup i s (.running r false rest) ram (.running v.saved false v.rest) v.ram := by
  induction rest generalizing r ram tlb seed with
  | ask q k ih =>
    cases q <;> (try cases ‹RmwKind›) <;> unfold Runner.serve
    case any => exact .trans (one (.user alter_get (.answer (.any (uniform_le ..))))) (ih _)
    case choice =>
      exact .trans (one (.user alter_get (.answer (.choice (Policy.admits_pick ..))))) (ih _)
    case translate la acc =>
      obtain ⟨_, _, same, e⟩ := tlb.address_eq ram acc.kind la.toNat _
      rw [e]
      refine .trans (held same) ?_
      dsimp only
      split
      next found => exact .trans (translate found) (ih _)
      next => exact .start
    case fetch =>
      exact .trans (one (.user alter_get (.answer (.fetch (clean.alter.fetch _))))) (ih _)
    case load =>
      rw [Ram.read_eq]
      exact .trans (one (.user alter_get (.answer (.exact (clean.alter.load _))))) (ih _)
    case store =>
      exact .trans (through clean (.user alter_get (.answer (.store (clean.alter.store ..)))))
        (ih _)
    case rmw.lock =>
      rw [Ram.read_eq]
      refine .trans (one (.user alter_get (.answer (.update (clean.alter.update rfl ..)))) ?_) (ih _)
      rw [Ram.contents_write]; rfl
    case fence => exact .trans (fence clean) (ih _)
    case persist =>
      exact .trans (one (.user alter_get (.answer .persist))) (ih _)
    all_goals exact .start
  | _ => exact .start

/-! ## Starting an instruction -/

omit clean in
theorem Next.restart {saved}
    (ok : usual (setup.system (setup.kernel.hasTiles (s.seenBy setup.kernel i).kernel i)) r = true) :
    Next setup i s (.running saved false (.ret r)) ram
      (.running r false (instructionCycle.run (setup.host.cfg.cpu 0) r)) ram := by
  simp only [usual, Bool.and_eq_true, same_iff, settled_iff] at ok
  have mode : UserMode setup.host r.system := ok.1.1 ▸ (setup.userMode _).1
  rw [← mode.cycle]
  exact .trans (one (.user alter_get (.commit (beq_iff_eq.2 mode.ring3))))
    (one (.user alter_get (.start 0 (ok.1.1 ▸ setup.userMode _) ok.1.2)))

variable (setup i s ram r) in
/-- The process gives this answer and changes nothing else. -/
def Quiet (q : Req) (a : q.Ans) : Prop :=
  ∀ k, Next setup i s (.running r false (.ask q k)) ram (.running r false (k a)) ram

omit clean in
theorem Next.leads {x y} (h : Leads (Quiet setup i s ram r) x y) :
    Next setup i s (.running r false x) ram (.running r false y) ram := by
  induction h with
  | refl => exact .start
  | ask x _ ih => exact (x ..).trans ih

theorem reads : Reads (Quiet setup i s ram r) fun y => ram.contents.get y.1 = y.2 := by
  intro block held k
  rw [← List.map_congr_left held, ← Function.comp_def, ← List.map_map]
  exact .one (.user alter_get (.answer (.fetch (clean.alter.fetch _))))

omit clean in
theorem fetches {bytes : List Byte} {la : U64} {a : Nat}
    (found : ((s.seenBy setup.kernel i).space setup.kernel).lookup .execute la.toNat = some a)
    (held : holds ram a bytes = true) (low : la.toNat < 2 ^ 47)
    (room : la.toNat % 4096 + bytes.length ≤ 4096) :
    Fetches (Quiet setup i s ram r) (fun y => ram.contents.get y.1 = y.2) la bytes := by
  induction bytes generalizing la a with
  | nil => trivial
  | cons b rest ih =>
    simp only [holds, Bool.and_eq_true, beq_iff_eq, List.length_cons] at held room
    refine ⟨low, ⟨a, fun _ => .translate found, held.1⟩, ?_⟩
    · cases rest with
      | nil => trivial
      | cons =>
        have next : (la + 1#64).toNat = la.toNat + 1 := by unfold Bits.toNat at *; bv_omega
        simp only [List.length_cons] at room
        refine ih (a := a + 1) ?_ held.2 (by omega) (by simp only [List.length_cons]; omega)
        rw [next, address_add 1 (by omega), found]
        rfl

theorem Next.burst {fuel memo seed} {v : View ((s.seenBy setup.kernel i).space setup.kernel)} :
    let system := setup.system (setup.kernel.hasTiles (s.seenBy setup.kernel i).kernel i)
    let w := (runInstructions setup (setup.host.cfg.cpu 0) system v memo seed fuel).state
    Next setup i s (.running v.saved false v.rest) v.ram (.running w.saved false w.rest) w.ram := by
  induction fuel generalizing v memo seed with
  | zero => exact .start
  | succ fuel ih =>
    refine .trans (serve clean (seed := seed) (tlb := v.tlb)) ?_
    unfold Runner.runInstructions
    split
    case h_2 => exact .start
    rename_i r ram tlb served
    rw [served]
    split
    case isFalse => exact .start
    rename_i ok
    have ok := (Bool.and_eq_true_iff.1 ok).1
    obtain ⟨_, _, same, e⟩ := tlb.address_eq ram .execute r.rip.toNat _
    rw [e]
    refine .trans (held same) (.trans (restart ok) ?_)
    dsimp only
    split
    case h_2 => exact ih (v := ⟨_, _, _, _⟩)
    rename_i d hit
    have fits := (Option.filter_eq_some_iff.1 hit).2
    simp only [d.counted, Bool.and_eq_true, decide_eq_true_eq] at fits ⊢
    obtain ⟨a, found⟩ := Option.isSome_iff_exists.1 fits.1.1
    simp only [usual, Bool.and_eq_true, same_iff, settled_iff, decide_eq_true_eq] at ok
    have ⟨⟨system, settled⟩, long, low⟩ := ok
    rw [found] at fits
    refine .trans (leads (cycle_leads (host := setup.host) ?_ settled long ?_
      (fetches found fits.2 low fits.1.2) (reads clean))) (ih (v := ⟨_, _, _, _⟩))
    · rw [system]; exact (setup.userMode _).1
    · have mode on := (setup.userMode on).1
      simpa only [system, decodeBytes, Setup.parser, dialect, (mode _).osxsave, (mode _).xcr0.1]
        using d.fed

omit clean

theorem located_some {x space loc} (found : located x space = some loc) : loc = x.loc space :=
  Option.some.inj (Option.ite_none_right_eq_some.1 (located_eq .. ▸ found)).2.symm

variable (setup) in
theorem inKernel (clean : Clean s.mem (.processor i)) {pins q k a e u}
    (answer : KernelAnswer setup.host setup.kernel
      ((s.setThread i (.inKernel pins (.ask q k))).seenBy setup.kernel i) i q a e u) :
    Step x86Isa setup.host setup.kernel (s.setThread i (.inKernel pins (.ask q k))) (.progress i, e)
      (u.setThread i (.inKernel (q.pinsAfter
        ((s.seenBy setup.kernel i).reach setup.kernel) pins) (k a))) :=
  .kernel (Threads.get_set_self ..) (.answer answer) clean.unfenced

theorem Steps.transfer {s : RunState κ} {pins rest} (clean : Clean s.machine.mem (.processor i)) :
    Steps setup.host setup.kernel (s.set i (.inKernel pins rest))
      (transfer setup s i pins rest) := by
  fun_induction Runner.transfer setup s i pins rest with
  | case1 s pins buffer k _ loc found _ ih =>
    cases located_some found
    have step := inKernel setup clean (pins := pins) (k := k) .pinRead
    simp only [UserMachine.setThread, UserMachine.seenBy, Threads.set_set,
      Memory.seenBy_drained clean.drained] at step
    refine .trans ?_ (ih clean)
    simp only [Steps, Split.set_machine]
    exact .step .start step
  | case3 s pins buffer k _ loc found ih =>
    cases located_some found
    have step := inKernel setup clean (pins := pins) (k := k) .pin
    simp only [UserMachine.setThread, UserMachine.seenBy, Threads.set_set] at step
    refine .trans ?_ (ih clean)
    simp only [Steps, Split.set_machine]
    exact .step .start step
  | case5 s pins buffer k _ loc found _ ih =>
    cases located_some found
    have step := inKernel setup clean (pins := pins) (k := k) (.pinLoose [])
    rw [UserMachine.input_one (List.forall_mem_nil _)] at step
    simp only [UserMachine.setThread, UserMachine.seenBy, Threads.set_set,
      Memory.seenBy_drained clean.drained] at step
    refine .trans ?_ (ih clean)
    simp only [Steps, Split.set_machine]
    exact .step .start step
  | case7 s pins a bytes k _ loc found ih =>
    cases located_some found
    refine .trans ?_ (ih ⟨clean.queue, clean.copies⟩)
    have step := inKernel setup clean (pins := pins) (k := k) (.store (clean.store ..))
    have := (Lts.Reachable.start.step step).step (.memory (clean.flush rfl _))
    simp only [Steps, Split.machine, Split.with, Split.mem, Split.set, Live.expand_set,
      UserMachine.setThread, UserMachine.seenBy, Threads.set_set, Ram.place_eq,
      Ram.contents_write] at this ⊢
    exact this
  | case9 s pins f k _ _ ih =>
    have step := inKernel setup clean (pins := pins) (k := k) (.getModify (f := f))
    simp only [UserMachine.setThread, UserMachine.seenBy, Threads.set_set] at step
    refine .trans ?_ (ih clean)
    simp only [Steps, Split.set_machine]
    exact .step .start step
  | _ => exact .refl

theorem Steps.hurry {s : RunState κ} {memo seed fuel} :
    Steps setup.host setup.kernel s (runFast setup s i memo seed fuel).state := by
  unfold Runner.runFast
  split
  · exact .refl
  rename_i ok
  have clean : Clean s.machine.mem (.processor i) := by
    simp only [Split.clean, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
      List.isEmpty_iff] at ok
    exact ⟨ok.1, ok.2⟩
  have same {t} (now : s.threads.get i = t) (present : t ≠ .absent) :
      Steps setup.host setup.kernel s (s.set i t) := by
    rw [← now, ← Split.get_machine] at *
    rw [Steps, Split.set_machine, UserMachine.setThread, Threads.set_get present]
    exact .start
  split
  next now =>
    refine (same now nofun).trans ?_
    simp only [Steps, Split.machine, Split.set, Live.expand_set]
    exact Next.burst clean (v := ⟨_, _, _, _⟩)
  next now => exact (same now nofun).trans (.transfer clean)
  next => exact .refl

end X86.User.Runner
