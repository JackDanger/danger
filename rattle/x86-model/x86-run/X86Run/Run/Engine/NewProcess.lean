-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Proofs.Load
import X86Run.Run.Engine.Turn

/-! A child or a new program is a process of its own, which starts from a state that was
reached. -/
namespace X86.User.Runner
attribute [local simp] Linux.PageRange.stop
open Linux
variable (setup : Setup State) (boot : Boot) (file : File) (launch : Launch)

/-- The current process, as the first and only one. -/
def detach (x : State) : State :=
  pruneCache { x with
    isRoot := true, firstThread := 0, parent := none, sharers := [], otherSpaces := []
    rootStatus := none, family := .empty }

/-- The child keeps the numbers of the frames. -/
def childOf (b : ForkChild interface State) (x : State) : Option State := do
  let .forked id .. := b.notice none x | none
  let y ← b.admit 0 0 { x with groupExit := none }
  let z ← y.focus y.spaces (·.pid == id)
  pure (detach (setBorn id { z with touched := x.touched }))

/-- No frame is in use, and thread `i` is the first and only one. Children that have left the model
stay known, unless a wait may have collected them. -/
def emptied (i : Nat) (x : State) : State :=
  let known := x.family.children.filter fun c => !c.inModel && x.family.waiters.isEmpty
  { detach x with
    frames := ⟨0, .const false, [], .const false⟩, threads := [0]
    tasks := [{ x.task i with thread := 0 }], family := ⟨known, x.family.births, []⟩ }

def single (x : State) (u : UserRegs) (entry : KernelEntry) (contents : Contents) :
    UserMachine interface State where
  threads := [.inKernel .empty (setup.kernel.enter 0 u entry)]
  kernel := x
  mem := .initial contents
  status := none

/-- The first program and what comes of it. -/
inductive Origin : UserMachine interface State → Prop
  | initial {s} (loaded : Loaded s boot file launch) : Origin s
  | fork {s t i pins b k x} (started : Origin s)
      (path : Lts.Reachable (Step x86Isa setup.host setup.kernel) s t)
      (asks : t.threads.get i = .inKernel pins (.ask (.fork b) k))
      (child : childOf b (t.seenBy setup.kernel i).kernel = some x) :
      Origin (single setup x b.regs .forked t.mem.contents)
  | exec {s t i g y} (started : Origin s)
      (path : Lts.Reachable (Step x86Isa setup.host setup.kernel) s t)
      (ends : ending setup.kernel t.kernel i (t.threads.get i) = some (.replaced g))
      (loads : Loads (emptied i (t.seenBy setup.kernel i).kernel) 0 g y) :
      Origin (single setup y.state y.regs .signal y.contents)

def fileOfArray (bytes : Array Byte) : File := ⟨bytes.size, (bytes.getD · 0#8)⟩

theorem fileOfArray_eq (bytes : List Byte) : fileOfArray bytes.toArray = .ofList bytes := by
  simp [fileOfArray, File.ofList]

/-- Above the files and the vDSO, only the start of the stack is written. -/
def ramOf (f : File) (given : Launch) (x : LoaderChoices) : Ram :=
  (Elf.parse f).elim (.of (.const 0#8) 0) fun e =>
    let p := Load.program boot given x f e
    let l := Load.interpreter p boot given x
    let v := Load.vdsoPages p l boot given x
    let pieces := (Load.stack p l boot given x).pieces (Load.stackTop given x)
    (Ram.of (Load.image p l boot given x)
      (max p.stop (max (l.elim 0 (·.stop)) ((v.first + v.count) * pageBytes)))).write
      (pieces.flatMap fun y => (List.range' y.1 y.2.length).zip y.2)

theorem byteOf_above {i : Image} {a} (above : i.stop ≤ a) : Load.byteOf i a = 0#8 := by
  match found : Load.segmentAt i a with
  | none => rw [Load.byteOf, found]; rfl
  | some g =>
    have ⟨_, member, covered⟩ := Load.segmentAt_found found
    have := And.intro (Elf.Segment.covers_iff.1 covered) (Elf.stop_le_highest (low := 0) member)
    exact absurd above (by unfold Image.stop Elf.stop Elf.highest at *; omega)

theorem ramOf_contents {boot f given x l} (ok : Linux.load boot f given x = some l) :
    (ramOf boot f given x).contents = l.mem.contents := by
  obtain ⟨e, parsed, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 ok).2
  rw [ramOf, parsed, Option.elim, Ram.contents_write, Ram.contents_of fun (a : Nat) above => ?_]
  · rfl
  simp only [Load.image, Load.imageWith, Table.get_ofFn, Nat.max_le, pageBytes] at above ⊢
  split
  · exact byteOf_above above.1
  rw [if_neg (by simp [PageRange.contains]; omega)]
  cases found : Load.interpreter ..
  · rfl
  · exact byteOf_above (by simpa [found] using above.2.1)

namespace Reached
variable {setup boot file launch}

def loaded {x l} (ok : Linux.load boot file launch x = some l) :
    Reached setup (Origin setup boot file launch) :=
  first l (.initial (load_loaded ok)) (let ⟨_, _, same, _⟩ := load_loaded ok; same ▸ rfl)
    (ramOf boot file launch x) (ramOf_contents ok) (.replicate (2 ^ 20) none) 0

variable (x : Reached setup (Origin setup boot file launch)) (i : Nat)

def child : Option (Reached setup (Origin setup boot file launch)) :=
  let ⟨s, reachable, memo, time, _⟩ := x
  match asks : s.threads.get i with
  | .inKernel _ (.ask (.fork b) _) => (childOf b (s.seen setup.kernel i)).pmap (fun _ made =>
    first _ (let ⟨_, started, path⟩ := reachable; .fork started path (s.get_machine ▸ asks) made)
      rfl s.ram rfl memo time) fun _ made => made
  | _ => none

/-- The next program, if it can be loaded. -/
def nextProgram {g} (ends : x.state.ending setup i = some (.replaced g)) (random : Bits 128) :
    Option (Reached setup (Origin setup boot file launch)) :=
  let old := emptied i (x.state.seen setup.kernel i)
  let given := { old.nextLaunch 0 g with interpreter := fileOfArray g.interpreter.toArray }
  (Linux.load old.boot (fileOfArray g.file.toArray) given ⟨random, old.pid⟩).pbind fun l ok =>
  match ready : l.threads.get 0 with
  | .ready u =>
    have origin : Origin setup boot file launch
        (single setup (stateAfterExec 0 l.kernel old) u .signal l.mem.contents) := by
      obtain ⟨_, started, path⟩ := x.reachable
      simp only [given, fileOfArray_eq] at ok
      rw [Split.ending, ← Split.get_machine] at ends
      exact .exec (y := ⟨_, u, _, _, _⟩) started path ends ⟨rfl, l, load_loaded ok, ready, rfl⟩
    some (first _ origin rfl _ (ramOf_contents ok :) x.memo x.time)
  | _ => none

end Reached
end X86.User.Runner
