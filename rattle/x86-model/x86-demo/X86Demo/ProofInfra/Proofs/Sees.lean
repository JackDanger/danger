-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Lent
public import X86Demo.ProofInfra.Follows

/-! Memory as the only agent with buffered stores sees it. -/

@[expose] public section
namespace X86.User
variable {p : Profile} {f : Footprint} {m m' : Memory Nat} {i : Agent Nat}
  {seen : Contents}

theorem Footprint.Same.write {t : Contents} (same : f.Same seen t) (bytes : Bytes) :
    f.Same (seen.write bytes) (t.write bytes) := by
  intro a stable
  rw [Contents.get_write, Contents.get_write, same a stable]

theorem Footprint.Valid.code_write (valid : f.Valid) {bytes : Bytes} (writes : f.Writes bytes.loc)
    {a} (code : f.code a) : (seen.write bytes).get a = seen.get a := by
  rw [Contents.get_write]
  exact written_outside fun inside => (valid a code).2 (writes a inside)

theorem AllCopies.drop {P} (all : AllCopies P m.prefetched) (drops) :
    AllCopies P (dropPrefetched m drops).prefetched
  | .processor _, x, held => all _ x (List.mem_filter.1 held).1
  | .device _, x, held => all _ x held

namespace Sees
variable (sees : Sees f m i seen)
include sees

theorem internal {a} (step : m.Internal p a m') : Sees f m' i seen := by
  have own : a = i := Decidable.byContradiction fun other =>
    nomatch (busy_of_internal step).symm.trans (sees.drained a other)
  subst own
  have same := step.seenBy ▸ sees.same
  have copies := AllCopies.internal sees.copies step
  cases step with
  | propagate older e newer queue =>
    refine ⟨fun b other => ?_, fun e held => sees.buffered e ?_, same, copies⟩
    · exact (drained_setQueue other).trans (sees.drained b other)
    · rw [queue_setQueue, List.mem_append] at held
      rw [queue, List.mem_append]
      exact held.imp_right (.tail _)
  | repeatStore => exact ⟨sees.drained, sees.buffered, same, copies⟩

theorem setPrefetched {a copies}
    (kept : ∀ x, x ∈ copies → x ∈ m.prefetched.get a) : Sees f (m.setPrefetched a copies) i seen :=
  ⟨sees.drained, sees.buffered, sees.same,
    AllCopies.set sees.copies fun x held => sees.copies a x (kept x held)⟩

theorem dropCopies {drops} : Sees f (dropPrefetched m drops) i seen :=
  ⟨sees.drained, sees.buffered, sees.same, AllCopies.drop sees.copies drops⟩

theorem noteWrites (kind) (loc : Loc) : Sees f (m.noteWrites i kind loc) i seen :=
  ⟨sees.drained, sees.buffered, sees.same, AllCopies.note sees.copies kind loc⟩

theorem load {w loc} {v : Bits w} (size : w = 8 * List.length loc)
    (served : m.Serve p i (.load (Loc.place loc v)) m') :
    v = (m.view i).read w loc ∧ Sees f m' i seen := by
  cases served with
  | load _ _ current => exact ⟨(Contents.holds_place size).1 current, sees⟩

variable (valid : f.Valid)
include valid

/-- Every agent sees the same code. -/
theorem code (a) {b} (code : f.code b) : (m.view a).get b = seen.get b := by
  rw [← sees.same b (valid b code).1]
  by_cases own : a = i
  · rw [own]
  · rw [Memory.seenBy_drained (sees.drained a own)]
    exact (seenBy_free fun e held inside => (valid b code).2 (sees.buffered e held b inside)).symm

theorem free (a) {b} (code : f.code b) : ∀ e ∈ m.buffer.get a, b ∉ e.bytes.loc := by
  by_cases own : a = i
  · exact fun e held inside => (valid b code).2 (sees.buffered e (own ▸ held) b inside)
  · rw [Memory.drained_iff.1 (sees.drained a own)]
    nofun

theorem addCopy {a b} : Sees f (m.addPrefetched a b) i seen :=
  ⟨sees.drained, sees.buffered, sees.same, AllCopies.add sees.copies b
    (fun code => (Memory.codeView_free (sees.free valid a code)).trans (sees.code valid a code))
    fun _ => sees.code valid a⟩

theorem fetch {loc b} (code : ∀ a, a ∈ loc → f.code a) (served : m.Serve p i (.fetch loc b) m') :
    b = some (loc.map seen.get) ∧ Sees f m' i seen := by
  obtain ⟨rfl, _, kept, rfl⟩ := served.fetch_fresh (fun x held y inside used =>
    (sees.copies i x held y inside (code _ used)).trans (sees.code valid i (code _ used)).symm)
    fun a used => sees.free valid i (code a used)
  exact ⟨congrArg some (List.map_congr_left fun a x => sees.code valid i (code a x)),
    sees.setPrefetched fun _ held => kept.subset held⟩

theorem copies_write {bytes : Bytes} (writes : f.Writes bytes.loc) :
    AllCopies (fun y => f.code y.1 → y.2 = (seen.write bytes).get y.1) m.prefetched :=
  fun a x held y inside code => by
    rw [valid.code_write writes code, sees.copies a x held y inside code]

theorem enqueue {e : BufferEntry} (writes : f.Writes e.bytes.loc) :
    Sees f (m.enqueue i e) i (seen.write e.bytes) where
  drained a other := (drained_setQueue other).trans (sees.drained a other)
  buffered := by
    rw [Memory.enqueue, queue_setQueue]
    exact List.forall_mem_append.2 ⟨sees.buffered, List.forall_mem_singleton.2 writes⟩
  same := seenBy_enqueue (m := m) e ▸ sees.same.write e.bytes
  copies := sees.copies_write valid writes

theorem enqueueAll {pieces : List BufferEntry} {seen' : Contents}
    (writes : f.Writes (Bytes.loc (pieces.flatMap (·.bytes))))
    (same : f.Same seen' ((m.view i).write (pieces.flatMap (·.bytes)))) :
    Sees f (enqueueAll m i pieces) i seen' := by
  induction pieces generalizing m seen with
  | nil =>
    exact ⟨sees.drained, sees.buffered, same, fun a x held y inside code =>
      (sees.copies a x held y inside code).trans
        ((sees.same _ (valid _ code).1).symm.trans (same _ (valid _ code).1))⟩
  | cons e _ ih =>
    rw [List.flatMap_cons] at writes same
    rw [Contents.write, List.foldl_append, ← Contents.write, ← Contents.write,
      ← seenBy_enqueue] at same
    rw [Bytes.loc, List.map_append] at writes
    have ⟨here, rest⟩ := List.forall_mem_append.1 writes
    exact ih { sees.enqueue valid here with copies := (sees.copies_write valid here).missing _ }
      rest same

theorem land {noticed} {bytes : Bytes} (writes : f.Writes bytes.loc)
    (free : ∀ a, a ∈ bytes.loc → ∀ e, e ∈ m.buffer.get i → a ∉ e.bytes.loc) :
    Sees f (m.land noticed bytes) i (seen.write bytes) where
  drained := sees.drained
  buffered := sees.buffered
  same := show f.Same _ ((m.overwrite bytes).view i) from
    seenBy_overwrite free ▸ sees.same.write bytes
  copies := (sees.copies_write valid writes).land _ _

theorem store {kind} {bytes : Bytes} (writes : f.Writes bytes.loc)
    (served : m.Serve p i (.store kind bytes) m') : Sees f m' i (seen.write bytes) := by
  cases served with
  | store => exact (sees.enqueue valid (e := .write kind bytes) writes).noteWrites _ _

theorem update {who} {loc : Loc} {old new : loc.Value} (writes : f.Writes loc)
    (served : m.Serve p i (.rmw who (loc.change old new)) m') :
    old = (m.view i).read _ loc ∧ Sees f m' i (seen.write (loc.place new)) := by
  cases served with
  | rmw _ _ ready current =>
    have free := Memory.canUpdate_free ready
    rw [← newBytes_loc, Loc.newBytes_change, Loc.place_loc] at free
    rw [Loc.oldBytes_change, Contents.holds_place rfl] at current
    rw [Loc.newBytes_change]
    refine ⟨?_, (sees.land valid ?_ ?_).noteWrites _ _⟩
    · rw [current, Contents.read_congr _ fun a inside => seenBy_free (free a inside)]
    · rwa [Loc.place_loc]
    · rwa [Loc.place_loc]

theorem fence {x} (served : m.Serve p i (.fence x) m') : Sees f m' i seen := by
  cases served with
  | buffered k => exact sees.enqueue valid (e := .fence k) nofun
  | lfence => exact sees
  | drain => exact sees
  | discardPrefetch => exact sees.setPrefetched nofun
  | discardRewritten => exact sees.setPrefetched fun _ held => (List.mem_filter.1 held).1

end Sees
end X86.User
