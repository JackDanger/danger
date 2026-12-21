-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Bytes
public import X86User.Exec.Load
public import X86User.Proofs.Stack
public import X86User.Theorems

/-! The process that `load` builds is a loaded process. -/

@[expose] public section
namespace X86.User
attribute [local simp] Linux.PageRange.stop

/-! ## Consecutive bytes -/

section
variable {a x : Nat} {b : Byte} {bytes : List Byte}

theorem written_append (first second : Bytes) :
    byteAfter x b (first ++ second) = byteAfter x (byteAfter x b first) second := List.foldl_append

theorem written_apart (apart : x < a ∨ a + bytes.length ≤ x) :
    byteAfter x b ((List.range' a bytes.length).zip bytes) = b := by
  refine written_outside ?_
  rw [Bytes.loc, List.map_fst_zip (Nat.le_of_eq List.length_range'), List.mem_range'_1]
  omega

theorem written_within {i : Nat} (within : i < bytes.length) :
    some (byteAfter (a + i) b ((List.range' a bytes.length).zip bytes)) = bytes[i]? := by
  induction bytes generalizing a b i with
  | nil => cases within
  | cons first bytes ih =>
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, written_cons]
    cases i with
    | zero => simp [written_apart]
    | succ i =>
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact ih (Nat.lt_of_succ_lt_succ within)

end

/-! ## Segments -/

namespace Elf
variable {a low : Nat} {g : Segment} {segments : List Segment}

theorem Segment.covers_iff : g.contains a =
    true ↔ g.pageStart ≤ a ∧ a < g.pageEnd := by simp [contains]

theorem Segment.start_le_stop (g : Segment) : g.pageStart ≤ g.pageEnd := by
  unfold pageStart pageEnd pageBytes
  omega

theorem Segment.covers_page (covered : g.contains a = true) :
    g.contains (a / pageBytes * pageBytes) = true := by
  rw [covers_iff] at covered ⊢
  unfold pageStart pageEnd pageBytes at *
  omega

theorem ordered_cons :
    ordered low (g :: segments) = true ↔ low ≤ g.pageStart ∧ ordered g.pageEnd segments = true := by
  simp [ordered]

theorem ordered_member (order : ordered low segments = true) (member : g ∈ segments) :
    low ≤ g.pageStart := by
  induction segments generalizing low with
  | nil => cases member
  | cons first rest ih =>
    have ⟨above, order⟩ := ordered_cons.1 order
    cases member with
    | head => exact above
    | tail _ member =>
      exact Nat.le_trans above (Nat.le_trans first.start_le_stop (ih order member))

theorem ordered_find (order : ordered low segments = true) (member : g ∈ segments)
    (covered : g.contains a = true) : segments.find? (·.contains a) = some g := by
  induction segments generalizing low with
  | nil => cases member
  | cons first rest ih =>
    have ⟨_, order⟩ := ordered_cons.1 order
    cases member with
    | head => exact List.find?_cons_of_pos covered
    | tail _ member =>
      have later := ordered_member order member
      have inside := (Segment.covers_iff.1 covered).1
      rw [List.find?_cons_of_neg (by rw [Segment.covers_iff]; omega)]
      exact ih order member

theorem ordered_first (order : ordered low segments = true) (member : g ∈ segments) :
    (segments.map (·.pageStart)).headD 0 ≤ g.pageStart := by
  cases member with
  | head => exact .refl
  | tail first member =>
    exact Nat.le_trans first.start_le_stop (ordered_member (ordered_cons.1 order).2 member)

def highest (low : Nat) (segments : List Segment) : Nat :=
  segments.foldl (fun a g => max a g.pageEnd) low

theorem le_highest : low ≤ highest low segments := by
  induction segments generalizing low with
  | nil => exact Nat.le_refl low
  | cons first rest ih => exact Nat.le_trans (Nat.le_max_left low first.pageEnd) ih

theorem stop_le_highest (member : g ∈ segments) : g.pageEnd ≤ highest low segments := by
  induction member generalizing low with
  | head => exact Nat.le_trans (Nat.le_max_right low g.pageEnd) le_highest
  | tail _ _ ih => exact ih

theorem first_bounds (segments : List Segment) :
    (segments.map (·.pageStart)).headD 0 ≤ highest 0 segments ∧
      (segments.map (·.pageStart)).headD 0 % 4096 = 0 := by
  cases segments with
  | nil => exact ⟨.refl, rfl⟩
  | cons g _ =>
    exact ⟨Nat.le_trans g.start_le_stop (stop_le_highest (.head _)), Nat.mul_mod_left ..⟩

theorem highest_induction {P : Nat → Prop} (start : P low) (each : ∀ g ∈ segments, P g.pageEnd) :
    P (highest low segments) := by
  induction segments generalizing low with
  | nil => exact start
  | cons first rest ih =>
    refine ih (low := max low first.pageEnd) ?_ fun g member => each g (.tail _ member)
    rw [Nat.max_def]
    split
    · exact each first (.head _)
    · exact start

abbrev PartOf (g s : Segment) : Prop :=
  g.pageEnd ≤ s.pageEnd ∧ g.executable = s.executable ∧ (s.readable → g.readable)

theorem below_part (s : Segment) (limit : Nat) : PartOf (s.below limit) s := by
  unfold Segment.below
  split
  · exact ⟨.refl, rfl, id⟩
  · refine ⟨?_, rfl, id⟩
    simp only [leb_iff, Segment.pageEnd, pageBytes] at *
    omega

theorem parts_part {s : Segment} (member : g ∈ s.parts) : PartOf g s := by
  simp only [Segment.parts, Bool.or_eq_true, leb_iff] at member
  split at member
  · exact List.mem_singleton.1 member ▸ ⟨.refl, rfl, id⟩
  have more : s.fileSize < s.memSize := Nat.lt_of_not_le fun le => by simp_all
  obtain _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ := member
  all_goals
    refine ⟨?_, rfl, by simp⟩
    simp only [Segment.pageStart, Segment.pageEnd, pageBytes]
    (try split) <;> omega

theorem above_part (s : Segment) (limit : Nat) (size : (s.above limit).memSize ≠ 0) :
    PartOf (s.above limit) s := by
  unfold Segment.above at *
  split at size <;> simp only [*, if_true, if_false, Bool.false_eq_true]
  · exact ⟨.refl, rfl, id⟩
  · refine ⟨?_, rfl, id⟩
    simp only [Segment.pageEnd, pageBytes] at *
    omega

abbrev From (segments : List Segment) (g : Segment) : Prop :=
  g.memSize ≠ 0 ∧ ∃ s ∈ segments, PartOf g s

theorem mem_over {s old} (own : s ∈ segments) (each : ∀ g ∈ old, From segments g) :
    ∀ g ∈ s.over old, From segments g := fun g member => by
  have ⟨part, size⟩ := List.mem_filter.1 member
  have size : g.memSize ≠ 0 := by simpa using size
  have cut {t} (inside : t ∈ old) (p : PartOf g t) : From segments g :=
    have ⟨_, u, there, q⟩ := each t inside
    ⟨size, u, there, Nat.le_trans p.1 q.1, p.2.1.trans q.2.1, p.2.2 ∘ q.2.2⟩
  simp only [List.mem_append, List.mem_map] at part
  obtain (⟨t, inside, rfl⟩ | part) | ⟨t, inside, rfl⟩ := part
  · exact cut inside (below_part ..)
  · exact ⟨size, s, own, parts_part part⟩
  · exact cut inside (above_part _ _ size)

theorem mem_mappings (member : g ∈ mappings segments) : From segments g :=
  List.foldlRecOn (motive := fun old => ∀ g ∈ old, From segments g) segments _ (b := [])
    nofun (fun _ each _ own => mem_over own each) g member

theorem over_reaches {s : Segment} {old : List Segment} (size : s.memSize ≠ 0)
    (past : a < s.pageEnd ∨ ∃ g ∈ old, g.memSize ≠ 0 ∧ a < g.pageEnd) :
    ∃ g ∈ s.over old, g.memSize ≠ 0 ∧ a < g.pageEnd := by
  simp only [Segment.over, List.mem_filter, List.mem_append, List.mem_map, bne_iff_ne]
  by_cases own : a < s.pageEnd
  · have ⟨g, member, _⟩ : ∃ g ∈ s.parts, g.memSize ≠ 0 ∧ a < g.pageEnd := by
      simp only [Segment.parts, Segment.pageStart, Segment.pageEnd, pageBytes, beq_iff_eq] at *
      repeat' split
      all_goals simp <;> omega
    exact ⟨g, by simp [*]⟩
  have ⟨g, member, _⟩ := past.resolve_left own
  have : (g.above s.pageEnd).memSize ≠ 0 ∧ a < (g.above s.pageEnd).pageEnd := by
    simp only [Segment.above, leb_iff]
    split <;> simp only [Segment.pageEnd, pageBytes] at * <;> omega
  exact ⟨_, ⟨.inr ⟨g, member, rfl⟩, this.1⟩, this⟩

theorem over_above {s : Segment} {old : List Segment} (own : a ≤ s.pageStart)
    (each : ∀ g ∈ old, a ≤ g.addr) : ∀ g ∈ s.over old, a ≤ g.addr := fun g member => by
  simp only [Segment.over, List.mem_filter, List.mem_append, List.mem_map] at member
  obtain (⟨t, inside, rfl⟩ | part) | ⟨t, inside, rfl⟩ := member.1
  all_goals grind [Segment.below, Segment.above, Segment.parts, Segment.pageStart, Segment.pageEnd,
    leb_iff]

theorem first_le {f e} (parsed : parse f = some e) (movable : e.kind = .dyn)
    (alone : e.interpreter = none) : ∀ g ∈ e.segments, firstAddr f / 4096 * 4096 ≤ g.addr := by
  simp only [parse, ofHeaders, Option.ite_none_right_eq_some, Option.bind_eq_some_iff,
    Option.filter_eq_some_iff, Option.some.injEq, Bool.and_eq_true] at parsed
  obtain ⟨_, _, _, ⟨_, table, ⟨⟨⟨⟨_, first⟩, _⟩, _⟩, _⟩, rfl⟩, _⟩ := parsed
  rw [firstAddr, table, Option.bind_some, ← List.head?_filter (p := ProgramHeader.isLoad)]
  generalize List.filter ProgramHeader.isLoad _ = all at *
  obtain _ | ⟨h, rest⟩ := all
  · cases first
  refine List.foldlRecOn (motive := fun old : List Segment => ∀ g ∈ old, _ ≤ g.addr) _ _ nofun
    fun _ each s member => over_above ?_ each
  cases movable
  simp [firstSegmentOk, Option.map_eq_none_iff.1 alone, Segment.pageStart, pageBytes] at *
  grind

theorem first_lt {f e} (parsed : parse f = some e) : firstAddr f < e.stop := by
  simp only [parse, ofHeaders, Option.ite_none_right_eq_some, Option.bind_eq_some_iff,
    Option.filter_eq_some_iff, Option.some.injEq, Bool.and_eq_true] at parsed
  obtain ⟨_, _, _, ⟨_, table, ⟨⟨⟨⟨⟨valid, _⟩, first⟩, _⟩, _⟩, _⟩, rfl⟩, _⟩ := parsed
  rw [firstAddr, table, Option.bind_some, ← List.head?_filter]
  generalize List.filter ProgramHeader.isLoad _ = all at *
  obtain _ | ⟨h, rest⟩ := all
  · cases first
  have size (k : ProgramHeader) (member : k ∈ h :: rest.filter (!·.segment.isEmpty)) :
      k.segment.memSize ≠ 0 := by
    have := List.all_eq_true.1 valid k member
    simp_all [Segment.valid]
  have ⟨g, member, past⟩ := List.foldlRecOn
    (motive := fun old : List Segment => ∃ g ∈ old, g.memSize ≠ 0 ∧ h.segment.addr < g.pageEnd)
    ((rest.filter (!·.segment.isEmpty)).map (·.segment)) (fun old s => s.over old)
    (over_reaches (old := []) (size h (.head _)) (.inl (by
      have := size h (.head _)
      unfold Segment.pageEnd pageBytes
      omega)))
    fun _ past _ member =>
      have ⟨k, member, same⟩ := List.mem_map.1 member
      over_reaches (same ▸ size k (.tail _ member)) (.inr past)
  exact Nat.lt_of_lt_of_le past.2 (stop_le_highest member)

/-- As a program or as an interpreter. -/
abbrev Parsed (f : File) (e : Elf) : Prop := parse f = some e ∨ parseInterpreter f = some e

theorem Parsed.made {f e} (parsed : Parsed f e) :
    (∃ kind headers, ofHeaders f kind headers = some e) ∧ e.fitsWith 0 := by
  simp only [Parsed, parse, parseInterpreter, Option.ite_none_right_eq_some,
    Option.bind_eq_some_iff, Option.filter_eq_some_iff] at parsed
  obtain ⟨_, _, _, ⟨_, _, made⟩, fits⟩ | ⟨_, _, _, ⟨_, _, made⟩, fits⟩ := parsed
  all_goals exact ⟨⟨_, _, made⟩, fits⟩

theorem parse_ordered {f e} (parsed : Parsed f e) : ordered e.kind.lowest e.segments = true := by
  have ⟨_, _, made⟩ := parsed.made.1
  simp only [ofHeaders, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at made
  obtain ⟨checks, rfl⟩ := made
  exact checks.1.1.1.1.2

theorem parse_nonempty {f e} (parsed : Parsed f e) : e.start < e.stop := by
  have ⟨_, _, made⟩ := parsed.made.1
  simp only [ofHeaders, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at made
  obtain ⟨⟨⟨_, first⟩, _⟩, rfl⟩ := made
  unfold start stop
  generalize found : mappings _ = kept at first ⊢
  cases kept with
  | nil => cases first
  | cons h rest =>
    refine Nat.lt_of_lt_of_le (?_ : h.pageStart < h.pageEnd) (stop_le_highest (.head _))
    have := (mem_mappings (g := h) (found ▸ List.mem_cons_self)).1
    unfold Segment.pageStart Segment.pageEnd pageBytes
    omega

theorem lowest_le {f e} (parsed : Parsed f e) : e.kind.lowest ≤ e.start := by
  have := And.intro (parse_ordered parsed) (parse_nonempty parsed)
  unfold start stop at *
  cases found : e.segments <;> simp_all [ordered]

theorem largest_induction {P : Nat → Prop} {numbers : List Nat} (start : P low)
    (each : ∀ a ∈ numbers, P a) : P (numbers.foldl max low) := by
  induction numbers generalizing low with
  | nil => exact start
  | cons first rest ih =>
    refine ih (low := max low first) ?_ fun a member => each a (.tail _ member)
    rw [Nat.max_def]
    split
    · exact each first (.head _)
    · exact start

theorem alignment_divides (e : Elf) : 2 ^ 63 % e.maxAlignment = 0 ∧ e.maxAlignment % 4096 = 0 :=
  largest_induction (P := fun a => 2 ^ 63 % a = 0 ∧ a % 4096 = 0) ⟨rfl, rfl⟩ fun _ member => by
    simpa [pageBytes] using (List.mem_filter.1 member).2

theorem bounds (e : Elf) : e.start ≤ e.stop ∧ e.start % 4096 = 0 ∧ e.stop % 4096 = 0 :=
  ⟨(first_bounds e.segments).1, (first_bounds e.segments).2,
    highest_induction (P := (· % 4096 = 0)) rfl fun _ _ => Nat.mul_mod_left _ _⟩

theorem skew_pages (e : Elf) (f) : e.skew f % 4096 = 0 := by
  have := e.bounds
  simp only [skew, pageBytes]
  omega

theorem skew_alone {f e} (parsed : parse f = some e) (movable : e.kind = .dyn)
    (alone : e.interpreter = none) : e.skew f ≤ 4096 := by
  have := And.intro (first_le parsed movable alone) (parse_nonempty (.inl parsed))
  simp only [skew, start, stop, Segment.pageStart, pageBytes] at *
  cases found : e.segments <;> simp [found] at * <;> omega

theorem skew_le {f e} (parsed : parse f = some e) : e.skew f ≤ e.stop - e.start := by
  have := And.intro (first_lt parsed) e.bounds
  simp only [skew, pageBytes]
  omega

theorem span_le (e : Elf) : e.stop - e.start ≤ e.totalSize :=
  have low : e.emptySegments.foldl (fun a g => min a g.pageStart) e.start ≤ e.start :=
    List.foldlRecOn (motive := (· ≤ e.start)) _ _ .refl fun _ _ _ _ => by omega
  have high : e.stop ≤ e.emptySegments.foldl (fun a g => max a g.pageEnd) e.stop := le_highest
  by unfold totalSize; omega

end Elf

/-! ## The size of the stack -/

namespace Linux.Stack

theorem packed_append (first second : List (List Byte)) :
    (cStrings (first ++ second)).length = (cStrings first).length + (cStrings second).length := by
  rw [cStrings, List.flatMap_append, List.length_append, cStrings, cStrings]

theorem length_pointers (a : Nat) (strings : List (List Byte)) :
    (pointers a strings).length = strings.length + 1 := by
  induction strings generalizing a with
  | nil => rfl
  | cons s rest ih => rw [pointers, List.length_cons, ih, List.length_cons]

theorem length_flatMap {α β : Type} {f : α → List β} {k : Nat} (each : ∀ a, (f a).length = k)
    (l : List α) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, each, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem length_vectors (a : Nat) (args env : List (List Byte)) (auxv : Auxv) :
    (argBlock a args env auxv).length = 8 * ((args ++ env).length + 2 * auxv.length + 5) := by
  have pairs := length_flatMap (f := fun x : U64 × U64 => [x.1, x.2]) (k := 2)
    (fun _ => rfl) auxv
  rw [argBlock, length_flatMap (k := 8) fun _ => rfl]
  simp only [auxWords, List.length_cons, List.length_append, List.length_nil, length_pointers]
  omega

namespace Args
variable {q : Args} {top a : Nat} {b : Byte}

def bytes (q : Args) (top : Nat) : Bytes :=
  (q.pieces top).flatMap fun p => (List.range' p.1 p.2.length).zip p.2

/-- The pieces lie in order between the stack pointer and `top`. -/
theorem order (room : 0 < q.rsp top) :
    q.rsp top + (q.argBlock top).length ≤ (q.layout top).randomAddr ∧
    (q.layout top).randomAddr + (q.layout top).randomAndPlatform.length ≤
      (q.layout top).stringsAddr ∧
    (q.layout top).stringsAddr + (cStrings q.strings).length ≤ top := by
  have extras : (q.layout top).randomAndPlatform.length = 23 := rfl
  have random : (q.layout top).randomAddr = (q.layout top).stringsAddr / 16 * 16 - 23 := rfl
  have strings : (q.layout top).stringsAddr = top - 8 - (cStrings q.strings).length := rfl
  unfold rsp at *
  omega

theorem piece_between (room : 0 < q.rsp top) :
    ∀ p ∈ q.pieces top, q.rsp top ≤ p.1 ∧ p.1 + p.2.length ≤ top := by
  have := order room
  simp only [pieces, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  omega

theorem written_other (room : 0 < q.rsp top) (other : a < q.rsp top ∨ top ≤ a) :
    byteAfter a b (q.bytes top) = b := by
  have := order room
  simp only [bytes, pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, written_append]
  rw [written_apart (by omega), written_apart (by omega), written_apart (by omega)]

theorem written_piece (room : 0 < q.rsp top) : ∀ p ∈ q.pieces top, ∀ i b, i < p.2.length →
    some (byteAfter (p.1 + i) b (q.bytes top)) = p.2[i]? := by
  have := order room
  simp only [bytes, pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, written_append,
    List.forall_mem_cons]
  refine ⟨fun i b within => ?_, fun i b within => ?_, fun i b => written_within, nofun⟩
  · rw [written_apart (by omega), written_apart (by omega), written_within within]
  · rw [written_apart (by omega), written_within within]

theorem path_eq (room : 0 < q.rsp top) : (q.layout top).stringsAddr +
    (cStrings (q.args ++ q.env)).length = top - 9 - q.path.length := by
  have strings : (cStrings q.strings).length = _ := packed_append (q.args ++ q.env) [q.path]
  have path : (cStrings [q.path]).length = q.path.length + 1 := by simp [cStrings]
  have first : (q.layout top).stringsAddr = top - 8 - (cStrings q.strings).length := rfl
  have := order room
  omega

theorem top_le (q : Args) (top : Nat) : top ≤ q.rsp top
    + (cStrings (q.args ++ q.env)).length + 8 * (q.args ++ q.env).length + q.path.length
    + 16 * q.auxv.length + 160 := by
  have strings : (cStrings q.strings).length = _ := packed_append (q.args ++ q.env) [q.path]
  have path : (cStrings [q.path]).length = q.path.length + 1 := by simp [cStrings]
  have vectors : (q.argBlock top).length = _ := length_vectors _ q.args q.env (q.fullAuxv top)
  have auxv : (q.fullAuxv top).length = q.auxv.length + 3 := rfl
  have random : (q.layout top).randomAddr =
      (top - 8 - (cStrings q.strings).length) / 16 * 16 - 23 := rfl
  unfold rsp
  omega

end Args
end Linux.Stack

/-! ## The process -/

namespace Linux

theorem Launch.aboveRsp_lt {l : Launch} (valid : l.valid) : l.aboveRsp < l.argRoom + 3 * 4096 := by
  have : loaderAuxKeys.length = 11 := rfl
  simp only [Launch.valid, argsFit, Bool.and_eq_true, leb_iff, ltb_iff] at valid
  simp only [aboveRsp, stackJitter, addedArgs, auxvEntries] at valid ⊢
  omega

namespace Load
variable {a : Nat} {p i : Image} {l : Option Image} {boot : Boot} {launch : Launch}
  {x : LoaderChoices}
  {g : Elf.Segment}

theorem slide_bounds (x : LoaderChoices) : slide x % 4096 = 0 ∧ slide x < 2 ^ 34 := by
  unfold slide pageBytes
  omega

theorem places (launch : Launch) (x : LoaderChoices) : stackTop launch x % 4096 = 0 ∧
    2 ^ 47 ≤ stackTop launch x + 2 ^ 34 ∧ stackTop launch x + 4096 ≤ 2 ^ 47 := by
  have := slide_bounds x
  unfold stackTop taskSize pageBytes
  split <;> omega

theorem roomy (valid : boot.settings.valid) (launch : Launch) :
    launch.stackPages boot.settings * 4096 + boot.guard * 4096 + 2 ^ 34 ≤ 23456248058538 ∧
      0 < boot.lowestPage ∧ 2 ^ 23 ≤ boot.stackRoom := by
  have : stackShift = 2 ^ 34 - 4096 ∧ stackJitter = 8192 ∧ brkShift = 2 ^ 30 ∧
    STK_LIM.toNat = 2 ^ 23 ∧ taskSize = 2 ^ 47 - 4096 := by decide
  simp only [Settings.valid, Bool.and_eq_true, leb_iff, ltb_iff] at valid
  unfold Launch.stackPages Settings.stackRoom pageBytes at *
  omega

theorem base_bounds (valid : boot.settings.valid) (launch : Launch) (x : LoaderChoices) :
    (mmapBase boot launch = 0 ∨ 0x155555556 ≤ mmapBase boot launch ∧
      (mmapBase boot launch + launch.stackPages boot.settings) * 4096 + boot.guard * 4096
          ≤ stackTop launch x) ∧
    0x2AAAAAAAB ≤ legacyBase launch x ∧ legacyBase launch x < 0x2AAAAAAAB + 2 ^ 32 := by
  have : x.random.toNat < 2 ^ 128 := x.random.isLt
  have room := (roomy valid launch).1
  simp only [mmapBase, legacyBase, stackTop, Launch.baseBelow, minStackRoom,
      Launch.stackPages, 
    pagesFor, taskSize, pageBytes, TASK_UNMAPPED_BASE] at room ⊢
  split <;> omega

theorem lowered (e : Elf) (a : Nat) : a / e.maxAlignment * e.maxAlignment % 4096 = 0 ∧
    a / e.maxAlignment * e.maxAlignment ≤ a ∧
    a < a / e.maxAlignment * e.maxAlignment + e.maxAlignment := by
  have ⟨power, pages⟩ := e.alignment_divides
  have positive := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mod_eq_zero power) (by decide)
  exact ⟨by rw [Nat.mul_mod, pages, Nat.mul_zero], Nat.div_mul_le_self ..,
    Nat.lt_div_mul_add positive⟩

theorem top_small (launch : Launch) (x : LoaderChoices) : stackTop launch x < 2 ^ 64 := by
  have := places launch x
  omega

theorem segmentAt_found (found : segmentAt i a = some g) :
    i.base ≤ a ∧ g ∈ i.elf.segments ∧ g.contains (a - i.base) = true := by
  simp only [segmentAt, Option.ite_none_right_eq_some, leb_iff] at found
  have covered := List.find?_some found.2
  exact ⟨found.1, List.mem_of_find?_eq_some found.2, covered⟩

theorem mappingAt_found {page m} (found : mappingAt i page = some m) :
    m.frame = page ∧ i.contains (page * 4096) = true := by
  obtain ⟨g, segment, rfl⟩ := Option.map_eq_some_iff.1 found
  have ⟨above, member, covered⟩ := segmentAt_found segment
  exact ⟨rfl, Bool.and_eq_true_iff.2 ⟨leb_iff.2 above, List.any_eq_true.2 ⟨g, member, covered⟩⟩⟩

/-- What the proofs need of each image. -/
structure Fits (i : Image) : Prop where
  ordered : Elf.ordered i.elf.kind.lowest i.elf.segments = true
  aligned : i.base % 4096 = 0
  positive : 0 < i.base + i.elf.kind.lowest

namespace Fits
variable (c : Fits i)
include c

theorem within (member : g ∈ i.elf.segments) (covered : g.contains a = true) :
    0 < i.base + a ∧ i.start ≤ i.base + a ∧ i.base + a < i.stop := by
  have inside := Elf.Segment.covers_iff.1 covered
  have lowest := And.intro c.positive (Elf.ordered_member c.ordered member)
  have least : i.elf.start ≤ g.pageStart := Elf.ordered_first c.ordered member
  have highest : g.pageEnd ≤ i.elf.stop := Elf.stop_le_highest member
  unfold Image.start Image.stop
  omega

theorem covers_within (covered : i.contains a = true) : 0 < a ∧ i.start ≤ a ∧ a < i.stop := by
  have ⟨above, found⟩ := Bool.and_eq_true_iff.1 covered
  have ⟨g, member, covered⟩ := List.any_eq_true.1 found
  have := And.intro (leb_iff.1 above) (c.within member covered)
  omega

theorem segmentAt_eq (member : g ∈ i.elf.segments) (covered : g.contains a = true) :
    segmentAt i (i.base + a) = some g := by
  rw [segmentAt, if_pos (leb_iff.2 (Nat.le_add_right ..)), Nat.add_sub_cancel_left]
  exact Elf.ordered_find c.ordered member covered

theorem byteOf_eq (member : g ∈ i.elf.segments) (covered : g.contains a = true) :
    byteOf i (i.base + a) = g.byte i.file a := by
  rw [byteOf, c.segmentAt_eq member covered, Nat.add_sub_cancel_left]
  rfl

theorem mappingAt_eq (member : g ∈ i.elf.segments) (covered : g.contains a = true) :
    mappingAt i ((i.base + a) / 4096) =
      some ⟨(i.base + a) / 4096, g.readable, g.writable, g.executable, .normal⟩ := by
  have page : (i.base + a) / 4096 * pageBytes = i.base + a / pageBytes * pageBytes := by
    have := c.aligned
    unfold pageBytes
    omega
  rw [mappingAt, page, c.segmentAt_eq member (g.covers_page covered)]
  rfl

theorem mappingAt_none {page} (apart : page * 4096 < i.start ∨ i.stop ≤ page * 4096) :
    mappingAt i page = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ found =>
    absurd (c.covers_within (mappingAt_found found).2) (by omega)

theorem byteOf_zero (above : i.stop ≤ a) : byteOf i a = 0#8 := by
  match found : segmentAt i a with
  | none => rw [byteOf, found]; rfl
  | some g =>
    have ⟨_, member, covered⟩ := segmentAt_found found
    exact absurd (c.within member covered) (by omega)

theorem span : (imageSpan i).first * 4096 = i.start ∧
    ((imageSpan i).first + (imageSpan i).count) * 4096 = i.stop := by
  have := And.intro c.aligned i.elf.bounds
  simp only [imageSpan, PageRange.between, pagesFor, pageBytes, Image.start, Image.stop]
  omega

theorem span_iff : (imageSpan i).contains (a / pageBytes) = true ↔ i.start ≤ a ∧ a < i.stop := by
  have := c.span
  simp only [PageRange.contains, PageRange.stop, pageBytes, Bool.and_eq_true, leb_iff, ltb_iff]
  omega

end Fits

theorem space_stack (above : stackLow p l boot launch x * 4096 ≤ a)
    (below : a < stackTop launch x) :
    (pages p l boot launch x).get (a / pageBytes) =
      some ⟨a / pageBytes, true, true, p.elf.executableStack, .normal⟩ := by
  have := places launch x
  rw [pages, pagesWith, Table.get_ofFn, if_pos (by
    simp [PageRange.contains, PageRange.stop, pageBytes] at above ⊢; omega)]

theorem contents_get : (contents p l boot launch x).get a =
    byteAfter a ((image p l boot launch x).get a)
      ((stack p l boot launch x).bytes (stackTop launch x)) :=
  (image p l boot launch x).get_write ((stack p l boot launch x).bytes (stackTop launch x)) a

theorem stored_eq {b} (place : a = b) : (processImage p l boot launch x).contents.get a =
    byteAfter b ((image p l boot launch x).get b)
      ((stack p l boot launch x).bytes (stackTop launch x)) := by
  rw [← contents_get, place, processImage]

theorem byteAt_clear {y : ProcessImage} {frame b writable executable}
    (mapped : y.pages.get (a / pageBytes) = some ⟨frame, true, writable, executable, .normal⟩)
    (place : frame * 4096 + a % 4096 = b) : y.byteAt a = some (y.contents.get b) := by
  rw [ProcessImage.byteAt, AddressSpace.lookup, Table.get_ofFn, mapped, ← place, pageBytes]
  generalize a % 4096 = k
  generalize 4096 = size
  rfl

theorem byteAt_eq {writable executable}
    (mapped : (pages p l boot launch x).get (a / pageBytes) =
      some ⟨a / pageBytes, true, writable, executable, .normal⟩) :
    (processImage p l boot launch x).byteAt a =
      some (byteAfter a ((image p l boot launch x).get a)
        ((stack p l boot launch x).bytes (stackTop launch x))) := by
  rw [← contents_get]
  exact byteAt_clear mapped (Nat.div_add_mod' a 4096)

theorem largest (l : List Nat) (a : Nat) :
    l.foldl max a ∈ a :: l ∧ ∀ b ∈ a :: l, b ≤ l.foldl max a :=
  List.max?_eq_some_iff.1 rfl

theorem least (l : List Nat) (a : Nat) : l.foldl min a ∈ a :: l ∧ ∀ b ∈ a :: l, l.foldl min a ≤ b :=
  List.min?_eq_some_iff.1 rfl

abbrev Free (taken : List PageRange) (first count : Nat) : Prop :=
  ∀ t ∈ taken, min t.stop (first + count) ≤ max t.first first

/-- What `findRoom` finds. -/
abbrev Found (taken : List PageRange) (down up count a : Nat) : Prop :=
  Free taken a count ∧
    (1 ≤ a ∧ a + count ≤ down ∨ up ≤ a ∧
      ∀ c ∈ up :: taken.map (·.stop), up ≤ c → Free taken c count → a ≤ c) ∧
    ∀ s ∈ down :: taken.map (·.first), 1 + count ≤ s → s ≤ down → Free taken (s - count) count →
      s ≤ a + count ∧ a + count ≤ down

theorem findRoom_found (taken down up count) :
    Found taken down up count (findRoom taken down up count) := by
  simp only [findRoom]
  split
  next none =>
    have ⟨top, high⟩ := largest (taken.map (·.stop)) up
    have ⟨own, low⟩ := least ((up :: taken.map (·.stop)).filter fun first =>
      up ≤ᵇ first && taken.all (·.disjoint ⟨first, count⟩)) ((taken.map (·.stop)).foldl max up)
    generalize List.foldl max up _ = b at *
    generalize List.foldl min b _ = a at *
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_cons (b := b), List.mem_filter,
      PageRange.disjoint, Bool.and_eq_true, leb_iff, List.all_eq_true] at none own low
    have : Free taken a count ∧ up ≤ a := own.elim (fun e => e ▸ ⟨fun t m => by
      have := high _ (.tail _ (List.mem_map_of_mem m)); omega, high _ (.head _)⟩)
      fun h => ⟨h.2.2, h.2.1⟩
    exact ⟨this.1, .inr ⟨this.2, fun c m u f => low c (.inr ⟨m, u, f⟩)⟩,
      fun s m u d f => absurd ⟨⟨u, d⟩, f⟩ (none s m)⟩
  next some =>
    have ⟨s, m⟩ := List.isEmpty_eq_false_iff_exists_mem.1 (Bool.eq_false_iff.2 some)
    have ⟨own, high⟩ := largest ((down :: taken.map (·.first)).filter fun stop =>
      1 + count ≤ᵇ stop && stop ≤ᵇ down && taken.all (·.disjoint ⟨stop - count, count⟩)) 0
    have := high s (.tail _ m)
    generalize List.foldl max 0 _ = b at *
    simp only [List.mem_cons (b := 0), List.mem_filter, PageRange.disjoint, Bool.and_eq_true,
      leb_iff, List.all_eq_true] at m own high
    have ⟨_, _, free⟩ := own.resolve_left (by omega)
    exact ⟨free, .inl (by omega), fun s m u d f => by have := high s (.inr ⟨m, ⟨u, d⟩, f⟩); omega⟩

theorem Found.one {t down up n} (found : Found [t] down up n a) :
    min t.stop (a + n) ≤ max t.first a ∧ (1 ≤ a ∧ a + n ≤ down ∨ up ≤ a ∧ a ≤ max t.stop up) ∧
      (1 + n ≤ min down t.first → min down t.first ≤ a + n ∧ a + n ≤ down) ∧
      (t.stop + n < down → a + n = down) := by
  simp only [Found, Free, PageRange.stop, List.map, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true] at found ⊢
  obtain ⟨free, side, high⟩ := found
  exact ⟨free, by clear high; omega, by clear side; omega, by clear side; omega⟩

theorem Found.two {t u down up n} (found : Found [t, u] down up n a) :
    (min t.stop (a + n) ≤ max t.first a ∧ min u.stop (a + n) ≤ max u.first a) ∧
      (1 ≤ a ∧ a + n ≤ down ∨ up ≤ a ∧ a ≤ max t.stop up + n + u.count ∧
        a ≤ max (max t.stop up) u.stop) := by
  simp only [Found, Free, PageRange.stop, List.map, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true] at found ⊢
  refine ⟨found.1, found.2.1.imp_right fun ⟨up, first, second, third⟩ => ⟨up, ?_⟩⟩
  clear found
  omega

theorem wanted_alone (boot : Boot) (launch x) {e : Elf} (alone : e.interpreter = none) :
    0 < mmapBase boot launch ∧
        wanted boot launch x e + (e.stop - e.start) / 4096 * 4096 = mmapBase boot launch * 4096 ∨
      mmapBase boot launch < 1 + (e.stop - e.start) / 4096 ∧
        wanted boot launch x e = legacyBase launch x * 4096 := by
  have := findRoom_found [] (mmapBase boot launch) (legacyBase launch x) ((e.stop - e.start) / 4096)
  simp [wanted, alone, place, Found, Free, pageBytes] at this ⊢
  omega

theorem Found.at {y : ProcessImage} {taken : List Image} {q spare} (some : 0 < q.count)
    (low : 0 < boot.lowestPage)
    (found : Found (taken.map imageSpan) y.mmapBase y.legacyBase q.count q.first) :
    y.foundAt boot taken q spare = true := by
  obtain ⟨_, place, high⟩ := found
  generalize e : taken.map imageSpan = spans at *
  simp only [ProcessImage.foundAt, roomAmong, e, PageRange.disjoint, PageRange.stop,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, leb_iff,
    List.all_eq_true]
  have high (s m) (u : 1 + (q.count + spare) ≤ s) (d) (f : Free spans (s - (q.count + spare))
    (q.count + spare)) := high s m (by omega) d fun t m => by have := f t m; omega
  by_cases down : 1 ≤ q.first ∧ q.first + q.count ≤ y.mmapBase
  · exact .inl ⟨down.2, fun s m h => by have := high s m (by omega) h.1.2 h.2; omega⟩
  have ⟨up, low⟩ := place.resolve_left down
  refine .inr ⟨⟨by omega, fun s m h => by have := high s m (by omega) h.1.2 h.2; omega⟩,
      fun s _ h => ?_⟩
  have ⟨own, top⟩ := largest ((spans.map (·.stop)).filter (· ≤ s - (q.count + spare))) y.legacyBase
  generalize List.foldl max y.legacyBase _ = c at own top
  have := top _ (.head _)
  have below : c ≤ s - (q.count + spare) := by
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at own
    omega
  have := low c ((List.cons_subset_cons _ List.filter_sublist.subset) own) this fun t m => by
    have := h.2 t m
    have := fun le =>
      top t.stop (.tail _ (List.mem_filter.2 ⟨List.mem_map_of_mem m, decide_eq_true le⟩))
    unfold PageRange.stop at *
    omega
  omega

theorem toNat_word (small : a < 2 ^ 64) : (Bits.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt small

theorem rsp_regs :
    (regs p l boot launch x).gpr.get .rsp = .ofNat 64 (rsp p l boot launch x) :=
  (Table.get_set' _ _ _ _).trans (if_pos rfl)

/-- What the proofs need of the files, the launch and the number of the process. -/
structure Checked (p : Image) (l : Option Image) (boot : Boot) (launch : Launch)
    (x : LoaderChoices) : Prop where
  program : Fits p
  fixed : p.elf.kind = .exec → p.base = 0
  movable : p.elf.kind = .dyn →
    p.place = wanted boot launch x p.elf / p.elf.maxAlignment * p.elf.maxAlignment
  size : p.start < p.stop
  heap : minBrk p % 4096 = 0
  interpreter : ∀ i, l = some i → Fits i ∧ i.start < i.stop ∧ (i.elf.kind = .exec → i.base = 0) ∧
    (i.elf.kind = .dyn → i.start = place boot launch x [p] (imageSpan i).count)
  beside : ∀ i, l = some i →
    i.elf.kind = .dyn ∧ i.stop - i.start ≤ 6 * 2 ^ 40 ∧
        p.stop + (i.stop - i.start) + 2 ^ 31 ≤ 117281240292690 ∨
      0 < i.start ∧ min p.stop i.stop ≤ max p.start i.start ∧ i.stop + 2 ^ 31 ≤ 117281240292690
  linked : ∀ i, l = some i → p.elf.kind = .dyn →
    ELF_ET_DYN_BASE < p.place + p.elf.maxAlignment ∧ p.place < ELF_ET_DYN_BASE + maxShift
  fits : p.stop + 2 ^ 31 ≤ 117281240292690 ∨
    l = none ∧ p.stop ≤ mmapBase boot launch * 4096 ∧ 2 ^ 31 ≤ p.start
  launch : launch.valid = true
  pid : isTaskId x.pid = true
  settings : boot.settings.valid

namespace Checked
variable (c : Checked p l boot launch x)
include c

omit c in
theorem above (p l boot launch x) :
    stackTop launch x ≤ rsp p l boot launch x + launch.aboveRsp := by
  have size : stackTop launch x ≤ rsp p l boot launch x
      + (Stack.cStrings (launch.args ++ launch.env)).length
      + 8 * (launch.args ++ launch.env).length
      + launch.path.length + 16 * (stack p l boot launch x).auxv.length + 160 :=
    (stack p l boot launch x).top_le (stackTop launch x)
  have auxv : (stack p l boot launch x).auxv.length ≤ launch.auxv.length + 10 := by
    unfold stack
    cases boot.vdsoFile <;> simp [Launch.auxvOn]
  have path : (Stack.cStrings [launch.path]).length = launch.path.length + 1 := by
    simp [Stack.cStrings]
  simp only [Launch.aboveRsp, Launch.strings, Stack.packed_append _ [_], stackJitter]
  omega

theorem room :
    stackTop launch x ≤ rsp p l boot launch x + launch.stackPages boot.settings * 4096 ∧
    launch.stackPages boot.settings * 4096 + boot.guard * 4096 + 2 ^ 34 ≤ 23456248058538 := by
  have size := above p l boot launch x
  have valid := c.launch
  simp only [Launch.valid, Bool.and_eq_true, ltb_iff] at valid
  have ⟨room, _, _⟩ := roomy c.settings launch
  have : STK_LIM.toNat = 2 ^ 23 ∧ ARG_MAX = 2 ^ 17 := ⟨rfl, rfl⟩
  have : launch.argRoom ≤ 3 * 2 ^ 21 := by simp only [Launch.argRoom]; split <;> omega
  have := Launch.aboveRsp_lt c.launch
  refine ⟨?_, room⟩
  unfold Launch.stackPages pageBytes at *
  omega

theorem positive : 0 < rsp p l boot launch x := by
  have := And.intro c.room (places launch x)
  omega

theorem rsp_lt : rsp p l boot launch x < stackTop launch x := by
  have order := Stack.Args.order c.positive
  have extras :
      ((stack p l boot launch x).layout (stackTop launch x)).randomAndPlatform.length = 23 := rfl
  unfold rsp
  omega

theorem low_bounds : stackLow p l boot launch x * 4096 ≤ rsp p l boot launch x ∧
    stackTop launch x ≤ (stackLow p l boot launch x + launch.stackPages boot.settings) * 4096 ∧
    stackTop launch x ≤ stackLow p l boot launch x * 4096 + 2 ^ 23 := by
  have bounds := And.intro (above p l boot launch x) (And.intro c.room (places launch x))
  have ⟨_, _, _⟩ := roomy c.settings launch
  have : STK_LIM.toNat = 2 ^ 23 ∧ ARG_MAX = 2 ^ 17 := ⟨rfl, rfl⟩
  have : launch.argRoom ≤ 3 * 2 ^ 21 := by simp only [Launch.argRoom]; split <;> omega
  have := Launch.aboveRsp_lt c.launch
  have : 8 + launch.strings ≤ launch.aboveRsp := by unfold Launch.aboveRsp; omega
  simp only [stackLow, Launch.mappedPages, Launch.stackPages, pagesFor, pageBytes, stackExpand] at *
  omega

theorem rsp_eq : ((regs p l boot launch x).gpr.get .rsp).toNat = rsp p l boot launch x := by
  rw [rsp_regs, toNat_word (Nat.lt_trans c.rsp_lt (top_small launch x))]

theorem keys : ∀ y ∈ launch.auxvOn boot.fsgsbase, y.1 ∉ loaderAuxKeys := by
  have valid := c.launch
  simp only [Launch.valid, Bool.and_eq_true, List.all_eq_true] at valid
  intro _ member
  obtain ⟨y, given, rfl⟩ := List.mem_map.1 member
  simpa using valid.2 y given

theorem stack_valid : (stack p l boot launch x).valid (stackTop launch x) = true := by
  have valid := c.launch
  simp only [Launch.valid, Bool.and_eq_true] at valid
  simp only [Stack.Args.valid, Bool.and_eq_true, ltb_iff]
  refine ⟨⟨⟨?_, ?_⟩, c.positive⟩, top_small launch x⟩
  · rw [List.not_any_eq_all_not] at valid
    rw [Stack.Args.strings, List.all_append, Bool.and_eq_true]
    exact ⟨valid.1.2, (Bool.and_true _).trans valid.1.1.1.2⟩
  · unfold stack
    cases boot.vdsoFile
    all_goals
      refine (List.all_eq_true (l := launch.auxvOn boot.fsgsbase)).2 fun y member => ?_
      have := c.keys y member
      clear valid
      simp_all [loaderAuxKeys]

theorem unused {key : U64} (taken : key ∈ loaderAuxKeys) :
    (launch.auxvOn boot.fsgsbase).filter (·.1 == key) = [] :=
  List.filter_eq_nil_iff.2 fun y member same => c.keys y member (beq_iff_eq.1 same ▸ taken)

theorem told :
    ((stack p l boot launch x).fullAuxv (stackTop launch x)).filter (!loaderAuxKeys.contains ·.1) =
        launch.auxvOn boot.fsgsbase := by
  have all : (launch.auxvOn boot.fsgsbase).filter (!loaderAuxKeys.contains ·.1) = _ :=
    List.filter_eq_self.2 fun y member => by simpa using c.keys y member
  unfold stack
  cases boot.vdsoFile <;> exact all

theorem describes : ((stack p l boot launch x).fullAuxv (stackTop launch x)).Describes p l := by
  unfold stack
  cases boot.vdsoFile <;> constructor <;> exact congrArg (_ :: ·) (c.unused (by decide))

theorem frames : launch.minSigstackFits 512 = true := by
  have valid := c.launch
  simp only [Launch.valid, Bool.and_eq_true] at valid
  simp only [valid]

omit c in
theorem vdsoPages_bounds (p l boot launch x) : (vdsoPages p l boot launch x).count ≤ 2 ^ 18 ∧
    (vdsoPages p l boot launch x).count = vdsoCount boot ∧
    ((vdsoPages p l boot launch x).count = 0 ∨
      (vdsoPages p l boot launch x).first = vdso p l boot launch x / 4096) := by
  match found : boot.vdsoFile with
  | none => simp [vdsoPages, vdsoCount, found, nowhere]
  | some v =>
    have bounds : v.image.size < 2 ^ 30 := v.size.isLt
    simp [vdsoPages, vdsoCount, found, pagesFor, pageBytes]
    omega

/-- Bytes that are apart from page zero, the program and the stack. -/
abbrev _root_.X86.User.Linux.Load.Apart (p : Image) (boot : Boot) (launch : Launch) 
    (x : LoaderChoices) (low high : Nat) : Prop :=
  0 < low ∧ min p.stop high ≤ max p.start low ∧
    high + launch.stackPages boot.settings * 4096 + boot.guard * 4096 ≤ stackTop launch x

theorem program_below : p.stop + launch.stackPages boot.settings * 4096 + boot.guard * 4096
    ≤ stackTop launch x := by
  have := And.intro c.fits (And.intro c.size (base_bounds c.settings launch x).1)
  have := And.intro c.room.2 (places launch x).2
  omega

theorem interpreter_apart (found : l = some i) : Apart p boot launch x i.start i.stop := by
  have ⟨fits, _, _, place⟩ := c.interpreter i found
  have := And.intro c.room.2 (And.intro (places launch x).2 (base_bounds c.settings launch x))
  obtain ⟨movable, room⟩ | _ := c.beside i found
  case inr => omega
  replace place := place movable
  have := And.intro fits.span c.program.span
  have ⟨free, side, other⟩ :=
    (findRoom_found [imageSpan p] (mmapBase boot launch) (legacyBase launch x)
        (imageSpan i).count).one
  clear other
  simp only [Load.place, pageBytes, PageRange.stop, List.map] at place free side
  omega

theorem vdso_apart : vdso p l boot launch x % 4096 = 0 ∧
    Apart p boot launch x (vdso p l boot launch x)
      (vdso p l boot launch x + (vdsoPages p l boot launch x).count * 4096) ∧
    ∀ i, l = some i →
      min i.stop (vdso p l boot launch x + (vdsoPages p l boot launch x).count * 4096)
        ≤ max i.start (vdso p l boot launch x) := by
  have := And.intro c.room.2 (And.intro (places launch x).2 (base_bounds c.settings launch x))
  have ⟨small, count, other⟩ := vdsoPages_bounds p l boot launch x
  have found := findRoom_found ((p :: l.toList).map imageSpan) (mmapBase boot launch)
    (legacyBase launch x) (vdsoCount boot)
  have room := And.intro c.fits c.program.span
  clear other
  rw [count] at small ⊢
  simp only [vdso, place, pageBytes]
  generalize findRoom .. = v at found
  cases l with
  | none =>
    have := found.one
    simp only [PageRange.stop, true_and] at room this
    exact ⟨by omega, ⟨by omega, by omega, by omega⟩, nofun⟩
  | some i =>
    have := (c.beside i rfl).imp (·.2) (·.2.2)
    have := And.intro (c.interpreter i rfl).1.span found.two
    simp only [PageRange.stop, reduceCtorEq, false_and, or_false] at room this
    exact ⟨by omega, ⟨by omega, by omega, by omega⟩, fun _ same => by cases same; omega⟩

theorem vdsoPages_iff : (vdsoPages p l boot launch x).contains (a / pageBytes) = true ↔
    vdso p l boot launch x ≤ a ∧
      a < vdso p l boot launch x + (vdsoPages p l boot launch x).count * 4096 := by
  have := And.intro (vdsoPages_bounds p l boot launch x) c.vdso_apart.1
  simp only [PageRange.contains, PageRange.stop, pageBytes, Bool.and_eq_true, leb_iff, ltb_iff]
  omega

theorem vdsoPages_within {k} (inside : (vdsoPages p l boot launch x).contains k = true) :
    vdso p l boot launch x ≤ k * 4096 ∧
      k * 4096 < vdso p l boot launch x + (vdsoPages p l boot launch x).count * 4096 :=
  c.vdsoPages_iff.1 (by rwa [pageBytes, Nat.mul_div_cancel _ (by decide)])

/-- Below the stack and its gap. -/
theorem space_below (below : a + launch.stackPages boot.settings * 4096 + boot.guard * 4096
    < stackTop launch x) :
    (pages p l boot launch x).get (a / pageBytes) =
      if (vdsoPages p l boot launch x).contains (a / pageBytes) then
        some ⟨a / pageBytes, true, false, false, .normal⟩
      else (mappingAt p (a / 4096)).or (l.bind (mappingAt · (a / 4096))) := by
  have bounds := And.intro c.low_bounds (places launch x)
  rw [pages, pagesWith, Table.get_ofFn, if_neg (by simp [PageRange.contains, pageBytes]; omega)]

theorem stored_below (below : a + launch.stackPages boot.settings * 4096 + boot.guard * 4096
    < stackTop launch x) {b} :
    byteAfter a b ((stack p l boot launch x).bytes (stackTop launch x)) = b :=
  Stack.Args.written_other c.positive (.inl (by have := c.room; unfold rsp at this; omega))

theorem mapped_program : (processImage p l boot launch x).SegmentsMapped p := by
  intro g a member covered
  have bounds := And.intro (c.program.within member covered) c.program_below
  have apart := And.intro c.vdso_apart.2.1 c.low_bounds
  have mapped := c.space_below (a := p.base + a) (by omega)
  rw [if_neg (by rw [c.vdsoPages_iff]; omega), c.program.mappingAt_eq member covered,
    Option.some_or] at mapped
  refine ⟨_, mapped, (stored_eq (Nat.div_add_mod' _ 4096)).trans ?_,
    by simp only [processImage, pageBytes]; omega⟩
  rw [c.stored_below (by omega), image, imageWith, Table.get_ofFn,
    if_pos (c.program.span_iff.2 (by omega)), c.program.byteOf_eq member covered]

theorem mapped_interpreter (found : l = some i) :
    (processImage p l boot launch x).SegmentsMapped i := by
  intro g a member covered
  have fits := (c.interpreter i found).1
  have bounds := And.intro (fits.within member covered) (c.interpreter_apart found)
  have apart := And.intro (c.vdso_apart.2.2 i found) (And.intro c.low_bounds c.program.span)
  have other : ¬(vdsoPages p l boot launch x).contains ((i.base + a) / pageBytes) = true := by
    rw [c.vdsoPages_iff]
    omega
  have mapped := c.space_below (a := i.base + a) (by omega)
  subst found
  rw [if_neg other, c.program.mappingAt_none (by omega), Option.none_or, Option.bind_some,
    fits.mappingAt_eq member covered] at mapped
  refine ⟨_, mapped, (stored_eq (Nat.div_add_mod' _ 4096)).trans ?_,
    by simp only [processImage, pageBytes]; omega⟩
  rw [c.stored_below (by omega), image, imageWith, Table.get_ofFn,
    if_neg (by rw [c.program.span_iff]; omega), if_neg other, Option.map_some,
    fits.byteOf_eq member covered]
  rfl

theorem space_mapped {k : Nat} {m : UserPage} (mapped : (pages p l boot launch x).get k = some m) :
    m.frame = k ∧ 0 < k ∧ k * 4096 < stackTop launch x ∧ (stackLow p l boot launch x ≤ k ∨
      (k + boot.guard + launch.stackPages boot.settings) * 4096 < stackTop launch x) := by
  have bounds := And.intro c.heap (And.intro c.room (And.intro c.rsp_lt (places launch x)))
  rw [pages, pagesWith, Table.get_ofFn] at mapped
  repeat' split at mapped
  next inside =>
    cases mapped
    have := c.low_bounds
    simp [PageRange.contains, pageBytes] at inside
    exact ⟨rfl, by omega⟩
  next inside =>
    cases mapped
    have := And.intro (c.vdsoPages_within inside) c.vdso_apart.2.1
    exact ⟨rfl, by omega⟩
  next =>
    obtain found | ⟨_, found⟩ := Option.or_eq_some_iff.1 mapped
    · have := And.intro (c.program.covers_within (mappingAt_found found).2) c.program_below
      exact ⟨(mappingAt_found found).1, by omega⟩
    · obtain ⟨i, rfl, found⟩ := Option.bind_eq_some_iff.1 found
      have inside := (c.interpreter i rfl).1.covers_within (mappingAt_found found).2
      have := c.interpreter_apart rfl
      exact ⟨(mappingAt_found found).1, by omega⟩

theorem hasVdso : (processImage p l boot launch x).HasVdso boot boot.vdsoFile := by
  have unused := c.unused (key := 33#64) (by decide)
  match found : boot.vdsoFile with
  | none =>
    have none :
        ((stack p l boot launch x).fullAuxv (stackTop launch x)).filter (·.1 == 33#64) = [] := by
      rw [stack, found]
      exact unused
    refine ⟨fun y member same => ?_, by simp [processImage, vdsoPages, found]⟩
    exact List.filter_eq_nil_iff.1 none y member (beq_iff_eq.2 same)
  | some v =>
    have apart := And.intro c.vdso_apart.1 (And.intro c.vdso_apart.2.1 c.low_bounds)
    have page : vdso p l boot launch x / pageBytes * pageBytes = vdso p l boot launch x := by
      unfold pageBytes
      omega
    have pages : vdsoPages p l boot launch x =
        ⟨vdso p l boot launch x / pageBytes, pagesFor v.image.size⟩ := by
      simp [vdsoPages, found]
    have size : v.image.size ≤ (vdsoPages p l boot launch x).count * 4096 := by
      simp only [pages, pagesFor, pageBytes]
      omega
    refine ⟨vdso p l boot launch x / pageBytes, ?_, fun i within => ?_,
      by simp [processImage, pages],
      ⟨by simp [processImage, pages], .inl ?_⟩, fun _ above below => ?_,
      by simp [processImage, found, page]⟩
    · rw [page, processImage, stack, found]
      exact congrArg (_ :: ·) unused
    · have inside := (c.vdsoPages_iff (a := vdso p l boot launch x + i)).2 (by omega)
      have mapped :=
        (c.space_below (a := vdso p l boot launch x + i) (by omega)).trans (if_pos inside)
      rw [page]
      refine ⟨⟨_, mapped⟩, ?_⟩
      rw [byteAt_eq mapped, c.stored_below (by omega), image, imageWith, Table.get_ofFn,
        if_neg (by rw [c.program.span_iff]; omega), if_pos inside, pages, page, found]
      simp [File.get, within]
    · simp only [processImage, pages, pageBytes, PageRange.stop] at apart ⊢
      omega
    · rw [processImage, pages] at above
      exact absurd below (Nat.not_lt.2 above)

theorem vectors : Stack.Initial
    (fun a =>
      if a.toNat <ᵇ stackTop launch x then (processImage p l boot launch x).byteAt a.toNat
      else none)
    ((regs p l boot launch x).gpr.get .rsp) launch.path launch.args launch.env
    ((stack p l boot launch x).fullAuxv (stackTop launch x)) := by
  rw [rsp_regs]
  refine (stack p l boot launch x).initial (stackTop launch x) c.stack_valid fun y member => ?_
  have between : rsp p l boot launch x ≤ _ ∧ _ := Stack.Args.piece_between c.positive y member
  have small := top_small launch x
  refine ⟨by omega, fun i within => ?_⟩
  have address : (Bits.ofNat 64 (y.1 + i)).toNat = y.1 + i := toNat_word (by omega)
  have below : y.1 + i < stackTop launch x := by omega
  have above : stackLow p l boot launch x * 4096 ≤ y.1 + i := by
    have := c.low_bounds
    omega
  simp only [address, ltb_iff, below, if_true,
    byteAt_eq (space_stack (p := p) (l := l) above below)]
  exact Stack.Args.written_piece c.positive y member i _ within

omit c in
theorem _root_.X86.User.Linux.State.pageIn_lone {y : State} {k q m} (lone : y.otherSpaces = [])
    (e : y.pageIn k q = some m) : k = 0 ∧ y.pages.get q = some m := by
  cases k <;> simp_all [State.pageIn, State.spaces]

theorem zeros (a : Nat) (above : 2 ^ 35 * 4096 ≤ a) :
    (processImage p l boot launch x).contents.get a = 0#8 := by
  have order := And.intro (places launch x) (And.intro c.program_below c.vdso_apart.2.1)
  refine (stored_eq (p := p) (l := l) (boot := boot) (launch := launch) (x := x) rfl).trans ?_
  rw [Stack.Args.written_other c.positive (by omega), image, imageWith, Table.get_ofFn,
    if_neg (by rw [c.program.span_iff]; omega), if_neg (by rw [c.vdsoPages_iff]; omega)]
  cases l with
  | none => rfl
  | some i =>
    have := c.interpreter_apart rfl
    exact (c.interpreter i rfl).1.byteOf_zero (by omega)

theorem wellFormed : WellFormed ((processImage p l boot launch x).machine boot launch) where
  pages space k m mapped := by
    have place := c.space_mapped (State.pageIn_lone rfl mapped).2
    have fresh : 2 ^ 35 ≤ ((processImage p l boot launch x).machine boot launch).kernel.nextFrame :=
      Nat.le_add_right ..
    have order := places launch x
    simp only [PageRange.valid, PageRange.stop, maxPages, Bool.and_eq_true, ltb_iff]
    omega
  privateApart space other k q m m' mapped mapped' same := by
    have ⟨_, mapped⟩ := State.pageIn_lone rfl mapped
    have ⟨_, mapped'⟩ := State.pageIn_lone rfl mapped'
    have := And.intro (c.space_mapped mapped).1 (c.space_mapped mapped').1
    exact .inl (by omega)
  zeros a above :=
    ⟨c.zeros a (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) above), fun _ => rfl⟩

theorem found_alone {spare} (movable : p.elf.kind = .dyn) (alone : p.elf.interpreter = none) :
    (processImage p l boot launch x).foundAt boot [] (imageSpan p)
      (spare + (p.elf.maxAlignment + p.elf.skew p.file) / 4096 - 1) = true := by
  have ⟨first, stop⟩ := c.program.span
  have ⟨k, pages⟩ := Nat.dvd_of_mod_eq_zero p.elf.alignment_divides.2
  have ⟨_, start⟩ := lowered p.elf (wanted boot launch x p.elf)
  have := (roomy c.settings launch).2.1
  have ⟨place, _⟩ := And.intro (wanted_alone boot launch x alone) c.size
  rw [← c.movable movable, Image.place, ← first, pages] at start
  rw [show (p.elf.stop - p.elf.start) / 4096 = (imageSpan p).count by
    unfold Image.start Image.stop at *; omega] at place
  have := p.elf.skew_pages p.file
  simp only [ProcessImage.foundAt, roomAmong, processImage, PageRange.stop, List.map, List.any_cons,
    List.any_nil, List.all_nil, Bool.or_false, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, leb_iff]
  omega

theorem found_interpreter {spare} (found : l = some i) (movable : i.elf.kind = .dyn) :
    (processImage p l boot launch x).foundAt boot [p] (imageSpan i) spare = true := by
  have ⟨fits, _, _, place⟩ := c.interpreter i found
  have := fits.span
  refine Found.at (by omega) (roomy c.settings launch).2.1 ?_
  rw [Nat.eq_of_mul_eq_mul_right (by decide) (this.1.trans (place movable))]
  exact findRoom_found ..

theorem found_vdso {k} (inside : (vdsoPages p l boot launch x).contains k = true) :
    (processImage p l boot launch x).foundAt boot (p :: l.toList)
        (vdsoPages p l boot launch x) 0 := by
  have ⟨_, count, first⟩ := vdsoPages_bounds p l boot launch x
  have := c.vdsoPages_within inside
  refine Found.at (by omega) (roomy c.settings launch).2.1 ?_
  rw [first.resolve_left (by omega), count, vdso, place, Nat.mul_div_cancel _ (by decide)]
  exact findRoom_found ..

theorem fixedPlaces (links : launch.InterpreterFor p.elf l) (fixed : launch.fixedLayout = true) :
    (processImage p l boot launch x).Fixed boot launch := by
  have top : stackTop launch x = taskSize := if_pos fixed
  have random :
      ((stack p l boot launch x).layout (stackTop launch x)).randomAddr = launch.fixedRandom := by
    simp only [Stack.Args.layout, Stack.Args.strings, stack, top, Launch.fixedRandom,
      Launch.strings]
  refine ⟨top, ?_, ?_, fun movable linked => ?_, by simp [processImage, fixed], 
    if_pos fixed, by simp [processImage, legacyBase, fixed]⟩
  · rw [← random, processImage, stack]
    cases boot.vdsoFile <;> exact congrArg (_ :: ·) (c.unused (by decide))
  · rw [← random, Stack.length_vectors, ← Stack.length_vectors]
    exact c.rsp_eq
  · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 linked
    simpa [processImage, wanted, links.1, fixed] using c.movable movable

theorem valid (ok : loadable p.file launch) (parsed : Elf.parse p.file = some p.elf)
    (links : launch.InterpreterFor p.elf l) :
    (processImage p l boot launch x).Valid boot p.file launch where
  loads := ok
  settings := c.settings
  parsed := ⟨rfl, parsed⟩
  interpreter := links
  placed := ⟨c.program.aligned, c.fixed⟩
  found movable alone := by
    cases (alone : l = none)
    exact c.found_alone movable links
  aligned movable := (congrArg (· % _) (c.movable movable)).trans (Nat.mul_mod_left ..)
  segments := c.mapped_program
  linked i found := by
    have ⟨fits, bounds⟩ := c.interpreter i found
    have order := c.interpreter_apart found
    refine ⟨⟨fits.aligned, bounds.2.1⟩, fun movable => .inr (c.found_interpreter found movable),
      c.mapped_interpreter found, fun a above _ => ?_, c.linked i found⟩
    exact Bool.eq_false_iff.2 fun covered => absurd (c.program.covers_within covered) (by omega)
  stack a above below := ⟨_, space_stack above below⟩
  only k mapped := by
    have bounds := And.intro c.low_bounds (places launch x)
    rw [processImage, pages, pagesWith, Table.get_ofFn] at mapped
    repeat' split at mapped
    next inside =>
      simp [processImage, PageRange.contains, pageBytes] at inside ⊢
      omega
    next inside => exact .inr (.inl inside)
    next =>
      obtain ⟨m, mapped⟩ := Option.isSome_iff_exists.1 mapped
      refine .inl (Bool.or_eq_true_iff.2 ((Option.or_eq_some_iff.1 mapped).imp
        (fun found => (mappingAt_found found).2) fun found => ?_))
      obtain ⟨i, rfl, there⟩ := Option.bind_eq_some_iff.1 found.2
      exact (mappingAt_found there).2
  low _ mapped := by
    obtain ⟨_, mapped⟩ := Option.isSome_iff_exists.1 mapped
    have bounds := And.intro (c.space_mapped mapped) (places launch x)
    simp only [userPages]
    omega
  stackHigh := by
    have bounds := And.intro c.room (places launch x)
    simp only [processImage, taskSize, pageBytes, stackShift]
    omega
  stackAbove := by simpa only [ProcessImage.rsp, processImage, c.rsp_eq] using above ..
  path := by
    have path : ((stack p l boot launch x).layout (stackTop launch x)).stringsAddr +
        (Stack.cStrings (launch.args ++ launch.env)).length =
          (processImage p l boot launch x).stackTop - 9 - launch.path.length :=
      Stack.Args.path_eq c.positive
    rw [← path, processImage, stack]
    cases boot.vdsoFile <;> exact congrArg (_ :: ·) (c.unused (by decide))
  stackSize := by
    have bounds := And.intro c.low_bounds (And.intro c.room (places launch x))
    simp only [ProcessImage.rsp, processImage, c.rsp_eq, stackLow, pageBytes] at bounds ⊢
    omega
  stackRoom _ mapped below := by
    obtain ⟨_, mapped⟩ := Option.isSome_iff_exists.1 mapped
    have bounds := And.intro (c.space_mapped mapped) (places launch x)
    simp only [processImage, pageBytes] at below ⊢
    omega
  argBlock := c.vectors
  describes := c.describes
  givenAuxv := c.told
  vdso := c.hasVdso
  vdsoApart k inside := by
    have order := And.intro (c.vdsoPages_within inside) c.vdso_apart.2.1
    refine Bool.eq_false_iff.2 fun covered => (Bool.or_eq_true_iff.1 covered).elim
      (fun covered => absurd (c.program.covers_within covered) (by unfold pageBytes; omega)) ?_
    intro covered
    have ⟨i, found, covered⟩ := (Option.any_eq_true _ _).1 covered
    have := c.vdso_apart.2.2 i found
    exact absurd ((c.interpreter i found).1.covers_within covered) (by unfold pageBytes; omega)
  vdsoFound _ inside _ := c.found_vdso inside
  regs := ⟨rfl, fun g other => (Table.get_set' _ _ g _).trans (if_neg other), rfl, rfl, rfl, rfl,
    ⟨by simp only [nullDataSegments, processImage, regs]; decide, rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, rfl⟩
  pid := c.pid
  xsaveSize := ⟨.refl, by simp [processImage], c.frames⟩
  unused := ⟨fun _ _ mapped => show _ < 2 ^ 35 by
    have := And.intro (c.space_mapped mapped) (places launch x)
    omega, c.zeros⟩
  heap := by
    have bounds := And.intro (slide_bounds x) c.heap
    simp only [processImage, pageBytes, brkShift]
    split <;> omega
  mmapBase := by
    simp only [ProcessImage.highestBase, processImage, mmapBase, stackTop]
    split
    next =>
      refine .inr ⟨?_, .inl rfl⟩
      simp only [Launch.baseBelow, minStackRoom,
      pagesFor, taskSize, pageBytes]
      omega
    next => exact .inl rfl
  legacyBase := by
    have := (base_bounds c.settings launch x).2
    simp only [processImage, TASK_UNMAPPED_BASE, maxShift, ARCH_MMAP_RND_BITS_MAX, pageBytes]
    omega
  fixed := c.fixedPlaces links

end Checked

variable {f : File} {e : Elf}

theorem interpreter_found (found : interpreter p boot launch x = some i) :
    p.elf.interpreter.isSome = true ∧ i.file = launch.interpreter ∧
      Elf.parseInterpreter launch.interpreter = some i.elf ∧
      i.base = if i.elf.kind == .exec then 0
        else place boot launch x [p] ((i.elf.stop - i.elf.start) / 4096) - i.elf.start := by
  simp only [interpreter, Option.ite_none_left_eq_some, Option.map_eq_some_iff] at found
  obtain ⟨named, _, parsed, rfl⟩ := found
  exact ⟨by simpa [Option.isSome_iff_ne_none] using named, rfl, parsed, rfl⟩

theorem links {fits}
    (ok : (p.elf.interpreter.isNone || (Elf.parseInterpreter launch.interpreter).any fits)) :
    launch.InterpreterFor p.elf (interpreter p boot launch x) := by
  match found : interpreter p boot launch x with
  | none => simp_all [interpreter, Launch.InterpreterFor]; grind
  | some i => exact (interpreter_found found).imp_right (.imp_right And.left)

theorem interpreter_fits (good : boot.settings.valid) (c : Fits p)
    (found : interpreter p boot launch x = some i)
    (low : i.elf.kind = .dyn → i.elf.start = 0 ∨
      i.elf.stop ≤ 6 * 2 ^ 40 ∧ (i.elf.stop < p.start ∨ p.stop ≤ 6 * 2 ^ 40)) :
    Fits i ∧ i.start < i.stop ∧ (i.elf.kind = .exec → i.base = 0) ∧
      (i.elf.kind = .dyn → i.start = place boot launch x [p] (imageSpan i).count) := by
  have ⟨_, _, parsed, base⟩ := interpreter_found found
  replace parsed : Elf.Parsed .. := .inr parsed
  have := And.intro (Elf.parse_nonempty parsed) (And.intro (base_bounds good launch x) i.elf.bounds)
  cases kind : i.elf.kind <;> simp only [kind, beq_iff_eq, reduceCtorEq, reduceIte] at base
  · exact ⟨⟨Elf.parse_ordered parsed, by omega, by simp [kind, Elf.Kind.lowest, pageBytes]⟩,
      Nat.add_lt_add_left this.1 _, fun _ => base, nofun⟩
  replace low := low kind
  have found := (findRoom_found [imageSpan p] (mmapBase boot launch) (legacyBase launch x)
    ((i.elf.stop - i.elf.start) / 4096)).one.2
  simp only [place, pageBytes, List.map] at base ⊢
  have : i.elf.start < findRoom [imageSpan p] (mmapBase boot launch) (legacyBase launch x)
    ((i.elf.stop - i.elf.start) / 4096) * 4096 := by
    have := c.span
    unfold PageRange.stop at found
    omega
  clear found
  have fits : Fits i := ⟨Elf.parse_ordered parsed, by omega, by omega⟩
  have := fits.span
  unfold Image.start Image.stop at *
  rw [show (imageSpan i).count = (i.elf.stop - i.elf.start) / 4096 by omega]
  exact ⟨fits, by omega, nofun, fun _ => by omega⟩

theorem fits_bounds {more} (fits : Elf.fitsWith e more) : more ≤ 6 * 2 ^ 40 ∧
    (e.kind = .dyn → e.start + e.totalSize + e.maxAlignment ≤ 6 * 2 ^ 40) ∧
    e.stop + more + 2 ^ 31 ≤ 117281240292690 := by
  have : taskSize = 2 ^ 47 - 4096 ∧ maxShift = 2 ^ 44 ∧ vdsoRoom = 2 ^ 31 := by decide
  simp only [Elf.fitsWith, Elf.needs, Bool.and_eq_true, leb_iff, beq_iff_eq] at fits
  refine ⟨by omega, fun movable => ?_, by omega⟩
  rw [if_pos movable] at fits
  omega

theorem spared_bounds {i g} (spared : Elf.sparedBy e f i g) :
    (e.kind = .exec → i.stop ≤ e.start ∨ e.stop ≤ i.start) ∧ (e.kind = .dyn → i.stop = 0 ∨
      i.stop + e.maxAlignment + e.skew f ≤ 0x555555554000 ∨
      0x655555554000 + e.stop ≤ i.start + e.start) := by
  have : ELF_ET_DYN_BASE = 0x555555554000 ∧ maxShift = 2 ^ 44 := by decide
  simp only [Elf.sparedBy, Bool.and_eq_true, Bool.or_eq_true, leb_iff, beq_iff_eq] at spared
  constructor <;> intro kind <;> simp only [kind, reduceCtorEq, reduceIte] at spared <;> omega

theorem checked (parsed : Elf.parse f = some e) (ok : loadable f launch)
    (pid : isTaskId x.pid = true) (good : boot.settings.valid) :
    Checked (program boot launch x f e) (interpreter
        (program boot launch x f e) boot launch x) boot launch x := by
  simp only [loadable, parsed, Option.any_some, Bool.and_eq_true] at ok
  have skew := And.intro (e.skew_pages f) (Elf.skew_le parsed)
  replace parsed : Elf.Parsed .. := .inl parsed
  have bounds := And.intro (slide_bounds x) (And.intro e.bounds (base_bounds good launch x))
  have start := And.intro (lowered e (wanted boot launch x e)) (Elf.parse_nonempty parsed)
  have top := And.intro (places launch x) e.span_le
  have pages := (roomy good launch).1
  match found : interpreter (program boot launch x f e) boot launch x with
  | none =>
    have named : e.interpreter = none := (found ▸ links (boot := boot)
      (p := program boot launch x f e) (x := x) ok.1 :)
    have := wanted_alone boot launch x named
    have fits := fits_bounds parsed.made.2
    refine ⟨⟨Elf.parse_ordered parsed, ?_, ?_⟩, ?_, ?_, ?_, ?_, nofun, nofun, nofun, ?_, ok.2, pid,
      good⟩
    all_goals
      revert fits
      cases kind : e.kind <;> simp [program, minBrk, ELF_ET_DYN_BASE, Image.start, Image.stop,
        Image.place, Elf.Kind.lowest, kind, named, pageBytes] <;> omega
  | some i =>
    have ⟨named, _, other, base⟩ := interpreter_found found
    have ⟨path, named⟩ : ∃ path, e.interpreter = some path := Option.isSome_iff_exists.1 named
    have want : ELF_ET_DYN_BASE ≤ wanted boot launch x e ∧
        wanted boot launch x e ≤ ELF_ET_DYN_BASE + 2 ^ 40 := by
      simp only [wanted, named, Option.isSome_some, if_true]
      split <;> omega
    have ⟨_, same, fits⟩ :=
      (Option.any_eq_true _ _).1 ((Bool.or_eq_true_iff.1 ok.1).resolve_left (by simp [named]))
    cases other.symm.trans same
    replace other : Elf.Parsed .. := .inr other
    have more (movable : i.elf.kind = .dyn) := And.imp_left fits_bounds
      (by simpa [movable] using fits : e.fitsWith i.elf.needs ∧ e.leavesRoom i.elf)
    have spared (fixed : i.elf.kind = .exec) : i.base = 0 ∧ 4096 ≤ i.elf.start ∧ _ :=
      ⟨by simpa [fixed] using base, by simpa [fixed, Elf.Kind.lowest] using Elf.lowest_le other,
        spared_bounds (by simpa [fixed] using fits : e.sparedBy f i.elf launch.interpreter)⟩
    simp only [Elf.leavesRoom, Bool.or_eq_true, beq_iff_eq, leb_iff, taskSize, pageBytes] at more
    clear base
    replace fits := And.intro (fits_bounds parsed.made.2).2 (fits_bounds other.made.2).2.2
    have : i.elf.start + i.elf.totalSize < Elf.needs i.elf := by
      unfold Elf.needs hugePage
      omega
    have := And.intro i.elf.span_le i.elf.bounds.1
    unfold ELF_ET_DYN_BASE at want
    have own : Fits (program boot launch x f e) := ⟨Elf.parse_ordered parsed, ?_, ?_⟩
    refine ⟨own, ?_, ?_, ?_, ?_, fun _ same
        => Option.some.inj same ▸ interpreter_fits good own found ?_,
      fun _ same => Option.some.inj same ▸ ?_, fun _ _ => ?_, ?_, ok.2, pid, good⟩
    all_goals
      revert fits more spared
      cases kind : e.kind <;> cases i.elf.kind <;> simp [program, minBrk, ELF_ET_DYN_BASE,
        Image.start, Image.stop,
        Image.place, Elf.Kind.lowest, kind, named, maxShift, ARCH_MMAP_RND_BITS_MAX] <;> omega

end Load

theorem load_loaded {boot : Boot} {f : File} {launch : Launch} {x : LoaderChoices}
    {s : UserMachine interface State}
    (found : load boot f launch x = some s) : Loaded s boot f launch := by
  simp only [load, Option.ite_none_right_eq_some, Bool.and_eq_true] at found
  obtain ⟨⟨⟨ok, good⟩, pid⟩, found⟩ := found
  have ⟨linkable, _⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨e, parsed, rfl⟩ := Option.map_eq_some_iff.1 found
  rw [parsed] at linkable
  have c := Load.checked parsed ok pid good
  exact ⟨_, c.valid ok parsed (Load.links linkable), rfl, c.wellFormed⟩

theorem startExists : Theorems.StartExists := by
  intro _ h _ f launch id w (good : h.boot.settings.valid) ok task initial
  have ⟨e, parsed, _⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 ok).1
  let x : LoaderChoices := ⟨0#128, id⟩
  let p := Load.program h.boot launch x f e
  let y := Load.processImage p (Load.interpreter p h.boot launch x) h.boot launch x
  refine ⟨⟨y.machine h.boot launch, w, []⟩, ⟨load_loaded (x := x) ?_, initial, rfl⟩, rfl⟩
  rw [load, ok, parsed, if_pos (by simp [x, task, good])]
  rfl

end Linux
end X86.User
