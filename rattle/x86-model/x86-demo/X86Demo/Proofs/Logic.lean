-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.RoundTrip
public import X86Demo.Compiler
public import X86Demo.Proofs.Instructions
public import X86Demo.ProofInfra.Proofs.Adequate
public import X86Demo.ProofInfra.Proofs.Program
public import X86Demo.ProofInfra.Proofs.Trace

/-! A program logic for the compiler's code, with one rule for each instruction. -/

@[expose] public section
namespace X86.Demo
open User Linux WpEnv

/-- What is fixed during a run. -/
structure Setting where
  config : UserConfig
  scope : Scope
  footprint : Footprint
  file : List Byte
  small : 9 * file.length + 2 ^ 22 < 0x555555554000
  text : List Byte

variable (X : Setting)

/-! ## Runs that end -/

def goal (text : List Byte) : TraceSpec interface := ⟨fun _ => True, Prints text, False⟩

/-- One instruction leads to `Q`, or ends the process well. -/
def Step (a : IntRegs) (v : View interface State)
    (Q : IntRegs → View interface State → Prop) : Prop :=
  ∀ σ (p : Program σ) x, (∀ b w, Q b w → p.After x b w) →
    p.Steps (fun _ _ _ => true) X.config X.footprint (.reliableOutput 1#64)
      (goal X.text) 0 x a v

/-- A tree of steps, each branch of which ends. -/
inductive Plan : IntRegs → View interface State → Type
  | step {a v} (Q) (now : Step X a v Q) (next : ∀ b w, Q b w → Plan b w) : Plan a v

def Halts (a : IntRegs) (v : View interface State) : Prop := Nonempty (Plan X a v)

def plans : Program (Σ a v, Plan X a v) where
  scope := X.scope
  At x a v := x.1 = a ∧ x.2.1 = v
  Next | ⟨_, _, .step _ _ next⟩, y => ∃ b w q, y = ⟨b, w, next b w q⟩

variable {X} {a : IntRegs} {v : View interface State}

theorem Step.halts (now : Step X a v (Halts X)) : Halts X a v :=
  ⟨.step _ now fun _ _ => Classical.choice⟩

theorem Plan.ends (p : Plan X a v) : ((plans X).plan 0).Ends ⟨a, v, p⟩ := by
  induction p with
  | step _ _ _ ih => exact .step fun _ ⟨_, _, _, e⟩ => e ▸ ih ..

theorem Halts.total {u} {s : UserMachine interface State} (halts : Halts X (intRegs u) v)
    (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ =>
      (goal X.text).post := by
  have ⟨p⟩ := halts
  refine (adequate _ _ _ _ (isaWithin fun _ _ _ => true) X.config _ (plans X).scope.linux
    (.reliableOutput 1#64) (goal X.text) ((plans X).plan 0) _ 0 ⟨_, _, p⟩ u v
    (Program.follows valid (.of_still (fun _ _ _ _ => id) fun _ _ => rfl) ?_) alone ready
    ⟨plain, idle, rfl, rfl⟩ trivial ⟨0, _, rfl, .start⟩).2.2 id p.ends
  rintro ⟨_, _, _, now, next⟩ _ _ ⟨rfl, rfl⟩
  exact now _ _ _ fun b w q => ⟨⟨b, w, next b w q⟩, ⟨_, _, _, rfl⟩, rfl, rfl⟩

/-! ## Code, registers, stack and output -/

abbrev Traces := List (Event interface) → Prop

def Wrote (bytes : List Byte) : Traces := fun trace =>
  trace.all (isTransfer writeCalls 1#64) = true ∧ output 1#64 trace = bytes

variable (X) in
/-- The file and the stack are in memory, and the trace is one of `out`. -/
structure Holds (stack : List U64) (out : Traces) (v : View interface State) : Prop where
  apart : v.kernel.space.Apart
  code : PointsTo v.kernel.space X.footprint v.mem .execute base X.file
  slots : ∃ free : List Byte, free.length + 8 * stack.length = 8 * X.file.length ∧
    ∀ kind ∈ [.read, .write], PointsTo v.kernel.space X.footprint v.mem kind
      (stackTop - 8 * X.file.length) (free ++ stack.flatMap Bits.toBytes)
  trace : out v.trace

/-- The address of code at the end of the file. -/
def Setting.address (X : Setting) (code : Code) : U64 :=
  .ofNat 64 (base + X.file.length - (assemble code).length)

def pointer (stack : List U64) : U64 := .ofNat 64 (stackTop - 8 * stack.length)

def encodes (i : Instr) : Bool := (encodePortably (Encode.baseline .long64 []) i).isSome

/-- The code ends the file, and each of its instructions has an encoding. -/
def Setting.EndsWith (X : Setting) (code : Code) : Prop :=
  assemble code <:+ X.file ∧ code.all encodes = true

variable (X) in
/-- Running from `code`, the rest of the file, meets the goal. -/
def Ends (code : Code) (g : Table Gpr U64) (stack : List U64) (out : Traces) : Prop :=
  X.EndsWith code → ∀ flags v, Holds X stack out v → Halts X ⟨g, X.address code, flags⟩ v

variable {body rest : Code} {g : Table Gpr U64} {stack : List U64} {out : Traces}
  {flags : Flags} {i : Instr} {r src : Gpr} {w : U64}

theorem assemble_append : assemble (body ++ rest) = assemble body ++ assemble rest :=
  List.flatMap_append

theorem Setting.EndsWith.after (here : X.EndsWith (body ++ rest)) : X.EndsWith rest :=
  ⟨(List.suffix_append ..).trans (assemble_append ▸ here.1),
    (Bool.and_eq_true_iff.1 (List.all_append ▸ here.2)).2⟩

theorem Setting.EndsWith.tail (here : X.EndsWith (i :: rest)) : X.EndsWith rest :=
  after (body := [i]) here

theorem Holds.fetches (m : Holds X stack out v) (here : X.EndsWith (i :: rest)) : ∃ bytes,
    Fetches (fun _ _ _ => true) X.config X.footprint ⟨g, X.address (i :: rest), flags⟩ v
      bytes i (X.address rest) := by
  have ⟨bytes, encoded⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 here.2).1
  have decodes cpu : Decodes cpu bytes i :=
    fun _ => encodePortablyDecodes _ _ _ _ (Encode.extends_baseline rfl) encoded
  have first : assemble (i :: rest) = bytes ++ assemble rest := by simp [assemble, encoded]
  have ⟨before, split⟩ := first ▸ here.1
  have length := congrArg List.length split
  simp only [List.length_append] at length
  have := X.small
  have part : (X.file.drop before.length).take bytes.length = bytes := by simp [← split]
  rw [Setting.address, Setting.address, first, List.length_append, show base + X.file.length -
    (assemble rest).length = base + before.length + bytes.length by omega]
  exact ⟨_, .inCode m.code _ _ (congrArg (Bits.ofNat 64) (by omega)) (by omega)
    (by unfold base; omega) (part.symm ▸ decodes) fun _ _ _ => rfl⟩

theorem Holds.compute (m : Holds X stack out v) (here : X.EndsWith (i :: rest))
    (computes : ∀ onFault env saved,
      let s : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, env⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      s.Computes i ⟨g, X.address rest, flags⟩ ⟨saved, v.mem, false⟩ fun b m =>
        Halts X b { v with mem := m }) :
    Halts X ⟨g, X.address (i :: rest), flags⟩ v :=
  Step.halts fun _ _ _ after => .compute (m.fetches here).choose_spec
    fun _ _ _ saved _ restarts r o now => (computes _ _ _ saved.user restarts r o now).mono
      fun _ _ _ ⟨saved, b, same, halts⟩ => ⟨saved, b, same, after _ _ halts⟩

theorem toNat_pointer : (pointer stack).toNat = stackTop - 8 * stack.length :=
  Nat.mod_eq_of_lt (by unfold stackTop ELF_ET_DYN_BASE; omega)

theorem pointer_cons (room : stack.length < X.file.length) :
    (pointer (w :: stack)).toNat % 8 = 0 ∧ (pointer (w :: stack)).toNat < 2 ^ 47 ∧
      pointer stack = pointer (w :: stack) + 8#64 := by
  have := X.small
  simp [← BitVec.toNat_inj, toNat_pointer, stackTop, ELF_ET_DYN_BASE]
  omega

theorem Holds.room (m : Holds X (w :: stack) out v) : stack.length < X.file.length := by
  have ⟨_, size, _⟩ := m.slots
  rw [List.length_cons] at size
  omega

theorem Holds.top (m : Holds X (w :: stack) out v) :
    PointsTo v.kernel.space X.footprint v.mem .read (pointer (w :: stack)).toNat w.toBytes := by
  have ⟨free, size, held⟩ := m.slots
  have := X.small
  have top := (held .read (.head _)).drop free.length
  rw [List.drop_left, List.flatMap_cons] at top
  rw [toNat_pointer, show stackTop - 8 * (w :: stack).length =
    stackTop - 8 * X.file.length + free.length by unfold stackTop ELF_ET_DYN_BASE; omega]
  exact top.left

theorem Holds.pop (m : Holds X (w :: stack) out v) : Holds X stack out v :=
  have ⟨free, size, held⟩ := m.slots
  { m with slots := ⟨free ++ w.toBytes, by simp_all [length_toBytes]; omega, by simpa using held⟩ }

theorem Holds.push (m : Holds X stack out v) (room : stack.length < X.file.length) :
    let sp := (pointer (w :: stack)).toNat
    ∃ old, old.length = 8 ∧ PointsTo v.kernel.space X.footprint v.mem .write sp old ∧
      Holds X (w :: stack) out { v with mem := v.kernel.space.store v.mem sp w.toBytes } := by
  have ⟨free, size, held⟩ := m.slots
  have := X.small
  obtain ⟨lower, old, rfl, eight⟩ : ∃ lower old, free = lower ++ old ∧ old.length = 8 :=
    ⟨_, _, (List.take_append_drop (free.length - 8) free).symm, by simp; omega⟩
  rw [List.length_append] at size
  rw [List.append_assoc] at held
  have upper kind use := List.drop_left ▸ (held kind use).drop lower.length
  have space := upper .write (.tail _ (.head _))
  rw [toNat_pointer, show stackTop - 8 * (w :: stack).length =
    stackTop - 8 * X.file.length + lower.length by simp [stackTop, ELF_ET_DYN_BASE]; omega]
  refine ⟨old, eight, space.left, m.apart,
    m.code.store_outside m.apart (.inl (by unfold base stackTop ELF_ET_DYN_BASE; omega)),
    ⟨lower, by simp; omega, fun kind use => ?_⟩, m.trace⟩
  have stored := (upper kind use).store (bytes := w.toBytes) space m.apart
    (by simp [length_toBytes, eight])
  rw [length_toBytes, List.drop_left' eight] at stored
  exact ((held kind use).left.store_outside m.apart (.inl (Nat.le_refl _))).append stored

/-! ## The rules -/

namespace Ends

theorem sets {value} (sets : Sets i r value) (k : Ends X rest (g.set r (value g)) stack out) :
    Ends X (i :: rest) g stack out :=
  fun here _ v m => m.compute here fun _ _ _ _ _ => sets _ _ _ _ fun f => k here.tail f v m

theorem movImm (k : Ends X rest (g.set r w) stack out) : Ends X (movImm r w :: rest) g stack out :=
  sets .movImm k

theorem mov (k : Ends X rest (g.set r (g.get src)) stack out) :
    Ends X (mov r src :: rest) g stack out :=
  sets .mov k

theorem alu {op} (k : Ends X rest (g.set r (op.apply (g.get r) (g.get src))) stack out) :
    Ends X (alu op r src :: rest) g stack out :=
  sets (.alu op) k

theorem unary {op : UnOp}
    (k : Ends X rest (g.set r (op.eval (.ofBitVec (g.get r))).toBitVec) stack out) :
    Ends X (op.instr r :: rest) g stack out := by
  cases op
  · exact sets .neg k
  · exact sets .not k

theorem binary {op : BinOp} (k : Ends X rest
      (g.set r (op.eval (.ofBitVec (g.get r)) (.ofBitVec (g.get src))).toBitVec) stack out) :
    Ends X (op.instr r src :: rest) g stack out := by
  cases op
  case mul => exact sets .imul k
  all_goals exact alu k

theorem divTen {n} (small : n < 2 ^ 64) (rax : g.get .rax = .ofNat 64 n)
    (rdx : g.get .rdx = 0#64) (rcx : g.get .rcx = 10#64)
    (k : Ends X rest ((g.set .rax (.ofNat 64 (n / 10))).set .rdx (.ofNat 64 (n % 10))) stack out) :
    Ends X (div .rcx :: rest) g stack out :=
  fun here _ v m => m.compute here fun _ _ _ _ _ =>
    .divTen small rax rdx rcx fun f => k here.tail f v m

theorem push (value : g.get r = w) (rsp : g.get .rsp = pointer stack)
    (room : stack.length < X.file.length)
    (k : Ends X rest (g.set .rsp (pointer (w :: stack))) (w :: stack) out) :
    Ends X (push r :: rest) g stack out := by
  intro here _ v m
  subst value
  have ⟨old, eight, held, pushed⟩ := m.push (w := g.get r) room
  have ⟨aligned, low, up⟩ := pointer_cons (w := g.get r) room
  exact m.compute here fun _ _ _ plain restarts =>
    .push plain restarts aligned low (rsp.trans up) held eight (k here.tail _ _ pushed)

theorem pop (rsp : g.get .rsp = pointer (w :: stack))
    (k : Ends X rest ((g.set .rsp (pointer stack)).set r w) stack out) :
    Ends X (pop r :: rest) g (w :: stack) out := by
  intro here _ v m
  have ⟨aligned, low, up⟩ := pointer_cons (w := w) m.room
  exact m.compute here fun _ _ _ plain restarts =>
    .pop plain restarts aligned low rsp m.top ((up ▸ k :) here.tail _ _ m.pop)

/-- Test a register and jump to `target`. -/
theorem branch {cond offset target} {taken : Bool}
    (tests : ∀ f : Flags, f.zf = (g.get r == 0#64) → f.sf = (g.get r).msb → cond.holds f = taken)
    (there : X.EndsWith target) (jumps : X.address target = X.address rest + offset)
    (yes : taken = true → Ends X target g stack out)
    (no : taken = false → Ends X rest g stack out) :
    Ends X (test r :: jumpIf cond offset :: rest) g stack out := by
  refine fun here _ v m => m.compute here fun _ _ _ _ _ =>
    .testSelf fun f zf sf _ => m.compute here.tail fun _ _ _ _ _ => ?_
  have := X.small
  exact .jcc (jumps ▸ by simp [Setting.address, base]; omega)
    (fun e => jumps ▸ yes (tests f zf sf ▸ e) there f v m)
    fun e => no (tests f zf sf ▸ e) here.tail.tail f v m

theorem address_add (here : X.EndsWith (body ++ rest)) :
    X.address rest = X.address (body ++ rest) + codeSize body := by
  have := here.1.length_le
  rw [Setting.address, Setting.address, codeSize, Bits.ofNat, ← BitVec.ofNat_add]
  rw [assemble_append, List.length_append] at this ⊢
  exact congrArg _ (by omega)

theorem ifNegative (yes : (g.get r).msb = true → Ends X (body ++ rest) g stack out)
    (no : (g.get r).msb = false → Ends X rest g stack out) :
    Ends X (ifNegative r body ++ rest) g stack out :=
  fun here => branch (taken := !(g.get r).msb) (fun _ _ sf => congrArg not sf)
    here.tail.tail.after (address_add here.tail.tail) (by simpa using no) (by simpa using yes) here

theorem repeatUntilZero
    (short : codeSize (repeatUntilZero r body) = codeSize (body ++ [test r]) + 2)
    (k : ∀ tail, (∀ g stack out,
        (g.get r ≠ 0#64 → Ends X (repeatUntilZero r body ++ rest) g stack out) →
        (g.get r = 0#64 → Ends X rest g stack out) → Ends X tail g stack out) →
      Ends X (body ++ tail) g stack out) :
    Ends X (repeatUntilZero r body ++ rest) g stack out := by
  intro here
  have back := address_add here
  have split : Demo.repeatUntilZero r body ++ rest = body ++ test r :: jumpIf _ _ :: rest :=
    (List.append_assoc ..).trans (List.append_assoc ..)
  rw [split]
  refine k _ (fun g _ _ yes no => branch (taken := g.get r != 0#64)
    (fun _ zf _ => congrArg not zf) here ?_ (by simpa using yes) (by simpa using no)) (split ▸ here)
  rw [back, short, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

theorem write {bytes} (rax : g.get .rax = 1#64) (rdi : g.get .rdi = 1#64)
    (rsi : g.get .rsi = pointer (w :: stack)) (rdx : g.get .rdx = 1#64)
    (taken : ∀ g', g'.get .rsp = g.get .rsp → (g'.get .rax - g'.get .rdx).msb = false →
      Ends X rest g' (w :: stack) (Wrote (bytes ++ [w.zext 8]))) :
    Ends X (syscall :: rest) g (w :: stack) (Wrote bytes) := by
  refine fun here _ v m => Step.halts fun _ _ _ next => ?_
  have ⟨writes, output⟩ := m.trace
  refine .write (fd := 1#64) (bytes := [w.zext 8]) (m.fetches here).choose_spec
    ⟨rax, congrArg Param.int.truncate rdi, rsi, rdx, ?_⟩ rfl (m.top.take 1) rfl
    ⟨trivial, fun _ _ => ⟨rfl, .inr rfl⟩,
      fun _ _ _ => ⟨⟨1#64, [], none⟩, ⟨rfl, .inr (Nat.le_refl _)⟩, (), fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
  · rw [toNat_pointer]
    unfold stackTop ELF_ET_DYN_BASE taskSize pageBytes
    omega
  intro reply sent ⟨_, _, _, allowed⟩
  let after := v.answered 0 _ reply
  have wrote : Wrote (bytes ++ _) after.trace := ⟨(all_note ..).trans
    (Bool.and_eq_true_iff.2 ⟨(all_note ..).trans (writes.symm ▸ rfl), rfl⟩),
    output_answered.trans (congr (congrArg _ output) taken_write)⟩
  have ⟨moved, quiet⟩ := allowed rfl
  have one : reply.result = 1#64 := by
    have most := sent.most
    simp_all [movedNothing, ← BitVec.toNat_inj, Bits.toNat]
    omega
  refine ⟨trivial, fun _ raised => (nomatch quiet.symm.trans raised),
    fun _ ⟨g', _, _⟩ back => next _ _ ?_⟩
  cases back.rip
  have less : g'.get .rax - g'.get .rdx = reply.result - 1#64 :=
    congr (congrArg _ back.rax) (back.kept rdx rfl)
  exact taken g' (back.kept rfl rfl) (by rw [less, one]; rfl) here.tail _ _
    { m with trace := (one ▸ wrote :) }

theorem exit {status} (good : ∀ trace, out trace →
      (goal X.text).post trace (.exited (status.slice 0 8))) :
    Ends X (exit status ++ rest) g stack out :=
  movImm (movImm fun here _ _ m => Step.halts fun _ _ _ _ =>
    .exit (m.fetches here).choose_spec rfl (good _ m.trace))

end Ends
end X86.Demo
