-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Properties

/-! Weakest preconditions for one thread: what must hold now for an instruction, or a stay in the
kernel, to be modelled at each step and to end well however it is answered. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {α κ ω L σ : Type}

/-- A thread's rights, byte by byte. -/
structure Footprint where
  /-- Nobody else changes these. Other bytes may change at any time. -/
  stable : PAddr → Prop
  writable : PAddr → Prop
  code : PAddr → Prop

/-- Code does not change. -/
def Footprint.Valid (f : Footprint) : Prop := ∀ a, f.code a → f.stable a ∧ ¬ f.writable a

def Footprint.Same (f : Footprint) (m seen : Contents) : Prop :=
  ∀ a, f.stable a → seen.get a = m.get a

def Footprint.Writes (f : Footprint) (loc : Loc) : Prop := ∀ a, a ∈ loc → f.writable a

/-! ## Instructions -/

/-- A thread inside an instruction. -/
structure InstrState where
  saved : Regs
  /-- Memory as the thread sees it. Only stable bytes count. -/
  mem : Contents
  /-- A translation has faulted on a page that is mapped but not in memory. -/
  delayed : Bool

def InstrState.write (x : InstrState) (bytes : Bytes) : InstrState :=
  { x with mem := x.mem.write bytes }

variable (h : UserConfig) (space : AddressSpace) (f : Footprint)

/-- There is no rule for what the world answers. -/
def PlatformWp : (q : PlatformReq) → (q.Ans → Prop) → Prop
  | .readMsr index, Q => ∀ v, h.admitsMsr index v → Q v
  | .clock, _ | .random, _ => False
  | q, Q => ∀ a : q.Ans, Q a

def ReqWp (x : InstrState) : (q : Req) → (q.Ans → InstrState → Prop) → Prop
  | .any bound, Q => ∀ v, v ≤ bound → Q v x
  | .choice d, Q => ∀ b, (h.cfg.profile d).admits b → Q b x
  | .translate la acc, Q =>
    Q (space.translate la acc) x ∧ (∀ cause, Q (.pageFault cause) { x with delayed := true }) ∧
      ∀ a, space.MayMap acc.kind la.toNat a → Q (.ok a) x
  | .fetch loc, Q => (∀ a, a ∈ loc → f.code a) ∧ Q (some (loc.map x.mem.get)) x
  | .load loc, Q =>
    (space.Permits .read loc ∧ ∀ seen, f.Same x.mem seen → Q (seen.read _ loc) x) ∨ ∀ v, Q v x
  | .store _ bytes, Q => f.Writes bytes.loc ∧ Q () (x.write bytes)
  | .rmw _ loc g, Q => f.Writes loc ∧ ∀ seen, f.Same x.mem seen →
      Q (seen.read _ loc) (x.write (loc.place (g (seen.read _ loc))))
  | .fence _, Q => Q () x
  | .persist g, Q => Q () { x with saved := g x.saved }
  | .platform q, Q => PlatformWp h q fun a => Q a x
  | .changeTlb _, Q | .readApic, Q | .writeApic _, Q => ∀ a, Q a x
  | .translatePhysical _ _, Q | .virt _, Q => ∀ a, Q a x

def Wp (Q : α → InstrState → Prop) (E : Exception → InstrState → Prop) : Prog α → InstrState → Prop
  | .ret a, x => Q a x
  | .exit (.raise e), x => E e x
  | .exit _, _ => False
  | .ask q k, x => Req.Modelled space x.saved q ∧ ReqWp h space f x q fun a => Wp Q E (k a)

/-! ## Stays in the kernel -/

/-- The events on a path from `s`. -/
inductive Trace (S : σ → L × Option (Event I) → σ → Prop) (s : σ) : List (Event I) → σ → Prop
  | start : Trace S s [] s
  | event {past : List (Event I)} {t u : σ} {l : L} {e : Event I} (before : Trace S s past t)
      (step : S t (l, some e) u) : Trace S s (past ++ [e]) u
  | silent {past : List (Event I)} {t u : σ} {l : L} (before : Trace S s past t)
      (step : S t (l, none) u) : Trace S s past u

/-- The world may be in state `w` after the trace. -/
def World.Reachable (W : World I ω) (trace : List (Event I)) (w : ω) : Prop :=
  ∃ id first, W.Initial id first ∧ Trace W.Step first trace w

/-- A process as its one thread sees it. -/
structure View (I : Interface) (κ : Type) where
  kernel : κ
  mem : Contents
  trace : List (Event I)

structure TraceSpec (I : Interface) where
  allowed : List (Event I) → Prop
  post : List (Event I) → I.Status → Prop
  /-- The thread may wait forever. -/
  mayWait : Prop

variable (K : Kernel I κ) (W : World I ω) (goal : TraceSpec I) (thread : Nat)

def View.loc (v : View I κ) (x : Buffer) : Loc := x.loc (K.space v.kernel)

def ifInput (x : Buffer) (bytes : List Byte) : List Byte := if x.kind == .read then bytes else []

def View.Grants (v : View I κ) (ranges : List Buffer) : Prop :=
  ranges.all (·.accessible (K.space v.kernel))

def View.Intact (v : View I κ) (pins : List Pin) : Prop := pins.all (·.intact (K.space v.kernel))

def View.note (v : View I κ) (e : Event I) : View I κ := { v with trace := v.trace ++ [e] }

/-- The state of the kernel is as the thread sees it. -/
def View.Current (v : View I κ) : Prop := K.viewOf thread v.kernel = v.kernel

/-- A change of state leaves the pinned buffers intact and the process current. -/
def View.Keeps (v after : View I κ) (pins : List Pin) : Prop :=
  after.Intact K pins ∧ (v.Current K thread → after.Current K thread)

/-- The pinned buffers are intact before. There is no rule for a child in the model. -/
def KernelWp (pins : List Pin) (v : View I κ) :
    (q : KernelReq I κ) → (q.Ans → View I κ → Prop) → Prop
  | .peek _, _ | .rmw _ _, _ | .spawn _ _ _ _, _ | .exec _ _, _ => False
  | .choose x, Q => ∀ a, I.allows x a → Q a v
  | .scanNonzero g, Q => ∀ used,
    let after := { v with kernel := g used v.kernel }
    v.Keeps K thread after pins ∧ Q () after
  | .getModify g, Q =>
    let after := { v with kernel := g v.kernel }
    v.Keeps K thread after pins ∧ Q v.kernel after
  | .pinRead buffer, Q =>
    v.Grants K [buffer] ∧ ∀ seen, f.Same v.mem seen → Q ((v.loc K buffer).map seen.get) v
  | .pin buffer, Q => v.Grants K [buffer] ∧ Q () v
  | .pinLoose buffer, Q => v.Grants K [buffer] ∧ ∀ seen, f.Same v.mem seen →
      Q (ifInput buffer ((v.loc K buffer).map seen.get)) v
  | .load a g, Q => v.Grants K [.word32 a .read] ∧ ∀ seen, f.Same v.mem seen →
      let word := seen.read 32 (v.loc K (.word32 a .read))
      let after := { v with kernel := g word v.kernel }
      v.Keeps K thread after pins ∧ Q word after
  | .store a bytes, Q =>
    let loc := v.loc K (.forStore a bytes)
    v.Grants K [.forStore a bytes] ∧ f.Writes loc ∧
      Q () { v with mem := v.mem.write (loc.zip bytes) }
  | .unpin _, Q | .drain, Q | .drainOther _, Q | .flushCode _, Q => Q () v
  | .block ready, Q => (goal.mayWait ∨ ready v.kernel) ∧ Q () v
  | .fork child, Q =>
    let after := v.note (.notice thread (child.notice none v.kernel))
    (child.inModel = false ∧ goal.allowed after.trace) ∧ Q true after
  | .notify what, Q =>
    let after := v.note (.notice thread what)
    goal.allowed after.trace ∧ Q () after
  | .send q g, Q =>
    let after := { v.note (.request thread q) with kernel := g v.kernel }
    (goal.allowed after.trace ∧ v.Keeps K thread after pins) ∧ Q () after
  | .receive q admit ready, Q =>
    ready v.kernel = false ∧ ∀ w, W.Reachable v.trace w →
    (W.describes w thread q ∧ (goal.mayWait ∨ W.willReply w thread q)) ∧
    (W.willReply w thread q → ∃ a x w', admit a v.kernel = some x ∧ W.Replies w thread q a w') ∧
    ∀ a x w', admit a v.kernel = some x → W.Replies w thread q a w' →
      let after := { v.note (.reply thread q a) with kernel := x }
      (goal.allowed after.trace ∧ v.Keeps K thread after pins) ∧ Q (some a) after

/-- The thread has ended, and with a status the run has. -/
def TraceSpec.Ended (trace : List (Event I)) : Option I.Status → Prop
  | none => goal.mayWait
  | some status => goal.post trace status

def withNotice (trace : List (Event I)) : Option I.Notice → List (Event I)
  | none => trace
  | some what => trace ++ [.notice thread what]

def KernelProgWp (Q : UserRegs → View I κ → Prop) :
    KernelProg I κ UserRegs → (pins : List Pin) → View I κ → Prop
  | .ret u, _, v => Q u v
  | .exit (.thread last), _, v =>
    let after := withNotice thread v.trace (last v.kernel).notice
    (goal.allowed v.trace → goal.allowed after) ∧ goal.Ended after (last v.kernel).status
  | .exit (.fail _), _, _ | .exit .unmodelled, _, _ => False
  | .ask q k, pins, v =>
    KernelWp f K W goal thread pins v q fun a =>
      KernelProgWp Q (k a) (q.pinnedAfter (K.space v.kernel) pins)

end X86.User
