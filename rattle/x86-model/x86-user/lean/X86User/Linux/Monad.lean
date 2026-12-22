-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Flags
public import X86User.Linux.Choose
public import X86User.Linux.State

/-! The monad in which Linux is written. -/

@[expose] public section
namespace X86.User.Linux
variable {α β : Type}

abbrev M (α : Type) : Type := KernelProg interface State α

def chance (c : Chance) : M Bool := choose (.chance c)

def anyBits (width : Nat) : M (Bits width) := choose (.bits width)

def modifyState (f : State → State) : M Unit := do
  let _ ← getModifyState f
  pure ()

/-- The result is the old memory. -/
def getModifyMm (f : MmState → MmState) : M MmState := do return (← getModifyState (onMm f)).mm

def getMm : M MmState := do return (← get).mm

def modifyMm (f : MmState → MmState) : M Unit := modifyState (onMm f)

def pinRead (a : U64) (size : Nat) : M (List Byte) := request (.pinRead ⟨a, size, .read⟩)

def pin (a : U64) (size : Nat) : M Unit := request (.pin ⟨a, size, .write⟩)

/-- Linux has copied what it read, so those buffers are unpinned. -/
def unpinReads : M Unit := request (.unpin (·.kind == .write))

def peek (x : Buffer) : M (Option (List Byte) × State) := request (.peek x)

def load32 (a : U64) (f : Bits 32 → State → State) : M (Bits 32) := request (.load a f)

def update32 (a : U64) (f : Bits 32 × State → Bits 32 × State) : M (Bits 32 × State) :=
  request (.rmw a f)

def change32 (a : U64) (f : Bits 32 → Bits 32) : M (Bits 32) := do
  return (← update32 a fun y => (f y.1, y.2)).1

def drain : M Unit := request .drain

def block (ready : State → Bool) : M Unit := request (.block ready)

def notify (what : Notice) : M Unit := request (.notify what)

abbrev awaitReply (q : Request) (fits : q.Reply → Bool) (ready : State → Bool) :
    M (Option q.Reply) :=
  request (I := interface) (.receive q (admitIf fits) ready)

/-- Send a request and wait for a reply that `fits`. Once the state is `ready`, none need come. -/
def askWorld (q : Request) (fits : q.Reply → Bool) (ready : State → Bool) : M (Option q.Reply) := do
  request (.send q fun x => x)
  awaitReply q fits ready

def unmodelled : M α := .exit .unmodelled

/-- Nothing is claimed unless `ok`. Comments on calls say "must" for this. -/
def demand (ok : Bool) : M Unit := if ok then pure () else unmodelled

def orUnmodelled : Option α → M α
  | none => unmodelled
  | some a => pure a

@[inline] def when (b : Bool) (m : M Unit) : M Unit := if b then m else pure ()

def void (m : M α) : M Unit := do
  let _ ← m
  pure ()

abbrev askEvenIfDying (q : Request) : M Unit := void (askWorld q (fun _ => true) fun _ => false)

abbrev scanMm (f : (used : Nat → Bool) → MmState → MmState) : M Unit :=
  request (.scanNonzero fun used => onMm (f used))

def forM (f : α → M Unit) : List α → M Unit
  | [] => pure ()
  | a :: rest => do
    f a
    forM f rest

/-- Visit each in any order. -/
def inAnyOrder (visit : Nat → M Unit) (threads : List Nat) : (left : Nat) → M Unit
  | .zero => pure ()
  | .succ left => do
    let j := threads.getD (← choose (.index (threads.length - 1))) 0
    visit j
    inAnyOrder visit (threads.filter (· != j)) left

def mapM (f : α → M β) : List α → M (List β)
  | [] => pure []
  | a :: rest => do return (← f a) :: (← mapM f rest)

/-! ## Arguments and results of calls -/

def callNumber (u : UserRegs) : Nat := (u.gpr.get .rax).field 0 32

def syscallArgs (u : UserRegs) : List U64 := [Gpr.rdi, .rsi, .rdx, .r10, .r8, .r9].map u.gpr.get

def negErrno (error : Errno) : U64 := 0#64 - Bits.ofNat 64 error

def errnoOf (result : U64) : Errno := (0#64 - result).toNat

/-- The result is an error number, from -4095 to -1. -/
def isErrno (result : U64) : Bool := 2 ^ 64 - MAX_ERRNO ≤ᵇ result.toNat

def validError : OrError α → Bool
  | .error number => validErrno number
  | .ok _ => true

def isFailure : OrError α → Bool
  | .error number => validErrno number
  | .ok _ => false

/-- End the call with an error. -/
def fail (error : Errno) : M α := .exit (.fail error)

def failIf (b : Bool) (error : Errno) : M Unit := when b (fail error)

def failIfSome : Option Errno → M Unit
  | none => pure ()
  | some error => fail error

def failAny : M α := do fail (← choose .anyErrno)

def failAmong (usual : Errno) (others : List Errno) : M α := do
  fail (← choose (.errno usual others))

def orFail : OrError α → M α
  | .error error => fail error
  | .ok a => pure a

/-- If `c` fails, run `cleanup` before passing the failure on. -/
def onFail (c : M α) (cleanup : Errno → M Unit) : M α := do
  match ← c.attempt with
  | .error error => do
    cleanup error
    fail error
  | .ok a => pure a

/-- Run `cleanup` after `c`, even if it fails. -/
abbrev ensuring (c : M α) (cleanup : M Unit) : M α := do
  let result ← c.attempt
  cleanup
  orFail result

/-- Fail if the word is an error. -/
def ofWord (result : U64) : M U64 := if isErrno result then fail (errnoOf result) else pure result

/-- The word that the program gets: the result, or the negated error if `c` fails. -/
def toWord (c : M U64) : M U64 := do
  match ← c.attempt with
  | .error error => pure (negErrno error)
  | .ok v => pure v

def returnZero (m : M Unit) : M U64 := do
  m
  pure 0#64

def mayFail (failure : M Unit) : M Unit := do when (← chance .fails) failure

/-- A chance that comes only finitely often in a row. -/
def boundedChance (i : Nat) (call : Sysno) (c : Chance) : M Bool := do
  let left := (((← get).task i).retries.lookup call).getD (← choose .retries)
  let comes := (← chance c) && left != 0
  let count := if comes then [(call, left - 1)] else []
  modifyState (updateTask i fun t => { t with retries := count ++ t.retries.filter (·.1 != call) })
  pure comes

/-! ## Buffers -/

/-- The word at an offset in pinned bytes. -/
def u64At (bytes : List Byte) (offset : Nat) : U64 := Bits.ofBytes 64 ((bytes.drop offset).take 8)

/-- Pin and read a 32-bit number. -/
def pinReadU32 (a : U64) : M Nat := do return (Bits.ofBytes 32 (← pinRead a 4)).toNat

def copyOut (a : U64) (bytes : List Byte) : M Unit := do
  pin a bytes.length
  store a bytes

def store32 (a : U64) (v : Bits 32) : M Unit := do
  demand (a.field 0 2 == 0)
  store a v.toBytes

/-- Store bytes one by one, from the last. -/
def storeEach (byte : M Byte) (a : U64) : (size : Nat) → M Unit
  | .zero => pure ()
  | .succ size => do
    store (a + Bits.ofNat 64 size) [← byte]
    storeEach byte a size

/-- Store any bytes. -/
def havoc (a : U64) (size : Nat) : M Unit := storeEach (anyBits 8) a size

abbrev havocAll (ranges : List Buffer) : M Unit := forM (fun x => havoc x.start x.size) ranges

def copyOutAny (a : U64) (size : Nat) : M Unit := do
  pin a size
  havoc a size

end X86.User.Linux
