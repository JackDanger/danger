-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Commands
public import X86User.Linux.Monad

/-! The table of descriptors. A new one is the lowest free number (`give`), and a close frees it.
That is all for calls that do not overlap. The table changes with requests and replies, but Linux
acts at moments in between, so calls that overlap leave some numbers in doubt. -/

@[expose] public section
namespace X86.User.Linux

/-- The same state, but unknown if it is `lost`. -/
def FdState.unless (s lost : FdState) : FdState := if s == lost then .unknown else s

def FdCall.closes (c : FdCall) (n : Nat) : Bool :=
  match c.work with
  | .closes first count => first ≤ᵇ n && n <ᵇ first + count
  | _ => false

/-- What it holds may be open before the reply. -/
def FdCall.installsEarly (c : FdCall) : Bool :=
  match c.work with
  | .returns | .copies => false
  | _ => c.holds != 0

def FdWork.firstSeen (slots : FdSlots) : FdWork → FdSlots
  | .closes _ _ => .const .free
  | _ => slots

/-- The call may install a descriptor at a number in this state. -/
def FdWork.mayInstall (s : FdState) : FdWork → Bool
  | .replaces _ => true
  | _ => s != .live

/-- It may change the file or mark at the number, which it does not free. -/
def FdWork.alters (n : Nat) : FdWork → Bool
  | .replaces number => n == number
  | .marks first count => first ≤ᵇ n && n <ᵇ first + count
  | _ => false

/-- It does not name the number at which it installs. -/
def FdWork.fillsAny : FdWork → Bool
  | .replaces _ => false
  | _ => true

def FdCall.lost (c : FdCall) (n : Nat) : Bool := c.overtaken.get n != 0

/-- A call that was overtaken `times` at the number shows it as new. That uses up the oldest of
those times, for each call that `fillsAny` and counted them all. -/
def FdCall.excuse (n times : Nat) (c : FdCall) : FdCall :=
  if c.work.fillsAny && times ≤ᵇ c.overtaken.get n then
    { c with overtaken := c.overtaken.set n (c.overtaken.get n - 1) }
  else c

/-- At most `spare` of these numbers are free. -/
def passesOver (slots : FdSlots) (spare first : Nat) : (count : Nat) → Bool
  | .zero => true
  | .succ count =>
    if slots.get first != .free then passesOver slots spare (first + 1) count
    else spare != 0 && passesOver slots (spare - 1) (first + 1) count

namespace FdTable
variable (i : Nat)

/-! ## New numbers -/

def call (t : FdTable) : Option FdCall := t.calls.find? (·.thread == i)

def finish (t : FdTable) : FdTable := { t with calls := t.calls.filter (·.thread != i) }

def changeAll (f : FdSlots → FdSlots) (t : FdTable) : FdTable :=
  { t with slots := f t.slots, calls := t.calls.map fun c => { c with seen := f c.seen } }

/-- The number has been in use. -/
def touch (n : Nat) : FdTable → FdTable := changeAll fun s => s.set n ((s.get n).unless .free)

def install (n : Nat) (t : FdTable) : FdTable := { touch n t with slots := t.slots.set n .live }

/-- Numbers have been given unseen. -/
def forget : FdTable → FdTable := changeAll (·.map (·.unless .free))

def closers (t : FdTable) (n : Nat) : List Nat := (t.calls.filter (·.closes n)).map (·.thread)

/-- More calls are closing the number than its reuses account for. Each frees it at most once. -/
def mayBeClosed (t : FdTable) (n : Nat) : Bool :=
  (t.reused.filter (·.1 == n)).length <ᵇ (t.closers n).length

/-- The call gets `n`, if it may. From `first` on, `n` skips no more numbers that stayed free during
the call than other calls held. It is not live, unless it has changed hands since or a close may
have freed it. -/
def give (first n : Nat) (t : FdTable) : Option FdTable :=
  (t.call i).bind fun c =>
    if !passesOver c.seen c.othersHeld first (n - first) then none
    else if c.lost n then
      some (touch n { t with calls := t.calls.map (·.excuse n (c.overtaken.get n)) })
    else if t.slots.get n != .live then some (install n t)
    else if t.mayBeClosed n then some { touch n t with reused := t.reused ++ [(n, t.closers n)] }
    else none

def giveAll (first : Nat) : List Nat → FdTable → Option FdTable
  | [], t => some (finish i t)
  | n :: rest, t => (give i first n t).bind (giveAll first rest)

/-! ## Closing and replacing -/

/-- Calls under way may have installed a file at a number that is now closed or replaced. -/
def overtake (first count : Nat) (gone : Nat → Bool) (t : FdTable) : FdTable :=
  let times := fun (c : FdCall) n =>
    c.overtaken.get n + (gone n && c.work.mayInstall (t.slots.get n)).toNat
  { t with
    calls := t.calls.map fun c =>
      if c.installsEarly then { c with overtaken := c.overtaken.cover first count (times c) }
      else c }

def replace (n : Nat) (t : FdTable) : FdTable :=
  if (t.call i).any (·.lost n) then touch n t
  else install n (overtake n 1 (fun _ => true) t)

/-- The close by thread `i` accounts for the oldest reuse of each number that names it. -/
def settle (done : List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | r :: rest =>
    if r.2.contains i && !done.contains r.1 then settle (r.1 :: done) rest
    else (r.1, r.2.filter (· != i)) :: settle done rest

/-- A reused number stays. Another is free if the call is `done` and it was not given meanwhile. -/
def close (first count : Nat) (done : Bool) (t : FdTable) (c : FdCall) : FdTable :=
  let spared := (t.reused.filter (·.2.contains i)).map (·.1)
  let after := fun n =>
    if spared.contains n then t.slots.get n
    else if done && c.seen.get n == .free then .free else (t.slots.get n).unless .live
  { overtake first count (!spared.contains ·) t with
    slots := t.slots.cover first count after, reused := settle i [] t.reused }

/-! ## Requests, and copies for a child -/

/-- What a copy for a child can no longer be sure of, given the call `other`. -/
def doubt (t : FdTable) (other c : FdCall) : FdCall :=
  match c.work, other.work with
  | .copies, .closes first count =>
    { c with
      seen := c.seen.cover first count fun n =>
        if t.mayBeClosed n then (c.seen.get n).unless .live else c.seen.get n }
  | .copies, _ => if other.installsEarly then { c with seen := c.seen.map (·.unless .free) } else c
  | _, _ => c

def begin (work : FdWork) (holds : Nat) (t : FdTable) : FdTable :=
  let new : FdCall := ⟨i, work, holds, 0, work.firstSeen t.slots, .const 0⟩
  let u := { t with calls := new :: t.calls }
  let total := (u.calls.map (·.holds)).sum
  { t with
    calls := (t.calls.foldr u.doubt new :: t.calls.map (u.doubt new)).map fun c =>
      { c with othersHeld := max c.othersHeld (total - c.holds) } }

/-- The copy is complete. The descriptor for the child is still to come. -/
def copy (t : FdTable) (c : FdCall) : FdTable := begin i (.copied c.seen) c.holds (finish i t)

def forChild (t : FdTable) : FdSlots :=
  match (t.call i).map (·.work) with
  | some (FdWork.copied slots) => slots
  | _ => .const .unknown

/-! ## Files and marks -/

/-- Unknown unless state, file and mark are sure, whatever the calls under way have done. -/
def steady (t : FdTable) (n : Nat) : FdState :=
  if t.calls.any (·.work.alters n) then .unknown
  else if t.slots.get n == .live then if t.mayBeClosed n then .unknown else .live
  else if t.calls.any (·.installsEarly) then .unknown else t.slots.get n

/-- What has held since `old`, as thread `i` sees it. -/
def since (old t : FdTable) : FdTable :=
  let same := fun n => old.files.gives.get n == t.files.gives.get n
    && old.files.marks.get n == t.files.marks.get n && old.steady n == (finish i t).steady n
  .of (.ofFn fun n => if same n then old.steady n else .unknown) t.files

/-- Another file may have taken the place of the one that the call installed. -/
def displaced (n : Nat) (old t : FdTable) : Bool :=
  let regiven := old.files.gives.get n != t.files.gives.get n && t.slots.get n != .free
  (t.call i).all fun c => c.lost n || (c.installsEarly && regiven)

/-- A call under way may have put another file at the number. -/
def contested (t : FdTable) (n : Nat) : Bool :=
  t.calls.any fun c => c.installsEarly
    && (c.work.alters n || (c.work.fillsAny && (t.slots.get n != .live || t.mayBeClosed n)))

/-- What is sure of the file that the call installed. Linux marks numbers whether or not they are
open. -/
def installed (n : Nat) (file : FdInfo) (old t : FdTable) : FdInfo :=
  let unmarked := old.files.marks.get n == t.files.marks.get n
  if displaced i n old t then .unknown
  else { file with cloexec := file.cloexec.filter fun _ => unmarked }

def note (new : Nat × FdInfo) (t : FdTable) : FdTable :=
  { t with
    files.info := t.files.info.set new.1 new.2
    files.gives := t.files.gives.set new.1 (t.files.gives.get new.1 + 1)
    files.top := max t.files.top (new.1 + 1) }

def noteUnseen (t : FdTable) : FdTable := { t with files.gives := t.files.gives.map (· + 1) }

def mark (first count : Nat) (cloexec : Nat → Option Bool) (t : FdTable) : FdTable :=
  { t with
    files.info := t.files.info.cover first (min count (t.files.top - first)) fun n =>
      { t.files.info.get n with cloexec := cloexec n }
    files.marks := t.files.marks.cover first count (t.files.marks.get · + 1) }

end FdTable

/-! ## The table of the current process -/

def onFds (f : FdTable → FdTable) (x : State) : State := { x with fds := x.fds.map f }

def tryOnFds (f : FdTable → Option FdTable) (x : State) : Option State :=
  match x.fds with
  | none => some x
  | some t => (f t).map fun u => { x with fds := some u }

def loseFiles (x : State) : State := { x with openFiles := x.openFiles.lose }

/-- No other process shares the table any more. -/
def ownFds (x : State) : State :=
  { x with fds := x.fds.or (some (.of (.const .unknown) (.of (.const .unknown) 0))) }

/-- With the table as it has held since thread `i` began its call, with `old`. -/
def State.since (x : State) (i : Nat) (old : Option FdTable) : State :=
  { x with fds := old.bind fun t => x.fds.map (t.since i) }

/-- No negative number is open. -/
def State.fdState (x : State) (n : Nat) : FdState :=
  let s := (x.fds.map (·.slots.get n)).getD .unknown
  if 2 ^ 31 ≤ᵇ n then .free else if x.lowestFds then s else s.unless .free

def State.fdInfo (x : State) (n : Nat) : FdInfo :=
  if x.fdState n == .live then (x.fds.map (·.files.info.get n)).getD .unknown else .unknown

def State.fdTop (x : State) : Nat := (x.fds.map (·.files.top)).getD 0

def State.installed (x : State) (i : Nat) (old : Option FdTable) (n : Nat) (file : FdInfo) :
    Nat × FdInfo :=
  (n, (old.bind fun t => x.fds.map (t.installed i n file)).getD .unknown)

/-- The number is closed, or only names a path where the call needs more. -/
def State.notFound (x : State) (n : Nat) (takesPath : Bool) : Bool :=
  x.fdState n == .free || (!takesPath && (x.fdInfo n).access == some O_PATH)

/-- New numbers are below 2 ^ 31 and any known limit. Without `lowestFds` they may skip any. -/
def giveFds (i first : Nat) (shown : NewFds) (x : State) : Option State :=
  if shown.any fun y => 2 ^ 31 ≤ᵇ y.1 || x.fdLimit.any (· ≤ᵇ y.1) then none
  else tryOnFds (fun t => (shown.foldr FdTable.note t).giveAll i
    (if x.lowestFds then first else 2 ^ 31) (shown.map (·.1))) x

/-! ## Around a call -/

/-- The first request also has this effect. -/
def atRequest (f : State → State) : M SyscallReply → M SyscallReply
  | .ask (.send q g) k => .ask (.send q fun x => f (g x)) k
  | .ask q k => .ask q fun a => atRequest f (k a)
  | done => done

/-- An error from `refusals` that does not ask to start again. -/
def isRefusal (refusals : List Errno) (result : U64) : Bool :=
  let error := errnoOf result
  isErrno result && refusals.contains error
    && (error <ᵇ ERESTARTSYS || ERESTART_RESTARTBLOCK <ᵇ error)

def State.refuses (x : State) (result : U64) : Bool := isRefusal x.refusals result

def orRefusal (f : SyscallReply → State → Option State) (a : SyscallReply) (x : State) :
    Option State :=
  (f a x).or (admitIf (fun b => x.refuses b.result && b.outputs.all (·.isEmpty)) a x)

/-- A reply to a system call must also pass `f`, which may change the state, or be a refusal with no
output. -/
def onReply (f : SyscallReply → State → Option State) : (q : KernelReq interface State) → M q.Ans
  | .receive (.syscall call args cut) admit ready =>
    request (I := interface)
      (.receive (.syscall call args cut) (fun a x => (admit a x).bind (orRefusal f a)) ready)
  | q => request q

/-- The call joins `FdTable.calls` at its request, and `ends` judges the reply. With no reply it
stays. -/
def onTable (i : Nat) (work : FdWork) (holds : Nat) (ends : SyscallReply → State → Option State)
    (c : M SyscallReply) : M SyscallReply :=
  atRequest (onFds (FdTable.begin i work holds)) (c.interpret (onReply ends))

/-- The reply shows the new numbers, or `none` if it may hide some. -/
def givingFds (i : Nat) (work : FdWork) (holds first : Nat) (old : Option FdTable)
    (new : State → (place : Nat) → FdInfo) (shown : SyscallReply → Option (List Nat)) :
    M SyscallReply → M SyscallReply :=
  onTable i work holds fun a x =>
    match shown a with
    | none => some (onFds (fun t => t.noteUnseen.forget.finish i) x)
    | some numbers =>
      let files := numbers.zipIdx.map fun y => x.installed i old y.1 (new (x.since i old) y.2)
      giveFds i first files x

def replacingFd (i n : Nat) (old : Option FdTable) (new : State → FdInfo) :
    M SyscallReply → M SyscallReply :=
  onTable i (.replaces n) 1 fun a x =>
    let file := x.installed i old n (new (x.since i old))
    if isErrno a.result then some (onFds (·.finish i) x)
    else admitIf (· <ᵇ 2 ^ 31) n (onFds (fun t => ((t.note file).replace i n).finish i) x)

def markingFds (i first count : Nat) (cloexec : Bool) (old : Option FdTable) :
    M SyscallReply → M SyscallReply :=
  onTable i (.marks first count) 0 fun a x =>
    let mark := FdTable.mark first count fun n =>
      if (x.since i old).fdState n == .live then some cloexec else none
    some (onFds (fun t => (if isErrno a.result then t else mark t).finish i) x)

/-- `close` frees its number `evenOnError`, unless it may have been refused. `close_range` does
not. -/
def closingFds (i first count : Nat) (evenOnError : Bool) : M SyscallReply → M SyscallReply :=
  onTable i (.closes first count) 0 fun a x =>
    let surely := (evenOnError && !x.refuses a.result) || !isErrno a.result
    let close := FdTable.close i first count surely
    some (onFds (fun t => (((t.call i).map (close t)).getD t).finish i) x)

def gettingFdLimit (written : SyscallReply → List Byte) (c : M SyscallReply) : M SyscallReply :=
  c.interpret (onReply fun a x => admitIf (fun bytes => isErrno a.result || bytes.isEmpty
    || x.fdLimit.all (· == (u64At bytes 0).toNat)) (written a) x)

/-- Calls of other threads may have read the old limit, so beside them it is lost. A fault may
follow the change, and `forgetFds` may come meanwhile. An unknown limit stays unknown. -/
def settingFdLimit (new : Nat) (c : M SyscallReply) : M SyscallReply := do
  let x ← get
  let learn := fun (a : SyscallReply) (y : State) =>
    let limit := x.fdLimit.map fun old => if isErrno a.result then old else new
    let known := x.tasks.length == 1 && a.result != negErrno EFAULT && y.lowestFds
    { y with fdLimit := limit.filter fun _ => known }
  atRequest ({ · with fdLimit := none }) (c.interpret (onReply fun a y => some (learn a y)))

/-! ## Descriptors in buffers -/

/-- Four bytes each. -/
def fdsIn (bytes : List Byte) : List Nat :=
  (List.range (bytes.length / 4)).map fun k => (u64At bytes (4 * k)).field 0 32

/-- Those in at most `left` control messages. Each starts with its length, level and type, and is
padded to a multiple of 8. Negative numbers are errors. -/
def fdsInControl (bytes : List Byte) : (left : Nat) → List Nat
  | .zero => []
  | .succ left =>
    let size := (u64At bytes 0).toNat
    let kind := u64At bytes 8
    let gives :=
      kind.field 0 32 == SOL_SOCKET && [SCM_RIGHTS, SCM_PIDFD].contains (kind.field 32 32)
    (if gives then (fdsIn ((bytes.take size).drop 16)).filter (· <ᵇ 2 ^ 31) else [])
      ++ fdsInControl (bytes.drop (max 16 ((size + 7) / 8 * 8))) left

end X86.User.Linux
