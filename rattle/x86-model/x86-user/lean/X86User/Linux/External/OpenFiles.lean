-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.FdPromises

/-! Flags, offsets, counts and `epoll` lists of files that only the process holds. A part is
checked or learnt only if no other call changed it meanwhile. -/

@[expose] public section
namespace X86.User.Linux

/-- How often the live number has been given. -/
def State.turn (x : State) (n : Nat) : Option Nat :=
  (x.fds.map (·.files.gives.get n)).filter fun _ => x.fdState n == .live

def State.holdsFile (x : State) (name : Nat) : Bool := (x.openFiles.files.get name).isSome

/-- The offset or count is no longer known. -/
def FileBody.blur : FileBody → FileBody
  | .offset _ => .offset none
  | .count _ semaphore => .count none semaphore
  | other => other

def FileBody.isList : FileBody → Bool
  | .watches _ _ _ => true
  | _ => false

/-- What a call does to the file at a number. `ends` gets the reply, the body before the call and
what is sure of the file now. It gives the file after the call, or refuses the reply. -/
structure FileUse where
  number : Nat
  (setsFlags moves releases : Bool)
  starts : OpenFile → OpenFile
  ends : Answered → FileBody → OpenFile → Option OpenFile

namespace FileUse
variable (n : Nat)

def atStart (f : OpenFile → OpenFile) : FileUse := ⟨n, false, false, false, f, fun _ _ => some⟩

/-- Others get hold of the file. -/
def shares : FileUse := atStart n ({ · with shared := true })

/-- The file gets a second number. -/
def copies : FileUse := atStart n ({ · with copied := true })

/-- Whoever polls a list holds its files meanwhile. -/
def lends : FileUse :=
  atStart n fun f => { f with copied := true, shared := f.shared || f.body.isList }

def closes : FileUse := { atStart n fun f => f with releases := true }

def onBody (starts : FileBody → FileBody)
    (ends : Answered → FileBody → OpenFile → Option FileBody) : FileUse :=
  { atStart n fun f => { f with body := starts f.body } with
    ends r old f := (ends r old f).map ({ f with body := · }) }

def moving (ends : Answered → OpenFile → Option FileBody) : FileUse :=
  { onBody n (fun b => b) fun r _ => ends r with moves := true }

/-! ## Flags -/

def onFlags (new : Option Nat → Option Nat) : FileUse :=
  { atStart n fun f => f with
    setsFlags := true
    ends r _ f := some { f with flags := if r.failed then f.flags else new f.flags } }

def setsBlocking (blocks : Bool) : FileUse :=
  onFlags n (·.map fun old =>
    (old &&& (SETFL_MASK - O_NONBLOCK)) + if blocks then 0 else O_NONBLOCK)

def getsFlags : FileUse :=
  { atStart n fun f => f with
    ends r _ f :=
      let shown := r.count &&& SETFL_MASK
      if r.failed then some f
      else admitIf (·.all (· == shown)) f.flags { f with flags := some shown } }

/-- Other than for files and sockets, only nonblocking calls give EAGAIN, and only blocking
ones are interrupted. -/
def waitsRightly (r : Answered) (f : OpenFile) : Bool :=
  (r.before.fdInfo n).kind.all [.named, .socket, .memfd].contains || f.flags.all fun flags =>
    r.result != negErrno (if flags &&& O_NONBLOCK == 0 then EAGAIN else ERESTARTSYS)

/-! ## Offsets and counts -/

def advanced (writes : Bool) (r : Answered) (f : OpenFile) : FileBody :=
  match f.body with
  | .offset position =>
    let appends := writes && f.flags.all (· &&& O_APPEND != 0)
    .offset ((position.filter fun _ => !appends).map (· + r.count))
  | other => other.blur

def transfers (writes : Bool) : FileUse :=
  moving n fun r f => admitIf (waitsRightly n r) f (advanced writes r f)

def blurs : FileUse := moving n fun _ f => some f.body.blur

def seeks : FileUse :=
  moving n fun r f =>
    match f.body with
    | .offset position =>
      let start :=
        if r.number 2 == SEEK_SET then some 0 else position.filter fun _ => r.number 2 == SEEK_CUR
      let lands := fun k => (k + r.number 1) % 2 ^ 64 == r.count
      if r.failed then some f.body else admitIf (·.all lands) start (.offset (some r.count))
    | other => some other

def isWait (r : Answered) : Bool := [negErrno EAGAIN, negErrno ERESTARTSYS].contains r.result

def reads : FileUse :=
  moving n fun r f =>
    match f.body with
    | .count value semaphore =>
      let got := (u64At (r.output 1) 0).toNat
      if isWait r then admitIf (waitsRightly n r f && ·.all (· == 0)) value f.body
      else if r.failed then some (if r.result == negErrno EFAULT then f.body.blur else f.body)
      else if semaphore then
        admitIf (got == 1 && · != some 0) value (.count (value.map (· - 1)) true)
      else admitIf (got != 0 && ·.all (· == got)) value (.count (some 0) false)
    | _ => admitIf (waitsRightly n r) f (advanced false r f)

def writes (fixed : Bool) : FileUse :=
  moving n fun r f =>
    match f.body with
    | .count value semaphore =>
      let sum := (value.filter fun _ => fixed).map (· + (u64At ((r.input 1).take 8) 0).toNat)
      if isWait r then admitIf (waitsRightly n r f && ·.all (2 ^ 64 - 1 ≤ᵇ ·)) sum f.body
      else if r.failed then some f.body
      else admitIf (·.all (· <ᵇ 2 ^ 64 - 1)) sum (.count sum semaphore)
    | _ => admitIf (waitsRightly n r) f (advanced true r f)

/-! ## Lists of `epoll` -/

/-- Entries that are gone stay while a wait is under way. -/
def prune (waits : CallCount) (list : List Watch) : List Watch :=
  list.filter (!·.gone || waits.begun != waits.done)

/-- The entries for the number that thread `i` names, which no other call changed if `calm`. The
file is surely `listed`, surely `unlisted`, or neither. A changed entry that equals a later one is
dropped. -/
def settle (i : Nat) (r : Answered) (calm : Bool) (entries : List Watch) : Option (List Watch) :=
  let turn := (r.before.turn (r.number 2)).filter fun _ => calm
  let name := turn.bind fun _ => r.before.openFiles.names.get (r.number 2)
  let others := entries.filter (·.adder != some i)
  let listed := turn.isSome && others.any fun w => !w.gone && w.turn == turn
  let unlisted := calm && others.all (·.gone)
  let fits :=
    if r.failed then
      !(listed && r.result == negErrno ENOENT) && !(unlisted && r.result == negErrno EEXIST)
    else !if r.number 1 == EPOLL_CTL_ADD then listed else unlisted
  let after := fun (w : Watch) =>
    if w.adder == some i then
      { w with
        turn := turn, file := name.filter r.before.holdsFile, adder := none, gone := r.failed }
    else if r.failed then w
    else { w with turn := none, gone := w.gone || (listed && w.turn == turn) }
  let once := fun w (rest : List Watch) =>
    if after w != w && rest.contains (after w) then rest else after w :: rest
  if fits || r.before.refuses r.result then some (entries.foldr once []) else none

def controls (i target : Nat) (event : List Byte) : FileUse :=
  let new : Watch :=
    ⟨target, none, none, (u64At event 0).field 0 32, (u64At event 4).toNat, some i, false⟩
  onBody n
    (fun
      | .watches list changes waits => .watches (if event.isEmpty then list else new :: list)
        (changes.set target ((changes.get target).begin 1)) waits
      | other => other)
    fun r old f =>
      match old, f.body with
      | .watches _ before _, .watches list changes waits =>
        let kept := list.filter (·.file.all r.before.holdsFile)
        let calm := (before.get target).calmUntil (changes.get target) 1
        (settle i r calm (kept.filter (·.number == target))).map fun entries =>
          .watches (prune waits (entries ++ kept.filter (·.number != target)))
            (changes.set target ((changes.get target).finish 1)) waits
      | _, other => some other

/-- The event has the data of the entry, and only what it asked for, errors and hang-ups. -/
def reports (x : State) (event : U64 × U64) (w : Watch) : Bool :=
  let allowed := w.events ||| EPOLLERR ||| EPOLLHUP
  w.data == event.2.toNat && event.1.field 0 32 ||| allowed == allowed && w.file.all x.holdsFile

def awaits (apart : Bool) : FileUse :=
  onBody n
    (fun
      | .watches list changes waits => .watches (prune waits list) changes (waits.begin 1)
      | other => other)
    fun r _ f =>
      match f.body with
      | .watches list changes waits =>
        let part := fun skip => Answered.pieces 12 ((r.output 1).drop skip) r.count
        admitIf (!apart || ·.all fun y => list.any (reports r.before y)) ((part 0).zip (part 4))
          (.watches list changes (waits.finish 1))
      | other => some other

end FileUse

open FileUse in
/-- `asked` has no reply. No one else can change the data at argument 1 if it is `fixed`, nor the
output there if it is `apart`. -/
def fileUses (i : Nat) (asked : Answered) (fixed apart : Bool) : Sysno → List FileUse :=
  let arg := asked.number
  fun
  | .read => [reads (arg 0)]
  | .write => [writes (arg 0) fixed]
  | .readv => [transfers (arg 0) false]
  | .writev => [transfers (arg 0) true]
  | .preadv2 | .pwritev2 => [blurs (arg 0)]
  | .sendfile => [blurs (arg 0), blurs (arg 1)]
  | .splice | .copy_file_range => [blurs (arg 0), blurs (arg 2)]
  | .lseek => [seeks (arg 0)]
  | .fcntl =>
    if arg 1 == F_GETFL then [getsFlags (arg 0)]
    else if arg 1 != F_SETFL then []
    else [onFlags (arg 0) fun _ => some (arg 2 &&& SETFL_MASK)]
  | .ioctl => if arg 1 == FIONBIO then [setsBlocking (arg 0) (asked.int 2 0 == 0)] else []
  | .mq_getsetattr => [shares (arg 0)]
  | .fsconfig => [shares (arg 4)]
  | .close => if asked.before.tasks.length == 1 then [closes (arg 0)] else []
  | .epoll_ctl =>
    let ours := (asked.before.openFiles.names.get (arg 0)).any asked.before.holdsFile
    [controls (arg 0) i (arg 2) (asked.input 3),
     if ours then atStart (arg 2) fun f => f else lends (arg 2)]
  | .epoll_wait | .epoll_pwait | .epoll_pwait2 => [awaits (arg 0) apart]
  | .sendmsg | .sendmmsg => (fdsInControl (asked.input 6) (asked.input 6).length).map shares
  | _ => []

/-! ## New files -/

def Mark.flags (word : Nat → U64) : Mark → Nat
  | .ifFlag arg _ => (word arg).toNat
  | _ => 0

def OpenFile.new (flags : Option Nat) (body : FileBody) : OpenFile :=
  ⟨flags, body, .none, .none, false, false⟩

def FileKind.body (first asked : Nat) : FileKind → FileBody
  | .memfd => .offset (some 0)
  | .eventfd => .count (some first) (asked &&& EFD_SEMAPHORE != 0)
  | .epoll => .watches [] (.const .none) .none
  | _ => .stream

/-- `asked` has the flags of the call. -/
def NewFile.fresh (word : Nat → U64) (asked place : Nat) : NewFile → Option OpenFile
  | .other | .copy | .taken => none
  | .opened _ | .made .named _ | .made .pidfd _ =>
    some { OpenFile.new none .stream with copied := true }
  | .made kind _ => some (.new (some (asked &&& O_NONBLOCK)) (kind.body (word 0).toNat asked))
  | .pipeEnds => some (.new (some (asked &&& (O_NONBLOCK + place * O_DIRECT))) .stream)

/-! ## Around a call -/

/-- The call puts files at the numbers `shown`: new ones, or that of `source`. If `shown` is `none`
it may be any file at any number. `target` is a number that the call replaces. -/
structure Placing where
  source : Option Nat
  target : Option Nat
  fresh : (place : Nat) → Option OpenFile
  shown : SyscallReply → Option (List Nat)

def Placing.nothing : Placing := ⟨none, none, fun _ => none, fun _ => some []⟩

namespace OpenFiles

def change (name : Option Nat) (f : Option OpenFile → Option OpenFile) (o : OpenFiles) :
    OpenFiles :=
  { o with files := name.toList.foldr (fun k t => t.set k (f (t.get k))) o.files }

def loseIf (raced : Bool) (o : OpenFiles) : OpenFiles := if raced then o.lose else o

def inUse (o : OpenFiles) (n : Nat) : Bool := o.users.any (·.2 == n)

/-- All is lost if another file may be at the number, or a list is shared. -/
def start (i : Nat) (t : FdTable) (use : FileUse) (o : OpenFiles) : OpenFiles :=
  let count := fun (f : OpenFile) =>
    use.starts { f with
      shared := f.shared || t.slots.get use.number == .unknown
      flagSets := f.flagSets.begin use.setsFlags.toNat, moves := f.moves.begin use.moves.toNat }
  let name := o.names.get use.number
  let listGoes := (name.bind o.files.get).any fun f => f.body.isList && (count f).shared
  { loseIf (t.contested use.number || listGoes) (change name (·.map count) o) with
    users := (i, use.number) :: o.users }

/-- The call began in `old`. -/
def stop (old : OpenFiles) (r : Answered) (use : FileUse) (o : OpenFiles) : Option OpenFiles :=
  let name := old.names.get use.number
  match name.bind old.files.get, (name.bind o.files.get).filter (!·.shared) with
  | some e, some f =>
    let flagsHeld := e.flagSets.calmUntil f.flagSets use.setsFlags.toNat
    let calm := !use.moves || e.moves.calmUntil f.moves 1
    let blur := fun (b : FileBody) => if calm then b else b.blur
    let sure := { f with flags := f.flags.filter fun _ => flagsHeld, body := blur f.body }
    ((use.ends r e.body sure).or (admitIf r.before.refuses r.result sure)).map fun g =>
      o.change name fun _ =>
        if use.releases && !f.copied && !r.failed then none
        else some { g with
          flags := if flagsHeld then g.flags else f.flags.filter fun _ => !use.setsFlags
          body := blur g.body
          flagSets := f.flagSets.finish use.setsFlags.toNat
          moves := f.moves.finish use.moves.toNat }
  | _, _ => some o

def stopAll (old : OpenFiles) (r : Answered) : List FileUse → OpenFiles → Option OpenFiles
  | [], o => some o
  | use :: rest, o => (stop old r use o).bind (stopAll old r rest)

/-- `y` is the number and its place in the reply. A new file counts if nothing was lost
meanwhile. -/
def put (old : OpenFiles) (p : Placing) (y : Nat × Nat) (o : OpenFiles) : OpenFiles :=
  match (p.fresh y.2).filter fun _ => old.losses == o.losses with
  | none => { o with names := o.names.set y.1 (p.source.bind old.names.get) }
  | some f =>
    { o with
      names := o.names.set y.1 (some o.made), files := o.files.set o.made (some f)
      made := o.made + 1 }

end OpenFiles

/-- It runs in `FdUse.around`, so the table does not show the reply yet. Linux may look numbers up
from `first` on. All is lost if a number that the call looks up or fills changes hands meanwhile:
before this step (`late`), at the request (`aim`) or by the reply (`raced`). -/
def followingFiles (i : Nat) (first : Option FdTable) (uses : List FileUse) (p : Placing)
    (view : State → SyscallReply → Answered) (c : M SyscallReply) : M SyscallReply := do
  let all := p.source.toList.map FileUse.copies ++ uses
  let x ← getModifyState fun x =>
    let begun := fun t => all.foldr (OpenFiles.start i t) x.openFiles
    let late := all.any fun use => { x with fds := first }.turn use.number != x.turn use.number
    { x with openFiles := ((x.fds.map begun).getD x.openFiles).loseIf late }
  let old := x.openFiles
  let aim := fun (y : State) => if p.target.any y.openFiles.inUse then loseFiles y else y
  (atRequest aim c).interpret (onReply fun a y =>
    let others := { y.openFiles with users := y.openFiles.users.filter (·.1 != i) }
    let shown := (p.shown a).getD []
    let raced := (p.shown a).isNone || shown.any others.inUse
      || y.fds.all fun t => all.any ((t.finish i).contested ·.number)
        || first.all fun u => shown.any (FdTable.displaced i · u t)
    let placed := (shown.zipIdx.foldr (OpenFiles.put old p) others).loseIf raced
    let r := view ({ y with openFiles := placed }.since i first) a
    (old.stopAll r all placed).map ({ y with openFiles := · }))

end X86.User.Linux
