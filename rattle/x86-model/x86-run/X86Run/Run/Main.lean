-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Proofs.Interp
import X86Run.Run.Names
import X86Run.Run.Engine.NewProcess
import X86Run.Run.Engine.Pick
import X86Run.Run.Host.Processor
import X86Run.Run.Host.Program
import X86Run.Run.Engine.Vdso

/-! Loads a program and runs it, with this machine as the outside world. -/
namespace X86.User.Runner
open Linux

structure Options where
  box : String := ""
  seed : Nat := 1
  stack : Nat := 2 ^ 23
  threads : Nat := 64
  cpus : Nat := 4
  allocator : Allocator := .any
  (net chip amx count : Bool := false)
  command : List String := []

/-- Reads up to the first word that is not an option. -/
def Options.parse (o : Options) : List String → Option Options
  | "--box" :: box :: rest => parse { o with box } rest
  | "--seed" :: seed :: rest => do parse { o with seed := ← seed.toNat? } rest
  | "--stack" :: n :: rest => do parse { o with stack := (← n.toNat?) <<< 20 } rest
  | "--threads" :: n :: rest => do parse { o with threads := ← upTo PID_MAX_LIMIT n } rest
  | "--cpus" :: n :: rest => do parse { o with cpus := ← upTo 8192 n } rest
  | "--net" :: rest => parse { o with net := true } rest
  | "--chip" :: rest => parse { o with chip := true } rest
  | "--amx" :: rest => parse { o with amx := true } rest
  | "--count" :: rest => parse { o with count := true } rest
  | command => some { o with command }

def describe : Exception → String
  | .pageFault la { kind := .execute, .. } _ => s!"a jump or vDSO call to address {hex la.toNat}"
  | .pageFault _ { privilege := .implicit, .. } _ => "a read of a segment descriptor or gate"
  | .pageFault la .. => s!"a bad access to address {hex la.toNat}"
  | .divideError => "a division error"
  | .invalidOpcode => "an invalid instruction"
  | .generalProtection _ | .stackFault _ => "a protection fault"
  | .x87Error | .simdError => "a floating-point exception"
  | e => s!"the processor exception with vector {e.vector.toNat}"

/-- `last` is how the thread left user mode. -/
def explain (last : Thread interface κ) : StopReason → String
  | .stuck gap => gap.words
  | .privileged => "an instruction that uses state outside the process"
  | .badBuffer x =>
    s!"a system call whose {x.size}-byte buffer at {hex x.start.toNat} isn't all mapped as needed"
  | .other what => what
  | .undefined =>
    match last with
    | .running _ _ (.exit (.raise e)) => describe e
    | .running r _ _ =>
      let args := (syscallArgs r.user).map (hex ·.toNat)
      let number := callNumber r.user
      let call := (Sysno.decode number).elim s!"number {number}" (·.name)
      s!"system call {call} with arguments {" ".intercalate args}"
    | _ => "the delivery of a signal"

def place : Thread interface κ → Thread interface κ → String
  | .running r _ _, _ | _, .running r _ _ => s!" (instruction at {hex r.rip.toNat})"
  | _, _ => ""

def unknown (call : Sysno) : IO α := die s!"system call {call.name} cannot be passed to the host"

/-- A request under way. -/
structure Waiting where
  thread : Nat
  request : Request
  call : Outside.Pending

variable (launch : Launch) (sealed : IO.Ref (List Nat)) (makers : IO.Ref (List (U64 × U64)))
  (lines : IO.Ref (Array (Option Nat))) (image : List PageRange) {setup : Setup State}
  {Start : UserMachine interface State → Prop}

/-- `lines` has the thread of each line. A new thread takes the first line that is free. -/
def lineOf (s : RunState State) (i : Nat) : IO Outside.Line := do
  let owners ← lines.get
  let some k := owners.idxOf? i <|> owners.findIdx? (·.all (s.threads.get · |>.isAbsent))
    | die s!"more than {owners.size} threads"
  unless owners[k]! == i do lines.set (owners.set! k i)
  return k.toUInt64

/-- The segments of a program that has just been loaded, and of its dynamic linker. -/
def imageOf (x : State) (file linker : File) : List PageRange :=
  let told := fun key => ((x.savedAuxv.lookup key).getD 0).toNat
  let pages := fun (parsed : Option Elf) (base : Elf → Nat) => parsed.toList.flatMap fun e =>
    e.segments.map fun g => PageRange.between (base e + g.pageStart) (base e + g.pageEnd)
  pages (Elf.parse file) (told AT_ENTRY - ·.entry)
    ++ pages (Elf.parseInterpreter linker) fun _ => told AT_BASE

/-- The mapped pages below the stack, in order. -/
def pagesBelowStack (x : State) : List Nat :=
  let mapped := (x.allocHistory.filter (·.1 matches .map ..)).filterMap (·.2)
  let ranges := (x.vdso :: image ++ mapped).mergeSort (·.first ≤ ·.first)
  let add := fun ((seen, found) : Nat × List (List Nat)) (p : PageRange) =>
    let first := max seen p.first
    let stop := min x.stack.low (p.first + p.count)
    (max first stop, (List.range' first (stop - first)).filter (x.pages.get · |>.isSome) :: found)
  (ranges.foldl add (0, [])).2.reverse.flatten

/-- The guest's `/proc/self/maps` has addresses and rights, and names only the main stack. -/
def procSelfMaps (x : State) : Request → Request
  | q@(.syscall .openat [_, .input path, flags, _] _)
  | q@(.syscall .open_ [.input path, flags, _] _) =>
    if path != bytesOf "/proc/self/maps".toUTF8 then q else
    let address := fun page => (hex (page * pageBytes)).drop 2
    let low := address x.stack.low
    let rights := fun page => String.ofList <| (x.pages.get page).toList.flatMap fun m =>
      [if m.readable then 'r' else '-', if m.writable then 'w' else '-',
       if m.executable then 'x' else '-', if x.shared.get m.frame then 's' else 'p']
    let runs := (pagesBelowStack image x).splitBy fun a b => a + 1 == b && rights a == rights b
    let line := fun (run : List Nat) =>
      s!"{address run.head!}-{address (run.head! + run.length)} {rights run.head!} 0 0:0 0\n"
    let stack := s!"{low}-{address x.stack.top} rw-p 0 0:0 0 [stack]\n"
    Outside.openText (bytesOf (String.join (runs.map line) ++ stack).toUTF8) flags
  | q => q

variable (setup) in
/-- The next program has been told its descriptors, so the threads that it ends close none. -/
def send (s : RunState State) (i : Nat) (q : Request) (forced : Option U64) :
    IO Outside.Pending := do
  let line ← lineOf lines s i
  if let .execve path args env more _ := q then
    let auxv := launch.auxv.flatMap fun y => y.1.toBytes ++ y.2.toBytes
    let stack := s.kernel.stack.limit.toNat
    let closing := fun n => (switchTo i s.kernel).fds.any (·.mayBeClosed n)
    return ← answerExecve line auxv (pathToOpen path more) args env stack closing forced
  let alone := (switchTo i s.kernel).tasks.length == 1
  let plain := fun flags => hasFlags flags 0 (CLONE_FS ||| CLONE_FILES ||| CLONE_SYSVSEM)
  let y := switchTo i s.kernel
  let promised := fun result => match q with
    | .syscall call args _ =>
      let words := args.map fun | .value v => v | _ => 1
      (Signature.find call (words ++ [0])).all fun c =>
        (c.fdPromises (y.since i y.fds) words (args.map (·.contents)) fun _ => false).all (· result)
    | _ => true
  let forced := forced.filter promised <|> match q with
    | .syscall .unshare [.value v] _ => some (if alone && plain v then 0 else negErrno EPERM)
    | .syscall .close .. => guardThen (switchTo i s.kernel).inExec (negErrno EBADF)
    | .syscall .close_range .. => guardThen (switchTo i s.kernel).inExec 0
    | .syscall .seccomp [_, .value v, _, _] _ =>
      let x := switchTo i s.kernel
      let apart := x.tasks.reverse.find? (!·.filterAdders.isPrefixOf (x.task i).filterAdders)
      (apart.filter fun _ => v.toNat &&& SECCOMP_FILTER_FLAG_TSYNC != 0).map fun t =>
        if v.toNat &&& SECCOMP_FILTER_FLAG_TSYNC_ESRCH != 0 then negErrno ESRCH else t.tid
    | .syscall .clone [_, _, _] _ => some (negErrno EPERM)
    | .syscall .clone (.value v :: _) _ =>
      guardThen (has v CLONE_VM && s.full setup) (negErrno EAGAIN)
    | _ => none
  let rooms := (s.threads.get i).pinned.filter (·.buffer.kind == .write)
  let old _ := rooms.map (·.loc.map (s.mem.view (.processor i)).get)
  let some call ← Outside.submit line (procSelfMaps image s.kernel q) (forced := forced)
    (old := old) | unknown q.call
  return call

def livePending (x : State) : List SigInfo := x.pending.filterMap x.checked

/-- A signal for the current process. A timer adds the count of the signal that is pending. -/
def signalOf (x : State) (info : List Byte) : SigInfo :=
  let target := u64At info 120
  let g : SigInfo := ⟨if target == 0 then x.pid else target,
    target == 0 || !x.isRoot, (u64At info 0).field 0 32, (u64At info 8).slice 0 32,
    .ofBytes 256 (info.drop 16), none⟩
  let same := fun old => (timerOf g).isSome && timerOf old == timerOf g
  match (livePending x).find? same with
  | none => g
  | some old =>
    let count := min (g.fields.field 32 32 + old.fields.field 32 32 + 1) (2 ^ 31 - 1)
    { g with fields := g.fields.splice 32 (Bits.ofNat 32 count) }

/-- SIGCHLD from Linux, which has a positive code, names the thread that made the child or, once
that has ended, the oldest. `made` lists children with that thread, the newest first. -/
def toMaker (made : List (U64 × U64)) (x : State) (g : SigInfo) : SigInfo :=
  let maker := (made.lookup ((g.fields.slice 0 32).zext 64)).filter x.hasTid
    <|> x.tasks.getLast?.map (·.tid)
  if g.signo == SIGCHLD && g.code.any (Bits.slt 0#32) then { g with target := maker.getD g.target }
  else g

/-- The world finds or leaves bytes in files, or resizes them. -/
def access (x : Reached setup Start) (data : ByteArray) (finds : Bool) : Reached setup Start :=
  (unbundle data).foldl (init := x) fun x part =>
    let (file, number) := (.ofNat 64 (unpackWord part 0), unpackWord part 8)
    let bytes := (List.range' number part.size).zip ((bytesOf part).drop 16)
    let a := if finds then .fileAccess file bytes [] else .fileAccess file [] bytes
    x.applyAction (if bytes.isEmpty then .truncate file number else a) false

/-- Tells the host of stores to shared mappings, a new mapping or thread, a child of `vfork` and the
action for SIGCHLD. A mapping joins `sealed` if it can never be writable. Numbers of frames double
at each `fork`, so the host gets them modulo a prime. -/
def writeBack (x : Reached setup Start) : IO (Reached setup Start) := do
  let base := x.state.kernel
  let mut found := .empty
  for v in if base.writesFiles then base.pageCache else [] do
    for frame in [v.frame:v.frame + v.pages.count], source in [v.offset:2 ^ 52] do
      let page := x.state.ram.page frame
      let renewed ← Outside.mayBeDirty (frame % (2 ^ 61 - 1)).toUInt64 page
      if renewed && base.pageCacheFrame v.file source == frame then
        unless page.isEmpty do found := found ++ (← Outside.writeBack v.file source page)
  let line := lineOf lines x.state
  match x.state.lastEvent.filter needsHost with
  | some (.notice i (.mapped place)) =>
    let number := place.map (·.1)
    if ← Outside.mapped (← line i) number then sealed.modify (number.toList ++ ·)
  | some (.notice i (.growing number a size gained)) =>
    for v in base.files.find? (·.number == number) do
      let offset := v.filePage ((a + size).toNat / pageBytes) * pageBytes
      Outside.growing (← line i) number (packWords [offset, gained.toNat])
  | some (.notice i (.sigaction _ action)) => Outside.setSigchldAction (← line i) action
  | some (.notice i (.started j _)) => Outside.copyName (← line i) (← line j)
  | some (.notice _ (.forked _ (some j) _)) => Outside.attachVforkChild (← line j)
  | _ => pure ()
  return access x found (finds := true)

/-- Passes on changes to files, and signals except those that would stop the process. Number zero
says that a timer has changed. -/
partial def listen (x : Reached setup Start) : IO (Reached setup Start) := do
  let changes ← Outside.changes
  unless changes.isEmpty do return ← listen (access x changes (finds := false))
  let data := bytesOf (← Outside.newSignals)
  let made ← makers.get
  return (List.range (data.length / 128)).foldl (init := x) fun x k =>
    let (all, info) := (x.state.kernel, data.drop (128 * k))
    (all.focus all.spaces (·.pid == u64At info 120) <|> rootOf all).elim x fun y =>
    let g := toMaker made y (signalOf y info)
    if g.signo == 0 then x.applyAction (.setTimer y.pid (g.fields.slice 0 32) .stale) false
    else if y.disposition g.signo == .stop then x
    else
      let count := g.fields.slice 32 32
      let act := (timerOf g).elim (.signal y.pid g) (.expire y.pid · (.repeats count) g)
      x.applyAction act (fatalSignalPending (postExternal g false y))

/-- A child of `vfork` ends as in the model, though SIGKILL may reach its stand-in first. -/
def asEnded (x : State) (q : Request) (a : SyscallReply) : SyscallReply := Id.run do
  let some (.found id (some (.killed ..))) := (WaitCall.ofRequest q).bind (·.outcome false a) | a
  let shown : ExitStatus → Option (Bits 32 × Nat × Nat)
    | .exited code => some (CLD_EXITED, code.toNat, 256 * code.toNat)
    | .killed signo => some (CLD_KILLED, signo, signo)
    | .replaced _ => none
  let child := x.family.children.find? (·.pid == id)
  let some (code, value, word) := child.bind (·.status) >>= shown | a
  let int := fun n => (Bits.ofNat 32 n).toBytes
  let info := fun (old : List Byte) => old.take 8 ++ code.toBytes ++ old.extract 12 24 ++ int value
  { a with outputs := a.outputs.modifyHead (if q.call == .wait4 then fun _ => int word else info) }

/-- Hands over the acts that it may `hear`, and the replies that come within the time allowed for
each. A timed wait ends if its thread has been woken. A poll that finds nothing notices a signal.
The oldest request comes first, since a later one may close, replace or copy the descriptor that it
gave, but `close_range` comes last. After `execve` the other threads are told to end at once, and
need no reply. -/
def handOut (x : Reached setup Start) (micros : UInt32)
    (hear : Reached setup Start → IO (Reached setup Start)) :
    List Waiting → IO (Reached setup Start × List Waiting)
  | [] => return (← hear x, [])
  | w :: rest => do
    let cut := w.request.cut
    let polls := [.ppoll, .pselect6].contains w.request.call
    let timed := w.request matches .timeout ..
    let over := timed && x.state.runnable setup w.thread
    if w.call.forced.isNone && w.call.canBeCut && (cut || over) then
      Outside.interrupt w.call.line
    let live ← w.call.wait micros
    let x ← hear x
    let notice := fun (a : SyscallReply) =>
      if polls && cut && a.result == 0 then
        ⟨negErrno ERESTARTNOHAND, a.outputs.map fun _ => [], none⟩
      else asEnded x.state.kernel w.request a
    let some reply := live.map notice
      | let (x, still) ← handOut x micros hear rest
        return (x, w :: still)
    if timed && isErrno reply.result && x.state.runnable setup w.thread then
      return ← handOut (x.release w.thread) 0 hear rest
    -- The host does not have the pages of the guest, and may refuse before it seeks a descriptor.
    let errors := if w.request.call == .msync then [ENOMEM, EINVAL]
      else [EBADF].filter fun _ => isErrno reply.result
    let replies := reply :: errors.map fun e => ⟨negErrno e, reply.outputs.map fun _ => [], none⟩
    let give := fun (x : Reached setup Start) => do
      if let some y := replies.findSome? (x.receive w.thread w.request) then return y
      if (switchTo w.thread x.state.kernel).inExec then return x
      die "the host gave a reply that the kernel specification does not allow"
    if w.request.call == .close_range then
      let (x, still) ← handOut x 0 hear rest
      return (← give x, still)
    let begins := fun t =>
      w.request matches .execve .. && t matches .inKernel _ (.ask (.getModify _) _)
    handOut ((← give x).release w.thread begins) 0 hear rest

/-- Every thread is in a queue, and no handler but those of the thread library could wake it. -/
def unwakeable (x : State) : Bool :=
  x.tasks.all (x.queued ·.thread)
    && ((List.range' 1 64).removeAll [32, 33]).all (x.disposition · != .handle)

def rootPending (x : State) : List SigInfo := (rootOf x).elim [] livePending

/-- Gives the state `last` before the step that ends the first process, once its children of
`vfork` have gone too, or ends in a copy of the runner. `exposed` says that a timer or a relative
may send a signal. A `parent` goes straight on to the birth of its child, whose stand-in would
miss what the parent heard of shared memory. -/
partial def loop (x : Reached setup Start) (waiting : List Waiting) (exposed : Bool) (seed : UInt64)
    (last : Option (Reached setup Start × Nat)) (parent : Option Nat := none) :
    IO (Reached setup Start × Nat × Bool) := do
  let timing := fun i => waiting.any fun w => w.thread == i && w.request matches .timeout ..
  let ready := x.state.threads.numbers.filter fun i => !timing i && x.state.runnable setup i
  let some i := parent <|> ready[uniform (ready.length - 1) seed]?
    | if x.state.deadlocked setup && !exposed && unwakeable x.state.kernel then
        die "every thread is waiting for another"
      let sleeps w := timing w.thread || [.nanosleep, .clock_nanosleep].contains w.request.call
      if last.isSome && !waiting.any sleeps then
        die "a child of vfork waits after the program of its parent has ended"
      if waiting.isEmpty then IO.sleep 1
      let (x, waiting) ← handOut x 200 (listen makers) waiting
      loop x waiting exposed seed last
  let length := uniform (if setup.fast then 20000 else 200) (seed + 1)
  let deadline := x.time + if parent.isSome then 2 ^ 20 else 1 + length
  let shares := exposed && x.state.kernel.writesFiles
  if shares then Outside.sharedMemoryTurn true
  let x ← if shares && parent.isNone then listen makers x else pure x
  -- Computed now, so that the turn can overwrite the state.
  let pending ← IO.lazyPure fun _ => rootPending x.state.kernel
  let x := x.forget.runSlice i (splitmix64 seed) deadline (overrule (← sealed.get))
  let sent := x.state.sent i
  let x ← writeBack sealed lines x
  if shares then Outside.sharedMemoryTurn false
  let now := x.state.threads.get i
  if let some o := x.state.stop setup i then
    die s!"the model does not cover {explain (x.last.get i) o}{place now (x.last.get i)}"
  let seen := x.state.seen setup.kernel i
  let leaves := (x.state.ending setup i).isSome && !setup.lingers seen i now seed
  if ← Outside.forkRunner (← if leaves then lineOf lines x.state i else Outside.newChild) then
    return (x, i, true)
  let last := if leaves && seen.isRoot then some (x, i) else last
  let counts t := isForking now && t matches .inKernel _ (.ask (.getModify _) _)
  let x := x.release i fun t => isForking t || counts t || (leaves && !t.isAbsent)
  if let (some _, some (y, j)) := (x.state.status, last) then return (y, j, false)
  for g in pending do
    if (timerOf g).isSome && (rootPending x.state.kernel).all (timerOf · != timerOf g) then
      Outside.timerSignalTaken (g.fields.field 0 32).toUInt32 (g.fields.field 32 32).toUInt32
  let (mine, others) := waiting.partition (·.thread == i)
  let asked ← sent.toList.mapM fun q =>
    let earlier := mine.find? (·.request.call == q.call)
    let call := send launch lines image setup x.state i q (setup.fail q x.time seed)
    return Waiting.mk i q (← earlier.elim call (pure ·.call))
  if let some w := asked.find? (·.request.call == .clone) then
    let reply ← w.call.wait 0
    let (x, others) ← handOut x 0 pure others
    for a in reply.filter (!isErrno ·.result) do makers.modify ((a.result, (seen.task i).tid) :: ·)
    let some x := reply.bind (x.receive i w.request) | die "a bad reply to clone"
    return ← loop x others true (nextSeed seed) last (guardThen (reply.any (!isErrno ·.result)) i)
  -- Listening uses the last line, so a reply that waits there is taken first.
  let (first, later) := asked.partition (·.call.line + 1 == (← Outside.newChild))
  let (x, still) ← handOut x 0 (listen makers) (first ++ others ++ later)
  let sets := asked.any ([.alarm, .setitimer, .timer_settime].contains ·.request.call)
  loop x still (exposed || sets) (nextSeed seed) last

/-- Runs a process, then what comes of it. -/
partial def runProcess (options : Options) {boot : Boot} {file : File}
    (x : Reached setup (Origin setup boot file launch)) (image : List PageRange)
    (counts exposed : Bool) : IO Unit := do
  let held := x.state.kernel.files.map (·.number)
  Outside.keepMappings (packWords held)
  sealed.modify (·.filter held.contains)
  let seed := splitmix64 (options.seed + x.time).toUInt64
  let lines ← IO.mkRef ((Array.replicate setup.maxThreads none).set! 0 (some 0))
  let (x, i, copied) ← loop launch sealed makers lines image x [] exposed seed none
  let counts := counts && !copied
  if isForking (x.state.threads.get i) then
    let some y := x.child i | die "a child got the number of a thread"
    return ← runProcess options y image false true
  let finish := fun code (signal : Nat) => do
    if counts then say s!"{x.time} steps"
    Outside.finish code signal.toUInt8
  match ends : x.state.ending setup i with
  | some (.replaced g) =>
    Outside.exec (← if copied then pure 0 else lineOf lines x.state i) g.descriptors
    let some y := x.nextProgram i ends (.ofNat _ (randomNat (seed + 9) 2))
      | die "the program given to execve cannot be loaded; see x86-user/docs/COVERAGE.md"
    let image := imageOf y.state.kernel (fileOfArray ⟨g.file⟩) (fileOfArray ⟨g.interpreter⟩)
    runProcess options y image counts true
  | some (.exited code) => finish (.ofBitVec code) 0
  | some (.killed signal) => finish 0 signal
  | none => finish 0 SIGKILL

/-- Lets a caller of `runCommand` change how a run makes its choices. -/
abbrev Adjust := Setup State → Setup State

/-- A call without arguments, before the program starts. -/
def query (what : Sysno) : IO U64 := do
  let some call ← Outside.submit 0 (.syscall what [] false) [.lockless what .wide []]
    | unknown what
  let some reply ← call.wait 5000000 | die "the host does not answer"
  return reply.result

def auxiliary (leaves : Leaves) : IO Auxv := do
  let ids ← [.getuid, .geteuid, .getgid, .getegid].mapM query
  let bases := if (cpuOf leaves).has .fsgsbase then 2 else 0
  let whole := XsaveFormat.standard.extent (cpuOf leaves) (hostOf (cpuOf leaves)).xcr0.toBits
  let area := if hasTiles (cpuOf leaves) then whole else 512
  return [(AT_MINSIGSTKSZ, .ofNat 64 (area + 528)), (AT_HWCAP, (leaves 1 0).edx.zext 64),
    (AT_CLKTCK, 100), (AT_FLAGS, 0)] ++ [AT_UID, AT_EUID, AT_GID, AT_EGID].zip ids ++
    [(AT_SECURE, 0), (AT_HWCAP2, bases), (AT_RSEQ_FEATURE_SIZE, 33), (AT_RSEQ_ALIGN, 64)]

/-- The arguments or the environment of the runner, which need not be UTF-8. -/
def ownStrings (name : String) : IO (List (List Byte)) := do
  let data ← (← IO.FS.Handle.mk s!"/proc/self/{name}" .read).readBinToEnd
  return unpackStrings (bytesOf data)

def startHost (options : Options) : IO Unit := do
  let path := options.command.head!
  unless ← System.FilePath.pathExists path do die s!"{path} does not exist (PATH is not searched)"
  if let .ok box ← (IO.FS.realPath options.box).toBaseIO then
    unless ← box.isDir do die s!"the box {box} is not a folder"
    if box.components.isPrefixOf (← IO.appDir).components then
      die s!"the box {box} contains x86-run; choose another folder"
  let program ← IO.FS.realPath path
  Outside.start options.box program.toString options.stack.toUInt64 options.net
    options.threads.toUInt64 options.cpus.toUInt64

/-- Fails the calls that ask for optional parts of Linux, to map huge pages, or name a range
of over 16 GiB. -/
def refusedCalls : SeccompFilter := fun number args =>
  let calls := [(29, "shmget"), (30, "shmat"), (31, "shmctl"), (67, "shmdt"),
    (64, "semget"), (68, "msgget"), (206, "io_setup"), (240, "mq_open"),
    (248, "add_key"), (249, "request_key"), (250, "keyctl"),
    (298, "perf_event_open"), (300, "fanotify_init"),
    (321, "bpf"), (323, "userfaultfd"), (330, "pkey_alloc"),
    (425, "io_uring_setup"), (447, "memfd_secret")]
  let ranged := [Sysno.mmap, .mprotect, .madvise, .mlock, .mlock2, .munlock, .mseal,
    .msync, .mincore, .mbind, .set_mempolicy_home_node]
  let vast := Sysno.among ranged number && maxMappingPages * pageBytes < argNat args 1
  let huge := number == Sysno.mmap.number && has (args.getD 3 0) MAP_HUGETLB
  if vast || huge then some (.errno ENOMEM)
  else if number == Sysno.seccomp.number && SECCOMP_GET_NOTIF_SIZES < argNat args 0 % 2 ^ 32 then
    some (.errno EINVAL)
  else (calls.lookup number).map fun _ => .errno ENOSYS

def begin (adjust : Adjust) (options : Options) : IO Unit := do
  startHost options
  let program := options.command.head!
  let given ← ownStrings "cmdline"
  let command := given.drop (given.length - options.command.length)
  let .ok (file, linker, args) ← (resolveExecutable 0 command.head! command).run
    | die s!"{program} or its interpreter is not a file that can be read and run \
      (the runner drops the rights of root)"
  let .ok kept ← (Outside.descriptors 0).run | die "no descriptor is free"
  let descriptors := numbersIn (bytesOf kept)
  Outside.exec 0 descriptors
  let cpu ← processor options.amx
  let launch : Launch :=
    { path := command.head!, args, env := ← ownStrings "environ"
      stackLimit := .ofNat 64 options.stack, auxv := ← auxiliary cpu
      blocked := (← Outside.inherited false).toBitVec
      ignored := (← Outside.inherited true).toBitVec
      seccomp := refusedCalls, interpreter := fileOf linker
      fixedLayout := ← Outside.fixedLayout 0, descriptors, lowestFds := true, fdLimit := none
      refusals := Outside.refusals, keepsIds := true }
  unless launch.valid do die "the stack limit is too small"
  let .isTrue ok := decEq (supported (cpuOf cpu)) true
    | die "the model does not cover this processor (only Haswell, Gracemont, Zen and later); \
      a virtual machine must pass the host's processor through"
  let host := hostOf (cpuOf cpu)
  let profile := (cpuOf cpu).profile (if options.chip then (cpuOf cpu).evidence else .manual)
  let setup := adjust <|
    let plain := host.systemRegs 0
    let tiled := { plain with xfd := host.xfdValue true }
    { host, valid := hostOf_valid ok, system x := cond (x.getD false) tiled plain
      userMode | none | some false | some true => host.threadMode 0 _
      kernel := quickKernel options.allocator .alone, ownSignals, inUse := State.pidKnown
      maxThreads := options.threads
      wish d := (profile d).pick (d matches .free _)
      pick := pick ((launch.auxv.lookup AT_UID).getD 0) }
  let random := randomNat (splitmix64 options.seed.toUInt64) 2
  let extras : LoaderChoices := ⟨.ofNat _ random, ← query .getpid⟩
  let boot := Host.boot ⟨setup.host, Settings.usual (options.cpus - 1),
    vdsoOf (fileOf (← Outside.vdso))⟩
  match loaded : Linux.load boot (fileOf file) launch extras with
  | none => die s!"{program} or its dynamic linker cannot be loaded; see x86-user/docs/COVERAGE.md"
  | some l =>
    Outside.releaseDescriptors
    runProcess launch (← IO.mkRef []) (← IO.mkRef []) (setup := setup) options
      (.loaded loaded) (imageOf l.kernel (fileOf file) launch.interpreter) options.count false

/-- Runs the command of the options, or shows `usage` if there is none. -/
def runCommand (usage : String) (options : Option Options) (adjust : Adjust := id) :
    IO Unit := do
  if options.any (·.command == ["--help"]) then
    IO.println usage *> (← IO.getStdout).flush *> Outside.finish 0 0
  let some options := options.filter (·.command.head?.any (!·.startsWith "--")) | die usage
  try begin adjust options catch e => die (toString e)

end X86.User.Runner
