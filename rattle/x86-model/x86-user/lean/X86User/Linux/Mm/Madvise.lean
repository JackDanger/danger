-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Mmap

/-! `madvise`. -/

@[expose] public section
namespace X86.User.Linux

abbrev PageTest := MmState → Nat → Bool

def never : PageTest := fun _ _ => false

/-- Advice goes up through the pages. It stops with EINVAL at one that `may` refuse it, or at the
first that `must`. It skips holes, then fails with ENOMEM. `c` gets the pages reached. -/
def untilRefused (may must : PageTest) (c : PageRange → M Unit) (p : PageRange) : M Unit := do
  let x ← getMm
  let first := p.find (!x.surelyFree ·)
  let passed ← choose (.upTo (if p.toList.any (may x) then p.count else 0))
  let stop := min ((p.drop passed).find (may x)) (p.find (must x))
  when (first <ᵇ stop) do
    demand (PageRange.span first stop).valid
    c (.span first stop)
  failIf (stop != p.stop) EINVAL
  failAtHole x p p

/-- Locked pages refuse it too. -/
def untilLocked (may : PageTest) : PageTest → (PageRange → M Unit) → PageRange → M Unit :=
  untilRefused fun x page => may x page || x.mayBeLocked page

/-- The pages are stack, or each is anonymous or has a file. Holes are sure, and none is getting a
guard. -/
def MmState.discardable (x : MmState) (p : PageRange) : Bool :=
  let stack := x.unsealedStack p
  p.toList.all fun page =>
    match x.pages.get page with
    | none => x.surelyFree page
    | some m => m.state != .guarding
      && (stack || x.anonymousAt page || x.showsFile page || x.asLoaded page)

/-- The page joins the first range if it lies just below it and has the same rights. -/
def MmState.joinRun (x : MmState) (page : Nat) : List PageRange → List PageRange
  | [] => [⟨page, 1⟩]
  | q :: rest =>
    if q.first == page + 1 && x.rightsAt page == x.rightsAt q.first then
      ⟨page, q.count + 1⟩ :: rest
    else ⟨page, 1⟩ :: q :: rest

/-- The pages become a new mapping of the file of `v`. -/
def mapAnew (v : FileMap) (p : PageRange) : M Unit := do
  notify (.mapsAnew v.number p.address (inBytes p.count))
  let x ← getModifyMm fun y =>
    { setForkAdvice p y.forkAdvice.get (mapFresh p readWrite y) with locked := y.locked }
  let prot := x.rightsAt p.first
  demand (p.toList.all fun page =>
    x.stillMaps v page && x.rightsExact.get page && x.rightsAt page == prot)
  populateFromFile p.address (inBytes p.count) prot v.file (inBytes (v.filePage p.first))
    (shared := false) (zeros := false) (segment := false)
  releaseFileMaps x p

def AllocRequest.protects (page : Nat) : AllocRequest → Bool
  | .modify cause p => cause.call == .mprotect && p.contains page
  | _ => false

/-- The page cannot be written, and no `mprotect` has named it. -/
def MmState.alwaysReadOnly (x : MmState) (page : Nat) : Bool :=
  x.mustFault .write (inBytes page) && !x.allocHistory.any (·.1.protects page)

/-- Pages go out of use, but for those that follow a file. Anonymous ones get zeros, and loaded ones
that may have been written are lost. -/
def startDiscard (p : PageRange) (x : MmState) : MmState :=
  let files := x.files.filter fun v => v.tracksFile && x.stillMapsIn p v
  let state := fun page (m : UserPage) =>
    if files.any (x.stillMaps · page) || ![PageState.normal, .lazyFree].contains m.state then
      m.state
    else if x.asLoaded page then if x.alwaysReadOnly page then m.state else .lost
    else if x.anonymousAt page || x.isStack page then .discarding m.frame
    else .inTransition
  zeroPages p (editPages p (fun page m => { m with state := state page m }) x)

/-- Copies of a file are read again, and pages that follow one may refuse. Linux goes page by page,
so it may discard what another call has put back into use meanwhile. -/
def madviseDontneed (evenLocked : Bool) (p : PageRange) : M Unit := do
  spareVdso p
  let x ← getMm
  let files := x.files.filter (x.stillMapsIn p)
  demand (x.discardable p)
  drain
  let unsure := if ← chance .fails then files.filter (·.tracksFile) else []
  let discard := fun (q : PageRange) => do
    let copies := fun v => (q.toList.filter (x.stillMaps v)).foldr x.joinRun []
    modifyMm (startDiscard q)
    forM (fun v => forM (mapAnew v) (copies v)) (files.filter (!·.tracksFile))
    modifyMm (startDiscard q)
    demand ((← getModifyMm (endDiscard q)).discardable q)
  let special := fun _ page => unsure.any (x.stillMaps · page)
  if evenLocked then untilRefused special never discard p else untilLocked special never discard p

/-- The world makes a hole in the file. The request names the mapping, the offset in the file and
the size. The mapping must stay until the reply. -/
def madviseRemove (i : Nat) (p : PageRange) : M Unit := do
  let x ← getMm
  failIf (x.anonymousAt p.first) EINVAL
  let v ← orUnmodelled (x.files.find? (x.stillMaps · p.first))
  when (!v.shared) (failAmong EACCES [EINVAL])
  let words := [v.number, v.filePage p.first * pageBytes, p.count * pageBytes].map (Bits.ofNat 64)
  void (askWhile i .madvise .zero (fun y => p.toList.all (y.stillMaps v)) (words.map .value))

/-- A freed page of zeros is back in use, since dropping it changes nothing. -/
def unfreeZeroPages (p : PageRange) (used : Nat → Bool) : MmState → MmState :=
  editPages p fun _ m =>
    { m with state := if m.lingers == some m.frame && !used m.frame then .normal else m.state }

/-- Files cannot be freed. Linux goes page by page, so a page used during the call may still be
freed: marking and dropping repeat, and a last marking follows. Pages in swap go at once. -/
def freePages (p : PageRange) : M Unit := do
  modifyMm fun x => { x with hasFreed := true }
  drain
  let free := fun (q : PageRange) => do
    let mark := advising q [.guarding] (setPageState q [.normal] .lazyFree)
    let round := fun _ => do
      mark
      forM dropLazyFree q.toList
    forM round (List.range ((← choose (.upTo q.count)) + 1))
    mark
    scanMm (unfreeZeroPages q)
  untilLocked never (·.showsFile) free p

def madviseGuardRemove (p : PageRange) : M Unit := do
  advising p [.guarding] (setPageState p [.guard] .unguarding)
  advising p [.guarding] (setPageState p [.unguarding] .normal)

/-- Advice that Linux may be built without. -/
def optionalAdvice : List Nat := [MADV_UNMERGEABLE, MADV_HUGEPAGE, MADV_NOHUGEPAGE, MADV_COLLAPSE]

/-- Other advice is unknown to Linux, or is modelled only when it names no bytes. -/
def probeAdvice (kind : Nat) (size : U64) : M Unit := do
  failIf (![MADV_MERGEABLE, MADV_HWPOISON, MADV_SOFT_OFFLINE].contains kind) EINVAL
  demand (size == 0#64)
  failIf (← chance .featureMissing) EINVAL

/-- It may start again half way if pages come back, but not for ever. -/
def madviseGuardInstall (i : Nat) (p : PageRange) : M Unit := do
  advising p [.inTransition, .guarding, .unguarding] fun x => noteChange .madvise nowhere
    (setPageState p [.normal, .lazyFree, .guard, .lost] .guarding (endDiscard p x))
  when (← boundedChance i .madvise .fails) do
    modifyMm (setPageState p [.guarding] .lost)
    notify .guardsRestart
    failInterrupted i ERESTARTNOINTR
  modifyMm fun x => setPageState p [.guarding] .guard (zeroPages p x)

variable (A : Allocator) (cause : SyscallArgs)

/-- Lasting advice may lack room to split a mapping. `others` are not for anonymous pages. -/
def setAdvice (others : List Errno) (give : MmState → MmState) (p : PageRange) : M Unit := do
  let plain := (← getMm).anonymousOrFree p
  grantOrFail A (.modify cause p) EAGAIN (if plain then [] else others) give

/-- A failure has changed the pages before some page. -/
def madviseFork (f : ForkAdvice → ForkAdvice) (p : PageRange) : M Unit := do
  spareVdso p
  let mark := fun count x =>
    setForkAdvice ⟨p.first, count⟩ (fun page => f (x.forkAdvice.get page)) x
  onFail (setAdvice A cause [EPERM, EINVAL] (mark p.count) p) fun _ => do
    modifyMm (mark (← choose (.upTo (p.count - 1))))

def madviseWipeOnFork (p : PageRange) : M Unit := do
  let x ← getMm
  demand (p.toList.all fun k => (x.pages.get k).isNone || x.anonymousAt k)
  madviseFork A cause (fun m => { m with wipeOnFork := true }) p

/-- Advice to page out. Pages that are not anonymous may refuse it. -/
def madviseCold (p : PageRange) : M Unit := do
  when (!(← getMm).anonymousOrFree p) (askAllocator A cause p EINVAL [])

def populate (p : PageRange) : M Unit := do
  demandCopiesStay p
  askAndVisit A cause ENOMEM [EFAULT, EINVAL] p
  faultIn A p

def madvise (i : Nat) (a size advice : U64) : M Unit := do
  let kind := advice.field 0 32
  let on := onPages a size
  let walk := fun must c => on (untilRefused never must c)
  failIf (misaligned a) EINVAL
  when (optionalAdvice.contains kind) (askAllocator A cause nowhere EINVAL [])
  if kind == MADV_POPULATE_READ || kind == MADV_POPULATE_WRITE then on (populate A cause)
  else if kind == MADV_WILLNEED then on (askAndVisit A cause EBADF [])
  else if kind == MADV_COLLAPSE then on (askAndVisit A cause ENOMEM [EAGAIN, EBUSY, EINVAL])
  else if kind == MADV_COLD || kind == MADV_PAGEOUT then
    on (untilLocked never never (madviseCold A cause))
  else if kind == MADV_DONTFORK || kind == MADV_DOFORK then
    walk never (madviseFork A cause fun m => { m with dontFork := kind == MADV_DONTFORK })
  else if kind == MADV_KEEPONFORK then
    walk never (madviseFork A cause fun m => { m with wipeOnFork := false })
  else if kind == MADV_WIPEONFORK then walk (·.showsFile) (madviseWipeOnFork A cause)
  else if lastingAdvice.contains kind then walk never (setAdvice A cause [EINVAL] fun x => x)
  else if kind == MADV_DONTNEED || kind == MADV_DONTNEED_LOCKED then
    on (madviseDontneed (kind == MADV_DONTNEED_LOCKED))
  else if kind == MADV_REMOVE then on fun _ => madviseRemove i (.of a size)
  else if kind == MADV_FREE then on freePages
  else if kind == MADV_GUARD_INSTALL then on (untilLocked never never (madviseGuardInstall i))
  else if kind == MADV_GUARD_REMOVE then walk never madviseGuardRemove
  else probeAdvice kind size

end X86.User.Linux
