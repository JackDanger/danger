-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal
public import X86User.Linux.Mm.Touch

/-! `mmap`, `munmap`, `shmat`, `shmdt` and `brk`. Mapping a file reads it. -/

@[expose] public section
namespace X86.User.Linux

/-- The result is the number of bytes read. Nothing is pinned, since no thread can rely on the pages
before the call returns. -/
def readChunk (file offset a : U64) (size : Nat) : M U64 := do
  match ← askWorld (.readMapping file offset size) (·.length ≤ᵇ size) (·.dying) with
  | some bytes => do
    store a bytes
    pure (Bits.ofNat 64 bytes.length)
  | none => do
    notify (.mapped none)
    fail EINTR

/-- Ask for what is left until nothing is, or nothing comes. The result is the address after the
last byte read. -/
def readFile (file offset a : U64) (size : Nat) : (chunks : Nat) → M U64
  | .zero => pure a
  | .succ chunks => do
    let count ← readChunk file offset a size
    match count == 0#64 || count.toNat == size with
    | true => pure (a + count)
    | false => readFile file (offset + count) (a + count) (size - count.toNat) chunks

/-- Record the frames of pages that were just filled. Their rights will change. -/
def markFileBacked (p : PageRange) (x : MmState) : MmState :=
  setRightsExact p (fun _ => false)
    { x with immovable := ⟨x.frame p.first, p.count⟩ :: x.immovable }

/-- The pages still have the frames that were filled. -/
def MmState.stillFilled (x : MmState) (v : FileMap) : Bool :=
  (List.range v.pages.count).all fun k =>
    (x.pages.get (v.pages.first + k)).any (·.frame == v.frame + k)

def addFileMap (v : FileMap) (x : MmState) : MmState :=
  let cached := fun page => if v.shared then x.pageCacheFrame v.file (v.filePage page) else none
  let reuse := fun page (m : UserPage) => { m with frame := (cached page).getD m.frame }
  let adds := v.shared && v.pages.toList.any fun page => (cached page).isNone
  let known := updateTotals v.pages x
    { x with
      files := v :: x.files, nextMapping := v.number + 1
      pageCache := if adds then v :: x.pageCache else x.pageCache
      lastMapping := v.pages.set (fun _ => v.number) x.lastMapping
      shared := v.frames.set (v.shared || x.shared.get ·) x.shared }
  updatePages v.pages (fun page => Option.map (reuse page)) known

/-- Past the end of the file, the rest of its page is zeroed and later pages fault. -/
def populateFromFile (a size prot file offset : U64) (shared zeros segment : Bool) : M Unit := do
  let p := PageRange.of a size
  let bytes := p.count * pageBytes
  let frame := (← getModifyMm (markFileBacked p)).frame p.first
  let stop ← if zeros then pure (a + Bits.ofNat 64 bytes) else readFile file offset a bytes bytes
  let made : MmState → FileMap := fun x =>
    { number := x.nextMapping, file := file, pages := p, offset := pageOf offset
      frame := frame, shared := shared, segment := segment, neverWritable := !has prot PROT_WRITE }
  let past := PageRange.span (pagesFor stop.toNat) p.stop
  let opened :=
    fun x => setPageState past [.normal] .pastEnd (setProt p prot (addFileMap (made x) x))
  store stop ((List.range (past.first * pageBytes - stop.toNat)).map fun _ => 0#8)
  request (.flushCode State.cannotRun)
  let x ← getModifyState fun y =>
    if y.stillFilled (made y.mm) then invalidatePrivateMaps (onMm opened y) else y
  demand (x.stillFilled (made x.mm)
    && (!has prot PROT_EXEC || !p.toList.any (opened x.mm).mayStillRun))
  notify (.mapped (some (x.nextMapping, a)))

/-- The address, the lock or the rights are not allowed. -/
def mapDenied : List Errno := [EPERM, EACCES]

/-- New pages that may be locked may also pass the limit on locked memory. -/
def MmState.mapErrors (x : MmState) (cause : SyscallArgs) : List Errno :=
  if x.mapsLocked cause then EAGAIN :: mapDenied else mapDenied

/-- No file is named, and the pages are of ordinary size. -/
def isZeros (flags : U64) : Bool :=
  hasFlags flags MAP_ANONYMOUS (~~~(MAP_ANONYMOUS ||| MAP_HUGETLB))

/-- The error for flags with which no mapping is made. -/
def badMapFlags (flags : U64) : Option Errno :=
  let type := flags &&& MAP_TYPE
  let third := if isZeros flags then MAP_DROPPABLE else MAP_SHARED_VALIDATE
  if ![MAP_SHARED, MAP_PRIVATE, third].contains type then some EINVAL
  else if type == MAP_SHARED_VALIDATE && has flags (~~~(LEGACY_MAP_MASK ||| MAP_SYNC)) then
    some EOPNOTSUPP
  else none

def errorAmong {α : Type} (allowed : Errno → Bool) : OrError α → Bool
  | .error number => allowed number
  | .ok _ => true

def lockIfAsked (flags a size : U64) : M Unit :=
  when (has flags MAP_LOCKED) (modifyMm (setLocked (.of a size) true))

def setBrk (to : Nat) (x : MmState) : MmState :=
  { unmap (.between to x.brk) (mapFresh (.between x.brk to) readWrite x) with brk := to }

variable (A : Allocator) (cause : SyscallArgs)

/-- The pages are in doubt before they are promised: an access may have begun while they were
free. -/
def mapWithin (room : Option PageRange) (hint : PageRange) (prot : U64) (usual : MmState → Errno) :
    M U64 := do
  let give := fun p x => setPageState p [.normal] .inTransition (mapFresh p prot x)
  match ← allocateIn A cause nowhere hint room give with
  | .granted _ p => do
    modifyMm (setPageState p [.inTransition] .normal)
    pure p.address
  | .refused x error =>
    let free := room.isSome || x.allPages hint Option.isNone
    failRefused (usual x) (ENOMEM :: if free then x.mapErrors cause else mapDenied) error

/-- A refusal leaves what was there, unless it may come `late`, as for `shmat` and `mremap`. The old
pages may show until their files are let go. -/
def mapFixed (p : PageRange) (prot : U64) (late : Bool) : M U64 := do
  let old ← getModifyMm (restrictProt p PROT_NONE)
  let held := if old.files.any (old.endsIn p) then p else nowhere
  let closed := fun x => restrictProt held PROT_NONE (mapFresh p prot x)
  match ← allocateAt A (fun _ => .map cause nowhere p p none) closed with
  | .granted _ _ => do
    modifyMm (restoreProt held (mapFresh held prot old))
    pure p.address
  | .refused x error => do
    modifyMm (restoreProt p old)
    when (late && !x.sealedIn p) (unmapPrefix p)
    failRefused (x.changeError p) (ENOMEM :: x.mapErrors cause) error

/-- Faults wait for the call, so zeros replace data in one step. A refusal may come before Linux
locks the space. -/
def replaceData (p : PageRange) (prot : U64) : M U64 := do
  modifyOrFail A cause nowhere mapDenied fun x => x
  drain
  grantOrFail A (.map cause nowhere p p none) ENOMEM ((← getMm).mapErrors cause) (mapFresh p prot)
  pure p.address

/-- An address that is not fixed is only a hint, and zero is none. Under `MAP_32BIT` the place is in
the second GiB or, with a hint, below 2 GiB. Flags are tested after the place. -/
def mapAnonymous (flags a size prot : U64) : M U64 := do
  let x ← get
  let p := PageRange.of a size
  let low : PageRange := if p.first == 0 then ⟨gibPages, gibPages⟩ else .span 1 (2 * gibPages)
  let room := if has flags MAP_32BIT then low else x.roomFor p
  let taken := fun (y : MmState) => if p.toList.all y.surelyUnmapped then ENOMEM else EEXIST
  let fixed := has flags (MAP_FIXED ||| MAP_FIXED_NOREPLACE)
  let noPlace := if has flags MAP_FIXED_NOREPLACE then [ENOMEM, EEXIST] else [ENOMEM]
  when (size == 0#64) (failAmong EINVAL mapDenied)
  when (if fixed then x.spacePages ≤ᵇ p.stop else !x.isHigh p && tooLarge size)
    (failAmong ENOMEM mapDenied)
  when (fixed && misaligned a) (failAmong EINVAL (ENOMEM :: mapDenied))
  forM (failAmong · (noPlace ++ x.mapErrors cause)) (badMapFlags flags).toList
  if has flags MAP_FIXED_NOREPLACE then
    demand (x.isPageRange a size)
    mapWithin A cause none p prot taken
  else if has flags MAP_FIXED then
    demand (x.isPageRange a size)
    spareVdso p
    if isPrivateZeros flags && (← getMm).staysData p prot then replaceData A cause p prot
    else mapFixed A cause p prot (cause.call != .mmap)
  else mapWithin A cause (some room) p prot fun _ => ENOMEM

/-- If placing fails, the call may fail as `other` does instead. -/
def mapNamed (a size prot flags file offset : U64) (segment : Bool) (other : M Unit) : M U64 := do
  let start ← onFail (mapAnonymous A cause flags a size readWrite) fun _ => do
    notify (.mapped none)
    mayFail other
  lockIfAsked flags start size
  populateFromFile start size prot file offset (has flags MAP_SHARED) (has flags MAP_ANONYMOUS)
    segment
  pure start

/-- A fixed mapping may fail once the old pages are split off or, if `late`, gone. -/
def mayUnmapOld (flags a size : U64) (late : Bool) : M Unit :=
  when (has flags MAP_FIXED && !has flags MAP_FIXED_NOREPLACE) do
    let p := PageRange.of a size
    let x ← getModifyState (onMm (splitStack p))
    when late do when (← chance .failsLate) do
      demand (a != 0#64 || size == 0#64)
      when (x.isPageRange a size) do
        spareVdso p
        void (allocateAt A (fun _ => .unmap cause p) (unmap p))

/-- The world names the file. It must refuse huge pages, and need not reply in a dying process.
`MAP_ANONYMOUS` ignores the descriptor and offset. -/
def mapFile (a size prot flags fd offset : U64) : M U64 := do
  let zeros := isZeros flags
  let q := Request.openMapping size prot flags (flagIf (!zeros) (Param.int.truncate fd))
    (flagIf (!zeros) offset)
  let allowed := fun error => if !zeros then validErrno error
    else ([ENOMEM, ENFILE, ENOSPC, EINVAL, EEXIST, EAGAIN] ++ mapDenied).contains error
  let reply := (← askWorld q (errorAmong allowed ·.1) (·.dying)).getD (.error EINTR, true)
  let place := do
    let file ← orFail reply.1
    demand (!has flags MAP_HUGETLB)
    mapNamed A cause a size prot flags file (flagIf (!zeros) offset) (segment := false)
      (if zeros then failAmong ENFILE [ENOSPC] else failAny)
  onFail place fun _ =>
    when (badMapFlags flags).isNone (mayUnmapOld A cause flags a size reply.2)

/-- Moving, discarding or guarding the pages is undefined. -/
def mapDroppable (flags a size prot : U64) : M U64 := do
  let start ← mapAnonymous A cause flags a size prot
  let p := PageRange.of start size
  modifyMm fun x => markImmovable p (setPageState p [.normal] .droppable x)
  pure start

/-- Zeros, a private copy of a file, or a shared file. Shared zeros are a new file. With
`MAP_HUGETLB` Linux rounds the size up, so a fixed range must be a multiple of 2 MiB and not ask for
pages of 2^30 bytes (bits 26 to 31). -/
def mmap (a size prot flags fd offset : U64) : M U64 := do
  let type := flags &&& MAP_TYPE
  failIf (misaligned offset) EINVAL
  demand (isProtection prot && !(has flags (MAP_FIXED ||| MAP_FIXED_NOREPLACE) && isErrno a)
    && (has flags MAP_HUGETLB
      || !has flags (MAP_GROWSDOWN ||| flagIf (type == MAP_DROPPABLE) MAP_LOCKED)))
  if !isZeros flags || type == MAP_SHARED then
    demand (!has flags MAP_HUGETLB || !has flags MAP_FIXED
      || (size.field 0 21 == 0 && flags.field 26 6 != 30))
    mapFile A cause a size prot flags fd offset
  else if type == MAP_DROPPABLE then mapDroppable A cause flags a size prot
  else
    let start ← mapAnonymous A cause flags a size prot
    lockIfAsked flags start size
    when (has flags MAP_LOCKED || (has flags MAP_POPULATE && !has flags MAP_NONBLOCK))
      (faultIn A (.of start size))
    pure start

/-- Page zero is not mapped, so it is skipped. With nothing to remove it is not refused. A page that
`pages` does not show may be sealed. -/
def munmap (a size : U64) : M Unit := do
  let skipped := flagIf (a == 0#64) (Bits.ofNat 64 pageBytes)
  failIf (size == 0#64 || (← get).spacePages ≤ᵇ (PageRange.of a size).stop) EINVAL
  when (skipped.ult size) (onPages (a + skipped) (size - skipped) fun p => do
    spareVdso p
    let x ← getMm
    let unseen := p.toList.any fun page => (x.pages.get page).isNone && !x.surelyUnmapped page
    when (!p.toList.all x.surelyUnmapped) (grantOrFail A (.unmap cause p) (x.changeError p)
      (if unseen then [ENOMEM, EPERM] else [ENOMEM]) (unmap p)))

def askSegment (id flags : U64) : M (Option (OrError (U64 × U64))) :=
  failOrSend (.openSegment id flags) isFailure
    (askWorld (.openSegment id flags) validError (·.dying))

/-- Other flags are ignored. -/
def shmat (i : Nat) (id a flags : U64) : M U64 := do
  let start := inBytes (pageOf a)
  let fixed := if has flags SHM_REMAP then MAP_FIXED else flagIf (a != 0#64) MAP_FIXED_NOREPLACE
  failIf ((a != start && !has flags SHM_RND) || (start == 0#64 && has flags SHM_REMAP)) EINVAL
  let reply ← askSegment id flags
  let found ← orFail (reply.getD (.error EINTR))
  let prot := PROT_READ ||| flagIf (!has flags SHM_RDONLY) PROT_WRITE
    ||| flagIf (has flags SHM_EXEC) PROT_EXEC
  when (has flags SHM_REMAP) (inDoubt i fun _ => .of start found.2)
  populating found.2
    (mapNamed A cause start found.2 prot (MAP_SHARED ||| fixed) found.1 0#64 (segment := true)
      failAny)

/-- All of the segment is still mapped, and `mremap` has added no mapping of its file. -/
def MmState.wholeSegment (x : MmState) (v : FileMap) : Bool :=
  v.segment && v.pages.toList.all (x.stillMaps v)
    && x.files.all fun w => w.file != v.file || w.segment

/-- The segment must be whole. Linux goes piece by piece up to the size that it has now, and
stops at a failure without reporting it. -/
def shmdt (i : Nat) (a : U64) : M Unit := do
  let x ← getMm
  failIf (x.files.all fun v => v.pages.address - a != inBytes v.offset) EINVAL
  let v ← orUnmodelled (x.files.find? fun v => v.pages.address == a && x.wholeSegment v)
  inDoubt i fun _ => v.pages
  match ← allocateAt A (fun _ => .unmap cause v.pages) (unmap v.pages) with
  | .granted y _ => demand (y.wholeSegment v)
  | .refused _ _ => unmapPrefix v.pages

/-- The result is the new end of the heap, or the old one. A heap grows only if a page stays free
above it. -/
def brk (to : U64) : M U64 := do
  let x ← getMm
  let above := pagesFor to.toNat
  let taken := (x.pages.get above).isSome
  let want := fun (y : MmState) =>
    AllocRequest.map cause nowhere (.between to.toNat y.brk) (.between y.brk to.toNat) none
  if to.toNat <ᵇ x.startBrk || to.toNat == x.brk || (pagesFor x.brk <ᵇ above && taken) then
    pure (Bits.ofNat 64 x.brk)
  else
    match ← allocateAt A want (setBrk to.toNat) with
    | .granted _ gained => do
      demandCopiesStay gained
      pure to
    | .refused y _ => pure (Bits.ofNat 64 y.brk)

end X86.User.Linux
