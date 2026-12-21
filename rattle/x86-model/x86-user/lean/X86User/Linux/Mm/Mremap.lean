-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Mmap

/-! `mremap`. -/

@[expose] public section
namespace X86.User.Linux

/-- The pages of `p` move to `q`. Pages gained are zero, with the rights and lock of the first. -/
def movePages (p q : PageRange) (x : MmState) : MmState :=
  let moved := fun i =>
    if i <ᵇ p.count then x.pages.get (p.first + i)
    else (x.pages.get p.first).map fun m => { m with frame := x.nextFrame + i, state := .normal }
  let source := fun page => if page <ᵇ q.first + p.count then page - q.first + p.first else p.first
  let left := setRightsExact q (fun page => x.rightsExact.get (source page)) (unmap p x)
  let marked := setForkAdvice q (fun page => x.forkAdvice.get (source page)) left
  { updatePages q (fun page _ => moved (page - q.first)) marked with
    nextFrame := x.nextFrame + q.count
    locked := x.locksWith q fun page => x.locked.get (source page) }

/-- A discard goes on where the page was. -/
def PageState.leftBehind : PageState → PageState
  | .discarding old => .discarding old
  | _ => .inTransition

/-- As `movePages`, but zeros stay behind, unlocked and out of use for now. -/
def moveContents (p q : PageRange) (x : MmState) : MmState :=
  let y := endDiscard q (movePages p q x)
  let left := fun page => (x.pages.get page).map fun m =>
    { m with frame := y.nextFrame + page - p.first, state := m.state.leftBehind }
  setLocked p false
    { updatePages p (fun page _ => left page) y with nextFrame := y.nextFrame + p.count }

/-- All pages show files, whose mappings started in `p` and have nothing left outside it. -/
def MmState.wholeFiles (x : MmState) (p : PageRange) : Bool :=
  let found := x.files.filter (x.stillMapsIn p)
  found.all (fun v => p.contains v.pages.first && x.endsIn p v)
    && p.toList.all fun page => found.any (x.stillMaps · page)

/-- The pages gained are writable until the file has been read into them. -/
def moveFiles (p q : PageRange) (x : MmState) : MmState :=
  let moved := fun (v : FileMap) =>
    { v with pages := ⟨v.pages.first - p.first + q.first, v.pages.count⟩ }
  { setProt (q.drop p.count) readWrite (movePages p q x) with
    files := x.files.map fun v => if x.stillMapsIn p v then moved v else v
    lastMapping := q.set (fun page => x.lastMapping.get (page - q.first + p.first)) x.lastMapping }

def remapErrors : List Errno := [EPERM, EAGAIN, ENOMEM, EACCES, EFAULT, EINVAL]

variable (A : Allocator) (cause : SyscallArgs)

def demandMovable (p : PageRange) (x : MmState) : M Unit := demand (x.movable p)

def resizeAnonymous (room : Option PageRange) (p stay : PageRange) : M U64 := do
  demandMovable p (← getMm)
  match ← allocateIn A cause p stay room (movePages p) with
  | .granted x q => do
    demandMovable p x
    pure q.address
  | .refused _ error => failRefused ENOMEM remapErrors error

/-- Linux may let go of the files at the target first. A failure may come half way, but `p` stays if
it was to grow, as only one mapping can. -/
def moveFixed (keeps : Bool) (p q : PageRange) : M U64 := do
  failIf (!p.disjoint q || (keeps && p.count != q.count)) EINVAL
  spareVdso q
  let old ← getModifyMm (restrictProt q PROT_NONE)
  demandMovable p old
  let first := (← chance .targetFirst) && !old.sealedIn q
  let leave := fun (y : MmState) =>
    { y with lastMapping := q.set (fun _ => y.nextMapping) y.lastMapping }
  when first do releaseFileMaps (← getModifyMm leave) q
  match ← allocateAt A (fun _ => .map cause (if keeps then nowhere else p) q q none)
    fun y => if keeps then moveContents p q y else movePages p q y with
  | .granted x _ => do
    demandMovable p x
    when keeps (modifyMm (setPageState p [.inTransition] .normal))
    pure q.address
  | .refused _ error => do
    let gone := if first then q else nowhere
    let x ← getModifyMm fun y => liftStack gone.contains (unmap gone
      (if p.count <ᵇ q.count then restoreProt q old y
        else { unmap p y with maybeMapped := p :: q :: y.maybeMapped }))
    when first (releaseFileMaps x q)
    when (!first) (unmapPrefix q)
    failRefused ENOMEM remapErrors error

/-- `MREMAP_DONTUNMAP`, with a hint. -/
def moveAndKeep (p hint room : PageRange) : M U64 := do
  failIf (p.count != hint.count || !p.disjoint hint) EINVAL
  demandMovable p (← getMm)
  match ← allocateIn A cause nowhere hint (some room) (moveContents p) with
  | .granted x q => do
    demandMovable p x
    modifyMm (setPageState p [.inTransition] .normal)
    pure q.address
  | .refused _ error => failRefused ENOMEM remapErrors error

def shrinkFile (stay tail : PageRange) : M U64 := do
  spareVdso tail
  grantOrFail A (.unmap cause tail) ENOMEM remapErrors (unmap tail)
  pure stay.address

/-- What is gained is a new mapping, which goes on from the one at the last page. -/
def growFile (room : Option PageRange) (p stay : PageRange) : M U64 := do
  let last := p.stop - 1
  let gained := inBytes (stay.count - p.count)
  let x ← getMm
  let v ← orUnmodelled (x.files.find? (x.stillMaps · last))
  let whole :=
    fun (y : MmState) => demand (y.wholeFiles p && y.stillMaps v last && y.rightsExact.get last)
  whole x
  notify (.growing v.number p.address (inBytes p.count) gained)
  match ← allocateIn A cause p stay room (moveFiles p) with
  | .granted y q => do
    whole y
    let prot := (← orUnmodelled (y.pages.get last)).rights
    populateFromFile (inBytes (q.first + p.count)) gained prot v.file
      (inBytes (v.filePage (last + 1))) v.shared (zeros := false) (segment := false)
    pure q.address
  | .refused _ error => do
    notify (.mapped none)
    failRefused ENOMEM remapErrors error

def resize (room : Option PageRange) (p stay : PageRange) : M U64 := do
  let x ← getMm
  if !x.files.any (x.stillMapsIn p) then resizeAnonymous A cause room p stay
  else if p.count <ᵇ stay.count then growFile A cause room p stay
  else shrinkFile A cause stay (p.drop stay.count)

/-- With an old size of zero, a shared file is mapped once more. -/
def duplicateShared (a size flags to : U64) : M U64 := do
  let page := pageOf a
  let fixed := has flags MREMAP_FIXED
  let x ← getMm
  when (x.movable ⟨page, 1⟩) (failAmong EINVAL remapErrors)
  let v ← orUnmodelled (x.files.find? fun v => v.shared && x.stillMaps v page)
  demand (hasFlags flags MREMAP_MAYMOVE MREMAP_FIXED && x.rightsExact.get page
    && !(fixed && (PageRange.of to size).contains page) && !(x.forkAdvice.get page).dontFork)
  let prot := (← orUnmodelled (x.pages.get page)).rights
  notify (.mapsAnew v.number a (inBytes (pagesFor size.toNat)))
  let kind := MAP_SHARED ||| flagIf fixed MAP_FIXED ||| flagIf (x.locked.get page) MAP_LOCKED
  mapNamed A cause (flagIf fixed to) size prot kind v.file (inBytes (v.filePage page))
    (segment := false) failAny

/-- Linux may move pages to a place that the allocator allows, and back. -/
def tryPlace (i : Nat) (room : Option PageRange) (moved new : PageRange) : M Unit := do
  let choice ← choose (.verdict new.first new.count (room.map (·.stop)))
  inDoubt i fun x =>
    (settle A (fun _ => .map cause moved nowhere new room) choice x).pages.getD nowhere

/-- Unless it is told to, memory moves only to gain pages. It ends past `taskSize` only if it
may do so in place. -/
def mremapRange (i : Nat) (a size newSize flags to : U64) : M U64 := do
  let x ← get
  let p := PageRange.of a size
  let stay := PageRange.of a newSize
  let clear := x.inSpace stay && !x.stackInWay (stay.drop p.count)
  let reach := PageRange.span 1 (max anywhere.stop (if clear then stay.stop else 0))
  let room := if has flags MREMAP_MAYMOVE && p.count <ᵇ stay.count then some reach else none
  demand (x.isPageRange a size)
  if hasFlags flags (MREMAP_MAYMOVE ||| MREMAP_FIXED) MREMAP_DONTUNMAP then
    demand (x.isPageRange to newSize)
    moveFixed A cause (has flags MREMAP_DONTUNMAP) p (.of to newSize)
  else if flags == MREMAP_MAYMOVE ||| MREMAP_DONTUNMAP then
    demand (to == 0#64 || x.isPageRange to newSize)
    tryPlace A cause i (some (x.roomFor (.of to size))) nowhere (.of to size)
    moveAndKeep A cause p (.of to newSize) (x.roomFor (.of to size))
  else
    demand (hasFlags flags 0#64 MREMAP_MAYMOVE)
    when (reach.count <ᵇ stay.count) (failAmong EINVAL remapErrors)
    tryPlace A cause i room p stay
    resize A cause room p stay

/-- The pages gained are out of use, or `maybeMapped` if the first page is missing from `pages`.
Growing the stack into free pages above it is undefined: they would count against its limit. -/
def growInPlace (x : MmState) (a newSize : U64) (p gained : PageRange) : M U64 := do
  let closed := fun (y : MmState) => restrictProt gained PROT_NONE (mapFresh gained PROT_NONE y)
  let extend := fun (y : MmState) =>
    if (x.pages.get p.first).isNone then { y with maybeMapped := gained :: y.maybeMapped }
    else setLocked gained (y.locked.get p.first)
      (setForkAdvice gained (fun _ => y.forkAdvice.get p.first)
        (markImmovable gained (setPageState gained [.normal] .lost (closed y))))
  demand (!x.stack.pages.contains p.first || (x.pages.get gained.first).isSome)
  match ← allocateAt A (fun _ => .map cause nowhere nowhere gained none) extend with
  | .granted _ _ => pure a
  | .refused y _ => do
    failIf (y.inWholeStack p && !tooLarge newSize) ENOMEM
    failAmong ENOMEM remapErrors

/-- Pages that were loaded may only grow in place. A range that passes the end of the space must
gain pages. -/
def mremap (i : Nat) (a size newSize flags to : U64) : M U64 := do
  failIf (misaligned a || newSize == 0#64) EINVAL
  let x ← getMm
  let p := PageRange.of a size
  let gained : PageRange := ⟨p.stop, pagesFor newSize.toNat - p.count⟩
  when (x.surelyUnmapped p.first)
    (failAmong EFAULT (if has flags MREMAP_MAYMOVE then [EINVAL, ENOMEM] else [EINVAL]))
  when (x.sealed.get p.first) (failAmong EPERM remapErrors)
  let now ← get
  demand (gained.count != 0 || now.inSpace p)
  let stays := !(now.inSpace p && x.movable p) && !x.files.any (x.stillMapsIn p)
  if flags == 0#64 && size.ult newSize && stays then growInPlace A cause x a newSize p gained
  else if size == 0#64 then duplicateShared A cause a newSize flags to
  else mremapRange A cause i a size newSize flags to

end X86.User.Linux
