-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.PageRange
public import X86User.Linux.Monad

/-! Tests on the address space, and changes to it. -/

@[expose] public section
namespace X86.User.Linux

/-- Too large for the space below `taskSize`. -/
def tooLarge (size : U64) : Bool := taskSize - pageBytes <ᵇ size.toNat

def State.spacePages (x : State) : Nat := if x.boot.la57 then maxPages else userPages

def State.inSpace (x : State) (p : PageRange) : Bool :=
  p.valid && p.stop <ᵇ x.spacePages

def State.isUserAddress (x : State) (a : U64) : Bool := pageOf a + 1 <ᵇ x.spacePages

/-- The end of user memory (`TASK_SIZE_MAX`). -/
def State.userEnd (x : State) : Nat := (x.spacePages - 1) * pageBytes

abbrev demandUserAddress (a : U64) : M Unit :=
  when (!(a.toNat <ᵇ taskSize)) do demand ((← get).isUserAddress a)

def State.isPageRange (x : State) (a size : U64) : Bool :=
  a.field 0 12 == 0 && size != 0#64 && x.inSpace (.of a size)

/-- The pages start past 47 bits, and five-level paging is on. -/
def State.isHigh (x : State) (p : PageRange) : Bool := x.boot.la57 && userPages ≤ᵇ p.first

/-- Linux places pages past 47 bits only if they are asked for there. -/
def State.roomFor (x : State) (asked : PageRange) : PageRange :=
  if x.isHigh asked then everywhere else anywhere

/-- The part below the end of user memory. -/
def State.clip (x : State) (p : PageRange) : PageRange :=
  ⟨p.first, min p.count (x.spacePages - 1 - p.first)⟩

/-- A call on whole pages. With none it does nothing, and past the end it meets a hole. -/
def onPages (a size : U64) (c : PageRange → M Unit) : M Unit := do
  let p := PageRange.of a size
  failIf (misaligned a || p.wraps) EINVAL
  let inside := (← get).clip p
  when (inside.count != 0) (c inside)
  failIf (inside.count != p.count) ENOMEM

/-- A change must spare the vDSO. -/
def spareVdso (p : PageRange) : M Unit := do demand (p.disjoint (← get).vdso)

/-- Until the call of thread `i` ends (`remapping`), free pages here may be in use, up to the end of
the space. -/
def inDoubt (i : Nat) (pages : State → PageRange) : M Unit :=
  modifyState fun x => { x with remapping := ((x.task i).tid, x.clip (pages x)) :: x.remapping }

def MmState.allPages (x : MmState) (p : PageRange) (test : Option UserPage → Bool) : Bool :=
  p.valid && p.toList.all fun page => test (x.pages.get page)

def MmState.frame (x : MmState) (page : Nat) : Nat := ((x.pages.get page).map (·.frame)).getD 0

/-- The frame was loaded, or gained by the stack. -/
def MmState.loadedOrGained (x : MmState) (frame : Nat) : Bool :=
  (x.initialFrames :: x.stack.frames).any (·.contains frame)

/-- Mapped since the start, outside `bss` and what the stack gained. -/
def MmState.mappedSinceExec (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any (!x.loadedOrGained ·.frame) && !x.bss.any (·.contains page)

/-- The first or last of these bytes is shared with a file. -/
def MmState.sharedAt (x : MmState) (a size : Nat) : Bool :=
  [a, a + size - 1].any fun b => (x.pages.get (b / pageBytes)).any (x.shared.get ·.frame)

/-- Touched and private. -/
def MmState.isResident (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any fun m => x.touched.get m.frame && !x.shared.get m.frame

/-- Some page is mapped to one of these frames. -/
def MmState.mapsAny (x : MmState) (p : PageRange) (frames : Nat → Bool) : Bool :=
  p.toList.any fun page => (x.pages.get page).any (frames ·.frame)

def MmState.isImmovable (x : MmState) (frame : Nat) : Bool :=
  x.shared.get frame || x.immovable.any (·.contains frame)

/-- All are mapped, none to a shared or `immovable` frame. -/
def MmState.movable (x : MmState) (p : PageRange) : Bool :=
  x.allPages p Option.isSome && !x.mapsAny p x.isImmovable

/-- The page is movable, or still as loaded in `bss`, with no later entry in `immovable`. -/
def MmState.anonymousAt (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any fun m => !x.isImmovable m.frame
    || (x.initialFrames.contains m.frame && x.bss.any (·.contains page)
      && x.immovable.countP (·.contains m.frame) == 1)

def MmState.anonymous (x : MmState) (p : PageRange) : Bool :=
  p.valid && p.toList.all x.anonymousAt

/-- Anonymous pages that are not executable, and stay so with the rights `prot`. There are
none if `hasFreed`, since the model may then start an instruction again where Linux need not. -/
def MmState.staysData (x : MmState) (p : PageRange) (prot : U64) : Bool :=
  !x.hasFreed && !has prot PROT_EXEC && x.anonymous p && x.allPages p (·.all (!·.executable))

abbrev MainStack.pages (s : MainStack) : PageRange := .span s.low s.top

/-- The page still belongs to the stack. -/
def MmState.isStack (x : MmState) (page : Nat) : Bool :=
  x.stack.pages.contains page && (x.pages.get page).any (x.loadedOrGained ·.frame)

/-- The page still has what was loaded from a file, or is part of the vDSO. -/
def MmState.asLoaded (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any (x.initialFrames.contains ·.frame)
    && !(x.stack.pages :: x.bss).any (·.contains page)

def MmState.stackInWay (x : MmState) (p : PageRange) : Bool :=
  p.contains x.stack.low && x.isStack x.stack.low

/-- Free, and outside the stack and `maybeMapped`. A hole in the stack may have been filled from
above. -/
def MmState.surelyUnmapped (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).isNone && page <ᵇ maxPages
    && !(x.stack.pages :: x.maybeMapped).any (·.contains page)

/-- Free pages are also in doubt while a thread maps or unmaps them. -/
def MmState.surelyFree (x : MmState) (page : Nat) : Bool :=
  x.surelyUnmapped page && !x.remapping.any (·.2.contains page)

def MmState.anonymousOrFree (x : MmState) (p : PageRange) : Bool :=
  p.toList.all fun page => x.anonymousAt page || x.surelyFree page

def MmState.stackOrFree (x : MmState) (p : PageRange) : Bool :=
  p.toList.all fun page => x.isStack page || x.surelyFree page

def MmState.mayBeLocked (x : MmState) (page : Nat) : Bool :=
  if (x.pages.get page).isSome then x.locked.get page else !x.surelyFree page

/-- What others cannot change before a call that unlocks the space on its way reaches it. -/
def State.steady (x : State) (p : PageRange) : PageRange :=
  if x.singleThreaded then p else ⟨p.first, min p.count 1⟩

/-- Fail with ENOMEM if a page of `steady` is surely free, and perhaps if any of `p` is free. -/
def failAtHole (x : MmState) (p steady : PageRange) : M Unit :=
  when (p.toList.any fun page => (x.pages.get page).isNone) do
    failIf (steady.toList.any x.surelyFree || !(← chance .countsAsMapped)) ENOMEM

def MmState.sealedIn (x : MmState) (p : PageRange) : Bool := p.toList.any x.sealed.get

/-- The usual error of a call that cannot change these pages. -/
def MmState.changeError (x : MmState) (p : PageRange) : Errno :=
  if x.sealedIn p then EPERM else ENOMEM

/-- The page after the highest mapping below the stack. -/
def MmState.stackFloor (x : MmState) : Nat :=
  let higher := fun floor q =>
    if floor ≤ᵇ q && q <ᵇ x.stack.low && (x.pages.get q).isSome then q + 1 else floor
  ((x.stack.low - 1) :: x.runEnds).foldl higher 0

/-- No page is `maybeMapped` from `guard` pages below this one up to the stack. -/
def MmState.clearBelowStack (x : MmState) (page : Nat) : Bool :=
  x.maybeMapped.all (·.disjoint (.span (page - x.boot.guard) x.stack.low))

/-- The page is free and below the stack, and nothing surely stops the stack: a mapping on the way,
the gap above a mapping that surely has rights, or the limit, which counts only the lowest part of a
split stack. -/
def MmState.mayGrowTo (x : MmState) (page : Nat) : Bool :=
  let s := x.stack
  (x.pages.get page).isNone && page <ᵇ s.low && s.low <ᵇ s.top && (PageRange.span page s.low).valid
    && max s.seam (s.low + 1) ≤ᵇ page + s.limitPages
    && let floor := x.stackFloor
      let guarded := (x.pages.get (floor - 1)).any fun m =>
        m.readable && (x.rightsExact.get (floor - 1) || x.initialFrames.contains m.frame)
      floor + (if guarded && x.clearBelowStack page then x.boot.guard else 0) ≤ᵇ page

/-- An access to the page makes Linux try to grow the stack. -/
abbrev MmState.triesToGrow (x : MmState) (page : Nat) : Bool :=
  x.mayGrowTo page && x.surelyFree page

/-- Its rights allow the access, whatever its state. -/
def UserPage.allows (m : UserPage) (kind : AccessKind) : Bool :=
  (UserPage.promised { m with state := .normal }).allows kind

/-- An access is sure to fault. Nothing is mapped at page zero, or past 56 bits except the
`vsyscall` page. What the stack gains has the rights of its lowest page. -/
def MmState.mustFault (x : MmState) (kind : AccessKind) (la : U64) : Bool :=
  let page := pageOf la
  let sure := fun (m : UserPage) => (m.state == .guard || m.state == .normal || !m.readable)
    && x.rightsExact.get page
  let barred := fun low => x.isStack low && x.rightsExact.get low
    && (x.pages.get low).all (!·.allows kind)
  (x.pages.space.lookup kind la.toNat).isNone && ((x.pages.get page).any sure || page == 0
    || (x.surelyFree page && (!x.mayGrowTo page || barred x.stack.low))
    || (maxPages ≤ᵇ page && page != 0xFFFFFFFFFF600))

/-- The first byte is sure to fault. -/
def MmState.bufferMustFault (x : MmState) (r : Buffer) : Bool :=
  r.size != 0 && x.mustFault r.kind r.start

/-- Only the end of a file is in the way. Linux may have left the page mapped. -/
def MmState.pastEof (x : MmState) (kind : AccessKind) (page : Nat) : Bool :=
  x.rightsExact.get page && (x.pages.get page).any fun m => m.state == .pastEnd && m.allows kind

/-! ## Changes -/

/-- The page is mapped, and the next is not, here or in a child. -/
def MmState.endsRun (x : MmState) (page : Nat) : Bool :=
  let kept := fun q => !(x.forkAdvice.get q).dontFork
  ((x.pages.get (page + 1)).isNone || (!kept (page + 1) && kept page)) && (x.pages.get page).isSome

def runEndsAfter (p : PageRange) (old x : MmState) : List Nat :=
  let changed := (PageRange.span (p.first - 1) p.stop).toList.filter fun q =>
    x.endsRun q != old.endsRun q
  changed.foldl (fun ends q => if x.endsRun q then q :: ends else ends.erase q) x.runEnds

/-- Update the totals and `runEnds` after a change to the pages of `p`. -/
def updateTotals (p : PageRange) (old x : MmState) : MmState :=
  { x with
    mapped := x.mapped + p.countP x.mappedSinceExec - p.countP old.mappedSinceExec
    resident := x.resident + p.countP x.isResident - p.countP old.isResident
    runEnds := runEndsAfter p old x }

def updatePages (p : PageRange) (f : Nat → Option UserPage → Option UserPage) (x : MmState) :
    MmState :=
  let step := fun (pages : PageMap) page => pages.set page (f page (pages.get page))
  updateTotals p x { x with pages := p.toList.foldl step x.pages }

/-- Change mapped pages but not their frames, so the totals and `runEnds` stay. -/
def editPages (p : PageRange) (f : Nat → UserPage → UserPage) (x : MmState) : MmState :=
  let step := fun (pages : PageMap) page =>
    pages.set page ((pages.get page).map fun m => { f page m with frame := m.frame })
  { x with pages := p.toList.foldl step x.pages }

def setRightsExact (p : PageRange) (f : Nat → Bool) (x : MmState) : MmState :=
  { x with rightsExact := p.set f x.rightsExact }

def setForkAdvice (p : PageRange) (f : Nat → ForkAdvice) (x : MmState) : MmState :=
  let y := { x with forkAdvice := p.set f x.forkAdvice }
  { y with runEnds := runEndsAfter p x y }

/-- The locks, with those in `p` given. -/
def MmState.locksWith (x : MmState) (p : PageRange) (locked : Nat → Bool) : Table Nat Bool :=
  let changed := p.toList.filter fun page => x.locked.get page != locked page
  changed.foldl (fun t page => t.set page (locked page)) x.locked

def setLocked (p : PageRange) (locked : Bool) (x : MmState) : MmState :=
  { x with locked := x.locksWith p fun _ => locked }

/-- Any rights but executing alone. -/
def isProtection (prot : U64) : Bool :=
  hasFlags prot PROT_NONE (PROT_READ ||| PROT_WRITE ||| PROT_EXEC) && prot != PROT_EXEC

def readWrite : U64 := PROT_READ ||| PROT_WRITE

/-- Any right lets the page be read. -/
def mappingOf (prot : U64) (frame : Nat) (state : PageState) : UserPage :=
  ⟨frame, prot != PROT_NONE, has prot PROT_WRITE, has prot PROT_EXEC, state⟩

def UserPage.rights (m : UserPage) : U64 :=
  flagIf m.readable PROT_READ ||| flagIf m.writable PROT_WRITE ||| flagIf m.executable PROT_EXEC

def MmState.rightsAt (x : MmState) (page : Nat) : U64 :=
  ((x.pages.get page).map (·.rights)).getD PROT_NONE

def unmap (p : PageRange) : MmState → MmState := updatePages p fun _ _ => none

def mapFresh (p : PageRange) (prot : U64) (x : MmState) : MmState :=
  let filled :=
    updatePages p (fun page _ => some (mappingOf prot (x.nextFrame + page - p.first) .normal)) x
  { setForkAdvice p (fun _ => ⟨false, false⟩) (setRightsExact p (fun _ => true) filled) with
    nextFrame := x.nextFrame + p.count, locked := x.locksWith p fun _ => x.locksNew }

/-- Keep the rights that `prot` also gives. Sealed pages keep all. -/
def restrictProt (p : PageRange) (prot : U64) (x : MmState) : MmState :=
  let kept := fun (m : UserPage) =>
    { m with
      readable := m.readable && prot != PROT_NONE, writable := m.writable && has prot PROT_WRITE
      executable := m.executable && has prot PROT_EXEC }
  setRightsExact p (fun page => x.sealed.get page && x.rightsExact.get page)
    (editPages p (fun page m => if x.sealed.get page then m else kept m) x)

/-- Go back to the rights in `old` on pages that still have no rights and are not `rightsExact`. -/
def restoreProt (p : PageRange) (old x : MmState) : MmState :=
  let closed := fun page => !x.rightsExact.get page && (x.pages.get page).all (!·.readable)
  let source := fun page => if closed page then old else x
  let back := fun page (m : UserPage) =>
    { ((source page).pages.get page).getD m with frame := m.frame, state := m.state }
  setRightsExact p (fun page => (source page).rightsExact.get page)
    (editPages p back x)

def setProt (p : PageRange) (prot : U64) (x : MmState) : MmState :=
  setRightsExact p (fun _ => true)
    (editPages p (fun _ m => mappingOf prot m.frame m.state) x)

def setPageState (p : PageRange) (old : List PageState) (new : PageState) : MmState → MmState :=
  editPages p fun _ m =>
    { m with state := if old.contains m.state then new else m.state }

/-- Once the call that maps or discards the page is done. -/
def PageState.settled : PageState → PageState
  | .inTransition | .discarding _ => .normal
  | state => state

def endDiscard (p : PageRange) : MmState → MmState :=
  editPages p fun _ m => { m with state := m.state.settled }

def markImmovable (p : PageRange) (x : MmState) : MmState :=
  let found := p.toList.filterMap x.pages.get
  { x with immovable := found.map (fun m => ⟨m.frame, 1⟩) ++ x.immovable }

/-- Record a change for which the allocator is not asked. -/
abbrev noteChange (call : Sysno) (p : PageRange) (x : MmState) : MmState :=
  { x with allocHistory := (.modify ⟨call, []⟩ p, some p) :: x.allocHistory }

/-- The same mappings, with private frames moved up. -/
def MmState.relocate (x : MmState) (shift : Nat) : Vm :=
  let moved := fun frame => if x.shared.get frame then frame else frame + shift
  let range := fun (p : FrameRange) => { p with first := p.first + shift }
  { x.vm with
    pages := .ofFn fun page => (x.pages.get page).map fun m => { m with frame := moved m.frame }
    files := x.files.map fun v => { v with frame := if v.shared then v.frame else v.frame + shift }
    initialFrames := range x.initialFrames, immovable := x.immovable.map range
    stack.frames := x.stack.frames.map range }

end X86.User.Linux
