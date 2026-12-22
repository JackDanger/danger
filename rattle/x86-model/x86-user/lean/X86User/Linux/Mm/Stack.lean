-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Pages

/-! Changes to `MainStack`. An access below `low` grows the stack to its page, or is refused. -/

@[expose] public section
namespace X86.User.Linux

/-- The pages are in the stack, which is still one mapping and is not locked or sealed. -/
def MmState.inWholeStack (x : MmState) (p : PageRange) : Bool :=
  let last := x.stack.top - 1
  x.stack.whole && x.stack.low ≤ᵇ p.first && p.stop ≤ᵇ x.stack.top
    && x.isStack last && !x.locked.get last && !x.sealed.get last

/-- A change to these pages may split the stack at their edges. -/
def splitStack (p : PageRange) (x : MmState) : MmState :=
  { x with stack.seam := ([p.first, p.stop].filter (x.stack.low <ᵇ ·)).foldl min x.stack.seam }

/-- Unused frames for the pages below the stack, one for each from zero up. -/
def setAsideFrames (x : MmState) : MmState :=
  let spare : FrameRange := ⟨x.nextFrame, x.stack.low⟩
  { x with
    nextFrame := spare.stop, immovable := spare :: x.immovable
    stack.frames := spare :: x.stack.frames }

/-- If a call `removed` the lowest page, the stack starts at the next page that it still has, or is
empty. `low` stays, and growth is then in doubt, if an older hole or a page that `execve` loaded
or a call discarded comes first. -/
def liftStack (removed : Nat → Bool) (x : MmState) : MmState :=
  if !removed x.stack.low || x.isStack x.stack.low then x
  else
    let left := fun page => x.isStack page || ((x.pages.get page).isNone && !removed page)
    let next := x.stack.pages.toList.find? left
    let gained := fun page (y : FrameRange) => page <ᵇ y.count && y.first + page == x.frame page
    if next.all fun page => x.stack.frames.any (gained page) then
      setAsideFrames { x with stack.low := next.getD x.stack.top }
    else x

/-! ## Growing -/

/-- An access surely grows the stack: the page is within the limit counted from the top, and the gap
below it is free or the mapping there has no rights. Growing locks the space, so a call that maps
higher pages comes wholly before or after. -/
def MmState.mustGrowTo (x : MmState) (page : Nat) : Bool :=
  x.triesToGrow page && x.clearBelowStack page && x.boot.lowestPage ≤ᵇ page
    && x.isStack x.stack.low && x.stack.top ≤ᵇ page + x.stack.limitPages
    && let floor := x.stackFloor
      floor + x.boot.guard ≤ᵇ page
        || (x.rightsExact.get (floor - 1) && x.rightsAt (floor - 1) == PROT_NONE)

/-- What a page will be once the stack has it. That is not known if the lowest page is gone. -/
def MmState.gainedPage (x : MmState) (page : Nat) : Option UserPage :=
  if x.isStack x.stack.low then
    x.stack.frames.head?.map fun spare =>
      mappingOf (x.rightsAt x.stack.low) (spare.first + page) .normal
  else none

/-- New pages get the rights, lock, seal and advice of the lowest one. Growing waits for calls that
are unmapping, so the free pages below the stack are in doubt no more. -/
def extendStack (page : Nat) (x : MmState) : MmState :=
  if !x.mayGrowTo page then x
  else
    let low := x.stack.low
    let gained := PageRange.span page low
    let settled := fun (p : PageRange) =>
      if p.stop ≤ᵇ low then .span p.first (min p.stop x.stackFloor) else p
    { x with
      pages := gained.cover x.gainedPage x.pages
      rightsExact := gained.cover (fun _ => x.rightsExact.get low) x.rightsExact
      forkAdvice := gained.cover (fun _ => x.forkAdvice.get low) x.forkAdvice
      locked := gained.cover (fun _ => x.locked.get low) x.locked
      sealed := gained.cover (fun _ => x.isStack low && x.sealed.get low) x.sealed
      remapping := x.remapping.map fun r => (r.1, settled r.2)
      mapped := x.mapped + gained.count, stack.low := page }

/-- The pages to which the stack is sure to grow. -/
def MmState.stackAhead (x : MmState) : AddressSpace :=
  .ofFn fun page => if x.mustGrowTo page then (x.gainedPage page).map (·.promised) else none

/-! ## Buffers below the stack -/

/-- The stack grows any number of times, or never, as far as the page. -/
def growTowards (page : Nat) : M Unit := do
  when (page <ᵇ (← getMm).stack.low) do
    forM (fun k => modifyMm (extendStack k)) (← choose (.growth page))

/-- The buffer starts in a page that the stack may yet gain. -/
def MmState.unreached (x : MmState) (r : Buffer) : Bool :=
  r.size != 0 && x.mayGrowTo (pageOf r.start)

/-- The stack may grow to the lowest of these parts, given in rising order, before Linux finds that
the access faults. -/
def growToRefused (x : MmState) (parts : List Buffer) : M Unit :=
  forM (fun r => growTowards (pageOf r.start)) (parts.find? x.unreached).toList

/-- The buffers of a request to which the stack has yet to grow. An update there is undefined. -/
def unreachedBuffers : KernelReq interface State → M (List Buffer)
  | .peek r => do return [r].filter (← getMm).unreached
  | .rmw a _ => do
    demand (!(← getMm).unreached (.word32 a .write))
    pure []
  | q => if q.ranges.isEmpty then pure [] else do return q.ranges.filter (← getMm).unreached

/-- The first byte that surely changes in a page of zeros. -/
def firstChanged : KernelReq interface State → Option U64
  | .store a bytes =>
    if bytes.all (· == 0#8) then none
    else some (a + Bits.ofNat 64 (bytes.takeWhile (· == 0#8)).length)
  | _ => none

/-- The stack has grown to the byte, if that was sure. -/
def growTo (a : U64) : M Unit :=
  modifyMm fun x => if x.mustGrowTo (pageOf a) then extendStack (pageOf a) x else x

def stillHeld (new held : List Buffer) : KernelReq interface State → List Buffer
  | .pinRead _ | .pin _ | .pinLoose _ => new ++ held
  | .unpin kept => held.filter kept
  | _ => held

/-- Linux may use a buffer at any time while it is pinned, or never. It has used the bytes that it
changes. `held` has the pinned buffers that were `unreached`. -/
def growingStack (held : List Buffer) : M UserRegs → M UserRegs
  | .ask q k => do
    let new ← unreachedBuffers q
    let lowest := ((new ++ held).map (pageOf ·.start)).foldl min maxPages
    when (!(new ++ held).isEmpty) (growTowards lowest)
    when (!new.isEmpty) (forM growTo (firstChanged q).toList)
    growingStack (stillHeld new held q) (k (← request q))
  | done => done

end X86.User.Linux
