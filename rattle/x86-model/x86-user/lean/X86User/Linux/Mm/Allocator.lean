-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.FileMap
public import X86User.Linux.Mm.Placement

/-! The allocator, a parameter of the model that places or refuses each request for memory, and how
calls ask it. -/

@[expose] public section
namespace X86.User.Linux

/-- How requests for memory are answered. Answers may depend on the past, through `allocHistory`. -/
structure Allocator where
  /-- The answers that stand if chosen. -/
  allows : State → AllocRequest → AllocVerdict → Bool
  /-- What it gives in place of any other. -/
  usual : State → AllocRequest → AllocVerdict
  /-- Without this, `faultIn` is not asked, and `growStack` only for a probe. -/
  demandPaged : Bool

/-- An arbitrary `choice` stands if it is allowed. -/
def Allocator.answer (A : Allocator) (x : State) (w : AllocRequest) (choice : AllocVerdict) :
    AllocVerdict :=
  if A.allows x w choice then choice else A.usual x w

def MmState.untouched (x : MmState) (p : PageRange) : Nat :=
  p.countP fun page => (x.pages.get page).any (!x.touched.get ·.frame)

/-- What it adds to `mapped` and `resident`. -/
def AllocRequest.cost (x : MmState) : AllocRequest → Nat × Nat
  | .map _ moved removed new _ =>
    (new.count - moved.countP x.mappedSinceExec - removed.countP x.mappedSinceExec, 0)
  | .unmap _ _ | .modify _ _ | .thread _ _ => (0, 0)
  | .growStack gained => (gained.count, 0)
  | .faultIn used =>
    (0, used.countP fun page =>
      (x.pages.get page).any fun m => !x.touched.get m.frame && !x.shared.get m.frame)

/-- Advice that a mapping keeps, so it may split one. -/
def lastingAdvice : List Nat :=
  [MADV_NORMAL, MADV_RANDOM, MADV_SEQUENTIAL, MADV_DONTFORK, MADV_DOFORK, MADV_UNMERGEABLE,
   MADV_HUGEPAGE, MADV_NOHUGEPAGE, MADV_DONTDUMP, MADV_DODUMP, MADV_WIPEONFORK, MADV_KEEPONFORK]

def AllocRequest.removed : AllocRequest → PageRange
  | .map _ _ p _ _ | .unmap _ p => p
  | _ => nowhere

/-- Where it may split a mapping, even if it is refused. -/
def AllocRequest.splits : AllocRequest → PageRange
  | .modify cause p =>
    let spares := cause.call == .mincore
      || (cause.call == .madvise && !lastingAdvice.contains ((cause.arg 2).field 0 32))
      || (cause.call == .mprotect && has (cause.arg 2) PROT_GROWSDOWN)
    if spares then nowhere else p
  | w => w.removed

def AllocRequest.purpose : AllocRequest → AllocPurpose
  | .map cause _ _ _ _ | .unmap cause _ | .modify cause _ | .thread cause _ => .call cause.call
  | .growStack _ => .stack
  | .faultIn _ => .faultIn

def AllocRequest.refusal (x : MmState) (w : AllocRequest) (error : Errno) : Notice :=
  .allocRefused w.purpose (x.mapped + (w.cost x).1) (x.resident + (w.cost x).2) error

/-! ## Allocators -/

/-- Any call may be refused, and any place chosen that Linux may choose. -/
def Allocator.any : Allocator where
  allows := linuxAllows
  usual := usualPlace
  demandPaged := false

/-- A grant, at a place outside `p`. -/
def grantsOutside (p : PageRange) : AllocVerdict → Bool
  | .allow first => !p.contains first
  | .refuse _ => false

def AllocRequest.withoutHint : AllocRequest → AllocRequest
  | .map cause moved removed new room => .map cause moved removed ⟨0, new.count⟩ room
  | w => w

def AllocRequest.growsInDoubt (x : MmState) : AllocRequest → Bool
  | .growStack gained => gained.count != 0 && !x.mustGrowTo gained.first
  | _ => false

/-- Refuses only if a total would pass its limit, in pages, or room is not sure. It prefers places
away from the heap, even against a hint that Linux takes. Tables, caches and buffers of the kernel
are not counted. -/
def Allocator.limited (mapped resident : Nat) : Allocator :=
  let within := fun (x : State) (w : AllocRequest) =>
    (w.cost x.mm).1 ≤ᵇ mapped - x.mapped && (w.cost x.mm).2 ≤ᵇ resident - x.resident
  let away := fun (x : State) => grantsOutside ⟨x.startBrk / pageBytes - mapped, 2 * mapped + 1⟩
  let place := fun x w => usualPlace x (if away x (usualPlace x w) then w else w.withoutHint)
  { allows x w v := within x w && linuxAllows x w v && (away x v || w.growsInDoubt x.mm)
    usual x w := if within x w then place x w else .refuse ENOMEM
    demandPaged := true }

/-- The pages that Linux may weigh against memory and swap for `mmap`, `brk`, `mprotect` or the
stack. A shared `mmap` of a descriptor, even of `/dev/zero`, is left to the world. -/
def AllocRequest.commits : AllocRequest → Nat
  | .map cause _ _ new _ =>
    let flag := has (cause.arg 3)
    let charged := if flag MAP_SHARED then flag MAP_ANONYMOUS else has (cause.arg 2) PROT_WRITE
    if cause.call == .brk || (charged && !flag MAP_NORESERVE) then new.count else 0
  | .modify cause p => if has (cause.arg 2) PROT_WRITE then p.count else 0
  | .growStack gained => gained.count
  | _ => 0

/-- Add the page below `p` and its last page. -/
def addEnds (p : PageRange) (ends : List Nat) : List Nat :=
  [p.first - 1, p.stop - 1].foldl (fun l page => page :: l.erase page) ends

/-- The pages that `mremap` starts from. -/
def SyscallArgs.source (cause : SyscallArgs) : PageRange :=
  if cause.call == .mremap then .of (cause.arg 0) (cause.arg 1) else nowhere

/-- One step of `endsOf`. A request may split mappings at its edges, even if refused. New pages are
one mapping, unless `mremap` brings several, which cannot grow. -/
def endsAfter : AllocRequest × Option PageRange → List Nat → List Nat
  | (.map cause _ removed _ _, pages), ends =>
    let new := pages.getD nowhere
    let old := if cause.source.count <ᵇ new.count then nowhere else cause.source
    let split := addEnds cause.source (addEnds removed ends)
    let brought := (split.filter old.contains).map (· - old.first + new.first)
    addEnds new (brought.filter new.contains ++ split.filter (!new.contains ·))
  | (.growStack _, _), ends => ends
  | (w, _), ends => addEnds (w.place 0) ends

/-- It may change what is mapped at the page. -/
def meets (page : Nat) : AllocRequest × Option PageRange → Bool
  | (.map cause _ removed _ _, pages) =>
    [cause.source, removed, pages.getD nowhere].any (·.contains page)
  | (w, _) => (w.place 0).contains page

/-- It moves nothing, changes no locks elsewhere, and merges no used pages with ones that have no
rights. -/
def AllocRequest.calm : AllocRequest → Bool
  | .map c _ _ _ _ => c.call == .brk || (c.call == .mmap && has (c.arg 2) PROT_READ)
  | .modify c _ => c.call == .mmap || (c.call == .mprotect && has (c.arg 2) PROT_READ)
  | _ => true

/-- The page was granted to a call that passes the test. -/
def gave (page : Nat) (test : SyscallArgs → Bool) : AllocRequest × Option PageRange → Bool
  | (.map cause _ _ _ _, pages) | (.modify cause _, pages) =>
    pages.any (·.contains page) && test cause
  | _ => false

def isPrivateZeros (flags : U64) : Bool := has flags MAP_ANONYMOUS && !has flags MAP_SHARED

/-- Private zeros that are not droppable. -/
def SyscallArgs.mapsZeros (c : SyscallArgs) : Bool :=
  c.call == .mmap && isPrivateZeros (c.arg 3) && !has (c.arg 3) MAP_DROPPABLE

/-- Both are `brk`, or give the same rights, by `mprotect` or to zeros with the same flags. -/
def SyscallArgs.like (c d : SyscallArgs) : Bool :=
  c.call == d.call && (c.call == .brk
    || (c.arg 2 == d.arg 2 && (c.call == .mprotect || (c.mapsZeros && c.arg 3 == d.arg 3))))

/-- Linux merges what `cause` gets at the next page with `page`, if the last request that `meets`
`page` was a `like` grant and all since are `calm`. For `mprotect`, both pages were mapped together
as zeros without rights, and nothing else has met them. -/
def joins (page : Nat) (past : List (AllocRequest × Option PageRange)) (cause : SyscallArgs) :
    Bool :=
  let since := past.dropWhile fun y => y.1.calm && !meets page y
  let reserves := fun (c : SyscallArgs) => c.mapsZeros && c.arg 2 == PROT_NONE
  since.head?.any (gave page cause.like) && (cause.call != .mprotect
    || ((past.find? (meets (page + 1))).any (gave page reserves)
      && ((since.drop 1).find? (meets page)).any (gave (page + 1) reserves)))

/-- The pages that may end a mapping after these requests, newest first. -/
def endsOf (loaded : List Nat) : List (AllocRequest × Option PageRange) → List Nat
  | [] => loaded
  | y :: past =>
    (endsAfter y (endsOf loaded past)).filter fun page => !gave (page + 1) (joins page past) y

/-- How many pages may be the last of a mapping, other than of one that ends as it was loaded. -/
def MmState.mappingEnds (x : MmState) : Nat :=
  (endsOf (x.bss.foldr addEnds []) x.allocHistory).countP (!x.surelyUnmapped ·)

/-- Where Linux may choose, it surely finds room. A given place is from `lowestPage` up: a growing
heap has a page and the `guard` to spare, and a mapping replaces what is there or goes on free
pages. -/
def MmState.hasPlace (x : MmState) (cause : SyscallArgs) (removed new : PageRange) :
    Option PageRange → Bool
  | some room => room.isAnywhere && (x.takesHint cause nowhere new room
    || x.roomBelowBase new.count || x.roomBetween x.stack.legacyBase userPages new.count)
  | none =>
    let free := fun count => (List.range' new.first count).all x.surelyUnmapped
    x.boot.lowestPage ≤ᵇ new.first
      && if cause.call == .brk then
        x.movable removed && (new.count == 0 || free (new.count + 1 + x.boot.guard))
      else free (new.count - removed.count)

/-- The pages that the call maps may be locked. -/
def MmState.mapsLocked (x : MmState) (cause : SyscallArgs) : Bool :=
  x.locksNew || (cause.call == .mmap && has (cause.arg 3) MAP_LOCKED)

/-- Mapping by `mmap` or `brk` that `hasPlace` and is not locked, unmapping other than by `mremap`,
`mprotect` of `movable` pages or to read only, growing a whole stack, `clone`, or the first request
of `replaceData`. -/
def AllocRequest.needsOnlyRoom (x : MmState) : AllocRequest → Bool
  | .map cause _ removed new room =>
    (cause.call == .brk || cause.call == .mmap)
      && !x.mapsLocked cause && x.hasPlace cause removed new room
  | .unmap cause _ => cause.call != .mremap
  | .modify cause p =>
    cause.call == .mmap || (cause.call == .mprotect
      && (x.movable p || (cause.arg 2 == PROT_READ && x.allPages p Option.isSome)))
  | .growStack gained =>
    x.inWholeStack ⟨gained.stop, 1⟩ && (gained.count == 0 || x.mustGrowTo gained.first)
  | .thread _ _ => true
  | _ => false

/-- Grants what `needsOnlyRoom` within bounds on the pages mapped, on what one call `commits` and
on `mappingEnds`. -/
def Allocator.grantingUpTo (mapped committed mappings : Nat) : Allocator where
  allows x w v := linuxAllows x w v && (grantsOutside nowhere v || !w.needsOnlyRoom x.mm
    || mapped <ᵇ (w.cost x.mm).1 + x.mapped || committed <ᵇ w.commits || mappings <ᵇ x.mappingEnds)
  usual := usualPlace
  demandPaged := false

/-! ## Asking -/

/-- With the memory as it was when the allocator was asked. -/
inductive AllocResult
  | granted (old : MmState) (pages : PageRange)
  /-- With no error if it was allowed but does not fit or is `barred`. -/
  | refused (old : MmState) (error : Option Errno)

/-- Fail with the allocator's error if it is in `others`, and otherwise with `usual`. -/
def failRefused {α : Type} (usual : Errno) (others : List Errno) (error : Option Errno) : M α :=
  fail ((error.filter others.contains).getD usual)

variable (A : Allocator)

/-- What comes of a request in one state. -/
structure Settlement where
  verdict : AllocVerdict
  pages : Option PageRange

def settle (want : MmState → AllocRequest) (choice : AllocVerdict) (x : State) : Settlement :=
  let verdict := A.answer x (want x.mm) choice
  ⟨verdict, (want x.mm).outcome x verdict⟩

/-- Ask, and hand over in the same step. What is granted but does not fit fails with no notice. -/
def allocate (hint : PageRange) (limit : Option Nat) (want : MmState → AllocRequest)
    (give : PageRange → MmState → MmState) : M AllocResult := do
  let settled := settle A want (← choose (.verdict hint.first hint.count limit))
  let handOver := fun (s : Settlement) (x : MmState) =>
    let given := s.pages.map fun p => liftStack (want x).removed.contains (give p x)
    { splitStack (want x).splits (given.getD x) with
      allocHistory := (want x, s.pages) :: x.allocHistory }
  let x ← getModifyState fun x => onMm (handOver (settled x)) x
  let s := settled x
  match s.verdict, s.pages with
  | .allow _, some p => do
    releaseFileMaps x.mm (want x.mm).removed
    pure (.granted x.mm p)
  | .allow _, none => pure (.refused x.mm none)
  | .refuse error, _ => do
    notify ((want x.mm).refusal x.mm error)
    pure (.refused x.mm (some error))

/-- For pages whose place is given. -/
def allocateAt (want : MmState → AllocRequest) (give : MmState → MmState) : M AllocResult :=
  allocate A nowhere none want fun _ => give

/-- For pages that may go elsewhere in `room`, and remove none. -/
def allocateIn (cause : SyscallArgs) (moved new : PageRange) (room : Option PageRange)
    (give : PageRange → MmState → MmState) : M AllocResult :=
  allocate A new (room.map (·.stop)) (fun _ => .map cause moved nowhere new room) give

/-- Apply `give` if the allocator grants `w`, or fail. -/
abbrev grantOrFail (w : AllocRequest) (usual : Errno) (others : List Errno)
    (give : MmState → MmState) : M Unit := do
  match ← allocateAt A (fun _ => w) give with
  | .granted _ _ => pure ()
  | .refused _ error => failRefused usual others error

/-- Fail unless the allocator allows a new thread or process. -/
def mayStart (cause : SyscallArgs) (flags : U64) : M Unit :=
  grantOrFail A (.thread cause flags) EAGAIN (List.range' 1 511) fun x => x

def modifyOrFail (cause : SyscallArgs) (p : PageRange) (others : List Errno)
    (give : MmState → MmState) : M Unit :=
  grantOrFail A (.modify cause p) ENOMEM others give

/-- Fail unless the allocator allows the call. -/
def askAllocator (cause : SyscallArgs) (p : PageRange) (usual : Errno) (others : List Errno) :
    M Unit :=
  grantOrFail A (.modify cause p) usual others fun x => x

/-- For a call that changes no mapping and may unlock the space on its way. -/
def askAndVisit (cause : SyscallArgs) (usual : Errno) (others : List Errno) (p : PageRange) :
    M Unit := do
  askAllocator A cause p usual others
  let x ← get
  failAtHole x.mm p (x.steady p)

/-- Remove the pages before some page, the first sealed one at the latest. -/
def unmapPrefix (p : PageRange) : M Unit := do
  let stop := p.stop - (← choose (.upTo p.count))
  let q := PageRange.span p.first (min stop (p.find (← getMm).sealed.get))
  releaseFileMaps (← getModifyMm fun x => splitStack q (liftStack q.contains (unmap q x))) q

end X86.User.Linux
