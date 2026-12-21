-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Pages

/-! Mapped files. Shared mappings of a page have one frame, in all spaces, where the world makes its
own accesses. -/

@[expose] public section
namespace X86.User.Linux

abbrev FileMap.frames (v : FileMap) : FrameRange := ⟨v.frame, v.pages.count⟩

/-- It may change the file. -/
def FileMap.writesThrough (v : FileMap) : Bool := v.shared && !v.neverWritable

/-- Its pages are not copies. -/
def FileMap.tracksFile (v : FileMap) : Bool := v.shared || v.neverWritable

def MmState.writesFiles (x : MmState) : Bool := x.files.any (·.writesThrough)

/-- The frame into which it read a page of a file. -/
def FileMap.frameOf (v : FileMap) (file : U64) (source : Nat) : Option Nat :=
  if v.file == file && PageRange.contains ⟨v.offset, v.pages.count⟩ source then
    some (v.frame + (source - v.offset))
  else none

/-- Shared mappings use the frame of the first one. -/
def Frames.pageCacheFrame (x : Frames) (file : U64) (source : Nat) : Option Nat :=
  (x.pageCache.filterMap (·.frameOf file source)).getLast?

/-- The file and offset behind a shared byte. -/
def Frames.fileOffsetAt (x : Frames) (a : PAddr) : Option (U64 × Nat) :=
  let found := x.pageCache.find? (·.frames.contains (a / pageBytes))
  found.map fun v => (v.file, v.offset * pageBytes + a - v.frame * pageBytes)

def FileMap.filePage (v : FileMap) (page : Nat) : Nat := v.offset + (page - v.pages.first)

/-- The page still belongs to the mapping. -/
def MmState.stillMaps (x : MmState) (v : FileMap) (page : Nat) : Bool :=
  let frame := if v.shared then x.pageCacheFrame v.file (v.filePage page)
    else v.frameOf v.file (v.filePage page)
  v.pages.contains page && x.lastMapping.get page == v.number
    && (x.pages.get page).any (frame == some ·.frame)

abbrev MmState.showsFile (x : MmState) (page : Nat) : Bool := x.files.any (x.stillMaps · page)

def MmState.stillMapsIn (x : MmState) (p : PageRange) (v : FileMap) : Bool :=
  !p.disjoint v.pages && p.toList.any (x.stillMaps v)

/-- Something is left of the mapping, and only in `old`. -/
def MmState.endsIn (x : MmState) (old : PageRange) (v : FileMap) : Bool :=
  x.stillMapsIn old v && v.pages.toList.all fun page => old.contains page || !x.stillMaps v page

/-- The frame is shared, and the thread is in the space, which surely cannot run code from it. -/
def State.cannotRun (x : State) (thread frame : Nat) : Bool :=
  x.shared.get frame && x.spaceThreads.contains thread
    && x.files.all fun v => v.pages.toList.all fun page =>
      (x.pages.get page).all fun m => m.frame != frame || (!m.executable && x.rightsExact.get page)

/-- Where the mappings of the same file would show a shared page. -/
def MmState.viewsOf (x : MmState) (page : Nat) : List Nat :=
  (x.files.filter fun v => v.shared && v.pages.contains page).flatMap fun v =>
    (x.files.filter (·.file == v.file)).map fun w => w.pages.first + v.filePage page - w.offset

/-- Processors may still fetch from the page's frame through a page that has no rights in the model
but may have them in Linux, as after a failed call. -/
def MmState.mayStillRun (x : MmState) (page : Nat) : Bool :=
  (x.pages.get page).any fun own => (page :: x.viewsOf page).any fun view =>
    !x.rightsExact.get view && (x.pages.get view).any fun m => !m.readable && m.frame == own.frame

def State.allFiles (x : State) : List FileMap := x.spaces.flatMap (·.vm.files)

/-- The last to let go of a file drops its pages. -/
def pruneCache (x : State) : State :=
  { x with pageCache := x.pageCache.filter fun v => x.allFiles.any (·.file == v.file) }

/-- The file of mapping `number` is mapped anew, from the page at `a`. -/
abbrev Notice.mapsAnew (number : Nat) (a size : U64) : Notice := .growing number a 0#64 size

def forgetFileMaps (gone : List Nat) (x : State) : State :=
  let frames := (x.files.filter (gone.contains ·.number)).map (·.frame)
  pruneCache { x with
    immovable := x.immovable.filter (!frames.contains ·.first)
    files := x.files.filter (!gone.contains ·.number) }

/-- Have the world let go of the mappings that ended when `old` was removed from `x`. -/
def releaseFileMaps (x : MmState) (old : PageRange) : M Unit :=
  let gone := (x.files.filter (x.endsIn old)).map (·.number)
  when (!gone.isEmpty) do
    drain
    let reply ← askWorld (.releaseMappings gone) (fun _ => true) (·.dying)
    when reply.isSome (modifyState (forgetFileMaps gone))

/-- New states for these mappings, given the page of the file and the old state. -/
def setFilePageStates (chosen : FileMap → Bool) (new : FileMap → Nat → PageState → PageState)
    (x : MmState) : MmState :=
  let newState := fun v page old => if x.stillMaps v page then new v (v.filePage page) old else old
  let step := fun v =>
    editPages v.pages fun page m => { m with state := newState v page m.state }
  (x.files.filter chosen).foldr step x

def noteWritable (chosen : FileMap → Bool) (x : MmState) : MmState :=
  { x with files := x.files.map fun v => { v with neverWritable := v.neverWritable && !chosen v } }

/-- A private page is promised no more if one of `writers` maps that page of its file. -/
def losePrivatePages (writers : List FileMap) (x : MmState) : MmState :=
  let written := fun (v : FileMap) source => writers.any fun w => (w.frameOf v.file source).isSome
  let chosen := fun v => !v.shared && (List.range' v.offset v.pages.count).any (written v)
  let lose := fun v source (old : PageState) =>
    if old.settled == .normal && written v source then .lost else old
  noteWritable chosen (setFilePageStates chosen lose x)

def invalidatePrivateMaps (x : State) : State :=
  onEachVm (losePrivatePages (x.allFiles.filter (·.writesThrough))) x

/-- The files in `p` count as writable from the step that makes the `change`. -/
def makeWritable (p : PageRange) (change : MmState → MmState) : M Unit := do
  let x ← getModifyState fun y =>
    invalidatePrivateMaps (onMm (fun z => change (noteWritable (z.stillMapsIn p) z)) y)
  let opened := x.files.filter fun v => v.shared && v.neverWritable && x.stillMapsIn p v
  when (!opened.isEmpty) (notify (.mappingsWritable (opened.map (·.number))))

/-- Linux may be copying a page of `p` from its file, so none that has changed may be read again
meanwhile. What can run beside the call can run between these two looks. -/
def demandCopiesStay (p : PageRange) : M Unit := do
  let x ← getMm
  let changed := fun page => p.contains page && (x.pages.get page).any (·.state == .lost)
  demand ((← getMm).files.all fun v =>
    v.number <ᵇ x.nextMapping || v.tracksFile || !v.pages.toList.any changed)

/-- Linux may bring in the pages that a call has mapped, once it has unlocked the space. -/
def populating (size : U64) (c : M U64) : M U64 := do
  let a ← c
  demandCopiesStay (.of a size)
  pure a

end X86.User.Linux
