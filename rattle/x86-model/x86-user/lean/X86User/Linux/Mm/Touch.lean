-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Allocator

/-! The first use of a page, and probes of whether it can be read. -/

@[expose] public section
namespace X86.User.Linux

def setTouched (p : PageRange) (x : MmState) : MmState :=
  let frames := p.toList.filterMap fun page => (x.pages.get page).map (·.frame)
  updateTotals p x { x with touched := frames.foldl (·.set · true) x.touched }

variable (A : Allocator)

/-- False if the allocator refuses. -/
def askToGrow (page : Nat) : M Bool := do
  match ← allocateAt A (fun x => .growStack (.span page x.stack.low)) (extendStack page) with
  | .granted _ _ => pure true
  | .refused _ _ => pure false

/-- A process that is refused pages is killed, and has them while it ends. -/
def chargePages (p : PageRange) : M Unit := do
  match ← allocateAt A (fun _ => .faultIn p) (setTouched p) with
  | .granted _ _ => pure ()
  | .refused _ _ => modifyState fun x => setGroupExit (.killed SIGKILL) (onMm (setTouched p) x)

def faultIn (p : PageRange) : M Unit :=
  when A.demandPaged do when ((← getMm).untouched p != 0) (chargePages A p)

/-- Fail with EFAULT if `A` does not let the stack grow to the page. If that is in doubt, Linux may
find it mapped. -/
def probeBelowStack (page : Nat) : M Unit := do
  let x ← getMm
  when (x.mayGrowTo page) do
    when (x.surelyFree page || !(← chance .countsAsMapped)) do failIf (!(← askToGrow A page)) EFAULT

/-- Probe a word, its pages in any order. If it is not promised, this may fail with EFAULT, and
does if both ends are sure to fault or still free. -/
def probeReadable (a : U64) : M Unit := do
  let p := PageRange.around a 8
  let upper := when (p.count != 1) do when (← chance .failsLate) (probeBelowStack A (p.first + 1))
  upper
  probeBelowStack A p.first
  upper
  let x ← getMm
  when (!Buffer.accessible ⟨a, 8, .read⟩ x.pages.space) do
    let sure := fun (b : U64) => x.mustFault .read b || x.surelyFree (pageOf b)
    failIf (sure a && sure (a + 7#64)) EFAULT
    failIf (!(← chance .countsAsMapped)) EFAULT
  faultIn A p

def faultInRange (x : Buffer) : M Unit :=
  when (x.size != 0) do
    when ((← getMm).mustGrowTo (pageOf x.start)) do demand (← askToGrow A (pageOf x.start))
    faultIn A (.around x.start x.size)

/-- A look touches what is promised, but does not grow the stack. -/
def faultInPeeked : KernelReq interface State → M Unit
  | .peek r => do when (r.accessible (← get).space) (faultInRange A r)
  | _ => pure ()

/-- A call touches the whole of each buffer before it uses it. -/
def faultingIn (q : KernelReq interface State) : M q.Ans := do
  faultInPeeked A q
  forM (faultInRange A) q.ranges
  request q

/-- What the buffers of a stay in the kernel do to the pages under them. -/
def touchingBuffers (c : M UserRegs) : M UserRegs :=
  if A.demandPaged then c.interpret (faultingIn A) else growingStack [] c

/-- What user code can use without a fault. -/
def residentSpace (x : State) : AddressSpace :=
  if A.demandPaged then .ofFn fun page =>
    (x.space.get page).filter (x.touched.get ·.frame) else x.space

end X86.User.Linux
