-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Touch

/-! `mprotect` and `mseal`. -/

@[expose] public section
namespace X86.User.Linux

/-- The frame is private, and behind a page of `p` that passes the test. -/
def MmState.backsPrivatePage (x : MmState) (p : PageRange) (test : UserPage → Bool) (frame : Nat) :
    Bool :=
  !x.allPages p (·.all fun m => m.frame != frame || !test m) && !x.shared.get frame

/-- Rights are withdrawn first. One by one, threads drop the code from pages that end up not
executable, or private and no longer writable. A file may be mapped meanwhile. -/
def changeProtection (p : PageRange) (prot : U64) : M Unit := do
  let old ← getModifyMm (restrictProt p prot)
  demand (!has prot PROT_EXEC || !p.toList.any old.mayStillRun)
  let closed := old.backsPrivatePage p (·.writable && !has prot PROT_WRITE)
  when (has prot PROT_WRITE) (makeWritable p fun x => x)
  let drops := fun j (x : State) thread frame => thread == j
    && ((onMm (setProt p prot) x).cannotRun thread frame
      || x.backsPrivatePage p (fun _ => !has prot PROT_EXEC) frame || closed frame)
  let threads := (← get).spaceThreads
  inAnyOrder (fun j => request (.flushCode (drops j))) threads threads.length
  if has prot PROT_WRITE then makeWritable p (setProt p prot) else modifyMm (setProt p prot)

variable (A : Allocator) (cause : SyscallArgs)

/-- A failure has changed the pages before some page, the first hole or seal at the latest. -/
def mprotectPages (p : PageRange) (prot : U64) : M Unit := do
  spareVdso p
  drain
  match ← allocateAt A (fun _ => .modify cause p) fun x => x with
  | .granted _ _ => changeProtection p prot
  | .refused x error => do
    let last := p.find fun page => x.surelyFree page || x.sealed.get page
    let part ← choose (.upTo (p.count - 1))
    let stop := if error.isNone then last else min last (p.first + part)
    changeProtection (.span p.first stop) prot
    failIf (x.surelyFree stop) ENOMEM
    failRefused (x.changeError ⟨stop, 1⟩) [EPERM, EACCES] error

/-- The lowest page that may be in one mapping with this page of the stack. -/
def MmState.stackPartFrom (x : MmState) (page : Nat) : Nat :=
  let alike := fun q => (x.pages.get q).isNone || (x.isStack q
    && (x.rightsAt q == x.rightsAt page || !x.rightsExact.get q || !x.rightsExact.get page))
  page + 1 - ((List.range (page + 1 - x.stack.low)).takeWhile fun k => alike (page - k)).length

/-- `PROT_GROWSDOWN` starts where the first mapping in `p` starts, which must be stack. A failure
within one mapping changes nothing. What the stack gains meanwhile changes too. -/
def mprotectStack (p : PageRange) (prot : U64) : M Unit := do
  drain
  let x ← getMm
  let found := p.find (!x.surelyUnmapped ·)
  demand (found == p.stop || (x.pages.get found).isSome)
  when (found == p.stop) (failAmong ENOMEM [EINVAL])
  when (!x.isStack found) (failAmong EINVAL [ENOMEM])
  let least := x.stackPartFrom found
  let first ← (if found <ᵇ x.stack.seam then pure x.stack.low else do
    return least + (← choose (.upTo (found - least))))
  let q := PageRange.span first p.stop
  if p.stop ≤ᵇ x.stack.seam then
    grantOrFail A (.modify cause q) (x.changeError q) [EPERM, EACCES] (splitStack q)
    changeProtection q prot
  else
    modifyMm (splitStack q)
    mprotectPages A cause q prot
  when (first == x.stack.low) (modifyMm fun y => setProt (.span y.stack.low first) prot y)

/-- `PROT_SEM` is ignored, and no mapping grows up. -/
def mprotect (a size prot : U64) : M Unit := do
  let rights := prot &&& ~~~(PROT_SEM ||| PROT_GROWSDOWN ||| PROT_GROWSUP)
  failIf (misaligned a || (has prot PROT_GROWSDOWN && has prot PROT_GROWSUP)) EINVAL
  when (size != 0#64) do
    failIf (PageRange.of a size).wraps ENOMEM
    failIf (!hasFlags rights PROT_NONE (readWrite ||| PROT_EXEC)) EINVAL
    when (has prot PROT_GROWSUP) (failAmong EINVAL [ENOMEM])
    demand (isProtection rights)
    if !has prot PROT_GROWSDOWN then
      failIf (a == 0#64) ENOMEM
      onPages a size (mprotectPages A cause · rights)
    else onPages a size (mprotectStack A cause · rights)

def sealPages (p : PageRange) (x : MmState) : MmState :=
  { markImmovable p x with sealed := p.cover (fun _ => true) x.sealed }

/-- A refusal has sealed the pages before some page. -/
def mseal (a size flags : U64) : M Unit := do
  failIf (flags != 0#64) EINVAL
  onPages a size fun p => do
    let x ← getMm
    failIf (p.count != pagesFor size.toNat || p.toList.any x.surelyFree) ENOMEM
    spareVdso p
    demand (!p.toList.any (fun page => (x.forkAdvice.get page).wipeOnFork)
      && !x.files.any fun v => v.segment && x.stillMapsIn p v)
    match ← allocateAt A (fun _ => .modify cause p) (sealPages p) with
    | .granted _ _ => pure ()
    | .refused _ error => do
      let part ← choose (.upTo (p.count - 1))
      when error.isSome (modifyMm (sealPages ⟨p.first, part⟩))
      fail ENOMEM

end X86.User.Linux
