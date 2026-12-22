-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Vdso

/-! What a call that changes the address space owes to other calls under way. -/

@[expose] public section
namespace X86.User.Linux

/-- After the step, what calls under way rely on must still hold. -/
def checkedRequest (q : KernelReq interface State) : M q.Ans := do
  let a ← request q
  let x ← get
  demand (x.seeds.all (fun s => s.2.all (x.seed · == some s.1))
    && x.expectedFaults.all (x.bufferMustFault ·.2))
  pure a

/-- A call that changes the space must not disturb calls under way. -/
def changingSpace (c : M U64) : M U64 := c.interpret checkedRequest

/-- The caller's stores reach memory first, as Linux locks the space before it looks at anything. In
a dying process, unmapping then counts as not done, unless it meets a mapped file or the caller is
a child of `vfork`. -/
def endBeforeUnmapping (i : Nat) (p : PageRange) : M Unit := do
  drain
  let x ← get
  let meets := fun (v : FileMap) =>
    !v.pages.disjoint p && (v.pages.toList.filter p.contains).any (x.stillMaps v)
  when (x.dying && !x.inVfork && !x.files.any meets) (void (unlessGroupExit i))

/-- A call that changes the space, while free pages in `pages` may be in use. -/
def remapping (i : Nat) (pages : State → PageRange) (c : M U64) : M U64 := changingSpace do
  inDoubt i pages
  ensuring c (modifyState fun x =>
    { x with remapping := x.remapping.filter (·.1 != (x.task i).tid) })

end X86.User.Linux
