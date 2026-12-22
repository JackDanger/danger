-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Descriptors

/-! A child stays until its parent collects it, unless the action for SIGCHLD declines that. -/

@[expose] public section
namespace X86.User.Linux

def onChildren (f : List KnownChild → List KnownChild) (x : State) : State :=
  { x with family := { x.family with children := f x.family.children } }

/-- These children of the current process may be gone. -/
def forgetChildren (gone : KnownChild → Bool) (x : State) : State :=
  onChildren (·.filter fun c => c.parent != x.pid || !gone c) x

def forgetIfDeclined (x : State) : State :=
  let a := x.actions.get SIGCHLD
  forgetChildren (fun _ => a.handler == SIG_IGN || has a.flags SA_NOCLDWAIT) x

def addChild (flags id : U64) (inModel : Bool) (x : State) : State :=
  let known := flags.field 0 8 == SIGCHLD && !has flags CLONE_PARENT
  let new : KnownChild := ⟨x.pid, id, none, inModel, none⟩
  forgetIfDeclined (onChildren (fun old => if known then new :: old else old) x)

def countBirth (id : U64) (x : State) : State :=
  let births := x.family.births
  { x with family := { x.family with
    births := births + 1
    children := x.family.children.map fun c =>
      if c.pid == id then { c with born := c.born.or (some births) } else c } }

/-- After thread `i` has ended. If it was waiting, it may have collected any child. -/
def State.familyWithout (x : State) (i : Nat) : Family :=
  let last := x.threads.all (· == i)
  let leave := fun (c : KnownChild) =>
    if last && c.inModel && c.pid == x.pid then { c with inModel := false, status := x.groupExit }
    else c
  let gone := last || x.family.waiters.contains i
  (onChildren (·.map leave) (forgetChildren (fun _ => gone) x)).family

/-- The children that a call of thread `i` has been sure to find since `start`. -/
def State.childrenSince (x : State) (i : Nat) (start : State) : List KnownChild :=
  let calm := x.family.waiters.all fun j => j == i || !x.threads.contains j
  x.family.children.filter fun c =>
    c.parent == x.pid && c.born.any (· <ᵇ start.family.births) && (calm || c.inModel)

/-- A call that names a child finds it. -/
def findingChild (i : Nat) (id : U64) (world : M U64) : M U64 := do
  let start ← get
  world.interpret (onReply fun a x =>
    admitIf (· != negErrno ESRCH || !(x.childrenSince i start).any (·.pid == id)) a.result x)

end X86.User.Linux
