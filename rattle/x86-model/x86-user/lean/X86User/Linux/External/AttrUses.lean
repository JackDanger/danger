-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Descriptors

/-! What world calls show and change of the attributes in `Linux/Attr`. -/

@[expose] public section
namespace X86.User.Linux

/-- What a call that succeeds does. A value of `none` is not known. -/
inductive AttrUse
  | gets (a : Attr) (shown : Option AttrValue)
  | sets (a : Attr) (new : Option AttrValue)

/-- A call, its reply and the values before it. -/
structure CallView where
  arg : Nat → Nat
  result : Option AttrValue
  output : (arg : Nat) → Option AttrValue
  old : Attr → Option AttrValue

namespace CallView
open Attr AttrUse
variable (c : CallView)

def forgets (a : Attr) : AttrUse := sets a none

def setsTo (a : Attr) (n : Nat) : AttrUse := sets a (some [n])

def onlyIf (b : Bool) (uses : List AttrUse) : List AttrUse := if b then uses else []

/-- The argument is not -1. -/
def given (arg : Nat) : Bool := c.arg arg != 0xFFFFFFFF

def givenOr (arg : Nat) (a : Attr) : Option AttrValue :=
  if c.given arg then some [c.arg arg] else c.old a

/-- The call leaves the new value or the old, so they must agree to be known. -/
def either (a : Attr) (new : Option AttrValue) : Option AttrValue :=
  new.filter fun _ => new == c.old a

/-- The argument is a number that the caller has in none of these. -/
def foreign (k : IdKind) (held : List (IdKind → Attr)) (arg : Nat) : Bool :=
  c.given arg && held.all fun a => (c.old (a k)).any (· != [c.arg arg])

def setIds (k : IdKind) (real effective saved file : Option AttrValue) : List AttrUse :=
  [sets (realId k) real, sets (effectiveId k) effective, sets (savedId k) saved,
   sets (fileId k) file]

/-- A privileged caller sets all four. -/
def setId (k : IdKind) : List AttrUse :=
  let id := some [c.arg 0]
  let other := fun a => if c.foreign k [realId, savedId] 0 then id else c.either a id
  setIds k (other (realId k)) id (other (savedId k)) id

def setReId (k : IdKind) : List AttrUse :=
  let id := c.givenOr 1 (effectiveId k)
  let saved :=
    if c.given 0 || c.foreign k [realId] 1 then id
    else if c.given 1 && (c.old (realId k)).isNone then c.either (savedId k) id
    else c.old (savedId k)
  setIds k (c.givenOr 0 (realId k)) id saved id

def setResId (k : IdKind) : List AttrUse :=
  let id := c.givenOr 1 (effectiveId k)
  setIds k (c.givenOr 0 (realId k)) id (c.givenOr 2 (savedId k))
    (if c.given 1 then id else c.either (fileId k) id)

def getResId (k : IdKind) : List AttrUse :=
  [gets (realId k) (c.output 0), gets (effectiveId k) (c.output 1), gets (savedId k) (c.output 2)]

/-- It may change nothing. -/
def setFsId (k : IdKind) : List AttrUse :=
  gets (fileId k) c.result
    :: onlyIf (c.given 0) [sets (fileId k) (c.either (fileId k) (some [c.arg 0]))]

def newUserNs (kinds : Nat) : List AttrUse :=
  onlyIf (kinds &&& CLONE_NEWUSER.toNat != 0) (creds.map forgets)

/-- Which attributes may change depends only on the arguments. -/
def uses : Sysno → List AttrUse
  | .getuid => [gets (realId .user) c.result]
  | .getgid => [gets (realId .group) c.result]
  | .geteuid => [gets (effectiveId .user) c.result]
  | .getegid => [gets (effectiveId .group) c.result]
  | .getresuid => c.getResId .user
  | .getresgid => c.getResId .group
  | .setuid => c.setId .user
  | .setgid => c.setId .group
  | .setreuid => c.setReId .user
  | .setregid => c.setReId .group
  | .setresuid => c.setResId .user
  | .setresgid => c.setResId .group
  | .setfsuid => c.setFsId .user
  | .setfsgid => c.setFsId .group
  | .getgroups => [gets groupCount c.result]
  | .setgroups => [setsTo groupCount (c.arg 0)]
  | .unshare => newUserNs (c.arg 0)
  | .setns => newUserNs (if c.arg 1 == 0 then CLONE_NEWUSER.toNat else c.arg 1)
  | _ => []

end CallView

def State.attr (x : State) (i : Nat) (a : Attr) : Option AttrValue := (x.task i).attrs.lookup a

def setAttr (i : Nat) (a : Attr) (v : Option AttrValue) : State → State :=
  updateTask i fun t => { t with attrs := v.toList.map (fun w => (a, w)) ++ t.attrs.without [a] }

def AttrUse.apply (i : Nat) (x : State) : AttrUse → Option State
  | .gets a shown =>
    let old := x.attr i a
    admitIf (fun u => u.all fun v => old.all (· == v)) shown
      (setAttr i a (old.or (shown.filter fun v => a.lasts x.boot.settings v)) x)
  | .sets a new => some (setAttr i a new x)

def applyAll (i : Nat) : List AttrUse → State → Option State
  | [], x => some x
  | first :: rest, x => (first.apply i x).bind (applyAll i rest)

/-- `asked` knows only the arguments. -/
def usingAttrs (i : Nat) (call : Sysno) (asked : CallView)
    (output : SyscallReply → Nat → Option AttrValue) (c : M SyscallReply) : M SyscallReply :=
  c.interpret (onReply fun a y =>
    let seen := { asked with result := some [a.result.toNat], output := output a, old := y.attr i }
    applyAll i (if isErrno a.result then [] else seen.uses call) y)

end X86.User.Linux
