-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.ElfNumbers
public import X86User.Linux.Settings

/-! Attributes of a thread that only it can change, such as its user. The model knows a value
once a call has set or shown it. -/

@[expose] public section
namespace X86.User.Linux

inductive IdKind
  | user | group
  deriving DecidableEq

inductive Attr
  | realId (kind : IdKind)
  | effectiveId (kind : IdKind)
  | savedId (kind : IdKind)
  | fileId (kind : IdKind)
  | groupCount
  deriving DecidableEq

/-- A number, or the 32-bit words of a buffer. -/
abbrev AttrValue := List Nat

/-- The known values. The first entry counts. -/
abbrev Attrs := List (Attr × AttrValue)

namespace Attr

/-- What a new user namespace changes. -/
def creds : List Attr :=
  [IdKind.user, .group].flatMap fun k => [realId k, effectiveId k, savedId k, fileId k]

def overflow (c : Settings) : IdKind → Nat
  | .user => c.overflowUid
  | .group => c.overflowGid

/-- Whether a shown value stays. An identity may get a number in its namespace later. -/
def lasts (c : Settings) (v : AttrValue) : Attr → Bool
  | realId k | effectiveId k | savedId k | fileId k => v != [overflow c k]
  | _ => true

/-- The program may change identity. -/
def keptByExec : Attr → Bool
  | effectiveId _ | savedId _ | fileId _ => false
  | _ => true

end Attr

namespace Attrs

def without (gone : List Attr) (t : Attrs) : Attrs := t.filter (!gone.contains ·.1)

def over (new t : Attrs) : Attrs := new ++ without (new.map (·.1)) t

def afterExec (t : Attrs) : Attrs := t.filter (·.1.keptByExec)

def inAuxv (auxv : List (U64 × U64)) : Attrs :=
  [(Attr.realId .user, AT_UID), (.effectiveId .user, AT_EUID), (.savedId .user, AT_EUID),
   (.fileId .user, AT_EUID), (.realId .group, AT_GID), (.effectiveId .group, AT_EGID),
   (.savedId .group, AT_EGID), (.fileId .group, AT_EGID)].filterMap
    fun y => (auxv.lookup y.2).map fun id => (y.1, [id.field 0 32])

/-- For the thread of a new program. -/
def atStart (c : Settings) (auxv : List (U64 × U64)) : Attrs :=
  (inAuxv auxv).filter fun y => y.1.lasts c y.2

def agree (t u : Attrs) : Bool := t.all fun y => (u.lookup y.1).all (· == y.2)

end Attrs
end X86.User.Linux
