-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Limits
public import X86User.Linux.State

/-! Ranges of pages. -/

@[expose] public section
namespace X86.User.Linux

def pagesFor (a : Nat) : Nat := (a + pageBytes - 1) / pageBytes

abbrev inBytes (pages : Nat) : U64 := Bits.ofNat 64 (pages * pageBytes)

abbrev pageOf (a : U64) : Nat := a.toNat / pageBytes

/-- It is not the start of a page. -/
abbrev misaligned (a : U64) : Bool := a.field 0 12 != 0

def PageRange.of (a size : U64) : PageRange := ⟨pageOf a, pagesFor size.toNat⟩

/-- As `of`, but a size that wraps as it is rounded up counts as zero. -/
def PageRange.rounded (a size : U64) : PageRange := .of a (inBytes (pagesFor size.toNat))

def PageRange.around (a : U64) (size : Nat) : PageRange :=
  ⟨pageOf a, pagesFor (a.toNat % pageBytes + size)⟩

def PageRange.address (p : PageRange) : U64 := inBytes p.first

/-- The first page above it. -/
abbrev PageRange.stop (p : PageRange) : Nat := p.first + p.count

abbrev PageRange.span (first stop : Nat) : PageRange := ⟨first, stop - first⟩

abbrev PageRange.drop (p : PageRange) (n : Nat) : PageRange := ⟨p.first + n, p.count - n⟩

/-- The whole pages that a region gains when its end moves up. -/
def PageRange.between (low high : Nat) : PageRange := .span (pagesFor low) (pagesFor high)

def PageRange.contains (p : PageRange) (page : Nat) : Bool := p.first ≤ᵇ page && page <ᵇ p.stop

def PageRange.disjoint (p q : PageRange) : Bool := min p.stop q.stop ≤ᵇ max p.first q.first

/-- Above page zero and below the end of the largest user memory. -/
def PageRange.valid (p : PageRange) : Bool := 0 <ᵇ p.first && p.stop <ᵇ maxPages

/-- The address of its end does not fit in a word. -/
def PageRange.wraps (p : PageRange) : Bool := 2 ^ 64 ≤ᵇ p.stop * pageBytes

abbrev PageRange.toList (p : PageRange) : List Nat := List.range' p.first p.count

def PageRange.countP (p : PageRange) (test : Nat → Bool) : Nat := p.toList.countP test

def findFrom (test : Nat → Bool) (page : Nat) : (left : Nat) → Nat
  | .zero => page
  | .succ left => if test page then page else findFrom test (page + 1) left

/-- The first page that passes the test, or else `stop`. -/
def PageRange.find (p : PageRange) (test : Nat → Bool) : Nat := findFrom test p.first p.count

def PageRange.set {α : Type} (p : PageRange) (f : Nat → α) (t : Table Nat α) : Table Nat α :=
  p.toList.foldl (fun u page => u.set page (f page)) t

/-- As `set`, for ranges too large to list. -/
def PageRange.cover {α : Type} (p : PageRange) (f : Nat → α) (t : Table Nat α) : Table Nat α :=
  t.cover p.first p.count f

def nowhere : PageRange := ⟨0, 0⟩

def anywhere : PageRange := ⟨1, userPages - 2⟩

/-- Also past 47 bits. -/
def everywhere : PageRange := ⟨1, maxPages - 2⟩

def PageRange.isAnywhere (room : PageRange) : Bool := anywhere.count ≤ᵇ room.count

end X86.User.Linux
