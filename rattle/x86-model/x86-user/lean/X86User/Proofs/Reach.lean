-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Proofs.Load

/-! Promised buffers are within reach of the kernel, and the stack grows when it is first used. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ : Type} {K : Kernel I κ} {x : κ} {b : Buffer}

theorem Kernel.lookup_reach {kind la a} (found : (K.space x).lookup kind la = some a) :
    (K.reach x).lookup kind la = some a := by
  unfold AddressSpace.lookup at *
  cases e : (K.space x).get (la / pageBytes) <;> simp_all [Kernel.reach]

theorem Kernel.reach_eq (none : K.ahead x = .const none) : K.reach x = K.space x :=
  Table.ext _ _ fun _ => by simp [Kernel.reach, none]

theorem Kernel.addresses_reach (ok : b.accessible (K.space x)) :
    b.addresses (K.reach x) = b.addresses (K.space x) := by
  refine List.map_congr_left fun la member => ?_
  have ⟨a, found⟩ := Option.isSome_iff_exists.1
    (List.all_eq_true.1 ok _ (List.mem_map_of_mem (f := (K.space x).lookup b.kind) member))
  exact (lookup_reach found).trans found.symm

theorem Kernel.accessible_reach (ok : b.accessible (K.space x)) : b.accessible (K.reach x) := by
  rwa [Buffer.accessible, addresses_reach ok]

theorem Kernel.loc_reach (ok : b.accessible (K.space x)) :
    b.loc (K.reach x) = b.loc (K.space x) := by
  rw [Buffer.loc, addresses_reach ok, Buffer.loc]

theorem Kernel.pin_reach (ok : b.accessible (K.space x)) :
    b.pin (K.reach x) = b.pin (K.space x) := by
  rw [Buffer.pin, loc_reach ok, Buffer.pin]

theorem Kernel.intact_reach {p : Pin} (ok : p.intact (K.space x)) : p.intact (K.reach x) := by
  have ⟨granted, same⟩ := Bool.and_eq_true_iff.1 ok
  rw [Pin.intact, accessible_reach granted, loc_reach granted, same]
  rfl

theorem Kernel.all_intact_reach {pins : List Pin} (ok : pins.all (·.intact (K.space x))) :
    pins.all (·.intact (K.reach x)) :=
  List.all_eq_true.2 fun p member => intact_reach (List.all_eq_true.1 ok p member)

namespace Linux
variable {x : MmState} {page : Nat}

theorem MmState.mayGrowTo_mapped (mapped : (x.pages.get page).isSome) :
    x.mayGrowTo page = false := by
  cases e : x.pages.get page <;> simp_all [mayGrowTo]

theorem MmState.reached (ok : b.accessible x.pages.space) : x.unreached b = false := by
  obtain ⟨a, _ | size, kind⟩ := b
  · rfl
  · cases e : x.pages.get (a.toNat / pageBytes) <;>
      simp_all [Buffer.accessible, Buffer.addresses, List.range', AddressSpace.lookup, unreached,
        mayGrowTo]

theorem MmState.stackFloor_le {n} (below : ∀ q, q < x.stack.low → (x.pages.get q).isSome → q < n) :
    x.stackFloor ≤ n := by
  refine List.foldlRecOn (motive := (· ≤ n)) _ _ (Nat.zero_le _) fun _ most k _ => ?_
  split
  next higher =>
    simp only [Bool.and_eq_true, ltb_iff] at higher
    exact below k higher.1.2 higher.2
  next => exact most

/-- Growing adds the pages from `page` up, with the rights of the lowest, and keeps the others. -/
theorem extendStack_pages (may : x.mayGrowTo page) (k) : (extendStack page x).pages.get k =
    if page ≤ k ∧ k < x.stack.low then x.gainedPage k else x.pages.get k := by
  simp only [extendStack, may, PageRange.cover, Table.cover, Table.get]
  simp
  grind

/-- A new program can grow its stack to any page within `stackPages`. -/
theorem ProcessImage.Valid.mustGrowTo {y : ProcessImage} {boot f launch} (v : y.Valid boot f launch)
    (inside : y.stackTop / pageBytes ≤ page + launch.stackPages boot.settings)
    (low : page < y.stackLow) : (y.state boot launch).mustGrowTo page := by
  have ⟨room, _, _⟩ := Load.roomy v.settings launch
  have ⟨aligned, _, mapped, _⟩ := v.stackSize
  have high := v.stackHigh
  have settings := v.settings
  have floor : (y.state boot launch).stackFloor ≤ page - boot.guard :=
    MmState.stackFloor_le fun q lower mapped => by have := v.stackRoom q mapped lower; omega
  have free : y.pages.get page = none :=
    Option.not_isSome_iff_eq_none.1 fun mapped => by have := v.stackRoom _ mapped low; omega
  have limit : launch.stackPages boot.settings ≤ launch.stackLimit.toNat / 4096 := by
    unfold Launch.stackPages pageBytes; omega
  have some : 0 < launch.mappedPages := by
    have loads := v.loads
    simp only [loadable, Launch.valid, Bool.and_eq_true, ltb_iff] at loads
    simp only [Launch.mappedPages, stackExpand, pageBytes] at loads ⊢
    omega
  simp only [Settings.valid, Bool.and_eq_true, leb_iff, pageBytes] at *
  have : taskSize = 2 ^ 47 - 4096 ∧ gibPages = 2 ^ 18 ∧ stackShift = 2 ^ 34 - 4096 ∧
    stackJitter = 8192 ∧ maxPages = 2 ^ 44 ∧ userPages = 2 ^ 35 := by decide
  have ⟨frame, top⟩ := v.stack (y.stackLow * 4096) .refl (by omega)
  rw [pageBytes, Nat.mul_div_cancel _ (by decide)] at top
  have := v.low _ (congrArg Option.isSome top)
  have loaded : frame < y.frames := v.unused.1 _ _ top
  have above : (y.stackLow ≤ᵇ page) = false := decide_eq_false (by omega)
  simp only [MmState.mustGrowTo, MmState.triesToGrow, MmState.mayGrowTo]
  generalize (y.state boot launch).stackFloor = floor at *
  simp [MmState.surelyFree, MmState.surelyUnmapped, MmState.clearBelowStack, MainStack.limitPages,
    ProcessImage.state, PageRange.valid, PageRange.stop, pagesFor, pageBytes, free, MmState.isStack,
    MmState.loadedOrGained, MainStack.pages, PageRange.contains, top, above]
  split <;> omega

end Linux
end X86.User
