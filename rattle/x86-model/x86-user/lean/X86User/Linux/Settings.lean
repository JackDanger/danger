-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Elf
public import X86User.Abi.Limits
public import X86User.Abi.Sysno

/-! The numbers that depend on how Linux is built and booted. -/

@[expose] public section
namespace X86.User.Linux

structure Settings where
  /-- No processor that Linux counts as possible, even an absent one, has a higher number. -/
  maxCpu : Nat
  /-- Linux has no call from this number up, but for x32. -/
  calls : Nat
  /-- A page at or above `mmap_min_addr` and `LSM_MMAP_MIN_ADDR`. -/
  lowestPage : Nat
  /-- The pages that stay free below a stack (`stack_guard_gap`). -/
  guard : Nat
  /-- `execve` maps at most this many pages of stack beyond those that it is sure to map, unless the
  first stack pointer is lower. For a script, Linux drops the first argument after copying it. -/
  extraStack : Nat
  /-- The bytes of stack that a function of the vDSO may use or reserve. -/
  vdsoStack : Nat
  /-- The mappings for data below the vDSO have no more pages, used or not. -/
  vvar : Nat
  /-- Linux marked some processor at boot to run without the tick (`tick_nohz_full_enabled`), online
  or not. -/
  nohzFull : Bool
  /-- What a user or group with no number in the namespace shows as (`overflowuid`). It counts
  only with `Launch.keepsIds`. -/
  (overflowUid overflowGid : Nat)

/-- Files end by five sixths of the space. The last sixth holds the shifts of the heap and the
stack, the gap, and this many bytes for the stack. -/
def Settings.stackRoom (c : Settings) : Nat :=
  taskSize / 6 - c.guard * pageBytes - stackShift - stackJitter - brkShift

/-- The second GiB, which `MAP_32BIT` searches, may be mapped. A gap keeps a buffer from running out
of a mapping into unreached stack. `execve` maps less than `STK_LIM` of stack. The vDSO's stack and
the return address span at most two pages. -/
def Settings.valid (c : Settings) : Bool :=
  NR_syscalls ≤ᵇ c.calls && c.calls ≤ᵇ X32_SYSCALL_BIT
    && 0 <ᵇ c.lowestPage && c.lowestPage ≤ᵇ gibPages
    && 0 <ᵇ c.guard && STK_LIM.toNat ≤ᵇ c.stackRoom
    && c.vdsoStack + 8 ≤ᵇ pageBytes && c.vvar * pageBytes ≤ᵇ KERNEL_IMAGE_SIZE

/-- Linux 6.18 as it is usually built. -/
def Settings.usual (maxCpu : Nat) : Settings :=
  { maxCpu, calls := NR_syscalls, lowestPage := 16, guard := 256
    extraStack := MAX_ARG_STRLEN / pageBytes, vdsoStack := 256, vvar := 6, nohzFull := false
    overflowUid := 65534, overflowGid := 65534 }

end X86.User.Linux
