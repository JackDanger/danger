-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address

/-! Numbers that Linux fixes, most of them for the address space. Sizes are in bytes unless pages
are named. -/

@[expose] public section
namespace X86.User

/-- The pages below 47 bits. With four-level paging, user memory is all but the last. -/
abbrev userPages : Nat := 2 ^ 35

/-- The same below 56 bits, for five-level paging. -/
abbrev maxPages : Nat := 2 ^ 44

def taskSize : Nat := 2 ^ 47 - pageBytes

/-- Two thirds of the space (`ELF_ET_DYN_BASE`), rounded down to a page. -/
abbrev ELF_ET_DYN_BASE : Nat := 0x555555554000

/-- A third of the space, rounded up to a page. -/
abbrev TASK_UNMAPPED_BASE : Nat := 0x2AAAAAAAB000

/-- The pages in a GiB. `MAP_32BIT` searches the second GiB. -/
def gibPages : Nat := 2 ^ 18

abbrev ARCH_MMAP_RND_BITS_MAX : Nat := 32

/-- Address randomization (ASLR) moves a base by less than this. -/
abbrev maxShift : Nat := 2 ^ ARCH_MMAP_RND_BITS_MAX * 4096

/-- `arch_align_stack` lowers an address by less than this, then aligns it to 16. -/
abbrev stackJitter : Nat := 8192

/-- The pages that `execve` maps below the strings (`stack_expand`). -/
abbrev stackExpand : Nat := 32

/-- ASLR lowers the stack by at most this (`STACK_RND_MASK`), before `stackJitter`. -/
abbrev stackShift : Nat := 0x3FFFFF * 4096

/-- ASLR raises the heap by at most this (`arch_randomize_brk`). -/
abbrev brkShift : Nat := 2 ^ 30

/-- Linux may align a large mapping to this. -/
abbrev hugePage : Nat := 2 ^ 21

/-- One more than the last call of Linux 6.18. -/
abbrev NR_syscalls : Nat := 470

abbrev KERNEL_IMAGE_SIZE : Nat := 2 ^ 30

/-- The vDSO and its data, each no larger than the kernel. -/
abbrev vdsoRoom : Nat := 2 * KERNEL_IMAGE_SIZE

/-- The pages under the longest transfer (`MAX_RW_COUNT`). -/
abbrev transferPages : Nat := 2 ^ 19

/-- Linux keeps at least this above `mmap_base` (`SIZE_128M`). -/
abbrev minStackRoom : Nat := 2 ^ 27

/-- Linux tries up to six files. On each, `binfmt_misc` may add two arguments and decline, and on
five a script may add two more. -/
abbrev addedArgs : Nat := 22

/-- The entries that the auxiliary vector can hold (`AT_VECTOR_SIZE`). -/
abbrev auxvEntries : Nat := 28

end X86.User
