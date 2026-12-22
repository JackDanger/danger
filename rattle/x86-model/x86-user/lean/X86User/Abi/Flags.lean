-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Interface

/-! Flags and commands of the calls that the kernel serves itself. -/

@[expose] public section
namespace X86.User.Linux

def has (flags flag : U64) : Bool := flags &&& flag != 0#64

def flagIf {n : Nat} (b : Bool) (flag : Bits n) : Bits n := if b then flag else 0#n

/-- The needed flags are set, and no others but optional ones. -/
def hasFlags (flags needed optional : U64) : Bool := flags &&& ~~~optional == needed

abbrev PROT_NONE : U64 := 0#64
abbrev PROT_READ : U64 := 0x1#64
abbrev PROT_WRITE : U64 := 0x2#64
abbrev PROT_EXEC : U64 := 0x4#64
abbrev PROT_SEM : U64 := 0x8#64
abbrev PROT_GROWSDOWN : U64 := 0x1000000#64
abbrev PROT_GROWSUP : U64 := 0x2000000#64

abbrev MAP_SHARED : U64 := 0x1#64
abbrev MAP_PRIVATE : U64 := 0x2#64
abbrev MAP_SHARED_VALIDATE : U64 := 0x3#64
abbrev MAP_DROPPABLE : U64 := 0x8#64
abbrev MAP_TYPE : U64 := 0xF#64
abbrev MAP_FIXED : U64 := 0x10#64
abbrev MAP_ANONYMOUS : U64 := 0x20#64
abbrev MAP_32BIT : U64 := 0x40#64
abbrev MAP_GROWSDOWN : U64 := 0x100#64
abbrev MAP_LOCKED : U64 := 0x2000#64
abbrev MAP_NORESERVE : U64 := 0x4000#64
abbrev MAP_POPULATE : U64 := 0x8000#64
abbrev MAP_NONBLOCK : U64 := 0x10000#64
abbrev MAP_HUGETLB : U64 := 0x40000#64
abbrev MAP_SYNC : U64 := 0x80000#64
abbrev MAP_FIXED_NOREPLACE : U64 := 0x100000#64
abbrev LEGACY_MAP_MASK : U64 := 0x7C07F9F3#64

abbrev SHM_RDONLY : U64 := 0x1000#64
abbrev SHM_RND : U64 := 0x2000#64
abbrev SHM_REMAP : U64 := 0x4000#64
abbrev SHM_EXEC : U64 := 0x8000#64

abbrev MREMAP_MAYMOVE : U64 := 0x1#64
abbrev MREMAP_FIXED : U64 := 0x2#64
abbrev MREMAP_DONTUNMAP : U64 := 0x4#64

abbrev MS_ASYNC : U64 := 0x1#64
abbrev MS_INVALIDATE : U64 := 0x2#64
abbrev MS_SYNC : U64 := 0x4#64

abbrev MLOCK_ONFAULT : Nat := 1
abbrev MCL_CURRENT : U64 := 0x1#64
abbrev MCL_FUTURE : U64 := 0x2#64
abbrev MCL_ONFAULT : U64 := 0x4#64

abbrev MADV_NORMAL : Nat := 0
abbrev MADV_RANDOM : Nat := 1
abbrev MADV_SEQUENTIAL : Nat := 2
abbrev MADV_WILLNEED : Nat := 3
abbrev MADV_DONTNEED : Nat := 4
abbrev MADV_FREE : Nat := 8
abbrev MADV_REMOVE : Nat := 9
abbrev MADV_DONTFORK : Nat := 10
abbrev MADV_DOFORK : Nat := 11
abbrev MADV_MERGEABLE : Nat := 12
abbrev MADV_UNMERGEABLE : Nat := 13
abbrev MADV_HUGEPAGE : Nat := 14
abbrev MADV_NOHUGEPAGE : Nat := 15
abbrev MADV_DONTDUMP : Nat := 16
abbrev MADV_DODUMP : Nat := 17
abbrev MADV_WIPEONFORK : Nat := 18
abbrev MADV_KEEPONFORK : Nat := 19
abbrev MADV_COLD : Nat := 20
abbrev MADV_PAGEOUT : Nat := 21
abbrev MADV_POPULATE_READ : Nat := 22
abbrev MADV_POPULATE_WRITE : Nat := 23
abbrev MADV_DONTNEED_LOCKED : Nat := 24
abbrev MADV_COLLAPSE : Nat := 25
abbrev MADV_HWPOISON : Nat := 100
abbrev MADV_SOFT_OFFLINE : Nat := 101
abbrev MADV_GUARD_INSTALL : Nat := 102
abbrev MADV_GUARD_REMOVE : Nat := 103

abbrev MEMBARRIER_CMD_QUERY : Nat := 0
abbrev MEMBARRIER_CMD_GLOBAL : Nat := 1
abbrev MEMBARRIER_CMD_GLOBAL_EXPEDITED : Nat := 2
abbrev MEMBARRIER_CMD_PRIVATE_EXPEDITED : Nat := 8
abbrev MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE : Nat := 32
abbrev MEMBARRIER_CMD_PRIVATE_EXPEDITED_RSEQ : Nat := 128
abbrev MEMBARRIER_CMD_GET_REGISTRATIONS : Nat := 512
abbrev MEMBARRIER_CMD_FLAG_CPU : Nat := 1

abbrev CLONE_NEWTIME : U64 := 0x80#64
abbrev CLONE_VM : U64 := 0x100#64
abbrev CLONE_FS : U64 := 0x200#64
abbrev CLONE_FILES : U64 := 0x400#64
abbrev CLONE_SIGHAND : U64 := 0x800#64
abbrev CLONE_PIDFD : U64 := 0x1000#64
abbrev CLONE_PTRACE : U64 := 0x2000#64
abbrev CLONE_VFORK : U64 := 0x4000#64
abbrev CLONE_PARENT : U64 := 0x8000#64
abbrev CLONE_THREAD : U64 := 0x10000#64
abbrev CLONE_NEWNS : U64 := 0x20000#64
abbrev CLONE_SYSVSEM : U64 := 0x40000#64
abbrev CLONE_SETTLS : U64 := 0x80000#64
abbrev CLONE_PARENT_SETTID : U64 := 0x100000#64
abbrev CLONE_CHILD_CLEARTID : U64 := 0x200000#64
abbrev CLONE_DETACHED : U64 := 0x400000#64
abbrev CLONE_UNTRACED : U64 := 0x800000#64
abbrev CLONE_CHILD_SETTID : U64 := 0x1000000#64
abbrev CLONE_NEWCGROUP : U64 := 0x2000000#64
abbrev CLONE_NEWUTS : U64 := 0x4000000#64
abbrev CLONE_NEWIPC : U64 := 0x8000000#64
abbrev CLONE_NEWUSER : U64 := 0x10000000#64
abbrev CLONE_NEWPID : U64 := 0x20000000#64
abbrev CLONE_NEWNET : U64 := 0x40000000#64
abbrev CLONE_IO : U64 := 0x80000000#64
abbrev CLONE_CLEAR_SIGHAND : U64 := 0x100000000#64
abbrev CLONE_INTO_CGROUP : U64 := 0x200000000#64
abbrev CSIGNAL : U64 := 0xFF#64
abbrev CLONE_ARGS_SIZE_VER0 : Nat := 64
abbrev CLONE_ARGS_SIZE_VER2 : Nat := 88

/-- -100 as an `int`. -/
abbrev AT_FDCWD : U64 := 0xFFFFFF9C#64
abbrev slash : Byte := 0x2F#8
abbrev AT_EXECVE_CHECK : U64 := 0x10000#64

abbrev PID_MAX_LIMIT : Nat := 2 ^ 22

/-- A number that a thread or process may have. -/
def isTaskId (id : U64) : Bool := 0 <ᵇ id.toNat && id.toNat <ᵇ PID_MAX_LIMIT

abbrev FUTEX_OP_SET : Nat := 0
abbrev FUTEX_OP_ADD : Nat := 1
abbrev FUTEX_OP_OR : Nat := 2
abbrev FUTEX_OP_ANDN : Nat := 3
abbrev FUTEX_OP_XOR : Nat := 4
abbrev FUTEX_OP_CMP_EQ : Nat := 0
abbrev FUTEX_OP_CMP_NE : Nat := 1
abbrev FUTEX_OP_CMP_LT : Nat := 2
abbrev FUTEX_OP_CMP_LE : Nat := 3
abbrev FUTEX_OP_CMP_GT : Nat := 4
abbrev FUTEX_OP_CMP_GE : Nat := 5

abbrev FUTEX_WAIT : Nat := 0
abbrev FUTEX_WAKE : Nat := 1
abbrev FUTEX_REQUEUE : Nat := 3
abbrev FUTEX_CMP_REQUEUE : Nat := 4
abbrev FUTEX_WAKE_OP : Nat := 5
abbrev FUTEX_LOCK_PI : Nat := 6
abbrev FUTEX_UNLOCK_PI : Nat := 7
abbrev FUTEX_TRYLOCK_PI : Nat := 8
abbrev FUTEX_WAIT_BITSET : Nat := 9
abbrev FUTEX_WAKE_BITSET : Nat := 10
abbrev FUTEX_WAIT_REQUEUE_PI : Nat := 11
abbrev FUTEX_CMP_REQUEUE_PI : Nat := 12
abbrev FUTEX_LOCK_PI2 : Nat := 13
abbrev FUTEX_CLOCK_REALTIME : Nat := 256
abbrev FUTEX_PRIVATE_FLAG : U64 := 128#64
abbrev FUTEX_BITSET_MATCH_ANY : Bits 32 := 0xFFFFFFFF#32
abbrev FUTEX2_SIZE_U32 : U64 := 2#64
abbrev FUTEX2_NUMA : U64 := 4#64
abbrev FUTEX2_MPOL : U64 := 8#64
abbrev FUTEX_WAITV_MAX : Nat := 128
abbrev ROBUST_LIST_LIMIT : Nat := 2048
abbrev CLOCK_AUX_LAST : Nat := 23

abbrev TIMER_ABSTIME : U64 := 0x1#64
abbrev GRND_NONBLOCK : U64 := 0x1#64
abbrev GRND_INSECURE : U64 := 0x4#64

/-- `O_CREAT` and `__O_TMPFILE`. -/
abbrev WILL_CREATE : U64 := 0x400040#64

abbrev CLOCK_REALTIME : Nat := 0
abbrev CLOCK_MONOTONIC : Nat := 1

abbrev RSEQ_FLAG_UNREGISTER : U64 := 0x1#64
abbrev RSEQ_CPU_ID_UNINITIALIZED : Nat := 0xFFFFFFFF

abbrev ARCH_SET_GS : Nat := 0x1001
abbrev ARCH_SET_FS : Nat := 0x1002
abbrev ARCH_GET_FS : Nat := 0x1003
abbrev ARCH_GET_GS : Nat := 0x1004
abbrev ARCH_GET_XCOMP_SUPP : Nat := 0x1021
abbrev ARCH_GET_XCOMP_PERM : Nat := 0x1022
abbrev ARCH_REQ_XCOMP_PERM : Nat := 0x1023
abbrev ARCH_SHSTK_STATUS : Nat := 0x5005

abbrev XFEATURE_XTILE_DATA : U64 := 18#64

/-- The leading hex digit of the codes of `arch_prctl` for registers and features, the vDSO, tagged
addresses and shadow stacks. -/
def archPrctlGroups : List Nat := [1, 2, 4, 5]

end X86.User.Linux
