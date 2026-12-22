-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Interface

/-! Numbers in ELF files, keys of the auxiliary vector, and other numbers of `execve`. -/

@[expose] public section
namespace X86.User

abbrev ET_EXEC : Nat := 2
abbrev ET_DYN : Nat := 3
abbrev EM_X86_64 : Nat := 62
abbrev PT_LOAD : Nat := 1
abbrev PT_DYNAMIC : Nat := 2
abbrev PT_INTERP : Nat := 3
abbrev PT_GNU_STACK : Nat := 0x6474E551
abbrev DT_NULL : Nat := 0
abbrev DT_HASH : Nat := 4
abbrev DT_STRTAB : Nat := 5
abbrev DT_SYMTAB : Nat := 6
abbrev DT_STRSZ : Nat := 10

abbrev AT_NULL : U64 := 0#64
abbrev AT_EXECFD : U64 := 2#64
abbrev AT_PHDR : U64 := 3#64
abbrev AT_PHENT : U64 := 4#64
abbrev AT_PHNUM : U64 := 5#64
abbrev AT_PAGESZ : U64 := 6#64
abbrev AT_BASE : U64 := 7#64
abbrev AT_FLAGS : U64 := 8#64
abbrev AT_ENTRY : U64 := 9#64
abbrev AT_UID : U64 := 11#64
abbrev AT_EUID : U64 := 12#64
abbrev AT_GID : U64 := 13#64
abbrev AT_EGID : U64 := 14#64
abbrev AT_PLATFORM : U64 := 15#64
abbrev AT_HWCAP : U64 := 16#64
abbrev AT_CLKTCK : U64 := 17#64
abbrev AT_SECURE : U64 := 23#64
abbrev AT_RANDOM : U64 := 25#64
abbrev AT_HWCAP2 : U64 := 26#64
abbrev AT_RSEQ_FEATURE_SIZE : U64 := 27#64
abbrev AT_RSEQ_ALIGN : U64 := 28#64
abbrev AT_EXECFN : U64 := 31#64
abbrev AT_SYSINFO_EHDR : U64 := 33#64
abbrev AT_MINSIGSTKSZ : U64 := 51#64

/-- The limit on the stack in secure mode. -/
abbrev STK_LIM : U64 := 0x800000#64
/-- Linux refuses a string this long in `argv` or `envp`. -/
abbrev MAX_ARG_STRLEN : Nat := 2 ^ 17
/-- Linux counts no more strings in either. -/
abbrev MAX_ARG_STRINGS : Nat := 0x7FFFFFFF
/-- The room for arguments under a small stack limit. -/
abbrev ARG_MAX : Nat := 2 ^ 17
abbrev PATH_MAX : Nat := 4096

/-- The selector for user code. -/
abbrev USER_CS : Bits 16 := 0x33#16
/-- The selector for its stack. -/
abbrev USER_DS : Bits 16 := 0x2B#16
abbrev X86_EFLAGS_IF : U64 := 0x200#64

end X86.User
