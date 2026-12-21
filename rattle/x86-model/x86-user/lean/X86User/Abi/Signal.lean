-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Interface

/-! Signals, their causes, and the flags of handlers, with the kernel's values. -/

@[expose] public section

abbrev X86.User.Signo := Nat

namespace X86.User.Linux

abbrev SIGQUIT : Signo := 3
abbrev SIGILL : Signo := 4
abbrev SIGTRAP : Signo := 5
abbrev SIGABRT : Signo := 6
abbrev SIGBUS : Signo := 7
abbrev SIGFPE : Signo := 8
abbrev SIGKILL : Signo := 9
abbrev SIGSEGV : Signo := 11
abbrev SIGPIPE : Signo := 13
abbrev SIGCHLD : Signo := 17
abbrev SIGCONT : Signo := 18
abbrev SIGSTOP : Signo := 19
abbrev SIGTSTP : Signo := 20
abbrev SIGTTIN : Signo := 21
abbrev SIGTTOU : Signo := 22
abbrev SIGURG : Signo := 23
abbrev SIGXCPU : Signo := 24
abbrev SIGXFSZ : Signo := 25
abbrev SIGWINCH : Signo := 28
abbrev SIGSYS : Signo := 31
abbrev SIGRTMIN : Signo := 32
abbrev SIGRTMAX : Signo := 64

abbrev validSigno (signo : Signo) : Bool := 0 <ᵇ signo && signo ≤ᵇ SIGRTMAX

abbrev SI_USER : Bits 32 := 0#32
abbrev SI_QUEUE : Bits 32 := -1#32
abbrev SI_TIMER : Bits 32 := -2#32
abbrev SI_MESGQ : Bits 32 := -3#32
abbrev SI_ASYNCIO : Bits 32 := -4#32
abbrev SI_SIGIO : Bits 32 := -5#32
abbrev SI_TKILL : Bits 32 := -6#32
abbrev SI_DETHREAD : Bits 32 := -7#32
abbrev SI_ASYNCNL : Bits 32 := -60#32
abbrev SI_KERNEL : Bits 32 := 128#32
abbrev ILL_ILLOPC : Bits 32 := 1#32
abbrev ILL_ILLOPN : Bits 32 := 2#32
abbrev FPE_INTDIV : Bits 32 := 1#32
abbrev FPE_FLTDIV : Bits 32 := 3#32
abbrev FPE_FLTOVF : Bits 32 := 4#32
abbrev FPE_FLTUND : Bits 32 := 5#32
abbrev FPE_FLTRES : Bits 32 := 6#32
abbrev FPE_FLTINV : Bits 32 := 7#32
abbrev SEGV_MAPERR : Bits 32 := 1#32
abbrev SEGV_ACCERR : Bits 32 := 2#32
abbrev BUS_ADRALN : Bits 32 := 1#32
abbrev BUS_ADRERR : Bits 32 := 2#32
abbrev TRAP_TRACE : Bits 32 := 2#32
abbrev SYS_SECCOMP : Bits 32 := 1#32
abbrev NSIGPOLL : Nat := 6

abbrev SIG_DFL : U64 := 0#64
abbrev SIG_IGN : U64 := 1#64

abbrev SIG_BLOCK : Nat := 0
abbrev SIG_UNBLOCK : Nat := 1
abbrev SIG_SETMASK : Nat := 2

abbrev SA_NOCLDSTOP : U64 := 0x1#64
abbrev SA_NOCLDWAIT : U64 := 0x2#64
abbrev SA_SIGINFO : U64 := 0x4#64
abbrev SA_EXPOSE_TAGBITS : U64 := 0x800#64
abbrev SA_IMMUTABLE : U64 := 0x800000#64
abbrev SA_RESTORER : U64 := 0x4000000#64
abbrev SA_ONSTACK : U64 := 0x8000000#64
abbrev SA_RESTART : U64 := 0x10000000#64
abbrev SA_NODEFER : U64 := 0x40000000#64
abbrev SA_RESETHAND : U64 := 0x80000000#64

abbrev SS_ONSTACK : Bits 32 := 0x1#32
abbrev SS_DISABLE : Bits 32 := 0x2#32
abbrev SS_AUTODISARM : Bits 32 := 0x80000000#32
abbrev MINSIGSTKSZ : U64 := 2048#64
abbrev FP_XSTATE_MAGIC1 : Bits 32 := 0x46505853#32
abbrev FP_XSTATE_MAGIC2_SIZE : U64 := 4#64

/-- The size of `struct fregs_state`. -/
abbrev fregsBytes : U64 := 112#64

end X86.User.Linux
