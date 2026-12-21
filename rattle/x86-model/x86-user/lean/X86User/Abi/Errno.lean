-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Prelude

/-! Error numbers. -/

@[expose] public section

abbrev X86.User.Errno := Nat

namespace X86.User.Linux

abbrev EPERM : Errno := 1
abbrev ENOENT : Errno := 2
abbrev ESRCH : Errno := 3
abbrev EINTR : Errno := 4
abbrev EIO : Errno := 5
abbrev E2BIG : Errno := 7
abbrev EBADF : Errno := 9
abbrev ECHILD : Errno := 10
abbrev EAGAIN : Errno := 11
abbrev ENOMEM : Errno := 12
abbrev EACCES : Errno := 13
abbrev EFAULT : Errno := 14
abbrev EBUSY : Errno := 16
abbrev EEXIST : Errno := 17
abbrev EINVAL : Errno := 22
abbrev ENFILE : Errno := 23
abbrev EMFILE : Errno := 24
abbrev ENOSPC : Errno := 28
abbrev ESPIPE : Errno := 29
abbrev EDEADLK : Errno := 35
abbrev ENOSYS : Errno := 38
abbrev ELOOP : Errno := 40
abbrev ENOTSOCK : Errno := 88
abbrev EOPNOTSUPP : Errno := 95
abbrev ETIMEDOUT : Errno := 110

abbrev MAX_ERRNO : Errno := 4095

abbrev validErrno (number : Errno) : Bool := 0 <ᵇ number && number ≤ᵇ MAX_ERRNO

/-! Results of a call that a signal cuts short. It starts again if no handler runs. -/

/-- Also after a handler with `SA_RESTART`. -/
abbrev ERESTARTSYS : Errno := 512
/-- Also after any handler. -/
abbrev ERESTARTNOINTR : Errno := 513
abbrev ERESTARTNOHAND : Errno := 514
/-- It starts again as `restart_syscall`. -/
abbrev ERESTART_RESTARTBLOCK : Errno := 516

end X86.User.Linux
