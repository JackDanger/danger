-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Interface

/-! The numbers of `wait4` and `waitid`. -/

@[expose] public section
namespace X86.User.Linux

abbrev WNOHANG : U64 := 0x1#64
/-- `WSTOPPED` in `waitid`. -/
abbrev WUNTRACED : U64 := 0x2#64
abbrev WEXITED : U64 := 0x4#64
abbrev WCONTINUED : U64 := 0x8#64
abbrev WNOWAIT : U64 := 0x1000000#64
abbrev WNOTHREAD : U64 := 0x20000000#64
abbrev WALL : U64 := 0x40000000#64
abbrev WCLONE : U64 := 0x80000000#64

abbrev P_ALL : Nat := 0
abbrev P_PID : Nat := 1
abbrev P_PGID : Nat := 2
abbrev P_PIDFD : Nat := 3

abbrev CLD_EXITED : Bits 32 := 1#32
abbrev CLD_KILLED : Bits 32 := 2#32
abbrev CLD_DUMPED : Bits 32 := 3#32
abbrev CLD_TRAPPED : Bits 32 := 4#32
abbrev CLD_STOPPED : Bits 32 := 5#32
abbrev CLD_CONTINUED : Bits 32 := 6#32

end X86.User.Linux
