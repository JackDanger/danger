-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.ElfNumbers
public import X86User.Abi.Signal
public import X86User.Linux.External.Signature

/-! Checks that several rows share, or that need more than a word. -/

@[expose] public section
namespace X86.User.Linux
namespace Checks
open Check Param Extent

/-- The row covers any value without these bits. -/
def flagsBut (mask : Nat) : Param := flags (2 ^ 32 - 1 - mask)

/-- The word at `offset` counts parts of a second. -/
def fraction (offset parts : Nat) : Check := part offset 8 (range 0 (parts - 1))

def twice (check : Check) : Check := both check (part 16 16 check)

def outTime (parts : Nat) : Param := outChecked 16 (fraction 8 parts)

def timespec : Check := both (range 0 LONG_MAX) (fraction 8 (10 ^ 9))

/-- Linux does not read it again when it goes on after a stop. -/
def sleepTime : Param := checked timespec (perhaps (inStruct 16))

def itimerspec : Check := twice timespec

/-- Without `TIMER_ABSTIME`. -/
def relative : Param := flagsBut TIMER_ABSTIME.toNat

/-- A place in a file, which moves. -/
def position : Param := optional (inout (fixed 8))

def eventCount : Param := checked (range 1 EP_MAX_EVENTS) int

/-- Three bits, but not both `GRND_RANDOM` and `GRND_INSECURE`. -/
def randomFlags : Check := range 0 (GRND_NONBLOCK.toNat + GRND_INSECURE.toNat)

/-! ## Results and output -/

/-- Zero stands for none that the caller can see. -/
def processNumber : Check := range 0 (PID_MAX_LIMIT - 1)

/-- Two times. Their seconds may be negative. -/
def outTimes (parts : Nat) : Param := outChecked 32 (twice (fraction 8 parts))

def outUsage : Param := outChecked 144 (twice (fraction 8 (10 ^ 6)))

end Checks
end X86.User.Linux
