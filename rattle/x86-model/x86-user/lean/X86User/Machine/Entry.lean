-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.UserConfig

/-! What entering and leaving the kernel keeps, sets and loses. -/

@[expose] public section
namespace X86.User

def inBreakpointGate (la : Bits 64) : Bool := la.toNat / 16 == idtBase / 16 + 3

/-- INT3 and INT 3 read gate 3. In a space that does not grant it, they arrive as a page fault. -/
def readsBreakpointGate (la : Bits 64) (acc : Access) : Bool :=
  acc.privilege == .implicit && inBreakpointGate la

def atUserCodeEntry (la : Bits 64) : Bool := isGdtBase (la.toNat - 8 * 6)

/-- IRET to 64-bit user code reads descriptor 6, and arrives in the same way. -/
def readsUserCodeEntry (la : Bits 64) (acc : Access) : Bool :=
  acc.privilege == .implicit && atUserCodeEntry la

/-- The data segments are unusable, with zero selectors, which entering the kernel keeps. -/
def nullDataSegments (u : UserRegs) : Bool :=
  [u.ds, u.es, u.fs, u.gs].all fun s => s.selector.toBits == 0#16 && !(s.readable || s.isCode)

/-- No trap, delivery or interrupt shadow is pending. -/
def NothingPending (x : HiddenRegs) : Prop :=
  x = { HiddenRegs.initial with xrstorInfo := x.xrstorInfo, monitored := x.monitored }

/-- SYSCALL left the return address in RCX. Its switch to the kernel is undone. -/
def syscallContext (saved r : Regs) : UserRegs :=
  { r.user with
    rip := r.gpr.get .rcx, flags := saved.flags, cs := saved.cs, ss := saved.ss, ssp := saved.ssp
    systemFlags := { saved.systemFlags with rf := false } }

/-- What SYSCALL leaves. The tracker of branches may change. -/
structure SyscallEntry (saved r : Regs) : Prop where
  system : r.system = (Regs.withTracker { saved with cpl := ring0 } r.cet.kernel.tracker).system
  hidden : NothingPending r.hidden ∧ r.xrstorInfo = saved.xrstorInfo
  entry : r.rip = r.lstar
  code : r.cs = .flatCode64 { r.star.kernel with rpl := ring0 } ring0
  stack : r.ss = .flatData (r.star.kernel.plus 1#13) ring0
  data : nullDataSegments r.user
  /-- R11 holds the flags of user code, with RF clear. -/
  kept : r.gpr.get .r11 = Regs.rflags { saved with user := syscallContext saved r }
  flags : r.flags = .ofBits (r.gpr.get .r11 &&& ~~~r.fmask)
  systemFlags : r.systemFlags = .ofBits (r.gpr.get .r11 &&& ~~~r.fmask)

def clobberSegment (s : Segment) (v : Bits 128) : Segment :=
  { s with
    base := v.slice 0 64, limit := v.slice 64 32, dpl := v.slice 96 2, spareBits := v.slice 112 16 }

/-- After a stay in the kernel RF may be set, and the record of the last x87 instruction is lost. So
is what 64-bit user code cannot see: SSP and the hidden parts of SS and the data segments, but for
the bases of FS and GS. -/
def clobber (u : UserRegs) (v : Bits 896) : UserRegs :=
  { u with
    x87 := { u.x87 with
      lastIp := v.slice 0 64, lastData := v.slice 64 64
      lastOpcode := v.slice 192 11, lastCs := v.slice 208 16, lastDs := v.slice 224 16 }
    ssp := v.slice 128 64, ss := clobberSegment u.ss (v.slice 256 128)
    ds := clobberSegment u.ds (v.slice 384 128), es := clobberSegment u.es (v.slice 512 128)
    fs := { clobberSegment u.fs (v.slice 640 128) with base := u.fs.base }
    gs := { clobberSegment u.gs (v.slice 768 128) with base := u.gs.base }
    systemFlags.rf := u.systemFlags.rf || v.bit 240 }

end X86.User
