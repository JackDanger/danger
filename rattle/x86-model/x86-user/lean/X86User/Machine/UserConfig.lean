-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Chip.Claim

/-! The processors a process runs on, and how the kernel has set them up. -/

@[expose] public section
namespace X86.User
open Insn

/-- Where `mask` has a one, the register agrees with `value`. -/
structure FixedBits where
  mask : Bits 64
  value : Bits 64

/-- A machine whose processors are numbered up to `lastCore`. -/
structure UserConfig where
  lastCore : Nat
  cfg : Config (lastCore + 1)
  /-- XSAVE and the registers that need it, such as those of AVX, may be used. -/
  osxsave : Bool
  /-- RDTSC and RDTSCP may be used. -/
  rdtsc : Bool
  /-- RDFSBASE and its relatives may be used. -/
  fsgsbase : Bool
  /-- Locking the bus may cause a debug trap. -/
  busLockDetect : Bool
  /-- Five-level paging is on. -/
  la57 : Bool
  /-- Linear-address-space separation may be on. -/
  lass : Bool
  /-- The GDT lies where Linux puts it, with its descriptors for user code. False says nothing. -/
  linuxGdt : Bool
  /-- The register files that are enabled. -/
  xcr0 : Xcr0
  /-- The bits of platform MSRs known not to change, such as the one that permits CPUID. -/
  fixedMsr : Bits 32 → Option FixedBits

/-- `v` may be read from the register. -/
def UserConfig.admitsMsr (h : UserConfig) (index : Bits 32) (v : Option (Bits 64)) : Bool :=
  (h.fixedMsr index).all fun x => v.any fun w => w &&& x.mask == x.value &&& x.mask

def UserConfig.Supports (h : UserConfig) (features : List Feature) : Prop :=
  ∀ j, features.all (h.cfg.cpu j).has

/-- The features that every processor must have. -/
def requiredFeatures : List Feature :=
  [.fpu, .cmov, .mmx, .fxsave, .sse, .sse2, .syscall, .nx, .pae]

/-- The parts of CPUID that report the vendor, features and the layout of saved registers. Leaf 1
counts without EAX and EBX and leaf 80000008H without WBNOINVD, which may differ between processors,
and leaf 14H only for PTWRITE. -/
def featureLeaves (cpu : CpuModel) (subleaf : Nat) : List CpuidResult :=
  { cpu.modelLeaf with eax := 0#32, ebx := 0#32 } :: cpu.addressLeaf.without .wbnoinvd ::
    ⟨0#32, Bits.ofBool 32 (cpu.reports .ptwrite), 0#32, 0#32⟩ ::
    [0, 7, 0xD, 0x12, 0x19, 0x1D, 0x1E, 0x24, 0x29, 0x80000000, 0x80000001, 0x8000000A,
     0x8000001F, 0x80000021].map (cpu.cpuid · subleaf)

/-- The model, and the type of core as Intel and AMD report it. -/
def coreType (cpu : CpuModel) : List (Bits 32) :=
  [cpu.modelLeaf.eax, (cpu.cpuid 0x1A 0).eax, (cpu.cpuid 0x80000026 0).ebx >>> 24]

/-- Switch `x` is off on processor `j`: the MSR is missing, or known to hold the other value. -/
def UserConfig.unrestricted (h : UserConfig) (j : Fin (h.lastCore + 1)) (x : MsrSwitch) : Bool :=
  let index := Bits.ofNat 32 x.reg
  (h.cfg.cpu j).lacksMsr index
    || (h.fixedMsr index).any fun y => y.mask.bit x.bit && y.value.bit x.bit != x.value

/-- Where the tile configuration ends in an XSAVE area. -/
abbrev tileConfigEnd : Nat := 2816

/-- The setup could be a real machine as Linux sets it up, with processors that look alike. -/
structure UserConfig.Valid (h : UserConfig) (e : Evidence) : Prop where
  config : h.cfg.Valid e
  features : h.Supports requiredFeatures
  homogeneous : ∀ j k subleaf,
    featureLeaves (h.cfg.cpu j) subleaf = featureLeaves (h.cfg.cpu k) subleaf
  /-- Cores of one type give the same `ChipResult`s. -/
  approximations : ∀ j k, coreType (h.cfg.cpu j) = coreType (h.cfg.cpu k) →
    (h.cfg.cpu j).result = (h.cfg.cpu k).result
  /-- User code may run CPUID and sees every leaf. -/
  cpuid : ∀ j, (.fewLeaves :: MsrSwitch.kernelOnlyCpuid).all (h.unrestricted j)
  osxsave : h.osxsave → h.Supports [.xsave] ∧ ∀ j, (h.xcr0.consistent && h.xcr0.sse &&
    Bits.subsetOf h.xcr0.toBits (h.cfg.cpu j).userComponents)
  noOsxsave : h.osxsave = false → (h.xcr0.x87 && !h.xcr0.pkru)
  fsgsbase : h.fsgsbase → h.Supports [.fsgsbase]
  la57 : h.la57 → h.Supports [.la57]
  lass : h.lass → h.Supports [.lass]
  pkru : h.xcr0.pkru → h.Supports [.pku]
  xfd : h.xcr0.tiledata → h.Supports [.xfd] ∧ ∀ j, (h.cfg.cpu j).disableable.bit 18
  /-- Only tile data comes after the tile configuration. -/
  saveArea : h.osxsave → ∀ j,
    XsaveFormat.standard.extent (h.cfg.cpu j) (h.xcr0.toBits &&& ~~~tileDataOnly) ≤ tileConfigEnd

/-- Where Linux has the table of interrupt gates (IDT). -/
def idtBase : Nat := 0xFFFFFE0000000000

/-- A table of segment descriptors (GDT) starts a later page in the 512 GiB from there. -/
def isGdtBase (a : Nat) : Bool := a % pageBytes == 0 && idtBase <ᵇ a && a <ᵇ idtBase + 2 ^ 39

/-- Protection, paging, caches, alignment checks and the floating-point unit are on. -/
abbrev userCr0 : Cr0 := .ofBits 0x80050033#64

/-- The value of XFD: tile data (component 18) is disabled for a thread that does not have it. -/
abbrev UserConfig.xfdValue (h : UserConfig) (hasTiles : Bool) : Bits 64 :=
  Bits.ofFlags 64 [(18, h.xcr0.tiledata && !hasTiles)]

/-- The kernel's registers while user code runs. Those not named may hold anything. -/
structure UserMode (h : UserConfig) (r : SystemRegs) : Prop where
  ring3 : r.cpl = 3#2
  cr0 : r.cr0 = userCr0
  longMode : (r.efer.lme && r.efer.lma && r.efer.nxe && r.cr4.pae)
  sse : (r.cr4.osfxsr && r.cr4.osxmmexcpt)
  osxsave : r.cr4.osxsave = h.osxsave
  xcr0 : r.xcr0 = h.xcr0 ∧ r.cr4.pke = h.xcr0.pkru
  xfd : ∃ hasTiles, r.xfd = h.xfdValue hasTiles
  tsd : r.cr4.tsd = !h.rdtsc
  fsgsbase : r.cr4.fsgsbase = h.fsgsbase
  busLockDetect : r.debug.debugCtl.bld → h.busLockDetect
  la57 : r.cr4.la57 = h.la57
  lass : r.cr4.lass → h.lass
  noPointerMasking : (r.cr3.lamU57 || r.cr3.lamU48 || r.efer.uaie) = false
  notGuest : r.virt.inGuest = false
  noBreakpoints : r.debug.dr7.enables = 0#8
  noBranchStep : r.debug.debugCtl.btf = false
  noCet : r.cet.user = .ofBits 0#64
  noExtensions : (r.cr4.pvi || r.cr4.kl || r.cr4.uintr || r.userMsrCtl.bit 0) = false
  /-- SMX, masking of kernel pointers and the guard on debug registers are off. -/
  noKernelSwitches : (r.cr4.smxe || r.cr4.lamSup || r.debug.dr7.gd) = false
  /-- The exit from a guest leaves a larger limit. -/
  idtr : (r.idtr.base == Bits.ofNat 64 idtBase && Bits.ule 0xFFF#16 r.idtr.limit)
  gdtr : h.linuxGdt → (isGdtBase r.gdtr.base.toNat && Bits.ule 0x37#16 r.gdtr.limit)
  syscall : (r.efer.sce && !r.cr4.fred)
  /-- SYSCALL jumps to an address in the kernel's half, and SYSENTER to another address. -/
  lstar : (r.lstar.field 47 17 == 0x1FFFF && r.lstar != r.sysenter.rip)

/-- `UserMode` for a thread that has tile data or not, if that is known. -/
abbrev ThreadMode (h : UserConfig) (hasTiles : Option Bool) (r : SystemRegs) : Prop :=
  UserMode h r ∧ hasTiles.all (r.xfd == h.xfdValue ·)

end X86.User
