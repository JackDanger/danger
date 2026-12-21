-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Vdso
public import X86User.Linux.State
public import X86User.Machine.UserConfig

/-! A machine that runs Linux, as the process finds it. -/

@[expose] public section
namespace X86.User.Linux

structure Host extends config : UserConfig where
  settings : Settings
  /-- The vDSO, if Linux maps one. -/
  vdsoFile : Option Vdso

def Host.boot (h : Host) : Boot :=
  ⟨h.settings, h.la57, h.vdsoFile, if h.osxsave then h.xcr0.toBits else 0#64, h.fsgsbase⟩

def vdsoSymbol (image : File) (call : Sysno) : Option Nat :=
  (vdsoNames.lookup call).bind fun name => Elf.findSymbol image (vdsoPrefix ++ name)

/-- The first symbol of its name gives each entry, inside the image. No two calls share one. -/
def Vdso.valid (v : Vdso) : Bool :=
  pageBytes ≤ᵇ v.image.size && v.entries.all fun y =>
    vdsoSymbol v.image y.2 == some y.1 && y.1 <ᵇ v.image.size && v.entries.lookup y.1 == some y.2

/-- The hosts of which docs/CLAIM.md speaks. -/
structure Host.Valid (h : Host) (e : Evidence) : Prop where
  config : h.config.Valid e
  settings : h.settings.valid
  /-- Linux aligns mappings if CPUID shows this family. -/
  notFamily15h : ∀ j, (h.cfg.cpu j).vendor = .amd → Insn.AmdMsr.family (h.cfg.cpu j) ≠ 0x15
  vdso : h.vdsoFile.all Vdso.valid
  /-- Without RDTSC, no clock of the vDSO is listed. -/
  clocks : h.rdtsc = false → ∀ v y, h.vdsoFile = some v → y ∈ v.entries →
    y.2 = .getcpu ∨ y.2 = .getrandom

end X86.User.Linux
