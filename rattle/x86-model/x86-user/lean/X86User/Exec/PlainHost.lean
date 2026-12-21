-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Modified by Jack Danger for Danger, 2026
module

public import X86User.Linux.Host

/-! Processors with the features of x86-64-v3, numbered by the topology leaf. -/

@[expose] public section
namespace X86.User

def plainVendor : Evidence → Vendor
  | .measured family => if Vendor.amd.chips.contains family then .amd else .intel
  | .manual => .intel

def plainModel : Evidence → Bits 32
  | .measured family => family.signature
  | .manual => 0#32

def plainLeaves (e : Evidence) (id leaf subleaf : Nat) : CpuidResult :=
  let v := plainVendor e
  if leaf == 0 then ⟨0xD#32, v.signature, v.signatureEnd.slice 32 32, v.signatureEnd.slice 0 32⟩
  else if leaf == 1 then ⟨plainModel e, 0#32, 0x34D83203#32, 0x789A37D#32⟩
  else if leaf == 7 then
    let features := if v == .amd then 0x800128#32 else 0x802168#32
    ⟨0#32, if subleaf == 0 then features else 0#32, 0#32, 0#32⟩
  else if leaf == 0xB then ⟨0#32, if subleaf == 0 then 1#32 else 0#32, 0#32, Bits.ofNat 32 id⟩
  else if leaf == 0xD then
    if subleaf == 0 then ⟨7#32, 832#32, 832#32, 0#32⟩
    else if subleaf == 2 then ⟨256#32, 576#32, 0#32, 0#32⟩ else ⟨0#32, 0#32, 0#32, 0#32⟩
  else if leaf == 0x80000000 then ⟨0x80000008#32, 0#32, 0#32, 0#32⟩
  else if leaf == 0x80000001 then
    ⟨0#32, 0#32, if v == .amd then 0xA1#32 else 0x21#32, 0x20100800#32⟩
  else if leaf == 0x80000008 then ⟨0x3034#32, if v == .amd then 4#32 else 0#32, 0#32, 0#32⟩
  else ⟨0#32, 0#32, 0#32, 0#32⟩

def plainCpu (e : Evidence) (id : Nat) : CpuModel :=
  .asReported
    { vendor := plainVendor e, cpuid := plainLeaves e id
      result f n x := (e.knownResult f n x).getD 0#n
      lacksMsr _ := true, features _ := false, vmx := .absent }

def plainHost (lastCore : Nat) (e : Evidence) : Linux.Host where
  lastCore := lastCore
  cfg :=
    { cpu j := plainCpu e j.val, topology := ⟨(·.val), fun _ => 0⟩, msrScope _ := none
      ramPage page := page <ᵇ 2 ^ 40, profile := (plainCpu e 0).profile e }
  osxsave := true
  rdtsc := true
  fsgsbase := false
  busLockDetect := false
  la57 := false
  lass := false
  linuxGdt := true
  xcr0 :=
    { x87 := true, sse := true, avx := true, bndregs := false, bndcsr := false, opmask := false
      zmmHi256 := false, hi16Zmm := false, pkru := false, tilecfg := false, tiledata := false
      apx := false }
  fixedMsr _ := none
  settings := .usual lastCore
  vdsoFile := none

end X86.User
