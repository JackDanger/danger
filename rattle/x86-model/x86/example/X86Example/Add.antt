-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- One instruction: its meaning, and its bytes.
use X86.Base.Size.{Size}
use X86.Base.Table
use X86.Config.Config.{CpuModel}
use X86.Decode.Encodable.{decodeBytes}
use X86.Encode.Encoder.{encode}
use X86.Encode.Portable.{baseline}
use X86.Init.{[], addBits, refl, some, ◌#◌, ◌+◌, ◌∷◌, ◌≡◌}
use X86.Insn.Instr.{dispatch}
use X86.Machine.Prog.Prog.{ret}
use X86.Proofs.Encode.Address.{zext_self}
use X86.Proofs.Encode.RoundTrip.{encodeDecodes}
use X86.State.Mode.{Mode}
use X86.State.Regs.{Regs}
use X86.State.Regs.Gpr.{rax, rcx}
use X86.Syntax.General.{AluOp, Arithmetic, FlagEffect}
use X86.Syntax.Instr.{Instr}
use X86.Syntax.Operand.{RegMemImm, RmwOperands}
use X86.Syntax.Operand.Ndd.{inPlace}
use X86.Syntax.Operand.Reg.{low}

-- `add rax, rcx`
abbrev add : Instr
add = Instr.arithmetic (
    Arithmetic.alu AluOp.add Size.b64
      (inPlace (RmwOperands.reg (low rax) (RegMemImm.reg (low rcx)))) FlagEffect.set)

-- `add` runs from registers `r`, with RIP already past its three bytes.
add_rax : (c : CpuModel) (r : Regs)
    → (t : Regs) × (dispatch add (record { cpu = c; start = r }) (record r { rip = r.rip + 3 # 64 })
        ≡ ret (tt, t))
      × (Table.get t.gpr rax ≡ Table.get r.gpr rax + Table.get r.gpr rcx)
unfolding X86.Proofs.Unfold.all
add_rax c r = (_, refl,
    λ i.
      zext_self 64 (zext_self 64 (Table.get r.gpr rax) i + zext_self 64 (Table.get r.gpr rcx) i) i)

add_encodes : encode (baseline Mode.long64 []) add ≡ some [ 0x48 # 8, 0x01 # 8, 0xC8 # 8 ]
unfolding X86.Proofs.Unfold.all
add_encodes = refl

add_decodes : decodeBytes (baseline Mode.long64 []) [ 0x48 # 8, 0x01 # 8, 0xC8 # 8 ] ≡ some add
add_decodes = encodeDecodes _ _ _ add_encodes
