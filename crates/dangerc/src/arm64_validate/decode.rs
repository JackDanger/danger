//! AArch64 32-bit instruction word decoder for post-link validation.

/// Encoded system register ID for `TPIDR_EL0` (`op0=3, op1=3, CRn=13, CRm=0, op2=2`).
pub const SYSREG_TPIDR_EL0: u16 = 0xDE82;
/// Encoded system register ID for `FPCR` (`op0=3, op1=3, CRn=4, CRm=4, op2=0`).
pub const SYSREG_FPCR: u16 = 0xDA20;



#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BarrierDomain {
    Ish,
    Ishld,
    Ishst,
    Sy,
    Other(u8),
}

impl BarrierDomain {
    fn from_crm(crm: u8) -> Self {
        match crm {
            0x0B => BarrierDomain::Ish,
            0x09 => BarrierDomain::Ishld,
            0x0A => BarrierDomain::Ishst,
            0x0F => BarrierDomain::Sy,
            other => BarrierDomain::Other(other),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LseOp {
    Add,
    Clr,
    Eor,
    Set,
    Smax,
    Smin,
    Umax,
    Umin,
    Swp,
}

impl LseOp {
    pub fn mnemonic(self, acquire: bool, release: bool) -> &'static str {
        match (self, acquire, release) {
            (LseOp::Add, true, true) => "ldaddal",
            (LseOp::Add, true, false) => "ldadda",
            (LseOp::Add, false, true) => "ldaddl",
            (LseOp::Add, false, false) => "ldadd",
            (LseOp::Clr, true, true) => "ldclral",
            (LseOp::Clr, true, false) => "ldclra",
            (LseOp::Clr, false, true) => "ldclrl",
            (LseOp::Clr, false, false) => "ldclr",
            (LseOp::Eor, true, true) => "ldeoral",
            (LseOp::Eor, true, false) => "ldeora",
            (LseOp::Eor, false, true) => "ldeorl",
            (LseOp::Eor, false, false) => "ldeor",
            (LseOp::Set, true, true) => "ldsetal",
            (LseOp::Set, true, false) => "ldseta",
            (LseOp::Set, false, true) => "ldsetl",
            (LseOp::Set, false, false) => "ldset",
            (LseOp::Smax, true, true) => "ldsmaxal",
            (LseOp::Smax, true, false) => "ldsmaxa",
            (LseOp::Smax, false, true) => "ldsmaxl",
            (LseOp::Smax, false, false) => "ldsmax",
            (LseOp::Smin, true, true) => "ldsminal",
            (LseOp::Smin, true, false) => "ldsmina",
            (LseOp::Smin, false, true) => "ldsminl",
            (LseOp::Smin, false, false) => "ldsmin",
            (LseOp::Umax, true, true) => "ldumaxal",
            (LseOp::Umax, true, false) => "ldumaxa",
            (LseOp::Umax, false, true) => "ldumaxl",
            (LseOp::Umax, false, false) => "ldumax",
            (LseOp::Umin, true, true) => "lduminal",
            (LseOp::Umin, true, false) => "ldumina",
            (LseOp::Umin, false, true) => "lduminl",
            (LseOp::Umin, false, false) => "ldumin",
            (LseOp::Swp, true, true) => "swpal",
            (LseOp::Swp, true, false) => "swpa",
            (LseOp::Swp, false, true) => "swpl",
            (LseOp::Swp, false, false) => "swp",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodedInsn {
    // Atomics & barriers
    Ldar,
    Ldlar,
    Ldapr,
    Stlr,
    Stllr,
    Ldaxr,
    Stlxr,
    Ldxr,
    Stxr,
    LseRmw {
        op: LseOp,
        acquire: bool,
        release: bool,
    },
    Cas {
        acquire: bool,
        release: bool,
    },
    Dmb(BarrierDomain),
    Dsb(BarrierDomain),
    Isb,
    Svc(u16),
    // Control flow
    B {
        offset: i32,
    },
    Bl {
        offset: i32,
    },
    Blr {
        rn: u8,
    },
    Br {
        rn: u8,
    },
    Ret {
        rn: u8,
    },
    Cbz {
        rt: u8,
        offset: i32,
        non_zero: bool,
    },
    Tbz {
        rt: u8,
        bit: u8,
        offset: i32,
        non_zero: bool,
    },
    BCond {
        cond: u8,
        offset: i32,
    },
    BcCond {
        cond: u8,
        offset: i32,
    },
    // Stack frame / pair load-store
    Stp {
        rt: u8,
        rt2: u8,
        rn: u8,
        is_frame: bool,
    },
    Ldp {
        rt: u8,
        rt2: u8,
        rn: u8,
        is_frame: bool,
    },
    // Address & integer arithmetic
    Adr {
        rd: u8,
        is_page: bool,
        offset: i64,
    },
    AddSubImm {
        rd: u8,
        rn: u8,
        is_sub: bool,
        set_flags: bool,
        is_64: bool,
    },
    AddSubReg {
        rd: u8,
        rn: u8,
        rm: u8,
        is_sub: bool,
        set_flags: bool,
        is_64: bool,
    },
    // Traps & system register accesses
    Brk(u16),
    Hlt(u16),
    Mrs {
        sysreg: u16,
        rt: u8,
    },
    Msr {
        sysreg: u16,
        rt: u8,
    },
    Privileged(&'static str),
    // Plain memory & misc
    PlainLoad,
    PlainStore,
    FpLoad,
    FpStore,
    Nop,
    Other,
}

/// Decodes a single 32-bit little-endian AArch64 instruction word for atomic,
/// barrier, control-flow, stack-frame, address/arithmetic, trap, system
/// register, and plain-access classification.
pub fn decode_word(word: u32) -> DecodedInsn {
    if word == 0xD503_201F {
        return DecodedInsn::Nop;
    }
    // DMB <option>: 1101_0101_0000_0011_0011_CRm[3:0]_1011_1111
    if (word & 0xFFFF_F0FF) == 0xD503_30BF {
        let crm = ((word >> 8) & 0xF) as u8;
        return DecodedInsn::Dmb(BarrierDomain::from_crm(crm));
    }
    // DSB <option>: 1101_0101_0000_0011_0011_CRm[3:0]_1001_1111
    if (word & 0xFFFF_F0FF) == 0xD503_309F {
        let crm = ((word >> 8) & 0xF) as u8;
        return DecodedInsn::Dsb(BarrierDomain::from_crm(crm));
    }
    // ISB: 1101_0101_0000_0011_0011_CRm[3:0]_1101_1111
    if (word & 0xFFFF_F0FF) == 0xD503_30DF {
        return DecodedInsn::Isb;
    }
    // MRS Xt, <sysreg>: 1101_0101_0011_...
    if (word & 0xFFF0_0000) == 0xD530_0000 {
        let sysreg = ((word >> 5) & 0xFFFF) as u16;
        let rt = (word & 0x1F) as u8;
        return DecodedInsn::Mrs { sysreg, rt };
    }
    // MSR <sysreg>, Xt: 1101_0101_0001_...
    if (word & 0xFFF0_0000) == 0xD510_0000 {
        let sysreg = ((word >> 5) & 0xFFFF) as u16;
        let rt = (word & 0x1F) as u8;
        return DecodedInsn::Msr { sysreg, rt };
    }
    // MSR (immediate) <pstatefield>, #imm: 1101_0101_0000_0_op1_0100_CRm_op2_11111
    if (word & 0xFFF8_F01F) == 0xD500_401F {
        return DecodedInsn::Privileged("msr (immediate)");
    }
    // SVC #imm16: 1101_0100_000_imm16_00001
    if (word & 0xFFE0_001F) == 0xD400_0001 {
        let imm16 = ((word >> 5) & 0xFFFF) as u16;
        return DecodedInsn::Svc(imm16);
    }
    // HVC #imm16: 1101_0100_000_imm16_00010
    if (word & 0xFFE0_001F) == 0xD400_0002 {
        return DecodedInsn::Privileged("hvc");
    }
    // SMC #imm16: 1101_0100_000_imm16_00011
    if (word & 0xFFE0_001F) == 0xD400_0003 {
        return DecodedInsn::Privileged("smc");
    }
    // ERET / ERETAA / ERETAB: 1101_0110_1001_1111_0000_1_M_11111_11111
    if word == 0xD69F_03E0 || word == 0xD69F_0BFF || word == 0xD69F_0FFF {
        return DecodedInsn::Privileged("eret");
    }
    // SYS / SYSL / DRPS / DCPS1..3
    if (word & 0xFFF8_0000) == 0xD508_0000 {
        return DecodedInsn::Privileged("sys");
    }
    if (word & 0xFFF8_0000) == 0xD528_0000 {
        return DecodedInsn::Privileged("sysl");
    }
    if word == 0xD6BF_03E0 {
        return DecodedInsn::Privileged("drps");
    }
    if matches!(word & 0xFFE0_001F, 0xD4A0_0001..=0xD4A0_0003) {
        return DecodedInsn::Privileged("dcps");
    }
    // BRK #imm16: 1101_0100_001_imm16_00000
    if (word & 0xFFE0_001F) == 0xD420_0000 {
        let imm16 = ((word >> 5) & 0xFFFF) as u16;
        return DecodedInsn::Brk(imm16);
    }
    // HLT #imm16: 1101_0100_010_imm16_00000
    if (word & 0xFFE0_001F) == 0xD440_0000 {
        let imm16 = ((word >> 5) & 0xFFFF) as u16;
        return DecodedInsn::Hlt(imm16);
    }
    // BR Xn / BRAAZ / BRABZ / BRAA / BRAB
    if (word & 0xFFFF_FC1F) == 0xD61F_0000
        || (word & 0xFFFF_F81F) == 0xD61F_081F
        || (word & 0xFFFF_F800) == 0xD71F_0800
    {
        let rn = ((word >> 5) & 0x1F) as u8;
        return DecodedInsn::Br { rn };
    }
    // BLR Xn / BLRAAZ / BLRABZ / BLRAA / BLRAB
    if (word & 0xFFFF_FC1F) == 0xD63F_0000
        || (word & 0xFFFF_F81F) == 0xD63F_081F
        || (word & 0xFFFF_F800) == 0xD73F_0800
    {
        let rn = ((word >> 5) & 0x1F) as u8;
        return DecodedInsn::Blr { rn };
    }
    // RET {Xn} / RETAA / RETAB
    if (word & 0xFFFF_FC1F) == 0xD65F_0000 {
        let rn = ((word >> 5) & 0x1F) as u8;
        return DecodedInsn::Ret { rn };
    }
    if word == 0xD65F_0BFF || word == 0xD65F_0FFF {
        return DecodedInsn::Ret { rn: 30 };
    }
    // B imm26: 0001_01_imm26
    if (word & 0xFC00_0000) == 0x1400_0000 {
        let offset = ((word as i32) << 6) >> 4;
        return DecodedInsn::B { offset };
    }
    // BL imm26: 1001_01_imm26
    if (word & 0xFC00_0000) == 0x9400_0000 {
        let offset = ((word as i32) << 6) >> 4;
        return DecodedInsn::Bl { offset };
    }
    // B.cond imm19: 0101_0100_imm19_0_cond
    if (word & 0xFF00_0010) == 0x5400_0000 {
        let cond = (word & 0xF) as u8;
        let offset = (((word >> 5) & 0x7_FFFF) as i32) << 13 >> 11;
        return DecodedInsn::BCond { cond, offset };
    }
    // BC.cond imm19 (ARMv8.8): 0101_0100_imm19_1_cond
    if (word & 0xFF00_0010) == 0x5400_0010 {
        let cond = (word & 0xF) as u8;
        let offset = (((word >> 5) & 0x7_FFFF) as i32) << 13 >> 11;
        return DecodedInsn::BcCond { cond, offset };
    }
    // CBZ / CBNZ: sf 011010 op imm19 Rt
    if (word & 0x7E00_0000) == 0x3400_0000 {
        let non_zero = ((word >> 24) & 1) != 0;
        let rt = (word & 0x1F) as u8;
        let offset = (((word >> 5) & 0x7_FFFF) as i32) << 13 >> 11;
        return DecodedInsn::Cbz {
            rt,
            offset,
            non_zero,
        };
    }
    // TBZ / TBNZ: b5 011011 op b40 imm14 Rt
    if (word & 0x7E00_0000) == 0x3600_0000 {
        let non_zero = ((word >> 24) & 1) != 0;
        let bit = ((((word >> 31) & 1) << 5) | ((word >> 19) & 0x1F)) as u8;
        let rt = (word & 0x1F) as u8;
        let offset = (((word >> 5) & 0x3FFF) as i32) << 18 >> 16;
        return DecodedInsn::Tbz {
            rt,
            bit,
            offset,
            non_zero,
        };
    }
    // LDAR{,B,H}: size[31:30] 001000 1 1 0 11111 1 11111 Rn Rt
    if (word & 0x3FFF_FC00) == 0x08DF_FC00 {
        return DecodedInsn::Ldar;
    }
    // LDLAR{,B,H} (ARMv8.1 FEAT_LOR): size[31:30] 001000 1 1 0 11111 0 11111 Rn Rt
    if (word & 0x3FFF_FC00) == 0x08DF_7C00 {
        return DecodedInsn::Ldlar;
    }
    // STLR{,B,H}: size[31:30] 001000 1 0 0 11111 1 11111 Rn Rt
    if (word & 0x3FFF_FC00) == 0x089F_FC00 {
        return DecodedInsn::Stlr;
    }
    // STLLR{,B,H} (ARMv8.1 FEAT_LOR): size[31:30] 001000 1 0 0 11111 0 11111 Rn Rt
    if (word & 0x3FFF_FC00) == 0x089F_7C00 {
        return DecodedInsn::Stllr;
    }
    // LDAPR{,B,H} (ARMv8.3-RCPC): size[31:30] 111000 10 1 11111 1100 00 Rn Rt
    if (word & 0x3FFF_FC00) == 0x38BF_C000 {
        return DecodedInsn::Ldapr;
    }
    // LDAXR{,B,H} / LDAXP (acquire exclusive load / pair)
    if (word & 0x3FFF_FC00) == 0x085F_FC00 || (word & 0xBFFF_8000) == 0x887F_8000 {
        return DecodedInsn::Ldaxr;
    }
    // LDXR{,B,H} / LDXP (relaxed exclusive load / pair)
    if (word & 0x3FFF_FC00) == 0x085F_7C00 || (word & 0xBFFF_8000) == 0x887F_0000 {
        return DecodedInsn::Ldxr;
    }
    // STLXR{,B,H} / STLXP (release exclusive store / pair)
    if (word & 0x3FE0_FC00) == 0x0800_FC00 || (word & 0xBFE0_8000) == 0x8820_8000 {
        return DecodedInsn::Stlxr;
    }
    // STXR{,B,H} / STXP (relaxed exclusive store / pair)
    if (word & 0x3FE0_FC00) == 0x0800_7C00 || (word & 0xBFE0_8000) == 0x8820_0000 {
        return DecodedInsn::Stxr;
    }
    // CAS{,A,L,AL}{,B,H} (LSE): size 001000 1 L[22] 1 Rs o0[15] 11111 Rn Rt
    if (word & 0x3FA0_7C00) == 0x08A0_7C00 {
        let acquire = ((word >> 22) & 1) != 0;
        let release = ((word >> 15) & 1) != 0;
        return DecodedInsn::Cas { acquire, release };
    }
    // CASP{,A,L,AL} (LSE pair): 0 sz 001000 0 L[22] 1 Rs o0[15] 11111 Rn Rt
    if (word & 0xBFA0_7C00) == 0x0820_7C00 {
        let acquire = ((word >> 22) & 1) != 0;
        let release = ((word >> 15) & 1) != 0;
        return DecodedInsn::Cas { acquire, release };
    }
    // SWP{,A,L,AL}{,B,H} (LSE): size 111000 A[23] R[22] 1 Rs 1 000 00 Rn Rt
    if (word & 0x3F20_FC00) == 0x3820_8000 {
        let acquire = ((word >> 23) & 1) != 0;
        let release = ((word >> 22) & 1) != 0;
        return DecodedInsn::LseRmw {
            op: LseOp::Swp,
            acquire,
            release,
        };
    }
    // LD<op>{,A,L,AL}{,B,H} (LSE): size 111000 A[23] R[22] 1 Rs 0 opc[14:12] 00 Rn Rt
    if (word & 0x3F20_8C00) == 0x3820_0000 {
        let acquire = ((word >> 23) & 1) != 0;
        let release = ((word >> 22) & 1) != 0;
        let op = match (word >> 12) & 7 {
            0 => LseOp::Add,
            1 => LseOp::Clr,
            2 => LseOp::Eor,
            3 => LseOp::Set,
            4 => LseOp::Smax,
            5 => LseOp::Smin,
            6 => LseOp::Umax,
            _ => LseOp::Umin,
        };
        return DecodedInsn::LseRmw {
            op,
            acquire,
            release,
        };
    }
    // STP / LDP / LDNP / STNP (general-purpose, V=0):
    if ((word >> 26) & 0xF) == 0xA {
        let opc = (word >> 30) & 0x3;
        let mode = (word >> 23) & 0x7;
        let is_load = ((word >> 22) & 1) != 0;
        if mode == 0 && (opc == 0 || opc == 2) {
            return if is_load {
                DecodedInsn::PlainLoad
            } else {
                DecodedInsn::PlainStore
            };
        }
        if opc != 0x3 && (1..=3).contains(&mode) {
            let rt = (word & 0x1F) as u8;
            let rn = ((word >> 5) & 0x1F) as u8;
            let rt2 = ((word >> 10) & 0x1F) as u8;
            let is_frame = rn == 31 && ((rt == 29 && rt2 == 30) || (rt == 30 && rt2 == 29));
            return if is_load {
                DecodedInsn::Ldp {
                    rt,
                    rt2,
                    rn,
                    is_frame,
                }
            } else {
                DecodedInsn::Stp {
                    rt,
                    rt2,
                    rn,
                    is_frame,
                }
            };
        }
    }
    // SIMD/FP pair load/store (V=1).
    if ((word >> 26) & 0xF) == 0xB {
        let opc = (word >> 30) & 0x3;
        let mode = (word >> 23) & 0x7;
        if opc != 0x3 && mode <= 3 {
            let is_load = ((word >> 22) & 1) != 0;
            return if is_load {
                DecodedInsn::FpLoad
            } else {
                DecodedInsn::FpStore
            };
        }
    }
    // LDR (literal), integer (V=0) and SIMD/FP (V=1), excluding PRFM (literal).
    if (word & 0x3F00_0000) == 0x1800_0000 && ((word >> 30) & 0x3) != 0x3 {
        return DecodedInsn::PlainLoad;
    }
    if (word & 0x3F00_0000) == 0x1C00_0000 && ((word >> 30) & 0x3) != 0x3 {
        return DecodedInsn::FpLoad;
    }
    // Plain integer unsigned-offset LDR/STR (V=0, excluding PRFM size=3 opc=2).
    if (word & 0x3F00_0000) == 0x3900_0000 {
        let size = (word >> 30) & 0x3;
        let opc = (word >> 22) & 0x3;
        if !(size == 3 && opc == 2) {
            return if opc == 0 {
                DecodedInsn::PlainStore
            } else {
                DecodedInsn::PlainLoad
            };
        }
    }
    // FP/SIMD unsigned-offset LDR/STR (V=1).
    if (word & 0x3F00_0000) == 0x3D00_0000 {
        let size = (word >> 30) & 0x3;
        let opc = (word >> 22) & 0x3;
        if opc == 0 || (size == 0 && opc == 2) {
            return DecodedInsn::FpStore;
        }
        if opc == 1 || (size == 0 && opc == 3) {
            return DecodedInsn::FpLoad;
        }
    }
    // Plain integer unscaled (LDUR/STUR), LDTR/STTR, post-index, and pre-index (V=0, excluding PRFUM).
    if (word & 0x3F20_0000) == 0x3800_0000 {
        let size = (word >> 30) & 0x3;
        let opc = (word >> 22) & 0x3;
        if !(size == 3 && opc == 2) {
            return if opc == 0 {
                DecodedInsn::PlainStore
            } else {
                DecodedInsn::PlainLoad
            };
        }
    }
    // FP/SIMD unscaled, post-index, and pre-index loads/stores (V=1).
    if (word & 0x3F20_0000) == 0x3C00_0000 && ((word >> 10) & 0x3) != 0x2 {
        let size = (word >> 30) & 0x3;
        let opc = (word >> 22) & 0x3;
        if opc == 0 || (size == 0 && opc == 2) {
            return DecodedInsn::FpStore;
        }
        if opc == 1 || (size == 0 && opc == 3) {
            return DecodedInsn::FpLoad;
        }
    }
    // Plain integer register-offset LDR/STR (V=0, excluding PRFM).
    if (word & 0x3F20_0C00) == 0x3820_0800 {
        let size = (word >> 30) & 0x3;
        let opc = (word >> 22) & 0x3;
        if !(size == 3 && opc == 2) {
            return if opc == 0 {
                DecodedInsn::PlainStore
            } else {
                DecodedInsn::PlainLoad
            };
        }
    }
    // FP/SIMD register-offset loads/stores (V=1).
    if (word & 0x3F20_0C00) == 0x3C20_0800 {
        let size = (word >> 30) & 0x3;
        let opc = (word >> 22) & 0x3;
        if opc == 0 || (size == 0 && opc == 2) {
            return DecodedInsn::FpStore;
        }
        if opc == 1 || (size == 0 && opc == 3) {
            return DecodedInsn::FpLoad;
        }
    }
    // NEON structure loads/stores (LD1..LD4 / ST1..ST4), multiple and single/replicate.
    if (word & 0xBFBF_0000) == 0x0C00_0000
        || (word & 0xBFA0_0000) == 0x0C80_0000
        || (word & 0xBF9F_0000) == 0x0D00_0000
        || (word & 0xBF80_0000) == 0x0D80_0000
    {
        return if ((word >> 22) & 1) != 0 {
            DecodedInsn::FpLoad
        } else {
            DecodedInsn::FpStore
        };
    }
    // ADR / ADRP: op[31] immlo[30:29] 10000 immhi[23:5] Rd[4:0]
    if (word & 0x1F00_0000) == 0x1000_0000 {
        let is_page = (word >> 31) != 0;
        let immlo = ((word >> 29) & 0x3) as i64;
        let immhi = ((word >> 5) & 0x7_FFFF) as i64;
        let raw = ((immhi << 2) | immlo) << 43 >> 43;
        let offset = if is_page { raw << 12 } else { raw };
        let rd = (word & 0x1F) as u8;
        return DecodedInsn::Adr {
            rd,
            is_page,
            offset,
        };
    }
    // ADD / ADDS / SUB / SUBS (immediate): sf op S 100010 sh imm12 Rn Rd
    if (word & 0x1F80_0000) == 0x1100_0000 {
        let is_64 = (word >> 31) != 0;
        let is_sub = ((word >> 30) & 1) != 0;
        let set_flags = ((word >> 29) & 1) != 0;
        let rn = ((word >> 5) & 0x1F) as u8;
        let rd = (word & 0x1F) as u8;
        return DecodedInsn::AddSubImm {
            rd,
            rn,
            is_sub,
            set_flags,
            is_64,
        };
    }
    // ADD / ADDS / SUB / SUBS (shifted or extended register)
    if ((word & 0x1F20_0000) == 0x0B00_0000 && ((word >> 22) & 0x3) != 0x3)
        || (word & 0x1FE0_0000) == 0x0B20_0000
    {
        let is_64 = (word >> 31) != 0;
        let is_sub = ((word >> 30) & 1) != 0;
        let set_flags = ((word >> 29) & 1) != 0;
        let rm = ((word >> 16) & 0x1F) as u8;
        let rn = ((word >> 5) & 0x1F) as u8;
        let rd = (word & 0x1F) as u8;
        return DecodedInsn::AddSubReg {
            rd,
            rn,
            rm,
            is_sub,
            set_flags,
            is_64,
        };
    }
    DecodedInsn::Other
}
