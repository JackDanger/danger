// Modified by Anthropic, 2026-12-13

//! Adler-32 by blocks, whose sums are taken with no modulus.

#![total]

// The labels in the machine code.
ghost { from Rattle.checksum.specs.Labels use finish, lanes, singles, vectors };
ghost {
  from RattleAssembly.Mnemonics use
    add, at, byte, cmp, eax, ecx, esi, imm, inc, indexed, ja, jae, jmp, label, lea, machine_code,
    mov, movzx, r8, rax, rcx, rdi, rdx, ret, rsi, shl, valignd, vmovd, vmovdqu64, vpaddd,
    vpbroadcastd, vpbroadcastq, vpdpbusd, vpmovzxbw, vpmovzxdq, vpmovzxwd, vpmullq, vpslld, vpsubq,
    vpxord, vzeroupper, xmm0, xmm1, ymm0, zmm0, zmm1, zmm2, zmm3, zmm4, zmm5
};

const MODULUS: u64 = 65521;

/// With blocks this long, no sum passes 32 bits.
const BLOCK: usize = 4096;

/// The sums of eight rows of `width` bytes, added column by column so that the loop runs in vectors.
fn rows(bytes: &[u8], width: usize) -> (u32, u32)
    requires { (width ≤ 512) × (8 * width ≤ length bytes.now) }
    ensures first { result.0 ≡ specs.first (specs.byte bytes.now) (8 * width) }
    ensures second { result.1 ≡ specs.second (specs.byte bytes.now) (8 * width) }
    ensures small { (result.0 ≤ 255 * (8 * width)) × (result.1 ≤ 255 * 4096 * (8 * width)) }
{
    // A byte counts once in `all`, in `above` once for each row below it,
    // and in `left` once for each column from its own on.
    let (mut all, mut above, mut left) = (0, 0, 0);
    let mut i = 0;
    while i < width {
        let s0 = bytes[i] as u32;
        let s1 = s0 + bytes[width + i] as u32;
        let s2 = s1 + bytes[2 * width + i] as u32;
        let s3 = s2 + bytes[3 * width + i] as u32;
        let s4 = s3 + bytes[4 * width + i] as u32;
        let s5 = s4 + bytes[5 * width + i] as u32;
        let s6 = s5 + bytes[6 * width + i] as u32;
        let s7 = s6 + bytes[7 * width + i] as u32;
        all += s7;
        above += s0 + s1 + s2 + s3 + s4 + s5 + s6;
        left += s7 * (width - i) as u32;
        i += 1;
    }
    (all, width as u32 * above + left)
}

/// What the first `count` bytes add to each sum, where both were 0. The second sum is the high half.
asm fn block(bytes: &[u8], count: usize) -> u64
    requires short { count ≤ 4096 }
    requires within { count ≤ length bytes.now }
    ensures first { result % 2 ^ 32 ≡ specs.first (specs.byte bytes.now) count }
    ensures second { result / 2 ^ 32 ≡ specs.second (specs.byte bytes.now) count }
    for "x86-64-v4+vbmi2+vnni+vpopcntdq" {
        machine_code [
            -- `bytes` is at rdi, `count` is in rdx, and rax is the index. Lane k of zmm0 gets k.
            mov rax (imm 0x0706_0504_0302_0100),
            vpbroadcastq zmm0 rax,
            vpmovzxbw zmm0 ymm0,
            vpmovzxwd zmm0 ymm0,
            vpmovzxdq zmm0 ymm0,
            -- The bytes of zmm2 count down from 64, and those of zmm3 are 1.
            mov rax (imm 0x0808_0808_0808_0808),
            vpbroadcastq zmm1 rax,
            vpmullq zmm0 zmm0 zmm1,
            mov rax (imm 0x393a_3b3c_3d3e_3f40),
            vpbroadcastq zmm2 rax,
            vpsubq zmm2 zmm2 zmm0,
            mov rax (imm 0x0101_0101),
            vpbroadcastd zmm3 eax,
            -- The lanes of zmm0 add up to the first sum, and those of zmm1 to the second.
            vpxord zmm0 zmm0 zmm0,
            vpxord zmm1 zmm1 zmm1,
            mov rax (imm 0),

          label vectors,
            -- The second sum counts the earlier bytes 64 more times, and these 64 by zmm2.
            lea rcx (at rax 64),
            cmp rcx rdx,
            ja lanes,
            vmovdqu64 zmm4 (indexed rdi rax 1 0),
            vpslld zmm5 zmm0 6,
            vpdpbusd zmm5 zmm4 zmm2,
            vpaddd zmm1 zmm1 zmm5,
            vpxord zmm5 zmm5 zmm5,
            vpdpbusd zmm5 zmm4 zmm3,
            vpaddd zmm0 zmm0 zmm5,
            mov rax rcx,
            jmp vectors,

          label lanes,
            -- Add up the lanes, into rcx and rsi.
            valignd zmm4 zmm0 zmm0 8,
            valignd zmm5 zmm1 zmm1 8,
            vpaddd zmm0 zmm0 zmm4,
            vpaddd zmm1 zmm1 zmm5,
            valignd zmm4 zmm0 zmm0 4,
            valignd zmm5 zmm1 zmm1 4,
            vpaddd zmm0 zmm0 zmm4,
            vpaddd zmm1 zmm1 zmm5,
            valignd zmm4 zmm0 zmm0 2,
            valignd zmm5 zmm1 zmm1 2,
            vpaddd zmm0 zmm0 zmm4,
            vpaddd zmm1 zmm1 zmm5,
            valignd zmm4 zmm0 zmm0 1,
            valignd zmm5 zmm1 zmm1 1,
            vpaddd zmm0 zmm0 zmm4,
            vpaddd zmm1 zmm1 zmm5,
            vmovd ecx xmm0,
            vmovd esi xmm1,
            vzeroupper,

          label singles,
            -- The rest, byte by byte.
            cmp rax rdx,
            jae finish,
            movzx r8 (byte (indexed rdi rax 1 0)),
            add rcx r8,
            add rsi rcx,
            inc rax,
            jmp singles,

          label finish,
            -- Join the sums.
            shl rsi 32,
            lea rax (indexed rsi rcx 1 0),
            ret
        ]
    }
{
    let (a, b) = rows(bytes, count / 8);
    let (mut a, mut b, mut i) = (a as u64, b as u64, 8 * (count / 8));
    while i < count {
        a += bytes[i] as u64;
        b += a;
        i += 1;
    }
    b * (1 << 32) + a
}

pub fn adler32(bytes: &[u8]) -> u32
    ensures { result ≡ specs.adler32 bytes.now }
{
    let (mut a, mut b) = (1, 0);
    let mut rest = bytes;
    while !rest.is_empty() {
        let count = rest.len().min(BLOCK);
        let sums = block(rest, count);
        b = (b + count as u64 * a + sums / (1 << 32)) % MODULUS;
        a = (a + sums % (1 << 32)) % MODULUS;
        rest = &rest[count..];
    }
    (b * 65536 + a) as u32
}
