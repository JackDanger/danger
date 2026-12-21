// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sixteen tokens at a time, in AVX-512.

use bytes::put;

// The labels in the machine code.
ghost { from Rattle.blocks.specs.Labels use bytes, finish, pairs, parts, turn, words };
ghost {
  from RattleAssembly.Mnemonics use
    add, at, cmp, eax, imm, indexed, ja, jmp, jne, k1, k2, k3, k4, kmovq, kortestq, kxorq, label,
    lea, machine_code, mov, popcnt, r10, r11, r8, r9, rax, rcx, rdi, rdx, ret, rsi, rsp, valignq,
    vmovdqu64, vmovsd, vpaddd, vpaddq, vpandd, vpandnq, vpandq, vpblendmw, vpbroadcastd,
    vpbroadcastq, vpbroadcastw, vpcmpnleud, vpcmpnleuq, vpcompressb, vpermq, vpermt2b, vpermt2w,
    vplzcntd, vpmovb2m, vpord, vporq, vpsllq, vpsllvd, vpsllvq, vpsrld, vpsrlq, vpsrlvd, vpsrlvq,
    vpsubd, vpsubq, vptestmw, vpxord, vzeroupper, xmm10, xmm11, zmm0, zmm1, zmm10, zmm11, zmm16,
    zmm17, zmm18, zmm19, zmm2, zmm20, zmm21, zmm22, zmm23, zmm24, zmm25, zmm26, zmm27, zmm3, zmm4,
    zmm5, zmm6, zmm7, zmm8
};

/// The codes of literals, then of distances and lengths, and then the counts of their extra bits.
/// A code has a one above it, and a missing code is 0.
pub(crate) const CODES: usize = 384;

/// Where a token's distance symbol plus 1, or 32 plus its length symbol, finds the code.
pub(crate) const MATCHES: usize = 256;

/// Where it finds the count of extra bits.
pub(crate) const EXTRAS: usize = 320;

/// The low `k` bits of `x` follow the piece's.
fn append(piece: (u64, u64), k: u64, x: u64) -> (u64, u64)
    requires { (piece.0 < 2 ^ piece.1) × (piece.1 + k < 64) }
    ensures is { (result.0, result.1) ≡ specs.append (piece.0, piece.1) k x }
    ensures fits { result.0 < 2 ^ result.1 }
{
    (x % (1 << k) * (1 << piece.1) + piece.0, piece.1 + k)
}

/// A token's bits and how many, if they are fewer than 32.
fn spelled(t: u32, codes: &[u16; CODES], symbols: &[u8; 256]) -> Option<(u64, u64)>
    ensures long { result ≡ None → 31 < (specs.spelled codes.now symbols.now t).1 }
    ensures short {
        specs.IfSome result (λ p. ((p.0, p.1) ≡ specs.spelled codes.now symbols.now t) × (p.1 ≤ 31) × (p.0 < 2 ^ p.1))
    }
{
    let (length, distance) = (
        (symbols[(t % 256) as usize] % 64) as usize,
        (t / 0x100_0000 % 64) as usize,
    );
    let (a, i) = if t % 512 < 256 {
        (codes[(t % 256) as usize], 0)
    } else {
        (codes[MATCHES + length], codes[EXTRAS + length])
    };
    let (b, k) = if t < 0x8000_0000 {
        (codes[MATCHES + distance], codes[EXTRAS + distance])
    } else {
        (codes[(t / 0x80_0000 % 256) as usize], 0)
    };
    let (n, m) = (
        (a as u32).leading_zeros() ^ 31,
        (b as u32).leading_zeros() ^ 31,
    );
    if n + i as u32 + (m + k as u32) > 31 {
        return None;
    }
    let first = append(append((0, 0), n as u64, a as u64), i as u64, t as u64);
    Some(append(
        append(first, m as u64, b as u64),
        k as u64,
        (t / 512) as u64,
    ))
}

/// Writes sixteen tokens a turn, while each takes fewer than 32 bits, each pair fits a word and the buffer has
/// room for 64 bytes. The cursor is a `Cursor`'s fields. Returns how many tokens it wrote.
pub(crate) asm fn put_wide(
    tokens: &[u32],
    codes: &[u16; CODES],
    symbols: &[u8; 256],
    buffer: &mut [u8],
    cursor: &mut [u64; 3],
) -> usize
    requires { specs.IsCursor buffer.old cursor.old }
    ensures {
        (result, buffer.new, cursor.new) ≡ specs.put_wide tokens.now codes.now symbols.now buffer.old cursor.old
    }
    for "x86-64-v4+vbmi2+vnni+vpopcntdq" {
        machine_code [
            -- `tokens` is at rdi, `codes` at rdx, `symbols` at rcx, `buffer` at r8 and `cursor` on the stack.
            -- rsi and r9 have the two slices' lengths. zmm16 to zmm18 test bits 6 to 8 of each 16.
            mov rax (imm 64),
            vpbroadcastw zmm16 eax,
            mov rax (imm 128),
            vpbroadcastw zmm17 eax,
            mov rax (imm 256),
            vpbroadcastw zmm18 eax,
            -- In lanes of 32 bits, zmm19 keeps the low half, and zmm20 and zmm21 have 31 and 32.
            mov rax (imm 0xffff),
            vpbroadcastd zmm19 eax,
            mov rax (imm 31),
            vpbroadcastd zmm20 eax,
            mov rax (imm 32),
            vpbroadcastd zmm21 eax,
            -- In lanes of 64, zmm22 keeps the low half, and zmm23 to zmm27 have 56, 7, 64, all ones and 0.
            mov rax (imm 0xffff_ffff),
            vpbroadcastq zmm22 rax,
            mov rax (imm 56),
            vpbroadcastq zmm23 rax,
            mov rax (imm 7),
            vpbroadcastq zmm24 rax,
            mov rax (imm 64),
            vpbroadcastq zmm25 rax,
            mov rax (imm 0xffff_ffff_ffff_ffff),
            vpbroadcastq zmm26 rax,
            mov rax (imm 0),
            vpbroadcastq zmm27 rax,
            -- k1 picks the upper half of each token.
            mov rax (imm 0xaaaa_aaaa),
            kmovq k1 rax,
            -- rax counts tokens, and r10 is the place in the buffer. Each lane of zmm10 has the bits that wait,
            -- at its top, and each lane of zmm11 has their count in its low three bits.
            mov r11 (at rsp 8),
            mov r10 (at r11 0),
            vpbroadcastq zmm10 (at r11 8),
            vpbroadcastq zmm11 (at r11 16),
            vpsubq zmm0 zmm25 zmm11,
            vpsllvq zmm10 zmm10 zmm0,
            mov rax (imm 0),

          label turn,
            -- Stop unless there are 16 tokens and room for 64 bytes. The next four labels only divide the proof.
            lea r11 (at rax 16),
            cmp r11 rsi,
            ja finish,
            lea r11 (at r10 64),
            cmp r11 r9,
            ja finish,

          label parts,
            -- Each half of a token looks up one part. zmm1 has the literals, and k4 says which halves are matches.
            -- k2 and k3 choose the quarter of a table.
            vmovdqu64 zmm0 (indexed rdi rax 4 0),
            vpsrld zmm1 zmm0 7,
            vpblendmw zmm1 k1 zmm0 zmm1,
            vptestmw k2 zmm1 zmm16,
            vptestmw k3 zmm1 zmm17,
            vptestmw k4 zmm1 zmm18,
            kxorq k4 k4 k1,
            -- The symbols of lengths and distances go to zmm6.
            vmovdqu64 zmm6 (at rcx 0),
            vpermt2b zmm6 zmm0 (at rcx 64),
            vmovdqu64 zmm7 (at rcx 128),
            vpermt2b zmm7 zmm0 (at rcx 192),
            vpblendmw zmm6 k3 zmm6 zmm7,
            vpsrld zmm7 zmm0 8,
            vpblendmw zmm6 k1 zmm6 zmm7,
            -- The codes of literals go to zmm2.
            vmovdqu64 zmm2 (at rdx 0),
            vpermt2w zmm2 zmm1 (at rdx 64),
            vmovdqu64 zmm3 (at rdx 128),
            vpermt2w zmm3 zmm1 (at rdx 192),
            vmovdqu64 zmm4 (at rdx 256),
            vpermt2w zmm4 zmm1 (at rdx 320),
            vmovdqu64 zmm5 (at rdx 384),
            vpermt2w zmm5 zmm1 (at rdx 448),
            vpblendmw zmm2 k2 zmm2 zmm3,
            vpblendmw zmm4 k2 zmm4 zmm5,
            vpblendmw zmm2 k3 zmm2 zmm4,
            -- The codes of both parts go to zmm2 and zmm3, and their counts of extra bits to zmm4 and zmm5.
            vmovdqu64 zmm3 (at rdx 512),
            vpermt2w zmm3 zmm6 (at rdx 576),
            vmovdqu64 zmm4 (at rdx 640),
            vpermt2w zmm4 zmm6 (at rdx 704),
            vpblendmw zmm2 k4 zmm2 zmm3,
            vpblendmw zmm4 k4 zmm27 zmm4,
            vpsrld zmm3 zmm2 16,
            vpandd zmm2 zmm2 zmm19,
            vpsrld zmm5 zmm4 16,
            vpandd zmm4 zmm4 zmm19,

          label pairs,
            -- The sizes of the codes go to zmm6 and zmm7.
            vplzcntd zmm6 zmm2,
            vplzcntd zmm7 zmm3,
            vpxord zmm6 zmm6 zmm20,
            vpxord zmm7 zmm7 zmm20,
            -- A token's four fields enter zmm1 at the top, and each pushes the earlier ones down.
            vpsubd zmm8 zmm21 zmm6,
            vpsllvd zmm1 zmm2 zmm8,
            vpsubd zmm8 zmm21 zmm4,
            vpsllvd zmm8 zmm0 zmm8,
            vpsrlvd zmm1 zmm1 zmm4,
            vpord zmm1 zmm1 zmm8,
            vpsubd zmm8 zmm21 zmm7,
            vpsllvd zmm8 zmm3 zmm8,
            vpsrlvd zmm1 zmm1 zmm7,
            vpord zmm1 zmm1 zmm8,
            vpsrld zmm0 zmm0 9,
            vpsubd zmm8 zmm21 zmm5,
            vpsllvd zmm8 zmm0 zmm8,
            vpsrlvd zmm1 zmm1 zmm5,
            vpord zmm1 zmm1 zmm8,
            -- Count the bits of each token in zmm6 and of each pair in zmm2, and stop if they are too many.
            vpaddd zmm6 zmm6 zmm4,
            vpaddd zmm7 zmm7 zmm5,
            vpaddd zmm6 zmm6 zmm7,
            vpsrlq zmm7 zmm6 32,
            vpandq zmm2 zmm6 zmm22,
            vpaddq zmm2 zmm2 zmm7,
            vpcmpnleud k2 zmm6 zmm20,
            vpcmpnleuq k3 zmm2 zmm23,
            kortestq k2 k3,
            jne finish,
            -- Join the two tokens of each pair.
            vpsllq zmm3 zmm1 32,
            vpsrlvq zmm3 zmm3 zmm7,
            vpandnq zmm1 zmm22 zmm1,
            vporq zmm1 zmm1 zmm3,

          label words,
            -- Each lane takes in the pairs before it: one, two and then four. zmm4 counts the bits.
            valignq zmm3 zmm1 zmm27 7,
            vpsrlvq zmm3 zmm3 zmm2,
            vporq zmm1 zmm1 zmm3,
            valignq zmm3 zmm2 zmm27 7,
            vpaddq zmm4 zmm2 zmm3,
            valignq zmm3 zmm1 zmm27 6,
            vpsrlvq zmm3 zmm3 zmm4,
            vporq zmm1 zmm1 zmm3,
            valignq zmm3 zmm4 zmm27 6,
            vpaddq zmm4 zmm4 zmm3,
            valignq zmm3 zmm1 zmm27 4,
            vpsrlvq zmm3 zmm3 zmm4,
            vporq zmm1 zmm1 zmm3,
            valignq zmm3 zmm4 zmm27 4,
            vpaddq zmm4 zmm4 zmm3,
            vpsrlvq zmm10 zmm10 zmm4,
            vporq zmm1 zmm1 zmm10,
            -- A lane keeps its pair and the bits that wait before it. The last lane's wait for the next turn.
            vpsubq zmm4 zmm4 zmm2,
            vpaddq zmm4 zmm4 zmm11,
            vpandq zmm4 zmm4 zmm24,
            vpaddq zmm4 zmm4 zmm2,
            vpermq zmm10 zmm24 zmm1,
            vpermq zmm11 zmm24 zmm4,
            vpsubq zmm4 zmm25 zmm4,
            vpsrlvq zmm1 zmm1 zmm4,

          label bytes,
            -- Store the whole bytes of each lane, side by side.
            vpsrlvq zmm4 zmm26 zmm4,
            vpmovb2m k2 zmm4,
            vpcompressb zmm1 k2 zmm1,
            vmovdqu64 (indexed r8 r10 1 0) zmm1,
            kmovq r11 k2,
            popcnt r11 r11,
            add r10 r11,
            add rax (imm 16),
            jmp turn,

          label finish,
            -- Write the cursor back.
            mov r11 (at rsp 8),
            mov (at r11 0) r10,
            vpandq zmm11 zmm11 zmm24,
            vpsubq zmm0 zmm25 zmm11,
            vpsrlvq zmm10 zmm10 zmm0,
            vmovsd (at r11 8) xmm10,
            vmovsd (at r11 16) xmm11,
            vzeroupper,
            ret
        ]
    }
{
    let mut i = 0;
    'turns: while tokens.len() - i >= 16 && buffer.len() - cursor[0] as usize >= 64 {
        let (mut bytes, mut whole, mut word, mut count) = ([0u8; 64], 0, cursor[1], cursor[2]);
        let mut k = 0;
        'pairs: while k < 8 {
            let Some(low) = spelled(tokens[i + 2 * k], codes, symbols) else {
                return i
            };
            let Some(high) = spelled(tokens[i + 2 * k + 1], codes, symbols) else {
                return i
            };
            let (pair, n) = append(low, high.1, high.0);
            if n > 56 {
                return i;
            }
            (word, count) = append((word, count), n, pair);
            'bytes: while count >= 8 {
                bytes[whole] = (word % 256) as u8;
                (whole, word, count) = (whole + 1, word / 256, count - 8);
            }
            k += 1;
        }
        put(buffer, cursor[0] as usize, &bytes);
        *cursor = [cursor[0] + whole as u64, word, count];
        i += 16;
    }
    i
}
