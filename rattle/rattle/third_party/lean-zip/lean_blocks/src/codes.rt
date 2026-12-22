// Modified by Anthropic, 2026-12-13

//! Codes from their lengths (RFC 1951, 3.2.2), with their bits in the order in which they are written.

use common::reversed_byte;

/// How many codes have each length, or `None` where one is longer than 15.
fn counted(lengths: &[u8]) -> Option<[u32; 16]>
    requires { length lengths.now ≤ types.tokens-NEAR }
    ensures { specs.IfSome result (specs.Counts lengths.now) }
{
    let mut counts = [0u32; 16];
    let mut v = lengths.len();
    'lengths: while v > 0 {
        v -= 1;
        let len = lengths[v] as usize;
        if len > 15 {
            return None;
        }
        counts[len] += 1;
    }
    counts[0] = 0;
    Some(counts)
}

/// The first code of each length, or `None` where the lengths are not those of a whole code,
/// or if that may be, of one code of one bit.
fn first_codes(lengths: &[u8], may_be_lone: bool) -> Option<[u32; 16]>
    requires { length lengths.now ≤ types.tokens-NEAR }
    ensures firsts { specs.IfSome result (specs.Firsts lengths.now) }
    ensures whole { specs.IfSome result (λ _. may_be_lone ≡ false → specs.whole lengths.now ≡ true) }
{
    let Some(counts) = counted(lengths) else {
        return None
    };
    let mut firsts = [0u32; 16];
    let mut len = 1;
    'lengths: while len < 16 {
        firsts[len] = (firsts[len - 1] + counts[len - 1]) * 2;
        len += 1;
    }
    let used = firsts[15] + counts[15];
    if used != 32768 && !(may_be_lone & (used == 16384) & (counts[1] == 1)) {
        return None;
    }
    Some(firsts)
}

#[inline(always)]
fn reversed(code: u32, len: usize) -> u16
    requires { (len ≤ 15) × (code < 2 ^ len) }
    ensures { specs.Says result len (specs.msb len code) }
{
    let code = code as usize;
    ((reversed_byte(code % 256) * 256 + reversed_byte(code / 256)) >> (16 - len)) as u16
}

/// Sets the code of each symbol, if the lengths will do.
pub(crate) fn assign(lengths: &[u8], may_be_lone: bool, codes: &mut [u16]) -> bool
    requires { (length lengths.now ≤ types.tokens-NEAR) × (length lengths.now ≤ length codes.old) }
    ensures assigns { result ≡ true → specs.Assigns lengths.now codes.new }
    ensures whole { result ≡ true → may_be_lone ≡ false → specs.whole lengths.now ≡ true }
{
    let Some(mut next) = first_codes(lengths, may_be_lone) else {
        return false
    };
    let mut v = 0;
    'symbols: while v < lengths.len() {
        let len = lengths[v] as usize;
        codes[v] = reversed(next[len], len);
        next[len] += (len > 0) as u32;
        v += 1;
    }
    true
}
