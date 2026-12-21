// Modified by Anthropic, 2026-12-14

//! Decimal digits, several for each division.

/// Room for three steps of eight digits, and then for a `u64`.
pub(crate) const ROOM: usize = 48;

/// The two digits of each number below 100.
const PAIRS: &[u8; 200] = b"\
    0001020304050607080910111213141516171819\
    2021222324252627282930313233343536373839\
    4041424344454647484950515253545556575859\
    6061626364656667686970717273747576777879\
    8081828384858687888990919293949596979899";

/// Writes the number before `end`, and returns where it starts.
#[inline]
pub(crate) fn spell(buffer: &mut [u8; ROOM], end: usize, number: u64) -> usize
    requires { (20 ≤ end) × (end ≤ 48) }
    ensures fits { result < end }
    ensures spells { drop result buffer.new ≡ specs.decimal.of_natural number ++ drop end buffer.old }
{
    let (mut start, mut rest) = (end, number);
    while rest >= 10_000 {
        put_four(buffer, start, rest % 10_000);
        rest /= 10_000;
        start -= 4;
    }
    if rest >= 100 {
        put_two(buffer, start, rest % 100);
        rest /= 100;
        start -= 2;
    }
    if rest >= 10 {
        put_two(buffer, start, rest);
        return start - 2;
    }
    buffer[start - 1] = b'0' + rest as u8;
    start - 1
}

/// Four digits before `end`, with zeros in front.
#[inline]
pub(crate) fn put_four(buffer: &mut [u8; ROOM], end: usize, number: u64)
    requires { (4 ≤ end) × (end ≤ 48) × number < 10000 }
    ensures {
        (front : ℕ) → 0 < front
          → specs.decimal.of_natural front ++ drop (end - 4) buffer.new
            ≡ specs.decimal.of_natural (front * 10000 + number) ++ drop end buffer.old
    }
{
    put_two(buffer, end, number % 100);
    put_two(buffer, end - 2, number / 100);
}

#[inline]
fn put_two(buffer: &mut [u8; ROOM], end: usize, number: u64)
    requires { (2 ≤ end) × (end ≤ 48) × number < 100 }
    ensures {
        drop (end - 2) buffer.new
          ≡ specs.decimal.digit (number / 10) ∷ specs.decimal.digit (number % 10) ∷ drop end buffer.old
    }
{
    let at = 2 * number as usize;
    buffer[end - 2] = PAIRS[at];
    buffer[end - 1] = PAIRS[at + 1];
}
