// Modified by Anthropic, 2026-12-13

//! For each place, matches that are longer and longer.

use bytes::{extend_match, load16, load32};
use crate::{LONGEST, zeros};
use lean_blocks::distance_symbol;

/// A place keeps so many matches at most.
pub(crate) const SLOTS: usize = 8;

const REACH: usize = 32768;

/// So many places are linked before they are searched.
const PART: usize = 4096;

/// The last place for each hash of four bytes and of three, plus 65536, and the low 16 bits of the place before
/// each in its chain. A chain ends with a place that is `REACH` before, which is too far for any later place.
#[derive(Drop)]
pub(crate) struct Chains {
    fours: Vec<u32>,
    threes: Vec<u32>,
    earlier: Vec<u16>,
    ghost sized: { (65536 ≤ length fours) × (32768 ≤ length threes) × (65536 ≤ length earlier) },
}

#[inline(always)]
fn step(distance: usize, len: usize) -> u32
    requires { (1 ≤ distance) × (distance ≤ 32768) × (len ≤ 258) }
{
    (len + (distance - 1) * 1024 + distance_symbol(distance) * 0x200_0000) as u32
}

#[inline(always)]
fn word(data: &[u8], at: usize) -> u32
    requires { at + 3 ≤ length data.now }
{
    if data.len() - at > 3 {
        load32(data, at)
    } else {
        load16(data, at) as u32 | (data[at + 2] as u32) << 16
    }
}

/// Follows the links of a place. Returns how many matches it found, and the longest's length.
#[inline(always)]
fn walk(
    data: &[u8],
    at: usize,
    lead: u32,
    mut depth: usize,
    earlier: &[u16],
    found: &mut [u32],
) -> (usize, usize)
    requires { (at + 3 ≤ length data.now) × (65536 ≤ length earlier.now) × (8 ≤ length found.old) × (0 < depth) }
    ensures { (result.0 ≤ 8) × (result.1 ≤ 258) }
{
    let (reach, most) = (at.min(REACH), (data.len() - at).min(LONGEST));
    let (first, far, near) = (at - reach, (lead & 0xffff) as usize, (lead >> 16) as usize);
    let window = data.split_at(first).1;
    // A longer match has the bytes of `wanted` that `mask` shows at its place in `ends`.
    let (mut count, mut best, mut ends, mut wanted, mut mask) = (
        0,
        2,
        window,
        word(data, at),
        0xff_ffff,
    );
    if near < reach && (load32(window, reach - near - 1) ^ wanted) & mask == 0 {
        found[0] = step(near + 1, 3);
        (count, best, mask) = (1, 3, u32::MAX);
    }
    if far >= reach {
        return (count, best);
    }
    let (mut start, mut place) = (reach - far - 1, (at - far - 1) & 0xffff);
    'found: loop {
        let len = extend_match(window, reach, start, 0, most);
        if len > best {
            found[count] = step(reach - start, len);
            (count, best) = (count + 1, len);
            if len == most || count == SLOTS {
                return (count, best);
            }
            (ends, wanted, mask) = (
                window.split_at(len - 3).1,
                load32(data, at + len - 3),
                u32::MAX,
            );
        }
        'links: loop {
            place = earlier[place] as usize;
            start = place.wrapping_sub(first) & 0xffff;
            depth -= 1;
            if start >= reach || depth == 0 {
                return (count, best);
            }
            if (load32(ends, start) ^ wanted) & mask == 0 {
                break;
            }
        }
    }
}

impl Chains {
    pub(crate) fn new() -> Chains {
        Chains {
            fours: zeros(65536),
            threes: zeros(32768),
            earlier: zeros(65536),
        }
    }

    /// Notes a place for each lead, which says how far back the last places with its two hashes are, less 1.
    #[inline(never)]
    fn link(&mut self, data: &[u8], from: usize, leads: &mut [u32])
        requires { from + length leads.old + 2 ≤ length data.now }
    {
        let (fours, threes, earlier) = (
            self.fours.as_mut_slice(),
            self.threes.as_mut_slice(),
            self.earlier.as_mut_slice(),
        );
        let mut i = 0;
        'places: while i < leads.len() {
            let (word, place) = (
                word(data, from + i),
                ((from + i).wrapping_add(65536) & 0xffff_ffff) as u32,
            );
            let four = (word.wrapping_mul(0x1e35_a7bd) >> 16) as usize;
            let three = ((word & 0xff_ffff).wrapping_mul(2654435761) >> 17) as usize;
            let (far, near) = (
                place.wrapping_sub(fours[four]),
                place.wrapping_sub(threes[three]),
            );
            earlier[(place & 0xffff) as usize] = (place.wrapping_sub(far.min(REACH as u32))
                & 0xffff) as u16;
            leads[i] = far.wrapping_sub(1).min(0xffff) | near.wrapping_sub(1).min(0xffff) << 16;
            (fours[four], threes[three]) = (place, place);
            i += 1;
        }
    }

    /// Finds the matches of `len` places, and returns how many. It doesn't look within a match of `skip` bytes.
    #[inline(never)]
    pub(crate) fn search(
        &mut self,
        data: &[u8],
        from: usize,
        len: usize,
        depth: usize,
        skip: usize,
        leads: &mut [u32],
        found: &mut [u32],
        counts: &mut [u8],
    ) -> usize
        requires inside { (from + len ≤ length data.now) × (len ≤ types.REGION) × (0 < depth) × (0 < skip) }
        requires room { (len ≤ length leads.old) × (8 * len ≤ length found.old) × (len ≤ length counts.old) }
        ensures { result ≤ length found.old }
    {
        let (end, mut linked, mut i, mut used) = (
            len.min((data.len() - from).saturating_sub(2)),
            0,
            0,
            0,
        );
        counts.fill(0);
        'parts: while linked < end {
            let more = (end - linked).min(PART);
            self.link(
                data,
                from + linked,
                leads.split_at_mut(linked).1.split_at_mut(more).0,
            );
            linked += more;
            let earlier = self.earlier.as_slice();
            'places: while i < linked {
                let (count, best) = walk(
                    data,
                    from + i,
                    leads[i],
                    depth,
                    earlier,
                    found.split_at_mut(used).1,
                );
                counts[i] = count as u8;
                used += count;
                i += if best < skip { 1 } else { best };
            }
        }
        used
    }
}
