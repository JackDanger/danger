// Modified by Anthropic, 2026-12-13

//! What steps cost, and the cheapest ones.

use crate::LONGEST;
use lean_blocks::{ALL, NEAR, distance_extra, length_extra, length_symbol};

#[derive(Drop)]
pub(crate) struct Prices {
    literals: [u64; 256],
    /// With the length.
    lengths: [u64; 512],
    distances: [u64; 32],
    /// The least length of each symbol, to which a match may be shortened, and how many are below each length.
    cuts: [u64; 32],
    below: [u8; 513],
    /// Of a byte after the region.
    average: u64,
}

fn price(code: u8, extra: usize) -> u64
    requires { extra ≤ 13 }
{
    (if code == 0 { 15 } else { code as u64 } + extra as u64) << 32
}

#[inline(always)]
fn least(a: u64, b: u64) -> u64 {
    if b < a { b } else { a }
}

impl Prices {
    pub(crate) fn new(codes: &[u8; ALL]) -> Prices {
        let (mut literals, mut lengths, mut distances) = ([0; 256], [0; 512], [0; 32]);
        let (mut cuts, mut below, mut sum) = ([0; 32], [0; 513], 255u64);
        let mut i = 0;
        'literals: while i < 256 {
            literals[i] = price(codes[i], 0);
            sum = sum.wrapping_add(literals[i] >> 32);
            i += 1;
        }
        i = LONGEST;
        'lengths: while i >= 3 {
            let symbol = length_symbol(i);
            lengths[i] = price(codes[257 + symbol], length_extra(symbol)) | i as u64;
            cuts[symbol] = lengths[i] | 512;
            below[i + 1] = symbol as u8 + 1;
            i -= 1;
        }
        i = 0;
        'distances: while i < 30 {
            distances[i] = price(codes[NEAR + i], distance_extra(i));
            i += 1;
        }
        Prices {
            literals,
            lengths,
            distances,
            cuts,
            below,
            average: sum >> 8 << 32,
        }
    }

    pub(crate) fn fixed() -> Prices {
        let mut codes = [8; ALL];
        codes[144..256].fill(9);
        codes[256..280].fill(7);
        codes[NEAR..].fill(5);
        Prices::new(&codes)
    }

    /// Chooses a step for each place. Its matches follow those of the place before, and `counts` says how many.
    #[inline(always)]
    fn plan(
        &self,
        region: &[u8],
        matches: &[u32],
        counts: &[u8],
        may_cut: bool,
        costs: &mut [u64],
        steps: &mut [u32],
    )
        requires { specs.Sized region.now counts.now costs.old steps.old }
    {
        let (mut i, mut end, mut rest) = (region.len(), matches.len(), 0u64);
        let (after, mut ahead) = (costs.split_at_mut(i).1, 0);
        'after: while ahead <= LONGEST {
            after[ahead] = self.average.wrapping_mul(ahead as u64);
            ahead += 1;
        }
        'places: while i > 0 {
            i -= 1;
            let start = end - end.min(counts[i] as usize);
            let (later, mut best, mut next, mut cut) = (costs.split_at(i).1, u64::MAX, start, 0);
            'matches: while next < end {
                let step = matches[next];
                let len = (step & 511) as usize;
                let mut cost = later[len].wrapping_add(self.lengths[len]);
                if may_cut {
                    let cuts = (self.below[len] & 31) as usize;
                    'cuts: while cut < cuts {
                        cost = least(
                            cost,
                            later[(self.cuts[cut] & 511) as usize].wrapping_add(self.cuts[cut]),
                        );
                        cut += 1;
                    }
                    cut = self.below[len + 1] as usize;
                }
                let far = self.distances[(step >> 25 & 31) as usize] | (step & !511) as u64;
                best = least(best, cost.wrapping_add(far));
                next += 1;
            }
            best = least(best, rest.wrapping_add(self.literals[region[i] as usize]));
            let step = best & 0xffff_ffff;
            (rest, end) = (best ^ step, start);
            costs[i] = rest;
            steps[i] = step as u32;
        }
    }

    #[inline(never)]
    pub(crate) fn plan_whole(
        &self,
        region: &[u8],
        matches: &[u32],
        counts: &[u8],
        costs: &mut [u64],
        steps: &mut [u32],
    )
        requires { specs.Sized region.now counts.now costs.old steps.old }
    {
        self.plan(region, matches, counts, false, costs, steps)
    }

    #[inline(never)]
    pub(crate) fn plan_any(
        &self,
        region: &[u8],
        matches: &[u32],
        counts: &[u8],
        costs: &mut [u64],
        steps: &mut [u32],
    )
        requires { specs.Sized region.now counts.now costs.old steps.old }
    {
        self.plan(region, matches, counts, true, costs, steps)
    }
}
