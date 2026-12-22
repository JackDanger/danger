// Modified by Anthropic, 2026-12-13

//! An encoder of deflate streams that makes lean-zip's choices.

#![total]

mod profile;
mod samples;

use lean_blocks::{Cuts, store};
use lean_matches::{Effort, direct, greedy, lazy};
use profile::Profile;

/// The sizes from which an input is sampled, and from which the cheapest lazy search changes.
const LARGE: usize = 1 << 20;
const HUGE: usize = 1 << 22;

#[derive(Clone, Copy)]
enum Search {
    Direct,
    Greedy { depth: usize, cap: usize },
    Lazy(Effort),
}

fn effort(
    depth: usize,
    good: usize,
    nice: usize,
    lazy_depth: usize,
    has_threes: bool,
    steps: usize,
) -> Effort {
    Effort {
        depth,
        good,
        nice,
        lazy_depth,
        has_threes,
        steps,
    }
}

fn cheap_lazy(len: usize) -> Effort {
    let depth = if len < HUGE { 24 } else { 22 };
    effort(depth, 64, 65, depth / 4, false, 1)
}

/// What levels 1 to 8 do. From 3 to 5, a large input's profile may send it to another level's way.
fn plan(data: &[u8], level: u8) -> (Search, Cuts) {
    let len = data.len();
    let four = (
        Search::Greedy {
            depth: 16,
            cap: 128,
        },
        Cuts::Never,
    );
    let five = (
        Search::Lazy(cheap_lazy(len)),
        Cuts::IfSmaller(if len < HUGE { 512 } else { 2016 }),
    );
    match level {
        0..=1 => return (Search::Direct, Cuts::Never),
        2 => return (Search::Greedy { depth: 4, cap: 3 }, Cuts::Never),
        3 if len < LARGE => return (Search::Greedy { depth: 16, cap: 32 }, Cuts::Never),
        4 if len < LARGE => return four,
        5 if len < LARGE => return five,
        6 => return (
            Search::Lazy(effort(48, 64, 65, 6, samples::wants_threes(data), 1)),
            Cuts::IfSmaller(512),
        ),
        8 => return (
            Search::Lazy(effort(512, 259, 258, 256, samples::wants_threes(data), 1)),
            Cuts::IfSmaller(512),
        ),
        _ => {}
    }
    let profile = Profile::of(data);
    match (level, profile) {
        (7, _) | (5, Profile::Chain128Long | Profile::ThreesFast | Profile::Deep) => {
            (Search::Lazy(profile.effort(len)), profile.cuts(len))
        }
        (3, Profile::Shallow) => (Search::Greedy { depth: 8, cap: 8 }, Cuts::Never),
        (_, Profile::Chain96 | Profile::Chain64Probe8 | Profile::Shallow | Profile::ThreesBalanced)
        | (3, Profile::Chain64Probe16 | Profile::ThreesUniform) => (
            Search::Greedy { depth: 8, cap: 12 },
            Cuts::Never,
        ),
        (3, _) | (4, Profile::ThreesFast) => four,
        _ => five,
    }
}

fn encode(data: &[u8], level: u8, out: &mut [u8]) -> usize
    ensures { result ≤ length out.new → specs.Deflates data.now (take result out.new) }
{
    if level > 8 {
        let parsed = lean_optimal::parse(data, level == 9);
        return lazy(data, &effort(1024, 259, 258, 512, false, 1)).write_or(&parsed, out);
    }
    let (search, cuts) = plan(data, level);
    let tokens = match search {
        Search::Direct => direct(data),
        Search::Greedy { depth, cap } => greedy(data, depth, cap),
        Search::Lazy(effort) => lazy(data, &effort),
    };
    tokens.write(cuts, out)
}

/// Writes a stream for `data` at the start of `out`, and gives its length. `out` needs room for stored blocks, and
/// the rest of it may change. Level 0 only stores, and levels above 10 are the same as 10.
/// Data that doesn't compress is stored.
pub fn deflate(data: &[u8], level: u8, out: &mut [u8]) -> usize
    requires { specs.deflate_bound (length data.now) ≤ length out.old }
    ensures { specs.Deflated data.now out.new result }
{
    let level = if samples::seems_random(data) {
        0
    } else {
        level
    };
    if level > 0 {
        let len = encode(data, level, out);
        if len <= data.len() + 5 * (data.len() / 65535 + 1) {
            return len;
        }
    }
    store(data, out)
}
