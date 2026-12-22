// Modified by Anthropic, 2026-12-13

//! The kinds of input that level 7 tells apart.

use crate::samples::{distinct, repeats};
use crate::{LARGE, cheap_lazy, effort};
use lean_blocks::Cuts;
use lean_matches::Effort;

#[derive(Clone, Copy)]
pub(crate) enum Profile {
    Shallow,
    ThreesFast,
    ThreesBalanced,
    ThreesUniform,
    Chain64Probe8,
    Chain64Probe16,
    Chain96,
    Chain128Probe16,
    Chain128Probe32,
    Chain128Long,
    Deep,
}

impl Profile {
    pub(crate) fn of(data: &[u8]) -> Profile {
        if data.len() < LARGE {
            return match (data.len() < 65536, repeats(data)) {
                (true, 0..=7) => Profile::Chain64Probe16,
                (true, _) => Profile::ThreesFast,
                (false, 3..=9) => Profile::Chain64Probe8,
                (false, 0..=55) => Profile::Shallow,
                (false, _) => Profile::Chain128Probe16,
            };
        }
        match distinct(data) {
            (_, _, 950..) => Profile::ThreesFast,
            (_, _, 700..) => Profile::ThreesBalanced,
            (380.., _, 0..=449) => Profile::ThreesUniform,
            (0..=479, 500.., 600..) => Profile::Shallow,
            (_, _, 0..=140) => Profile::Chain128Long,
            (_, 0..=220, _) => Profile::Deep,
            (130.., 0..=300, _) => Profile::Chain128Probe16,
            (0..=79, 315.., _) => Profile::Chain64Probe16,
            (0..=79, _, _) => Profile::Chain64Probe8,
            (_, 0..=544, _) => Profile::Chain128Probe32,
            _ => Profile::Chain96,
        }
    }

    pub(crate) fn effort(self, len: usize) -> Effort {
        match self {
            Profile::Shallow => cheap_lazy(len),
            Profile::ThreesFast => effort(64, 64, 65, 8, true, 1),
            Profile::ThreesBalanced | Profile::ThreesUniform => effort(64, 259, 65, 32, true, 4),
            Profile::Chain64Probe8 => effort(64, 259, 65, 8, false, 1),
            Profile::Chain64Probe16 => effort(64, 259, 65, 16, false, 2),
            Profile::Chain96 => effort(96, 259, 65, 16, false, 2),
            Profile::Chain128Probe16 => effort(128, 259, 65, 16, false, 2),
            Profile::Chain128Probe32 => effort(128, 259, 65, 32, false, 4),
            Profile::Chain128Long => effort(128, 259, 258, 32, false, 4),
            Profile::Deep => effort(512, 259, 258, 256, false, 1),
        }
    }

    pub(crate) fn cuts(self, len: usize) -> Cuts {
        let is_large = len >= LARGE;
        let apart = match (self, len / 1024) {
            (Profile::Shallow, 384..=447) | (Profile::Chain96 | Profile::Chain128Long, _) => 4096,
            (Profile::Shallow, 448..=511) => 1024,
            (Profile::ThreesFast | Profile::Chain64Probe16, _) if is_large => 1024,
            (Profile::ThreesBalanced, _) if len < 7_000_000 => 1024,
            (Profile::Chain128Probe16, _) if !is_large => 4096,
            _ => 512,
        };
        match self {
            Profile::Shallow | Profile::Chain128Probe32 if is_large => Cuts::Never,
            Profile::Shallow | Profile::Chain64Probe8 if len < 160 * 1024 => Cuts::Always(apart),
            Profile::ThreesFast => Cuts::Always(apart),
            _ => if is_large {
                Cuts::Always(apart)
            } else {
                Cuts::IfSmaller(apart)
            },
        }
    }
}
