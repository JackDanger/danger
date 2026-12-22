// Modified by Anthropic, 2026-12-13

//! A token has a literal, or 253 plus a match's length, in its low nine bits. A match has its distance less 1
//! in the next fifteen bits, and then its distance symbol plus 1.

/// The symbol that ends a block.
pub(crate) const END: usize = 256;

/// Where the distance symbols are in a list of counts, after those of literals and lengths.
pub const NEAR: usize = 288;

/// How long a list of counts is.
pub const ALL: usize = 320;

/// How often tokens had each value of the low nine bits, and from `HIGH` on each high byte, modulo 2^32.
pub(crate) type Seen = [u32; HIGH + 256];

pub(crate) const HIGH: usize = 512;
