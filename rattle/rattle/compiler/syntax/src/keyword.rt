// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tells keywords from identifiers, with a perfect hash.

ghost { from Rattle.syntax.specs.Internal.Keywords use entry_at, keyword_hash };
ghost { from Rattle.syntax.specs.Tokens use word_token };

use crate::scan::byte_at;
use crate::token::TokenKind;

const KEYWORDS: [(&str, TokenKind); 56] = [
    ("_", TokenKind::Underscore),
    ("as", TokenKind::As),
    ("break", TokenKind::Break),
    ("continue", TokenKind::Continue),
    ("else", TokenKind::Else),
    ("ensures", TokenKind::Ensures),
    ("false", TokenKind::False),
    ("fn", TokenKind::Fn),
    ("if", TokenKind::If),
    ("let", TokenKind::Let),
    ("loop", TokenKind::Loop),
    ("mut", TokenKind::Mut),
    ("pub", TokenKind::Pub),
    ("requires", TokenKind::Requires),
    ("return", TokenKind::Return),
    ("true", TokenKind::True),
    ("use", TokenKind::Use),
    ("while", TokenKind::While),
    ("Self", TokenKind::SelfType),
    ("abstract", TokenKind::Reserved),
    ("async", TokenKind::Async),
    ("await", TokenKind::Await),
    ("become", TokenKind::Reserved),
    ("box", TokenKind::Reserved),
    ("const", TokenKind::Const),
    ("crate", TokenKind::Crate),
    ("do", TokenKind::Do),
    ("dyn", TokenKind::Dyn),
    ("enum", TokenKind::Enum),
    ("extern", TokenKind::Extern),
    ("final", TokenKind::Final),
    ("for", TokenKind::For),
    ("gen", TokenKind::Reserved),
    ("ghost", TokenKind::Ghost),
    ("impl", TokenKind::Impl),
    ("in", TokenKind::In),
    ("macro", TokenKind::Reserved),
    ("match", TokenKind::Match),
    ("mod", TokenKind::Mod),
    ("move", TokenKind::Move),
    ("override", TokenKind::Reserved),
    ("priv", TokenKind::Reserved),
    ("ref", TokenKind::Ref),
    ("self", TokenKind::SelfValue),
    ("static", TokenKind::Static),
    ("struct", TokenKind::Struct),
    ("super", TokenKind::Super),
    ("trait", TokenKind::Trait),
    ("try", TokenKind::Reserved),
    ("type", TokenKind::TypeKeyword),
    ("typeof", TokenKind::Reserved),
    ("unsafe", TokenKind::Unsafe),
    ("unsized", TokenKind::Reserved),
    ("virtual", TokenKind::Reserved),
    ("where", TokenKind::Where),
    ("yield", TokenKind::Reserved),
];

/// For each hash, the index of the one keyword that might have it. A new keyword needs its index
/// here, and new factors in `hash` if its slot is taken. The proof fails until that is right.
const SLOTS: [u8; 256] = [
    20, 8, 0, 0, 0, 0, 0, 37, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 38, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0,
    0, 0, 10, 0, 0, 0, 0, 0, 0, 54, 9, 0, 27, 45, 0, 0, 0, 5, 0, 14, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 51, 52, 0, 0, 0, 17, 0, 0, 7, 0, 0, 35, 0, 0, 42, 26, 0, 0, 36, 25, 34, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 13, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 22, 0, 2, 0, 1, 0, 0, 0, 0, 0, 44, 0, 0,
    0, 0, 32, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23,
    41, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 40, 0, 0, 0, 0, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 11, 28, 0, 0, 0, 12, 0, 19, 0, 0, 0, 0, 0, 0, 0, 6, 49, 0, 50, 53, 0, 0, 29,
    0, 24, 0, 0, 3, 0, 0, 0, 18, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15,
    31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0,
];

#[inline(always)]
fn hash(word: &[u8]) -> usize
    ensures { result ≡ keyword_hash word.now }
{
    let (first, second, third) = (byte_at(word, 0), byte_at(word, 1), byte_at(word, 2));
    (first as usize + 9 * second as usize + 71 * third as usize + (word.len() % 16)) % 256
}

#[inline(always)]
fn candidate(slot: usize) -> (&'static str, TokenKind)
    requires { slot < 256 }
    ensures { (result.0.now, result.1) ≡ entry_at slot }
{
    KEYWORDS.as_slice()[SLOTS[slot] as usize]
}

#[inline(always)]
pub(crate) fn word_kind(word: &[u8]) -> TokenKind
    ensures { word_token word.now ≡ result }
{
    let (text, kind) = candidate(hash(word));
    if word == text.as_bytes() {
        kind
    } else {
        TokenKind::Identifier
    }
}
