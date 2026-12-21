// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function is refused exactly if its name starts with `bad`.

#[derive(Clone, Copy)]
enum Void {}

fn bad_all_addresses(n: usize) { match n { 0..=usize::MAX => {} } }
fn all_bytes(n: u8) { match n { 0..=u8::MAX => {} } }

fn owned(it: (Result<u8, Void>,)) { match it.0 { Ok(_) => {} } }
fn nothing(it: &Void) { match *it {} }
fn bad_through_pattern(it: &Result<u8, Void>) { match it { Ok(_) => {} } }
fn bad_through_place(it: &(Result<u8, Void>,)) { match it.0 { Ok(_) => {} } }
fn bad_in_slice(it: &[Result<u8, Void>]) { let Ok(_) = it[0]; }

#[derive(Clone, Copy)]
enum Three { Empty(Void), Named, Unnamed }

fn bad_after_an_empty_variant(it: Three) { match it { Three::Named => {} } }
fn bad_between_ranges(n: u8) { match n { 0..=4 | 4 | 6.. => {} } }

// Trying each combination of variants would never finish.
#[derive(Clone, Copy)]
enum D { A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z }

fn many_columns(it: ([D; 8], bool)) {
    match it {
        ([D::A, ..], true) | ([_, D::A, ..], true) | ([_, _, D::A, ..], true) => {}
        ([.., D::A], true) | ([.., D::A, _], true) | ([.., D::A, _, _], true) => {}
        ([_, _, _, D::A, ..], true) | ([.., D::A, _, _, _], true) => {}
        (_, true) | (_, false) => {}
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Side {
    Left,
    Right,
}

#[derive(Clone, Copy, PartialEq)]
struct Hand(Side);

const LEFT: Hand = Hand(Side::Left);

fn bad_wrapped_variant(hand: Hand) {
    match hand {
        LEFT => {}
    }
}

#[derive(Clone, Copy)]
struct Unequal;

impl PartialEq for Unequal {
    fn eq(&self, _other: &Unequal) -> bool {
        false
    }
}

#[derive(Clone, Copy, PartialEq)]
struct Holder(Unequal);

const HELD: Holder = Holder(Unequal);

fn bad_written_equality(holder: Holder) {
    match holder {
        HELD => {}
    }
}

fn unassigned() { let (Ok(_), _): (Result<u8, Void>, u8); }
fn bad_unassigned() { let Some(_): Option<u8>; }

fn all_chars(it: char) { match it { ..='\u{D7FF}' | '\u{E000}'.. => {} } }
fn bad_before_surrogates(it: char) { match it { ..'\u{D7FF}' | '\u{E000}'.. => {} } }
fn bad_after_surrogates(it: char) { match it { ..='\u{D7FF}' | '\u{E001}'.. => {} } }
