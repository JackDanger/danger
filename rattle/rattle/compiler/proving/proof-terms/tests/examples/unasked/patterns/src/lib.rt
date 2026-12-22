// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! None of these has a goal.

#[derive(Drop)]
enum Error {
    Truncated,
    Trailing(u8),
}

fn or_zero(found: Option<&u8>) -> u8 {
    match found {
        Some(&byte) => byte,
        None => 0,
    }
}

fn nested(outcome: Result<u8, Error>) -> u8 {
    match outcome {
        Ok(value) => value,
        Err(Error::Truncated) => 0,
        Err(Error::Trailing(count)) => count,
    }
}

fn of_both(first: Option<u8>, second: Option<u8>) -> u8 {
    match (first, second) {
        (Some(byte), Some(_)) => byte,
        (None, _) => 1,
        (_, None) => 2,
    }
}

fn guarded(found: Option<u8>) -> u8 {
    match found {
        Some(byte) if byte < 5 => 1,
        Some(byte) => byte,
        None => 0,
    }
}

fn either(outcome: &mut Result<u8, u8>) -> &mut u8 {
    let (Ok(byte) | Err(byte)) = outcome;
    byte
}

fn any_byte(outcome: &Result<u8, Error>) -> u8 {
    match outcome {
        Ok(byte) | Err(Error::Trailing(byte)) => *byte,
        _ => 0,
    }
}

#[total]
fn first_found(first: Option<u8>, second: Option<u8>) -> u8 {
    match (first, second) {
        (Some(byte), _) | (_, Some(byte)) => byte,
        (None, None) => 0,
    }
}

#[total]
fn by_ranges(found: Option<u8>) -> u8 {
    match found {
        Some(0) | None => 0,
        Some(1..=127) => 1,
        Some(128..=255) => 2,
    }
}

#[derive(Clone, Copy)]
enum Letter {
    A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z,
    Other(u8),
}

fn is_first(letter: Letter) -> bool {
    match letter {
        Letter::A => true,
        _ => false,
    }
}

trait Source: Drop {
    fn is_done(&self) -> bool;
}

impl Source for &[u8] {
    fn is_done(&self) -> bool {
        self.len() == 0
    }
}

fn is_spent<S: Source>(source: S) -> bool {
    source.is_done()
}

fn is_empty(bytes: &[u8]) -> bool {
    is_spent(bytes)
}

/// The arms agree on the inner variant, but each names the outer one's field anew.
fn matched_in_each_arm(error: &Option<Error>, is_early: bool) {
    if is_early {
        let Some(Error::Truncated) = error else { return };
    } else {
        let Some(Error::Truncated) = error else { return };
    }
}
