// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding the rows of a table, which need no look but for the first and the last.

use super::Stretch;

/// The middle of the rows that start here. Each is a number or a group of numbers, as the first is, with
/// a comma after it. What takes two such rows takes any number of them. An empty group is no row, since
/// `()` is a type too.
pub(super) fn middle_rows(text: &[u8], start: usize) -> Option<Stretch> {
    let first = *text.get(spaces_end(text, start))?;
    let second = row_end(text, start, first)?;
    let third = row_end(text, second, first)?;

    let (mut last, mut end) = (third, row_end(text, third, first)?);
    while let Some(next) = row_end(text, end, first) {
        (last, end) = (end, next);
    }
    (third < last).then_some(Stretch {
        start: third,
        end: last,
    })
}

/// It is past the comma.
fn row_end(text: &[u8], start: usize, first: u8) -> Option<usize> {
    let row = spaces_end(text, start);
    let end = match first {
        b'[' => group_end(text, row, b'[', b']')?,
        b'(' => group_end(text, row, b'(', b')')?,
        _ => number_end(text, row)?,
    };
    past(text, spaces_end(text, end), b',')
}

fn group_end(text: &[u8], start: usize, open: u8, close: u8) -> Option<usize> {
    let mut end = spaces_end(text, past(text, start, open)?);
    number_end(text, end)?;
    while let Some(number) = number_end(text, end) {
        end = spaces_end(text, number);
        let Some(next) = past(text, end, b',') else {
            break;
        };
        end = spaces_end(text, next);
    }
    past(text, end, close)
}

/// One with a point or a signed exponent goes on past this, and so has no comma here.
fn number_end(text: &[u8], start: usize) -> Option<usize> {
    if start >= text.len() || !text[start].is_ascii_digit() {
        return None;
    }
    let mut end = start + 1;
    while end < text.len() && (text[end].is_ascii_alphanumeric() || text[end] == b'_') {
        end += 1;
    }
    Some(end)
}

fn spaces_end(text: &[u8], start: usize) -> usize {
    let mut end = start;
    while end < text.len() && matches!(text[end], b' ' | b'\n') {
        end += 1;
    }
    end
}

fn past(text: &[u8], position: usize, byte: u8) -> Option<usize> {
    if position < text.len() && text[position] == byte {
        Some(position + 1)
    } else {
        None
    }
}
