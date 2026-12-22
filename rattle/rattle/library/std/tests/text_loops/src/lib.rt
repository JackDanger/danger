// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total functions that run over a text's parts, with no proof by hand.

#![total]

pub fn fields(line: &str) -> Vec<&str> {
    line.split(',').collect()
}

pub fn words(text: &str) -> Vec<&str> {
    text.split_whitespace().collect()
}

pub fn last_words(text: &str) -> Vec<&str> {
    text.split_ascii_whitespace().rev().collect()
}

pub fn has_empty_line(text: &str) -> bool {
    text.lines().any(|line| line.is_empty()) || text.lines().rev().any(|line| line.is_empty())
}

pub fn has_short_part(text: &str, separator: &str) -> bool {
    text.rsplit(separator).any(|part| part.len() < 2)
        || text.splitn(3, separator).any(|part| part.len() < 2)
        || text.rsplitn(3, separator).any(|part| part.len() < 2)
        || text.split_terminator(separator).any(|part| part.len() < 2)
        || text.rsplit_terminator(separator).any(|part| part.len() < 2)
        || text.split_inclusive(separator).any(|part| part.len() < 2)
}

pub fn has_long_match(text: &str, pattern: &str) -> bool {
    text.matches(pattern).any(|found| found.len() > 2)
        || text.rmatches(pattern).any(|found| found.len() > 2)
        || text.match_indices(pattern).any(|found| found.0 > 2)
        || text.rmatch_indices(pattern).any(|found| found.0 > 2)
}

pub fn by_class(text: &str) -> Vec<&str> {
    text.split(|c: char| c.is_ascii_digit()).collect()
}

pub fn escaped(text: &str) -> String {
    text.replace('"', "''").replacen("--", "-", 2)
}

pub fn checksum(text: &str) -> usize {
    let mut sum = 0;
    for line in text.lines() {
        sum ^= line.len();
    }
    sum
}
