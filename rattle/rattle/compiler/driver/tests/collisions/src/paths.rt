// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Paths as text, and the renaming that gives two of them one id.

use crate::invert;
use base::{ItemId, ItemPath, Name};
use std::collections::HashSet;

/// A number stands for itself.
pub fn id_of(path: &str) -> ItemId {
    match path.parse::<u64>() {
        Ok(bits) => ItemId::from_bits(bits),
        Err(_) => ItemPath::new(path.split("::").map(|it| Name::new(it)).collect()).id(),
    }
}

/// Adds the ids that none of the paths has.
pub fn add_missing(ids: Vec<ItemId>, paths: &mut Vec<String>) {
    let mut known: HashSet<ItemId> = paths.iter().map(|it| id_of(it)).collect();
    for id in ids {
        if known.insert(id) {
            paths.push(format!("{}", id.to_bits()));
        }
    }
}

/// One of the path's free names, and a new one that gives it the same id as the other path.
pub fn colliding(path: &str, other: &str, free: &HashSet<String>) -> Option<(String, String)> {
    for name in pieces(path).iter().rev() {
        if free.contains(name)
            && let Some(ending) = ending_for(name, path, other)
        {
            return Some((name.clone(), format!("{name}{ending}")));
        }
    }
    None
}

fn ending_for(name: &str, path: &str, other: &str) -> Option<String> {
    match (
        cut_after(name, path).as_slice(),
        cut_after(name, other).as_slice(),
    ) {
        ([before, after], [_]) => Some(invert::for_id(before, after, id_of(other))),
        ([before, one], [same, another]) if before == same =>
            invert::for_endings(before, one, another),
        _ => None,
    }
}

fn cut_after(name: &str, path: &str) -> Vec<String> {
    let marked = rename(path, name, &format!("{name}?"));
    marked.split("?").map(|it| String::from(it)).collect()
}

pub fn rename(text: &str, old: &str, new: &str) -> String {
    let mut renamed = String::new();
    for piece in &pieces(text) {
        renamed.push_str(if piece.as_str() == old {
            new
        } else {
            piece.as_str()
        });
    }
    renamed
}

/// Cuts the text into names and what is between them.
pub fn pieces(text: &str) -> Vec<String> {
    let (mut pieces, mut piece, mut in_name) = (Vec::new(), String::new(), false);
    for next in text.chars() {
        if in_name != (next.is_ascii_alphanumeric() || next == '_') {
            pieces.push(std::mem::replace(&mut piece, String::new()));
            in_name = !in_name;
        }
        piece.push(next);
    }
    pieces.push(piece);
    pieces
}

/// In order, and each once.
pub fn with_prefixes(paths: &[String]) -> Vec<String> {
    let mut all = Vec::new();
    for path in paths {
        let mut prefix = String::new();
        for name in path.split("::") {
            prefix.push_str(name);
            all.push(prefix.clone());
            prefix.push_str("::");
        }
    }
    all.sort();
    all.dedup();
    all
}
