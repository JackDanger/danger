// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel types its own fixed texts: rules.core.antt goes through the door.

mod common;

/// `spoil` may change an item's text.
fn answers(spoil: impl Fn(&str) -> String) -> Vec<(String, u8)> {
    let items = include_str!("rules.core.antt").split("\n\n");
    let file = Vec::from_iter(items.map(|item| spoil(item.trim()))).join("\n\n");
    common::answers(&file, (1 << 28) - 1, (1 << 28) - 1)
}

#[test]
fn each_text_has_its_type_owes_what_it_should_and_is_its_left_side() {
    let all = answers(str::to_string);
    assert_eq!(all.len(), 42);
    all.iter()
        .for_each(|(name, answer)| assert_eq!(*answer, 0, "{name}"));
}

/// With the ends of one coercion, composition or path turned round, no right side passes.
#[test]
fn a_text_with_other_ends_is_refused() {
    let turned = |item: &str| {
        let Some((front, right)) = item.split_once("in_s (") else {
            return item.to_string();
        };
        let mut words = Vec::from_iter(right.split(' '));
        let kan = |w: &&str| ["coe", "fcoe", "hcom", "box"].contains(&w.trim_start_matches('('));
        if let Some(at) = words.iter().position(kan) {
            words.swap(at + 1, at + 2);
        }
        let right = words.join(" ").replace("C c' c", "C c c'");
        format!("{front}in_s ({}", right.replacen("(f a) b", "b (f a)", 1))
    };
    for (name, answer) in answers(turned) {
        let data = name.starts_with(char::is_uppercase);
        assert_eq!(answer, if data { 0 } else { 2 }, "{name}");
    }
}
