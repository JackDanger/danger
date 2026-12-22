// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The name that an impl gets from its header.

/// An impl is named by the words of its header, as in `impl-Ord-for-Point-as-ByX`.
pub(super) fn impl_name(header: syntax::Impl<'_>) -> String {
    let mut texts = Vec::new();
    if let Some(path) = header.trait_path() {
        texts.append(&mut path.written().texts());
        texts.push("for");
    }
    texts.append(&mut header.self_type().written().texts());
    if let Some(own) = header.name() {
        texts.push("as");
        texts.push(own.as_str());
    }
    let written = without_levels(&texts.join(" "), header);

    let mut name = String::with_capacity(64);
    name.push_str("impl");
    let (mut is_in_word, mut is_in_comment) = (false, false);
    for character in written.as_str().chars() {
        is_in_comment = character == '/' || (is_in_comment && character != '\n');
        let is_letter = !is_in_comment
            && (character.is_ascii_alphanumeric() || (character == '_' && is_in_word));
        if is_letter && !is_in_word {
            name.push('-');
        }
        if is_letter {
            name.push(character);
        }
        is_in_word = is_letter;
    }
    name
}

/// A level argument doesn't change which impl it is, so this drops each that is a name.
fn without_levels(written: &str, header: syntax::Impl<'_>) -> String {
    let mut levels = Vec::new();
    for index in 0..header.generics().len() {
        if let syntax::GenericKind::Level = header.generics().element(index).kind() {
            levels.push(header.generics().element(index).name().as_str());
        }
    }

    if levels.is_empty() {
        return String::from(written);
    }

    let (mut kept, mut argument, mut is_argument) = (String::new(), String::new(), false);
    for character in written.chars() {
        if matches!(character, '<' | ',' | '>') {
            if !(is_argument && character != '<' && levels.contains(&argument.trim())) {
                kept.push_str(&argument);
            }
            kept.push(character);
            argument.clear();
            is_argument = character != '>';
        } else {
            argument.push(character);
        }
    }
    kept.push_str(&argument);
    kept
}
