// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lexer's makers of data for its findings (`crate::matter::parse`).

use super::SyntaxImport;
use crate::matter::{EndingToken, ImportedSyntax, NotYet, Outstanding};

/// An imported syntax, as a datum. (Known as `crate::token::imported`: `plugin.rs` and the formatter find something of one too.)
pub(crate) fn imported(import: &SyntaxImport) -> Box<ImportedSyntax> {
    Box::new(ImportedSyntax::of(import))
}

/// The token at which a stretch of antt text is to end, as a datum.
pub(super) fn ending(until: &str) -> EndingToken {
    EndingToken::of(until)
}

/// What `antt-text` says of a quoted text, a numeral or a character, which it makes as a string: a clause that is not data yet.
/// (Known as `crate::token::said_by_antt_text`: the session quotes what is said of a character in a host's comment.)
pub(crate) fn said_by_antt_text(words: &str) -> Box<NotYet> {
    let what = Outstanding::WhatAnttTextSays;
    Box::new(NotYet::of(what, words.to_string().into()))
}

/// What a plug-in said of a use of its syntax, or what was said of a body that a plug-in gave when that was read again (by antt's lexer, or by the plug-in's own reader, or in blame of it): another
/// message's words, which a sentence that blames the plug-in quotes. A clause that is not data yet.
/// (Known as `crate::token::said_of_a_use`.)
pub(crate) fn said_of_a_use(words: String) -> Box<NotYet> {
    let what = Outstanding::WhatWasSaidOfAUseOfASyntax;
    Box::new(NotYet::of(what, words.into()))
}
