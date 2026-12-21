// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt inside a Rattle file.

ghost { from Rattle.base.specs.Text use Text };

use crate::Location;
use std::marker::Model;

/// A term as an author wrote it. antt parses it in the scope of the binders around it and of the
/// modules that its module opens or uses.
#[derive(Drop)]
pub struct Snippet {
    text: String,
    column: usize,
    location: Location,
    level: String,
}

impl Model for Snippet {
    ghost Value = { Text };

    ghost Snippet = {
        λ text column location level. text
    };
}

impl Snippet {
    /// antt's layout rule needs the `column` where the text starts, counted from 0 in characters.
    /// Like every position, it is trusted: contracts see only the text.
    pub fn new(text: &str, column: usize, location: Location) -> Self
        ensures { result ≡ text.now }
    {
        Snippet {
            text: String::from(text),
            column,
            location,
            level: String::new(),
        }
    }

    /// The text may call the logic's level by this name. It has none otherwise.
    pub fn naming_level(mut self, level: Option<&str>) -> Self
        ensures { result ≡ self }
    {
        self.level = String::from(level.unwrap_or(""));
        self
    }

    pub(crate) fn level(&self) -> &str {
        self.level.as_str()
    }

    pub(crate) fn text(&self) -> &str {
        self.text.as_str()
    }

    pub(crate) fn column(&self) -> usize {
        self.column
    }

    pub fn location(&self) -> Location {
        self.location
    }
}
