// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item's path, in one allocation.

ghost { from Rattle.types.specs.Formats.FullName use format as format_of_FullName };

use base::{ItemId, Name};
use encoding::{DecodeError, Decoder, Encode, Encoder};

const COUNT: &str = "item";

#[derive(Clone, Drop, PartialEq)]
pub struct FullName {
    id: ItemId,
    /// Its names, with `::` between them.
    text: Name,
}

impl FullName {
    ghost { from Rattle.types.specs.Items use last_name };

    pub fn root(krate: &str) -> Self {
        FullName {
            id: ItemId::root(krate),
            text: Name::new(krate),
        }
    }

    pub fn child(&self, name: &str) -> Self {
        let length = self
            .as_str()
            .len()
            .saturating_add(name.len())
            .saturating_add(2);
        let mut text = String::with_capacity(length);
        text.push_str(self.as_str());
        text.push_str("::");
        text.push_str(name);

        let id = self.id.child(name);
        FullName {
            id,
            text: Name::from_string(text),
        }
    }

    /// The parent of a module's second item of each name, or its third, as in `app::item-2::name`.
    pub fn counted(&self, count: u32) -> Self {
        self.child(&format!("{COUNT}-{count}"))
    }

    /// Its text without such counts.
    pub fn uncounted(&self) -> String {
        let mut text = String::new();
        for name in self.as_str().split("::") {
            if !is_numbered(name, COUNT) {
                text.push_str(if text.is_empty() { "" } else { "::" });
                text.push_str(name);
            }
        }
        text
    }

    #[inline]
    pub fn id(&self) -> ItemId
        ensures { result ≡ self.now.id }
    {
        self.id
    }

    /// The id of its path without the last name.
    pub(crate) fn parent_id(&self) -> Option<ItemId> {
        let mut names = self.as_str().rsplit_once("::")?.0.split("::");
        let mut id = ItemId::root(names.next()?);
        for name in names {
            id = id.child(name);
        }
        Some(id)
    }

    pub(crate) fn set_id(&mut self, id: ItemId)
        ensures { self.new ≡ record { id = id; text = self.old.text } }
    {
        self.id = id;
    }

    pub(crate) fn set_text(&mut self, text: Name)
        ensures { self.new ≡ record { id = self.old.id; text = text } }
    {
        self.text = text;
    }

    pub fn as_str(&self) -> &str
        ensures { result.now ≡ self.now.text }
    {
        self.text.as_str()
    }

    pub fn first(&self) -> &str {
        match self.as_str().split_once(':') {
            Some((first, _)) => first,
            None => self.as_str(),
        }
    }

    /// Whether it is a closure's path, or is under one.
    pub fn is_of_closure(&self) -> bool {
        self.has_numbered("closure")
    }

    /// Whether it is under a block of some body.
    pub fn is_in_block(&self) -> bool {
        self.has_numbered("block")
    }

    fn has_numbered(&self, word: &str) -> bool {
        for name in self.as_str().split("::") {
            if is_numbered(name, word) {
                return true;
            }
        }
        false
    }

    /// Whether it names an item of an `extern "Rattle"` block.
    pub fn is_of_linked(&self) -> bool {
        self.last().starts_with("extern-")
    }

    pub fn last(&self) -> &str
        ensures { result.now ≡ last_name self.now.text }
    {
        let text = self.as_str();
        let bytes = text.as_bytes();
        let mut end = bytes.len();
        while end >= 2 {
            if bytes[end - 1] == b':' && bytes[end - 2] == b':' {
                return &text[end..];
            }
            end -= 1;
        }
        text
    }
}

/// Like `closure-1`. No name in source gives that, though a method can give `closure-result`.
fn is_numbered(name: &str, word: &str) -> bool {
    match name.strip_prefix(word) {
        Some(rest) => matches!(rest.as_bytes(), [b'-', digit, ..] if digit.is_ascii_digit()),
        None => false,
    }
}

impl Encode for FullName {
    ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };

    ghost format = { format_of_FullName };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.id.encode(out);
        self.text.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(FullName {
            id: ItemId::decode(input)?,
            text: Name::decode(input)?,
        })
    }
}
