// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Taking a line from either end of a text. An ending is ASCII, so a text can be cut on both sides of it.

use super::RefStr;
use crate::slice::words::{first_place, last_place};

impl<'a> RefStr<'a> {
    /// The first line without its ending, and the text after that.
    #[inline]
    pub(super) fn split_first_line(self) -> (&'a str, &'a str)
        requires { 0 < length self.now }
        ensures { specs.lines.YieldsFirstLine self.now (Some result.0) result.1.now }
    {
        let bytes = self.bytes;
        let Some(end) = first_place(b'\n', bytes, 0) else {
            return (self, "");
        };
        let (line, rest) = bytes.split_at(end);
        (
            RefStr { bytes: line }.without_return(),
            RefStr {
                bytes: rest.split_at(1).1,
            },
        )
    }

    /// The last line without its ending, and the text before it.
    #[inline]
    pub(super) fn split_last_line(self) -> (&'a str, &'a str)
        requires { 0 < length self.now }
        ensures { specs.lines.YieldsLastLine self.now (Some result.0) result.1.now }
    {
        // The last byte belongs to this line, even if it is an ending.
        let bytes = self.bytes;
        let last = bytes.len() - 1;
        let start = match last_place(b'\n', bytes, last) {
            Some(place) => place + 1,
            None => 0,
        };
        let (rest, line) = bytes.split_at(start);
        if bytes[last] != b'\n' {
            return (RefStr { bytes: line }, RefStr { bytes: rest });
        }
        (
            RefStr {
                bytes: line.split_at(last - start).0,
            }
            .without_return(),
            RefStr { bytes: rest },
        )
    }

    #[inline]
    fn without_return(self) -> &'a str
        ensures {
            (self.now ≡ result.now ++ [ specs.lines.carriage_return ])
            ⊎ ((self.now ≡ result.now) × ¬ specs.lines.EndsIn specs.lines.carriage_return self.now)
        }
    {
        let (bytes, len) = (self.bytes, self.bytes.len());
        if len > 0 && bytes[len - 1] == b'\r' {
            return RefStr {
                bytes: bytes.split_at(len - 1).0,
            };
        }
        self
    }
}
