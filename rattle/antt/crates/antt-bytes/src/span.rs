// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Source positions. Every token and every syntax node carries a byte range into the file it
//! came from, or, if a host built it and it stands in no text, a ticket ([`Span`]); line and column are computed from a table of line starts when a message needs
//! them (1-based for people) and by the lexer for layout (0-based code-point columns, spec §2.1).

/// A byte range `start..end` in the source text. Or a TICKET: the place of something that a host built and that stands in no text
/// (`antt_elab::names::NameTable::place`). [`Span::placed`] tells the two apart, and nothing outside this file does so by itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default, Hash)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

/// A host's own name for a place of its own: a node of its tree, a line of its file, whatever it likes. antt stores it and hands it back. It
/// never compares, orders or hashes one, and no verdict, key or record hangs on one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handle(pub u32);

/// What a [`Span`] is ([`Span::placed`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placed {
    /// a range of a text
    Written,
    /// the ticket of this number among those of its table: the table has the host's [`Handle`] for it
    Ticket(u32),
    /// [`Span::default`], which whoever has no place to give gives: the beginning of the text, or the module as a whole
    Nowhere,
}

/// Where a piece of a module begins, a declaration group say: at which byte of the text, and with which ticket. A place in the piece is kept
/// RELATIVE to that ([`Span::relative_to`]), and is found again wherever the piece stands later ([`Relative::at`]). A whole module begins at
/// [`Origin::default`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Origin {
    pub byte: u32,
    pub ticket: u32,
}

/// A place, counted from an [`Origin`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relative {
    /// a range of the text, in bytes after the origin's
    Bytes(u32, u32),
    /// a ticket, by how many come between the origin's and it
    Ticket(u32),
}

impl Relative {
    /// The place, with the piece now at `origin`. `None` if spans cannot say it.
    pub fn at(self, origin: Origin) -> Option<Span> {
        match self {
            Relative::Bytes(from, to) => {
                let (start, end) = (origin.byte.checked_add(from)?, origin.byte.checked_add(to)?);
                ((start | end) & TICKET == 0).then_some(Span { start, end })
            }
            Relative::Ticket(k) => Span::ticket(origin.ticket.checked_add(k)? as usize),
        }
    }
}

/// The bit that marks a ticket. A text is shorter than this ([`Span::reaches`]), so no range of a text has it.
const TICKET: u32 = 1 << 31;

impl Span {
    pub fn new(start: usize, end: usize) -> Span {
        Span {
            start: start as u32,
            end: end as u32,
        }
    }

    /// The ticket of the number `k`; `None` if there are no more.
    pub fn ticket(k: usize) -> Option<Span> {
        let k = u32::try_from(k).ok().filter(|k| k & TICKET == 0)?;
        Some(Span {
            start: TICKET | k,
            end: TICKET | k,
        })
    }

    #[inline]
    pub fn placed(self) -> Placed {
        match self.start & TICKET {
            0 if self == Span::default() => Placed::Nowhere,
            0 => Placed::Written,
            _ => Placed::Ticket(self.start & !TICKET),
        }
    }

    /// The place in words, for a message to whoever built a tree: "bytes 3..9", "ticket 4".
    pub fn in_words(self) -> String {
        match self.placed() {
            Placed::Ticket(k) => format!("ticket {k}"),
            Placed::Written | Placed::Nowhere => format!("bytes {}..{}", self.start, self.end),
        }
    }

    /// Whether this is a place of a module whose source is `src` and whose table has given out `tickets` tickets: a range of the source
    /// ([`Span::holds_in`]), or one of those tickets. What may be reported at; only a range may be sliced.
    pub fn is_a_place_of(self, src: &str, tickets: usize) -> bool {
        match self.placed() {
            // (a ticket is as [`Span::ticket`] makes it)
            Placed::Ticket(k) => (k as usize) < tickets && self.start == self.end,
            Placed::Written | Placed::Nowhere => self.holds_in(src),
        }
    }

    /// This place, counted from `origin`. `None` if it lies before that.
    #[inline]
    pub fn relative_to(self, origin: Origin) -> Option<Relative> {
        match self.placed() {
            Placed::Ticket(k) => Some(Relative::Ticket(k.checked_sub(origin.ticket)?)),
            Placed::Written | Placed::Nowhere => Some(Relative::Bytes(
                self.start.checked_sub(origin.byte)?,
                self.end.checked_sub(origin.byte)?,
            )),
        }
    }

    /// Whether spans can say every place of a text of `bytes` bytes: it is shorter than 2 GiB.
    pub fn reaches(bytes: usize) -> bool {
        bytes < TICKET as usize
    }

    /// The empty span at `at` (virtual layout tokens and end of file sit at one).
    pub fn at(at: usize) -> Span {
        Span::new(at, at)
    }

    /// The smallest span covering both. A ticket covers nothing and lies in nothing: of a ticket and a range of the text this is the range,
    /// and of two tickets the first.
    #[inline]
    pub fn join(self, other: Span) -> Span {
        match (self.start & TICKET != 0, other.start & TICKET != 0) {
            (_, true) => self,
            (true, false) => other,
            (false, false) => Span {
                start: self.start.min(other.start),
                end: self.end.max(other.end),
            },
        }
    }

    /// Whether `other` lies within this span.
    #[inline]
    pub fn covers(self, other: Span) -> bool {
        self.start <= other.start && other.start <= other.end && other.end <= self.end
    }

    #[inline]
    pub fn text(self, src: &str) -> &str {
        &src[self.start as usize..self.end as usize]
    }

    /// Whether this is a range of `src` on character boundaries (its start not after its end,
    /// neither past the text's end nor inside a character; so no ticket): what [`Span::text`] may slice and
    /// [`LineMap::line_col`] positions. The one statement of what every check of a position that
    /// does not come from `src`'s own tokens asks (`antt_elab::scope::Toks::holds`; a cached file's
    /// declaration sites and notes, `antt_elab::artifact::Header::sites_fit` and `notes_fit`).
    #[inline]
    pub fn holds_in(self, src: &str) -> bool {
        let (s, e) = (self.start as usize, self.end as usize);
        s <= e && src.is_char_boundary(s) && src.is_char_boundary(e)
    }
}

/// Line starts of a source text, for turning byte offsets into 1-based (line, column) pairs.
/// Columns count code points, as the layout rule does.
#[derive(Debug)]
pub struct LineMap {
    starts: Vec<u32>,
    /// Within a line longer than [`MARK_EVERY`] bytes: the offset of a character about every so many
    /// bytes, with the code points between the line's start and it; ascending. A column is counted
    /// from the nearest mark before it. Counted from the line's start, n positions on one line of n
    /// bytes take time by n²: 2.4 s for a report on 24,000 terms in one line of 456 KB.
    marks: Vec<(u32, u32)>,
}

/// How far apart, in bytes, the marks within a long line stand ([`LineMap`]).
const MARK_EVERY: u32 = 1024;

impl LineMap {
    pub fn new(src: &str) -> LineMap {
        let mut starts = vec![0];
        for (i, b) in src.bytes().enumerate() {
            if b == b'\n' {
                starts.push(i as u32 + 1);
            }
        }
        let mut marks = Vec::new();
        let ends = starts[1..].iter().copied().chain([src.len() as u32]);
        for (&start, end) in starts.iter().zip(ends) {
            // (a line of ordinary length is not gone through again)
            if end - start <= MARK_EVERY {
                continue;
            }
            let mut last = start;
            let line = &src[start as usize..end as usize];
            for (col, (i, _)) in line.char_indices().enumerate() {
                let i = start + i as u32;
                if i - last >= MARK_EVERY {
                    marks.push((i, col as u32));
                    last = i;
                }
            }
        }
        LineMap { starts, marks }
    }

    /// The 0-based line that byte offset `off` of the text stands on, and the offset at which that
    /// line starts.
    pub fn line_of(&self, off: u32) -> (u32, u32) {
        let line = match self.starts.binary_search(&off) {
            Ok(i) => i,
            Err(i) => i - 1,
        };
        (line as u32, self.starts[line])
    }

    /// 1-based line and 1-based code-point column of byte offset `off` in `src`, the text this map
    /// was made from. In a build without debug assertions it answers for every offset: an offset
    /// past the end counts as the end, and an offset inside a multi-byte character as that
    /// character's first byte. This is a PRINTING helper, and a panic while an error is being printed hides the
    /// error. But such an offset is no position of `src`, and every producer of positions that do
    /// not come from `src`'s own tokens checks them before they come here (another front end's
    /// spans by `antt_elab::scope::Toks::holds`; a cached file's notes by
    /// `antt_elab::artifact::Header::notes_fit`; a record's report by
    /// `antt_elab::incr::reuse::decode_reports`): so a build with debug assertions, which the tests
    /// are, fails here, and a path that forgets its check is found.
    pub fn line_col(&self, src: &str, off: u32) -> (usize, usize) {
        debug_assert!(
            src.is_char_boundary(off as usize),
            "line_col: byte {off} is no position in a text of {} bytes (past its end, or inside a character): the position should have been checked before it was printed",
            src.len()
        );
        let mut off = off.min(src.len() as u32);
        while !src.is_char_boundary(off as usize) {
            off -= 1;
        }
        let line = match self.starts.binary_search(&off) {
            Ok(i) => i,
            Err(i) => i - 1,
        };
        let start = self.starts[line];
        let marks = &self.marks[..self.marks.partition_point(|m| m.0 <= off)];
        let (from, before) = match marks.last() {
            Some(&(at, col)) if at >= start => (at, col as usize),
            _ => (start, 0),
        };
        let col = before + src[from as usize..off as usize].chars().count();
        (line + 1, col + 1)
    }
}

#[cfg(test)]
mod tests {
    use super::{LineMap, Placed, Span};

    /// A ticket is told from a range of a text, holds in no text, and gives way to a range where the two are joined. Two ranges are joined as
    /// ever.
    #[test]
    fn a_ticket_is_no_range_of_a_text() {
        let (a, b) = (Span::ticket(0).expect("one"), Span::ticket(7).expect("one"));
        assert_eq!(
            (a.placed(), b.placed()),
            (Placed::Ticket(0), Placed::Ticket(7))
        );
        let (text, later) = (Span::new(3, 5), Span::new(9, 12));
        assert_eq!(
            (text.placed(), Span::default().placed()),
            (Placed::Written, Placed::Nowhere)
        );
        assert_eq!(Span::at(0).placed(), Placed::Nowhere);
        assert!(!a.holds_in("ab\nλ x") && !a.holds_in(""));
        assert!(a.is_a_place_of("", 1) && !a.is_a_place_of("", 0) && !b.is_a_place_of("", 7));
        let (half, text_only) = (Span { end: 5, ..a }, Span::new(0, 2));
        assert!(!half.is_a_place_of("ab\nλ x", 1) && text_only.is_a_place_of("ab\nλ x", 0));
        assert_eq!(
            (a.join(text), text.join(a), a.join(b), b.join(a)),
            (text, text, a, b)
        );
        assert_eq!(
            (text.join(later), later.join(text)),
            (Span::new(3, 12), Span::new(3, 12))
        );
        assert!(!text.covers(a) && !a.covers(text) && a.covers(a) && !a.covers(b));
        assert!(Span::ticket((1 << 31) - 1).is_some() && Span::ticket(1 << 31).is_none());
        assert!(Span::reaches((1 << 31) - 1) && !Span::reaches(1 << 31));
    }

    /// A span holds in a text when it is a range of it on character boundaries: not past the
    /// end, not inside a character, not ending before it begins; the empty span at the end holds.
    #[test]
    fn a_span_holds_in_a_text_on_character_boundaries_only() {
        let src = "ab\nλ x";
        let holds = |a: u32, b: u32| Span { start: a, end: b }.holds_in(src);
        assert!(holds(0, 0) && holds(3, 5) && holds(0, 7) && holds(7, 7));
        // (λ is bytes 3..5)
        assert!(!holds(3, 4) && !holds(4, 5) && !holds(0, 8) && !holds(8, 8) && !holds(5, 3));
        assert!(Span::default().holds_in(""));
    }

    /// On lines far longer than the marks stand apart, of characters of one to four bytes, every
    /// position is where counting from the line's start puts it.
    #[test]
    fn line_col_on_a_long_line_counts_as_from_the_lines_start() {
        let long: String = "aλ→𝕀".chars().cycle().take(5_000).collect();
        let src = format!("ab\n{long}\nλ\n{long}");
        let map = LineMap::new(&src);
        assert!(map.marks.len() > 20);
        let (mut line, mut col) = (1, 1);
        for (off, c) in src.char_indices() {
            assert_eq!(map.line_col(&src, off as u32), (line, col), "{off}");
            (line, col) = if c == '\n' {
                (line + 1, 1)
            } else {
                (line, col + 1)
            };
        }
        assert_eq!(map.line_col(&src, src.len() as u32), (line, col));
    }

    /// A position of the text is where counting lines and characters puts it; an offset that is
    /// no position of the text (inside a character, or past the end) fails the assertion that a
    /// test build has, so that a producer of positions that forgot its check is found.
    #[test]
    fn line_col_counts_and_a_test_build_refuses_what_is_no_position() {
        let src = "ab\nλ x";
        let map = LineMap::new(src);
        assert_eq!(map.line_col(src, 0), (1, 1));
        assert_eq!(map.line_col(src, 3), (2, 1));
        assert_eq!(map.line_col(src, 5), (2, 2));
        assert_eq!(map.line_col(src, src.len() as u32), (2, 4));
        for off in [4, src.len() as u32 + 1] {
            let refused = std::panic::catch_unwind(|| LineMap::new(src).line_col(src, off));
            assert_eq!(
                refused.is_err(),
                cfg!(debug_assertions),
                "offset {off}: {refused:?}"
            );
            // (without the assertion: the character's first byte, and the end)
            if let Ok(at) = refused {
                assert_eq!(at, if off == 4 { (2, 1) } else { (2, 4) });
            }
        }
    }
}
