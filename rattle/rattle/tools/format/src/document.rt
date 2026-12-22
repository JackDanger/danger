// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A document says where lines may break, and the printer decides where they do.
//!
//! These are Wadler's groups, kept in a flat list as Oppen's are. A group stays on one line if it
//! fits there along with the text that follows it, up to the next place to break.

use std::collections::HashMap;

const LINE_WIDTH: usize = 100;

pub(crate) const INDENT: usize = 4;

/// The width of anything that can't be on one line.
pub(crate) const TOO_WIDE: usize = 1 << 20;

/// White space. Neighboring gaps merge into the largest of them.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Gap {
    Nothing,
    Space,
    Line,
    BlankLine,
}

#[derive(Clone, Copy)]
pub(crate) enum Piece<'a> {
    Text(&'a [u8]),
    /// It joins the line before any gap.
    TrailingComment(&'a [u8]),
    Comma,
    /// A comma, if its group breaks.
    TrailingComma,
    Gap(Gap),
    /// The next text follows at once, whatever gaps come before it.
    Join,
    /// A new line if its group breaks, and otherwise this gap.
    Break(Gap),
    /// The same, but only on a line that has more than this many columns after its indent.
    BreakPast(Gap, usize),
    /// A space, or a new line if the next element wouldn't fit.
    Fill,
    Indent,
    Dedent,
    GroupStart,
}

/// A place in a document.
#[derive(Clone, Copy)]
pub(crate) struct Mark {
    index: usize,
    width_before: usize,
}

impl Mark {
    pub(crate) fn width_to(self, end: Mark) -> usize {
        end.width_before.saturating_sub(self.width_before)
    }
}

#[derive(Clone, Copy)]
struct Entry<'a> {
    piece: Piece<'a>,
    /// The index of a group or a break. The piece counts only if that one broke.
    condition: Option<usize>,
}

#[derive(Clone, Copy)]
struct Group {
    end: usize,
    /// The room that it needs on one line.
    width: usize,
}

#[derive(Drop)]
pub(crate) struct Document<'a> {
    entries: Vec<Entry<'a>>,
    /// The groups that are closed, by where they start.
    groups: HashMap<usize, Group>,
    width: usize,
}

impl<'a> Document<'a> {
    pub(crate) fn new() -> Self {
        Document {
            entries: Vec::new(),
            groups: HashMap::new(),
            width: 0,
        }
    }

    pub(crate) fn here(&self) -> Mark {
        Mark {
            index: self.entries.len(),
            width_before: self.width,
        }
    }

    pub(crate) fn push(&mut self, piece: Piece<'a>) {
        self.entries.push(Entry {
            piece,
            condition: None,
        });
        self.width = self.width.saturating_add(flat_width(piece));
    }

    pub(crate) fn push_if_broken(&mut self, mark: Mark, piece: Piece<'a>) {
        self.entries.push(Entry {
            piece,
            condition: Some(mark.index),
        });
    }

    /// Starts a group. It has no effect until it is closed, and it can be closed again later on.
    pub(crate) fn open(&mut self) -> Mark {
        let group = self.here();
        self.push(Piece::GroupStart);
        group
    }

    pub(crate) fn close(&mut self, group: Mark) {
        self.close_within(group, TOO_WIDE);
    }

    pub(crate) fn close_within(&mut self, group: Mark, limit: usize) {
        self.close_at(group, self.here(), limit, 0);
    }

    /// A group wider than `limit` breaks, as do those around it. It leaves `spare` columns free.
    pub(crate) fn close_at(&mut self, group: Mark, end: Mark, limit: usize, spare: usize) {
        let mut width = group.width_to(end);
        if width > limit {
            width = TOO_WIDE;
            self.width = self.width.saturating_add(TOO_WIDE);
        }
        self.groups.insert(
            group.index,
            Group {
                end: end.index,
                width: width.saturating_add(spare),
            },
        );
    }

    pub(crate) fn width_since(&self, mark: Mark) -> usize {
        mark.width_to(self.here())
    }

    /// The width from `start` to the first place to break.
    pub(crate) fn first_line_width(&self, start: Mark) -> usize {
        self.width_to_break(start.index, &[])
    }

    /// It stops counting once a line is full.
    fn width_to_break(&self, start: usize, broke: &[bool]) -> usize {
        let mut width: usize = 0;
        for index in start..self.entries.len() {
            let more = match self.entries[index].given(broke) {
                Piece::Break(_) | Piece::BreakPast(..) | Piece::Fill => return width,
                Piece::TrailingComma => 1,
                piece => flat_width(piece),
            };
            if more == TOO_WIDE || width > LINE_WIDTH {
                return width;
            }
            width = width.saturating_add(more);
        }
        width
    }

    pub(crate) fn print(&self) -> Vec<u8> {
        let mut page = Page {
            bytes: Vec::new(),
            column: 0,
            indent: 0,
            gap: Gap::Nothing,
            joins: false,
        };
        let mut broke: Vec<bool> = Vec::new();
        let mut flat_until: usize = 0;

        for index in 0..self.entries.len() {
            let piece = self.entries[index].given(broke.as_slice());
            let breaks = match piece {
                _ if index < flat_until => false,
                Piece::GroupStart => match self.groups.get(&index) {
                    Some(group) if self.fits(*group, &page, broke.as_slice()) => {
                        flat_until = group.end;
                        false
                    }
                    closed => closed.is_some(),
                },
                // It takes a space, and leaves the last column free.
                Piece::Fill => !self.fits(
                    Group {
                        end: index + 1,
                        width: 2,
                    },
                    &page,
                    broke.as_slice(),
                ),
                Piece::BreakPast(_, columns) => page.is_past(columns),
                Piece::Break(_) | Piece::TrailingComma => true,
                _ => false,
            };

            broke.push(breaks);
            page.add(piece, breaks);
        }
        page.finish()
    }

    fn fits(&self, group: Group, page: &Page, broke: &[bool]) -> bool {
        let room = LINE_WIDTH.saturating_sub(page.next_column());
        group.width <= room && self.width_to_break(group.end, broke) <= room - group.width
    }
}

impl<'a> Entry<'a> {
    /// `broke` says which of the pieces printed so far have broken.
    fn given(self, broke: &[bool]) -> Piece<'a> {
        match self.condition {
            Some(index) if index >= broke.len() || !broke[index] => Piece::Gap(Gap::Nothing),
            _ => self.piece,
        }
    }
}

fn flat_width(piece: Piece<'_>) -> usize {
    match piece {
        Piece::Text(text) if text.contains(&b'\n') => TOO_WIDE,
        Piece::Text(text) => column_after(0, text),
        Piece::Gap(Gap::Line | Gap::BlankLine) => TOO_WIDE,
        Piece::Gap(Gap::Space) | Piece::Break(Gap::Space) | Piece::BreakPast(Gap::Space, _) => 1,
        Piece::Comma | Piece::Fill => 1,
        _ => 0,
    }
}

/// Where a text ends that starts at `column`. Each character takes one column.
fn column_after(column: usize, text: &[u8]) -> usize {
    let mut count: usize = 0;
    for index in (0..text.len()).rev() {
        match text[index] {
            b'\n' => return count,
            0x80..=0xbf => {}
            _ => count = count.saturating_add(1),
        }
    }
    column.saturating_add(count)
}

/// The output. A gap waits for the text after it, so no line gains trailing spaces.
#[derive(Drop)]
struct Page {
    bytes: Vec<u8>,
    column: usize,
    indent: usize,
    gap: Gap,
    joins: bool,
}

impl Page {
    fn next_column(&self) -> usize {
        match self.gap {
            Gap::Nothing => self.column,
            Gap::Space => self.column.saturating_add(1),
            Gap::Line | Gap::BlankLine => self.indent,
        }
    }

    fn is_past(&self, columns: usize) -> bool {
        self.gap >= Gap::Line || self.column.saturating_sub(self.indent) > columns
    }

    fn add(&mut self, piece: Piece<'_>, breaks: bool) {
        match piece {
            Piece::Text(text) => self.write(text),
            Piece::TrailingComment(text) => {
                self.gap = Gap::Space;
                self.write(text);
            }
            Piece::Comma => self.write(b","),
            Piece::TrailingComma if breaks => self.write(b","),
            Piece::Break(_) | Piece::BreakPast(..) | Piece::Fill if breaks => self.widen(Gap::Line),
            Piece::Gap(gap) | Piece::Break(gap) | Piece::BreakPast(gap, _) => self.widen(gap),
            Piece::Fill => self.widen(Gap::Space),
            Piece::Join => self.joins = true,
            Piece::Indent => self.indent = self.indent.saturating_add(INDENT),
            Piece::Dedent => self.indent = self.indent.saturating_sub(INDENT),
            Piece::TrailingComma | Piece::GroupStart => {}
        }
    }

    fn widen(&mut self, gap: Gap) {
        if !self.joins {
            self.gap = self.gap.max(gap);
        }
    }

    fn write(&mut self, text: &[u8]) {
        self.write_gap();
        self.joins = false;
        self.bytes.extend_from_slice(text);
        self.column = column_after(self.column, text);
    }

    fn write_gap(&mut self) {
        let column = self.next_column();
        if self.gap >= Gap::Line && !self.bytes.is_empty() {
            self.bytes.push(b'\n');
            if self.gap == Gap::BlankLine {
                self.bytes.push(b'\n');
            }
            self.column = 0;
        }

        while self.column < column {
            self.bytes.push(b' ');
            self.column += 1;
        }
        self.gap = Gap::Nothing;
    }

    fn finish(mut self) -> Vec<u8> {
        self.gap = Gap::Line;
        self.write_gap();

        let Page { bytes, .. } = self;
        bytes
    }
}
