// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A text that does not parse, made to parse for the editor. What cannot be read is put aside: blanks stand in its place, byte for
//! byte, so every other byte offset stays, and a hole stands there if a term can.

use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::span::Span;
use std::ops::Range;

/// How many parses are tried before all from the first error on is put aside.
const READINGS: usize = 96;

pub(super) struct Mended {
    /// as long as the text that was written
    pub(super) text: String,
    /// why stretches were put aside
    pub(super) errors: Vec<SyntaxError>,
    pub(super) aside: Vec<Aside>,
}

/// A stretch that was put aside.
pub(super) struct Aside {
    pub(super) span: Span,
    /// of a stretch that begins a line and is all blanks: its first word after the [`MARKS`]; of a signature, the declared name
    pub(super) declares: Option<String>,
}

const MARKS: [&str; 8] = [
    "pub",
    "unfoldable",
    "abbrev",
    "instance",
    "pattern",
    "axiom",
    "data",
    "record",
];

/// What stands at the beginning of the blanks.
type With = &'static str;
const NOTHING: With = "";
const HOLE: With = "?";
const HOLE_APART: With = " ?";

/// `None` if `written` parses, if it cannot be made to, or if a `use … syntax` line is at fault. `read` parses a text. The items are mended from the top: a try counts if
/// all down to the end of its item parses.
pub(super) fn mended(
    written: &str,
    read: &dyn Fn(&str) -> Result<(), SyntaxError>,
) -> Option<Mended> {
    let first = read(written).err()?;
    let left = std::cell::Cell::new(READINGS);
    let error_in = |text: &str| {
        left.set(left.get().saturating_sub(1));
        read(text).err()
    };
    let mut so_far = Mended {
        text: written.to_owned(),
        errors: Vec::new(),
        aside: Vec::new(),
    };
    let mut next = Some(first.clone());
    while let Some(mut error) = next.take_if(|it| it.kind != SyntaxErrorKind::ResourceLimit) {
        let (text, plain) = (&so_far.text, without_comments(&so_far.text));
        let lines = Lines::of(&plain);
        let item = |line: usize| lines.item_around(&plain, lines.0[line].start);
        // (the lexer's errors come before the parser's, wherever they stand, so look for an earlier one above)
        while let Some(line) = lines.blamed(error.span.start as usize)[0]
            && let above = lines.0[lines.outermost(line)].start
            && left.get() > 0
            && let Some(earlier) = error_in(&text[..above])
            && earlier.span.start < error.span.start
        {
            error = earlier;
        }
        let blamed = lines.blamed(error.span.start as usize);
        let at_fault = |line: &usize| error_in(&text[..item(*line).end]).is_some();
        let is_blank =
            |it: &Range<usize>| text.get(it.clone()).is_some_and(|it| it.trim().is_empty());
        // (a tab, say)
        let odd = Some(error.span.start as usize..error.span.end as usize).filter(is_blank);
        let odd = odd.map(|it| (lines.item_around(&plain, it.start).end, it, NOTHING));
        let by_lines = (blamed.into_iter().flatten().filter(at_fault)).flat_map(|line| {
            let end = item(line).end;
            tries(&plain, &lines, line).map(move |(stretch, with)| (end, stretch, with))
        });
        let found = (odd.into_iter().chain(by_lines))
            .filter(|(_, it, with)| !it.is_empty() && (*with != HOLE_APART || is_blank(it)))
            .take_while(|_| left.get() > 0)
            .find_map(|(end, stretch, with)| {
                let tried = put_aside(text, &stretch, with);
                let parses = error_in(&tried[..end.max(stretch.end)]).is_none();
                (parses && tried != *text).then_some((tried, stretch, with))
            });
        let Some((tried, stretch, with)) = found else {
            next = Some(error);
            break;
        };
        // (a `use … syntax` line can't be put aside: the text below would parse differently)
        let mut words = plain[stretch.clone()].split(|c: char| !c.is_alphabetic());
        if with == NOTHING && words.any(|it| it == "use") && words.any(|it| it == "syntax") {
            return None;
        }
        let is_an_item = with == NOTHING && lines.0.iter().any(|it| it.start == stretch.start);
        let is_a_mark = |word: &&str| MARKS.contains(word);
        let declares = (plain[stretch.clone()].split_whitespace()).find(|word| !is_a_mark(word));
        let span = Span::new(stretch.start, stretch.end);
        (so_far.aside).retain(|it| it.span.start < span.start);
        so_far.aside.push(Aside {
            span,
            declares: declares.filter(|_| is_an_item).map(str::to_owned),
        });
        if !so_far.errors.contains(&error) {
            so_far.errors.push(error);
        }
        next = error_in(&tried);
        so_far.text = tried;
    }
    let Some(error) = next else {
        return Some(so_far);
    };
    // (no try held: all from this top-level item on is put aside)
    let plain = without_comments(&so_far.text);
    let lines = Lines::of(&plain);
    let line = lines.blamed(error.span.start as usize)[0]?;
    let rest = lines.0[lines.outermost(line)].start..written.len();
    so_far.text = put_aside(&so_far.text, &rest, NOTHING);
    read(&so_far.text).ok()?;
    let span = Span::new(rest.start, rest.end);
    (so_far.aside).retain(|it| it.span.start < span.start);
    let declares = None;
    so_far.aside.push(Aside { span, declares });
    so_far.errors.push(error);
    Some(so_far)
}

/// `text` with blanks for its comments, except an unclosed `{-`.
pub(super) fn without_comments(text: &str) -> String {
    let mut plain = text.as_bytes().to_vec();
    let ends = |(_, it): &(_, _)| *it != crate::token::Comment::Block { closed: false };
    for (at, _) in crate::token::comments(text, 0, text.len()).filter(ends) {
        let bytes = plain[at.start as usize..at.end as usize].iter_mut();
        bytes.filter(|it| **it != b'\n').for_each(|it| *it = b' ');
    }
    String::from_utf8(plain).expect("whole characters were replaced")
}

fn put_aside(text: &str, stretch: &Range<usize>, with: With) -> String {
    let blank = |byte: u8| if byte == b'\n' { '\n' } else { ' ' };
    let mut blanks: String = text[stretch.clone()].bytes().map(blank).collect();
    blanks.replace_range(..with.len(), with);
    [&text[..stretch.start], &blanks, &text[stretch.end..]].concat()
}

/// The stretches to try where `line` is blamed, from it outward.
fn tries<'t>(
    text: &'t str,
    lines: &'t Lines,
    line: usize,
) -> impl Iterator<Item = (Range<usize>, With)> + 't {
    std::iter::successors(Some(line), |it| lines.above(*it)).flat_map(move |it| {
        let whole = lines.with_what_continues(it);
        // (a last line that begins with a closing bracket may close what was opened above)
        let last = text[whole.clone()].rsplit_once('\n');
        let short = last.filter(|(_, last)| closes(last.trim_start()));
        let short = whole.start..whole.start + short.map_or(0, |(it, _)| it.trim_end().len());
        // (in a `do` block a hole can stand for all the lines that are left)
        let rest = (lines.above(it)).map(|above| whole.start..lines.with_what_continues(above).end);
        (probes(text, &whole).take(4).map(|inside| (inside, NOTHING)))
            .chain(right_sides(text, &short))
            .chain(right_sides(text, &whole))
            .chain(rest.map(|rest| (rest, HOLE)))
            .chain([(whole, NOTHING)])
    })
}

/// What each outermost `{! … !}` in `within` holds, if anything.
fn probes<'t>(
    text: &'t str,
    within: &Range<usize>,
) -> impl Iterator<Item = Range<usize>> + use<'t> {
    let (mut depth, mut from) = (0usize, 0);
    let end = within.end.saturating_sub(1);
    (within.start..end).filter_map(move |at| {
        match &text.as_bytes()[at..at + 2] {
            b"{!" => {
                from = if depth == 0 { at + 2 } else { from };
                depth += 1;
            }
            b"!}" if depth > 0 && at >= from => {
                depth -= 1;
                let holds = depth == 0 && !text[from..at].trim().is_empty();
                return holds.then_some(from..at);
            }
            _ => {}
        }
        None
    })
}

/// What follows the first `=`, `←` or `↦` of `within` that stands in no bracket: up to a `where`, and up to the end. Where nothing follows, a blank that
/// has room for a hole.
fn right_sides(
    text: &str,
    within: &Range<usize>,
) -> impl Iterator<Item = (Range<usize>, With)> + use<> {
    let place = |word: &str| word.as_ptr() as usize - text.as_ptr() as usize;
    let mut words = text[within.clone()].split_whitespace();
    let mut depth = 0i32;
    let sign = words.find(|word| {
        let found = depth == 0 && matches!(*word, "=" | "←" | "↦");
        depth += word.matches(['(', '[', '{', '⦃']).count() as i32;
        depth -= word.matches([')', ']', '}', '⦄']).count() as i32;
        found
    });
    let after = sign.map(|sign| place(sign) + sign.len());
    let first = words.clone().next().filter(|word| *word != "where");
    let sides = match (after, first) {
        (Some(_), Some(first)) => {
            let cut = words.find(|word| *word == "where").map(place);
            let cut = cut.map(|cut| text[..cut].trim_end().len());
            [cut, Some(within.end)].map(|end| Some((place(first)..end?, HOLE)))
        }
        // (the last line break before what follows stays)
        (Some(after), None) => {
            let rest = &text[after..];
            let blanks = &rest[..rest.len() - rest.trim_start().len()];
            let is_the_end = blanks.len() == rest.len();
            let room = (blanks.rfind('\n').filter(|_| !is_the_end)).unwrap_or(blanks.len());
            let fits = blanks.is_ascii() && room >= HOLE_APART.len();
            let there = after..after + HOLE_APART.len();
            [fits.then_some((there, HOLE_APART)), None]
        }
        (None, _) => [None, None],
    };
    sides.into_iter().flatten()
}

fn closes(words: &str) -> bool {
    words.starts_with([')', ']', '}', '⦄']) || words.starts_with("!}")
}

/// A line that is not blank.
struct Line {
    /// its first character
    start: usize,
    /// just past its last character
    end: usize,
    /// in bytes; one more if it begins with a closing bracket, which may stand at its block's column and continues the line above
    indent: usize,
}

/// The lines of a text that has no comments ([`without_comments`]).
pub(super) struct Lines(Vec<Line>);

impl Lines {
    pub(super) fn of(text: &str) -> Lines {
        let mut from = 0;
        let all = text.split_inclusive('\n').filter_map(|line| {
            let begins = from;
            from += line.len();
            let words = line.trim_start();
            let indent = line.len() - words.len();
            (!words.is_empty()).then(|| Line {
                start: begins + indent,
                end: begins + line.trim_end().len(),
                indent: indent + usize::from(closes(words)),
            })
        });
        Lines(all.collect())
    }

    /// The lines to blame for an error at `at`. An error at a line's first character mostly says that the line before it is unfinished.
    fn blamed(&self, at: usize) -> [Option<usize>; 2] {
        let begun = self.0.partition_point(|line| line.start < at);
        let here = self.0.get(begun).is_some_and(|line| line.start == at);
        let (before, here) = (begun.checked_sub(1), here.then_some(begun));
        [before.or(here), before.and(here)]
    }

    /// The line with those below it that are indented further.
    fn with_what_continues(&self, line: usize) -> Range<usize> {
        let further = |next: &&Line| next.indent > self.0[line].indent;
        let last = self.0[line + 1..].iter().take_while(further).last();
        self.0[line].start..last.unwrap_or(&self.0[line]).end
    }

    /// The nearest line above that is indented less.
    fn above(&self, line: usize) -> Option<usize> {
        let indent = Some(self.0[line].indent).filter(|it| *it > 0)?;
        self.0[..line].iter().rposition(|it| it.indent < indent)
    }

    fn outermost(&self, line: usize) -> usize {
        let up = std::iter::successors(Some(line), |it| self.above(*it));
        up.last().unwrap_or(line)
    }

    /// The signature, clause or other item of the file, or of a `module` or `mutual` block, in which `at` lies, with the blanks after it.
    pub(super) fn item_around(&self, text: &str, at: usize) -> Range<usize> {
        let begun = self.0.partition_point(|line| line.start <= at);
        let holds_items = |line: &usize| {
            let mut words = text[self.0[*line].start..].split_whitespace();
            let first = words.find(|it| *it != "pub");
            matches!(first, Some("module" | "mod" | "mutual"))
        };
        let up = |it: &usize| self.above(*it).filter(|above| !holds_items(above));
        let line = std::iter::successors(begun.checked_sub(1), up).last();
        let whole = line.map_or(0..0, |line| self.with_what_continues(line));
        let next = self.0.partition_point(|line| line.start < whole.end);
        whole.start..self.0.get(next).map_or(text.len(), |line| line.start)
    }
}
