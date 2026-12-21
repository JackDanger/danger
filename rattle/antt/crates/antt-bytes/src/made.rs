// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A name is a dotted run of SEGMENTS, and a segment is either a user's or one that antt made. The kernel keeps the name as the string that is printed here.
//!
//! Other code has this from `antt_text::names`. `antt-tree` compiles this file by its path, so it names nothing else of this crate.

use std::fmt::{Display, Formatter, Result};

/// What a segment that antt made begins with. No name of the surface language holds it, escaped or not, so a name reads back as the segments that it was printed from.
const MARK: char = '@';

/// One segment of a name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Segment<'n> {
    /// What a text or a host declared. (A core file may take any string for a name, so this is all that is not [`Segment::Made`].)
    User(&'n str),
    Made(Made<'n>),
}

/// A segment that antt made: one case for each source of names.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Made<'n> {
    /// `f.@3`: a motive, a case or a solution that is worth sharing
    Shared(u32),
    /// `f.@call-1`: the term that a tactic's call gave in a clause of `f`
    Call(u32),
    /// `x.@unfold-1`: the constant that an `unfold … in` of `x` stands for
    Form(u32),
    /// `@passing-0`: a definition that is admitted for one question and then withdrawn
    Passing(u32),
    /// `f.@clauses`: the equations of those clauses of `f` that call a function of its block
    Clauses,
    /// `f.@where.g`: what follows is a function of a `where` block of `f`
    Where,
    /// `f.@where.g.@again-2`: the second definition that would have the name before it
    Again(u32),
    /// `f.@unfolding`: the definition that holds the body of a sealed `f`
    Unfolding,
    /// `h.@abbrev`: the twin of an `abbrev` of a `module _` block
    Abbrev,
    /// `hint.@generated`: what stands before it is a hint, and no text's name
    Generated,
    /// `Y.@belows`: the record of the `Below`s of a `mutual` signature, whose first sort is `Y`
    Belows,
    /// `f.@elim`: the variable to which the compiler of matches binds the eliminator of `f`
    Eliminator,
    /// `M.@{even,odd}`: the proposition symbol under which these definitions of `M` unfold. It is the last segment, and holds what stands between the braces.
    Symbol(&'n str),
}

impl Made<'_> {
    /// The name that goes on from `of` with this segment.
    pub fn below(self, of: &str) -> String {
        format!("{of}.{self}")
    }

    /// [`Made::below`] read back: what `name` goes on from, if this is its last segment.
    pub fn above(self, name: &str) -> Option<&str> {
        let (of, last) = cut_before_its_last(name);
        of.filter(|_| Made::at_the_start_of(last) == Some((self, "")))
    }

    /// The segment with which `text` begins, if antt made it, and what follows it.
    pub fn at_the_start_of(text: &str) -> Option<(Made<'_>, &str)> {
        let text = text.strip_prefix(MARK)?;
        if let Some(members) = text.strip_prefix('{') {
            let (members, rest) = members.split_once('}')?;
            return Some((Made::Symbol(members), rest));
        }
        let (word, rest) = text.split_at(text.bytes().take_while(u8::is_ascii_lowercase).count());
        let (numbered, rest): (fn(u32) -> Made<'static>, _) = match word {
            "where" => return Some((Made::Where, rest)),
            "unfolding" => return Some((Made::Unfolding, rest)),
            "abbrev" => return Some((Made::Abbrev, rest)),
            "generated" => return Some((Made::Generated, rest)),
            "belows" => return Some((Made::Belows, rest)),
            "elim" => return Some((Made::Eliminator, rest)),
            "clauses" => return Some((Made::Clauses, rest)),
            "" => (Made::Shared, rest),
            "call" => (Made::Call, rest.strip_prefix('-')?),
            "unfold" => (Made::Form, rest.strip_prefix('-')?),
            "passing" => (Made::Passing, rest.strip_prefix('-')?),
            "again" => (Made::Again, rest.strip_prefix('-')?),
            _ => return None,
        };
        let (digits, rest) = rest.split_at(rest.bytes().take_while(u8::is_ascii_digit).count());
        let k = (digits.parse().ok()).filter(|_| digits == "0" || !digits.starts_with('0'))?;
        Some((numbered(k), rest))
    }
}

impl Display for Made<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Made::Shared(k) => write!(f, "{MARK}{k}"),
            Made::Call(k) => write!(f, "{MARK}call-{k}"),
            Made::Form(k) => write!(f, "{MARK}unfold-{k}"),
            Made::Passing(k) => write!(f, "{MARK}passing-{k}"),
            Made::Clauses => write!(f, "{MARK}clauses"),
            Made::Where => write!(f, "{MARK}where"),
            Made::Again(k) => write!(f, "{MARK}again-{k}"),
            Made::Unfolding => write!(f, "{MARK}unfolding"),
            Made::Abbrev => write!(f, "{MARK}abbrev"),
            Made::Generated => write!(f, "{MARK}generated"),
            Made::Belows => write!(f, "{MARK}belows"),
            Made::Eliminator => write!(f, "{MARK}elim"),
            Made::Symbol(members) => write!(f, "{MARK}{{{members}}}"),
        }
    }
}

impl Display for Segment<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Segment::User(text) => f.write_str(text),
            Segment::Made(made) => made.fmt(f),
        }
    }
}

/// What stands before the last segment of `name`, if anything does, and that segment's text. (A symbol's members may hold dots.)
fn cut_before_its_last(name: &str) -> (Option<&str>, &str) {
    let brace = name.strip_suffix('}').and_then(|it| it.find('{'));
    match name[..brace.unwrap_or(name.len())].rfind('.') {
        Some(dot) => (Some(&name[..dot]), &name[dot + 1..]),
        None => (None, name),
    }
}

/// The segments of `name`, a kernel name or what is shown of one.
pub fn segments(name: &str) -> impl DoubleEndedIterator<Item = Segment<'_>> {
    let (before, last) = cut_before_its_last(name);
    let texts = before.into_iter().flat_map(|it| it.split('.'));
    (texts.chain([last])).map(|text| match Made::at_the_start_of(text) {
        Some((made, "")) => Segment::Made(made),
        _ => Segment::User(text),
    })
}

/// The first segment of `name`, if antt made it.
pub fn made_first(name: &str) -> Option<Made<'_>> {
    match segments(name).next()? {
        Segment::Made(made) => Some(made),
        Segment::User(_) => None,
    }
}

/// The last segment of `name`, if antt made it.
pub fn made_last(name: &str) -> Option<Made<'_>> {
    match segments(name).next_back()? {
        Segment::Made(made) => Some(made),
        Segment::User(_) => None,
    }
}

/// A name as a text declares it, without the named blocks around: `f` of `X.f`.
pub fn bare(declared: &str) -> &str {
    &declared[made_for(declared).rfind('.').map_or(0, |dot| dot + 1)..]
}

/// The name of the function `g` of a `where` block of `f`.
pub fn where_bound(f: &str, g: &str) -> String {
    format!("{}.{g}", Made::Where.below(f))
}

/// Whether antt made the definition of this name, and numbered it. ([`Made::Belows`] and [`Made::Clauses`] count too: of each signature or function there is one.)
pub fn numbered_by_antt(name: &str) -> bool {
    use Made::{Again, Belows, Call, Clauses, Form, Passing, Shared};
    matches!(
        made_last(name),
        Some(Shared(_) | Call(_) | Form(_) | Passing(_) | Again(_) | Belows | Clauses)
    )
}

/// Whether the definition of this name holds the term of a tactic's call.
pub fn names_a_calls_term(name: &str) -> bool {
    matches!(made_last(name), Some(Made::Call(_)))
}

/// Whether `name` is that of the constant of an `unfold … in`.
pub fn names_a_form(name: &str) -> bool {
    matches!(made_last(name), Some(Made::Form(_)))
}

/// Whether the definition of this name holds a part of a declaration's text that antt lifted out of it: a function of a `where` block, a sealed body, a twin.
pub fn lifted_out(name: &str) -> bool {
    use Made::{Abbrev, Unfolding, Where};
    segments(name).any(|it| matches!(it, Segment::Made(Where | Unfolding | Abbrev)))
}

/// The name of the declaration for which antt made the definition `name`, or `name` itself.
pub fn made_for(name: &str) -> &str {
    let (mut end, mut all) = (0, segments(name));
    let first = all.find_map(|it| match it {
        Segment::User(text) => {
            end += text.len() + 1;
            None
        }
        Segment::Made(made) => Some(made),
    });
    match first {
        None | Some(Made::Symbol(_)) => name,
        Some(_) => &name[..end.saturating_sub(1)],
    }
}

/// The kernel name of a proposition symbol read back: what it begins with, its module's name with the dot, and the own names of the definitions that
/// unfold under it. `lib.M.`, `even` and `odd` for `lib.M.@{even,odd}`. `None` if the name is not so made.
pub fn symbol_parts(symbol: &str) -> Option<(&str, Vec<&str>)> {
    let made @ Made::Symbol(members) = made_last(symbol)? else {
        return None;
    };
    let home = made.above(symbol).map_or(0, |module| module.len() + 1);
    Some((&symbol[..home], members.split(',').collect()))
}

/// The whole names by which a line assumes the symbol: its members, or its own name if a text has declared it.
pub fn names_for_a_symbol(symbol: &str) -> Vec<String> {
    let members = symbol_members(symbol);
    match members.is_empty() {
        true => vec![symbol.to_string()],
        false => members,
    }
}

/// The whole names of those definitions ([`symbol_parts`]): `lib.M.even` and `lib.M.odd`. Empty if the name is not so made.
pub fn symbol_members(symbol: &str) -> Vec<String> {
    let whole =
        |(home, own): (&str, Vec<&str>)| own.iter().map(|own| format!("{home}{own}")).collect();
    symbol_parts(symbol).map_or_else(Vec::new, whole)
}
