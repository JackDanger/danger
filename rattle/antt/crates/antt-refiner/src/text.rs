// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the text holds, by its form alone.

use crate::{El, Res};
use antt_tree::finding::{CannotInfer, Matter};
use antt_tree::made::Ask;
use antt_tree::syntax::{Binder, DeclKind, List, Tm as Text, TmId};
use antt_tree::{Finding, Tree};
use antt_values::hash::Set;
use antt_values::write::mention;
use antt_values::{Node, Tm};

/// The name of a member of the group.
pub const MEMBER: u8 = 1;
pub const HOLE: u8 = 2;
pub const UNFOLD: u8 = 4;
const REFUSED: u8 = 8;
/// The name of the group's first declaration.
pub const ITSELF: u8 = 16;

/// For each term, what it holds.
#[derive(Default)]
pub struct Holds {
    /// of the whole tree
    any: u8,
    /// what does not count while a statement is read
    apart: u8,
    each: Vec<u8>,
}

impl Holds {
    pub fn of(tree: &Tree) -> Holds {
        let own = |k| match tree[TmId::new(k)] {
            Text::Sibling(d) if d == tree.root() => MEMBER | ITSELF,
            Text::Sibling(_) => MEMBER,
            Text::Hole { .. } => HOLE,
            Text::Unfold(..) => UNFOLD,
            Text::Refused(_) => REFUSED,
            _ => 0,
        };
        let any = (0..tree.tms()).fold(0, |any, k| any | own(k));
        let mut each = Vec::new();
        if any & (MEMBER | HOLE) != 0 {
            each.resize(tree.tms(), 0);
            tree.parts_first(|t| {
                let mut it = own(t.ix());
                tree.kids(t, |kid| it |= each[kid.ix()]);
                each[t.ix()] = it;
            });
        }
        Holds {
            any,
            apart: 0,
            each,
        }
    }
}

const READ: u8 = 1;
const PASSED: u8 = 2;
/// Of one of its readings nothing has come, whatever the others give.
const LOST: u8 = 4;
const IN_RESERVE: u8 = 8;
const AS_A_DIMENSION: u8 = 16;

/// For each term, whether its rule has ended or a rule has passed it over; and what each change replaced, for a trial that is dropped.
#[derive(Default)]
pub struct Reading {
    each: Vec<u8>,
    was: Vec<(TmId, u8)>,
    /// it was passed over, and nothing has been read since
    passed: Option<TmId>,
    /// the item, constructor or universe that a term was read as
    named: Vec<(TmId, u64)>,
    /// the group has a hole, and stands by its signatures
    pub by_signatures: bool,
}

impl Reading {
    pub fn of(tree: &Tree) -> Reading {
        let each = vec![0; tree.tms()];
        Reading {
            each,
            ..Default::default()
        }
    }

    fn set(&mut self, e: TmId, to: impl Fn(u8) -> u8) {
        if let Some(it) = self.each.get_mut(e.ix())
            && to(*it) != *it
        {
            self.was.push((e, *it));
            *it = to(*it);
        }
    }

    pub fn in_reserve(&self) -> impl Iterator<Item = TmId> {
        let all = (0..self.each.len()).filter(|&k| self.each[k] & IN_RESERVE != 0);
        all.map(TmId::new)
    }

    pub fn mark(&self) -> [usize; 2] {
        [self.was.len(), self.named.len()]
    }

    pub fn back_to(&mut self, [was, named]: [usize; 2]) {
        (self.was.drain(was..).rev()).for_each(|(e, it)| self.each[e.ix()] = it);
        self.named.truncate(named);
    }
}

/// The rules by which written text is not read.
pub enum Rule {
    /// it stands on a face that cannot hold (s4 §4.1)
    DeadFace,
    /// a variable or literal at which a printed blank stands (s4 §4.7)
    PrintedBlank,
    /// `elim y [ ]` as a whole body, which the match compiler reads (matches 4.8)
    NoCase,
    /// the bare name of an item in a tactic's list, which the tactic reads (s4 §4.13)
    Name,
    /// the term of an `or_else` that does not stand, and one that a tactic may leave
    Reserve,
    /// in the lists of a `first_of`, it cannot be read without a call that gave no term (s4 §4.13)
    NeedsACall,
    /// it has gone to the kernel, and was then withdrawn with a try (s4 §4.13)
    Withdrawn,
    /// the name that an `open` line opens is read, and put where a field of it is used (s4 §4.12)
    OpensAName,
    /// a `use` line that passes on what another passes lists that one's terms (s4 §4.12)
    PassesOn,
}

impl El<'_, '_> {
    /// The rule of this term has ended.
    #[inline]
    pub fn mark_read(&mut self, e: TmId) {
        if self.read.passed != Some(e) {
            self.read.passed = None;
            self.read.set(e, |it| it | READ);
        }
    }

    pub fn mark_read_as_a_dimension(&mut self, e: TmId) {
        self.mark_read(e);
        self.read.set(e, |it| it | ((it & READ) * AS_A_DIMENSION));
    }

    /// The term's head is this node, which the kernel is to see. (What may be written as a literal tells nothing.)
    #[inline]
    pub fn mark_read_as(&mut self, e: TmId, node: Tm) {
        if !matches!(self.m.node(node), Node::Con(c, _) if self.m.may_be_a_literal(c)) {
            (self.read.named).extend(mention(self.m, node).map(|it| (e, it)));
        }
    }

    /// What was to be made of this term has been given up.
    pub fn mark_lost(&mut self, e: TmId) {
        self.read.set(e, |it| it | LOST);
    }

    pub fn pass_over(&mut self, e: TmId, rule: Rule) {
        let reserve = IN_RESERVE * u8::from(matches!(rule, Rule::Reserve));
        self.read.passed = Some(e);
        self.read.set(e, |it| it | PASSED | reserve);
    }

    pub fn is_only_passed_over(&self, e: TmId) -> bool {
        self.read.each.get(e.ix()) == Some(&PASSED)
    }

    /// Passes over the term, though parts of it have been read. What was lost in it since the mark goes with it.
    pub fn pass_over_all(&mut self, e: TmId, [since, _]: [usize; 2], _: Rule) {
        let (was, each) = (&self.read.was, &self.read.each);
        let new = |it: &&(TmId, u8)| it.1 & LOST == 0 && each[it.0.ix()] & LOST != 0;
        for t in Vec::from_iter(was.iter().skip(since).filter(new).map(|it| it.0)) {
            if self.find_text(e, |it| it == t).is_some() {
                self.read.set(t, |it| it & !LOST);
            }
        }
        self.read.set(e, |it| it & LOST | PASSED);
    }

    /// What has been read since the mark is in no part.
    pub fn forget_read(&mut self, mark: [usize; 2], _: Rule) {
        self.read.named.truncate(mark[1]);
    }

    /// The terms that stand in no other.
    fn outermost(&self, all: &mut Vec<TmId>) {
        let (tree, mut left) = (self.tree, vec![self.tree.root()]);
        while let Some(d) = left.pop() {
            let mut types = |binders: List<Binder>| all.extend(tree[binders].iter().map(|b| b.ty));
            match tree[d].kind {
                DeclKind::Function { ty, clauses } => {
                    all.push(ty);
                    let whole = self.mode.ask == Ask::Whole && !self.sketch;
                    for it in tree[clauses].iter().filter(|_| whole) {
                        left.extend(&tree[it.wheres]);
                        all.push(it.body);
                    }
                }
                DeclKind::Data { params, ty, cons } => {
                    types(params);
                    all.extend([ty].into_iter().chain(tree[cons].iter().map(|it| it.ty)));
                }
                DeclKind::Record {
                    params, ty, fields, ..
                } => {
                    types(params);
                    all.extend([ty].into_iter().chain(tree[fields].iter().map(|it| it.ty)));
                }
                DeclKind::Mutual(members) => left.extend(&tree[members]),
                DeclKind::Open { value, .. } => all.extend((!self.sketch).then_some(value)),
                DeclKind::Ruleset(_) => {}
            }
        }
    }

    /// Of what is admitted, each term has been read, or stands in text that a rule passes over; and what a term names, the kernel has seen.
    /// Not seen: a term that is dropped after its check, if it names variables alone, or what stands elsewhere too.
    pub fn all_text_is_read(&self) -> Res {
        let (tree, mut work) = (self.tree, Vec::new());
        // (a run up to an `open` line admits nothing, and what is derived has no text)
        let stands = !self.sketch || self.read.by_signatures;
        if !stands || !matches!(self.mode.ask, Ask::Whole | Ask::Statement) {
            return Ok(());
        }
        let lost = self.read.each.iter().position(|it| it & LOST != 0);
        work.extend(lost.filter(|_| !self.sketch).map(TmId::new));
        let blocks = tree[tree.blocks].iter().flat_map(|it| &tree[it.params]);
        work.extend(blocks.map(|b| b.ty));
        self.outermost(&mut work);
        let mut seen = vec![false; tree.tms()];
        while let Some(e) = work.pop() {
            let it = self.read.each[e.ix()];
            if std::mem::replace(&mut seen[e.ix()], true) || it & !IN_RESERVE == PASSED {
                continue;
            }
            // (a blank says nothing)
            if it & (READ | LOST) != READ && !matches!(tree[e], Text::Blank) {
                let unread = || Finding::internal(tree.at(e), "antt did not check this text");
                return Err(self.no_that_hides(e).unwrap_or_else(unread));
            }
            if it & AS_A_DIMENSION == 0 && self.built_as_a_dimension(e) {
                return Err(CannotInfer::DimensionWhereATermIsRead.at(tree.at(e)));
            }
            // (a name at the head is read with what it heads)
            let head = match tree[e] {
                Text::App(h, _) | Text::Section(h, _) => Some(h).filter(|&h| {
                    tree[h].is_spine() && !matches!(tree[h], Text::Proj(..) | Text::ProjN(..))
                }),
                _ => None,
            };
            // (and what a name passes is read with the name)
            if !matches!(tree[e], Text::Global(..) | Text::Derived { .. }) {
                tree.kids(e, |kid| {
                    work.extend(Some(kid).filter(|&kid| Some(kid) != head))
                });
            }
        }
        if let DeclKind::Open { defines: false, .. } = tree[tree.root()].kind {
            return Ok(());
        }
        let put = Set::from_iter(self.items.writer.mentions[..self.items.mentioned].iter());
        let named = &self.read.named;
        (named.iter().filter(|it| put.contains(&it.1))).for_each(|it| seen[it.0.ix()] = false);
        let lost = (named.iter())
            .find(|it| seen[it.0.ix()] && self.read.each[it.0.ix()] & !IN_RESERVE != PASSED);
        lost.map_or(Ok(()), |&(e, _)| {
            let what = "the kernel did not check this text";
            Err(Finding::internal(tree.at(e), what))
        })
    }

    pub fn names_a_member(&self, t: TmId) -> bool {
        self.group_holds(MEMBER) && self.decls.holds.each[t.ix()] & MEMBER != 0
    }

    /// Text that the scope pass refused refuses the group, read or not, but in a hole.
    pub fn no_text_is_refused(&self) -> Res {
        let (tree, mut all) = (self.tree, Vec::new());
        for t in (0..if self.group_holds(REFUSED) {
            tree.tms()
        } else {
            0
        })
            .map(TmId::new)
        {
            match tree[t] {
                Text::Refused(k) => all.push((tree.at(t), k, t)),
                Text::Hole {
                    contents: Some(e), ..
                } => tree.walk(e, |inside| {
                    all.retain(|it| it.2 != inside);
                    true
                }),
                _ => {}
            }
        }
        let first = all.into_iter().min();
        first.map_or(Ok(()), |(at, k, _)| {
            Err(Finding::new(at, Matter::BySession(k)))
        })
    }

    pub fn has_a_hole(&self, t: TmId) -> bool {
        self.group_holds(HOLE) && self.decls.holds.each[t.ix()] & HOLE != 0
    }

    pub fn group_holds(&self, what: u8) -> bool {
        self.decls.holds.any & !self.decls.holds.apart & what != 0
    }

    /// Also while its statement is read.
    pub fn group_holds_a_form(&self) -> bool {
        self.decls.holds.any & UNFOLD != 0
    }

    /// While these texts of a statement are read, no form counts but theirs; none: all count again.
    pub fn reads_a_statement(&mut self, texts: Option<&[TmId]>) {
        let form = |t| matches!(self.tree[t], Text::Unfold(..));
        let none = |all: &[TmId]| !all.iter().any(|&t| self.find_text(t, form).is_some());
        let none = self.group_holds(UNFOLD) && texts.is_some_and(none);
        self.decls.holds.apart = if none { UNFOLD } else { 0 };
    }

    /// The first term in `t`, as it is written, of which `wanted` holds.
    pub fn find_text(&self, t: TmId, wanted: impl Fn(TmId) -> bool) -> Option<TmId> {
        let (mut found, mut seen) = (None, antt_values::Set::default());
        self.tree.walk(t, |t| {
            found = found.or(wanted(t).then_some(t));
            found.is_none() && seen.insert(t)
        });
        found
    }
}
