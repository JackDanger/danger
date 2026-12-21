// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The facts of a case: what each brings, when records are opened, and how a proof at hand is found.

use super::list::Listed;
use super::proof::{Of, P, Pf, Under, V};
use super::says::{Says, St, Statement};
use super::search::Goal;
use super::terms::{Brought, Code, Head, N};
use super::told::Count;
use super::told::OrBroken;
use super::trail::{Lists, Number, Once, Stack, Table, kept, undone};
use super::{Search, Stop, Try};
use crate::omega::kit::K;
use antt_values::cube::FIELDS;
use antt_values::{Entry, Map, Name, RecId, Set, Sort, Tag, Val, View};

/// The most records at hand in one case.
const RECORDS: u64 = 25_000;
/// The most records of data that a case opens.
const DATA: usize = 64;
/// The steps in which to tell whether a record is large or two types convert; more for types of one text, or a part of the goal.
const A_LOOK: u64 = 2_000;
const CONVERTS: u64 = 20_000;
/// So many facts of the goal's shape are held against it by their parts.
const ALIKE: usize = 8;
/// A *chain* is a record that opens a field which is a record again. So many links of it are near.
const NEAR: u32 = 4;
/// Opening a record counts as so much work for each new term, and as so much at most.
const A_TERM: u64 = 300;
const A_RECORD: u64 = 1_000;
/// The work at which the goal is first attempted on part of a chain; the steps and splits of an attempt; the steps of all that fail.
const FIRST_ATTEMPT: u64 = 100_000;
const AN_ATTEMPT: u64 = 40_000;
const FEW_SPLITS: u64 = 6;
const ALL_ATTEMPTS: u64 = 240_000;

/// How chains of records are read.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Chains {
    #[default]
    ByLayers,
    /// an opened field is read with its record
    Whole,
    /// the same, and far down the chain the other fields wait
    Near,
}

/// The attempts on part of a chain.
#[derive(Default)]
pub struct Chain {
    toll: u64,
    attempts: u32,
    lost: u64,
    /// the text's records at any depth, how many have been gone through, and their fields by the shapes of their types
    records: Vec<Fact>,
    walked: usize,
    fields: Map<(u8, u32), Vec<Fact>>,
    /// the answers of `is_large`
    large: Map<Val, bool>,
}

/// The steps within which a hypothesis is read at once.
const QUICK: u64 = 30_000;
/// How often functions are taken at the goal's variables ahead of the splits.
const EARLY: u64 = 32;
/// With how many types that are written otherwise a type is compared.
const WRITINGS: usize = 12;

undone! {
    pub struct Facts {
        /// hypotheses that were not read within `QUICK`, and how many of them have come in since
        slow: Stack<Fact>,
        waited: Number,
        /// how often a function was taken at a variable of the goal
        at_variables: Number,
        /// all that the case knows, in order
        pub all: Stack<Fact>,
        /// the sums among them
        pub sums: Stack<(St, P)>,
        /// the functions among them, which premises.rs and keys.rs take up
        pub functions: Stack<Fact>,
        /// those that are terms of the text and bind a variable
        of_the_text: Once<P>,
        /// the records among them, and how many have been opened
        records: Stack<Fact>,
        pub opened: Number,
        /// how far they have been gone through for those that the goal binds
        goals_opened: Number,
        /// for a field that its record opens: how many such fields lead to it; the records that were opened ahead of their layer
        links: Table<P, u32>,
        in_place: Once<P>,
        /// the declared records that are keys, and the types at hand of those that are not
        keyed: Once<RecId>,
        named: Lists<RecId, St>,
        /// those of the latter that package laws or have a private field, and how many of these are in sight
        predicates: Stack<St>,
        predicates_seen: Number,
        /// records that state nothing, which are opened once data is asked for
        data: Stack<Fact>,
        data_opened: Number,
        /// the records that wait until nothing else helps
        large: Stack<Fact>,
        pub large_opened: Number,
        /// the first proof of each statement, and of each type as a term
        by_statement: Table<St, P>,
        by_type: Table<N, Fact>,
        /// how many facts are sorted by shape; for each shape, how many have their types in the graph
        typed: Number,
        by_shape: Lists<(u8, u32), Fact>,
        shapes_typed: Table<(u8, u32), usize>,
        /// how many joins have been looked at, and the stuck types whose proofs were read at what they compute to
        joins: Number,
        read_anew: Once<N>,
        /// how many terms in sight have been looked at; the calls in constructors' fields and those that are projected, and how many
        /// of each are facts
        looked_at: Number,
        calls: [Once<N>; 2],
        calls_known: [Number; 2],
        /// which function was taken at which of the goal's variables
        taken: Once<(P, V)>,
        /// the functions that were asked whether their ends drop the argument
        dropped: Once<P>,
        /// for what a function gave at such a variable, the first variable at which it is taken in turn
        taken_from: Table<P, usize>,
    }
}

#[derive(Clone, Copy)]
pub struct Fact {
    pub says: St,
    pub by: P,
    pub from: From,
}

/// Where a fact comes from.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum From {
    /// by its place in `Call::list`
    List(u32),
    /// a variable in reach, by its level, or a field of one
    Reach(u32),
    /// a field of a large record, by the level of that variable
    Large(u32),
    Goal,
    Case,
    Instance,
}

impl Search<'_, '_, '_> {
    /// Takes in the entries that are facts, then the variables in reach, the last bound first.
    pub fn know_the_text(&mut self) -> Try {
        let (call, cx) = (self.call, self.call.cx);
        for (k, it) in (0..).zip(&call.list) {
            let f = &it.function;
            let whole = !(it.is_a_lemma || it.bare && it.filled.is_some());
            let whole = whole.then(|| self.tc.at_level_0(cx, (f.term, f.ty), &f.levels));
            for (term, ty) in whole.into_iter().chain(it.filled) {
                let (says, by) = (self.stated(ty), self.pf(Pf::Tm(term), Of::Type(ty)));
                // (a lemma ends in a statement, also one whose variables are all looked up)
                if !(it.bare && it.filled.is_some() && self.says(says) == Says::Data) {
                    self.know(says, by, From::List(k))?;
                }
            }
        }
        let listed = |it: &Listed| {
            self.tc
                .m
                .terms
                .var(it.function.term)
                .map(|x| cx.depth - 1 - x)
        };
        let listed = Set::from_iter(call.list.iter().filter_map(listed));
        for l in (self.tc.reach.clone().into_iter().rev()).filter(|&l| l < cx.depth) {
            let a_term = matches!(self.tc.m.entry_at(cx, l), Entry::Var | Entry::Let);
            if !a_term || !self.tc.in_sight(l) || listed.contains(&l) {
                continue;
            }
            let (ty, x) = (self.tc.m.type_at(cx, l), self.tc.var(cx, l));
            let (says, by) = (self.stated(ty), self.pf(Pf::Tm(x), Of::Type(ty)));
            let an_instance = (self.tc.entries.get(l as usize)).is_some_and(|it| it.instance);
            let (mark, from) = (self.mark(), From::Reach(l));
            let steps = if !self.reads_at_length() {
                QUICK
            } else {
                self.tc.room()
            };
            let read = self.at_a_look(steps, |s| {
                let laws = an_instance && s.says(says) == Says::Record && s.has_operations(ty);
                if !(laws || s.is_large(ty)) {
                    return s.know(says, by, from);
                }
                let from = From::Large(l);
                if !laws && s.tells_of_the_goal(says, l) {
                    return s.know(says, by, from);
                }
                s.facts.large.push(Fact { says, by, from });
                Ok(())
            });
            if read.transpose()?.is_none() {
                self.back(&mark);
                // (no count may decide which value is chosen)
                match !self.reads_at_length() {
                    true => self.facts.slow.push(Fact { says, by, from }),
                    false => self.know(says, by, from)?,
                }
            } else if self.clashes_at_sight() {
                break;
            }
        }
        Ok(())
    }

    /// Takes in the next hypothesis that is slow to read, once the rest has nothing to add and before lemmas are taken at terms.
    pub fn know_what_is_slow(&mut self) -> Try<bool> {
        let Some(&it) = self.facts.slow.get(self.facts.waited.at()) else {
            return Ok(false);
        };
        self.facts.waited.0 += 1;
        let brought = Brought {
            by_the_text: true,
            ..Default::default()
        };
        let outer = std::mem::replace(&mut self.terms.brought, brought);
        self.know(it.says, it.by, it.from)?;
        self.terms.brought = outer;
        Ok(true)
    }

    pub fn in_type_0(&mut self, ty: Val) -> bool {
        let zero = self.tc.m.level_nat(0);
        self.tc.m.sort_of(self.cx.depth, ty) == Sort::Kan(zero)
    }

    /// It lies in `Type 0` where all level parameters are 0, so it holds no type.
    fn is_low(&mut self, ty: Val) -> bool {
        let (sort, terms) = (self.tc.m.sort_of(self.cx.depth, ty), self.tc.m.terms);
        matches!(sort, Sort::Kan(l) if terms.level_constant(l) == 0 && terms.level_pairs(l).all(|it| it.1 == 0))
    }

    /// A record above `Type 0` with a field that is a function or another such record.
    fn has_operations(&mut self, ty: Val) -> bool {
        let head = self.force(ty);
        !self.in_type_0(head)
            && (self.each_entry(head, FIELDS).into_iter()).any(|field| {
                let field = self.force(field);
                field.tag() == antt_values::Tag::Pi
                    || self.is_a_record(field) && !self.in_type_0(field)
            })
    }

    /// The goal names the variable, which is a link of a chain of records that open the one before, or any record for `grind_qf`, which
    /// takes no laws. It does not wait, though its laws do.
    fn tells_of_the_goal(&mut self, it: St, level: u32) -> bool {
        let (head, cx) = (self.former(it), self.call.cx);
        let View::Record(r, ..) = self.view(head) else {
            return false;
        };
        let fields = self.tc.m.tele(head, FIELDS).len() as u32;
        (self.ground || (0..fields).any(|k| self.tc.looks_through(r, k))) && {
            let (goal, x) = (self.tc.m.quote(cx, self.call.goal), cx.depth - 1 - level);
            self.tc.m.terms.mentions(goal, x, x + 1)
        }
    }

    /// For a goal in `Type 0`: a record above it, unless it is low, only lifts one field, or its fields up there end in stuck types
    /// or in records that are lifted. In doubt it is large.
    fn is_large(&mut self, ty: Val) -> bool {
        let is_a_record = |s: &Self, head| s.is_a_record(head);
        let head = self.force(ty);
        if !is_a_record(self, head) || self.in_type_0(head) || !self.in_type_0(self.call.goal) {
            return false;
        } else if self.how.means.lifted_wait {
            return true;
        } else if let Some(&known) = self.chain.large.get(&head) {
            return known;
        }
        let look = |s: &mut Self| {
            let mut todo = Vec::from_iter((!s.is_low(head)).then_some(head));
            while let Some(record) = todo.pop() {
                let mut fields = s.each_entry(record, FIELDS);
                let several = fields.len() > 1;
                fields.retain(|&it| !s.is_low(it));
                if several && fields.is_empty() && record == head {
                    return true;
                }
                for field in fields {
                    let mut end = s.force(field);
                    while let Some((dom, pi)) = s.tc.term_pi(end).filter(|it| s.is_low(it.0)) {
                        end = s.end_at_a_variable(pi, dom);
                        end = s.force(end);
                    }
                    if is_a_record(s, end) {
                        todo.push(end);
                    } else if !end.neutral() {
                        return true;
                    }
                }
            }
            false
        };
        let began = self.steps();
        let is = self.at_a_look(A_LOOK, look);
        let took = self.steps() - began;
        self.tc.gives_back(took);
        self.until += took;
        self.met.lifted |= is == Some(false);
        self.chain.large.insert(head, is != Some(false));
        is != Some(false)
    }

    /// Takes in a fact, by what it says.
    pub fn know(&mut self, says: St, by: P, from: From) -> Try {
        self.probe();
        self.has_steps()?;
        if self.how.means.determined && self.is_open(says) {
            if let Says::Each | Says::Record = self.says(says) {
                self.facts.records.push(Fact { says, by, from });
            }
            return Ok(());
        }
        let (it, first) = (Fact { says, by, from }, self.first_to_say(says));
        let said = self.says(says);
        // (two hypotheses of one type may give two values)
        let another = said == Says::ForAll
            && matches!(self.proofs.row(by).is, Pf::Tm(_))
            && self.facts.of_the_text.insert(by);
        if self.facts.by_statement.get(&first).is_none() {
            self.facts.by_statement.insert(first, by);
        } else if !(another
            || matches!(
                said,
                Says::Record | Says::Sum | Says::Data | Says::Opaque | Says::Implies(..)
            )
            || said == Says::Each && self.holds_a_value_with_facts(says))
        {
            return Ok(());
        }
        self.toil(4);
        self.facts.all.push(it);
        match said {
            Says::Le(a, b) => {
                self.see_statement(says);
                self.know_an_order(a, b, by);
            }
            Says::Eq(a, b) => {
                self.see_statement(says);
                let path = self.as_path(by, a, b);
                self.join(path);
            }
            Says::Empty => {
                let empty = self.former(says);
                self.clashes(by, empty);
            }
            Says::Implies(premise, end) if self.is_bottom(end) => match self.says(premise) {
                Says::Le(a, b) => {
                    let (above, sides) = (self.suc(b), [self.term(a), self.term(b), by]);
                    let less = self.order(above, a);
                    let by = self.by(K::NotLe, &sides, Of::Type(self.ty(less)));
                    self.know(less, by, from)?;
                }
                Says::Eq(a, b) => {
                    self.see_statement(premise);
                    self.apart(a, b, by, self.kit.absurd);
                }
                _ => self.facts.functions.push(it),
            },
            Says::Implies(..) | Says::ForAll => self.facts.functions.push(it),
            Says::Each | Says::Record => {
                if self.is_a_statement(says)? {
                    self.note_its_name(says);
                    self.facts.records.push(it);
                } else {
                    self.facts.data.push(it);
                }
            }
            Says::Sum => self.facts.sums.push((says, by)),
            Says::Opaque => {
                self.see_statement(says);
                self.file_by_type(it);
                let ty = self.type_term(says);
                self.as_it_has_computed(ty)?;
                if self.truncates(says).is_some() && !self.call.for_search {
                    self.met.wants.proofs = true;
                    self.propositions.truncated.push(it);
                }
            }
            Says::Data | Says::Cube => {}
        }
        Ok(())
    }

    /// Among its fields, or theirs, stands a dependent record, so two elements of this type say different things.
    fn holds_a_value_with_facts(&mut self, whole: St) -> bool {
        let (mut todo, mut left) = (vec![whole], 64);
        while let Some(it) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            let head = self.force(self.ty(it));
            match self.is_a_record(head).then(|| self.says(it)) {
                Some(Says::Each) => todo.extend(self.parts(it).iter()),
                Some(Says::Record) => return true,
                _ => {}
            }
        }
        false
    }

    /// A new variable of this type, which is a fact.
    pub fn assume(&mut self, place: Under, name: Name, ty: Val, from: From) -> Try<(V, Val)> {
        let (x, value) = self.bind(place, name, ty);
        let (says, by) = (self.stated(ty), self.variable(x));
        self.know(says, by, from).map(|()| (x, value))
    }

    /// The type of a declared record at hand comes into sight once a key asks for it; that of a predicate also at a dead end.
    fn note_its_name(&mut self, it: St) {
        let head = self.former(it);
        let View::Record(r, ..) = self.view(head) else {
            return;
        };
        if self.facts.keyed.contains(&r) {
            return self.see_the_name(it);
        }
        self.facts.named.push(r, it);
        if self.predicate(it).is_some() || self.has_a_private_field(head) {
            self.facts.predicates.push(it);
        }
    }

    /// A key is a type of this record, so the types at hand come into sight.
    pub fn note_a_key(&mut self, r: RecId) {
        if self.facts.keyed.insert(r) {
            for it in self.facts.named.get(&r).to_vec() {
                self.see_the_name(it);
            }
        }
    }

    /// Files the fact under its type as a term, by which `at_hand` finds it.
    fn file_by_type(&mut self, it: Fact) {
        let n = self.type_term(it.says);
        self.add(n);
        if self.facts.by_type.get(&n).is_none() {
            self.facts.by_type.insert(n, it);
        }
    }

    pub fn is_a_former(&self, n: N) -> bool {
        use Head::*;
        matches!(
            self.head(n),
            Data(..) | Record(..) | Path | Type(_) | Code(self::Code::Pi | self::Code::RecTy, _)
        )
    }

    /// Takes in what new terms in sight and joined classes mean for the facts. Whether a fact was added.
    pub fn take_in_what_is_new(&mut self) -> Try<bool> {
        let before = self.facts.all.len();
        while let Some(&n) = self.equal.seen.get(self.facts.looked_at.at()) {
            self.facts.looked_at.0 += 1;
            if let head @ (Head::Proj(_) | Head::Con(_)) = self.head(n) {
                for k in 0..self.fields(n).len() {
                    let (call, projected) = (self.kid(n, k), matches!(head, Head::Proj(_)));
                    if matches!(self.head(call), Head::App | Head::Const(..)) {
                        self.facts.calls[usize::from(projected)].insert(call);
                    }
                }
            }
        }
        while let Some(&(_, root)) = self.equal.joined.get(self.facts.joins.at()) {
            self.facts.joins.0 += 1;
            if self.form(root).is_some_and(|it| self.is_a_former(it)) {
                for n in self.class(root) {
                    self.toil(1);
                    self.as_it_has_computed(n)?;
                }
            }
        }
        Ok(self.facts.all.len() > before)
    }

    /// Reads the fact at this stuck type anew, at the type former that is known equal to it.
    fn as_it_has_computed(&mut self, n: N) -> Try {
        if let Some(&it) = self.facts.by_type.get(&n)
            && !self.is_a_former(n)
            && let Some(form) = self.form(n).filter(|&it| self.is_a_former(it))
            && self.facts.read_anew.insert(n)
        {
            let (path, ty) = (self.explain(n, form), self.shown(form));
            let (says, by) = (self.stated(ty), self.moved(path, it.by, ty));
            self.know(says, by, it.from)?;
        }
        Ok(())
    }

    /// A fact that says just this.
    pub fn known(&mut self, it: St) -> Option<P> {
        let first = self.first_to_say(it);
        self.facts.by_statement.get(&first).copied()
    }

    /// A fact is filed under this type.
    pub fn is_held(&self, ty: N) -> bool {
        self.facts.by_type.get(&ty).is_some()
    }

    /// A proof at hand of a type that is the same as this one; of several, the one that was noted first.
    pub fn at_hand(&mut self, it: St) -> Option<P> {
        self.at_hand_so(it, false)
    }

    /// `whole`: it is a part of the goal, which is worth comparing with more facts of its shape, and for longer.
    pub fn at_hand_so(&mut self, it: St, whole: bool) -> Option<P> {
        match self.says(it) {
            Says::Opaque => {}
            // (`grind` chooses no type)
            Says::Data if !self.ground && self.former(it).as_universe().is_some() => return None,
            _ if let known @ Some(_) = self.known(it) => return known,
            Says::Le(..) | Says::Eq(..) | Says::Empty | Says::Cube => return None,
            _ => {
                let shape = loop {
                    let shape = self.sort_the_facts(it);
                    if let Some(shape) = shape {
                        let all = self.facts.by_shape.get(&shape).to_vec();
                        if let found @ Some(_) = self.converts_with_one_of(it, all, whole) {
                            return found;
                        }
                    }
                    if !self.open_data(it).ok()? {
                        break shape?;
                    }
                };
                self.type_the_facts(shape);
            }
        }
        let n = self.type_term(it);
        // (the arguments of a record that is sought whole compute along the equations)
        match whole && matches!(self.head(n), Head::Record(..)) {
            true => self.see(n),
            false => self.add(n),
        }
        self.follow().ok()?;
        let class = self.class(n);
        self.toil(class.len() as u64);
        let held = (class.into_iter()).filter_map(|m| Some((self.facts.by_type.get(&m)?.by, m)));
        let (first, m) = held.min()?;
        let path = self.explain(m, n);
        Some(self.moved(path, first, self.ty(it)))
    }

    /// Where data is asked for, opens the first `DATA` records that state nothing. Whether one was shut.
    fn open_data(&mut self, asked: St) -> Try<bool> {
        let shut = |s: &Self| s.facts.data_opened.at() < s.facts.data.len().min(DATA);
        let due = shut(self) && !self.is_a_statement(asked)?;
        while due && shut(self) {
            let record = self.facts.data[self.facts.data_opened.at()];
            self.facts.data_opened.0 += 1;
            self.open(record)?;
        }
        Ok(due)
    }

    /// A fact of the same record or function type, once its parts have computed, or at records that are equal field by field.
    pub fn at_equal_records(&mut self, it: St) -> Try<Option<P>> {
        let (shape, head) = (self.former_of(it), self.former(it));
        let declared = self.view(head);
        let near = self.facts.by_shape.get(&shape).iter().take(ALIKE);
        let near = Vec::from_iter(
            near.filter(|_| matches!(declared, View::Record(..) | View::RecTy(..) | View::Pi(..)))
                .copied(),
        );
        if !near.is_empty() {
            // (arguments compute along the equations once they are in sight)
            let mark = self.mark();
            for says in near.iter().map(|it| it.says).chain([it]) {
                let n = self.type_term(says);
                self.kids(n)
                    .to_vec()
                    .into_iter()
                    .for_each(|it| self.see(it));
            }
            let found = self.at_hand_so(it, true);
            self.back(&mark);
            if found.is_some() {
                return Ok(found);
            }
        }
        for fact in near {
            let [m, n] = [fact.says, it].map(|it| self.type_term(it));
            let mut joined = self.head(m) == self.head(n);
            self.add(m);
            self.add(n);
            for (k, (a, b)) in self.side_by_side(m, n).into_iter().enumerate() {
                let ty = self.type_head(a);
                joined = joined
                    && (self.same(a, b)
                        || self.is_a_record(ty)
                            && self.have_one_type(m, k, a, b)
                            && self.equal_outright(a, b, 0)?.is_ok());
            }
            if joined {
                return Ok(self.at_hand_so(it, true));
            }
        }
        Ok(None)
    }

    /// Functions, records, sums and data are sorted by shape only once one is asked for. The shape asked for, if a fact has it.
    fn sort_the_facts(&mut self, asked: St) -> Option<(u8, u32)> {
        while let Some(&it) = self.facts.all.get(self.facts.typed.at()) {
            self.facts.typed.0 += 1;
            let head = self.former(it.says);
            match self.says(it.says) {
                Says::Le(..) | Says::Eq(..) | Says::Empty | Says::Cube | Says::Opaque => {}
                Says::Data if head.tag() != Tag::Data => {}
                Says::Data
                    if self.tc.m.parts(head).len() == 2 && !self.constants_of(head).is_empty() => {}
                _ => {
                    let shape = self.former_of(it.says);
                    self.facts.by_shape.push(shape, it);
                }
            }
        }
        let shape = self.former_of(asked);
        (!self.facts.by_shape.get(&shape).is_empty()).then_some(shape)
    }

    /// A field of the text's records, at any depth, whose type converts: found by types alone, with no fact taken in.
    pub fn a_field_that_converts(&mut self, asked: St, steps: u64) -> Try<Option<P>> {
        let (text, until) = (self.former_of(asked), self.steps() + steps);
        if self.chain.records.is_empty() && !self.how.means.determined {
            let all = self.facts.records.iter();
            let roots = all.filter(|it| matches!(self.proofs.row(it.by).is, Pf::Tm(_)));
            self.chain.records = roots.copied().collect();
        }
        let mut tried = 0;
        loop {
            let all = self
                .chain
                .fields
                .get(&text)
                .map_or(&[][..], |it| &it[tried..]);
            tried += all.len();
            if let found @ Some(_) = self.converts_with_one_of(asked, all.to_vec(), true) {
                return Ok(found);
            }
            let next = self.chain.records.get(self.chain.walked);
            let Some(&record) = next.filter(|_| self.steps() < until) else {
                return Ok(None);
            };
            let (of, mut found) = (self.former(record.says), Vec::new());
            for k in 0..self.tc.m.tele(of, FIELDS).len() {
                if self.is_public(of, k) {
                    let field = self.field(record, k);
                    let its = self.former(field.says);
                    let enter = self.is_a_record(its) && self.is_a_statement(field.says)?;
                    found.extend((enter || its.tag() == Tag::Pi).then_some((field, enter)));
                }
            }
            self.chain.walked += 1;
            for (field, enter) in found {
                let shape = self.former_of(field.says);
                self.chain.fields.entry(shape).or_default().push(field);
                self.chain.records.extend(enter.then_some(field));
            }
        }
    }

    /// A known equation between values that begin as `a` and `b` do, and convert with them, though not all of them is read.
    pub fn an_equation_at_hand(&mut self, it: St, a: N, b: N) -> Option<P> {
        let first = |s: &Self, n| {
            s.fields(n)
                .first()
                .filter(|_| matches!(s.head(n), Head::Con(_)))
                .copied()
        };
        let begins = |s: &Self, x, y| {
            s.head(x) == s.head(y)
                && first(s, x)
                    .zip(first(s, y))
                    .is_some_and(|(u, v)| s.same(u, v))
        };
        first(self, a).and(first(self, b))?;
        let mut all = self.facts.all.so_far();
        self.toil(all.len() as u64);
        all.retain(|fact| matches!(self.says(fact.says), Says::Eq(x, y) if begins(self, a, x) && begins(self, b, y)));
        let p = self.converts_with_one_of(it, all, true)?;
        Some(self.as_path(p, a, b))
    }

    fn converts_with_one_of(&mut self, asked: St, all: Vec<Fact>, whole: bool) -> Option<P> {
        let head = self.former(asked);
        self.toil(all.len() as u64);
        let says = self.says(asked);
        let binds = matches!(says, Says::Record | Says::ForAll);
        let (alike, mut others): (Vec<_>, _) = all.into_iter().partition(|it| {
            let its = self.former(it.says);
            self.tc.m.aux(its) == self.tc.m.aux(head)
        });
        let kind = std::mem::discriminant(&says);
        others.retain(|it| (binds || whole) && std::mem::discriminant(&self.says(it.says)) == kind);
        let most = WRITINGS * if self.may_be_put_off() { 1 } else { 100 };
        let converts = |it: &Fact| {
            let known = kept!(self.statements.convert, (asked, it.says, whole), {
                let (depth, its) = (self.cx.depth as usize, self.former(it.says));
                let one_text = self.tc.m.aux(its) == self.tc.m.aux(head);
                let steps = if one_text || whole { CONVERTS } else { A_LOOK };
                let left = self.until.saturating_sub(self.steps()) / 8;
                let steps = if self.reads_at_length() && one_text {
                    steps.max(left)
                } else {
                    steps
                };
                self.tc.a_look(steps, |tc| tc.m.conv_ty(depth, head, its))
            });
            known.or_broken(&self.broken) == Some(true)
        };
        let last = others.into_iter().rev().take(most);
        let found = alike.into_iter().chain(last).find(converts)?;
        // (of functions that state the same and end in no value, the first)
        let first = (says == Says::ForAll).then(|| self.known(found.says));
        let first =
            (first.flatten()).filter(|&p| p != found.by && !self.held_inside(asked).a_value);
        Some(first.unwrap_or(found.by))
    }

    /// The types of the facts that have the shape of this one.
    pub fn types_at_hand(&mut self, it: St) -> Vec<N> {
        let shape = self.sort_the_facts(it);
        let all = shape.map_or(Vec::new(), |it| self.facts.by_shape.get(&it).to_vec());
        all.into_iter().map(|it| self.type_term(it.says)).collect()
    }

    fn type_the_facts(&mut self, shape: (u8, u32)) {
        let from = self.facts.shapes_typed.get(&shape);
        let to = self.facts.by_shape.get(&shape).len();
        for k in from.copied().unwrap_or(0)..to {
            self.file_by_type(self.facts.by_shape.get(&shape)[k]);
            self.facts.shapes_typed.insert(shape, k + 1);
        }
    }

    /// The shape of a type: its former, which types that are the same share.
    pub fn former_of(&mut self, it: St) -> (u8, u32) {
        let head = self.former(it);
        match self.view(head) {
            View::RecTy(labels, _) => (0, labels.0),
            View::Record(r, ..) => (1, r.0),
            View::Data(d, ..) => (2, d.0),
            _ => (3, head.tag() as u32),
        }
    }

    /// Field `k` of a record at hand, with its type.
    pub fn field(&mut self, of: Fact, k: usize) -> Fact {
        let head = self.former(of.says);
        let label = self.tc.m.terms.labels(self.tc.m.labels(head))[k];
        let (says, whole) = match self.says(of.says) {
            Says::Each => (self.parts(of.says)[k], of.by),
            _ => {
                let whole = self.as_value(of.by, self.ty(of.says));
                let ty = self.tc.m.field_type(head, whole, k);
                // (a proof may get another variable in another case, and the field's type names this one)
                let by = match self.is_written(of.by) {
                    true => of.by,
                    false => self.val(whole, self.ty(of.says)),
                };
                (self.as_brought(of.says, |s| s.stated(ty)), by)
            }
        };
        let by = self.pf(Pf::Proj(whole, label), Of::Type(self.ty(says)));
        Fact { says, by, ..of }
    }

    fn open(&mut self, it: Fact) -> Try {
        if self.facts.records.len() as u64 > self.tc.more(RECORDS) {
            return Err(Stop::Count(Count::Records));
        }
        self.probe();
        let (head, before, began) = (self.former(it.says), self.terms.len(), self.steps());
        let links = self.facts.links.get(&it.by).copied().unwrap_or(0);
        for k in 0..self.tc.m.tele(head, FIELDS).len() {
            if !self.is_public(head, k) {
                continue;
            }
            let field = self.field(it, k);
            let opened = matches!(self.view(head), View::Record(r, ..) if self.tc.looks_through(r, k as u32));
            if !opened && links >= NEAR && self.how.means.chains == Chains::Near {
                self.facts.large.push(field);
                continue;
            }
            let records = self.facts.records.len();
            self.know(field.says, field.by, field.from)?;
            if opened && self.facts.records.len() > records {
                self.facts.links.insert(field.by, links + 1);
                let way = match links + 1 < NEAR {
                    true => Chains::Whole,
                    false => Chains::Near,
                };
                self.met.chains = self.met.chains.max(way);
                if self.how.means.chains != Chains::ByLayers && self.facts.in_place.insert(field.by)
                {
                    self.open(field)?;
                }
            }
        }
        let new = (self.terms.len() - before) as u64;
        self.chain.toll += (new * A_TERM).clamp(8, A_RECORD).max(self.steps() - began);
        Ok(())
    }

    /// While a long chain of records is being opened, the goal is attempted on what is open, at doubling intervals.
    pub fn on_part_of_a_chain(&mut self, goal: Goal) -> Option<P> {
        let (now, it, work) = (self.steps(), &self.chain, self.chain.toll);
        let due = work >= FIRST_ATTEMPT << it.attempts && it.lost + AN_ATTEMPT <= ALL_ATTEMPTS;
        let next = self.facts.records.get(self.facts.opened.at());
        let of_the_text = next.is_some_and(|it| !matches!(it.from, From::Case | From::Instance));
        if !due || !of_the_text || self.tries > 0 || self.ground || self.witnesses.unopened.0 {
            return None;
        }
        while work >= FIRST_ATTEMPT << self.chain.attempts {
            self.chain.attempts += 1;
        }
        let found = self.a_try(AN_ATTEMPT, |s| {
            (s.witnesses.unopened.0, s.way.last_split.0) = (true, s.used.splits + FEW_SPLITS);
            s.close(goal)
        });
        if found.is_err() {
            let lost = self.steps() - now;
            self.tc.gives_back(lost);
            (self.chain.lost, self.until) = (self.chain.lost + lost, self.until + lost);
        }
        found.ok()
    }

    pub fn records_at_hand(&self) -> Vec<Fact> {
        self.facts.records.so_far()
    }

    pub fn has_shut_records(&self) -> bool {
        self.facts.opened.at() < self.facts.records.len()
    }

    /// A record that the goal does not bind is shut.
    pub fn has_shut_hypotheses(&self) -> bool {
        (self.facts.records[self.facts.opened.at()..].iter()).any(|it| it.from != From::Goal)
    }

    /// Opens the records that the goal binds, ahead of the others. Whether there was one.
    pub fn open_the_goals(&mut self) -> Try<bool> {
        let (from, to) = (self.facts.goals_opened.at(), self.facts.records.len());
        let mut more = false;
        for k in from.max(self.facts.opened.at())..to {
            let it = self.facts.records[k];
            self.facts.goals_opened.0 = k as u64 + 1;
            if it.from == From::Goal && self.facts.in_place.insert(it.by) {
                self.open(it)?;
                more = true;
            }
        }
        Ok(more)
    }

    /// Opens one layer of the records at hand. Whether there was one.
    pub fn open_a_layer(&mut self) -> Try<bool> {
        let (from, to) = (self.facts.opened.at(), self.facts.records.len());
        for k in from..to {
            self.facts.opened.0 += 1;
            if !self.facts.in_place.contains(&self.facts.records[k].by) {
                self.open(self.facts.records[k])?;
            }
        }
        self.of_splits.opened = self.of_splits.opened.max(to);
        Ok(from < to)
    }

    pub fn has_large_records(&self) -> bool {
        self.facts.large_opened.at() < self.facts.large.len()
    }

    /// The type of one that is shut is not determined.
    pub fn a_large_record_is_open(&mut self) -> bool {
        let mut shut = self.facts.large_opened.at()..self.facts.large.len();
        shut.any(|k| self.is_open(self.facts.large[k].says))
    }

    /// It names a blank. A type that names a variable of another place cannot be written to see that.
    fn is_open(&mut self, it: St) -> bool {
        let ty = self.ty(it);
        match self.is_in_scope(ty) {
            true => self.tc.is_open(self.cx, ty),
            false => self.tc.m.first_open(ty).is_some(),
        }
    }

    pub fn open_large_records(&mut self) -> Try<bool> {
        let (from, to) = (self.facts.large_opened.at(), self.facts.large.len());
        for k in from..to {
            self.facts.large_opened.0 += 1;
            let it = self.facts.large[k];
            self.know(it.says, it.by, it.from)?;
        }
        Ok(from < to)
    }

    /// Brings the types of predicates into sight. A call of which a projection is in sight is a record at hand; one that proves an
    /// equation or an order, and stands in a constructor's field, is a fact once proofs count.
    pub fn fields_of_calls(&mut self) -> Try<bool> {
        let (before, seen) = (self.facts.all.len(), self.equal.seen.len());
        while let Some(&it) = self.facts.predicates.get(self.facts.predicates_seen.at()) {
            self.facts.predicates_seen.0 += 1;
            self.see_the_name(it);
        }
        for projected in [true, false] {
            let at = usize::from(projected);
            let due = projected
                || self.how.means.proofs
                || !(self.met.wants.proofs || self.call.for_search);
            while let Some(&call) = self.facts.calls[at]
                .all()
                .get(self.facts.calls_known[at].at())
                .filter(|_| due)
            {
                self.toil(1);
                let ty = self.type_of(call);
                let says = self.stated(ty);
                let states = match projected {
                    true => self.is_a_statement(says)?,
                    false => {
                        ty != Val::NONE && matches!(self.says(says), Says::Le(..) | Says::Eq(..))
                    }
                };
                if states && !projected && !self.how.means.proofs {
                    self.met.wants.proofs = true;
                    break;
                } else if states {
                    let (by, from) = (self.pf(Pf::Term(call), Of::Type(ty)), From::Case);
                    match projected && self.is_large(ty) {
                        true => self.facts.large.push(Fact { says, by, from }),
                        false => self.know(says, by, from)?,
                    }
                }
                self.facts.calls_known[at].0 += 1;
            }
        }
        Ok(self.facts.all.len() > before || self.equal.seen.len() > seen)
    }

    /// For `grind_qf`: takes each function at hand at each variable of its domain that the goal binds, and what that gives at later
    /// variables only. `early`: no more than `EARLY` times.
    pub fn at_the_goals_variables(&mut self, early: bool) -> Try<bool> {
        let before = self.facts.all.len();
        // (ahead of the splits there is room for few, so those that were met last go first)
        let (had, mut k) = (self.facts.functions.len(), 0);
        while let Some(&f) = (self.facts.functions)
            .get(if early && k < had { had - 1 - k } else { k })
            .filter(|_| self.ground)
        {
            k += 1;
            self.toil(1 + self.way.bound.len() as u64);
            let Statement {
                head,
                says: Says::ForAll,
                ..
            } = self.statement(f.says)
            else {
                continue;
            };
            let (dom, cx) = (self.tc.m.pi_dom(head), self.cx);
            // (an argument that the end drops is met by any element)
            if !early
                && self.facts.dropped.insert(f.by)
                && self
                    .tc
                    .a_look(A_LOOK, |tc| tc.nothing_depends_on_it(cx, head))
                    .or_broken(&self.broken)
                    == Some(true)
                && let asked = self.stated(dom)
                && let Some(arg) = self.some_datum(asked)
            {
                let value = self.as_value(arg, dom);
                let end = self.tc.m.pi_cod(head, value);
                let (says, by) = (self.stated(end), self.app(f.by, &[arg], Of::Type(end)));
                self.know(says, by, From::Instance)?;
            }
            let first = self.facts.taken_from.get(&f.by).copied();
            for at in first.unwrap_or(0)..self.way.bound.len() {
                let x = self.way.bound[at];
                let (value, ty) = (self.proofs.var(x).val, self.proofs.var(x).ty);
                if early && self.facts.at_variables.0 >= EARLY {
                    return Ok(self.facts.all.len() > before);
                } else if self.facts.taken.insert((f.by, x)) && self.one_type(dom, ty) {
                    self.facts.at_variables.0 += 1;
                    let (end, arg) = (self.tc.m.pi_cod(head, value), self.variable(x));
                    let (says, by) = (self.stated(end), self.app(f.by, &[arg], Of::Type(end)));
                    self.facts.taken_from.insert(by, at + 1);
                    self.know(says, by, From::Instance)?;
                }
            }
        }
        Ok(self.facts.all.len() > before)
    }
}
