// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Equalities that are looked for: by conversion, and across the parts that keep two terms apart.

use super::proof::P;
use super::says::{Says, St};
use super::search::Goal;
use super::splits::Split;
use super::terms::{Code, Head, N};
use super::told::Count;
use super::told::OrBroken;
use super::trail::{Lists, Now, Number, Once, Stack, kept, undone};
use super::{Search, Stop, Try};
use antt_values::cube::FIELDS;
use antt_values::{Map, Set, Tag, View};
use std::hash::{Hash, Hasher};

/// With how many terms of its shape or head a term is compared.
const OTHERS: usize = 8;
/// How many records and unread values are opened for equations that are wanted.
const PAIRS: u64 = 200;
/// Through how many nested calls two terms are compared.
const CALLS: u32 = 4;
/// So many calls of one class are kept apart by the constructors in their arguments.
const BUILT_OTHERWISE: usize = 16;
/// How many parts of two terms are gone through.
const PARTS: usize = 64;
/// The steps of a conversion, and those that failed conversions may take before none is made at length.
const A_LOOK: u64 = 2_000;
const IN_VAIN: u64 = 1_000_000;
/// The steps of a comparison at new variables and of all these, and how deep they nest.
const AT_VARIABLES: u64 = 30_000;
const ALL_AT_VARIABLES: u64 = 100_000;
const NESTED: u64 = 4;

/// A head, and the class of the function that is applied or of the term that is matched on.
type Function = (Head, Option<N>);

undone! {
    pub struct Sought {
        /// pairs that the goal or a premise wants equal
        pub wanted: Once<(N, N)>,
        elements: Once<N>,
        /// the terms in sight that hold code at any depth, by their outlines
        outlined: Lists<u64, N>,
        /// the calls in sight by their functions as written, and how far the terms in sight have been gone through
        calls: Lists<(Head, N, usize), N>,
        called: Once<(Head, N, usize)>,
        seen_calls: Number,
        /// how many terms were in sight when functions at two arguments were last looked for
        two_at: Number,
        opened: Number,
        shown: Once<N>,
        unread: Stack<N>,
        seen_unread: Number,
        /// the terms in sight with a part that is `compared_whole`, by their functions
        with_code: Lists<Function, N>,
        functions: Once<Function>,
        /// these functions by the classes of their parts, and how far the joins and the terms in sight have been gone through
        beside_code: Lists<N, Function>,
        joins: Number,
        seen: Number,
        /// the `epoch` at which codes were last compared; how far the case had grown when two other means last looked (`has_grown`)
        looked_at: [Number; 3],
        at_variables: Once<(N, N, u64)>,
        asked: Now<Option<Split>>,
        /// how many comparisons at new variables are under way
        comparing: Number,
    }
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    convert: Map<(N, N, bool), Option<bool>>,
    in_vain: u64,
    /// for each term, its *outline*: a hash of its tree with all code left blank; and whether it holds code
    outlines: Map<N, (u64, bool)>,
    /// functions that were proved equal at new variables
    equal: Map<(N, N), P>,
    spent: u64,
}

/// The pairs of classes that have been gone through, each with whether only gaps keep it apart, and the most there may be.
struct Left {
    met: Map<(N, N), bool>,
    most: usize,
}

/// What keeps two terms apart, and may be closed.
#[derive(Clone, Copy)]
enum Gap {
    Numbers(N, N),
    Functions(N, N),
    /// two proofs of one proposition, with their path; two values whose proofs have types that move
    Proofs(P),
    OverProofs(N, N),
    Unread(N),
    Record(N),
    Flat(N),
}

impl Search<'_, '_, '_> {
    pub fn wants_equal(&mut self, a: N, b: N) -> Try {
        self.sought.wanted.insert((a, b));
        self.face_to_face(a, b)
    }

    /// An element of this type is wanted, and none is at hand.
    pub fn wants_an_element(&mut self, it: St) {
        let ty = self.type_term(it);
        self.sought.elements.insert(ty);
    }

    /// Pairs each such type with the types of the same head that have an element.
    fn types_to_join(&mut self) -> Vec<(N, N)> {
        let mut had = Map::<_, Vec<N>>::default();
        let none = self.sought.elements.all().is_empty();
        for k in (0..self.facts.all.len()).filter(|_| !none) {
            let fact = self.facts.all[k].says;
            if !matches!(self.says(fact), Says::Le(..) | Says::Eq(..) | Says::Data) {
                let ty = self.type_term(fact);
                had.entry(self.function_of(ty)).or_default().push(ty);
            }
        }
        self.toil(self.facts.all.len() as u64);
        let mut pairs = Vec::new();
        for ty in self.sought.elements.all().to_vec() {
            let like = self.function_of(ty).and_then(|it| had.get(&Some(it)));
            let like = like.map_or(&[][..], |it| it);
            pairs.extend(like.iter().map(|&it| (it, ty)));
            self.toil(like.len() as u64 / 4);
        }
        pairs
    }

    /// Opens both: a record shows its fields, and an unread value is read.
    pub fn face_to_face(&mut self, a: N, b: N) -> Try {
        for n in [a, b] {
            if let Some(gap @ (Gap::Unread(_) | Gap::Record(_))) = self.shut(n) {
                match self.sought.opened.0 < self.most(PAIRS) {
                    true => _ = self.show(gap),
                    false => self.cut(Count::Pairs),
                }
            }
        }
        self.follow()
    }

    /// What would show the form of a term that has none.
    fn shut(&mut self, n: N) -> Option<Gap> {
        self.form(n).is_none().then_some(())?;
        let unread = |&it: &N| matches!(self.head(it), Head::Unread(_));
        if let Some(it) = self.class(n).into_iter().find(unread) {
            return Some(Gap::Unread(it));
        }
        let ty = self.type_head(n);
        let public = match self.view(ty) {
            View::Record(r, ..) => crate::fields::private_field(self.tc, r).is_none(),
            View::RecTy(..) => true,
            _ => return self.is_flat(n).then_some(Gap::Flat(n)),
        };
        let fields = self.tc.m.tele(ty, FIELDS);
        let mut plain = || !self.tc.m.named_later(fields).contains(&true);
        let plain = self.ground || self.how.means.proofs || plain();
        self.met.wants.proofs |= public && !plain && !self.call.for_search;
        (public && plain).then_some(Gap::Record(n))
    }

    pub fn show_unread(&mut self, n: N) -> bool {
        self.show(Gap::Unread(n))
    }

    /// Whether anything new was shown.
    fn show(&mut self, it: Gap) -> bool {
        self.sought.opened.0 += 1;
        match it {
            Gap::Unread(n) if self.sought.shown.insert(n) => {
                let read = self.read_on(n);
                self.see(read);
                let path = self.converts(n, read);
                self.join(path);
                true
            }
            Gap::Record(n) => self.sought.shown.insert(n) && self.show_fields(n),
            _ => false,
        }
    }

    pub fn is_code(&self, n: N) -> bool {
        let code = |n| matches!(self.head(n), Head::Code(..) | Head::Unknown(_));
        code(n) || self.form(n).is_some_and(code)
    }

    /// The head of a call, a type or a value, and its parts; an application's are all its arguments.
    fn taken_apart(&self, n: N) -> (Head, Option<N>, Vec<N>) {
        match self.head(n) {
            Head::App => {
                let (f, args) = self.spine(n);
                (Head::App, Some(self.root(f)), args)
            }
            head => (head, None, self.kids(n).to_vec()),
        }
    }

    /// For each part: whether it is code, or an instance that has unfolded.
    fn compared_whole(&mut self, n: N, parts: &[N]) -> Vec<bool> {
        let head = self.node(self.spine(n).0).val;
        let record = |s: &Self, it| matches!(s.form(it).map(|it| s.head(it)), Some(Head::Rec(_)));
        let whole = |(k, &it)| {
            self.is_code(it) || k < 64 && record(self, it) && self.tc.in_brackets(head, k)
        };
        parts.iter().enumerate().map(whole).collect()
    }

    /// Whether two terms have one type and convert: within `A_LOOK`, or `at_length` on half the steps that are left, up to `IN_VAIN`.
    pub fn convert(&mut self, a: N, b: N, at_length: bool) -> bool {
        let at_length = at_length && self.of_sought.in_vain < IN_VAIN;
        if let Some(&known) = self.of_sought.convert.get(&(a, b, at_length)) {
            return known.or_broken(&self.broken) == Some(true);
        }
        let (s, t, depth) = (self.type_of(a), self.type_of(b), self.cx.depth as usize);
        let (x, y) = (self.shown(a), self.shown(b));
        let typed = s.some().zip(t.some());
        let look = |tc: &mut crate::Tc| {
            typed.is_some_and(|_| tc.m.conv_ty(depth, s, t) && tc.m.conv(depth, s, x, y))
        };
        let left = self.until.saturating_sub(self.steps()) / 2;
        let (began, left) = (
            self.steps(),
            left.min(IN_VAIN.saturating_sub(self.of_sought.in_vain)),
        );
        let found = (self.tc).a_look(if at_length { left.max(A_LOOK) } else { A_LOOK }, look);
        if found != Some(true) {
            self.of_sought.in_vain += self.steps() - began;
        }
        if found.is_none() {
            self.cut(Count::Comparisons);
        }
        (self.of_sought.convert).insert((a, b, at_length), found);
        found == Some(true)
    }

    pub fn join_if_they_convert(&mut self, a: N, b: N) -> bool {
        self.join_if_so(a, b, false)
    }

    fn join_if_so(&mut self, a: N, b: N, at_length: bool) -> bool {
        let found = self.convert(a, b, at_length);
        if found {
            let path = self.converts(a, b);
            self.join(path);
        }
        found
    }

    /// Compares by conversion the calls, types and values that differ only in code, in unfolded instances or in `Head::Unknown`.
    pub fn compare_codes(&mut self) -> Try<bool> {
        let (mut moved, mut more) = (Vec::new(), false);
        while let Some(&n) = self.equal.seen.get(self.sought.seen.at()) {
            self.sought.seen.0 += 1;
            more |= self.join_a_like_outline(n);
            let (head, f, parts) = self.taken_apart(n);
            let holds = !matches!(self.head(n), Head::Code(Code::Lam | Code::Cases, _))
                && self.compared_whole(n, &parts).contains(&true);
            let applied = |it| self.head(it) == Head::App && self.kid(it, 0) == n;
            let goes_on = self.head(n) == Head::App && self.users_of(n).any(applied);
            if holds && !goes_on {
                let on = matches!(head, Head::Elim(_)).then(|| self.root(parts[0]));
                let it = (head, f.or(on));
                self.sought.with_code.push(it, n);
                self.sought.functions.insert(it);
                for part in parts.into_iter().chain(f) {
                    self.sought.beside_code.push(self.root(part), it);
                }
                moved.push(it);
            }
        }
        let mut stayed = Set::default();
        while let Some(&(gone, root)) = self.equal.joined.get(self.sought.joins.at()) {
            self.sought.joins.0 += 1;
            if stayed.insert(root) {
                moved.extend(self.sought.beside_code.get(&root));
            }
            for it in self.sought.beside_code.get(&gone).to_vec() {
                self.toil(2);
                self.sought.beside_code.push(root, it);
                moved.push(it);
                for n in self.sought.with_code.get(&(it.0, Some(gone))).to_vec() {
                    self.toil(1 + self.sought.with_code.get(&(it.0, Some(root))).len() as u64 / 16);
                    if !self.sought.with_code.get(&(it.0, Some(root))).contains(&n) {
                        self.sought.with_code.push((it.0, Some(root)), n);
                    }
                }
            }
        }
        let epoch = self.epoch();
        if std::mem::replace(&mut self.sought.looked_at[0].0, epoch) != epoch {
            moved = self.sought.functions.all().to_vec();
        }
        self.toil(moved.len() as u64);
        let mut once = Set::default();
        let moved = moved.iter().map(|it| (it.0, it.1.map(|n| self.root(n))));
        let waits =
            |it: &Function| it.0 == Head::App || it.1.is_none_or(|on| self.form(on).is_none());
        let moved = moved.filter(|&it| once.insert(it)).filter(waits);
        let calls = moved.map(|it| self.sought.with_code.get(&it));
        let calls = Vec::from_iter(calls.filter(|it| it.len() > 1).flatten().copied());
        let mut shapes = Map::<_, Vec<N>>::default();
        for n in calls {
            let (head, f, parts) = self.taken_apart(n);
            self.toil(parts.len() as u64);
            let whole = self.compared_whole(n, &parts);
            let rest = (parts.iter().zip(whole)).map(|it| (!it.1).then(|| self.root_alike(*it.0)));
            let others = shapes.entry((head, f, Vec::from_iter(rest))).or_default();
            let twin = |&it: &N| self.same(it, n) && self.congruent(it, n);
            if others.iter().any(twin) {
                continue;
            }
            let most = self
                .most(OTHERS as u64)
                .max(OTHERS as u64)
                .min(others.len() as u64) as usize;
            let (likely, cut) = (others[..most].to_vec(), most < others.len());
            others.push(n);
            if (likely.into_iter()).any(|it| !self.same(it, n) && self.join_codes(it, n)) {
                more = true;
            } else if cut {
                self.cut(Count::Comparisons);
            }
            self.has_steps()?;
        }
        Ok(more)
    }

    fn outline(&mut self, n: N) -> (u64, bool) {
        self.probe();
        if let Head::Code(..) | Head::Unknown(_) | Head::Unread(_) = self.head(n) {
            return (0, true);
        }
        kept!(self.of_sought.outlines, n, {
            let mut h = antt_values::hash::Words::default();
            self.head(n).hash(&mut h);
            self.toil(1);
            let each = Vec::from_iter(self.kids(n).to_vec().into_iter().map(|it| self.outline(it)));
            each.hash(&mut h);
            (h.finish(), each.iter().any(|it| it.1))
        })
    }

    /// A call, a type or a value that differs from one in sight only in code, however deep that lies, is the same if the two convert.
    fn join_a_like_outline(&mut self, n: N) -> bool {
        let whole = match self.head(n) {
            Head::App
            | Head::Data(..)
            | Head::Record(..)
            | Head::Con(_)
            | Head::Rec(_)
            | Head::Proj(_) => self.outline(n),
            _ => return false,
        };
        if !whole.1 || self.type_head(n).tag() == Tag::Pi {
            return false;
        }
        let others = self.sought.outlined.get(&whole.0);
        let (known, others) = (
            others.iter().any(|&it| self.same(it, n)),
            others[..others.len().min(OTHERS)].to_vec(),
        );
        self.toil(others.len() as u64);
        let joined = !known && others.into_iter().any(|it| self.join_if_so(it, n, true));
        if !(known || joined) {
            self.sought.outlined.push(whole.0, n);
        }
        joined
    }

    /// Joins the parts of two terms of one shape that are `compared_whole`, if all convert.
    fn join_codes(&mut self, a: N, b: N) -> bool {
        if let Head::Elim(_) = self.head(a) {
            return self.join_matches(a, b);
        }
        let code = |s: &Self, n| s.form(n).unwrap_or(n);
        let parts = self.taken_apart(a).2;
        let whole = self.compared_whole(a, &parts);
        let pairs = (parts.into_iter().zip(self.taken_apart(b).2)).zip(whole);
        let pairs = pairs.filter(|&((x, y), whole)| whole && !self.same(x, y));
        let pairs = Vec::from_iter(pairs.map(|((x, y), _)| (code(self, x), code(self, y))));
        let all = !pairs.is_empty() && pairs.iter().all(|&(x, y)| self.convert(x, y, true));
        all && pairs.into_iter().all(|(x, y)| self.join_if_so(x, y, true))
    }

    /// Cases have no type of their own, so the matches are compared, at one subject.
    fn join_matches(&mut self, a: N, b: N) -> bool {
        let (x, y) = (self.kid(a, 0), self.kid(b, 0));
        if x == y {
            return self.join_if_so(a, b, true);
        } else if !self.same(x, y) || self.is_leaned_on(a, 0) {
            return false;
        }
        let (v, ty) = (self.with_parts(a, &[(0, y)]), self.type_of(a));
        let moved = self.read_from(&[a, y], v, ty);
        self.add(moved);
        self.join_if_so(moved, b, true)
    }

    /// The split that would let two terms be joined.
    pub fn a_join_asks(&mut self) -> Option<Split> {
        (*self.sought.asked.get()).filter(|&it| match it {
            Split::Term(n) => self.form(n).is_none(),
            Split::Equal(a, b) => !self.same(a, b) && self.value(a) == self.value(b),
            _ => true,
        })
    }

    /// Whether only gaps keep two terms apart; `found` gets them.
    fn gaps(&mut self, (a, b): (N, N), calls: u32, left: &mut Left, found: &mut Vec<Gap>) -> bool {
        self.probe();
        self.toil(1);
        if self.alike(a, b) {
            return true;
        }
        let classes = (self.root(a), self.root(b));
        if let Some(&known) = left.met.get(&classes) {
            return known;
        } else if left.met.len() >= left.most {
            return false;
        }
        left.met.insert(classes, false);
        let closed = self.gaps_anew((a, b), calls, left, found);
        left.met.insert(classes, closed);
        closed
    }

    fn gaps_anew(
        &mut self,
        (a, b): (N, N),
        calls: u32,
        left: &mut Left,
        found: &mut Vec<Gap>,
    ) -> bool {
        let number = self.is_a_number(a);
        if number && self.is_a_number(b) && self.value(a) == self.value(b) {
            found.push(Gap::Numbers(a, b));
            return true;
        } else if !number && let Some(path) = self.equal_proofs(a, b) {
            found.push(Gap::Proofs(path));
            return true;
        } else if let Some(mut pairs) = self.like_fields(a, b) {
            let (all, had, x) = (pairs.len(), found.len(), self.form(a).expect("a value"));
            let mut place = 0..;
            pairs.retain(|&(u, v)| {
                let k = place.next().expect("a place");
                self.alike(u, v) || self.have_one_type(x, k, u, v) || !self.may_be_a_proof(u)
            });
            let moved = pairs.len() < all;
            let closed = (pairs.into_iter()).all(|it| self.gaps(it, calls, left, found));
            if closed && moved && found.len() == had {
                found.push(Gap::OverProofs(x, self.form(b).expect("a value")));
            }
            return closed;
        } else if matches!(self.head(a), Head::Code(Code::Cases, _)) && self.head(a) == self.head(b)
        {
            let pairs = self.side_by_side(a, b);
            return (pairs.into_iter()).all(|it| self.gaps(it, calls, left, found));
        } else if !number && self.type_head(a).tag() == Tag::Pi {
            found.push(Gap::Functions(a, b));
            return true;
        }
        let had = found.len();
        for (x, y) in self.like_calls(a, b).into_iter().filter(|_| calls > 0) {
            let parts = (self.taken_apart(x).2.into_iter()).zip(self.taken_apart(y).2);
            if (parts.into_iter()).all(|it| self.gaps(it, calls - 1, left, found)) {
                return true;
            }
            found.truncate(had);
        }
        let shut = match number {
            true => None,
            false => self.shut(a).or_else(|| self.shut(b)),
        };
        found.extend(shut);
        shut.is_some()
    }

    /// The key by which calls of one function meet.
    fn function_of(&self, mut n: N) -> Option<(Head, N, usize)> {
        let (head, mut args) = (self.head(n), 0);
        while self.head(n) == Head::App {
            (n, args) = (self.kid(n, 0), args + 1);
        }
        match head {
            Head::App => Some((head, self.root(n), args)),
            Head::Elim(_) => Some((self.head(self.kid(n, 1)), N(0), 0)),
            Head::Op(_) | Head::Proj(_) | Head::Data(..) | Head::Record(..) | Head::Path => {
                Some((head, N(0), 0))
            }
            Head::Code(Code::Cases | Code::Pi | Code::RecTy, _) => Some((head, N(0), 0)),
            _ => None,
        }
    }

    /// Calls of one function, one from each class: the first few.
    fn like_calls(&mut self, a: N, b: N) -> Vec<(N, N)> {
        let [xs, ys] = [a, b].map(|n| {
            let calls = self
                .class(n)
                .into_iter()
                .filter_map(|it| Some((self.function_of(it)?, it)));
            Vec::from_iter(calls.take(OTHERS))
        });
        self.toil((xs.len() * ys.len()) as u64);
        let all = (xs.iter()).flat_map(|x| ys.iter().filter(|y| x.0 == y.0).map(|y| (x.1, y.1)));
        all.take(OTHERS).collect()
    }

    /// The classes of the terms in the goal; none if the goal is empty, to which all is near.
    fn near(&mut self, goal: Goal) -> Option<Set<N>> {
        (self.says(goal.part) != Says::Empty).then_some(())?;
        let tops = self.terms_of(goal.part);
        let all = self.all_within(&tops);
        Some(all.into_iter().map(|n| self.root(n)).collect())
    }

    /// Pairs of calls in sight of one function that are not the same: each chosen call with the first few others. `of`: the terms whose
    /// functions are looked at, if not all.
    fn pairs_of_calls(
        &mut self,
        of: Option<Vec<N>>,
        mut chosen: impl FnMut(&mut Self, N) -> bool,
    ) -> Vec<(N, N)> {
        let written = |s: &Self, n| s.function_of(n).map(|it| (it.0, s.spine_head(n), it.2));
        while let Some(&n) = self.equal.seen.get(self.sought.seen_calls.at()) {
            self.sought.seen_calls.0 += 1;
            let whole = matches!(
                self.head(n),
                Head::App | Head::Elim(_) | Head::Data(..) | Head::Record(..)
            );
            if let Some(f) = written(self, n).filter(|_| whole) {
                self.sought.calls.push(f, n);
                self.sought.called.insert(f);
            }
        }
        let wanted = of.map(|all| Set::from_iter(all.iter().filter_map(|&n| self.function_of(n))));
        let (mut groups, mut place, mut met) =
            (Vec::<Vec<N>>::new(), Map::default(), Map::default());
        let mut looked = self.sought.called.all().len();
        for &(head, f, args) in self.sought.called.all() {
            let (calls, f) = (
                self.sought.calls.get(&(head, f, args)),
                (head, self.root(f), args),
            );
            let f = if head == Head::App {
                f
            } else {
                (head, N(0), args)
            };
            for &n in calls
                .iter()
                .filter(|_| wanted.as_ref().is_none_or(|it| it.contains(&f)))
            {
                // (a call stands for another of its class, unless their last parts have two types, or, among the first few, other
                // constructors build their parts)
                let last = |it: N| self.kids(it).last().copied().unwrap_or(it);
                let its: &mut Vec<N> = met.entry((f, self.root(n))).or_default();
                let few = head == Head::App && its.len() < BUILT_OTHERWISE;
                let across = |&it: &N| {
                    self.alike(last(it), last(n)) && !self.same(last(it), last(n))
                        || few && self.built_otherwise(it, n)
                };
                looked += 1;
                if its.iter().all(across) {
                    its.push(n);
                    let at = *place.entry(f).or_insert(groups.len());
                    groups.resize_with(groups.len().max(at + 1), Vec::new);
                    groups[at].push(n);
                }
            }
        }
        self.toil(looked as u64);
        let (mut all, most) = (Vec::new(), if self.ground { usize::MAX } else { OTHERS });
        for group in groups.into_iter().filter(|it| it.len() > 1) {
            if self.head(group[0]) == Head::App && self.type_head(group[0]).tag() == Tag::Pi {
                continue;
            }
            let is = Vec::from_iter(group.iter().map(|&n| chosen(self, n)));
            for k in (0..group.len()).filter(|&k| is[k]) {
                self.toil(0);
                let others = (0..group.len())
                    .filter(|&j| !self.same(group[j], group[k]))
                    .take(most);
                all.extend(
                    others
                        .filter(|&j| j < k || !is[j])
                        .map(|j| (group[j], group[k])),
                );
            }
        }
        self.toil(all.len() as u64);
        all
    }

    /// At some place among the parts of the two calls stand values of two constructors.
    fn built_otherwise(&self, a: N, b: N) -> bool {
        let (xs, ys) = (self.taken_apart(a).2, self.taken_apart(b).2);
        let (mut todo, mut left) = (Vec::from_iter(xs.into_iter().zip(ys)), PARTS);
        while let Some((x, y)) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            match [x, y].map(|n| self.form(n).map(|it| self.head(it))) {
                [Some(Head::Con(c)), Some(Head::Con(d))] if c != d => return true,
                _ if self.same(x, y) => {}
                _ => todo.extend(self.like_fields(x, y).into_iter().flatten()),
            }
        }
        false
    }

    /// The function under all applications; `N(0)` for a term that is no application.
    fn spine_head(&self, mut n: N) -> N {
        let applied = self.head(n) == Head::App;
        while self.head(n) == Head::App {
            n = self.kid(n, 0);
        }
        if applied { n } else { N(0) }
    }

    /// One of its parts, through constructors and records, might be split on or opened.
    fn holds_what_is_shut(&mut self, n: N) -> bool {
        let (mut todo, mut left) = (self.taken_apart(n).2, PARTS);
        while let Some(it) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            match self.form(it) {
                Some(form) if matches!(self.head(form), Head::Con(_) | Head::Rec(_)) => {
                    todo.extend(self.fields(form))
                }
                None if !self.is_a_number(it)
                    && matches!(self.shut(it), Some(Gap::Record(_) | Gap::Flat(_))) =>
                {
                    return true;
                }
                _ => {}
            }
        }
        self.toil((PARTS - left) as u64);
        false
    }

    /// Whether the case has grown, or idle splits have become due, since this was last asked by the means `k`.
    fn has_grown(&mut self, k: usize) -> bool {
        let now = (self.equal.seen.len() + self.equal.joined.len() + self.facts.all.len()) as u64;
        let now = now + self.epoch() + u64::from(self.premises.idle.0);
        std::mem::replace(&mut self.sought.looked_at[k].0, now) != now
    }

    fn gaps_between_calls(&mut self, (a, b): (N, N), calls: u32) -> Option<Vec<Gap>> {
        let most = if self.ground { usize::MAX } else { PARTS };
        let (mut found, mut left) = (
            Vec::new(),
            Left {
                met: Map::default(),
                most,
            },
        );
        let mut parts = (self.taken_apart(a).2.into_iter()).zip(self.taken_apart(b).2);
        (parts.all(|it| self.gaps(it, calls, &mut left, &mut found))).then_some(found)
    }

    /// Reads the unread values in sight that are known equal to another term.
    pub fn read_what_is_equated(&mut self) -> bool {
        while let Some(&n) = self.equal.seen.get(self.sought.seen_unread.at()) {
            self.sought.seen_unread.0 += 1;
            if let Head::Unread(_) = self.head(n) {
                self.sought.unread.push(n);
            }
        }
        let equated = |&n: &N| !self.sought.shown.contains(&n) && self.class(n).len() > 1;
        let all = Vec::from_iter(self.sought.unread.iter().copied().filter(equated));
        self.toil(self.sought.unread.len() as u64);
        all.iter().for_each(|&n| _ = self.show(Gap::Unread(n)));
        !all.is_empty()
    }

    /// Where one function stands at two arguments, one of unknown form is split on or opened.
    pub fn two_arguments(&mut self) -> Try<bool> {
        if self.read_what_is_equated() {
            return Ok(true);
        } else if !self.has_grown(1) {
            return Ok(false);
        }
        // (a try looks at the functions of what it has brought)
        let new = (self.tries > 0).then(|| self.equal.seen[self.sought.two_at.at()..].to_vec());
        for pair in self.pairs_of_calls(new, Self::holds_what_is_shut) {
            let found = self.gaps_between_calls(pair, 0).unwrap_or_default();
            let shut = |it: &&Gap| matches!(it, Gap::Record(_) | Gap::Flat(_));
            if let Some(&gap) = found.iter().find(shut)
                && self.close_the_gap(gap)?
            {
                return Ok(true);
            }
        }
        self.sought.two_at.0 = self.equal.seen.len() as u64;
        Ok(false)
    }

    /// Where two terms that are wanted equal, or two calls near the goal, differ only in some parts, these are joined, opened, split on
    /// or compared at new variables.
    pub fn join_across(&mut self, goal: Goal) -> Try<bool> {
        if !self.has_grown(2) {
            return Ok(false);
        }
        let calls = if self.ground { u32::MAX } else { CALLS };
        // (a comparison inside another concerns what the outer one has exposed)
        let (inner, near) = (self.sought.comparing.0 > 0, self.near(goal));
        let is_near = |s: &Self, n| near.as_ref().is_none_or(|it| it.contains(&s.root(n)));
        let serves = |s: &Self, (a, b)| !inner || is_near(s, a) && is_near(s, b);
        let (far, mut more) = (self.how.means.more, false);
        if self.ground && !(far || inner || self.met.wants.more) {
            let mut all = self.pairs_of_calls(None, |s, n| !is_near(s, n)).into_iter();
            let passed = all.any(|it| {
                (self.gaps_between_calls(it, calls - 1)).is_some_and(|it| !it.is_empty())
            });
            self.met.wants.more = passed;
        }
        self.premises_want_elements()?;
        let types = self.types_to_join();
        let denied = self.denied().iter().map(|it| (it.0, it.1));
        let wanted = self.sought.wanted.all().iter().copied();
        for pair in Vec::from_iter(wanted.chain(denied).chain(types)) {
            self.has_steps()?;
            let (mut found, met, most) = (Vec::new(), Map::default(), usize::MAX);
            if serves(self, pair)
                && self.gaps(pair, calls, &mut Left { met, most }, &mut found)
                && self.close_the_gaps(found)?
            {
                // (a far pair may close all cases at once)
                more = true;
                if !far || self.a_join_asks().is_some() {
                    return Ok(true);
                }
            }
        }
        let classes = near.as_ref().filter(|_| !far).map(|it| it.sorted());
        let of = classes.map(|all| Vec::from_iter(all.into_iter().flat_map(|n| self.class(n))));
        let pairs = self.pairs_of_calls(of, |s, n| far || is_near(s, n));
        for &pair in &pairs {
            if serves(self, pair)
                && let Some(found) = self.gaps_between_calls(pair, calls - 1)
                && self.close_the_gaps(found)?
            {
                return Ok(true);
            }
            self.has_steps()?;
        }
        // (where other arguments keep two calls apart, a key of both may still want their numbers known equal)
        let due = !(more || inner || self.ground);
        for (a, b) in pairs.into_iter().filter(|_| due) {
            for (x, y) in (self.taken_apart(a).2.into_iter()).zip(self.taken_apart(b).2) {
                if !self.same(x, y)
                    && [x, y].iter().all(|&it| self.is_a_number(it))
                    && self.value(x) == self.value(y)
                {
                    return self.close_the_gap(Gap::Numbers(x, y));
                }
            }
        }
        Ok(more)
    }

    /// Closes them up to the first that stays. Whether anything was added or asked.
    fn close_the_gaps(&mut self, all: Vec<Gap>) -> Try<bool> {
        let mut more = false;
        for gap in all {
            if !self.close_the_gap(gap)? {
                break;
            }
            more = true;
            if self.a_join_asks().is_some() {
                break;
            }
        }
        Ok(more)
    }

    fn close_the_gap(&mut self, it: Gap) -> Try<bool> {
        let split = match it {
            Gap::Numbers(a, b) => match self.follows_eq(a, b)? {
                Some(path) => {
                    self.join(path);
                    return Ok(true);
                }
                None => Split::Equal(a, b),
            },
            Gap::Proofs(path) => {
                self.join(path);
                return Ok(true);
            }
            Gap::OverProofs(a, b) => {
                self.met.proofs_apart = true;
                return Ok(self.join_over_proofs(a, b).is_some());
            }
            Gap::Flat(n) if self.waits_as_idle(n) => return Ok(false),
            Gap::Flat(n) => Split::Term(n),
            Gap::Functions(a, b) => return self.at_new_variables(a, b),
            Gap::Unread(_) | Gap::Record(_) => return Ok(self.show(it)),
        };
        self.sought.asked.set(Some(split));
        Ok(true)
    }

    /// Joins two functions if they convert, or are proved equal at new arguments.
    pub fn at_new_variables(&mut self, a: N, b: N) -> Try<bool> {
        let (s, t) = (self.type_of(a), self.type_of(b));
        let (x, y) = (self.root(a), self.root(b));
        let key = (x.min(y), x.max(y), self.epoch());
        if !self.sought.at_variables.insert(key) || !self.one_type(s, t) {
            return Ok(false);
        } else if self.join_if_they_convert(a, b) {
            return Ok(true);
        } else if let Some(&path) = self.of_sought.equal.get(&(a, b))
            && self.serves_here(path)
        {
            self.join(path);
            return Ok(true);
        }
        let (ground, kept) = (self.ground, &self.of_sought);
        let steps = match ground {
            true => u64::MAX,
            false => AT_VARIABLES.min(ALL_AT_VARIABLES.saturating_sub(kept.spent)),
        };
        if !ground && (self.sought.comparing.0 >= NESTED || steps == 0) {
            self.cut(Count::Comparisons);
            return Ok(false);
        }
        let (began, deep, pi) = (self.steps(), self.sought.comparing.0, self.force(s));
        let done = self.a_try(steps, |s| {
            s.sought.comparing.0 += 1;
            s.at_a_new_variable(a, b, pi)
        });
        if deep == 0 {
            self.of_sought.spent += self.steps() - began;
        }
        match done {
            Ok(found) => {
                if let Some(path) = found {
                    self.of_sought.equal.insert((a, b), path);
                    self.join(path);
                }
                Ok(found.is_some())
            }
            Err(Stop::Count(Count::Steps)) if ground => Err(Stop::Count(Count::Steps)),
            Err(Stop::Count(_)) => {
                self.cut(Count::Comparisons);
                Ok(false)
            }
            Err(_) => Ok(false),
        }
    }
}
