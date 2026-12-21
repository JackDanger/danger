// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How far a call is unfolded before a walk looks at its parts (s4 §4.13). Every stage of its computation is the same value: a `Reading` picks
//! the stage, and `Shown` holds it. `course` follows a value from call to call, `matches` and `left` ask about a function's own match,
//! and `made` tells an author's definitions from generated ones.

mod course;
mod left;
mod made;
mod matches;

pub use made::Made;

use crate::Tc;
use crate::matcher::Frame;
use antt_values::value::ATOMS;
use antt_values::{DefId, Held, Kind, Map, Node, Set, Tag, Tm, Val, View};
use course::Course;
use made::Names;
use std::rc::Rc;

/// Once a call has taken more steps than this to read, the calls of its definition that have one text share one reading.
const DEAR: u64 = 4096;

/// Which form of a call a walk shows.
#[derive(Clone, Copy)]
pub(crate) struct Reading<'x> {
    /// the definitions that the tactic's list names, whose calls are opened
    pub opened: &'x [DefId],
    /// only what fires is opened: a definition that just stands for something stays
    pub held: bool,
    /// a call stays only while its function's own match waits on an argument or lacks it, or while it is stuck under an elimination
    pub computed: bool,
    /// a call that fits a clause of its function reads as that clause's right side
    pub by_clauses: bool,
    /// for a round of `simp`, which is shown a stuck call under an eliminator too
    pub round: bool,
}

/// What a walk shows of a value.
#[derive(Clone)]
pub(crate) struct Shown {
    /// a head form, or a folded call with the frames that stand over it
    pub v: Val,
    /// the node of the call at the head of `v`, if that stays folded
    pub call: Option<Val>,
    /// the definitions of the text that were opened on the way to `v`, outermost first
    pub through: Rc<[DefId]>,
    /// a call was opened on the way
    pub opened: bool,
    /// with `computed` and `by_clauses`: the opened calls of the text and of `where` blocks that had nothing but arguments over them
    pub passed: Rc<[Passed]>,
    /// a reading with `computed` may show more
    pub may_hide: bool,
    /// without `computed`: the definition of the text whose call stays because it is stuck
    pub kept: Option<DefId>,
    /// without `computed`: something has fired on the way to `v`, a clause, or a call's own projection or path application
    pub fired: bool,
    /// `call` waits, under no eliminator: [`crate::walk::Here::stuck_call`] at an ordinary place
    pub stuck: bool,
    /// the number of calls on the way, by which [`Tc::shown`] charges
    calls: u64,
    /// the cases that were named on the way, to be named again when this answer is reused
    names: Rc<[(Val, Val)]>,
    /// the value whose reading has the rest of `through` and `passed`: a chain of clauses keeps each entry once
    rest: Option<Val>,
}

/// A call that was opened on the way to the form that is shown.
#[derive(Clone, Copy)]
pub(crate) struct Passed {
    pub call: Val,
    /// it was read as a clause's right side
    pub by_a_clause: bool,
    /// how many of [`Shown::through`] came before it
    pub through: usize,
}

/// What readings keep for as long as a tactic runs.
#[derive(Default)]
pub struct Ways {
    /// `Machine::moves` when the answers about values were found: they go stale when a blank is solved
    moves: u32,
    /// each [`Reading::opened`] so far, so that a key can name it by its number
    lists: Vec<Vec<DefId>>,
    /// by value and `key`: what is shown, and what a call reads as by its clause
    shown: Map<(Val, u32), Shown>,
    by_clauses: Map<(Val, u32), Option<Val>>,
    /// the definitions of which a call took more than [`DEAR`] steps to read, and the first call of each text
    dear: Set<DefId>,
    texts: Map<(Tm, Val), Val>,
    by_cases: Map<(DefId, Held), bool>,
    matches: matches::Matches,
    names: Names,
    left: left::Left,
    pub(crate) needs: crate::motive::needs::Last,
}

impl Ways {
    /// A walk begins: cases have only the names that it meets itself. What is given belongs to the walk that was under way.
    pub(crate) fn anew(&mut self) -> Names {
        std::mem::take(&mut self.names)
    }

    pub(crate) fn goes_on(&mut self, names: Names) {
        self.names = names;
    }

    /// The number under which answers for this reading are kept. Stale answers are dropped first.
    fn key(&mut self, moves: u32, how: Reading) -> u32 {
        if std::mem::replace(&mut self.moves, moves) != moves {
            self.shown.retain(|it, _| !it.0.meta());
            self.by_clauses.retain(|it, _| !it.0.meta());
            self.left.forgets();
            self.matches.forgets();
            self.texts.retain(|_, call| !call.meta());
        }
        let known = self.lists.iter().position(|it| it == how.opened);
        let list = known.unwrap_or_else(|| {
            self.lists.push(how.opened.to_vec());
            self.lists.len() - 1
        });
        let marks = [how.held, how.computed, how.by_clauses, how.round];
        (marks.into_iter()).fold(list as u32, |all, it| all << 1 | u32::from(it))
    }
}

impl Tc<'_, '_> {
    /// What the reading shows of `v`. If calls lie on the way it costs a step for each and one more, whether or not the answer was kept.
    pub(crate) fn shown(&mut self, v: Val, how: Reading) -> Shown {
        let it = self.read(v, how);
        self.ways.names.met.clear();
        self.spend(it.calls + u64::from(it.calls > 0));
        it
    }

    /// The same without that charge.
    pub(crate) fn read(&mut self, v: Val, how: Reading) -> Shown {
        self.m.meter.probe();
        let v = self.m.open(v);
        let mut it = self.read_in_part(v, how);
        let Some(mut next) = it.rest.take() else {
            return it;
        };
        let (mut through, mut passed) = (it.through.to_vec(), it.passed.to_vec());
        loop {
            let key = (next, self.ways.key(self.m.moves(), how));
            let known = self.ways.shown.get(&key).cloned();
            let rest = known.unwrap_or_else(|| self.read_in_part(next, how));
            passed.extend(rest.passed.iter().map(|it| Passed {
                through: it.through + through.len(),
                ..*it
            }));
            through.extend(&*rest.through);
            let Some(further) = rest.rest else { break };
            next = further;
        }
        (it.through, it.passed) = (through.into(), passed.into());
        (self.m).holds_beside(size_of_val(&*it.through) + size_of_val(&*it.passed));
        let key = (v, self.ways.key(self.m.moves(), how));
        self.ways.shown.insert(key, it.clone());
        it
    }

    /// The same, but for what [`Shown::rest`] has.
    fn read_in_part(&mut self, v: Val, how: Reading) -> Shown {
        self.m.meter.probe();
        let v = self.m.open(v);
        if !v.waits() {
            return self.at_rest(v, how);
        }
        let key = (v, self.ways.key(self.m.moves(), how));
        if let Some(known) = self.ways.shown.get(&key) {
            self.ways.names.learns(&known.names);
            return known.clone();
        }
        let named = self.ways.names.met.len();
        let shares = how.computed && !how.round && self.m.kind(v) == Kind::Call;
        let first = shares.then(|| self.first_of_its_text(v)).flatten();
        let mut it = match first.filter(|&it| it != v) {
            Some(first) => self.read_in_part(first, how),
            None => {
                let began = self.steps();
                let mut course = Course::from(self, v, how);
                let at = match how.computed {
                    true => course.computed(self, v, how),
                    false => course.plain(self, how),
                };
                let it = course.shown(self, how, at);
                if shares
                    && self.steps() - began > DEAR
                    && self.ways.dear.insert(self.def_called(v))
                {
                    self.first_of_its_text(v);
                }
                it
            }
        };
        it.names = self.ways.names.since(named);
        let lists = size_of_val(&*it.through) + size_of_val(&*it.passed) + size_of_val(&*it.names);
        (self.m).holds_beside(size_of::<((Val, u32), Shown)>() + lists);
        self.ways.shown.insert(key, it.clone());
        it
    }

    /// How many calls lie on the way of a stuck value that a call waits on. Reading it gives names to the cases on that way.
    fn calls_on_the_way(&mut self, v: Val, how: Reading) -> u64 {
        self.m.meter.probe();
        let by_clauses = false;
        self.read(v, Reading { by_clauses, ..how }).calls
    }

    /// For a call of a dear definition: the first call met that reads as the same term in the tactic's context, at the same levels.
    fn first_of_its_text(&mut self, call: Val) -> Option<Val> {
        let dear = self.ways.dear.contains(&self.def_called(call));
        // (with a dimension or a face about, one text can have several values)
        (dear && (call.flags() | self.cx.flags()) & ATOMS == 0).then_some(())?;
        let text = (self.reading(self.cx, call)?, self.m.part(call, 0));
        Some(*self.ways.texts.entry(text).or_insert(call))
    }

    /// The value with generated definitions unfolded, up to a head form or a call that an author wrote.
    pub(crate) fn as_written(&mut self, mut v: Val) -> Shown {
        loop {
            v = self.fold(v);
            match self.called(v).map(|d| self.made(d)) {
                Some(Made::Text | Made::Where) => {
                    let call = Some(self.head_of(v));
                    return Shown {
                        call,
                        ..Shown::as_it_is(v)
                    };
                }
                Some(_) => v = self.m.step(v),
                None => return Shown::as_it_is(v),
            }
        }
    }

    /// The head form of `v`: the one that the reading shows, if it leaves no call, so that the parts keep their calls.
    pub(crate) fn head_form(&mut self, v: Val, how: Reading) -> Val {
        let shown = self.read_in_part(v, how);
        match shown.call {
            Some(_) => self.m.force(v),
            None => shown.v,
        }
    }

    /// Whether the call at the head of `v`, under no eliminator, takes a variable as an argument and is stuck on a field of it.
    pub(crate) fn waits_on_a_field(&mut self, v: Val) -> bool {
        let (call, end) = (self.head_of(v), self.m.force(v));
        let stuck = end.stuck() && !self.m.is_eliminated(v);
        let Some(s) = stuck.then(|| self.spine(end)).flatten() else {
            return false;
        };
        let field = matches!(s.frames.first(), Some(Frame::Proj(_))) && s.head.tag() == Tag::Var;
        field && (self.m.parts(call).from(1).iter()).any(|a| self.m.force(a) == s.head)
    }

    /// Which of the first 64 arguments after an eliminator's frame belong to a match on an indexed family, as bits: the proofs of its index equations,
    /// which are `refl`, and the earlier arguments that such an equation names.
    pub(crate) fn index_equations(&mut self, frame: Val, after: &[Frame]) -> u64 {
        let args = after.iter().take(64);
        let args = args.map_while(|it| {
            if let Frame::App(a) = *it {
                Some(a)
            } else {
                None
            }
        });
        let mut all = 0;
        for (a, k) in args.zip(0..) {
            let a = self.fold(a);
            all |= u64::from(self.is_refl(a)) << k;
        }
        if all == 0 {
            return 0;
        }
        let ty = self.m.type_of(frame);
        let ty = self.m.force(ty);
        let mut text = (ty.tag() == Tag::Pi).then(|| self.m.text_in(ty));
        for k in 0..64 - all.leading_zeros() {
            let Some(Node::Pi(dom, cod)) = text.map(|t| self.m.node(t)) else {
                break;
            };
            for j in 0..if all >> k & 1 == 1 { k } else { 0 } {
                all |= u64::from(self.m.terms.mentions(dom, k - 1 - j, k - j)) << j;
            }
            text = Some(cod);
        }
        all
    }

    fn is_refl(&self, v: Val) -> bool {
        let View::Con(c, _) = self.m.view(v) else {
            return false;
        };
        let data = self.m.outer_id(self.m.con_ref(c).data.0).1;
        self.looks.prim().is_some_and(|it| it.id.data == data)
    }

    /// What is shown of a head form. A constant at its head, which does not unfold, is treated as a call that can go no further: it is shown
    /// where a stuck call would be, and else counts as opened.
    fn at_rest(&mut self, v: Val, how: Reading) -> Shown {
        let mut it = Shown::as_it_is(v);
        let head = v.stuck().then(|| self.head_of(v));
        let Some(head) = head.filter(|&it| self.m.kind(it) == Kind::Rigid) else {
            return it;
        };
        let d = DefId(self.m.aux(head));
        let (taken_apart, eliminated) = (self.is_taken_apart(v), self.m.is_eliminated(v));
        let shows = match eliminated {
            true => how.round || how.computed,
            false => (taken_apart || how.held) && (how.computed || !how.opened.contains(&d)),
        };
        let told = (self.made(d) == Made::Text).then_some(d);
        if shows {
            (it.call, it.stuck) = (Some(head), taken_apart && !eliminated);
            it.kept = told.filter(|_| it.stuck && !how.computed);
        } else {
            it.through = told.into_iter().collect();
        }
        (it.may_hide, it.calls) = ((shows || eliminated) && !how.computed, 1);
        it
    }

    /// Whether the reading may open the call by a clause: not if it is listed, generated or of a `where` block.
    pub(crate) fn reads_by_clauses(&mut self, call: Val, how: Reading) -> bool {
        let d = self.def_called(call);
        how.by_clauses && !how.opened.contains(&d) && self.made(d) == Made::Text
    }

    /// Whether the head form is a λ of any kind. A constant that lacks arguments is none.
    pub(crate) fn is_a_function(&self, v: Val) -> bool {
        use Kind::*;
        matches!(
            self.m.kind_of(v),
            Some(Clo | Line | DimClo | Native | Delay | ExtLam)
        )
    }

    /// Whether some frame over the head is no application.
    fn is_taken_apart(&mut self, mut v: Val) -> bool {
        while self.m.kind(v) == Kind::App {
            v = self.m.below(v);
        }
        self.m.is_frame(v)
    }

    /// The definition at a node of kind `Call` or `Op`.
    fn def_called(&self, call: Val) -> DefId {
        DefId(self.m.aux(call))
    }
}

impl Shown {
    /// With no call shown or opened.
    pub(crate) fn as_it_is(v: Val) -> Shown {
        Shown {
            v,
            call: None,
            through: Rc::new([]),
            opened: false,
            passed: Rc::new([]),
            may_hide: false,
            kept: None,
            fired: false,
            stuck: false,
            calls: 0,
            names: Rc::new([]),
            rest: None,
        }
    }
}
