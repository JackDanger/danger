// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that the parts of `rw` share, the refusals and notes of a family, and what a call says when it ends.

use super::Call;
use super::family::{Family, Look};
use super::open::{as_a_blank, is_own};
use super::path::Path;
use crate::iff::{Converses, End};
use crate::matcher::Binds;
use crate::motive::{Found, Turn};
use crate::no::{Class, Fields, Part};
use crate::walk::IN_THE_CASES;
use crate::{Made, No, Res, Tc};
use antt_tree::Place;
use antt_tree::call::{For, Remark};
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Binder, BlankId, Cx, DefId, Lenv, Node, Set, Tm, Val, View};

/// The steps of one search that serves words alone.
pub const FOR_WORDS: u64 = 1_000_000;

/// Marks a refusal at which `first_of` stops.
pub const STANDS: u8 = antt_tree::call::No::STANDS;

/// The field that quotes an entry.
pub fn entry(text: TmId) -> (&'static str, Part) {
    ("entry", crate::rules::quoted(text))
}

/// The call, or the text around it, may be given up for another.
pub fn is_tried(tc: &Tc) -> bool {
    tc.stands.tried || tc.stands.in_a_try
}

pub fn rewrites(of_a_hypothesis: bool) -> Part {
    Part::Word(match of_a_hypothesis {
        true => "TheTypeOfAHypothesis",
        false => "TheGoal",
    })
}

fn number(n: impl Into<u64>) -> Part {
    Part::Number(n.into().into())
}

impl Look {
    /// For words: whether a quick search finds the term. No, if that takes too long to tell.
    fn finds(mut self, tc: &mut Tc) -> bool {
        self.target.late = false;
        let search = |tc: &mut Tc| tc.a_later_step(FOR_WORDS, |tc| self.search(tc).run(tc));
        matches!(tc.for_words(search), Some(Ok(Found { body: Some(_), .. })))
    }
}

impl Call {
    /// What is rewritten, as a sentence calls it.
    pub fn in_words(&self) -> &'static str {
        match self.at_h {
            true => "the hypothesis's type",
            false => "the goal",
        }
    }

    fn whole_in_words(&self) -> (&'static str, Part) {
        ("whole", Part::Word(self.in_words()))
    }

    /// The two fields with which most refusals begin.
    pub fn who(&self) -> Fields {
        vec![
            ("tactic", Part::Word(self.tactic)),
            ("rewrites", rewrites(self.at_h)),
        ]
    }

    pub fn no(&self, kind: Kind, class: Class, code: &'static str, at: Place) -> Box<No> {
        let mut no = No::new(kind, class, code, at);
        no.fields = self.who();
        no
    }

    /// Equation `k` has its right side rewritten.
    pub fn goes_back(&self, k: usize) -> bool {
        self.list.equations[k].back != self.inverse
    }

    /// The edit that reverses equation `k`: an arrow more, or one less.
    pub fn turned(&self, k: usize) -> Part {
        let it = &self.list.equations[k];
        let by = match it.back {
            true => "DroppingTheArrow",
            false => "WritingTheArrow",
        };
        Part::Row(vec![entry(it.text), ("by", Part::Word(by))])
    }

    /// The tactic that takes an unmarked equation the way in which equation `k` is taken.
    fn by_its_way(&self, k: usize) -> (&'static str, Part) {
        let tactic = if self.goes_back(k) { "rw⁻¹" } else { "rw" };
        ("tactic", Part::Word(tactic))
    }

    /// For `Tc::doing`, while a side of equation `k` is sought.
    pub fn doing(&self, k: usize) -> Part {
        let side = if self.goes_back(k) { "right" } else { "left" };
        let fields = vec![
            ("side", Part::Word(side)),
            self.by_its_way(k),
            ("path", crate::rules::quoted(self.list.equations[k].text)),
        ];
        Part::Form("rw", fields)
    }

    /// Advice to add if the last term or a later equation is refused.
    pub fn advises(&self, tc: &mut Tc, code: &'static str, fields: Fields) {
        tc.later.push((Remark::Advice, (tc.at, code, fields)));
    }

    /// A note beside such a refusal. Nothing follows inside `L at h`, so there it is told at once.
    fn remarks(&self, tc: &mut Tc, code: &'static str, fields: Fields) {
        match self.at_h {
            true => tc.note(tc.at, code, fields),
            false => tc.later.push((Remark::Later, (tc.at, code, fields))),
        }
    }

    /// Refuses what is to be rewritten, if something in it is open.
    pub fn is_determined(&mut self, tc: &mut Tc) -> Res {
        let (whole, code) = (self.whole, "rw-what-it-rewrites-is-not-determined");
        if !std::mem::take(&mut self.may_be_open) || tc.m.first_open(whole).is_none() {
            return Ok(());
        }
        tc.give_units();
        let open = match tc.determined(tc.cx, whole) {
            Ok(it) => {
                self.whole = it;
                return Ok(());
            }
            Err(open) => open,
        };
        // (it goes by how the type is written: a relation's last two arguments are its ends)
        let (written, terms) = (tc.m.quote(tc.cx, whole), tc.m.terms);
        let ends = match (terms.node(written), terms.applied(written)) {
            (Node::Ext(1, _, faces), _) => Vec::from_iter(faces.iter().map(|it| it[1])),
            (_, (f, args)) if terms.def(f).is_some() => {
                args.last_chunk::<2>().map_or(Vec::new(), Vec::from)
            }
            _ => Vec::new(),
        };
        let is_open = |b: BlankId| is_own(tc, b) || !self.list.is_a_hole(tc, b);
        let an_end = (ends.iter()).any(|&t| as_a_blank(tc, terms.head_of(t)).is_some_and(is_open));
        Err(self
            .not_determined(code, tc.at, (tc.cx, whole, self.in_words()), open)
            .with("an_end_is_open", Part::Flag(an_end)))
    }

    /// `shown`: the value in which `open` stands; `what`: what the message calls it.
    pub fn not_determined(
        &self,
        code: &'static str,
        at: Place,
        (cx, shown, what): (Cx, Val, &'static str),
        open: Result<BlankId, u32>,
    ) -> Box<No> {
        let refusal = Part::Open(Part::Val(cx, shown).into(), what);
        self.no(Kind::RewriteUndetermined, Class::NotDeterminedYet, code, at)
            .with("refusal", refusal)
            .about(open)
    }

    fn stand(&self, found: &Found) -> Part {
        let fields = vec![
            self.whole_in_words(),
            ("places", Part::List(found.out.occurrences.clone())),
            ("all", number(found.out.count)),
        ];
        Part::Form("where-occurrences-stand", fields)
    }

    fn unsearched(&self, found: &Found) -> Option<Fields> {
        (!found.skipped.is_empty() || found.untyped > 0).then(|| {
            vec![
                self.whole_in_words(),
                ("places", Part::List(found.skipped.clone())),
                ("untested", number(found.untyped)),
            ]
        })
    }

    fn left_unsearched(&self, found: &Found) -> Part {
        (self.unsearched(found)).map_or(Part::Absent, |it| Part::Form("left-unsearched", it))
    }

    pub fn ill_typed(
        &self,
        tc: &Tc,
        (start, body): (Cx, Tm),
        found: &Found,
        gave_up: bool,
    ) -> Box<No> {
        let mut motive = self.who();
        motive.extend([
            ("refusal", Part::Kernel(start, body, Val::NONE)),
            ("occurrences", number(found.out.count)),
            ("gave_up", Part::Flag(gave_up)),
            ("where_they_stand", self.stand(found)),
            ("left_unsearched", self.left_unsearched(found)),
        ]);
        let (kind, code) = (Kind::RewriteMotiveIllTyped, "rw-motive-is-ill-typed");
        No::new(kind, Class::KernelRefusedWhatWasBuilt, code, tc.at)
            .with("motive", Part::Row(motive))
    }

    pub fn no_occurrence(
        &self,
        tc: &mut Tc,
        k: usize,
        path: &Path,
        look: &Look,
        found: &Found,
    ) -> Box<No> {
        let (cx, exposed) = (tc.cx, &found.out.exposed);
        let side = if path.right { "Right" } else { "Left" };
        let looked = exposed.iter().take(5).map(|d| Part::Ref(d.0));
        let mut what = self.who();
        what.extend([
            ("side", Part::Word(side)),
            ("endpoint", Part::Val(cx, path.from)),
            ("whole", Part::Val(cx, self.whole)),
            ("looked_inside", Part::List(looked.collect())),
            ("looked_inside_in_all", number(exposed.len() as u64)),
            ("left_as_they_stand", number(found.skipped.len() as u64)),
            ("not_tested", number(found.untyped)),
            ("said_of_those", self.left_unsearched(found)),
        ]);
        let no = |what: &Fields, other: Part| {
            let what = [what, &[("the_other_endpoint_occurs", other)][..]].concat();
            let (kind, code) = (
                Kind::RewriteNoOccurrence,
                "rw-no-occurrence-of-the-endpoint",
            );
            (No::new(kind, Class::NothingFound, code, tc.at).with("what", Part::Row(what)))
                .with("@vain", Part::Val(cx, self.whole))
                .with("@more", super::one_more(cx, self.whole, path.from))
                .with("@more", found.says_if_cut())
        };
        let (plain, turned) = (no(&what, Part::Absent), no(&what, self.turned(k)));
        tc.has_refused(&plain);
        let alone = self.list.equations.len() == 1;
        let mut kept = Vec::from_iter(found.out.kept.iter().copied().take(4));
        kept.retain(|&d| alone && tc.unfolds_here(d));
        let other = !path.names_its_other_end(tc);
        if kept.is_empty() && !other || !tc.is_the_last_run() {
            return plain;
        }
        kept.retain(|&d| {
            let opened = Vec::from_iter([d].into_iter().chain(tc.holder(d)));
            !states_a_path(tc, d) && look.opening(&opened).finds(tc)
        });
        let other = other && Look::new(tc, self.whole, (path.to, path.at), &look.opened).finds(tc);
        let shut = kept.into_iter().map(|d| Part::Ref(d.0)).collect();
        (if other { turned } else { plain }).with("@shut", Part::List(shut))
    }

    /// The notes on the family that serves equation `k`, the hover, and what is told if the rest is refused. `self.whole` is what it has left.
    pub fn tells_of(
        &self,
        tc: &mut Tc,
        k: usize,
        path: &Path,
        (it, body): (&Family, Tm),
        steps: u64,
    ) {
        let (found, target, left) = (&it.found, it.look.target, it.left);
        if target.held {
            tc.note(tc.at, "tactic-kept-the-calls", Vec::new());
        }
        if target.only == Some(Turn::Whole) {
            tc.note(tc.at, "rw-left-records-whole", Vec::new());
        }
        if left > 0 {
            let fields = vec![
                self.by_its_way(k),
                ("left", number(left)),
                ("all", number(found.out.count)),
                ("it", Part::Word(if left == 1 { "it" } else { "them" })),
                self.whole_in_words(),
            ];
            tc.note(tc.at, "rw-left-some-occurrences", fields);
        }
        if let Some(mut fields) = self.unsearched(found) {
            fields.push(("rewrote", number(found.out.count - left)));
            tc.note(tc.at, "rw-left-unsearched", fields);
        }
        tc.hover("rw", |tc| {
            let x = tc.m.name("x");
            let motive = Part::Tm(tc.cx, tc.m.out().lam(x, Binder::Term, body));
            let looked = found.out.exposed.iter().map(|d| Part::Ref(d.0));
            vec![
                self.by_its_way(k),
                ("motive", Part::Clipped(Part::plain(motive).into(), 4_000)),
                ("all", number(found.out.count)),
                ("left", number(left)),
                ("looked", Part::List(looked.collect())),
                ("stand", self.stand(found)),
                ("aside", self.left_unsearched(found)),
                ("steps", number(steps)),
            ]
        });
        if tc.advises() {
            self.advises_on(tc, k, path, (it, body));
        } else if self.at_h {
            tc.later.push((Remark::Later, (tc.at, "", Vec::new())));
        }
    }

    fn advises_on(&self, tc: &mut Tc, k: usize, path: &Path, (it, body): (&Family, Tm)) {
        let (out, equation) = (&it.found.out, &self.list.equations[k]);
        if let (Some(place), 0) = (&out.in_a_whole_record, it.left) {
            let fields = vec![self.whole_in_words(), ("place", place.clone())];
            self.remarks(tc, "rw-went-into-a-record", fields);
        }
        let plainly = |tc: &mut Tc| it.look.search(tc).in_plain_sight(tc, body);
        if !it.look.target.held
            && let Some(Some(n)) = tc.for_a_note(FOR_WORDS, plainly)
        {
            let code = match it.left == 0 && n < out.count {
                true => "rw-went-into-cases",
                false => "rw-unfolded-a-call",
            };
            self.remarks(tc, code, Vec::new());
        }
        if self.at_h {
            return;
        }
        let computed = |tc: &mut Tc| tc.has_computed(path.from, 2);
        if path.found && tc.for_a_note(IN_THE_CASES, computed) == Some(true) {
            self.advises(tc, "rw-took-it-as-written", vec![entry(equation.text)]);
        }
        let again = |tc: &mut Tc| {
            let sought = (path.from, path.at);
            !path.stands_in_its_other_end(tc)
                && Look::new(tc, self.whole, sought, &self.list.opened).serves(tc)
        };
        if self.has_a_rest
            && k + 1 == self.list.equations.len()
            && tc.for_a_note(IN_THE_CASES, again) == Some(true)
        {
            let arrow = Part::Word(if equation.back { "← " } else { "" });
            let mut fields = vec![("arrow", arrow), entry(equation.text)];
            fields.extend(
                path.chosen
                    .then_some(("taken", Part::Val(tc.cx, path.from))),
            );
            self.advises(tc, "rw-list-it-once-more", fields);
        }
    }
}

/// Whether the definition's type ends in a path, so that its name in a list would be an equation.
fn states_a_path(tc: &mut Tc, d: DefId) -> bool {
    let own = tc.m.levels_of(d);
    let level = |j| tc.m.level_param(tc.first_pattern + j);
    let levels = Vec::from_iter((0..own).map(level));
    let lv = Lenv::new(tc.m.levels(&levels), tc.cx.held());
    let ty = tc.m.def_type(d, lv);
    let ends = tc.for_a_note(IN_THE_CASES, |tc| tc.ends_in(tc.cx, ty));
    ends == Some(End::Path)
}

impl Path {
    /// The other end is a variable, which the end that is rewritten names.
    pub fn names_its_other_end(&self, tc: &mut Tc) -> bool {
        let to = tc.fold(self.to);
        let View::Var(l) = tc.m.view(to) else {
            return false;
        };
        let (from, x) = (tc.without_lets(tc.cx, self.from), tc.cx.depth - 1 - l);
        tc.m.terms.mentions(from, x, x + 1)
    }

    /// Sets `found` from the notes of the place that was taken.
    pub fn was_found(&mut self, tc: &mut Tc, noted: &Binds) {
        self.found = tc.advises() && noted.terms.iter().any(|it| tc.has_fields(it.1));
    }

    /// The end that is rewritten is written in the other one.
    fn stands_in_its_other_end(&self, tc: &mut Tc) -> bool {
        let [from, to] = [self.from, self.to].map(|it| tc.m.quote_at(tc.cx, it, self.at));
        let head = tc.m.terms.head_of(from);
        let (mut todo, mut seen) = (vec![(to, 0)], Set::default());
        while let Some((t, under)) = todo.pop() {
            if tc.m.terms.head_of(t) == tc.m.shift(head, under) && t == tc.m.shift(from, under) {
                return true;
            }
            let kids = tc.m.terms.kids(t).map(|(kid, more)| (kid, under + more));
            todo.extend(kids.filter(|&it| seen.insert(it)));
        }
        false
    }
}

/// The answer, with what is told of the list beside it. A refusal of the call's own carries what was kept for a refusal of its rest.
pub fn at_the_end(tc: &mut Tc, call: &mut Call, made: Res<Made>) -> Res<Made> {
    let made = made.and_then(|made| call.list.ends(tc).map(|()| made));
    let mut blanks = call.list.equations.iter().flat_map(|it| &it.entry.blanks);
    if made.is_ok() && call.has_a_rest && blanks.any(|it| it.1 == For::Recursion) {
        call.advises(tc, "rw-found-for-a-recursive-call", Vec::new());
    }
    made.map_err(|mut no| {
        if no.class != Class::Kept {
            for (is, (at, code, fields)) in std::mem::take(&mut tc.later) {
                match is {
                    Remark::Advice => no.fields.push(("@more", Part::Form(code, fields))),
                    _ if code.is_empty() => {}
                    _ => tc.note(at, code, fields),
                }
            }
            let besides = call.list.besides(tc);
            no.fields
                .extend(besides.map(|it| ("@more", Part::Form(it.0, it.1))));
        }
        no
    })
}
