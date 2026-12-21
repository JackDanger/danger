// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refusals and advice. Nothing is read back here: the parts are written out if the refusal is heard.

use super::Call;
use super::atoms::Is;
use super::goal::{PARTS, Step};
use super::kit::K;
use super::lemmas::{GROWN, TAKEN, TRIED};
use super::means::{Ended, PAST, Refusal};
use super::read::{Atom, MONOMIALS};
use super::solve::Stop;
use crate::fields::{self, Missed};
use crate::int::Int;
use crate::matcher::Frame;
use crate::no::{Class, Fields, No, Part};
use crate::tc::Tc;
use antt_tree::Place;
use antt_tree::finding::Kind;
use antt_values::{Cx, Machine, Tag, Tm, Val, View};

pub const NOT_READ: &str = "omega-goal-is-not-read";
pub const TOO_MANY_PARTS: &str = "omega-goal-has-too-many-parts";
/// How many atoms and premises are shown, and how many bytes of each.
const SHOWN: [usize; 2] = [8, 3];
const BYTES: u32 = 300;
/// The nodes of a goal with no atom that is shown, and the steps of a look for advice.
const SHORT: u64 = 64;
const A_LOOK: u64 = 20_000;

pub fn no(class: Class, code: &'static str, at: Place) -> Box<No> {
    No::new(Kind::TacticRefused, class, code, at)
}

fn number(n: usize) -> Part {
    Part::Number(n as i128)
}

fn maybe<T>(it: Option<T>, part: impl FnOnce(T) -> Part) -> Part {
    it.map_or(Part::Absent, part)
}

fn more(no: Box<No>, code: &'static str, fields: Fields) -> Box<No> {
    no.with("@more", Part::Form(code, fields))
}

pub fn too_many_parts(tc: &Tc) -> Box<No> {
    no(Class::BoundMet, TOO_MANY_PARTS, tc.at)
        .with("parts", number(PARTS as usize))
        .with("steps", Part::Number(tc.more(super::SHARE).into()))
}

pub fn ill_typed(tc: &Tc, cx: Cx, proof: Tm, ty: Val) -> Box<No> {
    let code = "omega-built-what-the-kernel-refuses";
    no(Class::KernelRefusedWhatWasBuilt, code, tc.at).with("refusal", Part::Kernel(cx, proof, ty))
}

pub fn not_determined(
    tc: &mut Tc,
    (ty, what, at): (Val, &'static str, Place),
    open: antt_values::Opening,
) -> Box<No> {
    let (code, ty) = ("omega-goal-is-not-determined", tc.without_lets(tc.cx, ty));
    No::new(Kind::CannotInfer, Class::NotDeterminedYet, code, at)
        .with("refusal", Part::Open(Part::Tm(tc.cx, ty).into(), what))
        .about(open)
}

/// For a call that breaks off: the part in hand, unless the way to it is long.
pub fn doing(call: &mut Call) -> Part {
    let way = call.place.way.clone();
    let told = call.place.part.is_some() && way.len() <= PARTS as usize;
    let way = call.way(if told { &way } else { &[] });
    Part::Form("omega-solving", vec![("way", way)])
}

fn bound(stop: Stop, [splits, cases]: [&'static str; 2]) -> Part {
    let (form, most) = match stop {
        Stop::Atoms(n) => ("Atoms", n),
        Stop::Facts(n) => ("Facts", n),
        Stop::Splits(n) => (splits, n),
        Stop::Cases(n) => (cases, n),
        Stop::Steps(n) => ("Steps", n as usize),
    };
    Part::Form(form, vec![("most", number(most))])
}

impl Call<'_, '_, '_> {
    /// A value of a context that extends the call's by the variables bound on the way here.
    fn under_names(&self, cx: Cx, v: Val) -> Part {
        let bound = (cx.depth - self.cx.depth) as usize;
        Part::Under(
            cx,
            v,
            self.place.names[..bound.min(self.place.names.len())].into(),
        )
    }

    fn says(&self, cx: Cx, v: Val) -> Part {
        Part::Form("@says", vec![("", self.under_names(cx, v))])
    }

    /// The variable that `cx` has bound last, as prints call it.
    fn last_bound(&mut self, cx: Cx) -> Part {
        let bound = (cx.depth - self.cx.depth) as usize;
        Part::TmUnder(
            cx,
            self.tc.m.out().var(0),
            self.place.names[..bound.min(self.place.names.len())].into(),
        )
    }

    fn way(&mut self, way: &[Step]) -> Part {
        let step = |it: &Step| match *it {
            Step::Field(name) => Part::Form("Field", vec![("name", Part::label(name))]),
            Step::Under(cx) => Part::Form("Under", vec![("binder", self.last_bound(cx))]),
        };
        Part::List(way.iter().map(step).collect())
    }

    fn kind_of(&mut self, cx: Cx, head: Val) -> Option<Part> {
        let named = |form, name| Part::Form(form, vec![("name", name)]);
        Some(match self.tc.m.view(head) {
            View::Type(_) => Part::Word("Universe"),
            View::Pi(..) if self.tc.term_pi(head).is_some() => Part::Word("Function"),
            View::Pi(..) => Part::Word("FunctionOfADimension"),
            View::Ext(1, family, _) => {
                let one = !self.tc.m.terms.mentions(family, 0, 1);
                let ends_in = (self.tc.ends(head).filter(|_| one)).map(|it| self.says(cx, it.2));
                Part::Form("Path", vec![("ends_in", ends_in.unwrap_or(Part::Absent))])
            }
            View::Ext(..) => Part::Word("Extension"),
            View::RecTy(labels, all)
                if all.len() > 1 && labels == self.tc.m.out().positions(all.len()) =>
            {
                Part::Form("Product", vec![("of", number(all.len()))])
            }
            View::RecTy(_, all) => Part::Form("RecordType", vec![("fields", number(all.len()))]),
            View::Data(d, sort, ..) => {
                let which = vec![("of", Part::Ref(d.0)), ("at", number(sort as usize))];
                named("DataType", Part::Form("sort", which))
            }
            View::Record(r, ..) => named("Record", Part::Writable(r.0)),
            View::Sub(..) => Part::Word("CubicalSubtype"),
            _ => return None,
        })
    }

    /// What the part is by its head form; and the definition that it is stuck on.
    fn what_it_is(&mut self, cx: Cx, head: Val) -> (Part, Option<u32>) {
        if let Some(kind) = self.kind_of(cx, head) {
            let declared = fields::declared_record(self.tc.m, head);
            let form = match declared.and_then(|r| fields::private_field(self.tc, r)) {
                Some(f) => Part::Form(
                    "HasAPrivateField",
                    vec![("kind", kind), ("field", Part::label(f))],
                ),
                None => Part::Form("OfAKind", vec![("kind", kind)]),
            };
            return (form, None);
        }
        let (mut on, mut taken_apart) = (head, false);
        while self.tc.m.is_frame(on) {
            self.tc.m.deeper();
            taken_apart = matches!(self.tc.m.view(on), View::Elim(..));
            let below = self.tc.m.part(on, 0);
            on = self.tc.m.force(below);
        }
        match self.tc.m.view(on) {
            View::Var(l) if l < cx.depth => {
                let written = l >= self.tc.cx.depth || self.tc.written.contains(&l);
                let fields = vec![
                    ("variable", self.under_names(cx, on)),
                    ("splitting_helps", Part::Flag(taken_apart && written)),
                ];
                (Part::Form("StuckOnAVariable", fields), None)
            }
            View::Rigid(d, ..) if self.tc.m.is_operation(on) => {
                let fields = vec![("operation", Part::Writable(d.0))];
                (Part::Form("StuckOnANativeOperation", fields), None)
            }
            View::Rigid(d, ..) if self.tc.is_sealed(d) => {
                let fields = vec![
                    ("definition", Part::Writable(d.0)),
                    ("in_a_signature", Part::Flag(self.tc.stands.signature)),
                ];
                (Part::Form("StuckOnWhatDoesNotUnfold", fields), Some(d.0))
            }
            _ => (Part::Absent, None),
        }
    }

    pub fn not_read(&mut self, cx: Cx, ty: Val) -> Box<No> {
        let head = self.tc.m.force(ty);
        self.a_function_may_turn |= match self.tc.m.view(head) {
            View::Type(_) => false,
            View::Data(d, sort, ..) => !self.tc.m.data(d).sorts[sort as usize].indices.is_empty(),
            _ => true,
        };
        let mut it = no(Class::CallIllFormed, NOT_READ, self.tc.at);
        it.says_little = Some(4);
        if self.for_search {
            return it;
        }
        let (is, shut) = self.what_it_is(cx, head);
        let (way, stand_ins) = (self.place.way.clone(), self.place.stand_ins.clone());
        let whole = self.tc.m.force(self.goal);
        let whole = (!way.is_empty())
            .then(|| self.kind_of(self.cx, whole))
            .flatten();
        let stand_in = |(cx, way): &(Cx, Vec<Step>)| {
            Part::Row(vec![
                ("variable", self.last_bound(*cx)),
                ("way", self.way(way)),
            ])
        };
        let stand_ins = stand_ins.iter().map(stand_in).collect();
        let computed = Part::Form("@head", vec![("", self.under_names(cx, ty))]);
        if let Some(d) = shut {
            it.says_little = Some(2);
            it = it.with("@abstract", Part::Ref(d));
        }
        it.with("way", self.way(&way))
            .with("shown", self.says(cx, ty))
            .with("computes_to", computed)
            .with("is", is)
            .with("whole_is", whole.unwrap_or(Part::Absent))
            .with("stand_ins", Part::List(stand_ins))
    }

    pub fn did_not_enter(&mut self, no: Box<No>) -> Box<No> {
        match self
            .large
            .filter(|it| it.0.depth == self.cx.depth && !self.for_search)
        {
            Some((cx, field)) => more(
                no,
                "omega-did-not-enter",
                vec![("field", Part::Val(cx, field))],
            ),
            None => no,
        }
    }

    fn part(&mut self) -> [Part; 2] {
        let (place, way) = (self.place.mark().0, self.place.way.clone());
        let (cx, ty) = place.part.expect("a statement is proved for a part");
        let under = way.iter().any(|it| matches!(it, Step::Under(_)));
        let part = (!way.is_empty()).then(|| {
            Part::Row(vec![
                ("way", self.way(&way)),
                ("shown", self.says(cx, ty)),
                ("statement", number(place.statement[0])),
                ("statements", number(place.statement[1])),
                ("under_a_binder", Part::Flag(under)),
            ])
        });
        let turned = |it| self.says(cx, it);
        [part.unwrap_or(Part::Absent), maybe(place.turned, turned)]
    }

    fn reading(&mut self, cx: Cx, it: &Refusal) -> Part {
        let ([part, turned], seen) = (self.part(), &it.seen);
        let last = |stop| bound(stop, ["SplitsRead", "SplitsMade"]);
        let at_atoms = it
            .at_atoms
            .as_ref()
            .filter(|it| it.fitted || it.cut)
            .map(|its| {
                let wanted = its.wanted.iter().take(SHOWN[1]);
                let wanted = wanted.map(|&ty| Part::Clipped(self.says(cx, ty).into(), BYTES));
                let bounds = [("taken", TAKEN), ("grown", GROWN), ("tried", TRIED)];
                let bounds = |()| Part::Row(bounds.map(|it| (it.0, number(it.1))).into());
                Part::Row(vec![
                    ("facts", number(seen.instances)),
                    ("wanted", Part::List(wanted.collect())),
                    (
                        "more_wanted",
                        number(its.wanted.len().saturating_sub(SHOWN[1])),
                    ),
                    ("cut_at", maybe(its.cut.then_some(()), bounds)),
                    ("stopped_at", maybe(its.stopped, last)),
                ])
            });
        let missed = it.laid.missed.as_ref();
        let by_functions = (it.at_atoms.as_ref()).is_some_and(|it| it.by_functions);
        Part::Row(vec![
            ("part", part),
            ("turned", turned),
            ("hypotheses_read", number(seen.read)),
            ("from_fields", maybe(missed, |_| number(seen.from_fields))),
            ("splits", number(seen.splits)),
            ("apart", number(seen.apart)),
            ("untried", number(seen.untried)),
            ("unread", number(self.unread_in_reach(by_functions))),
            ("beyond", number(seen.beyond + it.sums_left_out)),
            ("fields", maybe(missed, |it| it.told(cx))),
            ("multiplying_stopped_at", maybe(it.multiplying, number)),
            (
                "a_product_was_left_past",
                maybe(
                    seen.a_product_was_left.then_some(MONOMIALS as usize),
                    number,
                ),
            ),
            ("splitting_stopped_at", maybe(it.splitting, last)),
            ("at_atoms", at_atoms.unwrap_or(Part::Absent)),
        ])
    }

    pub fn refusal(&mut self, cx: Cx, ty: Val, it: Refusal) -> Box<No> {
        self.enters(cx);
        let at = self.tc.at;
        let mut told = match &it.ended {
            Ended::Fails(values) => self.fails(cx, ty, values, &it),
            &Ended::Stopped(Stop::Steps(most)) => no(Class::BoundMet, "omega-solving-stopped", at)
                .with("most", Part::Number(most.into()))
                .with("read", self.reading(cx, &it)),
            &Ended::Stopped(stop) => {
                let [part, turned] = self.part();
                no(Class::BoundMet, "omega-reading-stopped", at)
                    .with("met", bound(stop, ["Splits", "Cases"]))
                    .with("part", part)
                    .with("turned", turned)
            }
        };
        if it.gave_up {
            let steps = Part::Number(self.tc.more(PAST).into());
            told = more(
                told,
                "omega-gave-up-past-its-bounds",
                vec![("steps", steps)],
            );
        }
        if self.for_search || !self.tc.advises() {
            return told;
        }
        self.advised(cx, told, &it)
    }

    fn fails(&mut self, cx: Cx, ty: Val, values: &[(Atom, Int)], it: &Refusal) -> Box<No> {
        let few = values.len() <= SHOWN[0];
        let told = values.iter().filter(|it| few || !it.1.is_zero());
        let told = told
            .filter_map(|it| Some((it.0, it.1.to_i128()?)))
            .take(SHOWN[0]);
        let (mut fails_at, mut quoted) = (Vec::new(), Vec::new());
        for (atom, value) in Vec::from_iter(told) {
            let atom = self.shown(atom);
            let atom = Part::Clipped(self.says(cx, atom).into(), BYTES);
            quoted.push(atom.clone());
            fails_at.push(Part::Row(vec![
                ("atom", atom),
                ("value", Part::Number(value)),
            ]));
        }
        let heard = !(self.for_search || self.tc.may_be_passed_over());
        let closed = heard && it.seen.atoms.is_empty();
        let closed = closed.then(|| self.closed(cx, ty)).flatten();
        let untied = heard
            .then(|| self.untied(cx, values, &it.seen.atoms))
            .flatten();
        // (the host looks in the goal for definitions that do not unfold)
        quoted.extend(closed.clone());
        let vain = vec![
            ("goal", Part::Val(self.cx, self.goal)),
            ("quoted", Part::List(quoted)),
        ];
        let no = no(
            Class::NothingFound,
            "omega-goal-does-not-follow",
            self.tc.at,
        );
        (if heard {
            more(no, "searched-in-vain", vain)
        } else {
            no
        })
        .with("fails_at", Part::List(fails_at))
        .with("atoms", number(values.len()))
        .with(
            "at_zero",
            number(values.iter().filter(|it| it.1.is_zero()).count()),
        )
        .with("closed", closed.unwrap_or(Part::Absent))
        .with("untied", untied.unwrap_or(Part::Absent))
        .with("read", self.reading(cx, it))
    }

    /// Work for words alone, whose steps are given back.
    fn for_words<T>(&mut self, work: impl FnOnce(&mut Tc) -> Option<T>) -> Option<T> {
        self.tc.for_a_note(A_LOOK, work).flatten()
    }

    fn closed(&mut self, cx: Cx, ty: Val) -> Option<Part> {
        let short = self.for_words(|tc| {
            let head = tc.m.force(ty);
            let it = tc.m.quote(cx, head);
            tc.m.terms.sizes(it, SHORT).1.map(|_| it)
        })?;
        let it = Part::TmUnder(cx, short, self.place.names.as_slice().into());
        Some(Part::Form("@written", vec![("", it)]))
    }

    /// An atom that names a variable which is an atom too.
    fn untied(&mut self, cx: Cx, values: &[(Atom, Int)], all: &[Atom]) -> Option<Part> {
        let level = |tc: &Tc, v| match tc.m.view(v) {
            View::Var(l) if l < cx.depth => Some((l, v)),
            _ => None,
        };
        let shown = Vec::from_iter(all.iter().map(|&it| self.shown(it)));
        let variables = Vec::from_iter(shown.into_iter().filter_map(|v| level(self.tc, v)));
        // (what is known of an operation ties it to its operands, but for these; of a division, if it is by a numeral)
        let loose = |it: Atom| match self.class(it).is {
            Is::Plain | Is::Op(K::Mul | K::Pow, ..) => Some((it, None)),
            Is::Op(K::Div | K::Mod, _, by) => Some((it, Some(by))),
            _ => None,
        };
        let atoms = values.iter().map(|it| it.0).chain(all.iter().copied());
        let atoms = Vec::from_iter(atoms.filter_map(loose));
        let atoms = Vec::from_iter(atoms.into_iter().map(|it| (self.shown(it.0), it.1)));
        let (atom, variable) = self.for_words(|tc| {
            atoms.into_iter().find_map(|(atom, by)| {
                let call = tc.fold(atom);
                let spine = tc.spine(call)?;
                // (a variable may be any function)
                let tied = match tc.m.view(spine.head) {
                    View::Call(..) | View::Rigid(..) => {
                        by.is_some_and(|it| Machine::is_literal(tc.m.force(it)))
                    }
                    _ => !(spine.frames.iter()).any(|it| matches!(it, Frame::Elim(_))),
                };
                (!tied).then_some(())?;
                let t = tc.m.quote(cx, atom);
                let named = |it: &&(u32, Val)| {
                    let x = cx.depth - 1 - it.0;
                    tc.m.terms.mentions(t, x, x + 1)
                };
                Some((atom, variables.iter().find(named)?.1))
            })
        })?;
        Some(Part::Row(vec![
            ("atom", Part::Clipped(self.says(cx, atom).into(), BYTES)),
            ("variable", self.under_names(cx, variable)),
        ]))
    }

    fn advised(&mut self, cx: Cx, mut no: Box<No>, it: &Refusal) -> Box<No> {
        self.tc.has_refused(&no);
        if let Ended::Fails(values) = &it.ended {
            let atoms = Vec::from_iter(values.iter().map(|it| self.shown(it.0)));
            let chooses = self.for_words(|tc| {
                atoms
                    .into_iter()
                    .find_map(|it| Some((it, chooses(tc, cx, it)?)))
            });
            if let Some((atom, on)) = chooses {
                let [atom, on] =
                    [atom, on].map(|v| Part::Clipped(self.under_names(cx, v).into(), 120));
                no = more(
                    no,
                    "omega-chooses-by-a-term",
                    vec![("atom", atom), ("on", on)],
                );
            }
        }
        if let Some(equation) = self.flag(&it.laid.items) {
            let equation = Part::Clipped(self.under_names(cx, equation).into(), 120);
            no = more(no, "omega-reads-no-flag", vec![("equation", equation)]);
        }
        let Some(at_atoms) = &it.at_atoms else {
            return no;
        };
        if let Some(entry) = at_atoms.no_levels.iter().find_map(|&it| self.entry_of(it)) {
            no = more(no, "omega-found-no-levels", vec![("entry", entry)]);
        }
        if at_atoms.no_instance {
            no = more(no, "looked-up-or-written", Vec::new());
        }
        no
    }

    /// The type of an equation such as `t ≡ true` that is not read.
    pub fn flag(&mut self, items: &[usize]) -> Option<Val> {
        let unread = items.iter().filter(|&&it| !self.has_been_read(it));
        let types = Vec::from_iter(unread.map(|&it| self.hand.items[it].given.ty));
        self.for_words(|tc| {
            types.into_iter().find(|&ty| {
                let ends = tc
                    .ends(ty)
                    .map(|it| [it.0, it.1].map(|end| tc.fold(end).tag() == Tag::Con0));
                ends.is_some_and(|[a, b]| a != b)
            })
        })
    }

    pub fn entry_not_read(&mut self, k: usize) -> Box<No> {
        let (f, missed) = (self.function(k), self.missed_in(k));
        let (cx, it) = (self.cx, &self.list[k]);
        let (at, entry) = (it.at, maybe(it.text, crate::rules::quoted));
        let (f, missed): (_, Missed) = (f.expect("an entry that has a type"), missed);
        let ty = self.tc.at_level_0(cx, (f.term, f.ty), &f.levels).1;
        let it = no(Class::EntryUnusable, "omega-entry-is-not-read", at)
            .with("entry", entry)
            .with("its_type", Part::says(cx, ty))
            .with("fields", missed.told(cx));
        match f.levels.is_empty() {
            true => it,
            false => more(it, "omega-write-the-levels", Vec::new()),
        }
    }
}

/// What the atom takes apart, if that is of a type whose constructors have no fields.
fn chooses(tc: &mut Tc, cx: Cx, atom: Val) -> Option<Val> {
    let mut head = tc.m.force(atom);
    while let View::App(f, _) = tc.m.view(head) {
        head = tc.m.force(f);
    }
    let View::Elim(_, on, ..) = tc.m.view(head) else {
        return None;
    };
    let ty = tc.type_in(cx, on)?;
    let ty = tc.m.force(ty);
    let plain = |d| {
        tc.m.data(d)
            .cons
            .iter()
            .all(|it| it.fields.is_empty() && it.dims == 0)
    };
    matches!(tc.m.view(ty), View::Data(d, ..) if plain(d)).then_some(on)
}
