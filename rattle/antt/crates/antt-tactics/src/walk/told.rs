// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A place in the form that refusals and notes show: a row of `way`, the steps from the goal down to the place, and `through`, the
//! definitions of the text that were opened on the way. `antt-elab` words it (`told/tactics/rewriting.rs`) by the names of these forms.

use super::visit::{Order, Seeker, Walk};
use crate::Tc;
use crate::no::Part;
use antt_values::{ConId, Cx, DefId, Kind, Name, Val, View};

/// One step of the way from the goal to a place. A word is told as it is, all else as a form with the fields `of` and `number`.
#[derive(Clone, Copy)]
pub(crate) enum Step {
    /// a part that needs no more than its name, such as `domain` or `under in_s`
    Word(&'static str),
    /// `face` or `tube`, of what, and its number from 1 among all clauses, those that are left out too
    Clause(&'static str, &'static str, u32),
    /// `type of field`, `field`, or `projection` for a field that η shows; and the label
    Field(&'static str, Name),
    /// its number from 1 among all frames or fields of the head, but for a path constructor's parameters
    Argument(Head, u32),
    /// the head with its first so many frames
    Applied(Head, u32),
    /// so many occurrences, in a value that was met before
    Again(u64),
}

#[derive(Clone, Copy)]
pub(crate) enum Head {
    Of(Val),
    Con(ConId),
}

/// Of a longer way the first so many steps are told. The `n`th place that is skipped has an `n`th of them, or is told as the goal.
const TOLD: usize = 4096;

fn place(way: Vec<Part>, through: Vec<Part>) -> Part {
    Part::Row(vec![
        ("way", Part::List(way)),
        ("through", Part::List(through)),
    ])
}

impl<S: Seeker> Walk<'_, S> {
    /// The place in hand, whose context is `cx`.
    pub fn told(&self, tc: &mut Tc, cx: Cx) -> Part {
        tc.m.holds_beside(self.trail.len().min(TOLD) * 4 * size_of::<Part>());
        let form = |form, of, number: u64| {
            Part::Form(
                form,
                vec![("of", of), ("number", Part::Number(number.into()))],
            )
        };
        let step = |it: &Step| match *it {
            Step::Word(word) => Part::Word(word),
            Step::Clause(it, of, n) => form(it, Part::Word(of), n.into()),
            Step::Field(it, label) => form(it, Part::Name(label), 0),
            Step::Argument(head, n) => form("argument", self.head(tc, cx, head), n.into()),
            Step::Applied(head, n) => form("applied", self.head(tc, cx, head), n.into()),
            Step::Again(n) => form("again", Part::Absent, n),
        };
        let way = self.trail.iter().take(TOLD).map(step).collect();
        let through = self.through.iter().flat_map(|it| &it.0[..it.1]);
        let through = through.take(TOLD).map(|d| Part::Ref(d.0)).collect();
        place(way, through)
    }

    /// The place in hand is not searched. A round tells none; of many that lie deep, the later ones are told as the goal.
    #[inline(never)]
    pub fn skips(&mut self, tc: &mut Tc, cx: Cx) {
        if S::ORDER == Order::Round {
            return;
        }
        let long = self.trail.len() + self.through.len();
        let here = match long.saturating_mul(self.skipped.len() + 1) <= TOLD {
            true => self.told(tc, cx),
            false => place(Vec::new(), Vec::new()),
        };
        self.skipped.push(here);
    }

    /// The first so many definitions that are open around the place in hand, each once.
    pub fn open_here(&self, most: usize) -> Part {
        let mut all = Vec::<DefId>::new();
        for &d in self.through.iter().flat_map(|it| &it.0[..it.1]) {
            if all.len() < most && !all.contains(&d) {
                all.push(d);
            }
        }
        Part::List(all.into_iter().map(|d| Part::Ref(d.0)).collect())
    }

    /// A variable by its name (`x` if it has none), a definition or record by reference, a blank as its value. Else a form: `local`;
    /// `con`, `sort` or `elim`, of the data type and at the number of the constructor or sort; `stuck` for the rest.
    fn head(&self, tc: &mut Tc, cx: Cx, head: Head) -> Part {
        let form = |form, of: u32, at: u32| {
            Part::Form(
                form,
                vec![("of", Part::Ref(of)), ("at", Part::Number(at.into()))],
            )
        };
        let con = |tc: &Tc, c| form("con", tc.m.con_ref(c).data.0, tc.m.con_ref(c).at);
        let v = match head {
            Head::Con(c) => return con(tc, c),
            Head::Of(v) => v,
        };
        let sort = |tc: &Tc| tc.m.part(v, 1).as_nat().unwrap_or(0) as u32;
        match (tc.m.view(v), tc.m.kind_of(v)) {
            (View::Var(l), _) => {
                let name = match l.checked_sub(self.start.depth) {
                    Some(k) => self.names.get(k as usize),
                    None => tc.names.get(l as usize),
                };
                name.filter(|&&it| it != Name(0))
                    .map_or(Part::Word("x"), |&it| Part::Name(it))
            }
            (View::Call(d, ..) | View::Rigid(d, ..), _) => match tc.local_name(d) {
                Some(name) => Part::Form("local", vec![("of", Part::Name(tc.m.name(name)))]),
                None => Part::Ref(d.0),
            },
            (View::Blank(..), _) => Part::Val(cx, v),
            (_, Some(Kind::Record | Kind::RecordPart)) => Part::Ref(tc.m.aux(v)),
            (_, Some(Kind::Data | Kind::DataPart)) => form("sort", tc.m.aux(v), sort(tc)),
            (_, Some(Kind::ElimPart)) => form("elim", tc.m.aux(v), sort(tc)),
            (_, Some(Kind::PathCon | Kind::PathConPart)) => con(tc, ConId(tc.m.aux(v))),
            _ => Part::Form("stuck", Vec::new()),
        }
    }
}
