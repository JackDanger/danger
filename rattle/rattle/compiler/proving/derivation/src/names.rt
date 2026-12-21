// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names each step after the source. `README.md` has the rule.

mod arms;
mod loops;
mod statements;
mod subjects;
mod taken;

ghost { from Rattle.body.specs.Ranges use CanStart, HasPlace, HasPoint, points_of, variables_of };
ghost { from Rattle.derivation.specs.Handles.Names use AreFlows, CanName, GivesAtMost, HasRoom };
ghost { from Rattle.derivation.specs.Handles.Reader use body_in };
ghost { from Rattle.derivation.specs.Handles.Sizes use IsOf };
ghost { from Rattle.derivation.specs.Handles.Steps use AreSteps, HasRule, HasStep };
ghost { from Rattle.derivation.specs.Handles.Tables use projection_needs };
ghost { from Rattle.derivation.specs.Handles.Walk use IsAbout };

use crate::Derivation;
use crate::path::{Paths, Projection};
use crate::set::Set;
use crate::source::{Reader, place_in};
use crate::step::{Rule, Step};
use arms::{Arm, Arms, loop_in};
use body::{BinaryOp, Operand, Place, Point, Rvalue, Statement, UnaryOp, Variable};
use subjects::Subjects;
use taken::Taken;
use types::{Access, ProofView};

#[derive(Drop)]
struct Namer {
    subjects: Subjects,
    arms: Arms,
    taken: Taken,
    loops: Vec<(Point, String)>,
    replaced: Set<Variable>,
}

pub(crate) fn name_steps(source: &Reader<'_>, derivation: &mut Derivation)
    requires starts { CanStart (body_in source.now) }
    requires paths { IsOf (body_in source.now) derivation.old.paths }
    requires routes { derivation.old.paths.routes ≡ derivation.old.paths.places }
    requires steps {
        AreSteps (points_of (body_in source.now)) derivation.old.paths derivation.old.steps
    }
    ensures { IsAbout (body_in source.now) derivation.new }
{
    let mut namer = Namer {
        subjects: Subjects::new(source),
        arms: Arms::new(source),
        taken: Taken::new(),
        loops: Vec::new(),
        replaced: Set::new(),
    };
    let steps = std::mem::take(&mut derivation.steps);
    let mut named = Vec::with_capacity(steps.len());
    for step in steps {
        named.push(namer.named(source, &derivation.paths, step));
    }
    derivation.steps = named;
}

impl Namer {
    fn named(&mut self, source: &Reader<'_>, paths: &Paths, mut step: Step) -> Step
        requires namer { CanName (body_in source.now) self.old }
        requires room { HasRoom self.old 2 }
        requires paths { IsOf (body_in source.now) paths.now }
        requires routes { paths.now.routes ≡ paths.now.places }
        requires step { HasStep (points_of (body_in source.now)) paths.now step }
        ensures namer { CanName (body_in source.now) self.new }
        ensures taken { GivesAtMost self.old self.new 2 }
        ensures step { HasStep (points_of (body_in source.now)) paths.now result }
    {
        if step.has_facts {
            step.name = self.name(source, paths, &step);
        }
        step
    }

    fn name(&mut self, source: &Reader<'_>, _paths: &Paths, step: &Step) -> Option<String>
        requires namer { CanName (body_in source.now) self.old }
        requires room { HasRoom self.old 2 }
        requires paths { IsOf (body_in source.now) _paths.now }
        requires point { HasPoint (body_in source.now) step.now.point }
        requires rule { HasRule (points_of (body_in source.now)) _paths.now step.now.rule }
        ensures namer { CanName (body_in source.now) self.new }
        ensures taken { GivesAtMost self.old self.new 2 }
    {
        let point = step.point;
        let wanted = match step.rule {
            Rule::Compute(_) if is_named(source, &self.subjects, point) => self
                .subjects
                .statement_name(source, point),
            Rule::Borrow { is_like_move, .. } => self.borrow_name(source, point, is_like_move)?,
            Rule::Call(..) | Rule::Replace | Rule::Prove | Rule::Await(..) => {
                self.subjects.statement_name(source, point)
            }
            Rule::ByHand(cause, _) => self.subjects.statement_name(source, cause.point),
            Rule::Branch(_) | Rule::Switch(_) => match self.arms.tested_loop(source, point) {
                Some(its_loop) => joined(&self.loop_name(source, its_loop), "test"),
                None => self.subjects.statement_name(source, point),
            },
            Rule::Block(_) => self.block_name(source, point),
            Rule::Cancel if matches!(*source.function().statement(point), Statement::Await(..)) => {
                joined("canceled", &self.subjects.statement_name(source, point))
            }
            Rule::Cancel => String::from("canceled"),
            Rule::ShowExists(whole, projection) => self.existence_name(source, whole, projection),
            Rule::RestoreInvariant(place) => joined(
                "invariant_of",
                self.subjects.of_place(source, place),
            ),

            Rule::Loop(..) => return Some(self.loop_name(source, point)),
            Rule::Arm(index) => return Some(self.arm_name(source, point, index)),
            // These are written once for each way out, so they always say which.
            Rule::Return | Rule::Drop(_) | Rule::Unreachable => {
                let within = match *source.function().statement(point) {
                    Statement::Drop(place, _) => macro_ending(source, point, place),
                    _ => source.macro_at(point),
                };
                let wanted = in_macro(within, self.subjects.statement_name(source, point));
                return Some(self.with_arm(source, point, &wanted));
            }
            Rule::Discard(variable) | Rule::Release(variable, _) => {
                return self.end_name(source, point, source.whole(variable));
            }
            Rule::DiscardPart(place) => return self.end_name(source, point, place),
            _ => return None,
        };
        Some(self.claim(source, point, wanted))
    }

    /// A `&mut` has a name, unless it only takes the place of a temporary one.
    fn borrow_name(
        &mut self,
        source: &Reader<'_>,
        point: Point,
        is_like_move: bool,
    ) -> Option<String>
        requires namer { CanName (body_in source.now) self.old }
        requires point { HasPoint (body_in source.now) point }
        ensures namer { CanName (body_in source.now) self.new }
        ensures taken { GivesAtMost self.old self.new 0 }
    {
        let Statement::Assign(variable, value) = *source.function().statement(point) else {
            return None;
        };
        let lender = source.function().places().root(place_in(value)?);
        if is_like_move && source.is_temporary(lender) {
            self.replaced.insert(lender);
            return None;
        }

        match source.access_of(source.whole(variable))? {
            Access::Unique | Access::Pinned => Some(self.subjects.statement_name(source, point)),
            _ => None,
        }
    }

    /// There is none if no `&mut` ends there.
    fn end_name(&mut self, source: &Reader<'_>, point: Point, place: Place) -> Option<String>
        requires namer { CanName (body_in source.now) self.old }
        requires room { HasRoom self.old 1 }
        requires point { HasPoint (body_in source.now) point }
        requires place { HasPlace (body_in source.now) place }
        ensures namer { CanName (body_in source.now) self.new }
        ensures taken { GivesAtMost self.old self.new 1 }
    {
        let places = source.function().places();
        if !source.may_borrow_uniquely(places.ty(place))
            || self.replaced.contains(places.root(place))
        {
            return None;
        }
        let wanted = in_macro(
            macro_ending(source, point, place),
            joined("end", self.subjects.of_place(source, place)),
        );
        Some(self.with_arm(source, point, &wanted))
    }

    fn loop_name(&mut self, source: &Reader<'_>, point: Point) -> String
        requires namer { CanName (body_in source.now) self.old }
        requires room { HasRoom self.old 1 }
        requires point { HasPoint (body_in source.now) point }
        ensures namer { CanName (body_in source.now) self.new }
        ensures taken { GivesAtMost self.old self.new 1 }
    {
        for (known, name) in self.loops.iter().rev() {
            if *known == point {
                return name.clone();
            }
        }
        let name = self.claim(source, point, self.subjects.statement_name(source, point));
        self.loops.push((point, name.clone()));
        name
    }

    fn block_name(&mut self, source: &Reader<'_>, point: Point) -> String
        requires namer { CanName (body_in source.now) self.old }
        requires room { HasRoom self.old 1 }
        requires point { HasPoint (body_in source.now) point }
        ensures namer { CanName (body_in source.now) self.new }
        ensures taken { GivesAtMost self.old self.new 1 }
    {
        match (loop_in(source, point), self.arms.first_test(source, point)) {
            (Some(its_loop), _) => joined("after", &self.loop_name(source, its_loop)),
            (_, Some(test)) => joined("not", &self.subjects.arm_name(source, Arm::Nth(test, 0))),
            _ => self.subjects.statement_name(source, point),
        }
    }

    /// A repeat adds what is matched.
    fn arm_name(&mut self, source: &Reader<'_>, switch: Point, index: usize) -> String
        requires namer { CanName (body_in source.now) self.old }
        requires room { HasRoom self.old 1 }
        requires switch { HasPoint (body_in source.now) switch }
        ensures namer { CanName (body_in source.now) self.new }
        ensures taken { GivesAtMost self.old self.new 1 }
    {
        let mut name = in_macro(
            source.macro_at(switch),
            self.subjects.arm_name(source, Arm::Nth(switch, index)),
        );
        if let Statement::Switch(place, ..) = *source.function().statement(switch)
            && source.site_name(switch) != "?"
            && self.taken.contains(&name)
        {
            name = joined(&name, self.subjects.of_place(source, place));
        }
        self.with_count(name)
    }

    fn existence_name(&self, source: &Reader<'_>, parent: Place, projection: Projection) -> String
        requires namer { CanName (body_in source.now) self.now }
        requires parent { HasPlace (body_in source.now) parent }
        requires projection { projection_needs projection ≤ variables_of (body_in source.now) }
    {
        let whole = self.subjects.of_place(source, parent);
        match projection {
            Projection::AtIndex(index) => joined(
                &joined("bounds", whole),
                self.subjects.of_operand(source, Operand::Copy(index)),
            ),
            _ => joined("variant_of", whole),
        }
    }

    // The first step to want a name keeps it. The others add their arm, and then a count. Every call of a
    // macro wants the same names, so an arm inside one is always added.

    fn claim(&mut self, source: &Reader<'_>, point: Point, plain: String) -> String
        requires namer { CanName (body_in source.now) self.old }
        requires room { HasRoom self.old 1 }
        requires point { HasPoint (body_in source.now) point }
        ensures namer { CanName (body_in source.now) self.new }
        ensures taken { GivesAtMost self.old self.new 1 }
    {
        let wanted = in_macro(source.macro_at(point), plain);
        if self.taken.contains(&wanted)
            || source.macro_at(point).is_some()
                && self
                    .arms
                    .around(source, point)
                    .macro_around(source)
                    .is_some()
        {
            self.with_arm(source, point, &wanted)
        } else {
            self.with_count(wanted)
        }
    }

    fn with_arm(&mut self, source: &Reader<'_>, point: Point, wanted: &str) -> String
        requires namer { CanName (body_in source.now) self.old }
        requires room { HasRoom self.old 1 }
        requires point { HasPoint (body_in source.now) point }
        ensures namer { CanName (body_in source.now) self.new }
        ensures taken { GivesAtMost self.old self.new 1 }
    {
        let arm = self.arms.around(source, point);
        let suffix = match (source.macro_at(point), arm.macro_around(source)) {
            (None, Some(called)) if matches!(arm, Arm::Nth(_, 0)) => joined("then", called),
            (None, Some(called)) => joined("else", called),
            _ => self.subjects.arm_name(source, arm),
        };
        self.with_count(joined(wanted, &suffix))
    }

    fn with_count(&mut self, mut name: String) -> String
        requires { HasRoom self.old 1 }
        ensures tables { (self.new.subjects ≡ self.old.subjects) × (self.new.arms ≡ self.old.arms) }
        ensures taken { GivesAtMost self.old self.new 1 }
    {
        let count = self.taken.take(&name);

        // No other word is a number, so a name with a count is new.
        if count > 1 || is_reserved(&name) {
            name.push('-');
            push_number(&mut name, count);
        }
        name
    }
}

/// The goal is that an operator is defined, that an invariant holds, or that stored code meets the
/// contract in its type.
/// A computed value has a name if it has a goal, or is a tag or an address.
fn is_named(source: &Reader<'_>, subjects: &Subjects, point: Point) -> bool
    requires fits { AreFlows (body_in source.now) subjects.now.flows }
    requires point { HasPoint (body_in source.now) point }
{
    let Statement::Assign(variable, value) = *source.function().statement(point) else {
        return false;
    };
    if subjects.converts_tag(source, value) {
        return false;
    }
    match value {
        Rvalue::Unary(op, _) => op == UnaryOp::Neg,
        Rvalue::Binary(op, ..) => {
            matches!(
                op,
                BinaryOp::Add
                    | BinaryOp::Sub
                    | BinaryOp::Mul
                    | BinaryOp::Div
                    | BinaryOp::Rem
                    | BinaryOp::Shl
                    | BinaryOp::Shr
            )
        }
        Rvalue::Construct(..) => source.meaning_of(source.whole(variable)) == ProofView::Modeled,
        Rvalue::Cast(_) | Rvalue::ToTable(..) | Rvalue::ToPointer(_) => true,
        Rvalue::VariantOf(_) | Rvalue::Address(_) => true,
        _ => false,
    }
}

/// A goal's record has fields of its own, and its name may end like a variable's, such as `smaller`.
fn is_reserved(name: &str) -> bool {
    for suffix in [
        "-requires",
        "-allowed",
        "-smaller",
        "-init",
        "-preserved",
        "-by_hand",
    ]
    .as_slice()
    {
        if name.ends_with(*suffix) {
            return true;
        }
    }
    name == "args" || name == "requires"
}

/// A macro's variable may end long after the call.
fn macro_ending<'a>(source: &Reader<'a>, point: Point, place: Place) -> Option<&'a str>
    requires point { HasPoint (body_in source.now) point }
    requires place { HasPlace (body_in source.now) place }
{
    let variable = source.function().places().root(place);
    source.macro_of(variable).or(source.macro_at(point))
}

/// Puts the macro in front, unless the name has it already, as `after-repeat!loop` does.
fn in_macro(called: Option<&str>, name: String) -> String {
    match called {
        Some(it) if !name.contains(format!("{it}!").as_str()) => format!("{it}!{name}"),
        _ => name,
    }
}

/// With a dash, unless one is empty.
fn joined(first: &str, second: &str) -> String {
    let mut name = String::with_capacity(32);
    name.push_str(first);
    push_word(&mut name, second);
    name
}

fn push_word(name: &mut String, word: &str) {
    if !name.is_empty() && !word.is_empty() {
        name.push('-');
    }
    name.push_str(word);
}

fn push_number(name: &mut String, number: u64) {
    name.push_str(&number.to_string());
}
