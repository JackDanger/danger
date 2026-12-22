// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the locals that are worth splitting. Nothing rests on the choice.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Left use bodies_left };
ghost { from Rattle.mir.specs.Meaning use operand_of, rvalue_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use AreTyped };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use IsAllowed, IsScoped, NamesOnly, below
};
ghost { from Rattle.mir_optimizer.specs.Steps.Grouping use IsSound, Keeps };
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow, count_of };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleMirOptimizer.Promote.Reads use operands_of };
ghost { from std.List use map };

use super::heat::{Heat, ONCE};
use crate::draft::Draft;
use crate::table::Table;
use crate::terms::Terms;
use crate::walk::holds_bodies;
use mir::{Body, BodyList, List, Local, Operand, Rvalue, Statement, Ty};

/// `None` if there are none.
pub fn worth_splitting(body: Body<'_>, draft: &Draft<'_>) -> Option<Table<bool>>
    requires names { IsScoped (length draft.now.locals) (body_of body) }
    requires parameters { draft.now.parameter_count ≤ length draft.now.locals }
    requires typed { AreTyped (count_of draft.now.terms) draft.now.locals }
    ensures { IfSome result λ it. length it ≡ length draft.now.locals }
{
    let local_count = draft.locals.len();
    let mut groups = Groups {
        groups: Table::filled(local_count, ALONE),
        weight: ONCE.weight,
    };
    groups.receive_parameters(draft.parameter_count);
    groups.survey(body);

    let is_large = local_count > MAX_LOCALS_FOR_ENUMS;
    let is_crowded = groups.is_crowded(local_count);
    let (mut wanted, mut has_some) = (Table::with_room(local_count), false);
    for local in 0..local_count {
        let uses = groups.uses(local);
        let is_wanted = uses.suit(draft.locals.item(local), &draft.terms)
            && (uses.tested == 0 || !is_large || (uses.is_tested_in_loop() && !is_crowded));
        has_some |= is_wanted;
        wanted.push(is_wanted);
    }
    if has_some { Some(wanted) } else { None }
}

/// A field of a variant that isn't built stays unwritten, so it seems to be needed from the function's
/// start. In a function with more locals, so many long lives would cost more than splitting saves,
/// unless a loop tests the value.
const MAX_LOCALS_FOR_ENUMS: u32 = 8192;

/// With more such values, their lives fill the tables of the passes after.
const MAX_TESTED_IN_LOOPS: u32 = 4096;

/// Locals that are copied to each other form a group, which is split as one.
#[derive(Clone, Copy)]
struct Group {
    parent: Option<Local>,
    uses: Uses,
}

/// How many statements use the group's values in each way, weighed by how often they run.
#[derive(Clone, Copy)]
struct Uses {
    built: u32,
    /// They read a variant.
    tested: u32,
    /// They read a field.
    opened: u32,
    /// They give a whole value, which splitting takes apart.
    received: u32,
    /// They need a whole value, which splitting has to put together.
    sent: u32,
    /// The weight of the heaviest test, and of the heaviest statement that gives or needs it whole.
    hottest_test: u32,
    hottest_move: u32,
}

const UNUSED: Uses = Uses {
    built: 0,
    tested: 0,
    opened: 0,
    received: 0,
    sent: 0,
    hottest_test: 0,
    hottest_move: 0,
};

#[derive(Clone, Copy)]
enum Use {
    Built,
    Tested,
    Opened,
    Received,
    Sent,
}

impl Uses {
    fn of(kind: Use, weight: u32) -> Uses {
        let mut uses = UNUSED;
        match kind {
            Use::Built => uses.built = weight,
            Use::Tested => uses.tested = weight,
            Use::Opened => uses.opened = weight,
            Use::Received => uses.received = weight,
            Use::Sent => uses.sent = weight,
        }
        uses.hottest_test = uses.tested;
        uses.hottest_move = uses.received.max(uses.sent);
        uses
    }

    fn and(self, other: Uses) -> Uses {
        Uses {
            built: self.built.saturating_add(other.built),
            tested: self.tested.saturating_add(other.tested),
            opened: self.opened.saturating_add(other.opened),
            received: self.received.saturating_add(other.received),
            sent: self.sent.saturating_add(other.sent),
            hottest_test: self.hottest_test.max(other.hottest_test),
            hottest_move: self.hottest_move.max(other.hottest_move),
        }
    }

    fn is_tested_in_loop(self) -> bool {
        self.hottest_test > ONCE.weight
    }

    /// Whether it moves whole, and not only outside a loop that tests it.
    fn moves_where_tested(self) -> bool {
        let is_in_loop = self.is_tested_in_loop();
        self.hottest_move > 0 && !(is_in_loop && self.hottest_move <= self.hottest_test / COOLER)
    }

    /// A value that comes and goes whole is taken apart only to be put together again, and each
    /// move of an enum with several payloads takes a switch.
    fn suit(self, ty: Ty, terms: &Terms<'_>) -> bool
        requires { IsTypeBelow (count_of terms.now) ty }
    {
        if self.built == 0 || (self.tested == 0 && self.opened == 0) {
            return false;
        }
        let (moved, has_payloads) = (
            self.received.saturating_add(self.sent),
            has_payloads(ty, terms),
        );
        let most = if self.moves_where_tested() {
            MOST_FIELDS
        } else if moved > 0 || terms.has_compound_field(ty) {
            MOST_FIELDS_APART
        } else {
            u32::MAX
        };
        if has_payloads && field_count(ty, terms) > most {
            return false;
        }
        let apart = self.opened.max(self.tested).max(self.built);
        let passes_through = self.received > 0 && self.sent > 0;
        apart >= moved || !(passes_through || has_payloads)
    }
}

/// A statement that runs so many times less often than another lies outside its loop.
const COOLER: u32 = 4;

/// An enum with more fields than this makes long switches where it moves whole.
const MOST_FIELDS: u32 = 4;

/// With more than this, the parts of all variants crowd each join that the value passes, unless
/// they are numbers that are never put together.
const MOST_FIELDS_APART: u32 = 12;

/// Those of all variants.
fn field_count(ty: Ty, terms: &Terms<'_>) -> u32
    requires { IsTypeBelow (count_of terms.now) ty }
{
    let last = terms.variant_count(ty).unwrap_or(0).saturating_sub(1);
    match terms.fields(ty, last) {
        Some(span) => span.end,
        None => 0,
    }
}

/// Whether at least two variants have fields.
pub fn has_payloads(ty: Ty, terms: &Terms<'_>) -> bool
    requires { IsTypeBelow (count_of terms.now) ty }
{
    terms.payload_count(ty) >= 2
}

const ALONE: Group = Group {
    parent: None,
    uses: UNUSED,
};

#[derive(Drop)]
struct Groups {
    groups: Table<Group>,
    /// What the current statement counts for.
    weight: u32,
}

impl Groups {
    fn root(&mut self, local: Local) -> Local
        requires sound { IsSound self.old }
        requires own { local < length self.old.groups }
        ensures keeps { Keeps self.old self.new }
        ensures own { result < length self.old.groups }
    {
        let mut root = local;
        while let Some(parent) = self.groups.item(root).parent {
            // This halves the path for later searches.
            if let Some(above) = self.groups.item(parent).parent {
                self.attach(root, above);
            }
            root = parent;
        }
        if root != local {
            self.attach(local, root);
        }
        root
    }

    fn attach(&mut self, local: Local, root: Local)
        requires sound { IsSound self.old }
        requires own { (local < length self.old.groups) × (root < length self.old.groups) }
        ensures keeps { Keeps self.old self.new }
    {
        let group = self.groups.item(local);
        self.groups.put(
            local,
            Group {
                parent: Some(root),
                ..group
            },
        );
    }

    fn note(&mut self, local: Local, uses: Uses) -> Local
        requires sound { IsSound self.old }
        requires own { local < length self.old.groups }
        ensures keeps { Keeps self.old self.new }
        ensures own { result < length self.old.groups }
    {
        let root = self.root(local);
        let uses = self.groups.item(root).uses.and(uses);
        self.groups.put(root, Group { parent: None, uses });
        root
    }

    fn join(&mut self, target: Local, source: Local)
        requires sound { IsSound self.old }
        requires own { (target < length self.old.groups) × (source < length self.old.groups) }
        ensures keeps { Keeps self.old self.new }
    {
        let old = self.root(target);
        let root = self.root(source);
        if old != root {
            self.note(root, self.groups.item(old).uses);
            self.attach(old, root);
        }
    }

    fn uses(&mut self, local: Local) -> Uses
        requires sound { IsSound self.old }
        requires own { local < length self.old.groups }
        ensures keeps { Keeps self.old self.new }
    {
        let root = self.root(local);
        self.groups.item(root).uses
    }

    fn is_crowded(&mut self, local_count: u32) -> bool
        requires { IsSound self.old × (local_count ≤ length self.old.groups) }
        ensures { IsSound self.new × (length self.new.groups ≡ length self.old.groups) }
    {
        if local_count <= MAX_LOCALS_FOR_ENUMS {
            return false;
        }
        let mut count: u32 = 0;
        for local in 0..local_count {
            let uses = self.uses(local);
            count = count.saturating_add((uses.built > 0 && uses.is_tested_in_loop()) as u32);
        }
        count > MAX_TESTED_IN_LOOPS
    }

    fn survey(&mut self, body: Body<'_>)
        requires sound { IsSound self.old }
        requires names { IsScoped (length self.old.groups) (body_of body) }
        ensures keeps { Keeps self.old self.new }
    {
        let mut later = BodyList::new();
        later.push(body, ONCE);
        while let Some((next, heat)) = later.pop() {
            let own = heat.of(next.clone());
            self.body(next, own, &mut later);
        }
    }

    /// Stops after a statement that holds bodies, and leaves those and the rest for later.
    fn body<'b>(&mut self, mut body: Body<'b>, heat: Heat, later: &mut BodyList<'b, Heat>)
        requires sound { IsSound self.old }
        requires body { IsScoped (length self.old.groups) (body_of body) }
        requires later {
            All (λ it. IsScoped (length self.old.groups) it.0) (bodies_left later.old)
        }
        ensures keeps { Keeps self.old self.new }
        ensures later { All (λ it. IsScoped (length self.old.groups) it.0) (bodies_left later.new) }
    {
        self.weight = heat.weight;
        while let Some(statement) = &body.next() {
            self.statement(statement);
            if holds_bodies(statement) {
                later.push(body, heat);
                return later.enter(statement, heat.inside(statement));
            }
        }
    }

    fn statement(&mut self, statement: &Statement<'_>)
        requires sound { IsSound self.old }
        requires names { NamesOnly (below (length self.old.groups)) (statement_of statement.now) }
        ensures keeps { Keeps self.old self.new }
    {
        match statement {
            Statement::Assign(target, rvalue) => self.assign(*target, rvalue),
            Statement::Store(_, value) | Statement::Return(value) => self.send(*value),
            Statement::Call(target, _, arguments) => {
                self.send_all(arguments.clone());
                self.count(*target, Use::Received);
            }
            _ => {}
        }
    }

    fn count(&mut self, local: Local, kind: Use)
        requires sound { IsSound self.old }
        requires own { local < length self.old.groups }
        ensures keeps { Keeps self.old self.new }
    {
        self.note(local, Uses::of(kind, self.weight));
    }

    fn receive_parameters(&mut self, count: u32)
        requires sound { IsSound self.old }
        requires own { count ≤ length self.old.groups }
        ensures keeps { Keeps self.old self.new }
    {
        for parameter in 0..count {
            self.count(parameter, Use::Received);
        }
    }

    fn send(&mut self, operand: Operand)
        requires sound { IsSound self.old }
        requires own { IsAllowed (below (length self.old.groups)) (operand_of operand) }
        ensures keeps { Keeps self.old self.new }
    {
        if let Operand::Copy(local) = operand {
            self.count(local, Use::Sent);
        }
    }

    fn send_all(&mut self, mut operands: List<'_, Operand>)
        requires sound { IsSound self.old }
        requires own { All (IsAllowed (below (length self.old.groups))) (map operand_of operands) }
        ensures keeps { Keeps self.old self.new }
    {
        while let Some(operand) = operands.next() {
            self.send(operand);
        }
    }

    fn assign(&mut self, target: Local, rvalue: &Rvalue<'_>)
        requires sound { IsSound self.old }
        requires target { target < length self.old.groups }
        requires own {
            All (IsAllowed (below (length self.old.groups))) (operands_of (rvalue_of rvalue.now))
        }
        ensures keeps { Keeps self.old self.new }
    {
        match rvalue {
            Rvalue::Operand(Operand::Copy(source)) => self.join(target, *source),
            Rvalue::Construct(_, _, fields) => {
                self.count(target, Use::Built);
                self.send_all(fields.clone());
            }
            Rvalue::Extract(Operand::Copy(source), _, _) => {
                self.count(*source, Use::Opened);
                self.count(target, Use::Received);
            }
            Rvalue::VariantOf(Operand::Copy(source)) => self.count(*source, Use::Tested),
            Rvalue::Intrinsic(_, operands) => {
                self.send_all(operands.clone());
                self.count(target, Use::Received);
            }
            Rvalue::Load(_) => self.count(target, Use::Received),
            _ => {}
        }
    }
}
