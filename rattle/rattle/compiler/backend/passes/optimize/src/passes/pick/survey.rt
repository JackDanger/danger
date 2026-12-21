// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the storage that only a load at an index keeps in memory, where the storage holds the index
//! too and only counts it up or down, as an iterator over an array does. An index that follows data
//! is better left alone.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use HasItsLocals, IsScoped };

use crate::passes::common::is_same_type;
use crate::reads::add_reads;
use crate::table::Table;
use crate::uses::target_of;
use mir::{
    BinaryOp, Body, Function, List, Local, Operand, Place, Preorder, Projection, Rvalue, Statement,
    Ty,
};
use std::collections::{HashMap, HashSet};

pub fn wanted(body: Body<'_>) -> HashSet<Local> {
    let mut survey = Survey {
        types: HashMap::new(),
        loaded_from: HashMap::new(),
        counted: HashMap::new(),
        moved: HashSet::new(),
        indexed: Vec::new(),
        kept: HashSet::new(),
        reads: Table::new(),
    };
    let mut walk = Preorder::new(body, 0u32);
    while let Some(statement) = &walk.next_untagged() {
        let loops = walk.tag();
        survey.note(statement, loops);
        let is_loop = matches!(statement, Statement::Loop(_));
        walk.enter(statement, loops.saturating_add(is_loop as u32));
    }
    let mut wanted = HashSet::new();
    let mut pointers = Vec::new();
    while let Some(field) = survey.indexed.pop() {
        if survey.moved.contains(&field) {
            survey.kept.insert(field.0);
        }
        pointers.push(field.0);
    }
    while let Some(pointer) = pointers.pop() {
        if !survey.kept.contains(&pointer) {
            wanted.insert(pointer);
        }
    }
    wanted
}

/// A later pass may still write out a loop with no more statements than this.
const MOST_IN_SHORT_LOOP: u32 = 48;

/// Whether a long loop switches by an index, as the pass writes it.
pub fn has_pick_left(function: &Function<'_>) -> bool
    requires { HasItsLocals function.now }
{
    let mut types = Vec::new();
    add_types(function.parameters.clone(), &mut types);
    add_types(function.variables.clone(), &mut types);
    let mut walk = Preorder::new(function.body.clone(), ());
    while let Some(statement) = &walk.next_untagged() {
        if let Statement::Loop(inner) = statement {
            if is_long_and_picks(inner.clone(), types.as_slice()) {
                return true;
            }
        }
        walk.enter(statement, ());
    }
    false
}

fn add_types(mut more: List<'_, Ty>, types: &mut Vec<Ty>)
    ensures { length types.new ≡ length types.old + length more }
{
    'more: while let Some(ty) = more.next() {
        types.push(ty);
    }
}

fn is_long_and_picks(body: Body<'_>, types: &[Ty]) -> bool
    requires { IsScoped (length types.now) (body_of body) }
{
    let (mut count, mut picks) = (0u32, false);
    let mut walk = Preorder::new(body, false);
    while let Some(statement) = &walk.next_untagged() {
        let is_deeper = walk.tag();
        count = count.saturating_add(1);
        if let Statement::Switch(Operand::Copy(test), ..) = statement {
            picks |= !is_deeper && matches!(types[*test as usize], Ty::Usize);
        }
        walk.enter(
            statement,
            is_deeper || matches!(statement, Statement::Loop(_)),
        );
    }
    picks && count > MOST_IN_SHORT_LOOP
}

/// The first step that isn't a field, if it is an index.
fn index_of(place: &Place<'_>) -> Option<Local> {
    let mut steps = place.projections.clone();
    while let Some(step) = steps.next() {
        match step {
            Projection::Field(..) => {}
            Projection::Element(Operand::Copy(index)) => return Some(index),
            _ => return None,
        }
    }
    None
}

/// How many steps aren't fields.
fn other_steps(place: &Place<'_>) -> u32 {
    let (mut steps, mut count) = (place.projections.clone(), 0u32);
    while let Some(step) = steps.next() {
        count = count.saturating_add(!matches!(step, Projection::Field(..)) as u32);
    }
    count
}

/// A pointer, and a number that stands for a place's steps.
type Field = (Local, u64);

fn field_of(pointer: Local, place: &Place<'_>) -> Field {
    let (mut steps, mut key) = (place.projections.clone(), 1u64);
    while let Some(Projection::Field(variant, index)) = steps.next() {
        let step = (variant as u64) << 32 | index as u64;
        key = key.wrapping_mul(1021).wrapping_add(step);
    }
    (pointer, key)
}

#[derive(Drop)]
struct Survey {
    /// With the number of loops around the storage.
    types: HashMap<Local, (Ty, u32)>,
    /// Where a local's last value was loaded from.
    loaded_from: HashMap<Local, Field>,
    /// Likewise, for a local that holds such a value plus or minus a number.
    counted: HashMap<Local, Field>,
    /// The fields that a loop gives any other value.
    moved: HashSet<Field>,
    /// The fields that hold indices.
    indexed: Vec<Field>,
    /// What stays in memory anyway.
    kept: HashSet<Local>,
    reads: Table<Local>,
}

impl Survey {
    fn note(&mut self, statement: &Statement<'_>, loops: u32) {
        match statement {
            Statement::WithStorage(pointer, ty, _) => {
                self.types.insert(*pointer, (*ty, loops));
            }
            Statement::Assign(target, Rvalue::Load(place)) => {
                self.access(place, true);
                if let Operand::Copy(pointer) = place.pointer {
                    self.loaded_from.insert(*target, field_of(pointer, place));
                }
            }
            Statement::Assign(_, Rvalue::VariantAt(place)) => self.access(place, false),
            Statement::Store(place, value) => {
                self.access(place, false);
                self.store(place, *value, loops);
                if let Operand::Copy(value) = value {
                    self.kept.insert(*value);
                }
            }
            _ => self.other(statement),
        }
    }

    fn other(&mut self, statement: &Statement<'_>) {
        if let Some(target) = target_of(statement) {
            let counted = self.counted_from(statement);
            self.loaded_from.remove(&target);
            self.counted.remove(&target);
            if let Some(field) = counted {
                self.counted.insert(target, field);
            }
        }
        add_reads(statement, &mut self.reads);
        while let Some(local) = self.reads.pop() {
            if self.types.contains_key(&local) {
                self.kept.insert(local);
            }
        }
    }

    fn counted_from(&self, statement: &Statement<'_>) -> Option<Field> {
        let Statement::Assign(_, Rvalue::Binary(op, _, Operand::Copy(from), by)) = statement else {
            return None;
        };
        let counts = matches!(op, BinaryOp::Add(_) | BinaryOp::Sub(_));
        if !counts || matches!(by, Operand::Copy(_)) {
            return None;
        }
        self.loaded_from.get(from).copied()
    }

    fn store(&mut self, place: &Place<'_>, value: Operand, loops: u32) {
        let Operand::Copy(pointer) = place.pointer else {
            return;
        };
        let Some((_, around)) = self.types.get(&pointer) else {
            return;
        };
        let field = field_of(pointer, place);
        let is_counted = match value {
            Operand::Copy(local) => self.counted.get(&local) == Some(&field),
            _ => false,
        };
        if !is_counted && loops > *around {
            self.moved.insert(field);
        }
    }

    fn access(&mut self, place: &Place<'_>, is_load: bool) {
        let Operand::Copy(pointer) = place.pointer else {
            return;
        };
        let Some((ty, _)) = self.types.get(&pointer) else {
            return;
        };
        let others = other_steps(place);
        let index = self.index_field(pointer, place);
        let is_picked = is_load && others == 1 && index.is_some();
        if !is_same_type(*ty, place.ty) || (others > 0 && !is_picked) {
            self.kept.insert(pointer);
        } else if let Some(field) = index {
            self.indexed.push(field);
        }
    }

    /// The field of this storage that the place's index came from.
    fn index_field(&self, pointer: Local, place: &Place<'_>) -> Option<Field> {
        let source = self.loaded_from.get(&index_of(place)?)?;
        if source.0 == pointer {
            Some(*source)
        } else {
            None
        }
    }
}
