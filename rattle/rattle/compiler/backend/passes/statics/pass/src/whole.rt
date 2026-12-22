// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals whose values go to memory or to a call in one piece, where a copy is cheaper than the
//! fields are. Any answer is correct.

use codegen::Unit;
use mir::{Body, FunctionRef, List, Operand, Place, Preorder, Projection, Rvalue, Statement};
use std::collections::{HashMap, HashSet};

/// How far a value is followed into others that are built from it.
const MAX_ROUNDS: u32 = 4;

#[derive(Drop)]
struct Search {
    whole: HashSet<u64>,
    /// The storage that a pointer points into.
    owners: HashMap<u64, u64>,
    /// The storages that are written at an index.
    changed: HashSet<u64>,
    /// A value, and the storage or the local that takes it.
    stored: Vec<(u64, u64)>,
    parts: Vec<(u64, u64)>,
}

fn has_index(place: &Place<'_>) -> bool {
    for step in place.projections.clone() {
        if matches!(step, Projection::Element(_) | Projection::Further(_)) {
            return true;
        }
    }
    false
}

impl Search {
    fn owner(&self, pointer: Operand) -> Option<u64> {
        let Operand::Copy(local) = pointer else {
            return None;
        };
        Some(*self.owners.get(&(local as u64))?)
    }

    fn hands_on(&mut self, operand: Operand) {
        if let Operand::Copy(local) = operand {
            self.whole.insert(local as u64);
        }
    }

    fn hands_all_on(&mut self, operands: List<'_, Operand>) {
        for operand in operands {
            self.hands_on(operand);
        }
    }

    fn takes(&mut self, target: u64, part: Operand) {
        if let Operand::Copy(local) = part {
            self.parts.push((local as u64, target));
        }
    }

    fn points(&mut self, target: u64, pointer: Operand) {
        if let Some(owner) = self.owner(pointer) {
            self.owners.insert(target, owner);
        }
    }

    fn assign(&mut self, target: u64, rvalue: &Rvalue<'_>) {
        match rvalue {
            Rvalue::Operand(from) => {
                self.points(target, *from);
                self.takes(target, *from);
            }
            Rvalue::AddressOf(place) => self.points(target, place.pointer),
            Rvalue::Construct(_, _, fields) => {
                for field in fields.clone() {
                    self.takes(target, field);
                }
            }
            _ => {}
        }
    }

    fn store(&mut self, place: &Place<'_>, value: Operand) {
        let Some(owner) = self.owner(place.pointer) else {
            return self.hands_on(value);
        };
        if has_index(place) {
            self.changed.insert(owner);
        }
        if let Operand::Copy(local) = value {
            self.stored.push((local as u64, owner));
        }
    }

    fn spread(&mut self) {
        for pair in &self.stored {
            if self.changed.contains(&pair.1) {
                self.whole.insert(pair.0);
            }
        }
        for _round in 0..MAX_ROUNDS {
            for pair in &self.parts {
                if self.whole.contains(&pair.1) {
                    self.whole.insert(pair.0);
                }
            }
        }
    }
}

/// What the rest of the program does, by the functions' ids.
#[derive(Drop)]
pub(crate) struct Uses {
    /// A call of these will give way to its body.
    inlined: HashSet<u64>,
    /// Some caller keeps the result of these whole.
    kept: HashSet<u64>,
}

fn callee(function: &FunctionRef<'_>) -> Option<u64> {
    match function {
        FunctionRef::Function(id, _) => Some(id.to_bits()),
        _ => None,
    }
}

fn is_among(function: &FunctionRef<'_>, ids: &HashSet<u64>) -> bool {
    match callee(function) {
        Some(id) => ids.contains(&id),
        None => false,
    }
}

/// The calls with no argument, as the use of a constant is: the result's local, and the callee.
fn bare_calls(body: Body<'_>) -> Vec<(u64, u64)> {
    let mut found = Vec::new();
    let mut walk = Preorder::new(body, ());
    while let Some(statement) = &walk.next_untagged() {
        if let Statement::Call(target, function, operands) = statement
            && operands.len() == 0
            && let Some(id) = callee(function)
        {
            found.push((*target as u64, id));
        }
        walk.enter(statement, ());
    }
    found
}

impl Uses {
    /// Where nothing more is inlined, a result goes to the caller whole.
    pub(crate) fn at_last() -> Uses {
        Uses {
            inlined: HashSet::new(),
            kept: HashSet::new(),
        }
    }

    pub(crate) fn of(units: &[Unit], inlined: HashSet<u64>) -> Uses {
        let mut uses = Uses {
            inlined,
            kept: HashSet::new(),
        };
        for unit in units {
            for named in unit.functions() {
                uses.note(named.item().get().body);
            }
        }
        uses
    }

    fn note(&mut self, body: Body<'_>) {
        let calls = bare_calls(body.clone());
        if calls.is_empty() {
            return;
        }
        let whole = handed_on(body, &self.inlined, true);
        for call in &calls {
            if whole.contains(&call.0) {
                self.kept.insert(call.1);
            }
        }
    }

    pub(crate) fn kept_whole(&self, id: u64, body: Body<'_>) -> HashSet<u64> {
        let is_kept = self.inlined.is_empty() || self.kept.contains(&id);
        handed_on(body, &self.inlined, is_kept)
    }
}

fn handed_on(body: Body<'_>, inlined: &HashSet<u64>, with_result: bool) -> HashSet<u64> {
    let mut search = Search {
        whole: HashSet::new(),
        owners: HashMap::new(),
        changed: HashSet::new(),
        stored: Vec::new(),
        parts: Vec::new(),
    };
    let mut walk = Preorder::new(body, ());
    while let Some(statement) = &walk.next_untagged() {
        match statement {
            Statement::WithStorage(pointer, ..) => {
                search.owners.insert(*pointer as u64, *pointer as u64);
            }
            Statement::Assign(target, rvalue) => search.assign(*target as u64, rvalue),
            Statement::Store(place, value) => search.store(place, *value),
            Statement::Call(_, function, _) if is_among(function, inlined) => {}
            Statement::Call(_, _, operands) | Statement::Bulk(_, _, operands) => {
                search.hands_all_on(operands.clone());
            }
            Statement::Return(value) if with_result => search.hands_on(*value),
            _ => {}
        }
        walk.enter(statement, ());
    }
    search.spread();
    std::mem::replace(&mut search.whole, HashSet::new())
}
