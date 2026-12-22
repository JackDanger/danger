// Modified by Anthropic, 2026-12-14

//! A type's parameters that nothing decides.

ghost { from Rattle.types.specs.Table use Has };

use super::fields_of;
use types::{Head, Item, Lifetime, Parameter, Table, Ty, Variance};
use walk::Preorder;

/// A parameter that no field uses is still decided by `T: Trait<Name = U>`, once `T` is.
pub(crate) fn has_unused(item: &Item, variances: &[Option<Variance>]) -> bool {
    let mut unused = Vec::new();
    for slot in 0..variances.len() {
        if variances[slot].is_none() {
            unused.push(slot);
        }
    }

    while !unused.is_empty() {
        let count = unused.len();
        remove_decided(item, &mut unused);
        if unused.len() == count {
            return true;
        }
    }
    false
}

/// Such a parameter ends up invariant, so the type's holders have to count it that way from the start.
pub(super) fn is_in_no_field(item: &Item, slot: usize) -> bool {
    let (table, first_type) = (item.own_table(), item.generics().lifetimes().len());
    let (fields, mut used) = (fields_of(item), Vec::new());
    for &field in fields.as_slice() {
        push_slots(table, field, first_type, true, &mut used);
    }
    !used.contains(&slot)
}

fn remove_decided(item: &Item, unused: &mut Vec<usize>) {
    let (table, first_type) = (item.own_table(), item.generics().lifetimes().len());
    for parameter in item.generics().parameters() {
        if let Parameter::Witness(bound) = parameter {
            remove_decided_by(table, *bound, first_type, unused);
        }
    }
}

fn remove_decided_by(table: &Table, bound: Ty, first_type: usize, unused: &mut Vec<usize>)
    requires { Has table.now bound }
{
    let (mut inputs, mut outputs) = (Vec::new(), Vec::new());
    push_lifetimes(table.lifetimes_at(bound), &mut inputs);
    for &part in table.children_at(bound) {
        if matches!(table.head_at(part), Head::Binding(_)) {
            push_slots(table, part, first_type, false, &mut outputs);
        } else {
            push_slots(table, part, first_type, true, &mut inputs);
        }
    }

    for slot in &inputs {
        if unused.contains(slot) {
            return;
        }
    }
    unused.retain(|slot| !outputs.contains(slot));
}

fn push_slots(table: &Table, ty: Ty, first_type: usize, enters_parts: bool, slots: &mut Vec<usize>)
    requires { Has table.now ty }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        let head = table.head_at(part);
        if let Head::Parameter(index) = head {
            slots.push(first_type.saturating_add(index as usize));
        }
        if enters_parts || !matches!(head, Head::Part(_)) {
            push_lifetimes(table.lifetimes_at(part), slots);
            walk.enter(table.children_at(part));
        }
    }
}

fn push_lifetimes(lifetimes: &[Lifetime], slots: &mut Vec<usize>) {
    for &lifetime in lifetimes {
        if let Lifetime::Declared(index) = lifetime {
            slots.push(index as usize);
        }
    }
}
