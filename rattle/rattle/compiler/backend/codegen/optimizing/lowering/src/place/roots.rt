// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the storage that only loads and stores name, and a spare variable for each.

ghost { from Rattle.to_mid.specs.Internal.Existing use named_by_leaf };

use super::storage::can_hide;
use crate::function::names;
use crate::place::unread::{name, name_in, none, operand, steps};
use layout::Layouts;
use mir::{Entry, Function, Local, Operand, Preorder, Rvalue, Statement, Ty};

/// The spare variable of each pointer that has one. The walk tests what it needs of them.
pub(crate) fn find(
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    types: &[Ty],
) -> Vec<Option<Local>>
    requires { length types.now < 2 ^ 32 }
    ensures { length result ≤ length types.now }
{
    let count = types.len();
    if !matches!(
        (&function.entry, types.last()),
        (Entry::Start, Some(Ty::Term(_)))
    ) {
        return Vec::new();
    }
    let (mut named, mut storages) = (none(count), Vec::new());
    let mut walk = Preorder::new(function.body.clone(), ());
    loop {
        let Some(statement) = walk.next_untagged() else {
            return pair(layouts, types, &named, &storages);
        };
        if names::named_by_leaf(&statement) > named.len() as u64 {
            return Vec::new();
        }
        match &statement {
            Statement::Label(_) => return Vec::new(),
            Statement::WithStorage(pointer, ty, _) => storages.push((*pointer, *ty)),
            _ if moves_nothing(layouts, types, &statement) => name_in(&mut named, &statement),
            _ => note(&mut named, &statement),
        }
        walk.enter(&statement, ());
    }
}

/// The code for a spare in a shared home takes no value without bytes.
fn moves_nothing(layouts: &Layouts<'_>, types: &[Ty], statement: &Statement<'_>) -> bool {
    let ty = match statement {
        Statement::Assign(local, Rvalue::Load(_)) | Statement::Store(_, Operand::Copy(local)) =>
            types.get(*local as usize),
        Statement::Store(_, Operand::Constant(ty, _)) => Some(ty),
        _ => None,
    };
    match ty.and_then(|ty| layouts.shape(*ty)) {
        Some(shape) => layouts.layout(shape).size() == 0,
        None => false,
    }
}

fn note(named: &mut Vec<bool>, statement: &Statement<'_>)
    requires { named_by_leaf statement.now ≤ length named.old }
    ensures { length named.new ≡ length named.old }
{
    match statement {
        Statement::Assign(local, Rvalue::Load(place)) => {
            name(named, *local);
            steps(named, place.projections.clone());
        }
        Statement::Store(place, value) => {
            steps(named, place.projections.clone());
            operand(named, *value);
        }
        Statement::ReadConstant(local, ..) => name(named, *local),
        other => name_in(named, other),
    }
}

fn pair(
    layouts: &Layouts<'_>,
    types: &[Ty],
    named: &[bool],
    storages: &[(Local, Ty)],
) -> Vec<Option<Local>>
    requires { (length named.now ≡ length types.now) × (length types.now < 2 ^ 32) }
    ensures { length result ≡ length types.now }
{
    let mut spares = spares(types, named);
    let mut roots = vec![None; types.len()];
    let mut seen = none(types.len());
    for &(pointer, ty) in storages {
        let at = pointer as usize;
        if at < types.len() && !named[at] {
            let is_first = !seen[at] && can_hide(layouts, ty);
            roots[at] = if is_first {
                take(&mut spares, types, ty)
            } else {
                None
            };
            seen[at] = true;
        }
    }
    roots
}

/// The last variables, if nothing names them.
fn spares(types: &[Ty], named: &[bool]) -> Vec<Local>
    requires { (length named.now ≡ length types.now) × (length types.now < 2 ^ 32) }
{
    let mut spares = Vec::new();
    let mut next = Local::try_from(types.len()).unwrap();
    while next > 0 {
        next -= 1;
        if named[next as usize] || !matches!(types[next as usize], Ty::Term(_)) {
            return spares;
        }
        spares.push(next);
    }
    spares
}

fn take(spares: &mut Vec<Local>, types: &[Ty], ty: Ty) -> Option<Local> {
    for index in 0..spares.len() {
        let spare = spares[index];
        if types.get(spare as usize) == Some(&ty) {
            spares.swap_remove(index);
            return Some(spare);
        }
    }
    None
}
