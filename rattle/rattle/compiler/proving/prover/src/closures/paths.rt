// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads the body of a closure that is a function's path.

ghost { from Rattle.body.specs.Ranges use HasCallee };
ghost { from Rattle.body.specs.Reading use read };

use crate::closures::inferring::BodyLevels;
use crate::generated::SolvedItem;
use crate::headers::listed;
use crate::{Error, error};
use base::ItemId;
use body::{Callee, CalleeId, Point, Ranged, Rvalue, Statement};
use levels::Solution;
use statements::{Closure, PathBody, PathCall, Stated, Summaries};
use types::{ItemRef, KindRef};

/// Tells `statements` what the closure's body does, if nobody wrote it.
#[never_panics]
pub(super) fn note(
    closure: Closure<'_>,
    solved: &SolvedItem<'_>,
    levels: &BodyLevels,
    file: u32,
    summaries: &mut Summaries,
    stated: &mut Stated,
) -> Result<(), Vec<Error>> {
    let (None, None, Some(id)) = (closure.syntax, closure.function, closure.ty.get().body()) else {
        return Ok(());
    };
    let position = solved.item.bodies().iter().position(|it| it.0 == id);
    let Some(body) = solved.ranged.get(position.unwrap_or(usize::MAX)) else {
        return Err(error::ill_formed());
    };

    let method = listed(closure.ty.item().items(), id)?;
    if let Some(found) = read_body(method, *body, levels.of(id))? {
        statements::note_path(closure, method, found, file, summaries, stated);
    }
    Ok(())
}

/// There is none for a constructor, a built-in operation, a `dyn`'s method, a call that borrows its argument,
/// or `mem::discriminant`, which becomes a call with the variant.
#[never_panics]
fn read_body(
    method: ItemRef<'_>,
    body: Ranged<'_>,
    solution: &Solution,
) -> Result<Option<PathBody>, Vec<Error>> {
    if reads_a_variant(body) {
        return Ok(None);
    }
    for index in 0..body.on_cancel().end().index() {
        match body.statement(Point::from_index(index)) {
            Statement::Call(_, id, _) => {
                if body.callees().len() != 1
                    || matches!(
                        body.callee(*id),
                        Callee::DynMethod { .. } | Callee::Indirect(_)
                    )
                {
                    return Ok(None);
                }
                return match read_call(method, body, solution, *id) {
                    Some(call) => Ok(Some(PathBody::Calls(call))),
                    None => Err(error::ill_formed()),
                };
            }
            Statement::Unreachable => return Ok(Some(PathBody::Unreachable)),
            Statement::Return(_) | Statement::Assign(_, Rvalue::Borrow(..)) => return Ok(None),
            _ => {}
        }
    }
    Ok(None)
}

#[never_panics]
fn reads_a_variant(body: Ranged<'_>) -> bool {
    let with_variant = ItemId::root("core").child("patterns").child("discriminant_with");
    for index in 0..body.on_cancel().end().index() {
        if let Statement::Call(_, id, _) = body.statement(Point::from_index(index))
            && matches!(body.callee(*id), Callee::Function(it, _) if it == with_variant)
        {
            return true;
        }
    }
    false
}

#[never_panics]
fn read_call(
    method: ItemRef<'_>,
    body: Ranged<'_>,
    solution: &Solution,
    id: CalleeId,
) -> Option<PathCall>
    requires { HasCallee (read body) id }
{
    let (callee, given, member) = match body.callee(id) {
        Callee::Function(function, given) => (function, given, None),
        Callee::Method {
            witness,
            trait_id,
            index,
            arguments,
        } => {
            let KindRef::Trait(of) = method.items().find(trait_id)?.kind() else {
                return None;
            };
            let declared = *of.methods().get(index as usize)?;
            (declared.id(), arguments, Some((witness, index)))
        }
        _ => return None,
    };

    let mut types = Vec::new();
    for ty in body.terms(given) {
        types.push((*ty, solution.term_of_callee(id, types.len())));
    }
    if let Some((witness, _)) = member {
        types.push((witness, solution.witness_of_callee(id)));
    }

    let (header, mut arguments) = levels::with_types_of_body(
        method.get(),
        body.table(),
        solution,
        &types,
    )?;
    let mut witness = None;
    if let Some((_, index)) = member {
        witness = Some((arguments.pop()?, index));
    }
    Some(PathCall {
        header,
        callee,
        levels: solution.of_callee(id).to_vec(),
        witness,
        arguments,
    })
}
