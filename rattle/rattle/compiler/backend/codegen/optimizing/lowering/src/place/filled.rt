// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the storage whose first statement fills it from a local.

ghost { from Rattle.layout.specs.Internal.Functions use answers_of };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use super::unread::none;
use layout::Layouts;
use mir::{Body, Function, Local, Operand, Preorder, Statement, Ty};

/// The size of each such storage, by its pointer. Only the plan goes by this.
pub(crate) fn sizes(function: &Function<'_>, layouts: &Layouts<'_>, count: usize) -> Vec<u64> {
    let (mut sizes, mut seen) = (vec![0; count], none(count));
    let mut walk = Preorder::new(function.body.clone(), ());
    while let Some((statement, ())) = walk.next() {
        if let Statement::WithStorage(pointer, ty, body) = &statement
            && (*pointer as usize) < count
        {
            let at = *pointer as usize;
            let is_filled = !seen[at] && filler(body.clone(), *pointer, *ty).is_some();
            sizes[at] = if is_filled {
                large_size(layouts, *ty)
            } else {
                0
            };
            seen[at] = true;
        }
        walk.enter(&statement, ());
    }
    sizes
}

/// The local that the first statement stores to all of the storage.
pub(crate) fn filler(mut body: Body<'_>, pointer: Local, ty: Ty) -> Option<Local>
    ensures {
        IfSome result λ source.
          (rest : Mir.Body) × (body_of body
            ≡ Mir.◌⨾◌ (Mir.store (Mir.deref (Mir.copy pointer) (ty_of ty)) (Mir.copy source)) rest)
    }
{
    let Statement::Store(place, Operand::Copy(source)) = body.next()? else {
        return None;
    };
    let is_root = matches!(place.pointer, Operand::Copy(root) if root == pointer);
    if is_root && place.projections.len() == 0 && is_same_type(place.ty, ty) {
        Some(source)
    } else {
        None
    }
}

/// A large type is a term.
fn is_same_type(first: Ty, second: Ty) -> bool
    ensures { IsTrue result → first ≡ second }
{
    matches!((first, second), (Ty::Term(own), Ty::Term(other)) if own == other)
}

/// The size of a large type that any spot's alignment suits.
pub(crate) fn large_size(layouts: &Layouts<'_>, ty: Ty) -> u64
    ensures {
        0 < result
        → (shape : _) × ((answers_of layouts.now).shape ty ≡ Some shape)
          × (((answers_of layouts.now).layout shape).size ≡ result)
          × (((answers_of layouts.now).layout shape).align ≤ 8)
    }
{
    let Some(shape) = layouts.shape(ty) else {
        return 0;
    };
    let layout = layouts.layout(shape);
    if layout.size() > 16 && layout.align() <= 8 {
        layout.size()
    } else {
        0
    }
}
