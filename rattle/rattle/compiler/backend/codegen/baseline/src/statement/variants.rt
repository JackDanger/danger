// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A switch on an enum's variant, which can go by the tag instead.
//!
//! MIR assigns the variant to a local and switches on that. If no other statement reads the local, it
//! can be the function's key, which the frame doesn't hold. Then the variant's number isn't needed.

ghost { from Rattle.layout.specs.Errors use to_maybe };
ghost { from Rattle.x64_backend.specs.Statements.Cases use HasLabels };
ghost { from Rattle.x64_backend.specs.Frames.Currents use HasFields };
ghost { from Rattle.x64_backend.specs.Emits use Agrees, Emits };
ghost { from Rattle.x64_backend.specs.Statements.Inner use IsKeyed, variant_in };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan, is_kept, is_lent };
ghost { use Rattle.x64_refinement.specs.Internal.Statement.Keys as spec };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::codegen::Codegen;
use crate::frame::Repr;
use crate::function::copy_place;
use crate::place::tag::{has_gaps, tag_of_variant, variant_count};
use crate::place::{key_at, key_of};
use crate::refusal::Refusal;
use crate::statement::cases::Case;
use layout::{Layouts, ShapeId};
use mir::{
    Arm, Body, Entry, Function, Generics, List, Local, Operand, Place, Preorder, Rvalue, Statement,
    Ty, Walk,
};

/// The enum whose variant is read.
#[derive(Drop)]
pub enum Whole<'b> {
    Value(Operand),
    At(Place<'b>),
}

/// The switch that follows an assignment to the key, and the statements after it.
#[derive(Drop)]
pub struct Keyed<'b> {
    pub(crate) key: Local,
    pub(crate) whole: Whole<'b>,
    pub(crate) arms: List<'b, Arm<'b>>,
    pub(crate) otherwise: Body<'b>,
    pub(crate) rest: Body<'b>,
}

/// The first local that is assigned a variant and then switched on. A coroutine reads its own tag
/// through such a local.
pub fn key_for(function: &Function<'_>) -> Option<Local> {
    let Entry::Start = function.entry else {
        return None;
    };
    let (mut walk, mut assigned) = (Preorder::new(function.body.clone(), ()), None);
    while let Some((statement, ())) = walk.next() {
        walk.enter(&statement, ());
        assigned = match statement {
            Statement::Switch(Operand::Copy(local), ..) if assigned == Some(local) => {
                return assigned;
            }
            Statement::Assign(local, Rvalue::VariantOf(_) | Rvalue::VariantAt(_)) => Some(local),
            _ => None,
        };
    }
    None
}

/// Whether a key is worth having.
pub(crate) fn names_gaps(generics: &Generics<'_>, layouts: &Layouts<'_>) -> bool {
    let mut term = generics.parameter_count;
    for _ in 0..generics.terms.len() {
        if let Some(shape) = layouts.fields(Ty::Term(term))
            && has_gaps(shape)
        {
            return true;
        }
        term = term.saturating_add(1);
    }
    false
}

/// `None` unless the statement assigns a variant to the key and the next one switches on it.
#[inline(always)]
pub fn keyed<'b, F: Drop>(
    pass: &Codegen<'_>,
    statement: &Statement<'b>,
    walk: &Walk<'b, F>,
) -> Option<Keyed<'b>>
    ensures { IfSome result (IsKeyed pass.now statement.now walk.now.rest) }
{
    let key = pass.key?;
    let (local, whole) = match statement {
        Statement::Assign(local, Rvalue::VariantOf(value)) => (*local, Whole::Value(*value)),
        Statement::Assign(local, Rvalue::VariantAt(place)) => {
            (*local, Whole::At(copy_place(place)))
        }
        _ => return None,
    };
    let mut rest = walk.rest();
    let Statement::Switch(Operand::Copy(tested), arms, otherwise) = rest.next()? else {
        return None;
    };
    if local != key || tested != key || !is_elided(pass, key) {
        return None;
    }
    Some(Keyed {
        key,
        whole,
        arms,
        otherwise,
        rest,
    })
}

fn is_elided(pass: &Codegen<'_>, local: Local) -> bool
    ensures {
        IsTrue result
        → (plan : Plan) → Agrees plan pass.now
        → (is_kept plan local ≡ false) × (is_lent plan local ≡ false)
    }
{
    match (pass.key, pass.local_home(local)) {
        (Some(key), Ok(home)) => key == local && matches!(home.repr, Repr::Scalar(_)),
        _ => false,
    }
}

/// Leaves a variant in `rax`, or a tag of the shape that it gives.
pub fn load_variant_or_tag(
    pass: &mut Codegen<'_>,
    whole: Whole<'_>,
) -> Result<Option<ShapeId>, Refusal>
    ensures emits {
        IfOk result λ tags.
          Emits pass.old pass.new
            (λ plan. spec.KeyCode plan (variant_in whole) (to_maybe tags))
    }
    ensures fields { IfOk result λ tags. IfSome tags (HasFields pass.new.frame.layouts) }
{
    match whole {
        Whole::Value(operand) => Ok(key_of(pass, operand)?),
        Whole::At(place) => Ok(key_at(pass, place)?),
    }
}

pub fn cases_for(pass: &Codegen<'_>, tags: Option<ShapeId>, cases: Vec<Case>) -> Vec<Case>
    requires fields { IfSome tags (HasFields pass.now.frame.layouts) }
    requires made { HasLabels pass.now.asm cases }
    ensures value {
        (plan : Plan)
        → Agrees plan pass.now
        → result ≡ spec.cases_for plan (to_maybe tags) cases
    }
    ensures made { HasLabels pass.now.asm result }
{
    match tags {
        Some(shape) => by_tag(pass, shape, &cases),
        None => cases,
    }
}

fn by_tag(pass: &Codegen<'_>, shape: ShapeId, cases: &[Case]) -> Vec<Case>
    requires fields { HasFields pass.now.frame.layouts shape }
    requires made { HasLabels pass.now.asm cases.now }
    ensures value {
        (plan : Plan) → Agrees plan pass.now → result ≡ spec.by_tag plan shape cases.now
    }
    ensures made { HasLabels pass.now.asm result }
{
    let mut tagged = Vec::with_capacity(cases.len());
    for (key, label) in cases {
        if let Some(tag) = tag_for_key(pass, shape, *key) {
            tagged.push((tag as u128, *label));
        }
    }
    tagged
}

fn tag_for_key(pass: &Codegen<'_>, shape: ShapeId, key: u128) -> Option<u64>
    requires { HasFields pass.now.frame.layouts shape }
    ensures {
        (plan : Plan) → Agrees plan pass.now → to_maybe result ≡ spec.tag_for_key plan shape key
    }
{
    if key >= variant_count(pass, shape) as u128 {
        return None;
    }
    tag_of_variant(pass, shape, key as u32)
}
