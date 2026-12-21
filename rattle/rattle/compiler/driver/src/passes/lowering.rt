// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls of `lower` that need no computing.

ghost {
  from Rattle.driver.specs.Internal.Admitted use ArePromoted, IsAdmissionOf, IsHandleOn, IsOfCrate
};
ghost { use Rattle.driver.specs.Lowering as Plan };
ghost { from Rattle.driver.specs.Lowering use Does, Follows };
ghost { from Rattle.known.specs.Handles use items_of, local_of };
ghost { from Rattle.types.specs.Items use find };
ghost { from Rattle.types.specs.Views use world_of };
ghost { from Rattle.types.types use item-Initializer as Initializer };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use OnOk };
ghost { from std.List use map };

use super::ILL_FORMED;
use crate::error::Error;
use base::ItemId;
use elaborate::Elaborated;
use field_order::Orders;
use known::{Admission, Declared, InView, admit_item, view_of_crate};
use lower::{Context, Lowered};
use std::collections::HashSet;
use types::{Initializer, Item, ItemKind, Items, Owner, Tested, WideBits};

pub fn built_ins(tested: &mut Tested<'_>, out: &mut Lowered) -> Result<(), Error>
    ensures items { tested.new.items.now ≡ tested.old.items.now }
    ensures follows {
        OnOk result (Follows tested.old.items.now [ Plan.built_ins ] out.old out.new)
    }
{
    let mut marks = tested.marks();
    let Some(view) = view_of_crate(tested, &mut marks) else {
        return Err(ILL_FORMED);
    };
    let Some(library) = view.built_ins() else {
        return Err(ILL_FORMED);
    };
    of_lower(Context::built_ins(library, out))?;
    Ok(())
}

fn of_lower(outcome: Result<(), lower::Error>) -> Result<(), Error>
    ensures { OnOk result (outcome ≡ Ok tt) }
{
    match outcome {
        Ok(()) => Ok(()),
        Err(error) => Err(Error::Lower(error)),
    }
}

/// All that needs no computing.
pub(super) fn lower_code(
    tested: &mut Tested<'_>,
    scratch: &mut lower::Scratch,
    elaborated: &Elaborated,
    admitted: &Admission<'_>,
    promoted: &HashSet<ItemId>,
    has_static: bool,
    out: &mut Lowered,
) -> Result<(), Error>
    ensures items { tested.new.items.now ≡ tested.old.items.now }
    ensures follows {
        let items = tested.old.items.now in
        IsAdmissionOf items elaborated.now admitted.now
        × ArePromoted items elaborated.now.items promoted.now
        → (own : _)
        → has_static ≡ is_some own
        → OnOk result (Follows items (Plan.code items elaborated.now own) out.old out.new)
    }
{
    lower_local_items(admitted.view, elaborated.items(), scratch, out)?;
    lower_strings(elaborated.strings(), out);
    let is_alone = admitted.bodies.len() <= 1;
    for &(id, body) in &admitted.bodies {
        let place = Place {
            is_alone,
            is_promoted: promoted.contains(&id),
            has_static,
        };
        lower_body(tested, scratch, id, body, place, out)?;
    }
    Ok(())
}

fn lower_local_items(
    view: InView<'_>,
    local: &[Item],
    scratch: &mut lower::Scratch,
    out: &mut Lowered,
) -> Result<(), Error>
    ensures {
        let own = view.local.now in
        OnOk result (
          Follows view.items.now (map (λ it. Plan.item own it.path.id) local.now) out.old
            out.new)
    }
{
    for item in local {
        let Some(declared) = view.local_item(item.id()) else {
            return Err(ILL_FORMED);
        };
        of_lower(Context::item(declared, scratch, out))?;
    }
    Ok(())
}

fn lower_strings(strings: &[(ItemId, Vec<u8>)], out: &mut Lowered)
    ensures {
        (items : _)
        → Follows items (map (λ it. Plan.string it.0 it.1) strings.now) out.old out.new
    }
{
    for (id, bytes) in strings {
        Context::string(*id, bytes, out);
    }
}

/// What the rest of the item says of a body.
#[derive(Clone, Copy)]
struct Place {
    is_alone: bool,
    is_promoted: bool,
    has_static: bool,
}

fn lower_body(
    tested: &mut Tested<'_>,
    scratch: &mut lower::Scratch,
    id: ItemId,
    body: known::Body<'_>,
    place: Place,
    out: &mut Lowered,
) -> Result<(), Error>
    ensures items { tested.new.items.now ≡ tested.old.items.now }
    ensures follows {
        let items = tested.old.items.now in
        let local = local_of body in
        (typed : _)
        → IsHandleOn items local typed body
        → place.is_promoted ≡ Plan.is_promoted items local id
        → OnOk result
            (Follows items (Plan.for_body items local place.has_static (id, typed)) out.old
              out.new)
    }
{
    let items = tested.items();
    let Some(item) = items.find(id) else {
        return lower_as_code(scratch, id, body, place.is_promoted, out);
    };
    match item.kind() {
        ItemKind::ThreadLocal(_) if !place.is_alone => Err(Error::Lower(lower::Error::NotConstant)),
        ItemKind::ThreadLocal(_) => of_lower(Context::check_zeros(initializer(body)?)),
        ItemKind::Function(_) => lower_function(
            tested,
            scratch,
            item,
            body,
            place.is_promoted,
            out,
        ),
        _ => {
            let is_held = place.has_static | is_in_table(items, item);
            lower_constant(tested, scratch, item, body, is_held, place.is_promoted, out)
        }
    }
}

fn lower_constant(
    tested: &mut Tested<'_>,
    scratch: &mut lower::Scratch,
    item: &Item,
    body: known::Body<'_>,
    is_held: bool,
    is_promoted: bool,
    out: &mut Lowered,
) -> Result<(), Error>
    ensures items { tested.new.items.now ≡ tested.old.items.now }
    ensures follows {
        let items = tested.old.items.now in
        let local = local_of body in
        (typed : _)
        → IsHandleOn items local typed body
        → is_promoted ≡ Plan.is_promoted items local item.now.path.id
        → find items item.now.path.id ≡ Some item.now
        → let after = Plan.crossing items item.now in
          let code = Plan.as_code items local (item.now.path.id, typed) after in
          OnOk result (Follows items (cond is_held (Plan.held items item.now) code) out.old out.new)
    }
{
    if is_held {
        lower_value(tested, scratch, item, out)
    } else {
        lower_function(tested, scratch, item, body, is_promoted, out)
    }
}

fn lower_value(
    tested: &mut Tested<'_>,
    scratch: &mut lower::Scratch,
    item: &Item,
    out: &mut Lowered,
) -> Result<(), Error>
    ensures items { tested.new.items.now ≡ tested.old.items.now }
    ensures follows {
        let items = tested.old.items.now in
        find items item.now.path.id ≡ Some item.now
        → OnOk result (Follows items (Plan.held items item.now) out.old out.new)
    }
{
    let mut marks = tested.marks();
    let Some(declared) = admit_item(tested, &mut marks, item.id()) else {
        return Err(ILL_FORMED);
    };
    of_lower(lower_held(declared, scratch, out))?;
    Ok(())
}

fn lower_function(
    tested: &mut Tested<'_>,
    scratch: &mut lower::Scratch,
    item: &Item,
    body: known::Body<'_>,
    is_promoted: bool,
    out: &mut Lowered,
) -> Result<(), Error>
    ensures items { tested.new.items.now ≡ tested.old.items.now }
    ensures follows {
        let items = tested.old.items.now in
        let local = local_of body in
        (typed : _)
        → IsHandleOn items local typed body
        → is_promoted ≡ Plan.is_promoted items local item.now.path.id
        → OnOk result (
            Follows items
              (Plan.as_code items local (item.now.path.id, typed) (Plan.crossing items item.now))
              out.old out.new)
    }
{
    if is_promoted {
        return Ok(());
    }
    lower_handle(scratch, item.id(), body, out)?;
    lower_crossing(tested, scratch, item, out)?;
    Ok(())
}

fn lower_as_code(
    scratch: &mut lower::Scratch,
    id: ItemId,
    body: known::Body<'_>,
    is_promoted: bool,
    out: &mut Lowered,
) -> Result<(), Error>
    ensures {
        let items = items_of body in
        let local = local_of body in
        (typed : _)
        → IsHandleOn items local typed body
        → is_promoted ≡ Plan.is_promoted items local id
        → OnOk result (Follows items (Plan.as_code items local (id, typed) []) out.old out.new)
    }
{
    if is_promoted {
        return Ok(());
    }
    lower_handle(scratch, id, body, out)?;
    Ok(())
}

fn lower_handle(
    scratch: &mut lower::Scratch,
    id: ItemId,
    body: known::Body<'_>,
    out: &mut Lowered,
) -> Result<(), Error>
    ensures {
        let items = items_of body in
        let local = local_of body in
        (typed : _)
        → IsHandleOn items local typed body
        → OnOk result (Does items (Plan.body local id typed) out.old out.new)
    }
{
    of_lower(match body {
        known::Body::Function(it) => Context::function_with_openings(
            it,
            it.items().in_mir(id),
            scratch,
            out,
        ),
        known::Body::Coroutine(it) => Context::coroutine(it, id, out),
    })
}

fn lower_crossing(
    tested: &mut Tested<'_>,
    scratch: &mut lower::Scratch,
    item: &Item,
    out: &mut Lowered,
) -> Result<(), Error>
    ensures items { tested.new.items.now ≡ tested.old.items.now }
    ensures follows {
        let items = tested.old.items.now in
        OnOk result (Follows items (Plan.crossing items item.now) out.old out.new)
    }
{
    if !foreign::Crossing::is_needed(item) {
        return Ok(());
    }
    let mut marks = tested.marks();
    let Some(declared) = admit_item(tested, &mut marks, item.id()) else {
        return Err(ILL_FORMED);
    };
    of_lower(Context::item(declared, scratch, out))?;
    Ok(())
}

pub(super) fn initializer(body: known::Body<'_>) -> Result<known::Function<'_>, Error> {
    match body {
        known::Body::Function(function) => Ok(function),
        known::Body::Coroutine(_) => Err(Error::Lower(lower::Error::NotConstant)),
    }
}

/// `orders` is what `field_order::choose` gives for the item.
pub fn lower_in_order(
    declared: Declared<'_>,
    orders: Option<Orders>,
    scratch: &mut lower::Scratch,
    out: &mut Lowered,
) -> Result<(), lower::Error>
    ensures {
        let items = declared.items.now in
        let local = declared.local.now in
        let id = declared.item.now.path.id in
        world_of items local id ≡ Some declared.item.now
        → IfSome orders (λ _. Plan.IsType declared.item.now)
        → OnOk result (Does items (Plan.item local id) out.old out.new)
    }
{
    let Some(orders) = orders else {
        Context::item(declared, scratch, out)?;
        return Ok(());
    };

    let mut as_written = Lowered::new();
    Context::item(declared, scratch, &mut as_written)?;
    for (own, declaration) in as_written.declarations() {
        out.declare_packed(*own, orders.apply(declaration));
    }
    Ok(())
}

/// For an item whose value a static or a table holds. Code reads an impl's constant by its trait's.
pub(super) fn lower_held(
    declared: Declared<'_>,
    scratch: &mut lower::Scratch,
    out: &mut Lowered,
) -> Result<(), lower::Error>
    ensures {
        let items = declared.items.now in
        let item = declared.item.now in
        IsOfCrate declared
        → OnOk result (Follows items (Plan.held items item) out.old out.new)
    }
{
    let item = declared.item();
    let (ItemKind::Const(_), Some((owner, initializer))) = (item.kind(), item.constant()) else {
        return Ok(());
    };
    lower_bits(declared, initializer, scratch, out)?;
    lower_reader(declared, owner, scratch, out)?;
    Ok(())
}

fn lower_bits(
    declared: Declared<'_>,
    initializer: Initializer,
    scratch: &mut lower::Scratch,
    out: &mut Lowered,
) -> Result<(), lower::Error>
    ensures {
        let items = declared.items.now in
        let id = declared.item.now.path.id in
        IsOfCrate declared
        → OnOk result (Follows items (Plan.bits_in items id initializer) out.old out.new)
    }
{
    match initializer {
        Initializer::Bits(bits) => lower_scalar(declared, bits, scratch, out),
        Initializer::Computed(bits) => lower_scalar(declared, bits, scratch, out),
        _ => Ok(()),
    }
}

fn lower_scalar(
    declared: Declared<'_>,
    bits: WideBits,
    scratch: &mut lower::Scratch,
    out: &mut Lowered,
) -> Result<(), lower::Error>
    ensures {
        let items = declared.items.now in
        let id = declared.item.now.path.id in
        IsOfCrate declared
        → OnOk result
            (Follows items (Plan.bits_in items id (Initializer.Bits bits)) out.old out.new)
    }
{
    Context::scalar_constant(declared, bits.get(), scratch, out)?;
    Ok(())
}

fn lower_reader(
    declared: Declared<'_>,
    owner: Owner,
    scratch: &mut lower::Scratch,
    out: &mut Lowered,
) -> Result<(), lower::Error>
    ensures {
        let items = declared.items.now in
        let calls = [ Plan.reader declared.item.now.path.id ] in
        IsOfCrate declared
        → OnOk result (Follows items (cond (Plan.has_reader items owner) calls []) out.old out.new)
    }
{
    if !has_reader(declared.items(), owner) {
        return Ok(());
    }
    Context::constant_reader(declared, scratch, out)?;
    Ok(())
}

fn has_reader(items: &Items, owner: Owner) -> bool
    ensures { result ≡ Plan.has_reader items.now owner }
{
    match owner {
        Owner::Trait(..) => true,
        _ => !items.is_in_table(owner),
    }
}

pub fn is_in_table(items: &Items, item: &Item) -> bool
    ensures { result ≡ Plan.is_tabled items.now item.now }
{
    matches!(item.constant(), Some((owner, _)) if items.is_in_table(owner))
}
