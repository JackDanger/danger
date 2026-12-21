// Modified by Anthropic, 2026-12-14

ghost { from Rattle.resolve.specs.Arities use IsFlawless };
ghost { from Rattle.resolve.specs.Rounds use IsOf };
ghost { from Rattle.resolve.specs.Terms use HasData };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };

use super::arity::open;
use super::plain::has_plain_fields;
use super::{Known, fields_of};
use base::ItemId;
use types::{Contents, Head, Item, Items, LangItem, Ty};
use walk::Preorder;

pub(super) fn contents_of(items: &Items, known: &Known<'_>, item: &Item) -> Contents
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
{
    let mut contents = Contents::empty();
    contents.is_plain = has_plain_fields(items, known, item);
    contents.may_have_cell = item.lang() == Some(LangItem::UnsafeCell) || item.is_linked();

    let mut walk = Preorder::over(&fields_of(item));
    while let Some(ty) = walk.next() {
        visit(items, known, item, ty, &mut walk, &mut contents);
    }
    contents
}

fn visit(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    ty: Ty,
    walk: &mut Preorder<Ty>,
    contents: &mut Contents,
)
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires has { Has item.now.table ty }
    requires walk { HasAll item.now.table walk.old }
    ensures { HasAll item.now.table walk.new }
{
    let (head, _lifetimes, parts) = open(item, ty);
    match head {
        Head::Parameter(index) => contents.add_parameter(index as usize),
        Head::Array | Head::MaybeUninit => walk.push(parts[0]),
        Head::Tuple => walk.enter(parts),
        Head::Named(id) => {
            let inner = contents_so_far(items, known, id);
            contents.may_have_cell |= inner.may_have_cell;
            for index in 0..parts.len() {
                if inner.has_parameter(index) {
                    walk.push(parts[index]);
                }
            }
        }
        Head::Function { .. } | Head::Pointer { .. } | Head::Reference(_) => {}
        Head::Never | Head::Number(_) | Head::Scalar(_) | Head::Uncomputed(..) => {}

        // An associated type may be anything.
        _ => contents.may_have_cell = true,
    }
}

pub(super) fn contents_so_far(items: &Items, known: &Known<'_>, id: ItemId) -> Contents
    requires known { IsOf items.now known.now }
    requires is_type { HasData items.now id }
{
    match known.get(id) {
        Some(facts) => facts.contents,
        None => items.present_definition(id).contents(),
    }
}
