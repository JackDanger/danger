// Modified by Anthropic, 2026-12-14

ghost {
  from Rattle.resolve.specs.Arities use
    AreBoundsOf, AreInScope, HasArities, IsAmongLifetimes, IsFlawless, Takes, lifetimes_needed
};
ghost { from Rattle.resolve.specs.Rounds use IsOf };
ghost { from Rattle.resolve.specs.Terms use HasData, HaveTheirTraits };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits };
ghost { from Rattle.types.specs.Fits use HasOutlives, IsVersion };
ghost { from Rattle.types.specs.Checks.Kinds use lifetime_count };
ghost { from Rattle.types.specs.Closure.Mentions use outliving };
ghost { from Rattle.types.specs.Ranges use HasAll, count };
ghost { from Rattle.types.specs.Table use Has, entries_needed };
ghost { from Rattle.types.types use item-parameters-Outlives as Outlives };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsTrue };

use super::arity::{bounds_in, check_arities, data_item, open, parameters_of};
use crate::inferred::Known;
use crate::terms::add_item;
use crate::{Definitions, Error};
use base::ItemId;
use types::{
    Draft, Head, Item, ItemKind, Items, LangItem, Lifetime, Origin, Outlives, Owner, Parameter,
    Table, Ty,
};
use walk::{Distinct, Preorder};

/// Gives a function, and the items that come with it, the bounds that its signature and its impl imply.
pub(crate) fn with_implied_lifetimes(
    definitions: &Definitions,
    function: Item,
    unwritten: Vec<Item>,
) -> Result<(Item, Vec<Item>), Error>
    requires {
        HasItsTraits definitions.now.items function
        × HaveTheirTraits definitions.now.items unwritten
    }
    ensures {
        IfOk result (λ it.
          HasItsTraits definitions.now.items it.0
          × HaveTheirTraits definitions.now.items it.1)
    }
{
    let mut inherited = only_implied_by_impl(definitions, &function)?;
    add_static_parameters(definitions.items(), &function, &mut inherited);
    let (own, others) = with_signatures(definitions, function, unwritten)?;
    if inherited.is_empty() {
        return Ok((own, others));
    }
    Ok((
        with_all(&own, &inherited),
        each_with_all(&others, &inherited),
    ))
}

fn with_all(item: &Item, bounds: &[Outlives]) -> Item
    ensures { (items : _) → HasItsTraits items item.now → HasItsTraits items result }
{
    with_more(item, bounds, item.table().len() as usize)
}

fn each_with_all(list: &[Item], bounds: &[Outlives]) -> Vec<Item>
    ensures { (items : _) → HaveTheirTraits items list.now → HaveTheirTraits items result }
{
    let mut all = Vec::new();
    for item in list {
        add_item(&mut all, with_all(item, bounds));
    }
    all
}

/// What an inherent impl's type implies, and the signature doesn't. Callers then have to show it.
fn only_implied_by_impl(
    definitions: &Definitions,
    function: &Item,
) -> Result<Vec<Outlives>, Error> {
    if let ItemKind::Function(signature) = function.kind()
        && signature.receiver().is_none()
        && let Owner::Impl(id) = signature.owner()
        && let Some(owner) = definitions.items().find(id)
        && !owner.generics().lifetimes().is_empty()
    {
        let mut missing = implied_by_impl(definitions, owner)?;
        let shown = implied_by(definitions, function, false)?;
        let count = owner.generics().parameters().len();
        missing.retain(|bound| is_among(*bound, count) && !shown.contains(bound));
        return Ok(missing);
    }
    Ok(Vec::new())
}

fn implied_by_impl(definitions: &Definitions, owner: &Item) -> Result<Vec<Outlives>, Error> {
    check_arities(definitions, owner)?;
    let _table = owner.own_table();
    match owner.kind() {
        ItemKind::Impl(it) if it.implements().is_none() => Ok(required_by(
            definitions.items(),
            owner,
            &[it.self_ty()],
        )),
        _ => Ok(Vec::new()),
    }
}

/// With `struct S<T: 'static>`, taking or returning an `S<U>` implies `U: 'static`. The proof that drops
/// one needs that bound in the contract.
fn add_static_parameters(items: &Items, function: &Item, found: &mut Vec<Outlives>) {
    if let ItemKind::Function(signature) = function.kind()
        && !function.generics().parameters().is_empty()
        && stands_alone(items, signature.owner())
    {
        add_static_in(items, function.own_table(), signature.ty(), found);
        if signature.receiver().is_none()
            && let Owner::Impl(id) = signature.owner()
            && let Some(owner) = items.find(id)
            && let ItemKind::Impl(it) = owner.kind()
        {
            add_static_in(items, owner.own_table(), it.self_ty(), found);
        }
    }
}

fn add_static_in(items: &Items, table: &Table, whole: Ty, found: &mut Vec<Outlives>) {
    let mut walk = Preorder::new((whole, false));
    while let Some((ty, is_static)) = walk.next() {
        if !table.has(ty) || !table.lifetimes_at(ty).is_empty() {
            continue;
        }
        let parts = table.children_at(ty);
        match table.head_at(ty) {
            Head::Parameter(_) if is_static => found.push(Outlives::Type(ty, Lifetime::Static)),
            Head::Named(id) if let Some(named) = items.find(id) => {
                push_arguments(&mut walk, named, parts, is_static);
            }
            head if head == Head::Tuple || ty == whole => walk.enter_with(parts, is_static),
            _ => {}
        }
    }
}

/// Queues a struct's or an enum's type arguments, each with whether it has to be `'static`.
fn push_arguments(
    walk: &mut Preorder<(Ty, bool)>,
    named: &Item,
    arguments: &[Ty],
    is_static: bool,
) {
    let generics = named.generics();
    for index in 0..arguments.len() {
        if let Some(Parameter::Type(_)) = generics.parameters().get(index)
            && let Ok(position) = u32::try_from(index)
        {
            let bound = Outlives::Type(Ty::from_index(position), Lifetime::Static);
            walk.push((
                arguments[index],
                is_static || generics.outlives().contains(&bound),
            ));
        }
    }
}

fn with_signatures(
    definitions: &Definitions,
    function: Item,
    unwritten: Vec<Item>,
) -> Result<(Item, Vec<Item>), Error>
    requires {
        HasItsTraits definitions.now.items function
        × HaveTheirTraits definitions.now.items unwritten
    }
    ensures {
        IfOk result (λ it.
          HasItsTraits definitions.now.items it.0
          × HaveTheirTraits definitions.now.items it.1)
    }
{
    if unwritten.is_empty() && function.generics().lifetimes().len() < 2 {
        return Ok((function, unwritten));
    }

    let implied = implied_by(definitions, &function, false)?;
    if unwritten.is_empty() {
        return Ok((with_more(&function, &implied, 0), unwritten));
    }

    let for_result = implied_by(definitions, &function, true)?;
    let others = with_functions(definitions, &for_result, &unwritten, &function)?;
    Ok((with_more(&function, &implied, 0), others))
}

/// The lifetimes that a function's signature gives this item, if it is an outermost `impl Trait` there.
fn returned_lifetimes<'a>(function: &'a Item, item: &Item) -> Option<&'a [Lifetime]> {
    let (ItemKind::Function(signature), true) = (function.kind(), is_returned(item)) else {
        return None;
    };
    let (table, mut walk) = (function.own_table(), Preorder::new(signature.ty()));
    while let Some(ty) = walk.next() {
        if table.head_at(ty) == Head::Named(item.id()) {
            return Some(table.lifetimes_at(ty));
        }
        walk.enter(table.children_at(ty));
    }
    None
}

/// A returned `impl Trait` has `'static` for a lifetime that it doesn't capture. Nothing has to outlive that.
fn is_on_uncaptured(bound: Outlives, arguments: &[Lifetime]) -> bool {
    let (Outlives::Lifetime { shorter, .. } | Outlives::Type(_, shorter)) = bound;
    matches!(shorter, Lifetime::Declared(index) if matches!(arguments.get(index as usize), Some(Lifetime::Static)))
}

fn without_uncaptured(item: &Item, arguments: &[Lifetime]) -> Item
    ensures { (items : _) → HasItsTraits items item.now → HasItsTraits items result }
{
    let (all, _table) = (item.generics().outlives(), item.own_table());
    let mut kept = Vec::new();
    for &bound in all {
        if !is_on_uncaptured(bound, arguments) {
            kept.push(bound);
        }
    }

    let mut draft = item.draft();
    draft.set_outlives(kept);
    item.edited(draft)
}

/// The type of an `impl Trait`, or a hidden impl that gives a method's result.
fn is_returned(item: &Item) -> bool {
    match item.kind() {
        ItemKind::Type(it) => matches!(it.origin(), Origin::Opaque(_)),
        ItemKind::Impl(it) => it.origin() == Origin::Written,
        _ => false,
    }
}

/// A trait's method and its impls can assume only what the trait writes, but what they return can
/// assume the rest.
fn implied_by(
    definitions: &Definitions,
    function: &Item,
    is_for_result: bool,
) -> Result<Vec<Outlives>, Error> {
    check_arities(definitions, function)?;
    let items = definitions.items();
    match function.kind() {
        ItemKind::Function(it) if is_for_result || stands_alone(items, it.owner()) => Ok(
            required_by(items, function, function.own_table().children_at(it.ty())),
        ),
        _ => Ok(Vec::new()),
    }
}

fn stands_alone(items: &Items, owner: Owner) -> bool {
    match owner {
        Owner::Module => true,
        Owner::Impl(id) => {
            items.has(id, types::Sort::Impl) && items.present_impl(id).implements().is_none()
        }
        Owner::Trait(..) | Owner::Final(_) => false,
    }
}

/// The impls of a returned `impl Trait` may rely on all that its function's parameters imply, and those
/// of a future on the bounds between lifetimes.
fn with_functions(
    definitions: &Definitions,
    implied: &[Outlives],
    unwritten: &[Item],
    function: &Item,
) -> Result<Vec<Item>, Error>
    requires { HaveTheirTraits definitions.now.items unwritten.now }
    ensures { IfOk result (λ it. HaveTheirTraits definitions.now.items it) }
{
    let mut all = Vec::with_capacity(unwritten.len());
    let mut arguments: &[Lifetime] = &[];
    for item in unwritten {
        // All that is inside an outermost `impl Trait` follows it.
        arguments = returned_lifetimes(function, item).unwrap_or(arguments);

        // Only a parameter is the same entry in both tables. A method gets that bound from its `Self`.
        if is_returned(item) {
            check_arities(definitions, item)?;
            let whole = with_more(item, implied, item.generics().parameters().len());
            add_item(&mut all, without_uncaptured(&whole, arguments));
        } else {
            let whole = with_more(item, implied, 0);
            add_item(&mut all, without_uncaptured(&whole, arguments));
        }
    }
    Ok(all)
}

/// Adds those on lifetimes, and those on the first `types` types.
fn with_more(item: &Item, implied: &[Outlives], types: usize) -> Item
    requires { types ≤ count item.now.table }
    ensures { (items : _) → HasItsTraits items item.now → HasItsTraits items result }
{
    let (written, _table) = (item.generics().outlives(), item.own_table());
    let mut outlives = Distinct::new(written.to_vec());
    for &bound in implied {
        if is_among(bound, types) {
            outlives.add(bound);
        }
    }
    if outlives.as_slice().len() == written.len() {
        return item.clone();
    }

    let mut draft = item.draft();
    draft.set_outlives(outlives.into_vec());
    item.edited(draft)
}

fn is_among(bound: Outlives, types: usize) -> bool
    ensures { IsTrue result → entries_needed (outliving bound) ≤ types }
{
    match bound {
        Outlives::Type(ty, _) => (ty.index() as usize) < types,
        Outlives::Lifetime { .. } => true,
    }
}

pub(super) fn with_bounds(item: &Item, outlives: Vec<Outlives>) -> Draft
    requires { HasOutlives item.now.table outlives }
    ensures { IsVersion item.now result.header }
{
    let mut draft = item.draft();
    draft.set_outlives(outlives);
    draft
}

/// A function pointer's or a bound's types imply nothing.
fn required_by(items: &Items, item: &Item, roots: &[Ty]) -> Vec<Outlives>
    requires item { HasArities items.now item.now }
    requires has { HasAll item.now.table roots.now }
{
    let mut found = Distinct::new(Vec::new());
    let mut walk = Preorder::over(roots);
    while let Some(ty) = walk.next() {
        if require_own(items, item, ty, &mut found) {
            walk.enter(item.table().children_at(ty));
        }
    }
    found.into_vec()
}

/// Says whether the type's parts count too.
fn require_own(items: &Items, item: &Item, ty: Ty, found: &mut Distinct<Outlives>) -> bool
    requires item { HasArities items.now item.now }
    requires has { Has item.now.table ty }
    requires found { AreBoundsOf item.now found.old.items }
    ensures { AreBoundsOf item.now found.new.items }
{
    let (head, lifetimes, parts) = open(item, ty);
    match head {
        Head::Reference(_) => {
            require_type(items, item, parts[0], lifetimes[0], found);
            true
        }
        // Its own returned types only repeat its bounds.
        Head::Named(id) if items.returner_of(id) == Some(item.id()) => true,
        Head::Named(id) => {
            require_written(items, item, id, lifetimes, parts, found);
            true
        }
        _ => matches!(
            head,
            Head::Array | Head::MaybeUninit | Head::Pointer { .. } | Head::Tuple
        ),
    }
}

fn require_written(
    items: &Items,
    item: &Item,
    id: ItemId,
    lifetimes: &[Lifetime],
    parts: &[Ty],
    found: &mut Distinct<Outlives>,
)
    requires item { HasArities items.now item.now }
    requires lifetimes { AreInScope (lifetime_count item.now) lifetimes.now }
    requires parts { HasAll item.now.table parts.now }
    requires takes { Takes items.now id (length lifetimes.now) (length parts.now) }
    requires found { AreBoundsOf item.now found.old.items }
    ensures { AreBoundsOf item.now found.new.items }
{
    // The function's own future or hidden result isn't defined yet, and has only the function's bounds.
    if let Some(named) = items.find(id) {
        require_arguments(items, item, lifetimes, parts, bounds_in(named), found);
    }
}

/// A field `&'a T` implies `T: 'a`, and so does a field whose own type needs that.
pub(super) fn outlives_of(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    before: &[Outlives],
) -> Vec<Outlives>
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires before { AreBoundsOf item.now before.now }
    ensures { AreBoundsOf item.now result }
{
    if item.generics().lifetimes().is_empty() {
        return before.to_vec();
    }

    let mut found = Distinct::new(before.to_vec());
    require_built_in(items, item, &mut found);
    for index in 0..item.table().len() {
        require_in_field(items, known, item, Ty::from_index(index), &mut found);
    }
    if found.as_slice().len() == before.len() {
        return before.to_vec();
    }
    sorted(found.into_vec())
}

/// The order of the fields is private.
fn sorted(mut bounds: Vec<Outlives>) -> Vec<Outlives>
    ensures { (item : _) → AreBoundsOf item bounds → AreBoundsOf item result }
{
    bounds.sort_by_key(|outlives| sort_key(*outlives));
    bounds
}

fn require_built_in(items: &Items, item: &Item, found: &mut Distinct<Outlives>)
    requires item { HasArities items.now item.now }
    requires lifetime { 0 < lifetime_count item.now }
    requires found { AreBoundsOf item.now found.old.items }
    ensures { AreBoundsOf item.now found.new.items }
{
    if !matches!(
        item.lang(),
        Some(
            LangItem::RefSlice
                | LangItem::MutSlice
                | LangItem::RefDyn
                | LangItem::MutDyn
                | LangItem::PinDyn
        )
    ) {
        return;
    }
    for &target in &parameters_of(item) {
        require_type(items, item, target, Lifetime::Declared(0), found);
    }
}

fn require_in_field(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    ty: Ty,
    found: &mut Distinct<Outlives>,
)
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires has { Has item.now.table ty }
    requires found { AreBoundsOf item.now found.old.items }
    ensures { AreBoundsOf item.now found.new.items }
{
    let (head, lifetimes, parts) = open(item, ty);
    match head {
        Head::Reference(_) => require_type(items, item, parts[0], lifetimes[0], found),
        Head::Named(id) => require_so_far(items, known, item, id, lifetimes, parts, found),
        _ => {}
    }
}

fn require_so_far(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    id: ItemId,
    lifetimes: &[Lifetime],
    parts: &[Ty],
    found: &mut Distinct<Outlives>,
)
    requires known { IsOf items.now known.now }
    requires item { HasArities items.now item.now }
    requires is_type { HasData items.now id }
    requires lifetimes { AreInScope (lifetime_count item.now) lifetimes.now }
    requires parts { HasAll item.now.table parts.now }
    requires takes { Takes items.now id (length lifetimes.now) (length parts.now) }
    requires found { AreBoundsOf item.now found.old.items }
    ensures { AreBoundsOf item.now found.new.items }
{
    let named = data_item(items, id);
    match known.get(id) {
        Some(facts) => require_arguments(items, item, lifetimes, parts, &facts.outlives, found),
        None => require_arguments(items, item, lifetimes, parts, bounds_in(named), found),
    }
}

fn require_arguments(
    items: &Items,
    item: &Item,
    lifetimes: &[Lifetime],
    parts: &[Ty],
    bounds: &[Outlives],
    found: &mut Distinct<Outlives>,
)
    requires item { HasArities items.now item.now }
    requires lifetimes { AreInScope (lifetime_count item.now) lifetimes.now }
    requires parts { HasAll item.now.table parts.now }
    requires bounds { All (IsAmongLifetimes (length lifetimes.now)) bounds.now }
    requires found { AreBoundsOf item.now found.old.items }
    ensures { AreBoundsOf item.now found.new.items }
{
    for &bound in bounds {
        require_argument(items, item, lifetimes, parts, bound, found);
    }
}

fn require_argument(
    items: &Items,
    item: &Item,
    lifetimes: &[Lifetime],
    parts: &[Ty],
    bound: Outlives,
    found: &mut Distinct<Outlives>,
)
    requires item { HasArities items.now item.now }
    requires lifetimes { AreInScope (lifetime_count item.now) lifetimes.now }
    requires parts { HasAll item.now.table parts.now }
    requires bound { IsAmongLifetimes (length lifetimes.now) bound }
    requires found { AreBoundsOf item.now found.old.items }
    ensures { AreBoundsOf item.now found.new.items }
{
    match bound {
        Outlives::Lifetime {
            longer: Lifetime::Declared(longer),
            shorter: Lifetime::Declared(shorter),
        } => {
            if let Some(bound) = between(lifetimes[longer as usize], lifetimes[shorter as usize]) {
                found.add(bound);
            }
        }
        // A table starts with its parameters. A bound on an associated type isn't followed.
        Outlives::Type(subject, Lifetime::Declared(shorter))
            if (subject.index() as usize) < parts.len() => {
            require_type(
                items,
                item,
                parts[subject.index() as usize],
                lifetimes[shorter as usize],
                found,
            )
        }
        _ => {}
    }
}

fn require_type(
    items: &Items,
    item: &Item,
    ty: Ty,
    shorter: Lifetime,
    found: &mut Distinct<Outlives>,
)
    requires item { HasArities items.now item.now }
    requires has { Has item.now.table ty }
    requires shorter { lifetimes_needed shorter ≤ lifetime_count item.now }
    requires found { AreBoundsOf item.now found.old.items }
    ensures { AreBoundsOf item.now found.new.items }
{
    if !matches!(shorter, Lifetime::Declared(_)) {
        return;
    }

    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if require_head(items, item, part, shorter, found) {
            walk.enter(item.table().children_at(part));
        }
    }
}

/// Says whether the type's parts count too.
fn require_head(
    items: &Items,
    item: &Item,
    ty: Ty,
    shorter: Lifetime,
    found: &mut Distinct<Outlives>,
) -> bool
    requires item { HasArities items.now item.now }
    requires has { Has item.now.table ty }
    requires shorter { lifetimes_needed shorter ≤ lifetime_count item.now }
    requires found { AreBoundsOf item.now found.old.items }
    ensures { AreBoundsOf item.now found.new.items }
{
    let (head, lifetimes, _parts) = open(item, ty);
    if matches!(head, Head::Parameter(_) | Head::Part(_)) {
        found.add(Outlives::Type(ty, shorter));
        return false;
    } else if may_be_returned(items, head) {
        return false;
    }
    for &longer in lifetimes {
        if let Some(bound) = between(longer, shorter) {
            found.add(bound);
        }
    }
    true
}

/// Such a type needn't hold its arguments. A function's own isn't defined yet.
fn may_be_returned(items: &Items, head: Head) -> bool {
    matches!(head, Head::Named(id) if items.find(id).is_none() || items.is_returned(id))
}

fn between(longer: Lifetime, shorter: Lifetime) -> Option<Outlives>
    ensures { IfSome result (λ it. it ≡ Outlives.Lifetime longer shorter) }
{
    if matches!(
        (longer, shorter),
        (Lifetime::Declared(_), Lifetime::Declared(_))
    ) && longer != shorter
    {
        return Some(Outlives::Lifetime { longer, shorter });
    }
    None
}

fn sort_key(outlives: Outlives) -> (bool, Option<u32>, Option<u32>) {
    match outlives {
        Outlives::Lifetime { longer, shorter } => (false, index_of(longer), index_of(shorter)),
        Outlives::Type(ty, shorter) => (true, Some(ty.index()), index_of(shorter)),
    }
}

fn index_of(lifetime: Lifetime) -> Option<u32> {
    match lifetime {
        Lifetime::Declared(index) => Some(index),
        _ => None,
    }
}
