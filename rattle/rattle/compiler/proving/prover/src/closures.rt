// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! States the closures in a crate's bodies, which its headers don't show.

mod blocks;
mod implied;
mod inferred;
pub(crate) mod inferring;
mod kept;
mod nested;
mod paths;
pub(crate) mod returned;
mod unused;

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };
ghost { from Rattle.prover.specs.Internal.Files use AreIn };
ghost { from Rattle.types.specs.Fits use HasOutlives };
ghost { from Rattle.types.specs.Closure.Mentions use outliving };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::closures::inferring::BodyLevels;
use crate::generated::SolvedItem;
use crate::headers::unsupported::{Unsupported, named_in};
use crate::headers::{Headers, close, closed_items, ill_formed, listed};
use crate::source::File;
use crate::{Crate, Error, error};
use antt::Location;
use base::{ItemId, Span};
use borrowck::{Solution, Subject};
use elaborate::Elaborated;
use levels::OwnItems;
use pool::Pool;
use returned::is_returned;
use statements::{Closure, Ghost, Stated, Summaries, state_closures, summarize_closures};
use std::collections::BTreeMap;
use syntax::{ExprKind, StatementKind};
use types::{
    ClosedItems, Head, Item, ItemKind, ItemRef, KindRef, Lifetime, Outlives, Owner, Table, Ty,
};

const CALLING_TRAITS: [&str; 3] = ["Fn", "FnMut", "FnOnce"];

/// The items that one function's closures are made of.
#[derive(Drop)]
struct Made<'a> {
    function: ItemId,
    location: Location,
    /// The file that has the function's body, and its number.
    file: &'a File,
    number: u32,
    ids: Vec<ItemId>,
}

/// Adds the bodies' closures to the crate's items, infers the bodies' levels, and states the closures.
/// It also notes their variables.
pub fn state(
    source: &Crate<'_>,
    solved: &[SolvedItem<'_>],
    headers: &mut Headers,
    stated: &mut Stated,
    pool: &Pool,
) -> Result<Vec<BodyLevels>, Vec<Error>>
    requires { AreIn source.now headers.old.locations }
    panics_only_if { AnttMayPanic }
{
    let mut unknown = Vec::new();
    for it in solved {
        note_variables(source, it, &headers.locations, stated)?;
        unused::note_unused_bounds(headers.definitions.items(), it, &mut headers.summaries);
        kept::note_changed_captures(headers.definitions.items(), it, &mut headers.summaries);
        implied::note_needed_bounds(headers.definitions.items(), it, &mut headers.summaries);
        let own = inferring::with_unknowns(headers.definitions.items(), it.item.items())?;
        add(source, it, &own.items, headers);
        unknown.push(own);
    }

    close(&mut headers.definitions)?;
    let leveled = infer_all(source, solved, &unknown, headers)?;
    let mut added = Vec::new();
    'adding: for (it, levels) in solved.iter().zip(leveled.iter()) {
        let made = add(source, it, &levels.own.items, headers);
        added.push((it, levels, made));
    }

    close(&mut headers.definitions)?;
    let items = closed_items(&headers.definitions, &headers.earlier)?;
    let mut all = Vec::new();
    for (it, levels, made) in added {
        if let Some(made) = made {
            all.push((it, levels, made));
        }
    }

    // Otherwise they take turns, so that none is stated from a later one's summaries.
    let mut rounds = Vec::new();
    if are_apart(items, &all) {
        rounds.push(all);
    } else {
        for one in all {
            rounds.push(vec![one]);
        }
    }

    for round in rounds {
        let (mut summarized, mut begun) = (Vec::new(), Vec::new());
        for (it, levels, made) in round {
            let summaries = &mut headers.summaries;
            let (ghosts, tried) = summarize(items, it, levels, &made, summaries, stated)?;
            summarized.push((it.item, made, ghosts));
            begun.push(tried);
        }

        let parts = state_all(items, &summarized, &headers.summaries, stated, pool);
        for (((_, made, _), mut tried), part) in summarized.iter().zip(begun).zip(parts) {
            let known = stated.errors.len();
            tried.append(part?);
            keep_supported(items, made, tried, &mut headers.unsupported, stated)?;
            for (id, _, _) in stated.errors.iter().skip(known) {
                headers.unstated.insert(*id);
            }
        }
    }
    headers.unstated.extend(headers.unsupported.ids());
    Ok(leveled)
}

/// States the closures that a function's result shows, and gives their items unless they are unsupported.
pub fn state_returned(
    source: &Crate<'_>,
    items: ClosedItems<'_>,
    solved: &SolvedItem<'_>,
    levels: &BodyLevels,
    locations: &mut BTreeMap<ItemId, Location>,
    summaries: &mut Summaries,
    unsupported: &mut Unsupported,
    stated: &mut Stated,
) -> Result<Vec<ItemId>, Vec<Error>>
    requires { AreIn source.now locations.old }
    ensures { AreIn source.now locations.new }
    panics_only_if { AnttMayPanic }
{
    let mut own = solved.item.items().to_vec();
    own.retain(|it| is_returned(items.get(), it.id()));
    if own.is_empty() {
        return Ok(Vec::new());
    }

    note_variables(source, solved, locations, stated)?;
    kept::note_changed_captures(items.get(), solved, summaries);
    let made = locate(source, solved.item, &own, locations).ok_or_else(error::ill_formed)?;
    let (ghosts, mut tried) = summarize(items, solved, levels, &made, summaries, stated)?;
    let part = state_made(items, solved.item, &made, &ghosts, summaries, stated)?;
    tried.append(part);
    keep_supported(items, &made, tried, unsupported, stated)?;
    let (found, mut ids) = (&*unsupported, made.ids.clone());
    ids.retain(|id| !found.has(*id));
    Ok(ids)
}

#[never_panics]
fn infer_all(
    source: &Crate<'_>,
    solved: &[SolvedItem<'_>],
    unknown: &[OwnItems],
    headers: &Headers,
) -> Result<Vec<BodyLevels>, Vec<Error>> {
    let items = closed_items(&headers.definitions, &headers.earlier)?;
    let mut all = Vec::new();
    for (it, own) in solved.iter().zip(unknown.iter()) {
        let function = it.item.bodies().first();
        let header = function.and_then(|it| headers.locations.get(&it.0).copied());
        let own = levels::Own {
            unchanged: it.item.items(),
            unknown: own,
            promised: &[],
        };
        all.push(inferring::infer(source, items, it.item, own, header));
    }
    Ok(all)
}

#[never_panics]
fn note_variables(
    source: &Crate<'_>,
    solved: &SolvedItem<'_>,
    locations: &BTreeMap<ItemId, Location>,
    stated: &mut Stated,
) -> Result<(), Vec<Error>>
    requires { AreIn source.now locations.now }
{
    if let Some((function, _)) = solved.item.bodies().first()
        && let Some(location) = source.find_in(locations, *function)
    {
        let number = source.file_of_body(*function, location);
        for &body in &solved.ranged {
            if !body.has_names() {
                return Err(error::ill_formed());
            }
            stated.declared.add_variables(*function, number, body);
        }
    }
    Ok(())
}

/// It gives none if there is nothing to state. `own` has the function's items, at some levels.
#[never_panics]
fn add<'a>(
    source: &'a Crate<'_>,
    solved: &SolvedItem<'_>,
    own: &[Item],
    headers: &mut Headers,
) -> Option<Made<'a>>
    requires { AreIn source.now headers.old.locations }
    ensures { AreIn source.now headers.new.locations }
{
    let elaborated = solved.item;
    if elaborated.closures().is_empty() && !has_code_for_dyn(elaborated) {
        return None;
    }

    let mut new = with_assumed_bounds(solved, own);
    new.retain(|it| !is_returned(headers.definitions.items(), it.id()));
    let made = locate(source, elaborated, &new, &mut headers.locations)?;
    for item in new {
        headers.definitions.items_mut().insert(item);
    }

    // A closure in a scalar constant gets no contract.
    if !matches!(headers.definitions.items().find(made.function), Some(item) if matches!(item.kind(), ItemKind::Function(_) | ItemKind::Static(_)))
    {
        headers.unstated.extend(made.ids.clone());
    }
    Some(made)
}

/// A call through a C pointer is left out, since its contract would be a hidden hypothesis.
#[never_panics]
fn with_assumed_bounds(solved: &SolvedItem<'_>, own: &[Item]) -> Vec<Item> {
    let (assumed, mut bounded) = (assumed_bounds(solved), Vec::new());
    for item in own {
        if !item.is_foreign_function() {
            bounded.push(with_bounds(item, &assumed, &inherited_types(item)));
        }
    }
    bounded
}

/// Notes where some of a function's items are.
#[never_panics]
fn locate<'a>(
    source: &'a Crate<'_>,
    elaborated: &Elaborated,
    own: &[Item],
    locations: &mut BTreeMap<ItemId, Location>,
) -> Option<Made<'a>>
    requires { AreIn source.now locations.old }
    ensures { AreIn source.now locations.new }
{
    let (function, _) = elaborated.bodies().first()?;
    let location = source.find_in(locations, *function)?;

    let (number, mut made) = (source.file_of_body(*function, location), Vec::new());
    for item in own {
        made.push(item.id());
        let start = match start_of(elaborated, item) {
            Some(it) => Location::new(number, Span::new(it, 0)),
            None => location,
        };
        source.add_to(locations, item.id(), start);
    }
    Some(Made {
        function: *function,
        location,
        file: source.file_at(number),
        number,
        ids: made,
    })
}

#[never_panics]
fn has_code_for_dyn(elaborated: &Elaborated) -> bool {
    for item in elaborated.items() {
        if item.is_upcast() || item.is_dyn_call() {
            return true;
        }
    }
    false
}

/// The function's ghost parameters that its closures see, if they are to be stated.
type Ghosts = Option<Vec<Ghost>>;

/// It also gives what was stated on the way. Only `summarize_closures` reads the declared names.
fn summarize(
    items: ClosedItems<'_>,
    solved: &SolvedItem<'_>,
    levels: &BodyLevels,
    made: &Made<'_>,
    summaries: &mut Summaries,
    stated: &mut Stated,
) -> Result<(Ghosts, Stated), Vec<Error>>
    panics_only_if { AnttMayPanic }
{
    let (handles, parsed) = (handles_of(items, made)?, texts_of(solved.item, made)?);
    let bodies = parse_all(&parsed, made.location)?;
    let headers = blocks::headers_of(&parsed, &bodies);
    let functions = blocks::parse_all(&headers);
    let closures = closures_in(items, &bodies, &functions, made.location)?;

    let (mut tried, file) = (stated.with_nothing(), made.number);
    for closure in &closures {
        paths::note(*closure, solved, levels, file, summaries, &mut tried)?;
    }
    let function = listed(items, made.function)?;
    inferred::note(function, &closures, solved, summaries)?;

    std::mem::swap(&mut tried.declared, &mut stated.declared);
    let ghosts = summarize_closures(function, &closures, &handles, file, summaries, &mut tried);
    std::mem::swap(&mut tried.declared, &mut stated.declared);
    Ok((ghosts, tried))
}

/// Whether no function's items name another's. Then the order of their summaries doesn't matter.
#[never_panics]
fn are_apart(items: ClosedItems<'_>, all: &[(&SolvedItem<'_>, &BodyLevels, Made<'_>)]) -> bool {
    let mut owners = BTreeMap::new();
    for (_, _, made) in all {
        for id in &made.ids {
            if owners.insert(*id, made.function).is_some() {
                return false;
            }
        }
    }

    for (id, owner) in &owners {
        if let Some(item) = items.get().find(*id) {
            for named in named_in(item.table()) {
                if owners.get(&named).is_some_and(|it| it != owner) {
                    return false;
                }
            }
        }
    }
    true
}

fn state_all(
    items: ClosedItems<'_>,
    all: &[(&Elaborated, Made<'_>, Ghosts)],
    summaries: &Summaries,
    start: &Stated,
    pool: &Pool,
) -> Vec<Result<Stated, Vec<Error>>>
    panics_only_if { AnttMayPanic }
{
    pool.map_aside(
        all,
        |it|
            panics_only_if { AnttMayPanic }
        { state_made(items, it.0, &it.1, &it.2, summaries, start) },
    )
}

fn state_made(
    items: ClosedItems<'_>,
    elaborated: &Elaborated,
    made: &Made<'_>,
    ghosts: &Ghosts,
    summaries: &Summaries,
    start: &Stated,
) -> Result<Stated, Vec<Error>>
    panics_only_if { AnttMayPanic }
{
    let mut part = start.with_nothing();
    let Some(ghosts) = ghosts else {
        return Ok(part);
    };

    let (handles, parsed) = (handles_of(items, made)?, texts_of(elaborated, made)?);
    let bodies = parse_all(&parsed, made.location)?;
    let headers = blocks::headers_of(&parsed, &bodies);
    let functions = blocks::parse_all(&headers);
    let closures = closures_in(items, &bodies, &functions, made.location)?;
    state_closures(
        &closures,
        &handles,
        ghosts,
        made.number,
        summaries,
        &mut part,
    );
    Ok(part)
}

/// Unsupported closures get summaries and errors, but no definitions.
#[never_panics]
fn keep_supported(
    items: ClosedItems<'_>,
    made: &Made<'_>,
    mut tried: Stated,
    unsupported: &mut Unsupported,
    stated: &mut Stated,
) -> Result<(), Vec<Error>> {
    if unsupported.add_closures(made.function, &handles_of(items, made)?, &tried) {
        stated.errors.append(&mut tried.errors);
    } else {
        stated.append(tried);
    }
    Ok(())
}

#[never_panics]
fn handles_of<'a>(items: ClosedItems<'a>, made: &Made<'_>) -> Result<Vec<ItemRef<'a>>, Vec<Error>> {
    let mut handles = Vec::new();
    for id in &made.ids {
        handles.push(listed(items, *id)?);
    }
    Ok(handles)
}

/// Each closure as a block, with where that begins.
#[never_panics]
fn texts_of(
    elaborated: &Elaborated,
    made: &Made<'_>,
) -> Result<Vec<(ItemId, u32, syntax::TokenBuf)>, Vec<Error>> {
    let (file, mut parsed) = (made.file.input(), Vec::new());
    for (id, span) in elaborated.closures() {
        if !made.ids.contains(id) {
            continue;
        }
        let Some(closure) = file.part(*span) else {
            return Err(vec![Error::Syntax(
                made.location,
                syntax::Error::ExpectedExpression
            )]);
        };
        parsed.push((
            *id,
            span.start().saturating_sub(1),
            closure.surrounded("{", "}"),
        ));
    }
    Ok(parsed)
}

#[never_panics]
fn parse_all(
    texts: &[(ItemId, u32, syntax::TokenBuf)],
    function: Location,
) -> Result<Vec<(ItemId, u32, syntax::Body<'_>)>, Vec<Error>> {
    let mut bodies = Vec::new();
    for (id, origin, text) in texts {
        match syntax::parse_body_input(text.input(), &mut syntax::Scratch::new()) {
            Ok(body) => bodies.push((*id, *origin, body)),
            Err((_, error)) => return Err(vec![Error::Syntax(function, error)]),
        }
    }
    Ok(bodies)
}

/// Each body is a block with one closure or `async` block in it, or with the path that stands for a closure.
#[never_panics]
fn closures_in<'a>(
    items: ClosedItems<'a>,
    bodies: &'a [(ItemId, u32, syntax::Body<'a>)],
    as_functions: &'a [(ItemId, u32, syntax::File<'a>)],
    function: Location,
) -> Result<Vec<Closure<'a>>, Vec<Error>> {
    let mut closures = Vec::new();
    for (id, origin, body) in bodies {
        if let Some(first) = body.block().statements().get(0)
            && let StatementKind::Expr { value, .. } = first.kind()
        {
            let item = listed(items, *id)?;
            let KindRef::Type(ty) = item.kind() else {
                return Err(ill_formed(item.get().path().as_str()));
            };
            let closure = Closure {
                ty,
                syntax: match value.kind() {
                    ExprKind::Closure(written) => Some(written),
                    _ => None,
                },
                function: None,
                origin: *origin,
            };
            closures.push(blocks::with_function(closure, as_functions));
        } else {
            return Err(vec![Error::Syntax(
                function,
                syntax::Error::ExpectedExpression
            )]);
        }
    }
    Ok(closures)
}

/// Where the closure that an item was made for is written.
#[never_panics]
fn start_of(elaborated: &Elaborated, item: &Item) -> Option<u32> {
    for (id, span) in elaborated.closures() {
        let closure = elaborated.items().iter().find(|it| it.id() == *id)?;
        if item.id() == *id
            || item
                .path()
                .as_str()
                .starts_with(format!("{}::", closure.path().as_str()).as_str())
        {
            return Some(span.start());
        }
    }
    None
}

/// The bounds that each closure's body assumes, with each of that closure's impls. The function that a pointer
/// to a closure has assumes its own. So does an `async` block's, and each item of its future.
#[never_panics]
fn assumed_bounds(solved: &SolvedItem<'_>) -> Vec<(ItemId, Subject, Lifetime)> {
    let mut bounds = Vec::new();
    for ((body, _), solution) in &solved.bodies {
        for owner in impls_calling(solved.item, *body) {
            for (longer, shorter) in solution.assumed_bounds() {
                bounds.push((owner, *longer, *shorter));
            }
        }
    }
    nested::pass_on_bounds(solved.item.items(), &mut bounds);
    bounds
}

/// Whether a closure's method, other than its body, assumes a bound between lifetimes that `stated` lacks.
#[never_panics]
pub(crate) fn assumes_more(elaborated: &Elaborated, stated: &Item, solution: &Solution) -> bool {
    if !impls_calling(elaborated, stated.id()).is_empty() {
        return false;
    }
    for (subject, shorter) in solution.assumed_bounds() {
        if let Subject::Lifetime(longer) = *subject {
            let shorter = *shorter;
            let bound = Outlives::Lifetime { longer, shorter };
            if !stated.generics().outlives().contains(&bound) {
                return true;
            }
        }
    }
    false
}

#[never_panics]
fn impls_calling(elaborated: &Elaborated, body: ItemId) -> Vec<ItemId> {
    if let Some(function) = elaborated.items().iter().find(|it| it.id() == body)
        && let Some(block) = statements::block_of(function.path())
    {
        return elaborated
            .items()
            .iter()
            .filter(|it| statements::block_of(it.path()) == Some(block))
            .map(|it| it.id())
            .collect();
    }
    for item in elaborated.items() {
        if item.id() == body && item.name() == body::CLOSURE_AS_FUNCTION {
            return vec![body];
        }
        if let ItemKind::Type(definition) = item.kind()
            && definition.body() == Some(body)
        {
            let mut impls = Vec::new();
            for name in CALLING_TRAITS {
                let path = item.path().child(name);
                if elaborated.items().iter().any(|it| *it.path() == path) {
                    impls.push(path.id());
                }
            }
            return impls;
        }
    }
    Vec::new()
}

/// Each `T: 'a` that a closure's item has from its function, if that may use `T`'s methods so long.
#[never_panics]
fn inherited_types(item: &Item) -> Vec<(Ty, Lifetime)>
    ensures { All (λ it. Has item.now.table it.0) result }
{
    let (mut types, table) = (Vec::new(), item.own_table());
    for bound in item.generics().outlives() {
        if let Outlives::Type(ty, lifetime) = *bound {
            add_type(table, &mut types, ty, lifetime);
        }
    }
    types
}

#[never_panics]
fn add_type(_table: &Table, types: &mut Vec<(Ty, Lifetime)>, ty: Ty, lifetime: Lifetime)
    requires all { All (λ it. Has _table.now it.0) types.old }
    requires ty { Has _table.now ty }
    ensures { All (λ it. Has _table.now it.0) types.new }
{
    types.push((ty, lifetime));
}

/// An assumed bound on a type goes before those that the closure inherits, since the first one counts.
/// Nothing ties a closure's copy of its function's lifetime to that lifetime. So its method keeps a `'b: 'a` only
/// if its body assumes something of both.
#[never_panics]
fn with_bounds(
    item: &Item,
    assumed: &[(ItemId, Subject, Lifetime)],
    types: &[(Ty, Lifetime)],
) -> Item
    requires { All (λ it. Has item.now.table it.0) types.now }
{
    let (mut bounded, table) = (item.clone(), item.own_table());
    let own = match item.kind() {
        _ if statements::block_of(item.path()).is_some() => item.id(),
        ItemKind::Function(signature) => match signature.owner() {
            Owner::Impl(id) => id,
            _ => item.id(),
        },
        _ => return bounded,
    };
    let mut mentioned = Vec::new();
    for (owner, subject, shorter) in assumed {
        if *owner == own
            && let Subject::Lifetime(longer) = *subject
        {
            mentioned.extend_from_slice(&[longer, *shorter]);
        }
    }
    let mut outlives = Vec::new();
    for inherited in item.generics().outlives() {
        if let Outlives::Lifetime { longer, shorter } = *inherited
            && mentioned.contains(&longer)
            && mentioned.contains(&shorter)
        {
            add_bound(table, &mut outlives, Outlives::Lifetime { longer, shorter });
        }
    }

    for (owner, subject, shorter) in assumed {
        if *owner != own {
            continue;
        }
        if let Subject::Lifetime(longer) = *subject {
            let shorter = *shorter;
            add_bound(table, &mut outlives, Outlives::Lifetime { longer, shorter });
        } else if let Subject::Type(index) = *subject
            && let Some(ty) = parameter_in(table, index)
        {
            add_bound(table, &mut outlives, Outlives::Type(ty, *shorter));
        }
    }

    for &(ty, lifetime) in types {
        add_bound(table, &mut outlives, Outlives::Type(ty, lifetime));
    }
    bounded.try_set_outlives(outlives).unwrap();
    bounded
}

#[never_panics]
fn add_bound(_table: &Table, outlives: &mut Vec<Outlives>, bound: Outlives)
    requires all { HasOutlives _table.now outlives.old }
    requires bound { HasAny _table.now (outliving bound) }
    ensures { HasOutlives _table.now outlives.new }
{
    outlives.push(bound);
}

#[never_panics]
fn parameter_in(table: &Table, index: u32) -> Option<Ty>
    ensures { IfSome result (Has table.now) }
{
    for position in 0..table.len() {
        let ty = Ty::from_index(position);
        if table.head_at(ty) == Head::Parameter(index) {
            return Some(ty);
        }
    }
    None
}
