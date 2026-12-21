// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives each entry of the borrow checker something ill formed, and then something good.

mod hidden;
mod made;

use base::{ItemId, Span};
use body::{Function, Site, Statement};
use borrowck::{Error, Scratch, copies_fields, solve_item, witnesses_fit_self};
use driver::Session;
use engine::Mode;
use expecting::{ExpectInItems, ExpectInTable};
use files::Disk;
use hidden::Hidden;
use limits::{CompilationConfig, EffortConfig};
use pool::Pool;
use scribe::Scribe;
use types::{
    Generics, Head, Interner, Item, ItemKind, Items, LangItem, Lifetime, Outlives, Tested, Ty,
};

fn main() {
    let pool = Pool::new(1);
    let mut core = Session::new(
        Mode::OneShot,
        "core",
        CompilationConfig::default(),
        EffortConfig::default(),
        Vec::new(),
        &[],
    );
    assert!(
        core.load(&Disk, "../../../../library/core/src/lib.rt", &pool)
            .is_ok()
    );
    let interface = core.interface(&pool).expect("core compiles");
    let layouts = vec![core.codegen_interface(&pool).expect("core compiles")];

    let mut session = Session::new(
        Mode::OneShot,
        "program",
        CompilationConfig::default(),
        EffortConfig::default(),
        vec![interface],
        &layouts,
    );
    assert!(
        session
            .load(&Disk, "../../../borrowck/tests/faults/program.rt", &pool)
            .is_ok()
    );
    session.check(&pool).expect("the program compiles");

    let mut scratch = Scratch::new();
    let unchecked = unchecked(session.items());
    let hide = Hidden::new(session.items(), Lifetime::Declared(0));
    for items in [&unchecked, session.items()] {
        bodies(&mut scratch, &hide, items);
        declarations(&mut scratch, items);
    }
    strays(&mut scratch, &hide, session.items());
    made_by_hand(&mut scratch, session.items());
    wrong_items(&mut scratch, &hide, session.items());
    families(&mut scratch, &session);
    wrong_impls(&mut scratch, &session);
    bodies(&mut scratch, &hide, session.items());

    let interface = core.interface(&pool).expect("core compiles");
    let mut late = Session::new(
        Mode::OneShot,
        "late",
        CompilationConfig::default(),
        EffortConfig::default(),
        vec![interface],
        &layouts,
    );
    assert!(
        late.load(&Disk, "../../../borrowck/tests/faults/late.rt", &pool)
            .is_ok()
    );
    let count = match late.check(&pool) {
        Ok(_) => 0,
        Err(errors) => errors.len(),
    };
    println!("late errors: {count}");
}

/// The same items, which nothing has closed.
fn unchecked(items: &Items) -> Items {
    let mut copy = Items::new();
    for item in items.all() {
        copy.insert(item.clone());
    }
    copy
}

fn bodies(scratch: &mut Scratch, hide: &Hidden, items: &Items) {
    let (local, functions) = (hide.local.as_slice(), [(hide.function, &hide.body)]);
    let mut tested = Tested::new(items);

    show(
        "check",
        first(scratch.check(&mut tested, local, &functions).as_slice()),
    );
    let solved = solve_item(&mut tested, local, &functions);
    show(
        "solve_item",
        solved.err().and_then(|it| first(it.as_slice())),
    );
    let promises = scratch.check_promises(&mut tested, local, &[hide.witness]);
    show("check_promises", first(promises.as_slice()));
}

fn declarations(scratch: &mut Scratch, items: &Items) {
    let copy = impl_of(items, items.lang(LangItem::Copy));
    let mut tested = Tested::new(items);
    let errors = scratch.check_impl(&mut tested, copy.id());
    show("check_impl", errors.first().map(|it| it.1));
    show("copies_fields", copies_fields(&mut tested, copy).err());
    show(
        "witnesses_fit_self",
        witnesses_fit_self(&mut tested, copy).err(),
    );

    let lend = ItemId::root("program").child("Lend");
    let parts = items.trait_of(lend).parts().len() as u32;
    let family = (0..parts).find_map(|it| items.family(lend, it));
    let family = family.expect("it has a family").id();
    show(
        "has_required_clauses",
        scratch.has_required_clauses(&mut tested, family).err(),
    );
}

/// A body whose exit has no target.
fn strays(scratch: &mut Scratch, hide: &Hidden, items: &Items) {
    let (local, stray) = (hide.local.as_slice(), stray_exit());
    let (bad, good) = ([(hide.function, &stray)], [(hide.function, &hide.body)]);
    let mut tested = Tested::new(items);

    show(
        "check",
        first(scratch.check(&mut tested, local, &bad).as_slice()),
    );
    show(
        "check of nothing",
        first(scratch.check(&mut tested, local, &[]).as_slice()),
    );

    let open = Hidden::new(items, Lifetime::Inferred);
    for bodies in [&bad, &good] {
        let chosen = scratch.choose_lifetimes(&mut tested, &open.local, bodies, &[open.witness]);
        show("choose_lifetimes", chosen.err());
    }
}

fn made_by_hand(scratch: &mut Scratch, items: &Items) {
    let id = ItemId::root("program").child("hide");
    let drop_trait = items.lang(LangItem::Drop).expect("core has it");
    let mut tested = Tested::new(items);
    for (name, case) in made::CASES {
        for is_good in [false, true] {
            let function = made::body(case, is_good, drop_trait);
            let errors = scratch.check(&mut tested, &[], &[(id, &function)]);
            show(name, first(errors.as_slice()));
        }
    }
}

/// A struct where an impl belongs.
fn wrong_items(scratch: &mut Scratch, hide: &Hidden, items: &Items) {
    let mark = ItemId::root("program").child("Mark");
    let mut tested = Tested::new(items);

    let promises = scratch.check_promises(&mut tested, &hide.local, &[(mark, hide.witness.1)]);
    show("a promise of a struct", first(promises.as_slice()));
    let holder = items.get(mark);
    show(
        "witnesses of a struct",
        witnesses_fit_self(&mut tested, holder).err(),
    );
    show(
        "fields of a struct",
        copies_fields(&mut tested, holder).err(),
    );
}

/// An impl without the one that it hides, and then 48 families deep.
fn families(scratch: &mut Scratch, session: &Session) {
    let (items, program) = (session.items(), ItemId::root("program"));
    let mut fewer = Items::new();
    for item in items.all() {
        let is_for_byte = matches!(item.kind(), ItemKind::Impl(it)
            if item.table().head(it.self_ty()) == Head::Named(program.child("Byte")));
        if !is_for_byte || items.family_of_impl(item).is_none() {
            fewer.insert(item.clone());
        }
    }
    assert!(fewer.close().is_ok());

    for (name, items) in [
        ("lend_byte", &fewer),
        ("lend_byte", items),
        ("lend_deep", items),
    ] {
        let Ok(Some((typed, _))) = session.try_typed_bodies(program.child(name)) else {
            panic!("it has a body");
        };
        let mut functions = Vec::new();
        for (id, body) in typed.bodies() {
            functions.push((*id, body.function()));
        }
        let errors = scratch.check(&mut Tested::new(items), typed.items(), &functions);
        show(name, first(errors.as_slice()));
    }
}

/// A member that the trait lacks, and a header with a bound on a lifetime that its struct lacks.
fn wrong_impls(scratch: &mut Scratch, session: &Session) {
    let (items, program) = (session.items(), ItemId::root("program"));
    let takes = impl_of(items, Some(program.child("Takes")));
    let mut larger = takes.clone();
    larger.set_members(vec![takes.id().child("take"), program.child("lend_byte")]);
    let changed = with_item(items, larger);
    let errors = scratch.check_impl(&mut Tested::new(&changed), takes.id());
    show("a stray member", errors.first().map(|it| it.1));

    let held = items.get(program.child("Held"));
    let mut draft = held.draft();
    draft.set_outlives(vec![Outlives::Lifetime {
        longer: Lifetime::Declared(1),
        shorter: Lifetime::Declared(0),
    }]);
    let changed = with_item(items, held.edited(draft));
    let Ok(Some((typed, _))) = session.try_typed_bodies(takes.id().child("take")) else {
        panic!("it has a body");
    };
    let mut functions = Vec::new();
    for (id, body) in typed.bodies() {
        functions.push((*id, body.function()));
    }
    for items in [&changed, items] {
        let errors = scratch.check(&mut Tested::new(items), typed.items(), &functions);
        show("a stray bound", first(errors.as_slice()));
    }
}

fn with_item(items: &Items, changed: Item) -> Items {
    let mut all = Items::new();
    for item in items.all() {
        if item.id() != changed.id() {
            all.insert(item.clone());
        }
    }
    all.insert(changed);
    assert!(all.close().is_ok());
    all
}

fn stray_exit() -> Function {
    let mut builder = Scribe::new();
    builder.push(Site::at(Span::new(0, 0)), Statement::Exit(0));
    let generics = Generics::new(Vec::new(), Vec::new(), Vec::new(), Vec::new(), 0);
    builder.finish(Interner::new(1).finish(), generics, 0, Ty::from_index(0))
}

/// The program's own impl of this trait.
fn impl_of(items: &Items, wanted: Option<ItemId>) -> &Item {
    let mark = ItemId::root("program").child("Mark");
    for item in items.all() {
        if let ItemKind::Impl(it) = item.kind()
            && let Some(bound) = it.implements()
            && let Head::Bound { trait_id, .. } = item.table().head(bound)
            && Some(trait_id) == wanted
            && item.table().head(it.self_ty()) == Head::Named(mark)
        {
            return item;
        }
    }
    panic!("the program has the impl")
}

fn first(errors: &[(Span, Error)]) -> Option<Error> {
    errors.first().map(|it| it.1)
}

fn show(entry: &str, error: Option<Error>) {
    match error {
        Some(error) => println!("{entry}: {}", error.message()),
        None => println!("{entry}: accepted"),
    }
}
