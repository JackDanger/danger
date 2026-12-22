// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fixture::{accepted, core, core_with, id, resolve};
use expecting::ExpectInItems;
use resolve::{Error, Interface, Loaded};

fn library(text: &str) -> Interface {
    interface_of("a", text)
}

fn interface_of(krate: &str, text: &str) -> Interface {
    Interface::new(&accepted(krate, text, &[core()]), &pool::Pool::new(1))
}

fn above(a: &str, krate: &str, text: &str) -> Interface {
    Interface::new(
        &accepted(krate, text, &[core(), library(a)]),
        &pool::Pool::new(1),
    )
}

#[test]
fn an_interface_reads_back() {
    assert!(Interface::from_bytes(core().to_bytes()).is_ok_and(|it| it.is_same(&core())));
}

#[test]
fn a_file_serves_as_its_interface_does() {
    // Only a library's paths are in columns.
    serves_as_its_interface("a");
    serves_as_its_interface("std");
}

fn serves_as_its_interface(krate: &str) {
    let made = interface_of(
        krate,
        "pub mod m { pub mod inner { pub struct S; impl S { pub fn f(&self) {} } } pub use inner::*; }
         pub trait T { fn g(&self) {} } impl T for m::S {} pub mod p { pub use crate::T as _; }
         mod hidden { pub mod deep { pub struct X; } } pub use hidden::deep::X;
         #[macro_export] macro_rules! make { () => { $crate::m::inner::S }; }",
    );
    let read = Interface::from_bytes(made.to_bytes()).expect("it reads back");
    assert!(read.is_same(&made) && read.names_to_bytes() == made.names_to_bytes());
    for (position, item) in made.items().iter().enumerate() {
        assert!(read.has_path_at(position, item.path().as_str().as_bytes()));
    }
    let user = "use a::p::*; use a::m::*; impl a::T for U {} pub struct U; pub fn h(s: S) {}";
    let user = &user.replace("a::", &format!("{krate}::"));
    let of = |it: Interface| {
        Interface::new(&accepted("b", user, &[core(), it]), &pool::Pool::new(1)).to_bytes()
    };
    assert!(of(read) == of(made));
}

/// Its last packed item is damaged, and it has no checksum yet.
fn damaged_payload(interface: &Interface) -> Vec<u8> {
    let mut file = interface.to_bytes();
    file.truncate(file.len().saturating_sub(8));
    if let Some(last) = file.pop() {
        file.push(last ^ 1);
    }
    file
}

#[test]
fn a_forged_item_reads_as_another_of_its_sort() {
    let interface = library("pub fn f() {} pub fn g() {}");
    assert!(Interface::from_bytes(damaged_payload(&interface)).is_err());

    let forged = encoding::with_checksum(damaged_payload(&interface));
    let Ok(read) = Interface::from_bytes(forged) else {
        panic!("no item is decoded yet")
    };
    assert!(read.unpacked_items().len() == 1 && read.items().len() == 2);
    assert!(!read.is_same(&interface));
    accepted("b", "use a::{f, g};", &[core(), read]);
}

#[test]
fn rebuilding_refuses_an_item_that_is_not_its_ids() {
    let (interface, pool) = (
        library("pub fn zebra() {} pub fn g() {}"),
        pool::Pool::new(1),
    );
    let rebuilds = |payload: Vec<u8>| {
        let read = Interface::from_bytes(encoding::with_checksum(payload));
        read.is_ok_and(|it| it.rebuilt(&pool).is_some())
    };
    let file = interface.to_bytes();
    let payload = &file[..file.len() - 8];
    assert!(rebuilds(payload.to_vec()) && !rebuilds(damaged_payload(&interface)));

    // The items come last.
    let mut renamed = payload.to_vec();
    let at = payload.windows(5).rposition(|it| it == b"zebra");
    renamed[at.unwrap_or(0)] = b'c';
    let read = Interface::from_bytes(encoding::with_checksum(renamed.clone()));
    assert!(read.is_ok_and(|it| it.items().iter().any(|it| it.path().as_str() == "a::cebra")));
    assert!(!rebuilds(renamed));
}

/// That makes keys out of order, starts past the end, positions past the ids, and short columns.
#[test]
fn any_forged_byte_is_refused_or_harmless() {
    forge_each_byte("a");
    forge_each_byte("std");
}

fn forge_each_byte(krate: &str) {
    let file = interface_of(
        krate,
        "pub mod m { pub struct S; impl S { pub fn f() {} } } pub use m::*;
         pub trait T { fn g(&self); } impl T for S { fn g(&self) {} }",
    )
    .to_bytes();
    let (payload, core) = (&file[..file.len() - 8], core());
    let text = "use a::*; fn f<A: T>(it: &a::m::S, other: S) {} impl T for u8 { fn g(&self) {} }";
    let text = &text.replace("a::", &format!("{krate}::"));
    let (mut refused, mut read) = (0usize, 0usize);
    for at in 0..payload.len() {
        for change in [1, 0xff] {
            let mut forged = payload.to_vec();
            forged[at] = forged[at].wrapping_add(change);
            let Ok(it) = Interface::from_bytes(encoding::with_checksum(forged)) else {
                refused += 1;
                continue;
            };
            resolve("b", text, &[core.clone(), it.clone()]);
            read += it.items().len().min(1) + it.to_bytes().len().min(1);
        }
    }
    assert!(refused > 0 && read > 0);
}

#[test]
fn a_types_bounds_show_without_its_private_fields() {
    let bounded = library("pub struct S<T> where T: Drop { p: u8, pub t: T }");
    assert!(bounded.is_same(&library(
        "pub struct S<T> where T: Drop { p: (u16, u32), pub t: T }"
    )));
    assert!(!bounded.is_same(&library(
        "pub struct S<T> where T: Clone { p: u8, pub t: T }"
    )));
}

#[test]
fn private_changes_do_not_show() {
    let before = library(
        "pub struct S { x: u8, pub y: bool } impl S { pub fn f() {} } pub fn g() {}",
    );
    let after = library(
        "pub fn g() { 1; } struct P; trait T {} impl T for S {}
         pub struct S { p: P, x: u16, pub y: bool } impl S { fn h() {} pub fn f() {} }",
    );
    assert!(before.to_bytes() == after.to_bytes());
}

#[test]
fn losing_a_marker_shows() {
    assert!(!library("pub struct S(u8);").is_same(&library("pub struct S(*mut u8);")));
}

#[test]
fn a_marker_passes_through_another_crates_borrowing_type() {
    let dependencies = [core(), library("pub struct R<'a, T>(&'a T);")];
    let app = accepted("app", "struct S<'a>(a::R<'a, u8>);", &dependencies);
    assert!(
        app.items()
            .definition(id("app::S"))
            .marker_conditions(id("core::Send"))
            .is_some()
    );
}

#[test]
fn only_what_is_reached_is_copied() {
    let before = above("pub struct S;", "b", "pub use a::S;");
    assert!(before.is_same(&above("pub struct S; pub fn f() {}", "b", "pub use a::S;")));
}

#[test]
fn an_impl_is_known_when_its_type_and_trait_come_apart() {
    let a = "pub struct S; pub trait T {} impl T for S {} impl T for u8 {}";
    let app = accepted(
        "app",
        "",
        &[
            core(),
            above(a, "b", "pub use a::S;"),
            above(a, "c", "pub use a::T;"),
        ],
    );
    assert!(app.items().find(id("a::impl-T-for-S")).is_some());
    assert!(app.items().find(id("a::impl-T-for-u8")).is_some());
}

fn shows(interface: &Interface, path: &str) -> bool {
    interface.ids().contains(&id(path))
}

#[test]
fn an_impl_brings_the_arguments_that_its_users_infer() {
    let of_trait = library("mod m { pub struct M; } pub trait T<A> {} impl T<m::M> for u8 {}");
    assert!(shows(&of_trait, "a::m::M"));

    let inherent = library("mod m { pub struct M; } pub struct S<A>(A); impl S<m::M> {}");
    assert!(shows(&inherent, "a::m::M"));

    let a = "pub struct M; pub trait T<A> {} impl T<M> for u8 {}";
    assert!(shows(&above(a, "b", "pub use a::T;"), "a::M"));
}

#[test]
fn an_inherent_impl_with_a_private_argument_stays_hidden() {
    let interface = library("struct P; pub struct S<A>(A); impl S<P> { pub fn f() {} }");
    assert!(!shows(&interface, "a::P"));
}

#[test]
fn a_named_impl_brings_its_hidden_impls() {
    let a = "pub trait L { type I<'x>; }";
    let b = above(
        a,
        "b",
        "pub use a::L; pub impl L for u8 as N { type I<'x> = u8; }",
    );
    let c = accepted("c", "pub use b::{L, N};", &[core(), b]);

    let dependencies = [core(), Interface::new(&c, &pool::Pool::new(1))];
    let app = accepted(
        "app",
        "fn f(x: <c::N as c::L>::I<'static>) {}",
        &dependencies,
    );
    assert!(types::ClosedItems::new(app.items()).is_ok());
    assert!(
        app.items()
            .find(id("b::impl-L-for-u8-as-N::I-bounds"))
            .is_some()
    );
}

#[test]
fn a_private_supertrait_seals_a_trait() {
    let sealed = "mod m { pub trait S {} impl S for u8 {} } pub trait T: m::S {}";
    let named = "impl a::T for u8 as N {}";
    let (_definitions, errors) = resolve("app", named, &[core(), library(sealed)]);
    assert_eq!(errors.first().map(|it| it.error), Some(Error::SealedTrait));
    accepted(
        "app",
        named,
        &[core(), library(&format!("{sealed} pub use m::S;"))],
    );
}

#[test]
fn a_stale_copy_is_refused() {
    let dependencies = [
        library("pub struct S(pub u8);"),
        above("pub struct S;", "b", "pub use a::S;"),
    ];
    let (_definitions, errors) = resolve("app", "", &dependencies);
    assert_eq!(
        errors.first().map(|it| it.error),
        Some(Error::StaleInterface)
    );
}

fn error_above(dependencies: &[Interface]) -> Option<Error> {
    let (_definitions, errors) = resolve("app", "", dependencies);
    errors.first().map(|it| it.error)
}

#[test]
fn a_librarys_module_with_another_roots_id() {
    let as_app = library("pub mod z5nza2vQRhypx3 { pub type u64 = u8; }");
    assert_eq!(error_above(&[core(), as_app]), Some(Error::IdCollision));

    let as_b = library("pub fn g() {} pub mod zic8WY1iK6KJ6 { pub use crate::g as f; }");
    let dependencies = [core(), as_b, above("", "b", "pub fn f() {}")];
    assert_eq!(error_above(&dependencies), Some(Error::IdCollision));
}

#[test]
fn a_field_of_a_damaged_type_blames_its_interface() {
    let mut low = accepted("low", "pub struct Odd<T>(pub T);", &[core()]);
    if let Some(item) = low.items_mut().find_mut(crate::fixture::id("low::Odd")) {
        item.set_variances(Vec::new());
    }

    let dependencies = [core(), Interface::new(&low, &pool::Pool::new(1))];
    let (_definitions, errors) = crate::fixture::resolve(
        "app",
        "struct S<T>(low::Odd<T>);",
        &dependencies,
    );
    assert!(matches!(errors.first(), Some(it) if it.error == resolve::Error::DamagedInterface));
}

/// As a file has it, which gives it a checksum.
fn std_with(text: &str) -> Interface {
    let interface = Interface::new(&accepted("std", text, &[core()]), &pool::Pool::new(1));
    let Ok(read) = Interface::from_bytes(interface.to_bytes()) else {
        panic!("the interface reads back")
    };
    read
}

fn beside_std(text: &str) -> Interface {
    let given = [core(), std_with("pub struct S;")];
    Interface::beside(&accepted("b", text, &given), &given, &pool::Pool::new(1))
}

fn error_loading(dependencies: &[Interface]) -> Option<Error> {
    let (_definitions, errors) = resolve("app", "", dependencies);
    errors.first().map(|it| it.error)
}

#[test]
fn an_interface_that_mentions_std_needs_the_same_std() {
    let user = beside_std("pub fn f(it: &std::S) {}");
    let (same, other) = (std_with("pub struct S;"), std_with("pub struct S(pub u8);"));
    assert_eq!(error_loading(&[core(), same, user.clone()]), None);
    assert_eq!(
        error_loading(&[core(), other, user.clone()]),
        Some(Error::OtherStd)
    );
    assert_eq!(error_loading(&[core(), user]), Some(Error::OtherStd));
}

fn as_file(interface: &Interface) -> Interface {
    Interface::from_bytes(interface.to_bytes()).unwrap_or_else(|_| panic!("it reads back"))
}

const OPTION: &str = "pub mod option { pub enum Option { None } }";

/// It leaves out the items of that `core`, if that is from a file.
fn over(core: &Interface, krate: &str, text: &str) -> Interface {
    let given = [core.clone()];
    Interface::beside(&accepted(krate, text, &given), &given, &pool::Pool::new(1))
}

#[test]
fn a_std_needs_the_core_that_it_was_built_over() {
    let (core, rebuilt) = (
        as_file(&core_with(OPTION)),
        as_file(&core_with("pub struct New;")),
    );
    let std = as_file(&over(&core, "std", "pub use core::option::Option;"));
    assert!(Loaded::new(&[core, std.clone()]).is_some());
    assert!(Loaded::new(&[rebuilt.clone(), std.clone()]).is_none());
    assert_eq!(error_loading(&[rebuilt, std]), Some(Error::OtherCore));
}

#[test]
fn files_and_their_sources_load_alike() {
    let (source, file) = (core_with(OPTION), as_file(&core_with(OPTION)));
    let text = "pub use core::option::Option; pub struct S(pub Option);";
    let (copying, omitting) = (over(&source, "std", text), over(&file, "std", text));
    let mut shown = Vec::new();
    for given in [
        [source.clone(), copying.clone()],
        [source, as_file(&copying)],
        [file.clone(), as_file(&copying)],
        [file.clone(), omitting.clone()],
        [file, as_file(&omitting)],
    ] {
        let user = accepted("b", "pub fn f(it: &std::S, other: &std::Option) {}", &given);
        shown.push(Interface::new(&user, &pool::Pool::new(1)));
        assert!(Loaded::new(&given).is_some());
    }
    assert!(shown.iter().all(|it| it.is_same(&shown[0])));
}

fn loads_beside(std: &str, low: &str) -> bool {
    let core = as_file(&core());
    let (std, low) = (over(&core, "std", std), over(&core, "low", low));
    Loaded::new(&[core, as_file(&std), as_file(&low)]).is_some()
}

/// The name has the id of `std::m`.
#[test]
fn a_third_library_may_not_share_an_id_with_the_files() {
    let (module, item) = (
        "mod m { pub struct S; } pub use m::S;",
        "trait m {} pub trait Open: m {}",
    );
    let as_module = "mod xlelnfafxPzGYy3 { pub struct T; } pub use xlelnfafxPzGYy3::T;";
    for std in [module, item] {
        assert!(loads_beside(std, "pub struct Plain;"));
        assert!(!loads_beside(std, "pub struct xlelnfafxPzGYy3;"));
        assert!(!loads_beside(std, as_module));
    }
}

#[test]
fn a_crate_of_macros_alone_loads_from_its_file() {
    let core = as_file(&core());
    let text = "#[macro_export] macro_rules! unit { ($it:ident) => { struct $it; } }";
    let given = [core.clone(), as_file(&over(&core, "a", text))];
    assert!(Loaded::new(&given).is_some());
    assert_eq!(given[1].macros().len(), 1);
    accepted("b", "use a::unit;", &given);
    assert!(!resolve("b", "use a::other;", &given).1.is_empty());
}

/// It is forged to say that it leaves out the items of that `core`.
fn claiming(interface: &Interface, core: &Interface) -> Interface {
    let (file, sum) = (
        interface.to_bytes(),
        core.checksum().unwrap_or(0).to_le_bytes(),
    );
    for at in 0..file.len() - 8 {
        let parts = [&file[..at], &[1], &sum, &file[at + 1..file.len() - 8]];
        if let Ok(it) = Interface::from_bytes(encoding::with_checksum(parts.concat()))
            && error_loading(&[it.clone()]) == Some(Error::OtherCore)
        {
            return it;
        }
    }
    panic!("it names no core yet")
}

fn rebuilt(interface: &Interface) -> Interface {
    let again = as_file(interface).rebuilt(&pool::Pool::new(1));
    again.unwrap_or_else(|| panic!("its items decode"))
}

/// The two modules have one id, which the second's table of paths hides.
#[test]
fn rebuilt_files_have_their_paths_compared() {
    let core = core_with("pub mod zkWeq3dhYkdy {}");
    let std = over(
        &core_with(""),
        "std",
        "mod zl6DDDudcKha { pub struct S; } pub use zl6DDDudcKha::S;",
    );
    let mut file = claiming(&std, &as_file(&core)).to_bytes();
    file.truncate(file.len() - 8);
    let own = id("std::zl6DDDudcKha").to_bits().to_le_bytes();
    let at = file.windows(8).rposition(|it| it == own);
    file[at.unwrap_or(0)] ^= 1;
    let Ok(std) = Interface::from_bytes(encoding::with_checksum(file)) else {
        panic!("it has a checksum")
    };
    let std = std.rebuilt(&pool::Pool::new(1));
    let given = [rebuilt(&core), std.expect("its item decodes")];
    assert!(Loaded::new(&given).is_none());
    assert_eq!(error_loading(&given), Some(Error::IdCollision));
}

#[test]
fn rebuilt_files_have_their_copies_compared() {
    let (old, new) = (
        core_with(OPTION),
        core_with(&OPTION.replace("None", "None, Some")),
    );
    let text = "pub use core::option::Option;";
    let copying = Interface::new(&accepted("std", text, &[old]), &pool::Pool::new(1));
    let forged = claiming(&copying, &as_file(&new));
    let given = [rebuilt(&new), rebuilt(&forged)];
    assert!(Loaded::new(&given).is_none());
    assert_eq!(error_loading(&given), Some(Error::StaleInterface));
}

/// Many alike items are packed against each other, and a lone copy isn't.
#[test]
fn a_plain_copy_is_compared_with_a_spliced_item() {
    let alike = |last: &str| {
        let mut text = String::from("pub mod m {");
        for name in ["A", "B", "C", "D"] {
            text.push_str(
                &format!("pub struct {name} {{ pub first: u8, pub second: u16, pub {last}: u32 }}"),
            );
        }
        core_with(&(text + "}"))
    };
    let user = accepted("b", "pub use core::m::D;", &[alike("third")]);
    let copy = as_file(&Interface::new(&user, &pool::Pool::new(1)));
    for (last, agrees) in [("third", true), ("other", false)] {
        let core = as_file(&alike(last));
        let std = as_file(&over(&core, "std", "pub struct S;"));
        assert_eq!(Loaded::new(&[core, std, copy.clone()]).is_some(), agrees);
    }
}

#[test]
fn a_private_use_of_std_needs_none() {
    let user = beside_std("fn f(it: &std::S) {} pub fn g() {}");
    assert_eq!(error_loading(&[core(), user]), None);
}

#[test]
fn a_listed_private_field_stays_private() {
    let low = accepted("low", "pub struct S(u8);", &[core()]);
    let item = low
        .items()
        .find(crate::fixture::id("low::S"))
        .expect("it is defined");
    assert!(!has_public_field(&item.pruned(types::Kept::AllAsHidden)));
}

fn has_public_field(item: &types::Item) -> bool {
    let types::ItemKind::Type(it) = item.kind() else {
        panic!("it is a type");
    };
    let variant = it.variants().first().expect("it is listed");
    variant.fields().first().expect("it is listed").is_public()
}

#[test]
fn an_interface_stops_at_a_given_module_or_macro() {
    let passing = |a: &Interface| {
        let text = "pub use a::{build, tools}; pub use c::shed; pub struct Own;";
        let c = interface_of("c", "pub mod shed { pub struct Rake; }");
        let b = accepted("b", text, &[core(), a.clone(), c]);
        Interface::beside(&b, &[core(), a.clone()], &pool::Pool::new(1))
    };
    let text = "pub mod tools { pub struct Saw; } pub struct Plank;
        #[macro_export] macro_rules! build { () => { $crate::Plank }; }";
    let a = library(text);
    let b = passing(&a);
    assert!(b.macros().is_empty() && !shows(&b, "a::tools::Saw") && !shows(&b, "a::Plank"));
    assert!(shows(&b, "b::Own") && shows(&b, "c::shed::Rake"));

    // It has none of the names behind them either.
    assert!(b.is_same(&passing(&library(&text.replace("Saw", "Drill")))));
    assert!(b.is_same(&passing(&library(&text.replace("Plank", "Board")))));

    let user = "use b::build; fn f(saw: b::tools::Saw, rake: b::shed::Rake, own: b::Own) {}";
    accepted("app", user, &[core(), a, b]);
}
