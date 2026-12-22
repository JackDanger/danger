// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each name that starts with `z` was chosen to have the id of another path.

use crate::fixture::{accepted, core, resolve};
use pool::Pool;
use resolve::{Error, Interface};

const LIBRARY: &str = "
    pub mod a {}
    pub fn f() {}
    #[macro_export] macro_rules! one { () => {} }
    mod private { pub struct S; }
    pub use private::S;
";

fn interface(krate: &str, text: &str) -> Interface {
    Interface::new(&accepted(krate, text, &[core()]), &Pool::new(1))
}

fn error_beside(other: &str, text: &str) -> Option<Error> {
    let dependencies = [core(), interface("lib", LIBRARY), interface("other", other)];
    let (_, errors) = resolve("app", text, &dependencies);
    errors.first().map(|it| it.error)
}

fn collides(text: &str) -> bool {
    error_beside("", text) == Some(Error::IdCollision)
}

#[test]
fn no_two_paths_in_a_crate_share_an_id() {
    assert!(collides("mod a {} mod b { mod z2mo3xrj4bLjHC {} }"));
    assert!(collides("mod a {} mod b { enum z2mo3xrj4bLjHC {} }"));
    assert!(collides("fn f() { fn g() {} } mod zdmbaujn4mBGq {}"));
    assert!(collides("fn f() {} enum f {} mod zxwyuaaQB0CRDip {}"));
    assert!(collides(
        "macro_rules! one { () => {} } mod b { macro_rules! z32wm5Gj_atOhm { () => {} } }"
    ));
}

#[test]
fn no_other_error_hides_a_collision() {
    assert!(collides(
        "fn zfatbaatu8Ykg9R() {} enum zfatbaatu8Ykg9R { X } enum a { X }"
    ));
    assert!(collides(
        "fn zfatbaatu8Ykg9R() {} enum zfatbaatu8Ykg9R { X } mod a { fn X() {} }"
    ));
    assert!(collides(
        "trait z8xutxbzBP6V6 {} trait T {} impl T for u8 {} fn f() -> impl T { 0u8 }"
    ));
}

#[test]
fn the_empty_path_and_main_keep_their_ids() {
    assert!(collides("mod z1mknC8rz5lXW9 {}"));
    assert!(collides("fn z3c2eY1Z37E559() {}"));
}

#[test]
fn a_variant_does_not_take_the_key_of_a_generic_parameter() {
    assert!(collides("enum E { zec1V49njz_61 } fn f<N>() { fn g() {} }"));
}

#[test]
fn a_dependency_keeps_its_ids() {
    assert!(collides("mod z1ye4u4ml981eY {}"));
    assert!(collides("trait z2bpc3JDo0iNKL {}"));
    assert!(collides("macro_rules! zolh8H8xq61pi { () => {} }"));
    assert_eq!(
        error_beside("", "use z2ccyqyTS3MsZ::f;"),
        Some(Error::UnknownName)
    );
}

#[test]
fn crates_that_do_not_know_each_other_keep_theirs() {
    let collision = Some(Error::IdCollision);
    assert_eq!(error_beside("pub mod z351zm9d26mTJ {}", ""), collision);
    assert_eq!(error_beside("pub trait ze9ihx0mt83xv {}", ""), collision);
    assert_eq!(
        error_beside("pub fn g() {} pub use g as ze9ihx0mt83xv;", ""),
        collision
    );
}

#[test]
fn an_edit_to_a_dependency_can_add_a_module_unless_it_collides() {
    let old = [core(), interface("lib", LIBRARY), interface("other", "")];
    for &(text, is_distinct) in &[("pub mod b {}", true), ("pub mod z351zm9d26mTJ {}", false)] {
        let new = [old[0].clone(), old[1].clone(), interface("other", text)];
        let changes = accepted("app", "", &old).update_dependencies(&old, &new);
        assert_eq!(changes.is_some(), is_distinct);
    }
}
