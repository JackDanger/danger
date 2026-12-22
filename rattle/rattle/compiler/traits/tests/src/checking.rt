// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fixture::app;
use traits::{Error, Impls, check_item};
use types::Inference;

fn first_error(text: &str) -> Option<Error> {
    let definitions = app(text);
    let impls = Impls::new(definitions.items());
    for item in definitions.items().all() {
        let id = item.path().id();
        if definitions.is_local(id)
            && let Err((_, error)) = check_item(
                definitions.items(),
                &impls,
                &mut Inference::new(),
                id,
            )
        {
            return Some(error);
        }
    }
    None
}

/// Whether `ty: bound` holds under these generics, which is whether a subtrait can be implemented.
fn holds(items: &str, generics: &str, ty: &str, bound: &str) -> bool {
    let error = first_error(&format!(
        "{items} trait Probe: {bound} {{}} impl{generics} Probe for {ty} {{}}"
    ));
    assert!(matches!(error, None | Some(Error::UnmetBound(_))));
    error.is_none()
}

fn gives_up(items: &str, ty: &str) -> bool {
    let error = first_error(&format!(
        "{items} trait Probe: A {{}} impl Probe for {ty} {{}}"
    ));
    matches!(error, Some(Error::Reached(_)))
}

#[test]
fn types_are_linear_unless_they_are_copy_or_drop() {
    let items = "struct Linear; struct Plain; impl Copy for Plain {} impl Clone for Plain {}";
    assert!(holds(
        items,
        "<'a>",
        "(Plain, &'a mut Linear, [Box<u8>; 2])",
        "Drop"
    ));
    assert!(holds(items, "<T: Copy>", "Box<T>", "Drop"));
    assert!(!holds(items, "<T>", "Box<T>", "Drop"));
    assert!(!holds(items, "", "(u8, Linear)", "Drop"));
    assert!(!holds(items, "<'a>", "(u8, &'a mut u8)", "Copy"));
}

#[test]
fn a_copy_type_is_clone() {
    assert!(holds("", "<T: Copy>", "Box<(T, u8)>", "Clone"));
    assert!(!holds("struct Linear;", "", "Box<Linear>", "Clone"));
}

#[test]
fn a_recursive_type_is_send_and_drops() {
    let items = "#[derive(Drop)] enum List<T> { Nil, Cons(T, Box<List<T>>) }";
    assert!(holds(items, "", "List<u8>", "Send + Drop"));
    assert!(!holds(items, "", "List<*const u8>", "Send"));
}

#[test]
fn sending_a_shared_reference_needs_sync() {
    assert!(holds("", "<'a, T: Sync>", "&'a T", "Send"));
    assert!(!holds("", "<'a, T: Send>", "&'a T", "Send"));
}

#[test]
fn a_dyn_has_only_what_it_lists() {
    assert!(holds(
        "trait Job {}",
        "",
        "Box<dyn Job + Drop + Send>",
        "Drop + Send"
    ));
    assert!(!holds("trait Job {}", "", "Box<dyn Job + Send>", "Drop"));
    assert!(!holds("trait Job {}", "", "Box<dyn Job + Drop>", "Send"));
}

#[test]
fn a_function_pointer_is_called_at_its_signature() {
    assert!(holds("", "", "fn(&u8) -> bool", "FnOnce(&u8) -> bool"));
    assert!(holds("", "", "fn()", "FnOnce()"));
    assert!(!holds("", "", "fn(&u8) -> bool", "FnOnce(&u8) -> u8"));
    assert!(!holds("", "", "unsafe fn()", "FnOnce()"));
}

#[test]
fn an_fn_is_fn_once_if_it_drops() {
    assert!(holds("", "<G: Fn(u8) -> bool>", "G", "FnMut(u8) -> bool"));
    assert!(holds(
        "",
        "<G: Fn(u8) -> bool + Drop>",
        "G",
        "FnOnce(u8) -> bool"
    ));
    assert!(!holds("", "<G: Fn(u8) -> bool>", "G", "FnOnce(u8) -> bool"));
}

#[test]
fn a_bound_that_doubles_fails() {
    assert!(gives_up(
        "trait A {} impl<T> A for Box<T> where Box<(T, T)>: A {}",
        "Box<u8>"
    ));
}

#[test]
fn bounds_imply_supertraits_and_the_bounds_of_associated_types() {
    let items = "
        trait Base {} trait Sub: Base {} trait Source { type Item: Sub; }
        trait Goal {} impl<S: Source<Item = I>, I: Base> Goal for Box<S> {}
    ";
    assert!(holds(items, "<T: Sub>", "T", "Base"));
    assert!(holds(items, "<T: Source>", "Box<T>", "Goal"));
    assert!(!holds(items, "<T: Base>", "T", "Sub"));
}

#[test]
fn a_bound_cannot_justify_itself() {
    assert!(!holds(
        "trait A {} struct S; impl A for S where S: A {}",
        "",
        "S",
        "A"
    ));
    assert!(gives_up(
        "trait A {} impl<T> A for T where Box<T>: A {}",
        "u8"
    ));

    let text = "trait A { type X: Copy; } struct S; impl A for S where S: A { type X = Box<u8>; }";
    assert!(matches!(first_error(text), Some(Error::UnmetBound(_))));
}

#[test]
fn impls_may_not_overlap() {
    assert_eq!(
        first_error("trait A<T> {} impl A<u8> for bool {} impl A<i8> for bool {}"),
        None
    );
    assert!(matches!(
        first_error("trait A {} impl<T> A for (T, u8) {} impl<T> A for (u8, T) {}"),
        Some(Error::Overlap(_))
    ));
    assert!(matches!(
        first_error("trait A {} impl A for u8 {} impl A for u8 {}"),
        Some(Error::Overlap(_))
    ));
    assert_eq!(
        first_error("trait A {} struct S; impl<T: Copy> A for T {} impl A for S {}"),
        None
    );
    assert!(matches!(
        first_error("trait A {} impl<T: Copy> A for T {} impl<T> A for &mut T {}"),
        Some(Error::Overlap(_))
    ));
}

#[test]
fn a_header_decides_every_parameter() {
    assert_eq!(
        first_error("trait A {} impl<F: FnOnce() -> R, R> A for F {}"),
        None
    );
    assert_eq!(
        first_error("trait A {} impl<T> A for u8 {}"),
        Some(Error::UnconstrainedParameter(0))
    );
}

#[test]
fn copy_and_derived_drop_need_every_field() {
    let lacks = Some(Error::FieldLacksTrait {
        variant: 0,
        field: 1,
    });
    assert_eq!(
        first_error("struct S<T>(u8, T); impl<T> Copy for S<T> {}"),
        lacks
    );
    assert_eq!(
        first_error("struct Linear; #[derive(Drop)] struct S(u8, Linear);"),
        lacks
    );
    assert_eq!(
        first_error("struct S; impl Copy for S {} impl Drop for S { fn drop(&mut self) {} }"),
        Some(Error::CopyWithDrop)
    );
}

fn member_error(members: &str) -> Option<Error> {
    let declared =
        "trait A { type X; fn get<T: Copy>(&self, key: T) -> Self::X; fn other(&self) {} }";
    first_error(&format!(
        "{declared} impl<V> A for Box<V> {{ type X = V; {members} }}"
    ))
}

#[test]
fn methods_match_their_trait() {
    assert_eq!(
        member_error("fn get<K: Copy>(&self, key: K) -> V { loop {} }"),
        None
    );
    assert!(matches!(member_error(""), Some(Error::MissingMethod(_))));

    for wrong in [
        "fn get<K: Copy>(&self, key: K) -> K { loop {} }",
        "fn get<K: Send>(&self, key: K) -> V { loop {} }",
        "fn get<K: Copy + Send>(&self, key: K) -> V { loop {} }",
        "fn get<K: Copy>(&mut self, key: K) -> V { loop {} }",
    ] {
        assert!(matches!(
            member_error(wrong),
            Some(Error::SignatureMismatch(_))
        ));
    }
}
