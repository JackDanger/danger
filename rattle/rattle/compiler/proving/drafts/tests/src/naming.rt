// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use drafts::Origin::{OwnTrait, Reached, Written};
use drafts::{Naming, Origin, numbered};

/// A binder's stem, its origin and its record. `@` is the name of the first binder.
type Binder = (&'static str, Origin, u64);

fn names(header: &[Binder]) -> String {
    let mut naming = Naming::new();
    loop {
        let mut found: Vec<String> = Vec::new();
        for &(stem, origin, record) in header {
            let stem = stem.replace("@", found.first().map_or("", |it| it.as_str()));
            let (mut unused, mut number) = (stem.clone(), 1usize);
            while found.contains(&unused) || naming.sets_aside(&unused) {
                number = number.saturating_add(1);
                unused = numbered(&stem, number);
            }
            let name = naming.chosen().unwrap_or(unused);
            naming.add(stem, name.clone(), origin);
            naming.set_record(&name, record);
            found.push(name);
        }
        match naming.end_header() {
            Some(next) => naming = next,
            None => return found.join(" "),
        }
    }
}

#[test]
fn the_one_written_bound_has_the_name() {
    let header = [
        ("T-A", Reached, 0),
        ("T-A", Written, 1),
        ("T-A", Reached, 2),
    ];
    assert_eq!(names(&header), "T-A-2 T-A T-A-3");
}

#[test]
fn otherwise_none_has_it() {
    assert_eq!(
        names(&[("T-A", Reached, 0), ("T-A", Reached, 1)]),
        "T-A-2 T-A-3"
    );
    let header = [
        ("T-A", Reached, 0),
        ("T-A", Written, 1),
        ("T-A", Written, 2),
    ];
    assert_eq!(names(&header), "T-A-4 T-A-2 T-A-3");
}

#[test]
fn routes_to_one_record_count_once() {
    assert_eq!(
        names(&[("T-A", Reached, 0), ("T-A", Written, 0)]),
        "T-A T-A-2"
    );
    let header = [
        ("T-A", Reached, 0),
        ("T-A", Reached, 1),
        ("T-A", Written, 1),
    ];
    assert_eq!(names(&header), "T-A-2 T-A T-A-3");
}

#[test]
fn a_bound_follows_its_type() {
    let header = [
        ("T-Out", Reached, 0),
        ("@-A", Reached, 1),
        ("@-A", Reached, 2),
        ("T-Out", Reached, 3),
    ];
    assert_eq!(names(&header), "T-Out-2 T-Out-2-A-2 T-Out-2-A-3 T-Out-3");
}

#[test]
fn a_trait_keeps_its_own_name() {
    let header = [
        ("Self-A", Reached, 0),
        ("Self-A", OwnTrait, 1),
        ("Self-A", Written, 2),
    ];
    assert_eq!(names(&header), "Self-A-3 Self-A Self-A-2");
}
