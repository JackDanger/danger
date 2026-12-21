// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a session warns of in a native extension, in words and as data ([`native_warning_text`], [`native_warnings_json`];
//! docs/native-extensions.md, "The warning"). The warnings are written out here. That the walk makes them is held by
//! a test outside this crate.

use crate::report::{native_warning_text, native_warnings_json};
use crate::session::native_walk::{Met, NativeWarning};
use serde_json::json;

const BODY: &str = "Prim.Native.Nat.◌+◌.@unfolding";

/// A warning about `nat`'s sum.
fn of_the_sum(met: Met, through: &[&str]) -> NativeWarning {
    NativeWarning {
        extension: "nat",
        operation: "Prim.Native.Nat.◌+◌".into(),
        met,
        through: through.iter().map(|name| (*name).into()).collect(),
    }
}

/// One of each kind.
fn one_of_each() -> [NativeWarning; 5] {
    let name = |name: &str| name.into();
    [
        of_the_sum(
            Met::Assumed {
                name: name("Prim.Native.Nat.given"),
            },
            &[BODY],
        ),
        of_the_sum(
            Met::Abstract {
                name: name("Prim.Native.Nat.hidden"),
            },
            &[BODY, "Prim.Native.Nat.deep"],
        ),
        of_the_sum(Met::Symbol { name: name("υg") }, &[]),
        of_the_sum(
            Met::OpenedOutside {
                by: vec![name("Prim.Native.Nat.◌+◌"), name("Prim.Native.Nat.twice")],
            },
            &[],
        ),
        of_the_sum(Met::NotAbstract, &[]),
    ]
}

#[test]
fn each_kind_in_words() {
    let said = one_of_each().map(|w| native_warning_text(&w));
    assert_eq!(
        said,
        [
            "native extension `nat`, operation `Prim.Native.Nat.◌+◌`: at literals antt takes the extension's answer and does not compare it with the operation's definition, which may get stuck there: through `Prim.Native.Nat.◌+◌.@unfolding` it reaches `Prim.Native.Nat.given`, which has no body: it is an axiom, or has holes. Where the operation is unfolded, equality may then fail to be transitive, and a term may lose its type as it computes (antt's docs/native-extensions.md, duty 7). Define `Prim.Native.Nat.given`, or write the operation without it.",
            "native extension `nat`, operation `Prim.Native.Nat.◌+◌`: at literals antt takes the extension's answer and does not compare it with the operation's definition, which may get stuck there: through `Prim.Native.Nat.◌+◌.@unfolding`, `Prim.Native.Nat.deep` it reaches `Prim.Native.Nat.hidden`, which is abstract and which the operation does not unfold. Where the operation is unfolded, equality may then fail to be transitive, and a term may lose its type as it computes (antt's docs/native-extensions.md, duty 7). Mark `Prim.Native.Nat.hidden` `abbrev`, or name it on the operation's `unfolding` line, or write the operation without it.",
            "native extension `nat`, operation `Prim.Native.Nat.◌+◌`: at literals antt takes the extension's answer and does not compare it with the operation's definition, which may get stuck there: it reaches `υg`, a proposition symbol that does not hold where the operation is unfolded. Where the operation is unfolded, equality may then fail to be transitive, and a term may lose its type as it computes (antt's docs/native-extensions.md, duty 7). Take the symbol out of the definition, or seal the operation under it too.",
            "native extension `nat`, operation `Prim.Native.Nat.◌+◌`: a text outside the extension's module can unfold the operation, by an `unfolding` line that names `Prim.Native.Nat.◌+◌`, `Prim.Native.Nat.twice`. By itself this breaks nothing. It means that, if the operation's definition ever gets stuck, equality fails to be transitive in users' files and not only in the extension's module (antt's docs/native-extensions.md, duty 8). Take `unfoldable` off, and export lemmas.",
            "native extension `nat`, operation `Prim.Native.Nat.◌+◌`: the operation is not abstract, so it equals its definition in every file. By itself this breaks nothing. It means that, if the operation's definition ever gets stuck, equality fails to be transitive in users' files and not only in the extension's module (antt's docs/native-extensions.md, duty 8). Take `abbrev` off the operation, and export lemmas.",
        ]
    );
}

/// `met` is there for the three kinds in which the definition reaches something, `by` for the one that names who opens the operation.
#[test]
fn each_kind_as_data() {
    let all = one_of_each();
    let entry = |at: usize, kind: &str, through: &[&str]| {
        json!({
            "kind": kind,
            "extension": "nat",
            "operation": "Prim.Native.Nat.◌+◌",
            "through": through,
            "message": native_warning_text(&all[at]),
        })
    };
    let with = |mut entry: serde_json::Value, key: &str, value: serde_json::Value| {
        entry[key] = value;
        entry
    };
    assert_eq!(
        native_warnings_json(&all),
        json!([
            with(
                entry(0, "Assumed", &[BODY]),
                "met",
                json!("Prim.Native.Nat.given")
            ),
            with(
                entry(1, "Abstract", &[BODY, "Prim.Native.Nat.deep"]),
                "met",
                json!("Prim.Native.Nat.hidden")
            ),
            with(entry(2, "Symbol", &[]), "met", json!("υg")),
            with(
                entry(3, "OpenedOutside", &[]),
                "by",
                json!(["Prim.Native.Nat.◌+◌", "Prim.Native.Nat.twice"])
            ),
            entry(4, "NotAbstract", &[]),
        ])
    );
    assert_eq!(native_warnings_json(&[]), json!([]));
}
