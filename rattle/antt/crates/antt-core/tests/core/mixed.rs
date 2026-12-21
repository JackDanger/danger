// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The shape that four faults of the cache share: sound files of two states of one project, over which a false statement passed.

use super::*;

const BASE: &str = r#"data "l.Base.N" : Type 0 where
  "l.Base.z" : "l.Base.N"
  "l.Base.s" : "l.Base.N" → "l.Base.N"

"l.Base.IsZ" : "l.Base.N" → Type 0
"l.Base.IsZ" = elim "l.Base.N" {1} (λ n. Type 0) {} (λ n h. "Prim.⊥")

"l.Base.NotZ" : "l.Base.N" → Type 0
"l.Base.NotZ" = elim "l.Base.N" {1} (λ n. Type 0) "Prim.⊥" (λ n h. {})

"l.Base.apart" : (n : "l.Base.N") → "l.Base.IsZ" n → "l.Base.NotZ" n → "Prim.⊥"
"l.Base.apart" = elim "l.Base.N" {0} (λ n. "l.Base.IsZ" n → "l.Base.NotZ" n → "Prim.⊥") (λ p q. q) (λ n h p q. p)
"#;

const MID: &str = r#""l.Mid.again" : "l.Base.IsZ" "l.Low.x"
"l.Mid.again" = "l.Lemma.it"
"#;

const BAD: &str = r#""l.Top.bad" : "Prim.⊥"
"l.Top.bad" = "l.Base.apart" "l.Low.x" "l.Lemma.it" record {}

"l.Top.worse" : "Prim.⊥"
"l.Top.worse" = "l.Base.apart" "l.Low.x" "l.Mid.again" record {}
"#;

/// The files of the state in which `x` is `z` and the lemma is proved, and of that in which `x` is `s z`, the lemma is an axiom and `bad` follows.
fn two_states(dir: &Scratch) -> [String; 2] {
    let state = |tag: &str, x: &str, lemma: &str, top: &str| {
        let low = format!("\"l.Low.x\" : \"l.Base.N\"\n\"l.Low.x\" = {x}\n");
        let all = [
            ["l.Base", BASE, ""],
            ["l.Low", &low, ""],
            ["l.Lemma", lemma, ""],
            ["l.Mid", MID, ""],
            ["l.Top", top, ""],
        ];
        dir.checked(tag, &all)
    };
    let stated = "\"l.Lemma.it\" : \"l.Base.IsZ\" \"l.Low.x\"\n";
    let (proved, assumed) = (
        format!("{stated}\"l.Lemma.it\" = record {{}}\n"),
        format!("axiom {stated}"),
    );
    [
        state("old", "\"l.Base.z\"", &proved, ""),
        state("new", "\"l.Base.s\" \"l.Base.z\"", &assumed, BAD),
    ]
}

#[test]
fn files_of_two_states_do_not_prove_false() {
    let dir = Scratch::new("mixed");
    let [old, new] = two_states(&dir);
    ends(&[&old], 0, &[]);
    ends(&[&new], 1, &["does not name them: \"l.Lemma.it\""]);
    let lay = |folder: &str, files: &[(&str, &String)]| {
        for (m, state) in files {
            let bytes = std::fs::read(format!("{state}/l.{m}.oantt")).expect("it is there");
            dir.put(&format!("{folder}/l.{m}.oantt"), bytes);
        }
        dir.at(folder)
    };
    let refused = |inputs: &[&str]| {
        let args = [&["--show", "l.Top.bad"], inputs].concat();
        ends(&args, 1, &["l.Lemma.oantt", "of `l.Lemma.it"]);
        assert!(!core(&args).1.contains("l.Top.bad\" :"));
    };
    let (base, low, top) = (("Base", &new), ("Low", &new), ("Top", &new));
    for (folder, mid) in [("one-step", &new), ("two-steps", &old)] {
        let files = [base, low, ("Lemma", &old), ("Mid", mid), top];
        refused(&[&lay(folder, &files)]);
    }
    let above = [("Lemma", &old), ("Mid", &old), top];
    refused(&[&lay("below", &[base, low]), &lay("above", &above)]);
}
