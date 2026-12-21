// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search L` rewrites a goal that nothing else proves by the equations of `L` (spec §4.13, "Rewriting"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{DeclReport, Status, check_file};
use serde_json::json;

/// `back` stands for a round trip that is the identity by a lemma and not by computation, as `getD (set l i a) i d` is `a`.
const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

record St : Type 0 where
  x : ℕ
  k : ℕ

back : St → St
back s = s

back-is : (s : St) → back s ≡ s
unfolding back
back-is s = λ _. s

backP : ℕ × (ℕ × ℕ) → ℕ × (ℕ × ℕ)
backP p = p

backP-is : (p : ℕ × (ℕ × ℕ)) → backP p ≡ p
unfolding backP
backP-is p = λ _. p

twice : St → ℕ
twice s = s.x

ruleset trips = (back-is, backP-is)

data Le : ℕ → ℕ → Type 0 where
  le-refl : (n : ℕ) → Le n n

data Ok : St → Type 0 where
  ok : (s : St) → Ok s

back2 : St → St
back2 s = s

back2-is : (s : St) → Ok s → back2 s ≡ s
unfolding back2
back2-is s o = λ _. s

ping : ℕ → ℕ
ping n = n

pong : ℕ → ℕ
pong n = n

ping-pong : (n : ℕ) → ping n ≡ pong n
unfolding ping pong
ping-pong n = λ _. n

pong-ping : (n : ℕ) → pong n ≡ ping n
unfolding ping pong
pong-ping n = λ _. n
"#;

/// The report of `it`, which `text` declares after [`PRE`].
fn report(text: &str) -> DeclReport {
    let src = format!("{PRE}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let mut c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let at = (c.decls.iter().position(|d| d.name == "it")).unwrap_or_else(|| {
            panic!(
                "no report: {:?}",
                c.decls
                    .iter()
                    .map(|d| (&d.name, &d.errors))
                    .collect::<Vec<_>>()
            )
        });
        c.decls.swap_remove(at)
    })
}

/// The status of `it`, and the kind of its first error.
fn verdict(text: &str) -> (Status, Option<EK>) {
    let d = report(text);
    (d.status, d.errors.first().map(|e| e.kind.clone()))
}

const ADMITTED: (Status, Option<EK>) = (Status::Admitted, None);
const NO_PROOF: (Status, Option<EK>) = (Status::Rejected, Some(EK::NoProofFound));

/// What `it`'s first error says, all of it.
fn refusal(text: &str) -> String {
    let d = report(text);
    assert_eq!(d.status, Status::Rejected, "{text}");
    d.errors[0].message.to_string()
}

#[test]
fn a_goal_that_nothing_else_proves_is_rewritten() {
    for text in [
        // (under a record's projection; under a pair's; under a function that is no constructor)
        "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ zero\nit k = search trips",
        "it : (a b : ℕ) → (backP (a, (zero, b))).1.0 ≡ zero\nit a b = search trips",
        "it : (s : St) → twice (back s) ≡ twice s\nit s = search trips",
        // (a goal that is no path, which a lemma proves once it is rewritten)
        "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero\nit k = search (trips, le-refl)",
        // (an equation with a premise, which a lemma of the list proves; which a hypothesis proves)
        "it : (k : ℕ) → (back2 (record { x = zero; k = k })).x ≡ zero\nit k = search (back2-is, ok)",
        "it : (s : St) → Ok s → (back2 s).x ≡ s.x\nit s o = search back2-is",
        // (a listed hypothesis that is a path is an equation)
        "it : (a b : ℕ) → a ≡ b → Le a b\nit a b h = search (h, le-refl)",
        // (a function type is entered first; the instance names a variable that is bound inside the goal)
        "it : (k : ℕ) → (j : ℕ) → Le (back (record { x = j; k = k })).x j\nit k = search (trips, le-refl)",
        "data All : (ℕ → ℕ) → Type 0 where\n  all : (f : ℕ → ℕ) → All f\n\n\
         it : All (λ (j : ℕ). (back (record { x = j; k = j })).x) ≡ All (λ (j : ℕ). j)\nit = search trips",
        // (an argument of the function type is a hypothesis for an equation's premise)
        "it : (s : St) → Ok s → (back2 s).x ≡ s.x\nit s = search back2-is",
    ] {
        assert_eq!(verdict(text), ADMITTED, "{text}");
    }
}

/// A second call, `simp L (search L)`, sees the goal. The rule sees every goal that the search comes to. Here the goal itself holds nothing to rewrite: it is a lemma's
/// premise that does.
#[test]
fn a_rewriting_that_only_a_premise_needs() {
    let fine = "data Fine : ℕ → Type 0 where\n  fine : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero → Fine k\n\n";
    assert_eq!(
        verdict(&format!(
            "{fine}it : (k : ℕ) → Fine k\nit k = search (trips, le-refl, fine)"
        )),
        ADMITTED
    );
    assert_eq!(
        verdict(&format!(
            "{fine}it : (k : ℕ) → Fine k\nit k = simp trips (search (le-refl, fine))"
        ))
        .0,
        Status::Rejected
    );
}

#[test]
fn what_it_does_not_prove() {
    for text in [
        // (the same goals with a false right side)
        "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ suc zero\nit k = search trips",
        "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x (suc zero)\nit k = search (trips, le-refl)",
        // (a premise that nothing proves)
        "it : (s : St) → (back2 s).x ≡ s.x\nit s = search back2-is",
        // (hypotheses are not rewritten; and the goal is rewritten past a hypothesis that it would have met half way)
        "it : (P : ℕ → Type 0) (k : ℕ) → P (back (record { x = zero; k = k })).x → P zero\nit P k h = search trips",
        "it : (P : ℕ → Type 0) (s : St) → P (back s).x → P (back (back s)).x\nit P s h = search trips",
        // (a hypothesis that is a path and is not listed is no equation)
        "it : (a b : ℕ) → a ≡ b → Le a b\nit a b h = search le-refl",
        // (nothing is opened as a definition)
        "it : (s : St) → twice (back s) ≡ s.x\nit s = search (trips, twice)",
    ] {
        assert_eq!(verdict(text), NO_PROOF, "{text}");
    }
}

/// The place stands under a dimension that the goal binds, and the equation's premise mentions that dimension. It is searched for where it stands.
#[test]
fn a_premise_that_mentions_a_dimension_of_the_goal() {
    let line = "axiom f : ℕ → ℕ\naxiom Fit : ℕ → Type 0\naxiom f-if : (n : ℕ) → Fit n → f n ≡ n\naxiom Ln : ((i : 𝕀) → ℕ [ ]) → Type 0\n\n";
    assert_eq!(
        verdict(&format!(
            "{line}it : (a b : ℕ) (p : a ≡ b) (o : (n : ℕ) → Fit n) → Ln (λ i. p i) → Ln (λ i. f (p i))\nit a b p o q = search f-if"
        )),
        ADMITTED
    );
    assert_eq!(
        verdict(&format!(
            "{line}it : (a b : ℕ) (p : a ≡ b) → Ln (λ i. p i) → Ln (λ i. f (p i))\nit a b p q = search f-if"
        )),
        NO_PROOF
    );
    // (under the face `j = 0` the premise `Fit (p j)` is `Fit a`, and mentions the dimension no longer)
    assert_eq!(
        verdict(&format!(
            "{line}axiom Q : Type 0 → Type 0\n\n\
             it : (a b : ℕ) (p : a ≡ b) → Fit a → Q ((j : 𝕀) → ℕ [ j = 0 ↦ p j ]) → Q ((j : 𝕀) → ℕ [ j = 0 ↦ f (p j) ])\nit a b p o q = search f-if"
        )),
        ADMITTED
    );
}

/// An equation over a record of laws. For `simp` a declared constant of the list settles the record. To `search` such a constant is a lemma, so the entry is written applied.
#[test]
fn an_equation_over_a_record_of_laws_is_listed_applied() {
    let laws = "record Mg : Type 1 where\n  car : Type 0\n  e : car\n  op : car → car → car\n\n\
                axiom unit-l : (M : Mg) (a : M.car) → M.op M.e a ≡ a\naxiom mul : ℕ → ℕ → ℕ\n\n\
                abbrev MM : Mg\nMM = record { car = ℕ; e = zero; op = mul }\n\n\
                it : (a : ℕ) (Q : ℕ → Type 0) → Q a → Q (mul zero a)\nit a Q q =";
    assert_eq!(verdict(&format!("{laws} simp (unit-l, MM) q")), ADMITTED);
    assert_eq!(verdict(&format!("{laws} search (unit-l MM)")), ADMITTED);
    assert_eq!(verdict(&format!("{laws} search (unit-l, MM)")), NO_PROOF);
}

/// `←` turns an entry round for the rewriting, and for nothing else.
#[test]
fn a_marked_entry_rewrites_from_right_to_left() {
    let goal = "it : (Q : ℕ → Type 0) (a : ℕ) → Q (ping a) → Q (pong a)\nit Q a h = search";
    assert_eq!(verdict(&format!("{goal} (← ping-pong)")), ADMITTED);
    assert_eq!(verdict(&format!("{goal} ping-pong")), NO_PROOF);
    // (so in a set)
    assert_eq!(
        verdict(&format!("ruleset turned = (← ping-pong)\n\n{goal} turned")),
        ADMITTED
    );
    // (as a lemma it is applied as it is stated)
    assert_eq!(
        verdict("it : (a : ℕ) → ping a ≡ pong a\nit a = search (← ping-pong)"),
        ADMITTED
    );
    // (an entry that ends in no path cannot be turned)
    assert_eq!(
        verdict("it : (a : ℕ) → Le a a\nit a = search (← le-refl)"),
        (Status::Rejected, Some(EK::RewriteNeedsPath))
    );
}

/// The rule counts as one lemma, and what is left is proved one lemma lower. So are the equations' premises.
#[test]
fn it_counts_as_a_lemma_toward_the_depth() {
    let field = "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ zero\nit k = search trips";
    assert_eq!(verdict(&format!("{field} depth 0")), NO_PROOF);
    assert_eq!(verdict(&format!("{field} depth 1")), ADMITTED);
    let mixed = "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero\nit k = search (trips, le-refl)";
    assert_eq!(verdict(&format!("{mixed} depth 1")), NO_PROOF);
    assert_eq!(verdict(&format!("{mixed} depth 2")), ADMITTED);
    let premise = "it : (k : ℕ) → (back2 (record { x = zero; k = k })).x ≡ zero\nit k = search (back2-is, ok)";
    assert_eq!(verdict(&format!("{premise} depth 1")), NO_PROOF);
    assert_eq!(verdict(&format!("{premise} depth 2")), ADMITTED);
}

/// The premises of the equations draw on the call's count of lemmas that may fit. Where it is spent on them, the refusal says that the count was spent,
/// and not that every way was tried.
#[test]
fn a_count_that_is_spent_on_the_premises_is_told() {
    let three = "axiom v : ℕ → ℕ\naxiom Yes : ℕ → Type 0\naxiom yes : (n : ℕ) → Yes n\naxiom v-if : (n : ℕ) → Yes n → v n ≡ n\n\
                 axiom pr : ℕ → ℕ → ℕ\naxiom Pq : ℕ → Type 0\n\n\
                 it : (a b c : ℕ) → Pq (pr a (pr b c)) → Pq (pr (v a) (pr (v b) (v c)))\nit a b c h = search (v-if, yes)";
    assert_eq!(verdict(three), ADMITTED);
    // (too small a count is told as that; from some count on the proof is found)
    let mut found = false;
    for fits in 1..=20 {
        let d = report(&format!("{three} fits {fits}"));
        match d.status {
            Status::Admitted => found = true,
            _ => {
                let said = d.errors[0].message.to_string();
                let told = format!("It stopped when its count of {fits} was spent");
                assert!(!found && said.contains(&told), "{fits}: {said}");
            }
        }
    }
    assert!(found);
    assert_eq!(verdict(&format!("{three} fits 1")), NO_PROOF);
}

/// Three equations fit one term, and the premise of each holds that term's like again: a tree of rewritings below rewritings, three ways at each. No lemma ever fits, yet the count of
/// lemmas that may fit bounds the tree, since each premise that is searched for takes one.
#[test]
fn the_count_bounds_the_rewritings_below_rewritings() {
    let d = report(
        "axiom t : ℕ → ℕ\naxiom pr : ℕ → ℕ → ℕ\naxiom Pz : ℕ → Type 0\n\
         axiom t-1 : (n : ℕ) → Pz (t (pr zero n)) → t n ≡ n\naxiom t-2 : (n : ℕ) → Pz (t (pr (suc zero) n)) → t n ≡ n\n\
         axiom t-3 : (n : ℕ) → Pz (t (pr (suc (suc zero)) n)) → t n ≡ n\n\n\
         it : (a : ℕ) → Le (t a) a\nit a = search (t-1, t-2, t-3, le-refl) depth 9",
    );
    assert_eq!(d.status, Status::Rejected);
    let said = d.errors[0].message.to_string();
    assert!(said.contains("its count of 1000 was spent"), "{said}");
    assert!(
        d.steps.elaboration < 700_000,
        "{} steps",
        d.steps.elaboration
    );
}

/// A declared lemma that the list writes, as an entry in a refusal's data.
fn lemma(name: &str) -> serde_json::Value {
    json!({ "written": name, "item": super::matter_decl::admitted(name), "brought_by": null })
}

/// How `ping-pong` and `pong-ping` go on for ever.
fn ring() -> serde_json::Value {
    json!({ "form": "undo-one-another", "entries": [lemma("ping-pong"), lemma("pong-ping")] })
}

/// A rewriting that was stopped, since it goes on for ever as `why` says.
fn stop(why: serde_json::Value) -> serde_json::Value {
    json!({ "form": "would-never-end", "why": why })
}

/// Every value in `v` of the form `would-never-end`, outermost first.
fn stops_in(v: &serde_json::Value, out: &mut Vec<serde_json::Value>) {
    match v {
        serde_json::Value::Object(o) => {
            if o.get("form").and_then(|f| f.as_str()) == Some("would-never-end") {
                out.push(v.clone());
            }
            o.values().for_each(|v| stops_in(v, out));
        }
        serde_json::Value::Array(a) => a.iter().for_each(|v| stops_in(v, out)),
        _ => {}
    }
}

/// Sets that would rewrite for ever end in a refusal that says so, and soon.
#[test]
fn equations_that_go_on_for_ever_end_the_rule() {
    let more = "mix : ℕ → ℕ → ℕ\nmix a b = zero\n\nmix-comm : (a b : ℕ) → mix a b ≡ mix b a\nunfolding mix\nmix-comm a b = λ _. zero\n\n\
                grow : ℕ → ℕ\ngrow n = zero\n\ngrow-more : (n : ℕ) → grow n ≡ grow (suc n)\nunfolding grow\ngrow-more n = λ _. zero\n\n\
                wrap : ℕ → ℕ\nwrap n = n\n\nwrap-more : (n : ℕ) → wrap n ≡ wrap (wrap n)\nunfolding wrap\nwrap-more n = λ _. n\n\n";
    for (text, says) in [
        // (commutativity is applied only where that makes the term smaller, and comes to rest)
        (
            "it : (a b : ℕ) → Le (mix a b) zero\nit a b = search (mix-comm, le-refl)",
            None,
        ),
        (
            "it : (a : ℕ) → Le (ping a) zero\nit a = search (ping-pong, pong-ping, le-refl)",
            Some("undo one another"),
        ),
        (
            "it : (a : ℕ) → Le (grow a) zero\nit a = search (grow-more, le-refl)",
            Some("fits its own result again"),
        ),
        (
            "it : (a : ℕ) → Le (wrap a) zero\nit a = search (wrap-more, le-refl)",
            Some("contains that same term"),
        ),
    ] {
        let d = report(&format!("{more}{text}"));
        assert_eq!(d.status, Status::Rejected, "{text}");
        assert_eq!(d.errors[0].kind, EK::NoProofFound, "{text}");
        assert!(
            d.steps.elaboration < 10_000,
            "{text}: {} steps",
            d.steps.elaboration
        );
        let said = d.errors[0].message.to_string();
        if let Some(says) = says {
            assert!(
                said.contains("would never end") && said.contains(says),
                "{text}: {said}"
            );
            assert!(said.contains("Not every way was tried"), "{text}: {said}");
        }
    }
    // The clause WHOLE, as far as the words that follow it, and what the refusal's data hold of the stop. It quotes `simp`'s sentence (`what_goes_on_for_ever_is_said_whole` in tests/simp.rs has those), without the "`simp`: " that two of
    // the four begin with; the other two begin "`simp` came back …", and are quoted as they are.
    let mut wrong = Vec::new();
    for (text, clause, datum) in [
        (
            "it : (a : ℕ) → Le (ping a) zero\nit a = search (ping-pong, pong-ping, le-refl)",
            "a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `simp` came back to a goal that it had already rewritten: `ping-pong`, `pong-ping` undo one another, so it would apply them for ever. Take one of them out of the list; what is tried: ",
            stop(ring()),
        ),
        (
            "it : (a : ℕ) → Le (grow a) zero\nit a = search (grow-more, le-refl)",
            "a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `grow-more` fits its own result again, whatever its arguments are: what it rewrites a term to holds an instance of the side that it rewrites. `simp` has applied it to its own result 8 rounds in a row, and stops here by a rule of thumb, without proof that `grow-more` would be applied for ever. Take `grow-more` out of the list; if the proof needs it, apply it by hand; what is tried: ",
            stop(
                json!({ "form": "fits-its-own-result", "entry": lemma("grow-more"), "rounds": 8 }),
            ),
        ),
        (
            "it : (a : ℕ) → Le (wrap a) zero\nit a = search (wrap-more, le-refl)",
            "a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `wrap-more` has rewritten a term to one that contains that same term, and then that copy too, 3 rounds in a row. `simp` stops here by a rule of thumb, without proof that `wrap-more` would be applied for ever. Take `wrap-more` out of the list; if the proof needs it, apply it by hand; what is tried: ",
            stop(
                json!({ "form": "puts-its-own-term-back", "entry": lemma("wrap-more"), "rounds": 3 }),
            ),
        ),
    ] {
        let said = report(&format!("{more}{text}")).errors[0]
            .message
            .to_string();
        let from = said
            .find("a goal was left as it stood")
            .unwrap_or(said.len());
        let (_, matter) =
            super::matter_decl::found(&format!("{PRE}\n{more}{text}\n")).expect("has a matter");
        let mut stops = Vec::new();
        stops_in(&matter, &mut stops);
        let led_in = said[..from].ends_with(". In the search that rewrites, ");
        if !led_in || !said[from..].starts_with(clause) || stops != [datum] {
            wrong.push(format!(
                "SAID {:?}\nDATA {}",
                &said[from..],
                serde_json::json!(stops)
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "these say something else:\n{}",
        wrong.join("\n")
    );
    // (commutativity that serves: one turn makes the two sides alike)
    assert_eq!(
        verdict(&format!(
            "{more}it : (a b : ℕ) → Le (mix b a) (mix a b)\nit a b = search (mix-comm, le-refl)"
        )),
        ADMITTED
    );
}

/// An equation that fits its own result at any arguments is left out once it has looped, and the others rewrite the goal.
#[test]
fn an_equation_that_fits_its_own_result_is_left_out() {
    let more = "axiom get : ℕ → ℕ → ℕ\naxiom bk : ℕ → ℕ\naxiom R : ℕ → ℕ → Type 0\n\
                axiom again : (i d : ℕ) → get i d ≡ get i (get i d)\naxiom bk-is : (n : ℕ) → bk n ≡ n\n\n";
    for list in ["bk-is, again", "again, bk-is"] {
        let text = format!(
            "{more}it : (i n : ℕ) → R (get i zero) n → R (get i zero) (bk n)\nit i n r = search ({list})"
        );
        let d = report(&text);
        assert_eq!(d.status, Status::Admitted, "{list}");
        let told = |(_, note): &(_, String)| note.contains("does not rewrite by `again`");
        assert!(d.notes.iter().any(told), "{list}: {:?}", d.notes);
    }
}

/// Several rewritings that were stopped: each is told in its own clause, in the order in which it was met, and one that says what another has said is told once; so in the data.
#[test]
fn rewritings_that_would_never_end_are_each_told_once() {
    let text = "grow : ℕ → ℕ\ngrow n = zero\n\ngrow-more : (n : ℕ) → grow n ≡ grow (suc n)\nunfolding grow\ngrow-more n = λ _. zero\n\n\
                axiom Q : ℕ → Type 0\naxiom by-1 : (a : ℕ) → Le (ping a) zero → Q a\naxiom by-2 : (a : ℕ) → Le (grow a) zero → Q a\naxiom by-3 : (a : ℕ) → Le (ping (suc a)) zero → Q a\n\n\
                it : (a : ℕ) → Q a\nit a = search (by-1, by-2, by-3, ping-pong, pong-ping, grow-more, le-refl)";
    let said = refusal(text);
    let from = said
        .find(". In the search that rewrites")
        .unwrap_or(said.len());
    let to = said.find("; what is tried: ").unwrap_or(said.len());
    let (at, matter) =
        super::matter_decl::found(&format!("{PRE}\n{text}\n")).expect("has a matter");
    let mut stops = Vec::new();
    stops_in(&matter, &mut stops);
    assert_eq!(
        (&said[from..to], at.as_str(), stops.len()),
        (
            ". In the search that rewrites, a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `simp` came back to a goal that it had already rewritten: `ping-pong`, `pong-ping` undo one another, so it would apply them for ever. Take one of them out of the list. In the search that rewrites, a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `grow-more` fits its own result again, whatever its arguments are: what it rewrites a term to holds an instance of the side that it rewrites. `simp` has applied it to its own result 8 rounds in a row, and stops here by a rule of thumb, without proof that `grow-more` would be applied for ever. Take `grow-more` out of the list; if the proof needs it, apply it by hand",
            "search (by-1, by-2, by-3, ping-pong, pong-ping, grow-more, le-refl)",
            2
        ),
        "{}",
        serde_json::json!(stops)
    );
    let grows = json!({ "form": "fits-its-own-result", "entry": lemma("grow-more"), "rounds": 8 });
    assert_eq!(stops, [stop(ring()), stop(grows)]);
}

/// Where a proof is found all the same, a rewriting that was stopped is told in a note, whole. (The goals are rewritten only in the last search, which is made if the others find nothing: so here the proof needs a rewriting too. The premise of
/// `by-le` would be rewritten for ever; that of `by-wz` comes to rest, and `le-refl` proves what is left.)
#[test]
fn a_rewriting_that_would_never_end_is_noted_where_a_proof_is_found() {
    let text = "wz : ℕ → ℕ\nwz n = n\n\nwz-is : (n : ℕ) → wz n ≡ n\nunfolding wz\nwz-is n = λ _. n\n\n\
                axiom Q : ℕ → Type 0\naxiom by-le : (a : ℕ) → Le (ping a) zero → Q a\naxiom by-wz : (a : ℕ) → Le (wz a) a → Q a\n\n\
                it : (a : ℕ) → Q a\nit a = search (by-le, by-wz, le-refl, ping-pong, pong-ping, wz-is)";
    let d = report(text);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    let src = format!("{PRE}\n{text}\n");
    let notes: Vec<(&str, &str)> = (d.notes.iter())
        .filter(|(_, m)| m.contains("would never end"))
        .map(|(at, m)| (at.text(&src), &**m))
        .collect();
    assert_eq!(
        notes,
        [(
            "search (by-le, by-wz, le-refl, ping-pong, pong-ping, wz-is)",
            "`search`: a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `simp` came back to a goal that it had already rewritten: `ping-pong`, `pong-ping` undo one another, so it would apply them for ever. Take one of them out of the list"
        )]
    );
}

#[test]
fn a_path_constructor_that_has_rewritten_is_not_told_as_idle() {
    let d = report(
        "data Seg : Type 0 where\n  l r : Seg\n  seg : Path Seg l r\n\n\
         it : (f : Seg → ℕ) → f l ≡ f r\nit f = search seg",
    );
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert!(d.notes.is_empty(), "{:?}", d.notes);
}

#[test]
fn an_equation_whose_premise_wants_the_equation_ends() {
    let d = report(
        "axiom again : (s : St) → Ok (back2 s) → back2 s ≡ s\n\nit : (s : St) → (back2 s).x ≡ s.x\nit s = search again",
    );
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.errors[0].kind, EK::NoProofFound);
    assert!(
        d.steps.elaboration < 20_000,
        "{} steps",
        d.steps.elaboration
    );
}

/// `n` writes under `len`, which take a round each.
fn writes(n: usize) -> String {
    let chain = (0..n).fold("l".to_string(), |l, _| format!("(put {l} a)"));
    format!(
        "axiom L : Type 0\naxiom len : L → ℕ\naxiom put : L → ℕ → L\naxiom len-put : (l : L) (a : ℕ) → len (put l a) ≡ len l\n\n\
         it : (l : L) (a : ℕ) → len {chain} ≡ len l\nit l a = search len-put"
    )
}

/// Where the kernel refuses a rewrite at many places, `search` does not spend its call on finding those at fault.
#[test]
fn telling_the_places_of_a_refused_line_apart_ends_with_the_count_of_steps() {
    // (The kernel refuses to rewrite `back s` beside `v`, at 2¹¹, 2¹⁴ and 2²⁰ places. The look for a proof of the empty type, which comes later, proves the goal.)
    for (depth, left) in [(11, false), (14, true), (20, true)] {
        let lets: String = (1..=depth)
            .map(|i| format!("let a{i} : T = sep a{0} a{0} in ", i - 1))
            .collect();
        let text = format!(
            "{PRE}\ndata W : St → Type 0 where\n  w : (s : St) → W s\n\ndata T : Type 0 where\n  leaf : (s : St) → W s → T\n  sep : T → T → T\n\n\
             t : (s : St) (v : W (back s)) (P : T → Type 0) (X : Type 0) (x : X) (h : X → ⊥) → (let a0 : T = leaf (back s) v in {lets}P a{depth})\n\
             t s v P X x h = search back-is\n"
        );
        let without = text.clone();
        let c = antt_terms::with_large_stack(move |_| {
            check_file(&text, antt_terms::StackBudget::UNLIMITED)
        });
        let t = c.decls.last().expect("the declaration");
        assert_eq!(t.status, Status::Admitted, "{depth}: {:?}", t.errors);
        assert!(t.steps.elaboration < 2_000_000, "{depth}: {:?}", t.steps);
        // (without that proof the refusal says whether something was left: 2¹¹ places are told apart)
        let text = without.replace(" (x : X)", "").replace(" X x h", " X h");
        let c = antt_terms::with_large_stack(move |_| {
            check_file(&text, antt_terms::StackBudget::UNLIMITED)
        });
        let said = c.decls.last().expect("the declaration").errors[0]
            .message
            .finding();
        let told = said.contains("Not every way was tried");
        assert_eq!(told, left, "{depth}: {said}");
    }
}

/// One rewriting makes at most 64 rounds. That bound ends the rule and not the search, and it is told as what it is.
#[test]
fn a_rewriting_has_a_bound_on_its_rounds() {
    assert_eq!(verdict(&writes(20)), ADMITTED);
    assert_eq!(verdict(&writes(64)), ADMITTED);
    let said = refusal(&writes(65));
    assert!(said.contains("given up after 64 rounds"), "{said}");
    assert!(said.contains("Not every way was tried"), "{said}");
    // (the search goes on: another rule proves the goal whose first premise has met the bound)
    let chain = (0..65).fold("l".to_string(), |l, _| format!("(put {l} a)"));
    assert_eq!(
        verdict(&format!(
            "axiom L : Type 0\naxiom len : L → ℕ\naxiom put : L → ℕ → L\naxiom len-put : (l : L) (a : ℕ) → len (put l a) ≡ len l\n\
             axiom G : L → ℕ → Type 0\naxiom long : (l : L) (a : ℕ) → Le (len {chain}) (len l) → G l a\naxiom short : (l : L) (a : ℕ) → Le (len (put l a)) (len l) → G l a\n\n\
             it : (l : L) (a : ℕ) → G l a\nit l a = search (len-put, long, short, le-refl)"
        )),
        ADMITTED
    );
}

/// An equation that unfolds at other arguments in each round. Whether or not one of `simp`'s tests sees it, the rule ends soon, at the latest by the bound on its rounds, and the
/// refusal says that something was left untried.
#[test]
fn an_equation_that_unfolds_for_ever_ends_the_rule_soon() {
    let d = report(
        "axiom step : St → St\naxiom run : St → St\n\
         axiom run-more : (s : St) → run s ≡ record { x = (run (step s)).x; k = (run (step s)).k }\n\n\
         it : (s : St) → Le (run s).x zero\nit s = search (run-more, le-refl)",
    );
    assert_eq!(d.status, Status::Rejected);
    let said = d.errors[0].message.to_string();
    assert!(said.contains("Not every way was tried"), "{said}");
    assert!(
        d.steps.elaboration < 300_000,
        "{} steps",
        d.steps.elaboration
    );
}

/// The search that rewrites is the last, and is made only at need: what an earlier search proves pays nothing for it, and a list with no entry that ends in a path has none.
#[test]
fn that_search_is_the_last_and_is_made_only_at_need() {
    for (text, made, status) in [
        (
            "it : (s : St) → back s ≡ s\nit s = search trips",
            0,
            Status::Admitted,
        ),
        (
            "data Box : Type 0 where\n  box : St → Box\n\nit : (s : St) → box (back s) ≡ box s\nit s = search trips",
            0,
            Status::Admitted,
        ),
        (
            "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ zero\nit k = search trips",
            0,
            Status::Admitted,
        ),
        (
            "it : (a : ℕ) → Le a zero\nit a = search trips",
            1,
            Status::Rejected,
        ),
        (
            "it : (a : ℕ) → Le a zero\nit a = search le-refl",
            0,
            Status::Rejected,
        ),
        (
            "it : (a : ℕ) → Le a zero\nit a = search",
            0,
            Status::Rejected,
        ),
        (
            // (under a bound of 0 it applies nothing, and tells whether a rule was still to be tried)
            "it : (a : ℕ) → Le a zero\nit a = search trips depth 0",
            1,
            Status::Rejected,
        ),
    ] {
        let src = format!("{PRE}\n{text}\n");
        let (count, found) = antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
            (super::search::passes_told(d, "rewriting"), d.status)
        });
        assert_eq!((count, found), (made, status), "{text}");
    }
}

/// An entry that ends in a path and by which nothing can be rewritten is named in a note, with why, if the last search was come to.
#[test]
fn an_entry_that_ends_in_a_path_and_is_no_equation_is_told() {
    let more = "axiom inj : (a b : ℕ) → suc a ≡ suc b → a ≡ b\n\
                axiom F : ℕ → Type 0\naxiom over : (p : F zero ≡ F (suc zero)) (u : F zero) (v : F (suc zero)) → (i : 𝕀) → p i [ i = 0 ↦ u | i = 1 ↦ v ]\n\
                axiom f : ℕ → ℕ\naxiom hidden : (a b : ℕ) → Le (f b) b → f a ≡ f (f b)\n\n";
    let d = report(&format!(
        "{more}it : (a : ℕ) → Le (ping a) zero\nit a = search (inj, over, hidden, ping-pong)"
    ));
    assert_eq!(d.status, Status::Rejected);
    let notes: Vec<&str> = d.notes.iter().map(|(_, note)| note.as_str()).collect();
    let told = (notes
        .iter()
        .find(|note| note.contains("does not rewrite by")))
    .unwrap_or_else(|| panic!("no such note: {notes:?}"));
    assert!(
        told.contains("`inj`: the side that would be looked for is a bare variable"),
        "{told}"
    );
    assert!(
        told.contains("`over`: its path lies over a line of types that varies"),
        "{told}"
    );
    assert!(
        told.contains("`hidden`: the side that would be looked for does not show its argument `b`"),
        "{told}"
    );
    assert!(!told.contains("ping-pong"), "{told}");
    // (an argument that stands only under a binder is found in the call's second attempt; the note of the first stands if that finds no proof)
    let beneath = "axiom F : (ℕ → ℕ) → ℕ\naxiom gg : ℕ → ℕ → ℕ\naxiom F-is : (n : ℕ) → F (λ w. gg n w) ≡ n\n\n";
    let d = report(&format!(
        "{beneath}it : (a : ℕ) → Le (F (λ w. gg a w)) (suc a)\nit a = search (F-is, le-refl)"
    ));
    assert_eq!(d.status, Status::Rejected);
    assert!(
        (d.notes.iter()).any(|(_, note)| note.contains(
            "`F-is`: the side that would be looked for shows its argument `n` only under a binder"
        )),
        "{:?}",
        d.notes
    );
    assert_eq!(
        verdict(&format!(
            "{beneath}it : (a : ℕ) → Le (F (λ w. gg a w)) a\nit a = search (F-is, le-refl)"
        )),
        ADMITTED
    );
    // (a call that the last search proves is told only of an entry that is marked)
    let proved = "it : (Q : ℕ → Type 0) (a : ℕ) → Q (pong a) → Q (ping a)\nit Q a h = search";
    let d = report(&format!("{more}{proved} (inj, ping-pong)"));
    assert_eq!(d.status, Status::Admitted);
    assert!(
        !(d.notes.iter()).any(|(_, note)| note.contains("does not rewrite by")),
        "{:?}",
        d.notes
    );
    let d = report(&format!("{more}{proved} (← inj, ping-pong)"));
    assert_eq!(d.status, Status::Admitted);
    assert!(
        (d.notes.iter()).any(|(_, note)| note.contains("does not rewrite by `← inj`")),
        "{:?}",
        d.notes
    );
    // (of a member of a named set nothing is said at the call, refused or proved, marked or not: whoever calls a set need not have written it)
    for (set, call, status) in [
        (
            "(inj, ping-pong)",
            "it : (a : ℕ) → Le (ping a) zero\nit a = search S",
            Status::Rejected,
        ),
        (
            "(inj, ping-pong)",
            "it : (a : ℕ) → Le (ping a) zero\nit a = search (S, le-refl)",
            Status::Rejected,
        ),
        (
            "(← inj, ping-pong)",
            "it : (a : ℕ) → Le (ping a) zero\nit a = search S",
            Status::Rejected,
        ),
        (
            "(← inj, ping-pong)",
            "it : (Q : ℕ → Type 0) (a : ℕ) → Q (pong a) → Q (ping a)\nit Q a h = search S",
            Status::Admitted,
        ),
    ] {
        let d = report(&format!("{more}ruleset S = {set}\n\n{call}"));
        assert_eq!(d.status, status, "{set}: {call}");
        assert!(
            !(d.notes.iter()).any(|(_, note)| note.contains("does not rewrite by")),
            "{set}: {call}: {:?}",
            d.notes
        );
    }
    // (an entry that is written in the call is named, whether or not a set of the same call holds it too, and in either order; the set's other members are not)
    for (list, named, unnamed) in [
        ("(inj, S)", "`inj`", "`hidden`"),
        ("(S, inj)", "`inj`", "`hidden`"),
        ("(hidden, S)", "`hidden`", "`inj`"),
        ("(S, hidden)", "`hidden`", "`inj`"),
    ] {
        let d = report(&format!(
            "{more}ruleset S = (inj, hidden, ping-pong)\n\nit : (a : ℕ) → Le (ping a) zero\nit a = search {list}"
        ));
        let told: Vec<&str> = (d.notes.iter())
            .map(|(_, note)| note.as_str())
            .filter(|note| note.contains("does not rewrite by"))
            .collect();
        assert_eq!(told.len(), 1, "{list}: {:?}", d.notes);
        assert!(
            told[0].contains(named) && !told[0].contains(unnamed),
            "{list}: {}",
            told[0]
        );
    }
    // (a call that an earlier search proves has not asked)
    let d = report(&format!(
        "{more}it : (a : ℕ) → ping a ≡ pong a\nit a = search (inj, ping-pong)"
    ));
    assert_eq!(d.status, Status::Admitted);
    assert!(
        !d.notes
            .iter()
            .any(|(_, note)| note.contains("does not rewrite by")),
        "{:?}",
        d.notes
    );
}

/// A refusal names the equation that fits a part of the goal, and the premise for want of which it was not applied; and it shows what the goal was rewritten to.
#[test]
fn a_refusal_names_the_premise_that_was_wanted() {
    let said = refusal("it : (s : St) → (back2 s).x ≡ s.x\nit s = search back2-is");
    assert!(
        said.contains("`back2-is` fits a part of the goal, and was not applied there: no proof was found of its premise `Ok s`"),
        "{said}"
    );
    let said = refusal(
        "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x (suc zero)\nit k = search (trips, le-refl)",
    );
    assert!(said.contains("Rewritten, the goal is `Le 0 1`"), "{said}");
    assert!(
        said.contains("`rewriting by the list's equations`"),
        "{said}"
    );
}

/// Where others read the proof, a note shows it. What it shows, written in the call's place, is admitted.
#[test]
fn the_proof_that_is_shown_reads_back() {
    for (signature, call) in [
        (
            "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ zero\nit k =",
            "search trips",
        ),
        (
            "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero\nit k =",
            "search (trips, le-refl)",
        ),
        (
            "it : (k : ℕ) → (back2 (record { x = zero; k = k })).x ≡ zero\nit k =",
            "search (back2-is, ok)",
        ),
        // (a premise that is itself proved by a rewriting)
        (
            "it : (s : St) → Ok s → (back2 (back s)).x ≡ s.x\nit s o =",
            "search (back-is, back2-is)",
        ),
    ] {
        let d = report(&format!("abbrev {signature} {call}"));
        assert_eq!(d.status, Status::Admitted, "{signature}");
        let shown = (d.notes.iter())
            .find_map(|(_, note)| {
                note.split_once("part of what others read: `")?
                    .1
                    .split_once("`. There is no")
                    .map(|(term, _)| term.to_string())
            })
            .unwrap_or_else(|| panic!("no note shows the proof: {:?}", d.notes));
        assert!(shown.contains("coe 1 0"), "{shown}");
        assert_eq!(
            verdict(&format!("{signature} {shown}")),
            ADMITTED,
            "{shown}"
        );
    }
}

/// The same goal stands under two hypotheses, in two branches, and only the second proves it. What has failed under the first is no answer under the second.
#[test]
fn a_goal_that_failed_under_one_hypothesis_is_searched_for_under_another() {
    assert_eq!(
        verdict(
            "axiom Q : ℕ → Type 0\naxiom G : St → Type 0\n\
             axiom by-a : (s : St) → (ℕ → Q (back s).x) → G s\naxiom by-b : (s : St) → (Q s.x → Q (back s).x) → G s\n\n\
             it : (s : St) → G s\nit s = search (back-is, by-a, by-b)"
        ),
        ADMITTED
    );
}

#[test]
fn a_premise_that_fails_at_one_height_is_proved_at_a_greater() {
    let chain = "axiom Ok1 : St → Type 0\naxiom Ok2 : St → Type 0\naxiom ok1 : (s : St) → Ok1 s\naxiom ok2 : (s : St) → Ok1 s → Ok2 s\naxiom ok3 : (s : St) → Ok2 s → Ok s\n\n";
    let text = format!(
        "{chain}it : (s : St) → (back2 s).x ≡ s.x\nit s = search (back2-is, ok1, ok2, ok3)"
    );
    assert_eq!(verdict(&text), ADMITTED);
    assert_eq!(verdict(&format!("{text} depth 3")), NO_PROOF);
    assert_eq!(verdict(&format!("{text} depth 4")), ADMITTED);
}

#[test]
fn a_rewriting_that_was_cut_is_made_again_with_more_height() {
    assert_eq!(
        verdict(
            "axiom Ok1 : St → Type 0\naxiom ok1 : (s : St) → Ok1 s\naxiom ok2 : (s : St) → Ok1 s → Ok s\n\
             axiom A : St → Type 0\naxiom B : St → Type 0\naxiom C : St → Type 0\naxiom never : St → Type 0\n\
             axiom a : (s : St) → B s → A s\naxiom b : (s : St) → C s → B s\naxiom c : (s : St) → Le (back2 s).x s.x → never s → C s\n\
             axiom flat : (s : St) → Le (back2 s).x s.x → A s\n\n\
             it : (s : St) → A s\nit s = search (back2-is, ok1, ok2, a, b, c, flat, le-refl) depth 4"
        ),
        ADMITTED
    );
}

/// `t0` to `tn`, each of which holds the one before it twice, under `two`: `tn x` is a graph of n nodes and a tree of 2ⁿ.
fn towers(of: &str, two: &str, n: usize) -> String {
    (1..=n).fold(
        format!("abbrev t0 : {of} → {of}\nt0 x = x\n"),
        |text, i| {
            let j = i - 1;
            format!("{text}abbrev t{i} : {of} → {of}\nt{i} x = {two} (t{j} x) (t{j} x)\n")
        },
    )
}

/// A goal that is a small graph and a large tree, as the states of a program's model are. What the search adds to `simp`'s rounds goes by the graph: how a goal is known, the rule's
/// term, and the proof that goes to the kernel. The sharing runs through calls of a function that does not unfold, and through a constructor. (Not so at a path that is left to the
/// constant path: there the kernel compares two graphs under a dimension, for `simp` as for this.)
#[test]
fn a_goal_that_shares_its_parts_costs_its_graph() {
    let calls = format!(
        "axiom u : ℕ → ℕ\naxiom u-is : (n : ℕ) → u n ≡ n\naxiom pr : ℕ → ℕ → ℕ\naxiom Pq : ℕ → Type 0\n{}",
        towers("ℕ", "pr", 20)
    );
    let built = format!(
        "axiom u : ℕ → ℕ\naxiom u-is : (n : ℕ) → u n ≡ n\ndata Tr : Type 0 where\n  lf : ℕ → Tr\n  nd : Tr → Tr → Tr\n\naxiom Pq : Tr → Type 0\n{}",
        towers("Tr", "nd", 20)
    );
    for (text, status) in [
        (
            format!("{calls}\nit : (a : ℕ) → Pq (t20 a) → Pq (t20 (u a))\nit a h = search u-is"),
            Status::Admitted,
        ),
        (
            format!("{calls}\nit : (a : ℕ) → Pq (t20 (u a))\nit a = search u-is"),
            Status::Rejected,
        ),
        (
            format!(
                "{built}\nit : (a : ℕ) → Pq (t20 (lf a)) → Pq (t20 (lf (u a)))\nit a h = search u-is"
            ),
            Status::Admitted,
        ),
        (
            format!("{built}\nit : (a : ℕ) → Pq (t20 (lf (u a)))\nit a = search u-is"),
            Status::Rejected,
        ),
        // (where a note shows the proof)
        (
            format!(
                "{calls}\nabbrev it : (a : ℕ) → Pq (t20 a) → Pq (t20 (u a))\nit a h = search u-is"
            ),
            Status::Admitted,
        ),
    ] {
        let d = report(&text);
        let call = text.rsplit("\n\n").next().expect("the call");
        let said = d.errors.first().map(|e| e.message.finding());
        assert_eq!(d.status, status, "{call}: {said:?}");
        assert!(
            d.steps.elaboration < 30_000 && d.steps.kernel < 30_000,
            "{call}: {} steps, and {} of the kernel's",
            d.steps.elaboration,
            d.steps.kernel
        );
    }
}

#[test]
fn a_premise_at_a_shared_place_is_counted_once() {
    assert_eq!(
        verdict(&format!(
            "axiom v : ℕ → ℕ\naxiom Yes : ℕ → Type 0\naxiom yes : (n : ℕ) → Yes n\naxiom v-if : (n : ℕ) → Yes n → v n ≡ n\n\
             axiom pr : ℕ → ℕ → ℕ\naxiom Pq : ℕ → Type 0\n{}\nit : (a : ℕ) → Pq (t10 a) → Pq (t10 (v a))\nit a h = search (v-if, yes) fits 20",
            towers("ℕ", "pr", 10)
        )),
        ADMITTED
    );
}

/// `n` places that an equation fits, whose premise nothing proves.
fn places(n: usize) -> String {
    let sum = (1..n).fold("get (put l (at n0)) (at n0)".to_string(), |sum, i| {
        format!("add ({sum}) (get (put l (at n{i})) (at n{i}))")
    });
    format!(
        "axiom L : Type 0\naxiom I : Type 0\naxiom at : ℕ → I\naxiom In : I → L → Type 0\naxiom get : L → I → ℕ\naxiom put : L → I → L\naxiom add : ℕ → ℕ → ℕ\n\
         axiom get-put : (l : L) (i : I) → In i l → get (put l i) i ≡ zero\n\
         axiom Lt : ℕ → ℕ → Type 0\naxiom le-of-lt : (a b : ℕ) → Lt a b → Le a b\naxiom lt-of-le : (a b : ℕ) → Le (suc a) b → Lt a b\n\
         axiom In' : I → L → Type 0\naxiom in-of : (i : I) (l : L) → In' i l → In i l\naxiom in'-of : (i : I) (l : L) → In i (put l i) → In' i l\n\n\
         {}it : (l : L) → Le ({sum}) zero\nit l = search (get-put, le-of-lt, lt-of-le, in-of, in'-of, le-refl)",
        (0..n)
            .map(|i| format!("axiom n{i} : ℕ\n"))
            .collect::<String>()
    )
}

#[test]
fn a_failing_call_grows_linearly_in_the_places_whose_premise_fails() {
    let steps = |n: usize| {
        let d = report(&places(n));
        assert_eq!(
            (d.status, d.errors[0].kind.clone()),
            (Status::Rejected, EK::NoProofFound),
            "{n}"
        );
        d.steps.largest_task.elaboration
    };
    let (at_4, at_8, at_16) = (steps(4), steps(8), steps(16));
    let (first, second) = ((at_8 - at_4) / 4, (at_16 - at_8) / 8);
    assert!(
        second <= first + first / 2,
        "a place costs {first} steps from 4 to 8 places, and {second} from 8 to 16"
    );
    assert!(second < 4_000, "a place costs {second} steps");
}

/// A path between types moves a goal that is a call, also where the line is ill typed with the call opened.
#[test]
fn a_path_between_types_moves_a_call() {
    let map = "data Ls (A : Type 0) : Type 0 where
  nil : Ls A

data Q (X : Type 0) (f : X → ℕ) : Type 0 where
  q : Q X f

K : {X Y : Type 0} → (X → Y) → X → ℕ
K f x = zero

look : {B : Type 0} → Ls (ℕ × B) → ℕ → Ls B
look l n = nil

abbrev Map : Type 0 → Type 0
Map B = Q (Ls (ℕ × B)) (K (look {B = B}))

it : (A B C : Type 0) → A ≡ B → ";
    for (goal, list, status) in [
        ("Map B → Map A", "e", Status::Admitted),
        ("Map A → Map B", "← e", Status::Admitted),
        ("Ls (Map B) → Ls (Map A)", "e", Status::Admitted),
        ("Map C → Map A", "e", Status::Rejected),
    ] {
        let d = report(&format!(
            "{map}{goal}\nit A B C e h = search only ({list}, h)"
        ));
        assert_eq!(d.status, status, "{goal}: {:?}", d.errors);
    }
}

/// A clause has fired, and a round has written what it left. That is still the function's code, where a variable that the code applies stands for an application or a λ.
#[test]
fn a_lemma_fits_the_code_that_a_round_has_written() {
    let lists = "data Ls : Type 0 where
  nil : Ls
  cons : ℕ → Ls → Ls

abbrev map : (ℕ → ℕ) → Ls → Ls
map f nil = nil
map f (cons x xs) = cons (f x) (map f xs)

abbrev app : Ls → Ls → Ls
app nil ys = ys
app (cons x xs) ys = cons x (app xs ys)

map-app : (f : ℕ → ℕ) (l m : Ls) → map f (app l m) ≡ app (map f l) (map f m)
map-app f nil m = λ i. map f m
map-app f (cons x l) m = λ i. cons (f x) (map-app f l m i)

it : (m a b : ℕ) (g : ℕ → ℕ → ℕ) (l k : Ls) (P : Ls → Type 0) → ";
    for (goal, proof, status) in [
        (
            "a ≡ b → map (g a) (app (cons m l) k) ≡ app (map (g b) (cons m l)) (map (g a) k)",
            "e = search (map-app, e)",
            Status::Admitted,
        ),
        (
            "a ≡ b → map (λ x. suc (g x a)) (app (cons m l) k) ≡ app (map (λ x. suc (g x b)) (cons m l)) (map (λ x. suc (g x a)) k)",
            "e = search (map-app, e)",
            Status::Admitted,
        ),
        (
            "g a m ≡ m → ((f : ℕ → ℕ) (u : Ls) → P (cons m (map f u))) → P (map (g a) (cons m l))",
            "d q = simp d (search only q)",
            Status::Admitted,
        ),
        (
            "(h : Ls → Ls) → ((u : Ls) → P u → h (cons m u) ≡ u) → g a m ≡ m → ((f : ℕ → ℕ) (u : Ls) → P (map f u)) → h (map (g a) (cons m l)) ≡ map (g a) l",
            "h c d q = simp (c, d)",
            Status::Admitted,
        ),
        (
            "a ≡ b → map (g a) (app (cons m l) k) ≡ app (map (g b) (cons m l)) (map (g m) k)",
            "e = search (map-app, e)",
            Status::Rejected,
        ),
    ] {
        let d = report(&format!("{lists}{goal}\nit m a b g l k P {proof}"));
        assert_eq!(d.status, status, "{proof}: {:?}", d.errors);
    }
}
