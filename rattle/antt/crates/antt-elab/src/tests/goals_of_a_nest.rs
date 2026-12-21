// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A goal whose type holds a nest of calls whose implicit arguments hold one another.
//!
//! In `step {n} {t} w` each of `n`, `t` and `w` holds the level below. So a nest of N steps is a small graph (508 nodes at ten) and a tree of
//! some 3ᴺ nodes. Its text leaves `n` and `t` out, since the type of `w` tells them, and has seven bytes a level. What a goal costs to show goes by the graph and by the
//! text: the tree is never written.

use crate::report::Goal;
use crate::session::{CheckOptions, Checked, DeclReport, MemoryModules, check_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tag : ℕ → Type 0 where
  tag : (n : ℕ) → Tag n

data One : Type 0 where
  one : One

data Way : (n : ℕ) → Tag n → Type 0 where
  base : Way zero (tag zero)
  more : (n : ℕ) (t : Tag n) → Way n t → (k : ℕ) (u : Tag k) → Way k u

done : {n : ℕ} {t : Tag n} → Way n t → One
done _ = one

mod _ {n : ℕ} {t : Tag n} (w : Way n t) where
  up : ℕ
  up = suc n

  upt : Tag up
  upt = tag up

  step : Way up upt
  step = more n t w up upt

data Q : One → Type 0 where
  q : (o : One) → Q o

same : {o : One} → Q o → Q o → One
same _ _ = one

";

/// `done (step (… (step inner)))`, with `deep` steps.
fn nest(deep: usize, inner: &str) -> String {
    let steps = (0..deep).fold(inner.to_string(), |w, _| format!("(step {w})"));
    format!("done {steps}")
}

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(
            &src,
            "lib.App",
            &mut MemoryModules(Default::default()),
            options,
        )
    })
}

fn a(c: &Checked) -> &DeclReport {
    (c.decls.iter().find(|d| d.name == "a")).unwrap_or_else(|| panic!("no a: {:?}", c.stopped))
}

/// The one goal of `a`, which is whole.
fn goal(c: &Checked) -> (&Goal, &str) {
    let [goal] = &a(c).goals[..] else {
        panic!("one goal: {:#?}", a(c).goals)
    };
    let shown = goal.goal.as_ref().expect("a type");
    assert!(!shown.cut, "cut at {} bytes", shown.glued.len());
    (goal, &shown.glued)
}

/// `text`, in which `?` stands once, with `print` read at the hole as the hole's type: whether antt takes it.
fn reads_back(text: &str, print: &str) -> bool {
    let pasted = text.replacen('?', &format!("{{! let hh : {print} = ?rest in hh !}}"), 1);
    let c = check(&pasted);
    let probes: Vec<bool> = (a(&c).goals.iter())
        .filter_map(|g| Some(g.probe.as_ref()?.fits))
        .collect();
    probes == [true]
}

/// The texts: the nest is solved before the hole is met; after it, so that the record is filled in when the task ends; it is written in a `let`'s annotation; and it stands
/// over variables of the context, so that each solution is put in at arguments that it mentions. With each, what stands innermost in the print: a constructor of an
/// indexed family does not tell its indices, a variable with a line in the record does.
fn texts(deep: usize) -> [(String, &'static str); 4] {
    let (closed, open) = (nest(deep, "base"), nest(deep, "b"));
    let over = "a : (k : ℕ) (u : Tag k) → Way k u → One\na k u b";
    [
        (
            format!("a : ℕ → One\na w = same (q ({closed})) ?\n"),
            "base",
        ),
        (
            format!("a : ℕ → One\na w = same ? (q ({closed}))\n"),
            "base",
        ),
        (
            format!("a : ℕ → One\na w = let v : Q ({closed}) = ? in one\n"),
            "base",
        ),
        (format!("{over} = same ? (q ({open}))\n"), "b"),
    ]
}

/// At 24 steps the tree has 3²⁴ nodes, so every implicit argument but the innermost few is too large to copy (`antt_text::show::Node::Uncopied`). It stands only in what the
/// text leaves out: the text is whole, and antt reads it back at the hole as the hole's type.
#[test]
fn the_goal_is_the_text_that_one_would_write_and_reads_back() {
    for deep in [6, 24] {
        for (text, innermost) in texts(deep) {
            let c = check(&text);
            let (_, shown) = goal(&c);
            assert_eq!(shown, format!("Q ({})", nest(deep, innermost)), "{text}");
            assert!(reads_back(&text, shown), "{text}");
        }
    }
}

/// Over a hole, the blanks that the nest holds are bound once, and the rest is left out beside their variables.
#[test]
fn a_nest_over_a_hole_is_shown_whole() {
    for deep in [6, 12, 24] {
        let c = check(&format!(
            "a : ℕ → One\na w = same ? (q ({}))\n",
            nest(deep, "?in")
        ));
        let shown = a(&c).goals[0].goal.as_ref().expect("a type");
        let ends = format!("Q ({})", nest(deep, "b''"));
        assert!(
            !shown.cut && shown.glued.ends_with(&ends),
            "{}",
            shown.glued
        );
    }
}

/// Twice as deep a nest costs less than four times as much. (As a tree it is 3¹² times as large: walked so, the first text took 2.7 million steps at 12.) Where the hole is
/// met after the nest is solved, the steps hold one try at writing the tree out, which stops at `SHOWN_STEPS`.
#[test]
fn the_steps_grow_with_the_graph_and_not_with_the_tree() {
    for ((shallow, _), (deep, _)) in texts(12).into_iter().zip(texts(24)) {
        let steps = |text: &str| a(&check(text)).steps.elaboration;
        let (at_12, at_24) = (steps(&shallow), steps(&deep));
        assert!(
            at_24 < 4 * at_12 && at_24 < 150_000,
            "{at_12} steps at 12, {at_24} at 24:\n{deep}"
        );
    }
}

/// The nest in a hypothesis: its line shows the type and the value as one would write them, and the goal beside it is shown.
#[test]
fn a_hypothesis_that_holds_the_nest_is_shown() {
    let text = format!("a : ℕ → One\na w = let v = q ({}) in ?\n", nest(24, "base"));
    let c = check(&text);
    let (goal, shown) = goal(&c);
    assert_eq!(shown, "One");
    let v = goal.context.iter().find(|e| e.name == "v").expect("v");
    let written = nest(24, "base");
    let (ty, value) = (
        v.ty.as_ref().expect("a type"),
        v.value.as_ref().expect("a value"),
    );
    assert_eq!((&*ty.glued, ty.cut), (&*format!("Q ({written})"), false));
    assert_eq!(
        (&*value.glued, value.cut),
        (&*format!("q ({written})"), false)
    );
    // (two tries that stop at `SHOWN_STEPS` are in it: at the tree, and at the tree with the `let`s above `v` named, of which there are none)
    let steps = a(&c).steps.elaboration;
    assert!(steps < 2 * crate::elab::SHOWN_STEPS + 60_000, "{steps}");
}

/// A written `let` that names the nest is shown by its name, as it is without the graph: the graph is tried after the `let`s. What the name stands
/// for mentions `w`, which a later binder hides here: written out, it would not read back.
#[test]
fn a_let_that_names_the_nest_is_shown_by_its_name() {
    let text = format!(
        "c2 : ℕ → One → One\nc2 _ o = o\n\na : ℕ → One\na w =\n  let t : One = c2 w ({}) in\n  \
         let w : ℕ = zero in\n  let h : Q t = ? in one\n",
        nest(10, "base")
    );
    let c = check(&text);
    let (_, shown) = goal(&c);
    assert_eq!(shown, "Q t");
    assert!(reads_back(&text, shown));
}

/// Where what is large is WRITTEN, the graph does not help: its text would be cut. It is not taken, and the record is made as it is without it: here the written `let`s are
/// named. That costs one reading of the graph, beside the try at writing the tree out. At 16 levels the tree takes just more steps to write out than
/// it is granted, most of them to compute the sums: read AFTER the graph, which has computed them, it is written within the grant, and its text is cut. So the tree is tried
/// first, with nothing before it.
#[test]
fn a_goal_whose_text_would_be_cut_names_the_lets() {
    for deep in [16, 24] {
        let sums: String = (1..deep)
            .map(|k| format!("  let w{} : ℕ = w{k} + w{k} in\n", k + 1))
            .collect();
        let text = format!(
            "infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
             data P (n : ℕ) : Type 0 where\n  mkP : P n\n\n\
             a : ℕ → One\na k =\n  let w1 : ℕ = k in\n{sums}  let h : P w{deep} = ? in one\n"
        );
        let c = check(&text);
        assert_eq!(goal(&c).1, format!("P w{deep}"));
        let steps = a(&c).steps.elaboration;
        assert!(steps < crate::elab::SHOWN_STEPS + 10_000, "{steps}");
    }
}

/// Forty written `let`s that each hold a nest, and a hole. Each line's type loses a try at its tree before it comes to its graph, where without the graph the first of
/// them ends the record. The graphs of one record have one grant among them: when it is spent the next such line says that its type is too large to write out, and the lines after it
/// are granted less. So the showing of a goal does not cost a sketch the step limit.
#[test]
fn the_graphs_of_one_record_have_one_grant() {
    let lets: String = (0..40)
        .map(|k| format!("  let v{k} = q ({}) in\n", nest(10, "base")))
        .collect();
    let c = check(&format!("a : ℕ → One\na w =\n{lets}  ?\n"));
    assert_eq!(goal(&c).1, "One");
    let steps = a(&c).steps.elaboration;
    assert!(steps < 40 * crate::elab::SHOWN_STEPS, "{steps}");
}
