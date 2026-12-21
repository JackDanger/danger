// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A text that is cut at the display's cap is printed in full, operators prefix, only in the LEAF in which it is cut. The leaves before it are shown whole,
//! and read as they would in the whole text (`antt_text::show`, `Leaves`).

use crate::session::{CheckOptions, Checked, DeclReport, MemoryModules, check_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

data L (A : Type 0) : Type 0 where
  nil : L A
  cons : A → L A → L A

abbrev len : {A : Type 0} → L A → ℕ
len nil = zero
len (cons x xs) = suc (len xs)

abbrev ten : ℕ → ℕ
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))

abbrev hundred : ℕ → ℕ
hundred n = ten (ten (ten (ten (ten (ten (ten (ten (ten (ten n)))))))))

abbrev Row : ℕ → L ℕ → ℕ → Type 0
Row x s zero = Unit {0}
Row x s (suc n) = (x + len s ≡ x) × Row x s n

abbrev Fun : ℕ → L ℕ → ℕ → Type 0
Fun x s zero = Unit {0}
Fun x s (suc n) = (x + len s ≡ x) → Fun x s n

";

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

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// The numeral of `n` hundreds, as a term.
fn hundreds(n: usize) -> String {
    format!("{}zero{}", "(hundred ".repeat(n), ")".repeat(n))
}

/// The normal form of the first goal of `name`.
fn normal(c: &Checked, name: &str) -> String {
    let shown = decl(c, name).goals[0].goal.as_ref().expect("a type");
    shown.normal.clone().expect("a normal form")
}

/// A long tuple type, and a long function type: every component that is shown whole has its operator in its places and its implicit argument left out.
#[test]
fn the_leaves_before_the_cut_read_as_in_the_whole_text() {
    // (800 leaves of some 105 bytes, by a long name: more than a goal's record holds, in few steps)
    let (many, x) = (hundreds(8), "x".repeat(40));
    let c = check(&format!(
        "short : ({x} : ℕ) (s : L ℕ) → Row {x} s (suc (suc zero))
short {x} s = ?

long : ({x} : ℕ) (s : L ℕ) → Row {x} s {many}
long {x} s = ?

arrows : ({x} : ℕ) (s : L ℕ) → Fun {x} s {many}
arrows {x} s = ?
"
    ));
    let leaf = &format!("Path ℕ ({x} + len s) {x}");
    assert_eq!(
        normal(&c, "short"),
        format!("{leaf} × ({leaf} × Unit {{0}})")
    );
    for (name, between) in [("long", " × ("), ("arrows", " → ")] {
        let text = normal(&c, name);
        assert!(text.ends_with(antt_text::print::CUT_MARKER), "{text}");
        assert!(
            text.starts_with(&format!("{leaf}{between}{leaf}{between}{leaf}{between}")),
            "{text}"
        );
        // (at most the one leaf in which the text is cut is written in full)
        let in_full = text.matches("◌+◌").count() + text.matches("{A = ℕ}").count();
        assert!(in_full <= 2, "{in_full}: {text}");
        let whole = text.matches(leaf).count();
        assert!(whole > 500, "{whole}: {text}");
    }
}

/// The leaf in which the text is cut is printed in full: the argument that tells an implicit one may be what the cut took
/// away. The leaf before it is not.
#[test]
fn the_leaf_that_is_cut_is_printed_in_full() {
    // (800 summands of some 93 bytes, by a long name)
    let (many, x) = (hundreds(8), "x".repeat(80));
    let c = check(&format!(
        "abbrev sum : ℕ → L ℕ → ℕ → ℕ
sum x s zero = x
sum x s (suc n) = x + len s + sum x s n

two : ({x} : ℕ) (s : L ℕ) → ({x} + len s ≡ {x}) × (sum {x} s {many} ≡ {x})
two {x} s = ?
"
    ));
    let text = normal(&c, "two");
    assert!(text.ends_with(antt_text::print::CUT_MARKER), "{text}");
    let (first, second) = text.split_once(" × ").expect("two components");
    assert_eq!(first, format!("Path ℕ ({x} + len s) {x}"));
    assert!(
        second.starts_with(&format!("Path ℕ (◌+◌ (◌+◌ {x} (len {{A = ℕ}} s)) ")),
        "{text}"
    );
    assert!(!second.contains(" + "), "{text}");
}

/// A goal's record holds far more of a text than a message quotes, so a type of some kilobytes is whole in it. `antt check` shows it whole too, and it pastes back.
#[test]
fn a_goal_of_some_kilobytes_is_whole() {
    let src = format!(
        "long : (x : ℕ) (s : L ℕ) → Row x s {}\nlong x s = ?\n",
        hundreds(3)
    );
    let c = check(&src);
    let text = normal(&c, "long");
    assert!(
        text.len() > crate::report::SHOWN_CAP && text.len() < crate::report::WHOLE_IN_TEXT,
        "{}",
        text.len()
    );
    assert!(!text.contains('…'), "{text}");
    let g = &decl(&c, "long").goals[0];
    assert!(!g.goal.as_ref().expect("a type").cut);
    assert!(!crate::report::goal_text(g).contains('…'));
    let pasted = check(&format!(
        "{src}\nagain : (x : ℕ) (s : L ℕ) → {text}\nagain = long\n"
    ));
    let d = decl(&pasted, "again");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
}

/// A text that is too long for `antt check` to show whole is whole in the record all the same. The check shows how it begins, how long it is and where the whole is.
#[test]
fn a_goal_too_long_to_show_is_whole_in_the_record() {
    let c = check(&format!(
        "long : (x : ℕ) (s : L ℕ) → Row x s {}\nlong x s = ?\n",
        hundreds(10)
    ));
    let text = normal(&c, "long");
    assert!(
        text.len() > crate::report::WHOLE_IN_TEXT && text.len() < crate::report::GOAL_PRINT_CAP,
        "{}",
        text.len()
    );
    assert!(!text.contains('…'), "{text}");
    let g = &decl(&c, "long").goals[0];
    let note = format!(
        "…[cut: the first 4096 of {} bytes are shown; `antt report` has all of it]",
        text.len()
    );
    let forms = crate::report::shown_text(g.goal.as_ref().expect("a type"));
    assert!(forms.ends_with(&format!("{note})")), "{forms}");
    // (What the check shows of this goal is its display by shape, as far as the room's lines go. That says where the whole is, too.)
    let shown = crate::report::goal_text(g);
    assert!(
        shown.len() <= crate::report::WHOLE_IN_TEXT + 1_000 && shown.contains("`antt report` has"),
        "{shown}"
    );
}

/// A host chooses how much is shown, and what the reader is pointed to. Its words stand in the cut line and under a display that leaves something out; with none, both
/// lines end before them.
#[test]
fn a_host_chooses_how_much_of_a_goal_is_shown() {
    use crate::report::{GOAL_CAP, SHOWN_CAP, TextRoom, goal_text, goal_text_in};
    let c = check(&format!(
        "long : (x : ℕ) (s : L ℕ) → Row x s {}\nlong x s = ?\n",
        hundreds(10)
    ));
    let g = &decl(&c, "long").goals[0];
    assert_eq!(goal_text_in(g, &TextRoom::default()), goal_text(g));
    // (the display of 400 lines leaves something out, and says where more is)
    let own = TextRoom {
        elsewhere: Some("`host show`"),
        ..TextRoom::default()
    };
    let shown = goal_text_in(g, &own);
    assert!(
        shown.contains(
            "A hole further in shows more; `host show` has the stated and the computed type"
        ) && !shown.contains("antt report"),
        "{shown}"
    );
    // (a display that is longer than a text may be gives way to the two forms, a line each: the computed form first, cut, and the stated type under it, whole if the room holds it)
    let little = TextRoom {
        whole: SHOWN_CAP,
        ..own
    };
    let shown = goal_text_in(g, &little);
    assert!(
        shown.contains(
            " bytes are shown; `host show` has all of it]\n    (computed from: Row x s ("
        ),
        "{shown}"
    );
    assert!(shown.len() < 2 * SHOWN_CAP + 1_000, "{}", shown.len());
    let silent = TextRoom {
        elsewhere: None,
        ..little
    };
    let shown = goal_text_in(g, &silent);
    assert!(
        shown.contains(" bytes are shown]\n") && !shown.contains("host show"),
        "{shown}"
    );
    // (all that the record holds: a display that leaves something out gives way to the computed form on one line, whole)
    let all = TextRoom {
        whole: GOAL_CAP,
        ..own
    };
    let computed = g.computed.as_deref().expect("a computed form");
    // (in a larger room that does not hold that form whole, the display stays)
    let between = TextRoom {
        whole: computed.len() - 1,
        ..own
    };
    assert!(between.whole > crate::report::WHOLE_IN_TEXT);
    assert!(goal_text_in(g, &between).contains("A hole further in shows more"));
    let shown = goal_text_in(g, &all);
    assert!(
        shown.contains(&format!("  ⊢ {computed}\n    (computed from: Row x s ("))
            && !shown.contains('…'),
        "{shown}"
    );
    // (a form that the record itself cuts is no whole line, whatever the room: the display stays)
    let c = check(&format!(
        "longer : (x : ℕ) (s : L ℕ) → Row x s {}\nlonger x s = ?\n",
        hundreds(40)
    ));
    let g = &decl(&c, "longer").goals[0];
    let computed = g.computed.as_deref().expect("a computed form");
    assert!(
        computed.ends_with(antt_text::print::CUT_MARKER),
        "{}",
        computed.len()
    );
    assert!(goal_text_in(g, &all).contains("A hole further in shows more"));
}

/// A line of the context is a text of the record like the type: whole in the record, and in the check's text whole or short.
#[test]
fn a_long_line_of_the_context_is_shown_whole_or_short() {
    let arrows = |n: usize| "ℕ → ".repeat(n) + "ℕ";
    let c = check(&format!(
        "some : ({}) → ℕ\nsome f = ?\n\nmany : ({}) → ℕ\nmany f = ?\n",
        arrows(1_000),
        arrows(2_500)
    ));
    for (name, n, whole) in [("some", 1_000, true), ("many", 2_500, false)] {
        let g = &decl(&c, name).goals[0];
        let ty = g.context[0].ty.as_ref().expect("a type");
        assert_eq!((ty.glued.as_str(), ty.cut), (arrows(n).as_str(), false));
        // (whole, it is filled over lines: the same words)
        let lines = crate::report::context_lines(g);
        let words = |text: &str| {
            text.split_whitespace()
                .map(str::to_string)
                .collect::<Vec<_>>()
        };
        let all = words(&lines.join(" ")) == words(&format!("f : {}", arrows(n)));
        assert_eq!(all, whole, "{lines:#?}");
        assert_eq!(lines.len() > 1, whole, "{lines:#?}");
        assert_eq!(
            lines[0].ends_with(" bytes are shown; `antt report` has all of it]"),
            !whole,
            "{lines:#?}"
        );
    }
}

/// A message quotes no more of a term than it did: a type that a goal's record holds whole is cut in a refusal.
#[test]
fn a_message_still_stops_where_it_did() {
    let arrows = "ℕ → ".repeat(1_000) + "ℕ";
    let c = check(&format!(
        "held : ({arrows}) → ℕ\nheld f = ?\n\nbad : ({arrows}) → ℕ\nbad f = f\n"
    ));
    let ty = decl(&c, "held").goals[0].context[0]
        .ty
        .as_ref()
        .expect("a type");
    assert!(!ty.cut && ty.glued.len() > crate::report::SHOWN_CAP);
    let said = decl(&c, "bad").errors[0].message.to_string();
    assert!(said.contains(antt_text::print::CUT_MARKER), "{said}");
    assert!(
        said.len() < crate::report::SHOWN_CAP + 200,
        "{}",
        said.len()
    );
}
