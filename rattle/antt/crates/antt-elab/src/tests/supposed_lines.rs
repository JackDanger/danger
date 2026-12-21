// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prints that suppose `use` lines.

use crate::report::Goal;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

fn run_as(files: &[(&str, &str)], name: &'static str, text: &str) -> Checked {
    let files = files.iter().map(|(n, s)| (n.to_string(), s.to_string()));
    let (mut files, text) = (MemoryModules(files.collect()), text.to_string());
    antt_terms::with_large_stack(move |stack| {
        check_with(&text, name, &mut files, CheckOptions::on(stack))
    })
}

/// `shown`, a text of `g`, and behind a bar the `use` lines that it supposes, if any: `P x | from lib.Low use P`.
pub(super) fn with_its_lines(g: &Goal, shown: &str) -> String {
    let lines = crate::report::lines_needed(&g.uses, std::iter::once(shown));
    let lines: Vec<String> = lines.iter().map(crate::names::use_line).collect();
    match lines.is_empty() {
        true => shown.to_string(),
        false => format!("{shown} | {}", lines.join("; ")),
    }
}

/// [`with_its_lines`] of the goal's type as it is stated.
pub(super) fn glued_with_lines(g: &Goal) -> String {
    with_its_lines(g, &g.goal.as_ref().expect("a goal").glued)
}

/// [`with_its_lines`] of the goal's normal form, if it shows one.
pub(super) fn normal_with_lines(g: &Goal) -> Option<String> {
    let normal = g.goal.as_ref()?.normal.as_ref()?;
    Some(with_its_lines(g, normal))
}

/// What [`with_its_lines`] made, taken apart for pasting: the lines, for the header, and the text.
pub(super) fn lines_and_text(both: &str) -> (String, &str) {
    match both.split_once(" | from ") {
        Some((text, lines)) => (format!("from {}\n", lines.replace("; ", "\n")), text),
        None => (String::new(), both),
    }
}

/// A declaration that binds `words`, for the end of a text. Those words are then not free in it, so an item of such a name is printed by a path and no line is supposed for it.
pub(super) fn spelling(words: &str) -> String {
    format!("\nabbrev spells : Type 1\nspells = ({words} : Type 0) → Type 0\n")
}

/// A goal and a refusal write another module's item by its last name, with the `use` lines under them, and read back once those are in the header. Not a name that the text spells, as a
/// variable or a later declaration, nor the second of two items of one name.
#[test]
fn prints_suppose_use_lines_for_names_that_are_free() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\ninfixl 6 ◌⊕◌\npub ◌⊕◌ : N → N → N\na ⊕ b = a\n\n\
         infix 4 ◌≼◌\npub data ◌≼◌ : N → N → Type 0 where\n\npub dbl : N → N\ndbl n = n\n";
    const OTHER: &str = "from lib.Low use N\n\npub dbl : N → N\ndbl n = n\n";
    const SPEC: &str = "from lib.Low use N, s, ◌⊕◌, ◌≼◌, dbl\nuse lib.Other as O\n\nabbrev pub G : N → Type 0\nG a = (z : N) → (a ⊕ z) ⊕ s a ≼ dbl (O.dbl z)\n";
    let files = [("lib.Low", LOW), ("lib.Other", OTHER), ("lib.Spec", SPEC)];
    for (below, computed, lines) in [
        (
            "",
            "(z : N) → a ⊕ z ⊕ s a ≼ dbl (lib.Other.dbl z)",
            "from lib.Low use N, dbl, s, ◌≼◌, ◌⊕◌",
        ),
        (
            "s : Type 1\ns = Type 0\n\nk : (⊕ : Type 0) → Type 0\nk dbl = dbl\n",
            "(z : N) → lib.Low.◌⊕◌ (lib.Low.◌⊕◌ a z) (lib.Low.s a) ≼ lib.Low.dbl (lib.Other.dbl z)",
            "from lib.Low use N, ◌≼◌",
        ),
    ] {
        let text = |above: &str, body: &str| {
            let text = format!(
                "{above}from lib.Spec use G\n\nf : (a : lib.Low.N) → G a\nf a = {body}\n\n{below}"
            );
            let c = run_as(&files, "lib.App", &text);
            c.decls.into_iter().find(|d| d.name == "f").expect("f")
        };
        let goal = text("", "?").goals.remove(0);
        assert_eq!(goal.computed.as_deref(), Some(computed));
        let said = format!("(to paste this, add: {lines})");
        let shown = crate::report::goal_text(&goal);
        assert!(shown.trim_end().ends_with(&said), "{shown}");
        let pasted = text(
            &format!("{lines}\n"),
            &format!("(let it : {computed} = ? in it)"),
        );
        assert_eq!(pasted.errors, []);
    }
    // (each hole chooses for itself; the lines are gathered unless two goals mean two things by one word)
    let holes = |second: &str| {
        let text = format!(
            "from lib.Low use N, ◌≼◌\n\nf : (a : N) → lib.Low.dbl a ≼ a × {second} a ≼ a\nf a = (?, ?)\n"
        );
        let goals = run_as(&files, "lib.App", &text).decls.remove(0).goals;
        assert!(goals.iter().all(|g| g.goal_text() == "dbl a ≼ a"));
        let all = crate::report::lines_for_all(&goals.iter().collect::<Vec<_>>());
        all.map(|lines| crate::report::to_paste(&lines))
    };
    assert_eq!(holes("lib.Other.dbl"), None);
    let once = holes("lib.Low.dbl");
    assert_eq!(
        once.as_deref(),
        Some("to paste this, add: from lib.Low use dbl")
    );
    let refused = "from lib.Spec use G\n\nf : (a : lib.Low.N) → G a\nf a = λ b. a\n";
    let c = run_as(&files, "lib.App", refused);
    let e = &c.decls[0].errors[0];
    assert!(
        e.words().contains("but this has type `N`")
            && e.words().contains("\n(to paste this, add: from "),
        "{}",
        e.words()
    );
    assert!(e.plain_words().ends_with("has type `lib.Low.N`"), "{e:?}");
}

/// What would be read as something else with the line in the header keeps its path, or the line says `package.`: each goal is pasted under its lines.
#[test]
fn a_supposed_line_changes_the_meaning_of_nothing() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n\ninfixl 6 ◌⊕◌\npub ◌⊕◌ : N → N → N\na ⊕ b = a\n\npub data P : N → N → Type 0 where\n\n\
         pub far : N\nfar = z\n\npub x`y : N\nx`y = z\n";
    let files = |goal: &str| {
        let spec = format!("abbrev pub G : lib.Low.N → Type 0\nG a = {goal}\n");
        let lst = "pub data Lst : Type 0 where\n  it : Lst\n";
        let own = "pub it : lib.Low.N\nit = lib.Low.far\n";
        let all = [
            ("lib.Low", LOW),
            ("lib.Oth", lst),
            ("lib.Lst", own),
            ("far.A", own),
        ];
        let all = all.map(|(name, text)| (name, text.to_string()));
        all.into_iter()
            .chain([("lib.Spec", spec)])
            .collect::<Vec<_>>()
    };
    for (goal, above, below) in [
        ("(b : lib.Low.N) → lib.Low.P lib.Low.far far.A.it", "", ""),
        (
            "lib.Oth.Lst → lib.Low.P lib.Lst.it a",
            "use package.lib.Lst\n",
            "",
        ),
        ("(⊕ : lib.Low.N) → lib.Low.P (lib.Low.◌⊕◌ ⊕ a) a", "", ""),
        (
            "(b : lib.Low.N) → lib.Low.P a b",
            "",
            "lib : Type 1\nlib = Type 0\n",
        ),
    ] {
        let files = files(goal);
        let files: Vec<_> = files.iter().map(|(n, t)| (*n, t.as_str())).collect();
        let run = |lines: &str, body: &str| {
            let text = format!(
                "{lines}{above}from package.lib.Spec use G\n\nf : (a : package.lib.Low.N) → G a\nf a = {body}\n\n{below}"
            );
            run_as(&files, "lib.App", &text)
        };
        let g = run("", "?").decls.remove(0).goals.remove(0);
        let lines = g.uses.iter().map(|u| crate::names::use_line(u) + "\n");
        let shown = g.computed.as_ref().expect("computed");
        let c = run(
            &lines.collect::<String>(),
            &format!("(let it' : {shown} = ? in it')"),
        );
        let refused = c.decls.iter().flat_map(|d| &d.errors).next();
        assert!(
            c.stopped.is_none() && refused.is_none(),
            "{shown}: {refused:?}"
        );
    }
    let text = "r : lib.Low.P lib.Low.x`y lib.Low.far\nr = lib.Low.far\n";
    let c = run_as(&[("lib.Low", LOW)], "lib.App", text);
    let said = c.decls[0].errors[0].words();
    assert!(
        said.ends_with("from lib.Low use N, P, far, x`y)") && !said.contains("computed"),
        "{said}"
    );
    // (a block's parameter hides the library; `words()` panics if the data and the words differ)
    let text =
        "mod _ (lib : Type 0) where\n  r : package.lib.Low.N → Type 0\n  r = package.lib.Low.far\n";
    let c = run_as(&[("lib.Low", LOW)], "lib.App", text);
    let said = c.decls[0].errors[0].words();
    assert!(said.ends_with("from package.lib.Low use N)"), "{said}");
}

#[test]
fn an_operator_with_a_part_twice_is_written_before_its_operands() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n\ninfixr 6 ◌⊹◌⊹◌\npub ◌⊹◌⊹◌ : N → N → N → N\n◌⊹◌⊹◌ a b c = b\n\n\
         pub ‖◌‖ : N → N\n‖◌‖ a = a\n\npub s : N → N\ns a = a\n\npub data P (n : N) : Type 0 where\n\n\
         abbrev pub G : N → Type 0\nG a = P (◌⊹◌⊹◌ a (◌⊹◌⊹◌ a z z) (‖◌‖ (s (‖◌‖ a))))\n";
    let run = |lines: &str, body: &str| {
        let text =
            format!("{lines}from lib.Low use G\n\nf : (a : lib.Low.N) → G a\nf a = {body}\n");
        run_as(&[("lib.Low", LOW)], "lib.App", &text)
            .decls
            .remove(0)
    };
    let shown = normal_with_lines(&run("", "?").goals[0]).expect("computed");
    let (lines, text) = lines_and_text(&shown);
    assert_eq!(text, "P (◌⊹◌⊹◌ a (◌⊹◌⊹◌ a z z) (‖◌‖ (s (‖◌‖ a))))");
    let pasted = run(&lines, &format!("let it : {text} = ? in it"));
    assert_eq!(pasted.errors, []);
}

#[test]
fn no_lines_are_gathered_over_a_goal_that_shows_a_part() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n\ninfix 5 case◌of◌«←»◌\npub case◌of◌«←»◌ : N → N → N → N\ncase◌of◌«←»◌ a b c = a\n\n\
         pub data P (n : N) : Type 0 where\n\nabbrev pub G : Type 0\nG = P (case◌of◌«←»◌ z z z)\n";
    let gathered = |bound: &str| {
        let other =
            format!("abbrev pub H : Type 0\nH = ({bound} : lib.Low.N) → lib.Low.P {bound}\n");
        let text = "f : lib.Low.G\nf = ?\n\ng : lib.Other.H\ng = ?\n";
        let c = run_as(&[("lib.Low", LOW), ("lib.Other", &other)], "lib.App", text);
        let goals: Vec<_> = c.decls.iter().flat_map(|d| &d.goals).collect();
        crate::report::lines_for_all(&goals).is_some()
    };
    assert!(gathered("n") && !gathered("of") && !gathered("«←»"));
}

/// Under a refusal that is cut the `use` lines name only what it still shows; as data it keeps them all. One that is whole keeps its lines, however it is broken.
#[test]
fn a_name_that_is_cut_away_gets_no_line() {
    const LOW: &str = "pub data N : Type 0 where\n  mid : N\n  two : N → N → N\n  x`y : N\n\npub data P (n : N) : Type 0 where\n";
    let nest = |inner: String| (0..150).fold(inner, |t, _| format!("lib.Low.two a ({t})"));
    let long = format!(
        "lib.Low.two ({}) ({})",
        nest("lib.Low.mid".into()),
        nest("a".into())
    );
    let text = format!("r : (a : lib.Low.N) → lib.Low.P ({long})\nr a = a\n");
    let c = run_as(&[("lib.Low", LOW)], "lib.App", &text);
    let e = &c.decls[0].errors[0];
    let said = e.words();
    assert!(said.ends_with("from lib.Low use N, P, mid, two)"), "{said}");
    let shown = crate::report::laid_out(&e.message, 0).join("\n");
    assert!(shown.ends_with("from lib.Low use N, P, two)"), "{shown}");
    let wide = (0..40).fold("lib.Low.x`y".to_string(), |t, _| {
        format!("lib.Low.two a ({t})")
    });
    let text = format!("r : (a : lib.Low.N) → lib.Low.P ({wide})\nr a = a\n");
    let c = run_as(&[("lib.Low", LOW)], "lib.App", &text);
    let shown = crate::report::laid_out(&c.decls[0].errors[0].message, 0).join("\n");
    assert!(
        shown.ends_with("from lib.Low use N, P, two, x`y)"),
        "{shown}"
    );
}

/// A note has no line under it, so it keeps the paths; and what two sides compute to is still added as data.
#[test]
fn notes_keep_their_paths() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub one : N\none = z\n\nabbrev pub Two : Type 0\nTwo = N × N\n";
    let text = "x : lib.Low.N\nx = search (lib.Low.one)\n\ny : lib.Low.N → lib.Low.Two\ny a = a\n";
    let c = run_as(&[("lib.Low", LOW)], "lib.App", text);
    let note = c.decls[0].noted[0].words();
    assert!(note.contains("data, `lib.Low.one`,"), "{note}");
    let e = &c.decls[1].errors[0];
    let said = "the two types are `N × N` (expected) and `N` (found)";
    assert!(e.words().contains(said), "{}", e.words());
    let mut data = serde_json::json!({});
    crate::report::matter_json(&mut data, &e.message, &|_| serde_json::Value::Null);
    assert_eq!(
        data["matter"]["added"][0]["form"], "what-they-compute",
        "{data}"
    );
}

/// A refusal still says what a call of another module's operator waits for.
#[test]
fn a_short_call_is_told_what_it_waits_for() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\ninfixl 6 ◌⊕◌\nabbrev pub ◌⊕◌ : N → N → N\na ⊕ z = a\na ⊕ s b = s (a ⊕ b)\n";
    let text = "f : (a b : lib.Low.N) → Id lib.Low.N (lib.Low.◌⊕◌ a b) a\nf a b = Prim.refl\n";
    let c = run_as(&[("lib.Low", LOW)], "lib.App", text);
    let said = c.decls[0].errors[0].words();
    assert!(said.contains("`a ⊕ b` computes no further"), "{said}");
}

/// A line names a module that the header already takes names from, if that passes the item on under its own name (a field of that name is another thing), and the header takes nothing from the item's own module.
#[test]
fn a_line_names_a_module_of_the_header_that_passes_the_item_on() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n\ninfixl 6 ◌⊕◌\npub ◌⊕◌ : N → N → N\na ⊕ b = a\n\npub data P (n : N) : Type 0 where\n\npub y : N\ny = z\n\npub record R : Type 0 where\n  pub z : N\n";
    const FACE: &str = "pub from lib.Low use N, P, ◌⊕◌, z as y, R.z\nfrom lib.Low use y as x\n\nabbrev pub G : Type 0\nG = P (y ⊕ x ⊕ y)\n";
    let files = [("lib.Low", LOW), ("lib.Face", FACE)];
    for (header, lines) in [
        (
            "from lib.Face use G",
            "from lib.Face use P, ◌⊕◌; from lib.Low use y, z",
        ),
        (
            "from lib.Face use G\nfrom lib.Low use N",
            "from lib.Low use P, y, z, ◌⊕◌",
        ),
    ] {
        let goal = |above: &str, body: &str| {
            let text = format!("{above}{header}\n\nf : G\nf = {body}\n");
            run_as(&files, "lib.App", &text).decls.remove(0)
        };
        let shown = normal_with_lines(&goal("", "?").goals[0]).expect("computed");
        assert_eq!(shown, format!("P (z ⊕ y ⊕ z) | {lines}"));
        let (lines, text) = lines_and_text(&shown);
        let pasted = goal(&lines, &format!("let it : {text} = ? in it"));
        assert_eq!(pasted.errors, []);
    }
}

/// An instance keeps its path: a line that brought it would change what a look-up finds.
#[test]
fn no_line_is_supposed_for_an_instance() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n\npub data P (n : N) : Type 0 where\n\ninstance pub it : N\nit = z\n";
    let text = "f : lib.Low.P lib.Low.it\nf = ?\n";
    let c = run_as(&[("lib.Low", LOW)], "lib.App", text);
    let shown = glued_with_lines(&c.decls[0].goals[0]);
    assert_eq!(shown, "P lib.Low.it | from lib.Low use P");
}

/// A name that ends an instance argument gets its line.
#[test]
fn a_name_before_a_closing_instance_bracket_gets_its_line() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n\npub data P ⦃n : N⦄ : Type 0 where\n\npub it : N\nit = z\n";
    let text = "f : lib.Low.P ⦃n = lib.Low.it⦄\nf = ?\n";
    let c = run_as(&[("lib.Low", LOW)], "lib.App", text);
    let shown = glued_with_lines(&c.decls[0].goals[0]);
    assert_eq!(shown, "P ⦃n = it⦄ | from lib.Low use P, it");
}

/// Below `open p use *` a word that the file doesn't spell may mean a field of `p`, so an item keeps its path there.
#[test]
fn no_line_is_supposed_below_a_star() {
    const LOW: &str = "pub data N : Type 0 where\n\npub f : N → N\nf n = n\n\npub record Par : Type 0 where\n  pub f : N → N\n\n\
         abbrev pub T : Par → N → Type 0\nT p n = Id N (f n) (p.f n)\n";
    let text = "from lib.Low use N, Par, T\n\nrecord R : Type 0 where\n  p : Par\n  open p use *\n  n : N\n  x : (y : T p n) → Id (T p n) y ?\n";
    let c = run_as(&[("lib.Low", LOW)], "lib.App", text);
    let shown = normal_with_lines(&c.decls[0].goals[0]);
    assert_eq!(shown.as_deref(), Some("Id N (lib.Low.f n) (p.f n)"));
}
