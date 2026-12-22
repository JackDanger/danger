// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks of `use` lines in a header (docs/packaging.md §1.1).

use super::modules::{Tree, roots_checked};
use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

const DEFS: &str =
    "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub record Bag : Type 0 where\n  pub size : ℕ\n";
const CARD: &str = "from L.Defs use ℕ, zero, Bag\n\nunfoldable pub card : Bag → ℕ\ncard x = x.size\n\nunfoldable pub size : Bag → ℕ\nsize x = zero\n\nunfoldable pub Bag-empty : Bag\nBag-empty = record { size = zero }\n";
const BAG: &str = "mod Bag where\n  unfoldable pub from L.Card use card, Bag-empty as empty\n";

/// Checks `entry` as the module `name`, beside the two above and `more`.
fn run(more: &[(&str, &str)], name: &str, entry: &str) -> Checked {
    let all = [
        ("L.Defs", DEFS),
        ("L.Card", CARD),
        ("L.At", "mod At (A : Type 0) where\n"),
    ];
    let map: Map<String, String> = (all.iter().chain(more))
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let (entry, name) = (entry.to_string(), name.to_string());
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions::on(stack);
        check_with(&entry, &name, &mut MemoryModules(map), opts)
    })
}

/// What stopped the text, or its first error; empty if it is accepted.
fn refusal(more: &[(&str, &str)], name: &str, entry: &str) -> String {
    let c = run(more, name, entry);
    let rejected = c.decls.iter().filter(|d| d.status != Status::Admitted);
    let first = (c.stopped.iter())
        .chain(rejected.flat_map(|d| &d.errors))
        .next();
    first.map_or(String::new(), |e| e.message.to_string())
}

#[test]
fn it_gathers_names_under_one() {
    const X: &str = "\nx : L.Defs.ℕ\nx = Bag.card Bag.empty\n";
    for accepted in [
        format!("{BAG}{X}"),
        format!("{BAG}\ninfixl 6 ◌-◌\ninfix 9 -◌\n◌-◌ : ⊥ → ⊥ → ⊥\na - b = a\n\n-◌ : ⊥ → ⊥\n- a = a\n\nx : ⊥ → ⊥\nx a = a - a\n\ny : ⊥ → ⊥\ny a = - a\n"),
        "mod Dec where\n  pub from L.Defs use zero\nmod M where\n  x : Dec ⊥ → L.Defs.ℕ\n  x _ = Dec.zero\n".into(),
        format!(
            "mod Bag where\n  pub from L.Card use card,\n    Bag-empty as empty\nfrom Bag use card\n{X}"
        ),
        format!("{BAG}\nx : L.Defs.ℕ\nx = L.Card.size Bag.empty\n"),
        // (beside the type, whose members come first; a line below may go through it)
        format!("from L.Defs use ℕ, Bag\n{BAG}{X}\ny : Bag → ℕ\ny = Bag.size\n"),
        format!("{BAG}from Bag use card\n\nx : L.Defs.ℕ\nx = card Bag.empty\n"),
        format!(
            "from L.Defs use ℕ, zero\n{BAG}\nz : Id ℕ (Bag.card Bag.empty) zero\nunfolding Bag.card Bag.empty\nz = refl\n"
        ),
        // (the file's names, its own and a block's above head its paths)
        format!("use L.Card as C\nmod Bag where\n  pub from C use card, Bag-empty as empty\n{X}"),
        format!("mod Bag where\n  use L.Card as C\n  pub from C use card, Bag-empty as empty\n{X}"),
        format!("{BAG}mod A where\n  pub from Bag use card\n\nx : L.Defs.ℕ\nx = A.card Bag.empty\n"),
        format!("mod P {{u}} (A : Type u) where\n{BAG}\nx : A → A\nx a = a\n"),
        format!(
            "mod P where\nmod P where\n  pub from L.Card use card\n{BAG}\nx : L.Defs.ℕ\nx = P.card Bag.empty\n"
        ),
    ] {
        assert_eq!(refusal(&[], "P", &accepted), "", "{accepted}");
    }
    for (refused, with) in [
        (
            format!("mod Bag where\n  from L.Card use card, Bag-empty as empty\n{X}"),
            "has no `card`",
        ),
        (
            format!("{BAG}use L.Defs\n"),
            "stands at the top of its file",
        ),
        (format!("{BAG}mod Kid\n"), "stands at the top of its file"),
        (format!("use L.Card as Bag\n{BAG}"), "is already a name"),
        (
            "mod B where\n  pub use L.Card\n".into(),
            "by the header alone",
        ),
        ("mod B where\n  use L.At ..\n".into(), "cannot bring syntax"),
        (
            "mod B where\n  from L use syntax ⟦◌⟧\n".into(),
            "cannot bring syntax",
        ),
    ] {
        let why = refusal(&[], "P", &refused);
        assert!(!why.is_empty() && why.contains(with), "{refused}: {why}");
    }
}

#[test]
fn others_reach_it_through_its_parent() {
    let public = format!("pub from L.Defs use ℕ, Bag\npub {BAG}");
    let (shown, private) = ([("L.P", &*public)], [("L.P", BAG)]);
    let terms = "\nx : L.Defs.ℕ\nx = L.P.Bag.card L.P.Bag.empty\n";
    let lines = "use L.P.Bag as B\nfrom L.P.Bag use card\n\nx : L.Defs.ℕ\nx = card B.empty\n";
    for text in [terms, lines] {
        assert_eq!(refusal(&shown, "M", text), "");
        assert_eq!(refusal(&private, "L.P.Below", text), "");
        let why = refusal(&private, "M", text);
        assert!(why.contains("private to `L.P`"), "{why}");
    }
    // (the type's members come first there too, and a glob brings the type alone)
    let member = "from L.P.Bag use size\n\nx : L.P.ℕ\nx = size L.P.Bag.empty\n";
    assert_eq!(refusal(&shown, "M", member), "");
    let globbed = |more: &str| {
        let text = format!("pub from L.P use *\n{more}\nx : ℕ\nx = Bag.size Bag.empty\n");
        refusal(&shown, "L", &text)
    };
    assert_ne!(globbed(""), "");
    assert_eq!(globbed("pub use L.P.Bag\n"), "");
}

#[test]
fn a_host_asks_it_through_the_import_of_its_file() {
    use crate::session::entry::{Entry, ImportLine};
    let public = format!("pub {BAG}");
    let all = [("L.Defs", DEFS), ("L.Card", CARD), ("L.P", &*public)];
    let mut files = MemoryModules(all.map(|(n, s)| (n.into(), s.into())).into_iter().collect());
    antt_terms::with_large_stack(move |stack| {
        let lines = [ImportLine::new("L.P", Default::default())];
        let entry = Entry::open("M", &lines, &mut files, CheckOptions::on(stack)).expect("opens");
        let card = crate::names::Name::read("card").expect("a name");
        let rows = ["L.P.Bag", "L.P", "L.P.Gone"].map(|it| entry.named(it, &card).len());
        assert_eq!(rows, [1, 0, 0]);
    });
}

#[test]
fn what_is_printed_reads_back() {
    let goals = |more: &[(&str, &str)], name: &str, header: &str| {
        let text = format!(
            "{header}\ng : (n : L.Defs.ℕ) → Id L.Defs.ℕ (Bag.card Bag.empty) n\ng n = ?a\n\nh : (n : L.Defs.ℕ) → Id L.Defs.ℕ (Bag.card Bag.empty) n\nh Bag = ?b\n"
        );
        let c = run(more, name, &text);
        let all = c.decls.iter().flat_map(|d| &d.goals);
        Vec::from_iter(all.map(|g| g.goal.as_ref().expect("a goal").glued.clone()))
    };
    let shown = [
        "Id ℕ (Bag.card Bag.empty) n",
        "Id ℕ (L.Card.card L.Card.Bag-empty) Bag",
    ];
    assert_eq!(goals(&[], "P", BAG), shown);
    let public = format!("pub {BAG}");
    let globbed = goals(
        &[("P.Uses", &public)],
        "P",
        "from Uses use *\nuse Uses.Bag\n",
    );
    assert_eq!(globbed[0], shown[0]);
    let covered = "from L.Defs use Bag\nmod Bag where\n  pub from L.Card use size\n";
    let warned = run(&[], "P", covered).header_warnings;
    assert_eq!(
        Vec::from_iter(warned.iter().map(crate::report::header_warning_text)),
        [
            "`Bag.size` means the member of `Bag`, not the name in the block `mod Bag … where`: to reach that, give another name in the block"
        ]
    );
}

/// A project in which `L.P` is empty, and `L.Over` names what it is to pass on.
fn tree(tag: &str) -> Tree {
    let over = "use L.P.Bag\n\nx : L.Defs.ℕ\nx = Bag.card Bag.empty\n";
    let files = [
        ("antt-project.json", r#"{"name":"L"}"#),
        ("src/Defs.antt", DEFS),
        ("src/Card.antt", CARD),
        ("src/P.antt", ""),
        ("src/Over.antt", over),
    ];
    Tree::new(tag, &files)
}

#[test]
fn its_lines_are_imports_of_its_file() {
    let tree = tree("block-cache");
    let text = format!("pub {BAG}\nx : Type 1\nx = Type 0\n");
    let elaborated = || {
        let (accepted, modules) = roots_checked(&tree, &["Over"], true);
        let anew = modules.into_iter().filter(|it| !it.1);
        (accepted, Vec::from_iter(anew.map(|it| it.0)).join(" "))
    };
    let write = |text: String| std::fs::write(tree.path("src/P.antt"), text).expect("written");
    write(text.clone());
    assert_eq!(elaborated().1, "L.Card L.Defs L.Over L.P");
    assert_eq!(elaborated(), (true, String::new()));
    write(format!("-- one more line\n{text}"));
    assert_eq!(elaborated(), (true, "L.P".into()));
    write(text.replace("card, ", "size as card, "));
    assert_eq!(elaborated(), (true, "L.Over L.P".into()));
    write(text.replace("card, ", ""));
    assert!(!elaborated().0);
}

#[test]
fn its_file_answers_for_the_axioms_that_it_passes_on() {
    let tree = tree("block-axiom");
    let (path, dir) = (tree.path("src/P.antt"), tree.path("cache"));
    antt_terms::with_large_stack(move |stack| {
        for cache in [None, Some(crate::session::Cache { dir, threads: 0 })] {
            let opts = CheckOptions {
                cache,
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            let text = "pub mod B where\n  pub from Prim.Axiom use lem\n";
            let checked = crate::session::check_path(&path, text, opts);
            assert_eq!((checked.accepted(), checked.not_accepted.len()), (false, 1));
        }
    });
}

/// A file outside the sources is read under the root's name, and still by the root's `mod` lines.
#[test]
fn the_formatter_reads_fixities_through_it() {
    let tree = tree("inline-fixities");
    let plus = "from L.Defs use ℕ\n\ninfixl 6 ◌+◌\npub ◌+◌ : ℕ → ℕ → ℕ\na + b = a\n";
    std::fs::write(tree.path("src/Card.antt"), plus).expect("written");
    let text = "mod N where\n  pub from L.Card use ◌+◌\nfrom N use ◌+◌\n\nx = a + b\n";
    for file in ["src/P.antt", "Scratch.antt"] {
        let (natives, stack) = (Default::default(), antt_terms::StackBudget::UNLIMITED);
        let all = crate::session::operators::of_file(&tree.path(file), text, natives, stack);
        let plus = all.expect("found").into_iter().find(|it| it.0 == "◌+◌");
        assert!(plus.is_some_and(|it| it.1.is_some()), "{file}");
    }
    let (natives, stack) = (Default::default(), antt_terms::StackBudget::UNLIMITED);
    let text =
        "from L.Card use ◌+◌\n\nx = a + b\n\nmod _ where\n  from package.L.Defs use ℕ as L\n";
    let all = crate::session::operators::of_file(&tree.path("src/P.antt"), text, natives, stack);
    let plus = all.expect("found").into_iter().find(|it| it.0 == "◌+◌");
    assert!(plus.is_some_and(|it| it.1.is_some()));
    let text = "mod B where\n  pub neg◌ : L → L\n\nv = B.neg a\n";
    let all = crate::session::operators::of_file(&tree.path("src/P.antt"), text, natives, stack);
    assert!(all.expect("found").contains(&("B.neg".to_string(), None)));
    let text = "mod X where\n  mod Y where\n    pub ∥◌∥ : L → L\n  from Y use ∥◌∥\n  x = ∥ a ∥\n";
    let all = crate::session::operators::of_file(&tree.path("src/P.antt"), text, natives, stack);
    assert!(all.is_ok(), "{all:?}");
}

#[test]
fn the_formatter_keeps_the_order_of_its_lines() {
    let text = "from A use b\nfrom A use a\n\npub  mod B   where\n     pub from D use x\n\n     pub from C use z\n     pub from C use y\nmod E where\n  use F\n";
    let formatted = crate::fmt::format(text, antt_terms::StackBudget::UNLIMITED);
    assert_eq!(
        formatted.expect("it parses"),
        "from A use a, b\npub mod B where\n  pub from D use x\n  pub from C use z\n  pub from C use y\nmod E where\n  use F\n"
    );
}
