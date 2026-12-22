// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks: how their names are printed and advised.

use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

const BASE: &str = "pub data N : Type 0 where
  z : N
  s : N → N

unfoldable pub Is {l} : {A : Type l} → A → Type 0
Is x = N

pub far : N
far = z

pub record R : Type 0 where
  pub k : N

pub mod R where
  pub mod In where
    pub x : N
    x = z

pub unfolding Far = far

pub r : R
r = record { k = z }

pub mod W where
  pub mod r where
    pub k : N
    k = z
";
const USE: &str = "from lib.Base use N, z, s, Is\n";
/// `-- in X` and its like are places for more declarations.
const BLOCKS: &str = "pub top : N
top = z

pub data T : Type 0 where
  c : T

pub mod X (a : N) where
  pub f : N
  f = a

  pub data D : Type 0 where
    c : D
    d : N → D

  infixl 6 ◌+◌
  pub ◌+◌ : N → N → N
  x + y = a

  mod Y where
    pub g : N
    g = a

    pub lost : N
    lost = a

    pub top : N
    top = a
-- in Y
  pub from Y use g

  pub shown : Is g
  unfolding lib.Base.Is
  shown = z
  pub from lib.Base use far as near

  pub mod Z where
    pub h : N
    h = a

    unfoldable pub o : N
    o = a

  pub from Z use o
-- in X

mod T where
  pub more : T
  more = c

pub from T use more
-- after
";

fn run(text: &str, module: &str) -> Checked {
    let file = format!("{USE}\n{BLOCKS}");
    let map = Map::from_iter([("lib.Base".into(), BASE.into()), ("lib.File".into(), file)]);
    let (text, module) = (text.to_string(), module.to_string());
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(&text, &module, &mut MemoryModules(map), opts)
    })
}

/// The text with `more` at `place`: in `lib.File`, or in another module below the line `place`.
fn with(place: &str, more: &str) -> Checked {
    let pad = match place {
        "-- in Y" => "    ",
        "-- in X" => "  ",
        "-- after" => "",
        line => return run(&format!("{USE}{line}\n\n{more}"), "lib.App"),
    };
    let more = String::from_iter(more.lines().map(|it| format!("{pad}{it}\n")));
    let text = format!("{USE}\n{}", BLOCKS.replace(place, &more));
    run(&text, "lib.File")
}

/// The goal of type `Is (term)` at `place` shows `shown`, and that is read back there as the same.
#[track_caller]
fn shows(place: &str, term: &str, shown: &str) {
    let asked = with(place, &format!("t : Is ({term})\nt = ?\n"));
    assert!(asked.stopped.is_none(), "{:?}", asked.stopped);
    let goal = asked.decls.iter().flat_map(|d| &d.goals).next();
    let goal = goal.and_then(|g| g.goal.as_ref());
    assert_eq!(goal.map(|it| &*it.glued), Some(&*format!("Is {shown}")));
    let back = format!("t : Is ({term}) → Is {shown}\nt x = x\n");
    let refused = |d: &&crate::session::DeclReport| d.status != Status::Admitted;
    let back = with(place, &back);
    assert_eq!(back.decls.iter().find(refused).map(|d| &d.errors), None);
}

#[test]
fn a_name_is_bare_in_its_block_and_behind_it_after() {
    shows("-- in X", "X.f", "f");
    shows("-- in Y", "X.f", "f");
    shows("-- after", "X.f z", "(X.f 0)");
    shows("-- in X", "Y.lost", "Y.lost");
    shows("-- after", "X.Z.h z", "(X.Z.h 0)");
    shows("-- in X", "z + f", "(0 + f)");
    shows("-- after", "X.◌+◌ z z z", "(X.◌+◌ 0 0 0)");
    // (at other parameters, and where a nearer name hides it)
    shows("-- in X", "lib.File.X.f z", "(lib.File.X.f 0)");
    shows("-- in Y", "lib.File.top", "lib.File.top");
    shows("-- in Y", "Y.top", "top");
}

#[test]
fn a_name_that_is_shared_is_written_so_that_it_alone_is_meant() {
    shows("-- in X", "T.c", "T.c");
    shows("-- after", "T.c", "c");
    // (an opened field hides the file's name; a member of a brought type comes before the block's)
    let said = |text: &str| {
        let c = run(&format!("{USE}from lib.Base use R\n\n{text}"), "lib.App");
        let last = c.decls.last().expect("it is there");
        last.errors[0].message.to_string()
    };
    let opened = "k : N\nk = z\n\nmod W (r : R) where\n  open r use k\n\n  t : Is lib.App.k → Is k\n  t x = x\n";
    let words = said(opened);
    assert!(words.contains("`Is lib.App.k`"), "{words}");
    let veiled = "mod X where\n  from lib.Base use far\n\n  u : N\n  u = far\n\nfar : N\nfar = z\n\n\
        mod X where\n  t : Is lib.App.far → Is far\n  t x = x\n";
    let words = said(veiled);
    assert!(words.contains("`Is lib.App.far`"), "{words}");
    let again = "mod K where\n  infixl 6 ◌⊕◌\n  pub ◌⊕◌ : N → N → N\n  a ⊕ b = a\n\nmod W where\n  from K use ◌⊕◌\n  infixr 6 ◌⊕◌\n\n  \
        mod X where\n    from K use ◌⊕◌\n\n    t : (a : N) → Is (a ⊕ (a ⊕ a)) → N\n    t a x = x\n";
    let words = said(again);
    assert!(words.contains("`Is (a ⊕ (a ⊕ a))`"), "{words}");
    let set = "mod X (n : N) where\n  instance abbrev pub i : R\n  i = record { k = n }\n\n  mod Y (m : N) where\n    pub instances S = (i)\n";
    assert!(said(set).contains("where no parameters stand"));
    let rules = set.replace("instances S", "ruleset S");
    assert!(said(&rules).contains("where no parameters stand"));
    let open = "mod Y where\n  pub from lib.Base use far as f\n\nmod T where\n  mod Y where\n    t : Is lib.Base.far → N\n    t x = x\n";
    let words = said(open);
    assert!(!words.contains("Y.f"), "{words}");
    let levels = "mod Q {l} where\n  pub lem : (A : Type l) → Is A\n  unfolding lib.Base.Is\n  lem A = z\n\n\
        mod X {u} where\n  from Q {u + 1} use lem\n\n  pub ruleset S = (lem)\n";
    assert!(said(levels).contains("where no parameters stand"));
    let nested =
        "mod W where\n  t : lib.Base.R → N\n  t x = x\n\n  mod R where\n    pub a : N\n    a = z\n";
    let c = run(&format!("{USE}from lib.Base use R\n\n{nested}"), "lib.App");
    let words = c.decls[0].errors[0].message.to_string();
    assert!(!words.contains("type `R`"), "{words}");
    let beside = "mod R where\n  pub k : N\n  k = z\n\n  abbrev pub w : Type 0\n  w = Id N k k\n\nt : R.w → N\nt x = x\n";
    let words = said(beside);
    assert!(words.contains("‹out of reach lib.App.R.k›"), "{words}");
}

#[test]
fn no_line_is_supposed_for_a_name_that_a_later_path_brings() {
    let later = "mod _ where\n  from lib.File use X.f\n\n  u : N\n  u = z";
    shows(later, "lib.File.X.f z", "(lib.File.X.f 0)");
}

#[test]
fn what_a_block_passes_on_is_written_behind_it() {
    shows("-- after", "X.g z", "(X.g 0)");
    shows("-- after", "lib.Base.far", "X.near");
    let taken = "from lib.Base use far as g, far as more, far as c";
    shows(taken, "lib.File.X.g z", "(lib.File.X.g 0)");
    shows(taken, "lib.File.more", "lib.File.more");
    shows(taken, "lib.File.T.c", "lib.File.c");
    shows("use lib.File", "lib.File.X.f z", "(File.X.f 0)");
    shows("use lib.File.X", "lib.File.X.Z.h z", "(X.Z.h 0)");
    shows("use lib.File.X", "lib.Base.far", "X.near");
    let gathered = "mod X where\n  pub from lib.File.X use f";
    shows(gathered, "lib.File.X.f z", "(X.f 0)");
    let bare_too = "mod W where\n  pub from lib.Base use s, far";
    shows(bare_too, "s lib.Base.far", "(s W.far)");
    shows("from lib.File.X use f", "lib.File.X.f z", "(f 0)");
    shows("from lib.File.X z use f", "lib.File.X.f z", "f");
}

#[test]
fn what_a_block_keeps_is_marked_and_not_advised() {
    let leak = "pub mod W where\n  k : N\n  k = z\n\n  mod V where\n    pub k : N\n    k = z\n\n  \
        pub open1 : N\n  open1 = k\n\n  unfoldable pub open2 : N\n  open2 = V.k\n\n";
    let said = |it: &str| {
        let text = format!("{leak}t : Id N W.{it} z\nunfolding W.{it}\nt = Prim.refl\n");
        let c = with("-- after", &text);
        let t = c.decls.last().expect("it is there");
        let notes = t.noted.iter().map(|it| it.message.to_string());
        Vec::from_iter(notes.chain(t.errors.iter().map(|it| it.message.to_string()))).join("\n")
    };
    let (private, shut) = (said("open1"), said("open2"));
    assert!(private.contains("‹private lib.File.W.k›"), "{private}");
    assert!(shut.contains("‹out of reach lib.File.W.V.k›"), "{shut}");
    for words in [private, shut] {
        assert!(words.contains("no `unfolding` line can name"), "{words}");
    }
    let inside = with("-- in X", "t : Id N f a\nt = Prim.refl\n");
    let t = inside
        .decls
        .iter()
        .find(|d| d.name == "X.t")
        .expect("so named");
    assert!(t.errors[0].message.to_string().contains("`unfolding f`"));
}

#[test]
fn the_commands_take_a_name_behind_its_blocks() {
    antt_terms::with_large_stack(|stack| {
        let mut base = MemoryModules(Map::from_iter([("lib.Base".into(), BASE.into())]));
        let text = format!("{USE}\n{BLOCKS}");
        let c = check_with(&text, "lib.File", &mut base, CheckOptions::on(stack));
        assert_eq!(c.type_of("X.Z.h", stack).expect("admitted"), "N → N");
        let passed_on = c.type_of("X.shown", stack);
        assert_eq!(passed_on.expect("admitted"), "(a : N) → Is (X.g a)");
        assert_eq!(c.normal_form("X.Z.h").expect("admitted"), "λ a. a");
    })
}

fn first_words(text: &str) -> String {
    let c = run(&format!("{USE}{text}"), "lib.App");
    let refused = c
        .decls
        .iter()
        .find(|d| !d.errors.is_empty())
        .expect("one is");
    let notes = refused.noted.iter().map(|it| it.message.to_string());
    Vec::from_iter(notes.chain([refused.errors[0].message.to_string()])).join("\n")
}

#[test]
fn a_name_that_a_block_takes_holds_outside_it() {
    let text = "use lib.File as B\n\nmod W where\n  mod B where\n    pub a : N\n    a = z\n\nt : Is B.top → N\nt x = x\n";
    assert!(first_words(text).contains("`Is B.top`"));
}

#[test]
fn the_parameters_of_a_block_are_shown_without_the_names_from_inside_it() {
    for block in ["_", "V"] {
        let text = format!(
            "mod {block} (F : Is lib.Base.far → Type 0) (h : F z) where\n  from lib.Base use far\n  t : N\n  t = far\n"
        );
        let words = first_words(&text);
        assert!(words.contains("`Is lib.Base.far`"), "{words}");
    }
}

#[test]
fn a_value_beside_a_later_name_for_a_module_is_bracketed() {
    let lines = "\nmod V where\n  from lib.Base use r\n  use lib.Base.W.r\n";
    let words = first_words(&format!("{lines}  t : Is (r).k\n  t = z\n"));
    assert!(words.contains("`Is (r).k`"), "{words}");
}

#[test]
fn a_bundle_that_opens_the_definition_is_advised() {
    let words = first_words("from lib.Base use far, Far\n\nt : Id N far z\nt = Prim.refl\n");
    assert!(words.contains("`unfolding Far`"), "{words}");
}

#[test]
fn the_advised_way_to_a_hidden_or_nested_name_is_one() {
    let nested = first_words("from lib.Base use R\n\nt : N\nt = R.In.x\n");
    assert!(nested.contains("add `use lib.Base.R`"), "{nested}");
    let declared = first_words("\nt : N\nt = R.In.x\n\nR : N\nR = z\n");
    assert!(!declared.contains("add `use"), "{declared}");
    let hidden = "\ndata X : Type 0 where\n\nmod X where\n  u : N\n  u = z\n\nmod K where\n  mod X where\n    p : X → N\n    p _ = z\n";
    assert!(first_words(hidden).contains("write `lib.App.X`"));
    let implicit = "\nmod X {n : N} where\n  pub u : N\n  u = n\n\nt : N\nt = u\n";
    assert!(!first_words(implicit).contains("parameters first"));
}

#[test]
fn a_line_is_advised_by_a_row_with_the_right() {
    let text = "mod W where\n  use lib.File\n\n  t : Id N (File.X.o z) z\n  t = Prim.refl\n";
    let words = first_words(text);
    assert!(words.contains("`unfolding lib.File.X.Z.o`"), "{words}");
}

#[test]
fn no_path_is_advised_that_drops_arguments() {
    let block =
        "mod M (n : N) where\n  pub u : N\n  u = n\n\n  mod I where\n    pub k : N\n    k = n\n\n";
    for (text, path) in [
        (
            "from M z use u\n\nmod X where\n  t : N\n  t = u\n\n  from M use u\n",
            "M.u",
        ),
        ("use M z as Q\n\nt : N → N\nt Q = Q.u\n", "lib.App.M.u"),
        ("mod M n where\n  t : N → N\n  t I = I.k\n", "lib.App.M.I.k"),
    ] {
        let words = first_words(&format!("\n{block}{text}"));
        assert!(!words.contains(&format!("{path}`")), "{words}");
    }
    let none =
        "\nmod X where\n  pub g : N\n  g = z\n\nmod _ (n : N) where\n  f : N → N\n  f X = X.g\n";
    assert!(first_words(none).contains("`package.lib.App.X.g`"));
}

#[test]
fn levels_for_a_refused_block_are_no_second_error() {
    let text =
        "\nmod _ {l} where\n  mod X (n : Nope) where\n    pub f : N\n    f = z\n\nuse X {0} as Y\n";
    let c = run(&format!("{USE}{text}"), "lib.App");
    assert_eq!(c.decls.iter().flat_map(|d| &d.errors).count(), 1);
}
