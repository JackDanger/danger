// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A named block that is opened again.

use crate::hash::Map;
use crate::session::{Cache, CheckOptions, Checked, MemoryModules, check_with};

const BASE: &str = "pub data N : Type 0 where
  z : N
  s : N → N

unfoldable pub one : N
one = s z

pub record Box : Type 0 where
  pub it : N

abbrev pub get : ⦃b : Box⦄ → N
get ⦃b⦄ = b.it

pub Is : {A : Type 0} → A → Type 0
Is x = N
";
const USE: &str = "from lib.Base use N, z, s, Box, get, Is\n";
/// At each `-- cut` the block is left, and a declaration of the file stands there.
const BLOCK: &str = "pub mod X {ℓ} (A : Type ℓ) (a : A) (◌∙◌ : A → A → A) where
  unfolding lib.Base.one
  infixl 6 ◌∙◌
  from lib.Base use one as uno
  use lib.Base as B
-- cut
  abbrev kept : A
  kept = a ∙ a ∙ a
-- cut
  instance abbrev box : Box
  box = record { it = B.s uno }
-- cut
  open box use it
  pub data D : Type ℓ where
    c : D
    ◌∷◌ : A → D → D
-- cut
  infixr 5 ◌∷◌
  pub mod Y (n : N) where
    abbrev pub g : D
    g = kept ∷ a ∷ c
-- cut
  pub mod Y n where
    abbrev pub h : N → D
    h z = g
    h (s _) = X.Y.g
-- cut
  pub from Y use h
  pub all : Id N get (s (s z)) × Id N it get × Id D (h z z) (X.kept ∷ a ∷ c)
  all = (refl, refl, refl)
-- cut
  abbrev pub last : D
  last = h z (s z)

from X N z (λ x _. x) use last, h

after : Id (X.D N z (λ x _. x)) last (h z z)
after = refl
";

fn run(text: &str, more: &str, cache: Option<&std::path::Path>) -> Checked {
    let map = Map::from_iter([
        ("lib.Base".into(), BASE.into()),
        ("lib.File".into(), format!("{USE}{more}")),
    ]);
    let text = format!("{USE}{text}");
    let cache = cache.map(|it| Cache {
        dir: it.to_path_buf(),
        threads: 0,
    });
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            cache,
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(&text, "lib.App", &mut MemoryModules(map), opts)
    })
}

/// The words of all refusals.
fn refusals(text: &str) -> String {
    let c = run(text, "", None);
    let all = c.decls.iter().flat_map(|d| &d.errors);
    let all = all.map(|e| format!("{}\n", e.words()));
    all.chain(c.stopped.iter().map(|it| format!("{it:?}")))
        .collect()
}

fn items(text: &str) -> Vec<String> {
    assert_eq!(refusals(text), "", "{text}");
    let c = run(text, "", None);
    let print = antt_terms::with_large_stack(move |stack| {
        antt_text::session::print_items(&c.globals, &c.own_items(), stack).expect("it prints")
    });
    let mut all = Vec::from_iter(print.split("\n\n").map(|it| it.trim().to_string()));
    all.sort();
    all
}

/// [`BLOCK`], left at the cuts that `at` holds for.
fn cut(at: impl Fn(usize) -> bool) -> String {
    let (mut above, mut text) = (String::new(), String::new());
    for (k, part) in BLOCK.split("-- cut\n").enumerate() {
        let between = format!("\nbetween{k} : N\nbetween{k} = z\n\n");
        match k > 0 && at(k) {
            true => text += &format!("{between}pub mod X {{ℓ}} A a ◌∙◌ where\n"),
            false => above += &between,
        }
        text += part;
    }
    above + &text
}

#[test]
fn the_parts_say_what_one_block_says() {
    let whole = items(&cut(|_| false));
    assert_eq!(items(&cut(|_| true)), whole);
    for k in 1..8 {
        assert_eq!(items(&cut(|at| at == k)), whole, "{k}");
    }
}

#[test]
fn another_module_sees_one_table() {
    let text = "use lib.File.X
from lib.File.X N z (λ x _. x) use last, all

p : Id (X.D N z (λ x _. x)) last (X.Y.h N z (λ x _. x) z (s z))
p = refl
";
    let room = super::axioms::Room::new("blocks-parts");
    for cache in [None, Some(&*room.0), Some(&*room.0)] {
        assert!(run(text, &cut(|_| true), cache).accepted());
    }
}

#[test]
fn between_the_parts_the_block_is_closed() {
    let text = "mod X (n : N) where
  from lib.Base use one
  instance abbrev box : Box
  box = record { it = n }
  pub f : N
  f = one
  kept : N
  kept = n

between : N
between = $

mod X n where
  pub g : N
  g = between
";
    assert_eq!(refusals(&text.replace('$', "X.f z")), "");
    for it in ["f", "n", "one", "get", "X.kept z", "X.g z", "X.f"] {
        assert_ne!(refusals(&text.replace('$', it)), "", "{it}");
    }
}

#[test]
fn what_has_come_between_is_seen_and_hidden_as_from_one_block() {
    let text = "mod X where
  from lib.Base use one
  abbrev f : N
  f = s z
  data D : Type 0 where
    c : D
  mod V where
    data V : Type 0 where
      v : V
    mod V where
      w : V
      w = v

abbrev f : N
f = z
abbrev one : N
one = z
abbrev new : N
new = z
data E : Type 0 where
  c : E

mod X where
  p : Id N f one × Id N new z
  unfolding one
  p = (refl, refl)
  q : D × E
  q = (c, c)
  mod V where
    w : V
    w = v

p : Id N f z
p = refl
";
    assert_eq!(refusals(text), "");
}

#[test]
fn a_spelling_of_the_block_means_its_entry_in_every_opening() {
    let text = "mod X where
  use lib.Base as B
  mod T where
    abbrev pub c : N
    c = B.z

record B : Type 0 where
  z : N
data T : Type 0 where
  c : T
data M : Type 0 where
  nil : M
  two : M

mod X where
  p : Id N T.c B.z
  p = refl
  f : M → N
  f $ = z
  f _ = z
  data L : Type 0 where
    nil : L
";
    assert_eq!(refusals(&text.replace('$', "nil")), "");
    assert_ne!(refusals(&text.replace("f $ = z\n  f _", "f nil")), "");
}

#[test]
fn each_opening_may_begin_with_the_same_lines() {
    let part =
        "mod X where\n  use lib.Base as Q\n  from lib.File use b\n  $ : N × N\n  $ = (Q.z, b.it)\n";
    let text = |again: &str| format!("{}{}", part.replace('$', "f"), again.replace('$', "g"));
    let file = "pub b : Box\nb = record { it = z }\n";
    assert!(run(&text(part), file, None).accepted());
    let other = part.replace("Base as", "File as").replace("Q.z", "Q.b.it");
    assert!(!run(&text(&other), file, None).accepted());
}

#[test]
fn the_first_line_keeps_its_instances() {
    let text = "mod X where
  instance abbrev mine : Box
  mine = record { it = z }
  mod Y (p : Id N get z) where
    f : N
    f = z

mod W where
  instance abbrev other : Box
  other = record { it = s z }
  e : Id N get (s z)
  e = refl

mod X where
  mod Y p where
    instance abbrev more : Box
    more = record { it = s z }
  mod Y p where
    g : Id N mine.it z
    g = p

mod W where
  e2 : Id N get (s z)
  e2 = refl
";
    assert_eq!(refusals(text), "");
}

#[test]
fn inside_every_name_of_an_item_is_at_the_parameters() {
    let text = "mod X (n : N) where
  abbrev pub f : N
  f = n
  pub mod Y where
    pub from lib.Base use one

mod W where
  pub from X use f

from X use f as k
use X.Y

mod X n where
  p : Id N k n × Id N W.f n × Id N (lib.App.X.f z) z
  p = (refl, refl, refl)
  pub mod Y where
    q : N
    q = one
";
    assert_eq!(refusals(text), "");
}

#[test]
fn refused() {
    let (f, g) = ("  f : N\n  f = z\n", "  g : N\n  g = z\n");
    for (text, words) in [
        (format!("mod X n where\n{g}"), "no earlier"),
        (
            format!("mod X n where\n{g}mod X (n : N) where\n{f}"),
            "no earlier",
        ),
        (
            format!("mod X where\n{f}mod _ where\n mod X where\n{g}"),
            "where it was first opened",
        ),
        (
            format!("mod _ where\n mod X (n : N) where\n{f}mod X n where\n{g}"),
            "no earlier",
        ),
        (
            format!("pub mod X where\n{f}mod X where\n{g}"),
            "`pub mod X where`",
        ),
        (format!("mod X where\n{f}mod X where\n{f}"), "already"),
        (
            format!("g : N\ng = z\nmod X where\n  f : N\n  f = g\nmod X where\n{g}"),
            "further down",
        ),
        (
            format!("mod X (n : N) where\n{f}use X z as Y\nmod X n where\n{g}"),
            "opened again below",
        ),
        (
            format!("mod X where\n pub mod Y (n : N) where\n{f}use X.Y z as W\nmod X where\n{g}"),
            "opened again below",
        ),
        (
            format!("mod X where\n  infixl 6 ◌+◌\n{f}mod X where\n{g}"),
            "fixity",
        ),
        (
            format!("mod X (n : No) where\n{f}mod X n where\n{g}"),
            "`No`",
        ),
        (
            format!(
                "mod X where\n{f}mod X where\n  unfolding no\n  use lib.Base as Q\nmod X where\n  g : N\n  g = Q.z\n"
            ),
            "`no`",
        ),
    ] {
        let said = refusals(&text);
        assert!(said.contains(words), "{text}{said}");
    }
}

#[test]
fn the_line_has_the_names_of_the_first() {
    let text = "mod X {a b} {A : Type a} (x y : A) (_ : N) ⦃c : Box⦄ where
  f : A
  f = x

mod X $ where
  g : A
  g = y
";
    let line = "{a b} {A} x y ⦃c⦄";
    assert_eq!(refusals(&text.replace('$', line)), "");
    for it in [
        "",
        "{a b} A x y ⦃c⦄",
        "{a} {b} {A} x y ⦃c⦄",
        "{a b A} x y ⦃c⦄",
        "{a b} {A} y x ⦃c⦄",
        "{a b} {A} x y",
        "{a (b ≥ a)} {A} x y ⦃c⦄",
        "{a b} {A : Type a} (x y : A) ⦃c : Box⦄",
    ] {
        let said = refusals(&text.replace('$', it));
        assert!(said.contains(&format!("`mod X {line} where`")), "{said}");
    }
}

#[test]
fn a_later_part_prints_as_the_first() {
    let text = "mod X (n : N) where
  from lib.Base use one
  kept : N
  kept = n
  pub f : N
  f = n

one : N
one = z

mod X n where
  goal : Is kept × Is X.f × Is lib.App.one
  goal = ?here

after : Is (X.f z)
after = ?there
";
    let c = run(text, "", None);
    let goals = c.decls.iter().flat_map(|d| &d.goals);
    let goals = Vec::from_iter(goals.filter_map(|it| Some(&*it.goal.as_ref()?.glued)));
    assert_eq!(goals, ["Is kept × Is f × Is lib.App.one", "Is (X.f 0)"]);
}
