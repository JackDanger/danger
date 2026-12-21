// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which abbreviations get a twin, what the two items are, and who cites the twin (spec §4.12; `crate::elab::twin`).
//! Prints are tested in `twin_prints.rs`.

use antt_terms::globals::DefBody;
use antt_terms::syntax::{DefId, Tm, TmId};

use crate::elab::twin::{Wrapper, wrapper_of};
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

fn twin_name(h: &str) -> String {
    antt_text::names::Made::Abbrev.below(h)
}

const TYPES: &str = "\
data Ty : Type 0 where
  unit : Ty
  arr : Ty → Ty → Ty

data P : Ty → Type 0 where
  mkP : (T : Ty) → P T

data Q : Ty → Type 0 where
  mkQ : (T : Ty) → Q T

";

/// `TYPES` and then `text`, checked as the module `lib.App`. Every declaration but those with a written hole is admitted.
fn checked(text: &str) -> Checked {
    let c = checked_whatever_it_says(text);
    for d in &c.decls {
        assert!(d.errors.is_empty(), "{}: {}", d.name, d.errors[0].message);
    }
    c
}

fn checked_whatever_it_says(text: &str) -> Checked {
    let src = format!("{TYPES}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let modules = &mut MemoryModules(Default::default());
        let c = check_with(&src, "lib.App", modules, options);
        assert!(
            c.stopped.is_none(),
            "{:?}",
            c.stopped.map(|e| e.message.to_string())
        );
        c
    })
}

fn definition(c: &Checked, name: &str) -> DefId {
    let kernel_name = c.kernel_name(name);
    (c.globals.lookup(&kernel_name)).unwrap_or_else(|| panic!("no definition {kernel_name}"))
}

fn twin(c: &Checked, name: &str) -> Option<DefId> {
    c.globals.lookup(&twin_name(&c.kernel_name(name)))
}

fn type_of(c: &Checked, d: DefId) -> TmId {
    c.globals.def(d).expect("a definition").ty
}

fn body_of(c: &Checked, d: DefId) -> TmId {
    match c.globals.def(d).expect("a definition").body {
        DefBody::Checked(body) => body,
        _ => panic!("no checked body"),
    }
}

/// How many Πs lead `t`.
fn pis(c: &Checked, mut t: TmId) -> u32 {
    let mut n = 0;
    while let Tm::Pi(_, _, cod) = c.globals.terms().get(t) {
        (t, n) = (cod, n + 1);
    }
    n
}

/// The definitions that `t` names.
fn named_in(c: &Checked, t: TmId) -> Vec<DefId> {
    let ts = c.globals.terms();
    let (mut todo, mut found) = (vec![t], Vec::new());
    while let Some(part) = todo.pop() {
        if let Tm::Def(d, _) = ts.get(part) {
            found.push(d);
        }
        ts.each_child(part, &mut |child| todo.push(child));
    }
    found
}

/// Whether the kernel's type of `lemma` names the abbreviation `h`, and whether it names `h`'s twin. (An abstract definition's type also names the definition
/// that holds its body.)
fn cites(c: &Checked, lemma: &str, h: &str) -> (bool, bool) {
    let named = named_in(c, type_of(c, definition(c, lemma)));
    let its_twin = twin(c, h).expect("a twin");
    (named.contains(&definition(c, h)), named.contains(&its_twin))
}

/// What `name`'s body says as a wrapper, held to be the wrapper of its own twin.
fn wrapper(c: &Checked, name: &str) -> Wrapper {
    let w = wrapper_of(c.globals.terms(), body_of(c, definition(c, name))).expect("a wrapper");
    assert_eq!(Some(w.twin), twin(c, name), "{name}");
    w
}

/// The twin is over the used parameters alone. The abbreviation keeps its type, and is the twin at those parameters.
#[test]
fn the_two_items() {
    let c = checked(
        "\
mod _ (T : Ty) (pf : P T) (U : Ty) where
  abbrev h : Ty
  h = arr T T
",
    );
    let w = wrapper(&c, "h");
    assert_eq!((w.lambdas, w.kept), (3, vec![0]));
    assert_eq!(pis(&c, type_of(&c, definition(&c, "h"))), 3);
    assert_eq!(pis(&c, type_of(&c, w.twin)), 1);
    let report = c.decls.iter().find(|d| d.name == "h").expect("h");
    let listed: Vec<&str> = report.auxiliary.iter().map(|a| &*a.name).collect();
    assert_eq!(listed, [twin_name(&c.kernel_name("h"))]);
}

/// A parameter that the type of a used parameter mentions is used: `T` stands in no term of `by-a-type`, only in the types of `pf` and `f`. So is a parameter
/// that the signature alone mentions.
#[test]
fn what_counts_as_used() {
    let c = checked(
        "\
mod _ (T : Ty) (pf : P T) (f : P T → Ty) (U : Ty) where
  abbrev by-a-type : Ty
  by-a-type = f pf

  abbrev by-the-signature : Q U → Ty
  by-the-signature _ = unit
",
    );
    assert_eq!(wrapper(&c, "by-a-type").kept, [0, 1, 2]);
    assert_eq!(wrapper(&c, "by-the-signature").kept, [3]);
}

/// The type of the block's FIRST parameter may bind variables of its own. (It stands under no parameter, so the count of parameters before it is 0.)
#[test]
fn the_first_parameters_type_binds_a_variable() {
    let c = checked(
        "\
mod _ (f : (x : Ty) → P x) (U : Ty) where
  abbrev at-unit : P unit
  at-unit = f unit
",
    );
    assert_eq!(wrapper(&c, "at-unit").kept, [0]);
}

/// A block's parameter over the interval is dropped and kept like any other.
#[test]
fn a_parameter_over_the_interval() {
    let c = checked(
        "\
mod _ (f : 𝕀 → Ty) (i : 𝕀) (T : Ty) where
  abbrev drops-it : Ty
  drops-it = T

  abbrev keeps-it : Ty
  keeps-it = f i

  of-the-first : Q drops-it
  of-the-first = mkQ T

  of-the-second : Q keeps-it
  of-the-second = mkQ (f i)
",
    );
    assert_eq!(wrapper(&c, "drops-it").kept, [2]);
    assert_eq!(wrapper(&c, "keeps-it").kept, [0, 1]);
    assert_eq!(cites(&c, "of-the-first", "drops-it"), (false, true));
    assert_eq!(cites(&c, "of-the-second", "keeps-it"), (false, true));
}

/// A mention from inside the block is the twin at the used variables: so a lemma's type does not carry the block's proof. A mention that an
/// author writes outside the block, at all the arguments, stays as written.
#[test]
fn a_mention_from_inside_the_block_cites_the_twin() {
    let c = checked(
        "\
mod _ (T : Ty) (pf : P T) where
  abbrev h : Ty
  h = arr T T

  lem : Q h
  lem = mkQ (arr T T)

outside : (T : Ty) (pf : P T) → Q (h T pf) → Ty
outside T pf _ = T
",
    );
    assert_eq!(cites(&c, "lem", "h"), (false, true));
    assert_eq!(cites(&c, "outside", "h"), (true, false));
}

/// A sibling is cited by its twin, so it brings only what it uses: the set goes through siblings with no rule of its own.
#[test]
fn a_sibling_brings_only_what_it_uses() {
    let c = checked(
        "\
mod _ (T : Ty) (pf : P T) where
  abbrev h : Ty
  h = arr T T

  abbrev twice : Ty
  twice = arr h h
",
    );
    assert_eq!(wrapper(&c, "twice").kept, [0]);
}

/// A mention from a block inside the abbreviation's own cites the twin too. From a block that shares only some of the abbreviation's parameters it does not.
#[test]
fn nested_blocks() {
    let c = checked(
        "\
mod _ (T : Ty) (pf : P T) where
  abbrev outer : Ty
  outer = arr T T

  mod _ (U : Ty) (qf : P U) where
    abbrev inner : Ty
    inner = arr T U

    from-further-in : Q outer
    from-further-in = mkQ (arr T T)

  from-further-out : (U : Ty) (qf : P U) → Q (inner U qf)
  from-further-out U qf = mkQ (arr T U)
",
    );
    assert_eq!(wrapper(&c, "inner").kept, [0, 2]);
    assert_eq!(cites(&c, "from-further-in", "outer"), (false, true));
    assert_eq!(cites(&c, "from-further-out", "inner"), (true, false));
}

/// The block's level parameters all stay, and an abbreviation's own parameters come after the kept ones.
#[test]
fn levels_and_own_parameters() {
    let c = checked(
        "\
mod _ {ℓ} (A : Type ℓ) (a : A) (T : Ty) where
  abbrev to : Ty → Type ℓ
  to _ = A

  lem : to T → A
  lem x = x
",
    );
    let w = wrapper(&c, "to");
    assert_eq!((w.lambdas, w.kept), (3, vec![0]));
    assert_eq!(c.globals.def(w.twin).expect("a definition").level_params, 1);
    assert_eq!(pis(&c, type_of(&c, w.twin)), 2);
    assert!(named_in(&c, type_of(&c, definition(&c, "lem"))).contains(&w.twin));
}

/// A level parameter that only a dropped parameter's type names stays on the twin, unused.
#[test]
fn a_level_that_only_a_dropped_parameter_names() {
    let c = checked(
        "\
mod _ {ℓ} (A : Type ℓ) (T : Ty) where
  abbrev h : Ty
  h = arr T T

  lem : Q h
  lem = mkQ (arr T T)
",
    );
    let w = wrapper(&c, "h");
    assert_eq!(w.kept, [1]);
    assert_eq!(c.globals.def(w.twin).expect("a definition").level_params, 1);
    assert_eq!(cites(&c, "lem", "h"), (false, true));
}

/// An `unfold … in` is lifted to a definition that antt makes, in the signature too: so no twin. (A twin's type would name what is admitted only later.)
#[test]
fn an_unfold_in_the_signature() {
    let c = checked(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data D : ℕ → Type 0 where
  mk : (n : ℕ) → D n

infixl 6 ◌+◌
◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

mod _ (n : ℕ) (m : ℕ) where
  abbrev h : (unfold ◌+◌ in D (zero + n)) → ℕ
  h _ = n
",
    );
    assert_eq!(twin(&c, "h"), None);
}

/// No twin: for what uses all of its block; outside a block; for an abstract definition; for an abbreviation by clauses that match, which a print may
/// not write out; for one with a hole. (The members of a `mutual` block go another road, which plans none.) A private one may name a private type.
#[test]
fn who_gets_none() {
    let c = checked(
        "\
data Hidden : Type 0 where
  hidden : Hidden

abbrev outside-a-block : Ty → Ty
outside-a-block _ = unit

mod _ (T : Ty) (pf : P T) where
  abbrev uses-all : P T
  uses-all = pf

  abstract-one : Ty
  abstract-one = T

  abbrev by-clauses : Ty → Ty
  by-clauses unit = T
  by-clauses (arr a b) = arr b a

  abbrev with-a-hole : Ty
  with-a-hole = arr T ?

  abbrev private-and-so-may : Type 0
  private-and-so-may = Hidden
",
    );
    for name in [
        "outside-a-block",
        "uses-all",
        "abstract-one",
        "by-clauses",
        "with-a-hole",
    ] {
        assert_eq!(twin(&c, name), None, "{name}");
    }
    assert!(twin(&c, "private-and-so-may").is_some());
}

/// No twin for a `pub` abbreviation that names something private with no body to show. Here that is a data type of the module above, which this module
/// may name and its readers may not. The private abbreviation beside it gets one.
#[test]
fn a_pub_one_that_names_what_its_readers_may_not_gets_none() {
    let low = "pub mod Kid\n\ndata S : Type 0 where\n  s : S\n";
    let kid = "\
from lib.Low use S

pub data U : Type 0 where
  u : U

mod _ (a : U) (b : U) where
  abbrev pub shows-what-is-private : Type 0
  shows-what-is-private = S

  abbrev private-and-so-may : Type 0
  private-and-so-may = S
";
    let c = antt_terms::with_large_stack(move |stack| {
        // (the module above declares this one, so the resolver has to hold its text too)
        let texts =
            [("lib.Low", low), ("lib.Low.Kid", kid)].map(|(m, t)| (m.to_string(), t.to_string()));
        let modules = &mut MemoryModules(texts.into_iter().collect());
        check_with(kid, "lib.Low.Kid", modules, CheckOptions::on(stack))
    });
    assert!(
        c.stopped.is_none(),
        "{:?}",
        c.stopped.map(|e| e.message.to_string())
    );
    for d in &c.decls {
        assert!(d.errors.is_empty(), "{}: {}", d.name, d.errors[0].message);
    }
    assert_eq!(twin(&c, "shows-what-is-private"), None);
    assert!(twin(&c, "private-and-so-may").is_some());
}

/// A lemma of a block whose statement mentions the block's `up`, which ignores the block's proof `w`; and what is needed to rewrite by it.
const A_LEMMA: &str = "\
infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data W : ℕ → Type 0 where
  mkW : (n : ℕ) → W n

data D : ℕ → Type 0 where
  mk : (n : ℕ) → D n

g : ℕ → ℕ
g n = n

abbrev g-id : (n : ℕ) → g n ≡ n
unfolding g
g-id n = refl

mod _ (n : ℕ) (w : W n) where
  abbrev up : ℕ
  up = g n

  lem : up ≡ n
  lem = g-id n

";

/// WHAT THE TWIN COSTS A TEXT. The lemma's statement no longer shows `w`. So `rw lem` and `simp lem` from outside the block, with the
/// lemma's arguments left open, no longer read `w` off a goal that an author wrote `up a (mkW a)`: it is a side condition, looked for among the
/// hypotheses and the list. Where none fits, the text is refused, and the refusal says what to write. Written, listed or in reach, it is taken. (Before there were twins the first two were admitted.)
#[test]
fn an_argument_that_only_an_unused_position_showed_is_a_side_condition() {
    let c = checked_whatever_it_says(&format!(
        "{A_LEMMA}\
by-rw : (a : ℕ) → D a → D (up a (mkW a))
by-rw a x = rw lem x

by-simp : (a : ℕ) → D a → D (up a (mkW a))
by-simp a x = simp lem x

written : (a : ℕ) → D a → D (up a (mkW a))
written a x = rw (lem a (mkW a)) x

listed : (a : ℕ) → D a → D (up a (mkW a))
listed a x = rw (lem, mkW a) x

in-reach : (a : ℕ) (w : W a) → D a → D (up a (mkW a))
in-reach a w x = rw lem x
"
    ));
    let said = |name: &str| {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        d.errors.first().map(|e| e.message.to_string())
    };
    let by_rw = said("by-rw").expect("a refusal");
    assert!(
        by_rw.contains("of type `W a`") && by_rw.contains("write it, or list a term of that type"),
        "{by_rw}"
    );
    let by_simp = said("by-simp").expect("a refusal");
    assert!(
        by_simp.contains("the match does not settle one of its arguments")
            && by_simp.contains("whose type is `W a`"),
        "{by_simp}"
    );
    for cure in ["written", "listed", "in-reach"] {
        assert_eq!(said(cure), None, "{cure}");
    }
}

/// The same cost where two hypotheses fit: which of them is taken no longer goes by the goal's spelling. The statement proved is the same, and the kernel
/// checks either proof, but the term is another than before there were twins, when `b` was read off the goal.
#[test]
fn of_two_hypotheses_that_fit_the_goals_spelling_does_not_choose() {
    let body = |right_hand_side: &str| {
        let c = checked(&format!(
            "{A_LEMMA}\
abbrev by : (a : ℕ) (b c : W a) → D a → D (up a b)
by a b c x = {right_hand_side}
"
        ));
        let ts = c.globals.terms();
        antt_text::digest::hash_term(ts, &c.globals, body_of(&c, definition(&c, "by")))
    };
    assert_eq!(body("rw lem x"), body("rw (lem a c) x"));
    assert_ne!(body("rw lem x"), body("rw (lem a b) x"));
}

/// Every twin that the session admitted, by its abbreviation's name as the file writes it.
fn all_twins(c: &Checked) -> Vec<String> {
    let own = c.kernel_name("");
    let names = c.globals.defs().iter().flatten().map(|d| &*d.name);
    names
        .filter_map(crate::elab::twin::wrapper_name)
        .filter_map(|h| h.strip_prefix(&own).map(str::to_string))
        .collect()
}

/// What antt itself declares in a block gets no twin, though it unfolds everywhere and may leave parameters unused:
/// the value of an `open` line. Nor does `starred`, whose body names that value, a definition that antt made: so it is no plain
/// shorthand. `Tw`, declared beside them, gets its own.
#[test]
fn what_antt_declares_in_a_block_gets_none() {
    let c = checked(
        "\
data N2 : Type 0 where
  z2 : N2
  s2 : N2 → N2

record Ops (A : Type 0) : Type 0 where
  op : A → A → A

abbrev mk : {A : Type 0} → (A → A → A) → Ops A
mk f = record { op = f }

mod _ (T : Ty) (u : N2) (m : N2 → N2 → N2) where
  abbrev Tw : Type 0
  Tw = N2

  data E : Type 0 where
    c : Tw → E

  open mk m use op as star

  abbrev starred : N2
  starred = star z2 z2
",
    );
    assert_eq!(all_twins(&c), ["Tw"]);
}

/// The case that the twin was made for, in small: a lemma of a block that takes the proof before it, and whose type cites an
/// abbreviation of the block. Nested, no level's type holds the proof of the level before.
#[test]
fn a_nest_of_lemmas_does_not_carry_its_proofs_in_its_types() {
    let c = checked(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Way : ℕ → Type 0 where
  base : Way zero
  step : (n : ℕ) → Way n → Way (suc n)

mod _ (n : ℕ) (w : Way n) where
  abbrev up : ℕ
  up = suc n

  next : Way up
  next = step n w

three : Way (suc (suc (suc zero)))
three = next _ (next _ (next _ base))
",
    );
    assert_eq!(wrapper(&c, "up").kept, [0]);
    assert_eq!(cites(&c, "next", "up"), (false, true));
}
