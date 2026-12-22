// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a match on an indexed data type makes equal: that the reading sees it, and sees no more than is
//! there. Three kinds of program that descend by it alone: by two places made EQUAL; by a place made equal
//! to a constructor form that holds another, which is then BELOW it; by two places made equal to forms that
//! are built ALIKE. Beside them a red team: programs that do not descend, each of which some careless
//! version of the notion would pass. In most of them a function `g` that makes a value of the family at any
//! indices is handed in, so that the call can enter its own clause again: what `g` gives is any value.

use antt_elab::session::NoModules;

use crate::descent::search::{Found, search};
use crate::descent::{FunctionId, Verdict, Why, groups, groups_as_written};
use crate::read::Reader;
use crate::strikes::DATA;

/// The families, after [`crate::strikes`]'s declarations.
const FAMILIES: &str = "
data R : ℕ → ℕ → Type 0 where
  r : {n : ℕ} → R (suc n) (suc n)
  r2 : {n m : ℕ} → R n m
data E : ℕ → ℕ → Type 0 where
  e : {n : ℕ} → E n n
data Q (a : ℕ) : ℕ → Type 0 where
  q : Q a a
  qs : Q a (suc a)
data Up : ℕ → ℕ → Type 0 where
  up : {n : ℕ} → Up n (suc n)
  up2 : {n : ℕ} → Up (suc n) (suc (suc n))
data Two : ℕ → ℕ → Type 0 where
  two : {n m : ℕ} → Two (suc n) (suc m)
data ByValue : ℕ → ℕ → Type 0 where
  same : (n m : ℕ) → ByValue (plus n m) (plus n m)
  turned : (n m : ℕ) → ByValue (suc (plus n m)) (suc (plus m n))
  grown : (n m : ℕ) → ByValue (plus n m) (plus n (suc m))
data T : ℕ × ℕ → Type 0 where
  t : {n : ℕ} → T (suc n , suc n)
data EO : Ord → Ord → Type 0 where
  eo : {a : Ord} → EO a a
data EK : Ord → (ℕ → Ord) → Type 0 where
  ek : {h : ℕ → Ord} → EK (olim h) h
data EL : List ℕ → List ℕ → Type 0 where
  el : {a : ℕ} → {l : List ℕ} → EL (cons a l) (cons (suc a) l)
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data A : Type 0 where
  oo : A
  ss : A → A
data B : Type 0 where
  oo : B
  ss : B → B
data RA : A → A → Type 0 where
  ra : {n : A} → RA (ss n) (ss n)
  ra2 : {n m : A} → RA n m
data OnTr : Tr ℕ → Tr ℕ → Type 0 where
  ot : {s : Tr ℕ} → OnTr s s
data Bin : Type 0 where
  leaf : Bin
  node : Bin → Bin → Bin
data EB : Bin → Bin → Type 0 where
  eb : {a b d : Bin} → EB (node a b) (node a d)
data EM : Boxed → Boxed → Type 0 where
  em : {n : ℕ} → EM (mk n) (mk n)
mod _ (m : ℕ) where
  data InBlock : ℕ → Type 0 where
    ib : InBlock m
  data InBlock2 : ℕ → ℕ → Type 0 where
    ib2 : {n : ℕ} → InBlock2 n n
abbrev Rel : ℕ → ℕ → Type 0
Rel a b = R a b
abbrev Turned : ℕ → ℕ → Type 0
Turned a b = Up b a
abbrev ByCases : ℕ → ℕ → Type 0
ByCases zero b = R zero b
ByCases (suc a) b = R (suc a) b
";

/// The verdict on the function `name` of `functions`; `refined`: with what the index equations give.
fn read(functions: &str, name: &str, refined: bool) -> Verdict {
    let mut reader = Reader::new();
    let text = format!("{DATA}{FAMILIES}{functions}");
    let (module, _) = reader.text("", text, &mut NoModules);
    assert!(
        module.stopped.is_none() && module.unscoped.is_empty(),
        "{functions}\n{:?} {:?}",
        module.stopped,
        module.unscoped
    );
    let groups = match refined {
        true => groups(&reader.prog, &module.functions),
        false => groups_as_written(&reader.prog, &module.functions),
    };
    let mut all = groups.iter().flat_map(|group| {
        let verdicts = group.decide(&module.functions, &group.calls);
        // where the reading says that all of a group descends, no small values may lead back to themselves
        let fine = |v: &Verdict| matches!(v, Verdict::Descends | Verdict::NoCalls);
        if refined
            && verdicts.values().all(fine)
            && let Found::WayRound(way) = search(group, &group.calls)
        {
            panic!(
                "the reading says that this descends, and the search found a way round\n{functions}\n{way}"
            );
        }
        verdicts
    });
    let said = all.find(|(f, _)| f.of(&module.functions).spelled() == name);
    said.expect("the function is read").1
}

fn said(functions: &str, name: &str) -> Verdict {
    read(functions, name, true)
}

/// It descends, and by what the index equations give alone: without them there is a way round.
fn descends(functions: &str) {
    assert_eq!(said(functions, "f"), Verdict::Descends, "{functions}");
    let without = read(functions, "f", false);
    assert!(
        matches!(without, Verdict::Loops(_)),
        "without the index equations this should loop, and the reading says {without:?}\n{functions}"
    );
}

/// A control: it descends without them too.
fn descends_anyway(functions: &str) {
    assert_eq!(said(functions, "f"), Verdict::Descends, "{functions}");
    assert_eq!(
        read(functions, "f", false),
        Verdict::Descends,
        "{functions}"
    );
}

fn loops(functions: &str) {
    let said = said(functions, "f");
    assert!(matches!(said, Verdict::Loops(_)), "{functions}\n{said:?}");
}

/// No value reaches the clause that calls, so either verdict would be sound. What is held is the header's
/// word that such a point is read as it is written: it loops with the equations as it does without them.
fn loops_as_written(functions: &str) {
    let both = (said(functions, "f"), read(functions, "f", false));
    assert!(
        matches!(both, (Verdict::Loops(_), Verdict::Loops(_))),
        "with the index equations, then without them: {both:?}\n{functions}"
    );
}

fn undecided(functions: &str) {
    let expected = Verdict::Undecided(Why::IndicesNotRead);
    assert_eq!(said(functions, "f"), expected, "{functions}");
}

/// `f g v w x` over the family `family`, with two clauses that make no call and then `last`.
fn over(family: &str, last: &str) -> String {
    // (R's other constructor wants a clause, unless `last` has one for it)
    let other = match family == "R" && !["r2", ") x =", "elim"].iter().any(|w| last.contains(w)) {
        true => "f g (suc u) (suc w) r2 = zero\n",
        false => "",
    };
    format!(
        "abbrev f : ((a b : ℕ) → {family} a b) → (v w : ℕ) → {family} v w → ℕ\nf g v zero x = zero\nf g zero (suc w) x = zero\n{last}\n{other}"
    )
}

// ------------------------------------------------------------------------------ equal

#[test]
fn two_names_for_one_thing() {
    // a known fault, with a call that can enter its own clause again
    descends_anyway(&over(
        "R",
        "f g (suc u) (suc w) r = f g u (suc w) (g u (suc w))",
    ));
    descends(&over(
        "R",
        "f g (suc u) (suc w) r = f g w (suc w) (g w (suc w))",
    ));
    descends_anyway(&over(
        "R",
        "f g (suc u) (suc w) r = f g w (suc u) (g w (suc u))",
    ));
    descends_anyway(&over(
        "R",
        "f g (suc u) (suc w) r = f g u (suc u) (g u (suc u))",
    ));
    descends(&over(
        "E",
        "f g (suc u) (suc w) e = f g w (suc w) (g w (suc w))",
    ));
    // the constructor's own field, named
    descends(&over(
        "R",
        "f g (suc u) (suc w) (r {n = k}) = f g k (suc w) (g k (suc w))",
    ));
    descends(&over(
        "E",
        "f g (suc u) (suc w) (e {n = suc k}) = f g k (suc w) (g k (suc w))",
    ));
    // the other way about: argument 2 descends, by argument 1's name
    descends(&over(
        "R",
        "f g (suc u) (suc w) r = f g (suc u) u (g (suc u) u)",
    ));
}

#[test]
fn a_parameter_is_put_in_and_an_index_is_equated() {
    descends(
        "abbrev f : ((a b : ℕ) → Id ℕ a b) → (v w : ℕ) → Id ℕ v w → ℕ\nf g v zero x = zero\nf g zero (suc w) x = zero\nf g (suc u) (suc w) refl = f g w (suc w) (g w (suc w))\n",
    );
    descends(
        "abbrev f : ((a b : ℕ) → Q a b) → (v w : ℕ) → Q v w → ℕ\nf g v zero x = zero\nf g zero (suc w) x = zero\nf g (suc u) (suc w) q = f g w (suc w) (g w (suc w))\nf g (suc u) (suc w) qs = zero\n",
    );
}

#[test]
fn arguments_by_name_and_left_out() {
    descends(
        "abbrev f : ((a b : ℕ) → R a b) → {v : ℕ} → (w : ℕ) → R v w → ℕ\nf g zero x = zero\nf g {v = zero} (suc w) x = zero\nf g {v = suc u} (suc w) r = f g {v = w} (suc w) (g w (suc w))\nf g {v = suc u} (suc w) r2 = zero\n",
    );
    // the index that joins the two is an argument for which no pattern is written
    descends(
        "abbrev f : ((a b : ℕ) → E a b) → {i : ℕ} → (v w : ℕ) → E v i → E w i → ℕ\nf g zero w x y = zero\nf g (suc u) zero x y = zero\nf g (suc u) (suc w) e e = f g w (suc w) (g w (suc w)) (g (suc w) (suc w))\n",
    );
}

#[test]
fn patterns_beneath_patterns() {
    // the length of the tail is a field that does not count; the equations make it argument 1's part
    descends(
        "abbrev f : ((a : ℕ) → Vec ℕ a) → (v : ℕ) → Vec ℕ v → ℕ\nf g zero xs = zero\nf g (suc u) (vcons {n = k} x xs) = f g k (g k)\n",
    );
    descends(
        "abbrev f : ((a : ℕ) → Vec ℕ a) → (v : ℕ) → Vec ℕ v → ℕ\nf g zero xs = zero\nf g (suc zero) xs = zero\nf g (suc (suc u)) (vcons x (vcons {n = k} y ys)) = f g (suc k) (g (suc k))\n",
    );
}

#[test]
fn the_cases_of_a_body_elim_are_points() {
    descends(&over(
        "R",
        "f g (suc u) (suc w) = elim [ r ↦ f g w (suc w) (g w (suc w)) | r2 ↦ zero ]",
    ));
    // the equation is the case's own
    loops(&over(
        "R",
        "f g (suc u) (suc w) = elim [ r ↦ zero | r2 ↦ f g w (suc w) (g w (suc w)) ]",
    ));
}

#[test]
fn tuples() {
    descends(
        "abbrev f : ((p : ℕ × ℕ) → T p) → (p : ℕ × ℕ) → T p → ℕ\nf g (v , zero) x = zero\nf g (zero , suc w) x = zero\nf g (suc u , suc w) t = f g (w , suc w) (g (w , suc w))\n",
    );
    // a component's type speaks of the components before it
    descends(
        "abbrev f : ((a b : ℕ) → R a b) → (v : ℕ) × (w : ℕ) × R v w → ℕ\nf g (v , zero , x) = zero\nf g (zero , suc w , x) = zero\nf g (suc u , suc w , r2) = zero\nf g (suc u , suc w , r) = f g (w , suc w , g w (suc w))\n",
    );
}

#[test]
fn functions_declared_together_and_in_a_where_block() {
    let block = |first: &str, second: &str| {
        format!(
            "abbrev mutual\n  f : ((a b : ℕ) → R a b) → (v w : ℕ) → R v w → ℕ\n  f g v zero x = zero\n  f g zero (suc w) x = zero\n  f g (suc u) (suc w) r2 = zero\n  f g (suc u) (suc w) r = {first}\n  k : ((a b : ℕ) → R a b) → (v w : ℕ) → R v w → ℕ\n  k g v zero x = zero\n  k g zero (suc w) x = zero\n  k g (suc u) (suc w) {second}\n"
        )
    };
    descends(&block(
        "k g (suc w) (suc w) (g (suc w) (suc w))",
        "r = f g w (suc w) (g w (suc w))\n  k g (suc u) (suc w) r2 = zero",
    ));
    // (the second function needs no equation of its own here: the first hands it one value twice)
    descends(&block(
        "k g (suc w) (suc w) (g (suc w) (suc w))",
        "x = f g w (suc w) (g w (suc w))",
    ));
    // What the one's match makes equal is not so in the other: f (suc n) (suc n) calls k (suc n) (suc (suc n)),
    // which calls f (suc n) (suc n).
    loops(&block(
        "k g (suc u) (suc (suc w)) (g (suc u) (suc (suc w)))",
        "x = f g w w (g w w)",
    ));
    let inside = |call: &str| {
        let text = format!(
            "abbrev top : ((a b : ℕ) → R a b) → ℕ → ℕ\ntop g n = f n n (g n n)\n  where\n  f : (v w : ℕ) → R v w → ℕ\n  f v zero x = zero\n  f zero (suc w) x = zero\n  f (suc u) (suc w) r2 = zero\n  f (suc u) (suc w) r = {call}\n"
        );
        said(&text, "f")
    };
    assert_eq!(inside("f w (suc w) (g w (suc w))"), Verdict::Descends);
    assert!(matches!(
        inside("f (suc w) (suc w) (g (suc w) (suc w))"),
        Verdict::Loops(_)
    ));
}

#[test]
fn fields_that_are_functions() {
    let over = |last: &str| {
        format!(
            "abbrev f : ((a b : Ord) → EO a b) → (a b : Ord) → EO a b → ℕ\nf g oz b x = zero\nf g (olim h) oz x = zero\n{last}\n"
        )
    };
    descends(&over(
        "f g (olim h) (olim k) eo = f g (k zero) (olim k) (g (k zero) (olim k))",
    ));
    loops(&over(
        "f g (olim h) (olim k) eo = f g (olim k) (olim k) (g (olim k) (olim k))",
    ));
    // an argument made equal to a field that counts, applied
    descends(
        "abbrev f : ((a : Ord) → (k : ℕ → Ord) → EK a k) → (a : Ord) → (k : ℕ → Ord) → EK a k → ℕ\nf g oz k x = zero\nf g (olim h) k ek = f g (k zero) k (g (k zero) k)\n",
    );
}

#[test]
fn a_type_that_is_a_definition_of_one_clause_of_variables() {
    descends(
        "abbrev f : ((a b : ℕ) → R a b) → (v w : ℕ) → Rel v w → ℕ\nf g v zero x = zero\nf g zero (suc w) x = zero\nf g (suc u) (suc w) r2 = zero\nf g (suc u) (suc w) r = f g w (suc w) (g w (suc w))\n",
    );
    // its arguments go where its clause puts them: here v is suc w
    let turned = |call: &str| {
        format!(
            "abbrev f : ((a b : ℕ) → Up b a) → (v w : ℕ) → Turned v w → ℕ\nf g v w up = {call}\nf g v w up2 = zero\n"
        )
    };
    descends(&turned("f g w (suc w) (g w (suc w))"));
    loops(&turned("f g (suc v) v (g (suc v) v)"));
}

// ------------------------------------------------------------------------------ below, and alike

#[test]
fn a_place_made_equal_to_a_form_that_holds_another() {
    // w is suc v: argument 2 descends though argument 1 grows
    let over = |last: &str| {
        format!(
            "abbrev f : ((a b : ℕ) → Up a b) → (v w : ℕ) → Up v w → ℕ\n{last}\nf g v w up2 = zero\n"
        )
    };
    descends(&over("f g v w up = f g (suc v) v (g (suc v) v)"));
    // the same constructor form again is no smaller
    loops(&over(
        "f g v w up = f g (suc v) (suc v) (g (suc v) (suc v))",
    ));
    // read the wrong way round, v would be suc w
    loops(&over("f g v w up = f g w (suc w) (g w (suc w))"));
}

#[test]
fn two_places_made_equal_to_forms_built_alike() {
    // v and w are each suc of the hidden n. The second clause keeps argument 1 by argument 2's name while
    // argument 3 descends; the first makes argument 1 smaller while argument 3 grows.
    let text = |kept: &str| {
        format!(
            "abbrev f : ((a b : ℕ) → R a b) → (v w : ℕ) → ℕ → R v w → ℕ\nf g zero w zero x = zero\nf g (suc u) w zero x = f g u w (suc (suc zero)) (g u w)\nf g v w (suc k) r = f g {kept} w k (g {kept} w)\nf g v w (suc k) r2 = zero\n"
        )
    };
    descends_anyway(&text("v"));
    descends(&text("w"));
    loops(&text("(suc w)"));
    // a list's element does not count: the two lists are of one size, and their heads are not equal
    let lists = |call: &str| {
        format!(
            "abbrev f : ((a b : List ℕ) → EL a b) → (a b : List ℕ) → ℕ → EL a b → ℕ\nf g nil b zero x = zero\nf g (cons hd l) b zero x = f g l b (suc (suc zero)) (g l b)\nf g a b (suc k) el = {call}\n"
        )
    };
    descends(&lists("f g b b k (g b b)"));
    loops(&lists("f g (cons zero b) b k (g (cons zero b) b)"));
}

// ------------------------------------------------------------------------------ the red team

#[test]
fn forms_that_are_alike_at_one_field_that_counts_and_not_at_another() {
    // x is node a b and y is node a d: neither bounds the other
    loops(
        "abbrev f : ((a b : Bin) → EB a b) → (x y : Bin) → ℕ → EB x y → ℕ\nf g leaf y zero p = zero\nf g (node l s) y zero p = f g l y (suc (suc zero)) (g l y)\nf g x y (suc k) eb = f g y y k (g y y)\n",
    );
    // what they share is below both
    descends(
        "abbrev f : ((a b : Bin) → EB a b) → (x y : Bin) → EB x y → ℕ\nf g x y (eb {a = l}) = f g (node y y) l (g (node y y) l)\n",
    );
}

#[test]
fn a_field_of_a_form_that_does_not_count() {
    // x is mk k, and this mk is Boxed's, by the family's declaration: its field does not count, as Unary's
    // does. (The call is ill typed. An arc has to hold of the sizes whatever the call's type.)
    loops(
        "abbrev f : ((a b : Boxed) → EM a b) → (x y : Boxed) → EM x y → ℕ\nf g x y (em {n = k}) = f g k y (g k y)\n",
    );
}

#[test]
fn equations_that_speak_of_very_many_values() {
    // The row's clause beside a tower of 130 constructors, which the call hands on as it is: the point
    // has more values than the sizes are worked out for, so it is given up and counted as not read.
    let tower = format!("{}k{}", "(suc ".repeat(130), ")".repeat(130));
    undecided(&format!(
        "abbrev f : ((a b : ℕ) → E a b) → (v w : ℕ) → E v w → ℕ → ℕ\nf g (suc u) (suc w) e {tower} = f g w (suc w) (g w (suc w)) {tower}\nf g v w x k = zero\n"
    ));
}

#[test]
fn a_parameter_of_a_module_block() {
    // From outside the block the data type takes the block's parameter first, and each use gives its own:
    // a is i and b is j. What the declaration calls m is not read.
    undecided(
        "abbrev f : ((i a : ℕ) → InBlock i a) → (i j a b : ℕ) → InBlock i a → InBlock j b → ℕ\nf g i j zero b x y = zero\nf g i j (suc u) zero x y = zero\nf g i j (suc u) (suc w) ib ib = f g i j w (suc w) (g i w) (g j (suc w))\n",
    );
    // the indices are the last arguments
    let last = |clause: &str| {
        format!(
            "abbrev f : ((i a b : ℕ) → InBlock2 i a b) → (i v w : ℕ) → InBlock2 i v w → ℕ\nf g zero v w x = zero\nf g (suc j) zero w x = zero\nf g (suc j) (suc u) zero x = zero\n{clause}\n"
        )
    };
    descends(&last(
        "f g (suc j) (suc u) (suc w) ib2 = f g (suc j) w (suc w) (g (suc j) w (suc w))",
    ));
    // f g (suc (suc n)) (suc n) (suc n) ib2 leads to itself
    loops(&last(
        "f g (suc j) (suc u) (suc w) ib2 = f g (suc j) j j (g (suc j) j j)",
    ));
}

#[test]
fn an_equation_read_the_wrong_way_round() {
    // suc u is suc n and w is suc (suc n): w is LARGER than argument 1
    loops(
        "abbrev f : ((a b : ℕ) → Up a b) → (v w : ℕ) → Up v w → ℕ\nf g zero w x = zero\nf g (suc u) w up = zero\nf g (suc u) w up2 = f g w (suc w) (g w (suc w))\n",
    );
    // w is suc a where a is the parameter, argument 1
    loops(
        "abbrev f : ((a b : ℕ) → Q a b) → (v w : ℕ) → Q v w → ℕ\nf g v w q = zero\nf g v w qs = f g w (suc w) (g w (suc w))\n",
    );
}

#[test]
fn a_variable_equated_with_a_term_that_holds_it() {
    // v is n and v is suc n: no value matches, and nothing is made of it
    loops_as_written(
        "abbrev f : ((a : ℕ) → Up a a) → (v : ℕ) → Up v v → ℕ\nf g v up = f g v (g v)\nf g v up2 = zero\n",
    );
    loops_as_written(
        "abbrev f : ((a : ℕ) → Up a a) → (v : ℕ) → ℕ → Up v v → ℕ\nf g (suc u) k up = f g (suc u) u (g (suc u))\nf g v k x = zero\n",
    );
    // a clash likewise
    loops_as_written(
        "abbrev f : ((a b : ℕ) → R a b) → (v w : ℕ) → R v w → ℕ\nf g (suc u) zero r = f g (suc u) zero (g (suc u) zero)\nf g v w x = zero\n",
    );
}

#[test]
fn an_equation_of_another_clause_or_constructor() {
    // the clause that calls matches r2, under which nothing is equal
    loops(&over(
        "R",
        "f g (suc u) (suc w) r = zero\nf g (suc u) (suc w) r2 = f g w (suc w) (g w (suc w))",
    ));
    // … or a variable
    loops(&over(
        "R",
        "f g (suc u) (suc w) x = f g w (suc w) (g w (suc w))",
    ));
    // two fields of one constructor, each its own
    loops(&over(
        "Two",
        "f g (suc u) (suc w) two = f g w (suc w) (g w (suc w))",
    ));
    // two matches on one constructor: each has its own hidden n
    loops(
        "abbrev f : ((a b : ℕ) → E a b) → (v w x y : ℕ) → E v w → E x y → ℕ\nf g zero w x y p s = zero\nf g (suc u) w zero y p s = zero\nf g (suc u) w (suc z) y e e = f g z w (suc z) y (g z w) (g (suc z) y)\n",
    );
    // … and what it does make equal is seen
    descends(
        "abbrev f : ((a b : ℕ) → E a b) → (v w x y : ℕ) → E v w → E x y → ℕ\nf g zero w x y p s = zero\nf g (suc u) zero x y p s = zero\nf g (suc u) (suc z) x y e e = f g z (suc z) x y (g z (suc z)) (g x y)\n",
    );
}

#[test]
fn a_call_that_ascends_or_stays_on_what_is_made_equal() {
    loops(&over(
        "R",
        "f g (suc u) (suc w) r = f g (suc w) (suc w) (g (suc w) (suc w))",
    ));
    loops(&over(
        "R",
        "f g (suc u) (suc w) r = f g (suc (suc w)) (suc u) (g (suc (suc w)) (suc u))",
    ));
    loops(&over(
        "R",
        "f g (suc u) (suc w) (r {n = k}) = f g (suc k) (suc k) (g (suc k) (suc k))",
    ));
}

#[test]
fn equal_by_the_value_of_a_definition() {
    // Each occurrence of a term that is not read is a value of its own. antt, which evaluates, may know
    // more, so what fails for want of it is undecided; it is never justified.
    undecided(&over(
        "ByValue",
        "f g (suc u) (suc w) (turned n m) = f g w (suc w) (g w (suc w))",
    ));
    undecided(
        "abbrev f : ((a b : ℕ) → ByValue a b) → (v w : ℕ) → ByValue v w → ℕ\nf g v w (grown n m) = f g w w (g w w)\nf g v w (same n m) = zero\nf g v w (turned n m) = zero\n",
    );
    // (this one does keep argument 1: the reading does not compare what it does not read)
    undecided(
        "abbrev f : ((a b : ℕ) → ByValue a b) → (v w : ℕ) → ℕ → ByValue v w → ℕ\nf g zero w zero x = zero\nf g (suc u) w zero x = f g u w (suc (suc zero)) (g u w)\nf g v w (suc k) (same n m) = f g w w k (g w w)\nf g v w (suc k) (turned n m) = zero\nf g v w (suc k) (grown n m) = zero\n",
    );
    // the type is a definition by cases, applied
    undecided(
        "abbrev f : ((a b : ℕ) → R a b) → (v w : ℕ) → ByCases v w → ℕ\nf g v zero x = zero\nf g zero (suc w) x = zero\nf g (suc u) (suc w) r2 = zero\nf g (suc u) (suc w) r = f g w (suc w) (g w (suc w))\n",
    );
    // … but a way round that leaves only points whose equations are read whole is a loop
    loops(&over(
        "ByValue",
        "f g (suc u) (suc w) x = f g w (suc w) (g w (suc w))",
    ));
}

#[test]
fn an_elim_expression_and_the_clause_around_a_where_block() {
    // A KNOWN INCOMPLETENESS, pinned so that a change to it is seen. This one ends: the case is run only
    // where x is r. The reading says that it loops, since of an elim with a scrutinee nothing is derived.
    loops(&over(
        "R",
        "f g (suc u) (suc w) x = elim x [ r ↦ f g w (suc w) (g w (suc w)) | r2 ↦ zero ]",
    ));
    // what the clause around the block has made equal is not read inside the block: undecided, since the
    // signature inside speaks of that clause's variables
    let text = "abbrev top : ((a b : ℕ) → E a b) → (u w : ℕ) → E u w → ℕ\ntop g u w e = f u w (g u u) (g w w)\n  where\n  f : (a b : ℕ) → E a u → E b w → ℕ\n  f zero b x y = zero\n  f (suc m) zero x y = zero\n  f (suc m) (suc d) e e = f d (suc d) (g d u) (g (suc d) w)\n";
    assert_eq!(said(text, "f"), Verdict::Undecided(Why::IndicesNotRead));
}

#[test]
fn constructors_of_one_name_and_path_constructors() {
    // oo and ss are A's and B's: which is meant goes by the declared type
    descends(
        "abbrev f : ((a b : A) → RA a b) → (v w : A) → RA v w → ℕ\nf g v oo x = zero\nf g oo (ss w) x = zero\nf g (ss u) (ss w) ra2 = zero\nf g (ss u) (ss w) ra = f g w (ss w) (g w (ss w))\n",
    );
    // two families matched in one clause
    descends(
        "abbrev f : ((a b : ℕ) → R a b) → ((a : ℕ) → Fin a) → (v w : ℕ) → R v w → Fin v → ℕ\nf g j v zero x i = zero\nf g j zero (suc w) x i = zero\nf g j (suc u) (suc w) r2 i = zero\nf g j (suc u) (suc w) r fz = zero\nf g j (suc u) (suc w) r (fs {n = k} i) = f g j k (suc w) (g k (suc w)) (j k)\n",
    );
    // the index of what fs holds is argument 1's part, and suc of it is argument 1 again
    loops(
        "abbrev f : ((a : ℕ) → Fin a) → (v : ℕ) → Fin v → ℕ\nf g zero i = zero\nf g (suc u) fz = zero\nf g (suc u) (fs {n = k} i) = f g (suc k) (g (suc k))\n",
    );
    // Nothing is made of a path constructor: were squash taken to be injective, w would be u, which is
    // smaller than argument 3, and this would descend. The call is read whole.
    undecided(
        "abbrev f : ((a b : Tr ℕ) → OnTr a b) → (ℕ → Tr ℕ) → (a b : Tr ℕ) → OnTr a b → ℕ\nf g h (inc n) b x = zero\nf g h (squash u v i) (inc n) x = zero\nf g h (squash u v i) (squash w y j) ot = f g h w (h zero) (g w (h zero))\n",
    );
}

#[test]
fn numerals() {
    // A numeral is not read. In a call: this one loops at suc zero.
    assert_eq!(
        said("abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = f 1\n", "f"),
        Verdict::Undecided(Why::Numeral)
    );
    // In an index it is a hidden value. These loop, at w = 1 and at v = 0.
    undecided("abbrev f : ((b : ℕ) → E 1 b) → (w : ℕ) → E 1 w → ℕ\nf g w e = f g w (g w)\n");
    undecided(
        "abbrev f : ((a : ℕ) → Up a 1) → (v : ℕ) → Up v 1 → ℕ\nf g v up = f g v (g v)\nf g v up2 = zero\n",
    );
}

/// The search for a counterexample is not blind at a point that has equations, and does not enter it
/// with values of which they cannot hold.
#[test]
fn the_search_enters_a_point_with_the_values_of_which_its_equations_hold() {
    let found = |functions: &str| {
        let mut reader = Reader::new();
        let text = format!("{DATA}{FAMILIES}{functions}");
        let (module, _) = reader.text("", text, &mut NoModules);
        let all = groups(&reader.prog, &module.functions);
        let is_f = |k: &FunctionId| k.of(&module.functions).spelled() == "f";
        let group = all.iter().find(|g| g.functions.iter().any(is_f));
        let group = group.expect("it declares f");
        matches!(search(group, &group.calls), Found::WayRound(_))
    };
    // f g (suc n) (suc n) r leads to itself
    assert!(found(&over(
        "R",
        "f g (suc u) (suc w) r = f g (suc w) (suc w) (g (suc w) (suc w))"
    )));
    // f g v (suc v) up leads to itself: no pattern builds the suc
    assert!(found(
        "abbrev f : ((a b : ℕ) → Up a b) → (v w : ℕ) → Up v w → ℕ\nf g v w up = f g v w (g v w)\nf g v w up2 = zero\n"
    ));
    // f g (suc zero) (suc (suc zero)) r would lead to itself, and is ill typed
    assert!(!found(&over(
        "R",
        "f g (suc u) (suc w) r = f g w (suc w) (g w (suc w))"
    )));
}
