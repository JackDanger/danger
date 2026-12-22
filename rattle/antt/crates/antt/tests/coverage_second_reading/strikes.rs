// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! That the test bites. Each strike is a small program with a case left out, read as the trees'
//! texts are, with antt's verdict PRETENDED to be "admitted": the comparison must turn RED and name
//! the missing case. Its honest twin, the same declarations with the clauses complete, must not.
//! Then the positive control: the reject fixtures pinned `MissingCases`.

use std::path::Path;

use antt_elab::session::{self, CheckOptions, NoModules};

use crate::decide::{Verdict, Why};
use crate::read::Reader;
use crate::{Antt, Job, Tally, Tree};

/// Declarations the strikes share.
const DATA: &str = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Maybe (A : Type 0) : Type 0 where
  nothing : Maybe A
  just : A → Maybe A
data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data Interval : Type 0 where
  left right : Interval
  seg : (i : 𝕀) → Interval [ i = 0 ↦ left | i = 1 ↦ right ]
data At : Interval → Type 0 where
  atL : At left
  atR : At right
data Tag : Bool → Type 0 where
  tag : (b : Bool) → Tag b
data Color : Type 0 where
  zero red : Color
mutual
  data Even : ℕ → Type 0 where
    ezero : Even zero
    esuc : {n : ℕ} → Odd n → Even (suc n)
  data Odd : ℕ → Type 0 where
    osuc : {n : ℕ} → Even n → Odd (suc n)
";

/// The comparison over every function by clauses of `DATA` followed by `functions`, antt's verdict on
/// each pretended to be `antt`.
fn pretend(functions: &str, antt: Antt) -> Tally {
    let mut reader = Reader::new();
    let (module, _) = reader.text("", format!("{DATA}{functions}"), &mut NoModules);
    assert!(
        module.stopped.is_none() && module.unscoped.is_empty(),
        "{functions}\n{:?} {:?}",
        module.stopped,
        module.unscoped
    );
    let mut tally = Tally::default();
    for (f, (readings, _)) in module.functions.iter().zip(module.readings(&reader.prog)) {
        for reading in readings
            .clauses
            .into_iter()
            .chain(readings.elims.into_iter().map(|(_, r)| r))
        {
            tally.compare(f.spelled(), antt, reading);
        }
    }
    tally
}

/// The comparison over the same text with antt's own verdicts, not pretended ones.
fn really(functions: &str) -> Tree {
    let src = format!("{DATA}{functions}");
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        let checked = session::check_file_with(&src, CheckOptions::under(limits));
        let mut reader = Reader::new();
        let (module, _) = reader.text("", src, &mut NoModules);
        let mut tree = Tree::default();
        crate::compare_text(&mut tree, &reader, "", &module, &checked.decls, false);
        tree
    })
}

/// `struck` admitted is RED for want of exactly `missing`; `honest` admitted is agreed covered. And antt itself, asked, admits
/// `honest` whole and reports `struck`'s missing case.
fn strike(struck: &str, missing: &str, honest: &str) {
    strike_on_the_reading(struck, missing, honest);
    let (twin, struck_one) = (really(honest), really(struck));
    let agreed = twin.clauses.agreed_covered + twin.elims.agreed_covered;
    assert_eq!(
        agreed,
        twin.clauses.read + twin.elims.read,
        "antt on:\n{honest}"
    );
    let missing = struck_one.clauses.agreed_missing + struck_one.elims.agreed_missing;
    assert_eq!(missing, 1, "antt on:\n{struck}");
    assert!(
        struck_one.clauses.red.is_empty() && struck_one.elims.red.is_empty(),
        "{struck}"
    );
}

/// [`strike`] without asking antt: for texts that antt refuses for another reason than their coverage.
fn strike_on_the_reading(struck: &str, missing: &str, honest: &str) {
    let red = pretend(struck, Antt::Admits).red;
    assert_eq!(
        red.len(),
        1,
        "one function is struck in:\n{struck}\n{red:?}"
    );
    assert!(
        red[0].ends_with(&format!("nothing for: {missing}")),
        "{}",
        red[0]
    );
    let twin = pretend(honest, Antt::Admits);
    assert!(
        twin.red.is_empty() && twin.undecided.is_empty(),
        "{honest}\n{:?}",
        twin.red
    );
    assert_eq!(twin.agreed_covered, twin.read, "{honest}");
    // and the other way round: MissingCases said of the honest twin is RED, of the struck one not
    assert_eq!(
        pretend(honest, Antt::MissingCases).red.len(),
        twin.read,
        "{honest}"
    );
    assert_eq!(
        pretend(struck, Antt::MissingCases).agreed_missing,
        1,
        "{struck}"
    );
}

/// A declaration with a path that no `use` line names is read, also where a second path shows only once the first is followed.
#[test]
fn a_path_that_no_line_names_is_followed() {
    let low = |name: &str| {
        let text = "pub data N : Type 0 where\n  z : N\n".to_string();
        (name.to_string(), text)
    };
    let mut modules = session::MemoryModules([low("lib.A"), low("lib.B")].into_iter().collect());
    let text = "f : lib.A.N → package.lib.B.N\nf lib.A.z = lib.B.z\n".to_string();
    let (module, _) = Reader::new().text("lib.C", text, &mut modules);
    assert_eq!((module.functions.len(), module.unscoped), (1, Vec::new()));
}

#[test]
fn a_plain_case_left_out() {
    strike(
        "abbrev f : Bool → ℕ\nf true = zero\n",
        "f false",
        "abbrev f : Bool → ℕ\nf true = zero\nf false = zero\n",
    );
}

#[test]
fn a_nested_case_left_out() {
    strike(
        "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc (suc n)) = n\n",
        "f (suc zero)",
        "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc zero) = zero\nf (suc (suc n)) = n\n",
    );
    strike(
        "abbrev f : ℕ → ℕ → ℕ\nf zero n = n\nf (suc m) (suc k) = m\n",
        "f (suc _) zero",
        "abbrev f : ℕ → ℕ → ℕ\nf zero n = n\nf (suc m) zero = m\nf (suc m) (suc k) = m\n",
    );
    strike(
        "abbrev f : Maybe (Maybe Bool) → ℕ\nf nothing = zero\nf (just nothing) = zero\nf (just (just true)) = zero\n",
        "f (just (just false))",
        "abbrev f : Maybe (Maybe Bool) → ℕ\nf nothing = zero\nf (just nothing) = zero\nf (just (just b)) = zero\n",
    );
}

#[test]
fn an_indexed_case_left_out_where_the_constructor_is_possible() {
    // at a variable index both constructors fit; at `suc n` only `cons` does
    strike(
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n nil = zero\n",
        "f (suc _) (cons _ _)",
        "abbrev f : (n : ℕ) → Vec ℕ (suc n) → ℕ\nf n (cons x xs) = x\n",
    );
    // two deep: each tail's length is solved by the match above it, so `nil`, `cons x nil` and a
    // third `cons` need no clause
    strike(
        "abbrev f : Vec ℕ (suc (suc zero)) → Bool → ℕ\nf (cons x (cons y nil)) true = x\n",
        "f (cons {n = (suc zero)} _ (cons {n = zero} _ nil)) false",
        "abbrev f : Vec ℕ (suc (suc zero)) → Bool → ℕ\nf (cons x (cons y nil)) true = x\nf (cons x (cons y nil)) false = y\n",
    );
}

#[test]
fn a_case_that_only_an_empty_argument_rules_out_is_written() {
    // no other argument is searched for an empty type: the case is missing until an absurd clause says which argument shows it
    strike(
        "abbrev f : (n : ℕ) → Fin n → ℕ\nf (suc n) i = n\n",
        "f zero _",
        "abbrev f : (n : ℕ) → Fin n → ℕ\nf zero i = elim i [ ]\nf (suc n) i = n\n",
    );
    strike(
        "abbrev f : Bool → ⊥ → ℕ\nf true e = zero\n",
        "f false _",
        "abbrev f : Bool → ⊥ → ℕ\nf true e = zero\nf false e = elim e [ ]\n",
    );
    // an absurd clause holds only where every constructor is ruled out: `Fin zero` has none that fits, `Fin (suc zero)` has one
    strike(
        "abbrev f : (n : ℕ) → Fin (suc n) → ℕ\nf zero i = elim i [ ]\nf (suc n) i = n\n",
        "f zero (fz {n = zero})",
        "abbrev f : (n : ℕ) → Fin n → ℕ\nf zero i = elim i [ ]\nf (suc n) i = n\n",
    );
    // a cycle refutes, an equation that can be solved does not
    strike(
        "abbrev f : Bool → (m n : ℕ) → Id ℕ n (suc m) → ℕ\nf true m n e = zero\nf false m n e = elim e [ ]\n",
        "f false _ (suc _) refl",
        "abbrev f : Bool → (n : ℕ) → Id ℕ n (suc (suc n)) → ℕ\nf true n e = zero\nf false n e = elim e [ ]\n",
    );
}

#[test]
fn a_path_constructor_left_out() {
    strike(
        "abbrev f : S¹ → S¹\nf base = base\n",
        "f (loop _)",
        "abbrev f : S¹ → S¹\nf base = base\nf (loop i) = loop i\n",
    );
}

#[test]
fn a_constructor_at_an_index_of_a_higher_inductive_type_is_never_impossible() {
    // (antt is not asked: it cannot solve the index equations of either case, and since every clause must hold by `refl` it refuses
    // a clause that stands under such an equation, `IndexEquationNotSolved`, whatever the clauses cover)
    strike_on_the_reading(
        "abbrev f : At left → ℕ\nf atL = zero\n",
        "f atR",
        "abbrev f : At left → ℕ\nf atL = zero\nf atR = zero\n",
    );
}

#[test]
fn a_case_left_out_inside_a_tuple() {
    strike(
        "abbrev f : Bool × ℕ → ℕ\nf (true , n) = n\n",
        "f (false , _)",
        "abbrev f : Bool × ℕ → ℕ\nf (true , n) = n\nf (false , n) = n\n",
    );
    // a dependent component: its type follows the match on the first
    strike(
        "abbrev f : (n : ℕ) × Fin n → ℕ\nf (suc n , i) = n\n",
        "f (zero , _)",
        "abbrev f : (n : ℕ) × Fin n → ℕ\nf (zero , i) = elim i [ ]\nf (suc n , i) = n\n",
    );
}

#[test]
fn a_case_left_out_at_an_implicit_argument() {
    strike(
        "abbrev f : {b : Bool} → Tag b → ℕ\nf {b = true} t = zero\n",
        "f {b = false} _",
        "abbrev f : {b : Bool} → Tag b → ℕ\nf {b = true} t = zero\nf {b = false} t = zero\n",
    );
    // left out, an implicit argument is a variable; the match on the vector determines it
    strike(
        "abbrev f : {n : ℕ} → Vec ℕ n → ℕ\nf (cons x xs) = x\n",
        "f {n = zero} nil",
        "abbrev f : {n : ℕ} → Vec ℕ n → ℕ\nf nil = zero\nf (cons {n = m} x xs) = m\n",
    );
}

#[test]
fn a_case_left_out_in_a_where_bound_function() {
    strike(
        "abbrev f : ℕ → ℕ\nf n = go true where\n  go : Bool → ℕ\n  go true = n\n",
        "go false",
        "abbrev f : ℕ → ℕ\nf n = go true where\n  go : Bool → ℕ\n  go true = n\n  go false = n\n",
    );
    // a variable of the enclosing clause that nothing there determines is a variable here too
    strike(
        "abbrev f : (A : Type 0) → ℕ → ℕ\nf A n = zero where\n  go : A → Bool → ℕ\n  go a true = n\n",
        "go _ false",
        "abbrev f : (A : Type 0) → ℕ → ℕ\nf A n = zero where\n  go : A → Bool → ℕ\n  go a true = n\n  go a false = n\n",
    );
}

#[test]
fn a_case_left_out_in_a_mutual_block() {
    strike(
        "abbrev mutual\n  e : {n : ℕ} → Even n → ℕ\n  e ezero = zero\n  o : {n : ℕ} → Odd n → ℕ\n  o (osuc x) = e x\n",
        "e {n = (suc _)} (esuc _)",
        "abbrev mutual\n  e : {n : ℕ} → Even n → ℕ\n  e ezero = zero\n  e (esuc x) = o x\n  o : {n : ℕ} → Odd n → ℕ\n  o (osuc x) = e x\n",
    );
}

#[test]
fn constructors_that_share_a_name_are_told_apart_by_the_columns_sort() {
    strike(
        "abbrev f : Color → ℕ → ℕ\nf zero zero = zero\nf red n = n\n",
        "f zero (suc _)",
        "abbrev f : Color → ℕ → ℕ\nf zero zero = zero\nf zero (suc n) = n\nf red n = n\n",
    );
}

#[test]
fn an_empty_elim_written_on_an_inhabited_variable() {
    // (an absurd clause is a split of the function's own, so the case that it claims away is the function's)
    strike(
        "abbrev f : ⊥ → Maybe Bool → ℕ\nf e nothing = elim e [ ]\nf e (just b) = elim b [ ]\n",
        "f _ (just true)",
        "abbrev f : ⊥ → Maybe Bool → ℕ\nf e nothing = elim e [ ]\nf e (just b) = elim e [ ]\n",
    );
}

#[test]
fn a_case_left_out_of_an_elim_expression() {
    // on a variable of the clause, as the function's next argument, and deep inside a body
    strike(
        "abbrev f : ℕ → Bool → ℕ\nf n b = elim b [ true ↦ n ]\n",
        "false",
        "abbrev f : ℕ → Bool → ℕ\nf n b = elim b [ true ↦ n | false ↦ n ]\n",
    );
    strike(
        "abbrev f : (n : ℕ) → Vec ℕ (suc n) → Bool → ℕ\nf n = elim [ cons x xs ↦ elim [ true ↦ x ] ]\n",
        "false",
        "abbrev f : (n : ℕ) → Vec ℕ (suc n) → Bool → ℕ\nf n = elim [ cons x xs ↦ elim [ true ↦ x | false ↦ x ] ]\n",
    );
    strike(
        "abbrev f : ℕ → ℕ\nf = elim [ zero ↦ zero | suc n ↦ suc (elim n [ suc m ↦ m ]) ]\n",
        "zero",
        "abbrev f : ℕ → ℕ\nf = elim [ zero ↦ zero | suc n ↦ suc (elim n [ zero ↦ zero | suc m ↦ m ]) ]\n",
    );
    // on a variable that the clause's own match has determined: every case is wanted all the same
    strike(
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n nil = elim n [ zero ↦ zero ]\nf n (cons x xs) = x\n",
        "(suc _)",
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n nil = elim n [ zero ↦ zero | suc k ↦ k ]\nf n (cons x xs) = x\n",
    );
}

#[test]
fn a_case_left_out_at_a_type_that_is_a_definition() {
    // the column's sort is the one sort that has the constructors named
    strike(
        "abbrev B : Type 0\nB = Bool\nabbrev f : B → ℕ\nf true = zero\n",
        "f false",
        "abbrev B : Type 0\nB = Bool\nabbrev f : B → ℕ\nf true = zero\nf false = zero\n",
    );
    // and past the end of the written type
    strike(
        "abbrev T : Type 0\nT = Bool → ℕ\nabbrev f : ℕ → T\nf n true = n\n",
        "f _ false",
        "abbrev T : Type 0\nT = Bool → ℕ\nabbrev f : ℕ → T\nf n true = n\nf n false = n\n",
    );
}

#[test]
fn a_case_that_only_an_unfolded_definition_shows() {
    // definitions of one clause with variables only are unfolded: `Not A` is a function type, so no
    // empty argument; `two` is `suc (suc zero)`, so `nil` cannot occur; `Pred` ends in a function type
    let defs = "abbrev Not : Type 0 → Type 0\nNot A = A → ⊥\nabbrev two : ℕ\ntwo = suc (suc zero)\nabbrev Pred : Type 0 → Type 0\nPred A = A → Bool → ℕ\n";
    strike(
        &format!("{defs}abbrev f : Not ℕ → Bool → ℕ\nf h true = zero\n"),
        "f _ false",
        &format!("{defs}abbrev f : Not ℕ → Bool → ℕ\nf h true = zero\nf h false = zero\n"),
    );
    strike(
        &format!("{defs}abbrev f : Vec ℕ two → Bool → ℕ\nf (cons x xs) true = x\n"),
        "f (cons {n = (suc zero)} _ _) false",
        &format!("{defs}abbrev f : Vec ℕ two → ℕ\nf (cons x xs) = x\n"),
    );
    strike(
        &format!("{defs}abbrev f : Pred ℕ\nf n true = n\n"),
        "f _ false",
        &format!("{defs}abbrev f : Pred ℕ\nf n true = n\nf n false = n\n"),
    );
}

#[test]
fn a_case_left_out_inside_a_parametrized_module() {
    strike(
        "mod _ (A : Type 0) (k : ℕ) where\n  abbrev f : A → Bool → ℕ\n  f a true = k\n",
        "f _ false",
        "mod _ (A : Type 0) (k : ℕ) where\n  abbrev f : A → Bool → ℕ\n  f a true = k\n  f a false = k\n",
    );
    // a data type of the block, seen from inside the block, is at the block's own parameters
    let boxed = "mod _ (A : Type 0) where\n  data Box : Type 0 where\n    box : A → Box\n";
    strike(
        &format!("{boxed}  f : Box → Bool → ℕ\n  f (box a) true = zero\n"),
        "f (box _) false",
        &format!(
            "{boxed}  f : Box → Bool → ℕ\n  f (box a) true = zero\n  f (box a) false = zero\n"
        ),
    );
}

/// Where the reading cannot see, it says so, whatever antt says: never RED, never agreed.
#[test]
fn what_cannot_be_seen_is_counted_and_not_guessed() {
    let undecided = |functions: &str, name: &str, why: Why| {
        for antt in [Antt::Admits, Antt::MissingCases] {
            let tally = pretend(functions, antt);
            let counted = tally
                .undecided
                .get(&why)
                .map(|(n, first)| (*n, first.as_str()));
            assert_eq!(counted, Some((1, name)), "{functions}");
            let red = tally.red.iter().any(|r| r.starts_with(&format!("{name}:")));
            assert!(!red, "{functions}\n{:?}", tally.red);
        }
        let asked = really(functions);
        assert!(
            asked.clauses.red.is_empty() && asked.elims.red.is_empty(),
            "antt on:\n{functions}"
        );
    };
    // (a definition by cases is not unfolded: there is no evaluator here)
    let twice = "abbrev twice : ℕ → ℕ\ntwice zero = zero\ntwice (suc n) = suc (suc (twice n))\n";
    // an absent constructor against an index that antt evaluates
    undecided(
        &format!("{twice}abbrev f : Vec ℕ (twice (suc zero)) → ℕ\nf (cons x xs) = x\n"),
        "f",
        Why::Definition,
    );
    // an absurd clause on an argument whose type might be empty
    undecided(
        &format!(
            "{twice}abbrev f : Bool → Fin (twice zero) → ℕ\nf true i = zero\nf false i = elim i [ ]\n"
        ),
        "f",
        Why::Definition,
    );
    // a variable of the enclosing clause that the clause's own match has determined: to antt `n` is
    // `zero` there and `cons` cannot occur
    undecided(
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n nil = go nil where\n  go : Vec ℕ n → ℕ\n  go nil = zero\nf n (cons x xs) = x\n",
        "go",
        Why::OuterVariable,
    );
    // a data type of a `mod _` block seen from outside it: to antt `a : ⊥`, and the absurd clause holds
    undecided(
        "mod _ (A : Type 0) where\n  data Box : Type 0 where\n    box : A → Box\nabbrev f : Box ⊥ → Bool → ℕ\nf (box a) true = zero\nf (box a) false = elim a [ ]\n",
        "f",
        Why::OuterVariable,
    );
    // an index equation at a variable bound outside the function, which nothing solves: a cycle and
    // an equation that could hold look alike from here
    for index in ["suc n", "suc zero"] {
        undecided(
            &format!(
                "mod _ (n : ℕ) where\n  abbrev f : Bool → Id ℕ n ({index}) → ℕ\n  f true e = zero\n  f false e = elim e [ ]\n"
            ),
            "f",
            Why::FixedVariable,
        );
        undecided(
            &format!(
                "abbrev g : ℕ → ℕ\ng n = zero where\n  f : Bool → Id ℕ n ({index}) → ℕ\n  f true e = zero\n  f false e = elim e [ ]\n"
            ),
            "f",
            Why::FixedVariable,
        );
    }
    // past the end of the type that can be read, a pattern by name has no place
    undecided(
        "abbrev W : Bool → Type 0\nW true = {b c : Bool} → ℕ → ℕ\nW false = ℕ\nabbrev f : W true\nf {b = true} x = zero\nf {c = false} x = zero\n",
        "f",
        Why::NamedArgumentNotFound,
    );
    // every constructor of an indexed higher inductive type refuted: this reading does not say what antt makes of that
    undecided(
        "data IH : ℕ → Type 0 where\n  ip : IH zero\n  il : (i : 𝕀) → IH zero [ i = 0 ↦ ip | i = 1 ↦ ip ]\nabbrev f : Bool → IH (suc zero) → Bool\nf true x = true\nf false x = elim x [ ]\n",
        "f",
        Why::EmptyHigherFamily,
    );
    // … nor take an `elim` with no case on one for complete
    let no_case = pretend(
        "data IH : ℕ → Type 0 where\n  ip : IH zero\n  il : (i : 𝕀) → IH zero [ i = 0 ↦ ip | i = 1 ↦ ip ]\nabbrev f : IH (suc zero) → Bool\nf x = elim x [ ]\n",
        Antt::Admits,
    );
    assert!(no_case.red.is_empty() && no_case.undecided.contains_key(&Why::EmptyHigherFamily));
    // Inside an `elim` expression, an index equation at a variable from before it. antt wants `cons`
    // in the first; in the second `n` is not `zero` to it in the case of `d`, so `elim i [ ]` lacks
    // cases; in the third the goal IS refined, to `Fin zero → ℕ`, and `elim [ ]` is complete.
    for program in [
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n = elim [ nil ↦ n ]\n",
        "data D (n : ℕ) : ℕ → Type 0 where\n  d : Fin n → D n zero\nabbrev f : (n : ℕ) → D n n → ℕ\nf n x = elim x [ d i ↦ elim i [ ] ]\n",
        "abbrev f : {n : ℕ} → Vec ℕ n → Fin n → ℕ\nf = elim [ nil ↦ elim [ ] | cons x xs ↦ elim [ fz ↦ x | fs i ↦ x ] ]\n",
    ] {
        let (pretended, asked) = (pretend(program, Antt::Admits), really(program));
        let why = Why::VariableFromBeforeTheElim;
        assert!(
            pretended.red.is_empty() && pretended.undecided.contains_key(&why),
            "{program}"
        );
        assert!(
            asked.clauses.red.is_empty() && asked.elims.red.is_empty(),
            "antt on:\n{program}"
        );
    }
    // a nest of definitions that doubles at each level: the reading gives up, and soon
    let mut nest =
        "data Pr (A B : Type 0) : Type 0 where\n  pr : A → B → Pr A B\nabbrev D0 : Type 0\nD0 = Bool\n"
            .to_string();
    for k in 1..=40 {
        nest.push_str(&format!(
            "abbrev D{k} : Type 0\nD{k} = Pr D{} D{}\n",
            k - 1,
            k - 1
        ));
    }
    undecided(
        &format!("{nest}abbrev f : D40 → Bool → Bool\nf x true = true\nf x false = elim x [ ]\n"),
        "f",
        Why::TooManyUnfoldings,
    );
    // the same nest behind `T`: finding `f`'s arguments uses up the unfoldings, so `T` cannot be
    // unfolded a second time to introduce them
    undecided(
        &format!(
            "{nest}abbrev T : Type 0\nT = D40 → D40\nabbrev f : Bool → T\nf true x = x\nf false x = x\n"
        ),
        "f",
        Why::TooManyUnfoldings,
    );
    // constructors of an indexed family as indices
    undecided(
        "data On : (n : ℕ) → Fin n → Type 0 where\n  on : On (suc (suc zero)) fz\nabbrev f : Bool → On (suc (suc zero)) (fs fz) → ℕ\nf true x = zero\nf false x = elim x [ ]\n",
        "f",
        Why::IndexNotPlain,
    );
}

/// The positive control: every reject fixture pinned `-- expect: reject [MissingCases] f`. Of `f`'s
/// clauses and `elim` expressions the reading must find one with a case missing, or say why it
/// cannot decide; it must not find them all covered.
#[test]
fn the_fixtures_pinned_missing_cases_are_found_missing() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/reject");
    let mut files = Vec::new();
    crate::walk(&root, &mut files);
    let (mut found, mut undecided) = (Vec::new(), Vec::new());
    for path in files
        .iter()
        .filter(|p| p.extension().is_some_and(|e| e == "antt"))
    {
        let src = std::fs::read_to_string(path).unwrap();
        let pin = src
            .lines()
            .next()
            .and_then(|l| l.strip_prefix("-- expect: reject [MissingCases] "));
        let Some(name) = pin.map(|name| name.trim().to_string()) else {
            continue;
        };
        let mut reader = Reader::new();
        let (module, _) = reader.text("", src, &mut NoModules);
        let named = module.functions.iter().position(|f| f.spelled() == name);
        let at = named.unwrap_or_else(|| panic!("{}: no function {name}", path.display()));
        let (readings, _) = module.readings(&reader.prog).swap_remove(at);
        let all = readings
            .clauses
            .into_iter()
            .chain(readings.elims.into_iter().map(|(_, r)| r));
        let mut why_not = None;
        let missing = all.fold(false, |missing, reading| match reading.verdict {
            Verdict::Missing(_) => true,
            Verdict::Undecided(why) => {
                why_not = Some(why);
                missing
            }
            Verdict::Covered => missing,
        });
        match (missing, why_not) {
            (true, _) => found.push(name),
            (false, Some(why)) => undecided.push(format!("{name}: {}", why.words())),
            (false, None) => panic!("{}: the reading finds {name} covered", path.display()),
        }
    }
    eprintln!(
        "COVERAGE positive control: {} fixture(s) pinned MissingCases; found missing: {found:?}; undecided: {undecided:?}",
        found.len() + undecided.len()
    );
    // (the fixtures come and go: what is held is that most are found missing, and which are not decided)
    assert!(found.len() >= 9, "found missing: {found:?}");
    let not_decided: Vec<&str> = (undecided.iter())
        .map(|u| u.split(':').next().expect("a name"))
        .collect();
    assert_eq!(not_decided, ["c", "f"], "{undecided:?}");
}

/// A job that panics, antt's session or this reading, is named and fails the test; the other workers
/// do not wait for it for ever.
#[test]
fn a_job_that_panics_is_named_and_nothing_hangs() {
    let no_such_file = Path::new("/no/such/file.antt").to_path_buf();
    let queue = [(0, Job::File(no_such_file))].into_iter().collect();
    let counted = crate::work(&[Path::new("/no/such").to_path_buf()], queue, false);
    assert_eq!(counted[0].panicked, ["/no/such/file.antt"]);
}
