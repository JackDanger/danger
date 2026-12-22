// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions that the elaborator calls when it is already deep in a term. It checks the stack
//! budget (`probe_stack`) at each level, so it may have used all but `StackBudget::MARGIN` when it
//! calls something else: the clause compiler for an `elim`, `arg_term` for a recursive call's
//! arguments, the taking apart of a tuple pattern, a copy, a drop. Each of those must be a loop or
//! check the budget itself.
//!
//! Each text ends in a declaration `f` whose body is `inner` under `n` levels:
//! a nest of `elim`s, or `n` binders of one λ. `inner` holds something `m` deep or long, or
//! names something whose type is.
//!
//! A test program of its own: these checks use much memory, and a unit test
//! (`long_operator_chains_are_linear`) bounds the growth of its whole process's peak memory.

use antt_elab::session::{CheckOptions, Status, check_file_with};
use antt_terms::StackBudget;

/// The checking thread's stack, sized for the dev profile (`opt-level` 1). The passes before
/// elaboration must follow n + m levels on it where the elaborator follows n: `survives` fails, and
/// says so, if they do not.
const STACK: usize = 64 << 20;

const NAT: &str = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\n";
const PATH: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";

/// `inner` under `n` levels on each of which the elaborator needs more stack than the passes before it.
fn beneath(n: usize, inner: &str) -> String {
    format!(
        "{}{inner}{}",
        "elim zero [ zero ↦ zero | suc _ ↦ ".repeat(n),
        " ]".repeat(n)
    )
}
/// `suc (suc (… n … inner))`
fn wrap(n: usize, inner: &str) -> String {
    format!("{}{inner}{}", "suc (".repeat(n), ")".repeat(n))
}
/// `(comp sep (comp sep … m … last))`
fn right(m: usize, comp: &str, sep: &str, last: &str) -> String {
    let open = format!("({comp} {sep} ");
    format!("{}{last}{}", open.repeat(m), ")".repeat(m))
}
/// `(((first sep comp) sep comp) … m …)`
fn left(m: usize, first: &str, sep: &str, comp: &str) -> String {
    let close = format!(" {sep} {comp})");
    format!("{}{first}{}", "(".repeat(m), close.repeat(m))
}
/// `Big`, a type 2^20 deep made by twenty definitions, each applying the one before it twice.
fn tower(step: &str) -> String {
    let mut s = format!("abbrev Big0 : Type 0 → Type 0\nBig0 X = {step}\n");
    for k in 1..=20 {
        let j = k - 1;
        s += &format!("abbrev Big{k} : Type 0 → Type 0\nBig{k} X = Big{j} (Big{j} X)\n");
    }
    s + "abbrev Big : Type 0\nBig = Big20 N\n\n"
}

/// A source text whose last declaration is `f`, made from `n`, the depth of the descent, and `m`,
/// the size of the deep thing.
type Text = fn(n: usize, m: usize) -> String;

fn a_case_of_pairs(n: usize, m: usize) -> String {
    let cases = format!("elim x [ mk {} ↦ zero ]", right(m, "_", ",", "k"));
    let data = "data B : Type 0 where\n  mk : Big → B\n\n";
    let (big, body) = (tower("N × X"), beneath(n, &cases));
    format!("{NAT}{big}{data}abbrev f : B → N\nf x = {body}\n")
}
fn a_case_that_is_not_flat(n: usize, m: usize) -> String {
    let (pat, big) = (right(m, "_", ",", "_"), right(m, "A", "×", "A"));
    let cases = format!("elim x [ mk2 zero {pat} ↦ zero | mk2 (suc k) y ↦ zero ]");
    let data = "data B (A : Type 0) : Type 0 where\n  mk2 : N → Big A → B A\n\n";
    let body = beneath(n, &cases);
    format!(
        "{NAT}abbrev Big : Type 0 → Type 0\nBig A = {big}\n\n{data}abbrev f : {{A : Type 0}} → B A → N\nf x = {body}\n"
    )
}
fn a_case_after_one_that_cannot_be_stated(n: usize, m: usize) -> String {
    let pat = right(m, "_", ",", "_");
    let cases = format!("elim x [ c0 y ↦ zero | mk2 zero {pat} ↦ zero | mk2 (suc k) z ↦ zero ]");
    let data = "data B : Type 0 where\n  mk2 : N → Big → B\n  c0 : B\n\n";
    let (big, body) = (tower("N × X"), beneath(n, &cases));
    format!("{NAT}{big}{data}abbrev f : B → N\nf x = {body}\n")
}
fn a_case_with_an_argument_too_many(n: usize, m: usize) -> String {
    let body = beneath(
        n,
        &format!("elim x [ mk2 a b {} ↦ zero ]", right(m, "_", ",", "_")),
    );
    format!("{NAT}data B : Type 0 where\n  mk2 : N → N → B\n\nabbrev f : B → N\nf x = {body}\n")
}
fn a_case_whose_body_discharges(n: usize, m: usize) -> String {
    let cases = format!("elim x [ mk {} ↦ elim y [ ] ]", right(m, "_", ",", "k"));
    let data = "data E : Type 0 where\n\ndata B : Type 0 where\n  mk : Big → B\n\n";
    let (big, body) = (tower("N × X"), beneath(n, &cases));
    format!("{NAT}{big}{data}abbrev f : B → E → N\nf x y = {body}\n")
}
fn a_case_of_constructors(n: usize, m: usize) -> String {
    let body = beneath(
        n,
        &format!(
            "elim x [ c0 y ↦ zero | mk2 zero ({}) ↦ zero ]",
            wrap(m, "k")
        ),
    );
    format!(
        "{NAT}data B : Type 0 where\n  mk2 : N → N → B\n  c0 : B\n\nabbrev f : B → N\nf x = {body}\n"
    )
}
/// `n` binders of one λ in place of `n` `suc`s; the λ's type, `Fun big A`, has to be computed. If
/// `m` > 2, the body has a blank of a pair type that a projection splits in two, and the split goes
/// through the blank's context: the `n` binders again.
fn a_blank_beneath_many_binders(n: usize, m: usize) -> String {
    let mut s = format!(
        "{NAT}abbrev add : N → N → N\nadd zero k = k\nadd (suc j) k = suc (add j k)\n\nabbrev p0 : N\np0 = suc zero\n"
    );
    for k in 1..24 {
        let j = k - 1;
        s += &format!("abbrev p{k} : N\np{k} = add p{j} p{j}\n");
    }
    let big = (0..24)
        .filter(|k| (n >> k) & 1 == 1)
        .fold("zero".to_string(), |sum, k| format!("add p{k} ({sum})"));
    let xs: Vec<String> = (0..n).map(|i| format!("x{i}")).collect();
    let body = if m > 2 {
        "let p : A × A = _ in let q : P p.0 = h in a"
    } else {
        "a"
    };
    format!(
        "{s}\nabbrev big : N\nbig = {big}\n\nabbrev Fun : N → Type 0 → Type 0\nFun zero A = A\nFun (suc k) A = A → Fun k A\n
abbrev f : {{A : Type 0}} (P : A → Type 0) (a : A) (h : P a) → Fun big A\nf {{A = A}} P a h = λ {}. {body}\n",
        xs.join(" ")
    )
}
fn a_recursive_calls_argument(n: usize, m: usize) -> String {
    let body = beneath(n, &format!("f x ({})", wrap(m, "y")));
    format!("{NAT}abbrev f : N → N → N\nf zero y = y\nf (suc x) y = {body}\n")
}
fn a_tuple_pattern_in_first_components(n: usize, m: usize) -> String {
    let (pat, big) = (left(m, "a", ",", "_"), left(m, "N", "×", "N"));
    let body = beneath(n, &format!("let {pat} = x in zero"));
    format!("{NAT}abbrev Big : Type 0\nBig = {big}\n\nabbrev f : Big → N\nf x = {body}\n")
}
fn a_tuple_pattern_in_last_components(n: usize, m: usize) -> String {
    let body = beneath(n, &format!("let {} = x in zero", right(m, "_", ",", "k")));
    format!("{NAT}{}abbrev f : Big → N\nf x = {body}\n", tower("N × X"))
}
fn a_level(n: usize, m: usize) -> String {
    let body = beneath(
        n,
        &format!("let T = Type {} in zero", right(m, "0", "⊔", "0")),
    );
    format!("{NAT}abbrev f : N → N\nf x = {body}\n")
}
fn a_cofibration(n: usize, m: usize) -> String {
    let cof = right(m, "i = 0", "∧", "i = 0");
    let body = beneath(n, &format!("hcom 0 1 zero [ {cof} ↦ j. zero ]"));
    format!("{NAT}abbrev f : (i : 𝕀) → N [ ]\nf = λ i. {body}\n")
}
fn a_flat_list_of_dimensions(n: usize, m: usize) -> String {
    let dims = vec!["_"; 8 * m].join(" ");
    let body = beneath(n, &format!("let T : Type 0 = ({dims} : 𝕀) → N [ ] in zero"));
    format!("{NAT}abbrev f : N → N\nf x = {body}\n")
}
fn a_blank_at_units_in_first_components(n: usize, m: usize) -> String {
    let big = left(m, "U", "×", "U");
    let body = beneath(
        n,
        "let y : K _ = elim x [ zero ↦ zero | suc k ↦ zero ] in zero",
    );
    format!(
        "{NAT}record U : Type 0 where\n\nabbrev Big : Type 0\nBig = {big}\n\nabbrev K : Big → Type 0\nK b = N\n
abbrev f : N → N\nf x = {body}\n"
    )
}
fn a_rewrite_beside_records_in_first_fields(n: usize, m: usize) -> String {
    let (big, body) = (
        left(m, "N", "×", "N"),
        beneath(n, "let r : Q u b = rw e t in zero"),
    );
    format!(
        "{NAT}{PATH}abbrev Big : Type 0\nBig = {big}\n
abbrev f : (Q : N → Big → Type 0) (b : Big) (u v : N) (e : u ≡ v) (t : Q v b) → N\nf Q b u v e t = {body}\n"
    )
}
fn a_rewrite_of_types_beside_records_in_last_fields(n: usize, m: usize) -> String {
    let (big, body) = (
        right(m, "A", "×", "A"),
        beneath(n, "let r : Q X b = rw e t in zero"),
    );
    format!(
        "{NAT}{PATH}abbrev Big : Type 0 → Type 0\nBig A = {big}\n
abbrev f : {{A : Type 0}} (Q : Type 0 → Big A → Type 0) (b : Big A) (X Y : Type 0) (e : X ≡ Y) (t : Q Y b) → N
f Q b X Y e t = {body}\n"
    )
}
fn a_composition_at_functions_in_domains(n: usize, m: usize) -> String {
    let (t, body) = (
        left(m, "N", "→", "N"),
        beneath(n, "let h : T = hcom 0 1 g [ ] in zero"),
    );
    format!("{NAT}abbrev T : Type 0\nT = {t}\n\nabbrev f : T → N\nf g = {body}\n")
}

/// `f`'s status (`None`: a pass before elaboration, the lexer, the layout, the parser or the scope
/// checker, stopped the file), and whether it was refused at the stack limit, on a thread with
/// `stack` bytes.
fn check(text: String, steps: u64, stack: usize) -> (Option<Status>, bool) {
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(move || {
            let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                .with_max_steps(steps)
                .with_max_bytes(1 << 28);
            let opts = CheckOptions::under(limits.with_stack(StackBudget::at_thread_entry(stack)));
            let checked = check_file_with(&text, opts);
            let deep =
                |said: &str| said.contains("deep recursion") || said.contains("deep nesting");
            if let Some(stopped) = checked.stopped {
                return (None, deep(&stopped.message.finding()));
            }
            let f = checked.decls.last().expect("f");
            (
                Some(f.status),
                f.errors.iter().any(|e| deep(&e.message.finding())),
            )
        })
        .unwrap()
        .join()
        .expect("no stray panic")
}

/// Finds the least `n` at which `text(n, 2)` is refused for its depth, then checks `text(n, m)` at
/// 1, 2, 4, … 1,024 levels short of it, where the deep thing is met with little stack left. Those
/// checks assert nothing: an overflow aborts the test program. `m` is lowered, to half at the
/// least, until the passes before elaboration accept the file. `small`: `f`'s status at n = m = 2.
fn survives(text: Text, m: usize, small: Status, steps: u64, stack: usize) {
    let check = |n, m| check(text(n, m), steps, stack);
    assert_eq!(check(2, 2).0, Some(small), "f's status at n = 2, m = 2");
    let (mut followed, mut refused) = (2, 1 << 16);
    assert!(
        check(refused, 2).1,
        "65,536 levels should be refused for their depth on this stack"
    );
    while refused - followed > 1 {
        let n = (followed + refused) / 2;
        *(if check(n, 2).1 {
            &mut refused
        } else {
            &mut followed
        }) = n;
    }
    assert!(
        check(refused, 2).0.is_some(),
        "at {refused} levels a pass before elaboration stops the file"
    );
    let (mut m, least) = (m, m / 2);
    while matches!(check(refused - 1, m).0, None | Some(Status::Skipped)) {
        m -= m / 4;
        assert!(
            m >= least,
            "m fell below half: this text is refused before the elaborator reaches f, so it tests nothing"
        );
    }
    for back in (0..11).map(|k| 1 << k) {
        check(refused.saturating_sub(back), m);
    }
}

/// One test for each of seventeen functions that such a text reaches with only the margin left,
/// named after the function. Two (`equations_collect_pat`, `motive_eta_fields`) would still pass in
/// the dev profile if that function alone lost its stack check: an earlier function with a larger
/// frame goes over the same data and refuses first.
macro_rules! beneath_the_descent {
    ($($walk:ident: $text:ident, $m:literal, $small:ident, $steps:expr, $stack:expr;)*) => {
        $(#[test]
        fn $walk() {
            survives($text, $m, Status::$small, $steps, $stack);
        })*
    };
}

/// Enough for the descent. Where the stack holds out, a pattern costs the square of its depth.
const DEFAULT: u64 = 3_000_000;

beneath_the_descent! {
    equations_irrefutable: a_case_of_pairs, 30_000, Admitted, DEFAULT, STACK;
    equations_collect_pat: a_case_that_is_not_flat, 30_000, Admitted, DEFAULT, STACK;
    problem_constrain: a_case_after_one_that_cannot_be_stated, 30_000, Rejected, DEFAULT, STACK;
    problem_inner_span: a_case_with_an_argument_too_many, 30_000, Rejected, DEFAULT, STACK;
    problem_binders_of: a_case_whose_body_discharges, 30_000, Admitted, DEFAULT, STACK;
    split_hazard_in: a_case_of_constructors, 30_000, Rejected, DEFAULT, STACK;
    lower_arg_term: a_recursive_calls_argument, 30_000, Admitted, DEFAULT, STACK;
    elab_destructure: a_tuple_pattern_in_first_components, 10_000, Admitted, DEFAULT, STACK;
    the_copy_of_a_tuple_pattern: a_tuple_pattern_in_last_components, 30_000, Admitted, DEFAULT, STACK;
    the_copy_of_a_level: a_level, 30_000, Admitted, DEFAULT, STACK;
    the_copy_of_a_cofibration: a_cofibration, 30_000, Admitted, DEFAULT, STACK;
    the_drop_of_lin: a_flat_list_of_dimensions, 30_000, Admitted, DEFAULT, STACK;
    unify_hereditarily_unit: a_blank_at_units_in_first_components, 10_000, Admitted, DEFAULT, STACK;
    // (its time is quadratic in the number of binders: a smaller stack, so that fewer are followed)
    unify_under_telescope: a_blank_beneath_many_binders, 2_000, Admitted, 1_000_000_000, STACK / 4;
    motive_eta_trivial: a_rewrite_beside_records_in_first_fields, 10_000, Admitted, DEFAULT, STACK;
    motive_eta_fields: a_rewrite_of_types_beside_records_in_last_fields, 10_000, Admitted, DEFAULT, STACK;
    elab_pretype_by_shape: a_composition_at_functions_in_domains, 3_000, Admitted, DEFAULT, STACK;
}
