// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: the check of an `elim` expression that is not flat (docs/elaborator/s6-what-the-kernel-is-asked.md) reads each case's body again and closes it over its context. A nest
//! of such expressions, a chain of `let`s around one, and its cases' bodies must cost in proportion to their length. Most tests double a family's size and ask that the steps no more than treble.

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data P (A : Type 0) : Type 0 where
  mk : ℕ → A → P A
op : ℕ → ℕ → ℕ
op a b = a
";

/// The steps of `f`, admitted, in `PRELUDE` followed by `text`: the elaboration's and the kernel's.
fn steps_of_f(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let src = format!("{PRELUDE}{text}");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_file_with(&src, opts);
        let f = (checked.decls.iter())
            .find(|d| d.name == "f")
            .unwrap_or_else(|| panic!("no declaration f: {:?}", checked.decls));
        assert_eq!(
            f.status,
            antt_elab::session::Status::Admitted,
            "{f:?}\n{src}"
        );
        f.steps.elaboration + f.steps.kernel
    })
}

/// `family` at `n` and at `2 n`.
fn doubles(what: &str, n: usize, family: impl Fn(usize) -> String) {
    let (small, large) = (steps_of_f(family(n)), steps_of_f(family(2 * n)));
    assert!(
        large <= 3 * small,
        "{what}: {small} steps at {n}, {large} at {}: more than three times as many",
        2 * n
    );
}

#[test]
fn a_nest_of_expressions() {
    doubles("a nest of expressions", 40, |n| {
        let names: String = (0..n).map(|i| format!(" x{i}")).collect();
        let nest: String = (0..n)
            .map(|i| format!("elim x{i} [ mk a{i} (mk b{i} c{i}) ↦ "))
            .collect();
        let (ty, end) = ("P (P ℕ) → ".repeat(n), " ]".repeat(n));
        format!("f : {ty}ℕ\nf{names} = {nest}a0{end}\n")
    });
}

/// A catch-all has three copies here, so four levels more are 81 times the text. The bound fails if each level reads all that nests in it again.
#[test]
fn a_nest_of_catch_alls() {
    let [small, large] = [2, 6].map(|n| {
        let names: String = (0..n).map(|i| format!(" x{i}")).collect();
        let nest: String = (0..n)
            .map(|i| format!("elim x{i} [ mk k t0 ↦ k | _ ↦ op a ("))
            .collect();
        let (ty, end) = ("P T → ".repeat(n), ") ]".repeat(n));
        steps_of_f(format!(
            "data T : Type 0 where\n  t0 t1 t2 t3 : T\nf : ℕ → {ty}ℕ\nf a{names} = {nest}a{end}\n"
        ))
    });
    assert!(large <= 110 * small, "{small} steps at 2, {large} at 6");
}

#[test]
fn many_cases_with_long_bodies() {
    doubles("many cases", 40, |n| {
        let body = format!("{}a{}", "op a (".repeat(40), ")".repeat(40));
        let cons: String = (0..n).map(|i| format!("  c{i} : P ℕ → T\n")).collect();
        let cases: Vec<String> = (0..n).map(|i| format!("c{i} (mk a b) ↦ {body}")).collect();
        let cases = cases.join(" | ");
        format!("data T : Type 0 where\n{cons}f : T → ℕ\nf x = elim x [ {cases} ]\n")
    });
}

#[test]
fn a_chain_of_lets_around_an_expression() {
    doubles("a chain of lets", 10, |n| {
        let lets: String = (1..=n)
            .map(|i| format!("let a{i} : ℕ = op a{p} a{p} in ", p = i - 1))
            .collect();
        format!("f : ℕ → P (P ℕ) → ℕ\nf a0 x = {lets}elim x [ mk a (mk b c) ↦ op a{n} c ]\n")
    });
}

/// A face is a substitution in the context, so each costs the length of that: the square, and no more.
#[test]
fn faces_around_an_expression() {
    let [small, large] = [60, 120].map(|n| {
        let each = |of: &dyn Fn(usize) -> String| (0..n).map(of).collect::<String>();
        let (dims, end) = (each(&|i| format!(" i{i}")), " ]".repeat(n));
        let (assumed, under) = (
            each(&|i| format!("[ i{i} = 0 ] → ")),
            each(&|i| format!("[ i{i} = 0 ↦ ")),
        );
        steps_of_f(format!(
            "f : ℕ → ({dims} : 𝕀) → {assumed}ℕ\nf x{dims} = {under}elim x [ zero ↦ zero | suc zero ↦ zero | suc (suc m) ↦ m ]{end}\n"
        ))
    });
    assert!(large <= 4 * small, "{small} steps at 60, {large} at 120");
}
