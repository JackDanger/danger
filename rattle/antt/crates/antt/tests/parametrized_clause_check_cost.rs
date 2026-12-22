// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: the check that every written clause holds (docs/elaborator/s6-what-the-kernel-is-asked.md) does not compare all the cases of the function
//! once for each recursive call, which is the square of the number of clauses. Each text stands for the accepted fixture of clauses that its test names.

const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n";
const TM: &str =
    "data Tm (A : Type 0) : Type 0 where\n  leaf : A → Tm A\n  op@ : Tm A → Tm A → Tm A\n";

/// The steps of `members`, elaboration and kernel together, where each line of `text` that has `@` is written `n` times.
fn steps_of(text: &str, n: usize, members: &'static [&'static str]) -> u64 {
    let times = |line: &str| if line.contains('@') { n } else { 1 };
    let lines = text
        .lines()
        .flat_map(|line| (0..times(line)).map(move |k| line.replace('@', &k.to_string()) + "\n"));
    let src = format!("{NAT}{}", lines.collect::<String>());
    antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&src, stack);
        assert!(checked.accepted(), "{:?}", checked.decls);
        let these = checked.decls.iter().filter(|d| members.contains(&&*d.name));
        these.map(|d| d.steps.elaboration + d.steps.kernel).sum()
    })
}

/// Twice the clauses take at most two and a half times the steps.
fn grows_with_its_clauses(text: &str, members: &'static [&'static str]) {
    let [small, large] = [48, 96].map(|n| steps_of(text, n, members));
    assert!(
        small > 0 && 2 * large <= 5 * small,
        "{small} steps at 48 clauses and {large} at 96:\n{text}"
    );
}

/// ParametrizedFunctionSharesItsEliminator
#[test]
fn a_parametrized_functions_clauses_are_checked_without_comparing_every_case_for_each_call() {
    let text = format!(
        "{TM}abbrev size : (A : Type 0) → Tm A → ℕ\nsize A (leaf a) = zero\nsize A (op@ l r) = suc (plus (size A l) (size A r))\n"
    );
    grows_with_its_clauses(&text, &["size"]);
}

/// PolymorphicFunctionSharesItsEliminatorAtInferredArguments
#[test]
fn nor_with_arguments_left_to_inference() {
    let text = format!(
        "{TM}abbrev size : {{A B : Type 0}} → (A → B) → (ℕ → B → B → B) → ℕ → Tm A → B\nsize f g d (leaf a) = f a\n\
         size f g d (op@ s t) = g (suc d) (size f g d s) (size f g d t)\n"
    );
    grows_with_its_clauses(&text, &["size"]);
}

/// InferredIndexSolvedByARecursiveCall
#[test]
fn nor_with_a_call_in_the_solution_of_a_blank() {
    let text = format!(
        "{TM}data Tok (n : ℕ) : Type 0 where\n  tok : Tok n\nabbrev wrapP : {{n : ℕ}} → Tok n → ℕ\nwrapP t = zero\nabbrev mkT : (n : ℕ) → Tok n\nmkT n = tok\n\
         abbrev size : (A : Type 0) → Tm A → ℕ\nsize A (leaf a) = zero\nsize A (op@ s t) = plus (wrapP (mkT (size A s))) (size A t)\n"
    );
    grows_with_its_clauses(&text, &["size"]);
}

/// LeadingArgumentInferredUnderADimension
#[test]
fn nor_with_a_leading_argument_inferred_under_a_dimension() {
    let text = format!(
        "{TM}abbrev size : {{A : Type 0}} → Tm A → 𝕀 → ℕ\nsize (leaf a) i = zero\nsize (op@ s t) i = plus (size s i) (size t i)\n"
    );
    grows_with_its_clauses(&text, &["size"]);
}

/// MutualBlockSharesItsCases: the members name one definition for each motive and case.
#[test]
fn a_call_of_a_sibling_meets_the_blocks_cases_by_name() {
    let text = "mutual\n  data T : Type 0 where\n    tl : T\n    t@ : F → T → T\n  data F : Type 0 where\n    fl : F\n    f@ : T → F → F\n\
        abbrev mutual\n  size : T → ℕ\n  size tl = zero\n  size (t@ a b) = suc (plus (sizeF a) (size b))\n  \
        sizeF : F → ℕ\n  sizeF fl = zero\n  sizeF (f@ a b) = suc (plus (size a) (sizeF b))\n";
    grows_with_its_clauses(text, &["size", "sizeF"]);
}

/// FlatElimOnAWideMutualSignature: a flat `elim` on one sort of a `mutual` signature is the eliminator, placed directly (matches §12, 1), as on a type of one sort.
#[test]
fn a_flat_elim_on_a_sort_of_a_mutual_signature_is_placed_directly() {
    let size = "abbrev size : A → ℕ\nsize x =\n    elim x [\n      | a@ ↦ zero\n      | c@ y ↦ zero\n    ]\n";
    let two = format!(
        "mutual\n  data A : Type 0 where\n    a@ : A\n    c@ : B → A\n  data B : Type 0 where\n    b@ : B\n    d@ : A → B\n{size}"
    );
    let one = format!("data A : Type 0 where\n  a@ : A\n  c@ : A → A\n{size}");
    grows_with_its_clauses(&two, &["size"]);
    let [two, one] = [two, one].map(|text| steps_of(&text, 40, &["size"]));
    assert!(
        two <= 4 * one,
        "{two} steps on one sort of two, {one} on a sort that is alone"
    );
}

/// A function of `n` clauses (twice as many if `recursive`) whose signature has `n` arguments with types of size `n`: its steps, elaboration and kernel.
fn steps_over_a_long_signature(n: usize, recursive: bool, in_a_module: bool) -> [u64; 2] {
    let each = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let (types, steps) = (each(&|i| format!("A{i} ")), each(&|i| format!("s{i} ")));
    let mut src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata M : Type 0 where\n{}\
         data F ({types}: Type 0) : Type 0 where\n  c : F {types}\n\
         abbrev same {{ℓ}} : {{A : Type ℓ}} → A → A\nsame a = a\n",
        each(&|i| format!("  m{i} : M\n"))
    );
    let (indent, result) = match in_a_module {
        true => ("  ", "B"),
        false => ("", "ℕ"),
    };
    if in_a_module {
        src += "mod _ (B : Type 0) where\n";
    }
    let binders = each(&|i| format!("(s{i} : F {types}→ {result}) → "));
    src += &format!("{indent}f : ({types}: Type 0) → {binders}ℕ → M → {result}\n");
    let head = format!("{indent}f {types}{steps}");
    let first = if recursive { "zero" } else { "k" };
    src += &each(&|i| format!("{head}{first} m{i} = same (s{i} c)\n"));
    if recursive {
        src += &each(&|i| format!("{head}(suc k) m{i} = same (f {types}{steps}k m{i})\n"));
    }
    antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&src, stack);
        let f = (checked.decls.iter().find(|d| d.name == "f")).expect("a declaration f");
        assert_eq!(f.status, antt_elab::session::Status::Admitted, "{f:?}");
        [f.steps.elaboration, f.steps.kernel]
    })
}

/// The text grows with the square of `n`. If each clause paid for the signature, the steps would grow with the cube.
#[test]
fn a_clause_does_not_pay_for_the_types_of_the_leading_arguments() {
    for (recursive, in_a_module) in [(false, false), (false, true), (true, false), (true, true)] {
        let [small, large] =
            [16, 32].map(|n| steps_over_a_long_signature(n, recursive, in_a_module));
        for (whose, small, large) in [
            ("elaboration", small[0], large[0]),
            ("kernel", small[1], large[1]),
        ] {
            assert!(
                large <= 5 * small,
                "{whose}: {small} steps at 16 and {large} at 32, more than five times as many (recursive: {recursive}, in a module: {in_a_module})"
            );
        }
    }
}
