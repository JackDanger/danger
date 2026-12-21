// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: `simp` on a weakest precondition that goes through a LIST of statements. A state is a
//! list of cells, and each statement names the state before it six times where it writes the next. So the state after n statements is a small
//! graph in memory and a tree of 6ⁿ nodes when it is written out.
//!
//! Each time an equation has fitted at a place, `simp` reads back what stood there, to ask whether the rewrite would leave it as it is
//! written, and keeps it to tell equations that go on for ever. It read it back as a tree: 412,805 steps at seven statements, 2,409,063 at
//! eight, in the end sixfold for each one more; at nine the call met its own count of steps, so that a right proof
//! was refused. Now it is read back as a graph.
//!
//! **What an equation is applied to**. Where the equation takes an argument, `h : (x : ℕ) → g x ≡ x` at `g (rd 2 u).0`, the
//! argument was read back as a tree three times over: for the kernel to infer its type, which the matcher holds against the variable's; into the
//! instance, so that the kernel checked the tree in the round's line and again in the proof; and the line's end, the next goal, was a tree of values.
//! An equation that permutes its variables is applied only where that makes the term smaller, and the order counted a graph as a tree. Both grew
//! four- to sixfold a statement, the first in the kernel's steps too, and were refused at seven and at eight statements.
//!
//! **What stands beneath a binder**. Where the side that is looked for holds a λ, `h : (w : ℕ → ℕ) → g (λ y. w y) ≡ w 0`, the matcher's second
//! reading finds what stands for `w` beneath the binder. It read that back as a tree, made a λ of the tree, and the kernel checked the λ as a tree: fivefold a
//! statement, and refused at six.
//!
//! The numbers are the native ones on purpose. With unary numbers the same text never showed the fault: there what stands at a place is read
//! back in two steps, `f n`, and is no folded call over the state. The text is the one by which the fault was found, with its own `≡`, `refl` and `List`. It is
//! built here and is no fixture: other tests normalize every definition of a fixture.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const PRELUDE: &str = r#"from Prim.Native.Nat use ℕ, zero, suc, ◌+◌

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

abbrev Cell : Type 0
Cell = ℕ × ℕ

abbrev St : Type 0
St = List Cell

abbrev hd : St → Cell
hd [] = (0, 0)
hd (x ∷ xs) = x

abbrev tl : St → St
tl [] = []
tl (x ∷ xs) = xs

abbrev rd : ℕ → St → Cell
rd zero u = hd u
rd (suc n) u = rd n (tl u)

abbrev wr : ℕ → Cell → St → St
wr zero c u = c ∷ tl u
wr (suc n) c u = hd u ∷ wr n c (tl u)

abbrev setV : ℕ → Cell → Cell
setV v c = (v, c.1)

data Stmt : Type 0 where
  op : ℕ → ℕ → Stmt

abbrev End : ℕ → St → Type 0
End n u = rd 1 u ≡ (n, 0)

"#;

/// A family of texts. A statement asks one equation of the state and makes two writes: its line names the state six times.
struct Family {
    /// the type of `g`, a function that the weakest precondition takes and the equation is about, if there is one
    g: Option<&'static str>,
    /// what a statement asks of the state `u`
    asks: &'static str,
    /// the hypotheses of `t` after `f`, `n`, `m` (and `g`), and their names
    given: (&'static str, &'static str),
    /// the list that `simp` is given
    list: &'static str,
    /// what the last cell that is read holds in the end
    end: &'static str,
}

/// The text by which the fault was found: the equation takes no argument.
const PLAIN: Family = Family {
    g: None,
    asks: "(rd 2 u).0 ≡ (rd 2 u).0",
    given: ("(h : f n ≡ n)", "h"),
    list: "h",
    end: "n",
};

/// The elaboration and kernel steps of `t`, a proof by `simp` over a body of `n` statements, which must be admitted.
fn steps_of(family: &Family, n: usize) -> (u64, u64) {
    let body: Vec<String> = (0..n)
        .map(|i| format!("op {} {}", i % 5, 3 + i % 8))
        .collect();
    let proof = (0..n).fold("refl".to_string(), |rest, _| format!("(refl , {rest})"));
    let Family {
        asks,
        given: (given, names),
        list,
        end,
        ..
    } = family;
    let (takes, g, binds) = match family.g {
        Some(ty) => (format!("({ty}) → "), "g ", format!("(g : {ty}) ")),
        None => Default::default(),
    };
    let src = format!(
        "{PRELUDE}abbrev wpS : {takes}List Stmt → (St → Type 0) → St → Type 0\n\
         wpS {g}[] Ψ u = Ψ u\n\
         wpS {g}(op k d ∷ ss) Ψ u = ({asks}) × wpS {g}ss Ψ (wr 2 (setV ((rd 2 u).0 + (rd 1 u).0) (rd 2 u)) (wr d (setV ((rd 2 u).0 + k) (rd d u)) u))\n\n\
         abbrev body : List Stmt\nbody = {} ∷ []\n\n\
         t : (f : ℕ → ℕ) (n m : ℕ) {binds}{given} → wpS {g}body (End ({end})) ((0, 0) ∷ (f n, 0) ∷ (m, 0) ∷ [])\n\
         t f n m {g}{names} = simp {list} {proof}\n",
        body.join(" ∷ ")
    );
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let checked = check_file_with(
            &src,
            CheckOptions {
                natives,
                ..CheckOptions::on(stack)
            },
        );
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        assert_eq!(
            d.status,
            Status::Admitted,
            "{n} statements: `t` is a right proof. `simp` probably writes something out as a tree again: what stood at a place, \
             what an equation is applied to, or what stands beneath a binder. {:?}",
            d.errors.first().map(|e| e.message.finding())
        );
        (d.steps.elaboration, d.steps.kernel)
    })
}

#[test]
fn what_stood_at_a_place_is_not_written_out_as_a_tree() {
    // measured when set: 23,553 + 8,673; 29,419 + 10,124; 98,593 + 23,411
    let at = |n| steps_of(&PLAIN, n);
    let (eight, nine, sixteen) = (at(8), at(9), at(16));
    println!("8, 9, 16 statements: {eight:?} {nine:?} {sixteen:?}");
    for (n, (steps, _), bound, when_set) in [
        (8, eight, 30_000, 23_553),
        (9, nine, 37_000, 29_419),
        (16, sixteen, 124_000, 98_593),
    ] {
        assert!(
            steps <= bound,
            "{n} statements took {steps} elaboration steps (bound {bound}; {when_set} when set)"
        );
    }
    // The shape, whatever the figures come to: one statement more cost sixfold. (1.25 when set.)
    assert!(
        nine.0 * 2 < eight.0 * 3,
        "one statement more takes {} steps for {}: more than half as much again",
        nine.0,
        eight.0
    );
}

/// The equation takes an argument, and what stands for it is a call over the state.
const ARGUMENT: Family = Family {
    g: Some("ℕ → ℕ"),
    asks: "g (rd 2 u).0 ≡ g (rd 2 u).0",
    given: ("(h : (x : ℕ) → g x ≡ x)", "h"),
    list: "h",
    end: "f n",
};

/// Its variable stands twice in the side that is looked for: the second place is held against the first.
const TWICE: Family = Family {
    g: Some("ℕ → ℕ → ℕ"),
    asks: "g (rd 2 u).0 (rd 2 u).0 ≡ g (rd 2 u).0 (rd 2 u).0",
    given: ("(h : (x : ℕ) → g x x ≡ x)", "h"),
    ..ARGUMENT
};

/// It has a side condition, which a fact of the list proves at the same argument.
const CONDITION: Family = Family {
    given: (
        "(P : ℕ → Type 0) (p : (x : ℕ) → P x) (h : (x : ℕ) → P x → g x ≡ x)",
        "P p h",
    ),
    list: "(h, p)",
    ..ARGUMENT
};

/// The argument is the state itself.
const STATE: Family = Family {
    g: Some("St → ℕ"),
    asks: "g u ≡ g u",
    given: ("(h : (s : St) → g s ≡ 0)", "h"),
    ..ARGUMENT
};

/// The argument is an introduction, a pair, whose parts are calls over the state.
const PAIR: Family = Family {
    g: Some("Cell → ℕ"),
    asks: "g ((rd 2 u).0 , (rd 1 u).0) ≡ g ((rd 2 u).0 , (rd 1 u).0)",
    given: ("(h : (c : Cell) → g c ≡ c.0)", "h"),
    ..ARGUMENT
};

/// The argument is a constructor's application.
const CONS: Family = Family {
    asks: "g (rd 2 u ∷ u) ≡ g (rd 2 u ∷ u)",
    ..STATE
};

/// The equation permutes its variables, so it is applied only where that makes the term smaller in the order on terms.
const PERMUTATION: Family = Family {
    given: ("(cm : (x y : ℕ) → x + y ≡ y + x)", "cm"),
    list: "cm",
    end: "f n",
    ..PLAIN
};

#[test]
fn what_an_equation_is_applied_to_is_not_written_out_as_a_tree() {
    // Otherwise each of these takes 4 to 11 million elaboration steps at six statements, and 2.7 to 7.5 million of the kernel's,
    // sixfold for each statement more. From seven or eight on the call meets its own count of steps, so that a right proof is refused.
    for (name, family, bounds, when_set) in [
        ("an argument", ARGUMENT, (118_000, 56_000), (90_611, 43_048)),
        (
            "a variable that stands twice",
            TWICE,
            (119_000, 57_000),
            (91_145, 43_366),
        ),
        (
            "a side condition",
            CONDITION,
            (178_000, 87_000),
            (136_964, 66_325),
        ),
        ("the state", STATE, (86_000, 37_000), (66_193, 28_329)),
        ("a pair", PAIR, (122_000, 58_000), (93_954, 44_327)),
        (
            "a constructor's application",
            CONS,
            (89_000, 38_000),
            (68_198, 29_042),
        ),
    ] {
        let (eight, nine) = (steps_of(&family, 8), steps_of(&family, 9));
        println!("{name}: 8 and 9 statements: {eight:?} {nine:?}");
        assert!(
            eight.0 <= bounds.0 && eight.1 <= bounds.1,
            "{name}: 8 statements took {eight:?} steps, elaboration and kernel (bounds {bounds:?}; {when_set:?} when set)"
        );
        // The shape, whatever the figures come to. (Under 1.24 when set.)
        assert!(
            nine.0 * 2 < eight.0 * 3 && nine.1 * 2 < eight.1 * 3,
            "{name}: one statement more takes {nine:?} steps for {eight:?}: more than half as much again"
        );
    }
}

/// The side that is looked for holds a λ, and the equation's variable stands applied to the λ's variable. What stands for it is found beneath the binder, by the
/// matcher's second reading, which makes a λ of what stands there.
const APPLIED_UNDER_A_LAMBDA: Family = Family {
    g: Some("(ℕ → ℕ) → ℕ"),
    asks: "g (λ y. (rd 2 u).0 + y + (rd 1 u).0) ≡ g (λ y. (rd 2 u).0 + y + (rd 1 u).0)",
    given: ("(h : (w : ℕ → ℕ) → g (λ y. w y) ≡ w 0)", "h"),
    ..ARGUMENT
};

/// So too, and the λ's body is more than the variable's application, so that the λ is no η-expansion.
const APPLIED_IN_A_PAIR_UNDER_A_LAMBDA: Family = Family {
    g: Some("(ℕ → Cell) → ℕ"),
    asks: "g (λ y. ((rd 2 u).0 + y , y)) ≡ g (λ y. ((rd 2 u).0 + y , y))",
    given: ("(h : (w : ℕ → ℕ) → g (λ y. (w y , y)) ≡ w 0)", "h"),
    ..ARGUMENT
};

/// The variable stands alone beneath the binder.
const ALONE_UNDER_A_LAMBDA: Family = Family {
    g: Some("(ℕ → ℕ) → ℕ"),
    asks: "g (λ y. (rd 2 u).0) ≡ g (λ y. (rd 2 u).0)",
    given: ("(h : (x : ℕ) → g (λ y. x) ≡ x)", "h"),
    ..ARGUMENT
};

#[test]
fn what_stands_beneath_a_binder_is_not_written_out_as_a_tree() {
    // The second reading read what stands beneath a binder back as a tree: to see which variables it mentions, for the kernel to infer its type, and
    // to make a λ of it, whose value then shared nothing; and the kernel checked that λ as a tree against the argument's type.
    for (name, family, bounds, when_set) in [
        (
            "applied to the λ's variable",
            APPLIED_UNDER_A_LAMBDA,
            (267_000, 55_000),
            (205_253, 41_721),
        ),
        (
            "applied, in a pair",
            APPLIED_IN_A_PAIR_UNDER_A_LAMBDA,
            (246_000, 53_000),
            (189_099, 40_679),
        ),
        (
            "alone",
            ALONE_UNDER_A_LAMBDA,
            (161_000, 51_000),
            (123_506, 39_088),
        ),
    ] {
        let (eight, nine) = (steps_of(&family, 8), steps_of(&family, 9));
        println!("{name}: 8 and 9 statements: {eight:?} {nine:?}");
        assert!(
            eight.0 <= bounds.0 && eight.1 <= bounds.1,
            "{name}: 8 statements took {eight:?} steps, elaboration and kernel (bounds {bounds:?}; {when_set:?} when set)"
        );
        // The shape, whatever the figures come to.
        assert!(
            nine.0 * 2 < eight.0 * 3 && nine.1 * 2 < eight.1 * 3,
            "{name}: one statement more takes {nine:?} steps for {eight:?}: more than half as much again"
        );
    }
}

/// What a statement asks holds a stuck `out_s` over the state: `g 1 u` is of a subtype, and stands where a number is wanted.
const STUCK_OUT_S: Family = Family {
    g: Some("(j : 𝕀) → St → ℕ [ j = 0 ↦ 0 ]"),
    asks: "g 1 u ≡ g 1 u",
    given: ("(h : f n ≡ n)", "h"),
    list: "h",
    end: "n",
};

#[test]
fn a_stuck_cubical_head_is_not_read_back_and_evaluated_again() {
    // Otherwise the walk reads such a head back as a tree at each place, whether or not it uses the term, and evaluates the tree
    // for the head's value: 479,004 elaboration steps at five statements. This goal grows sixfold a statement when it is proved by hand too
    // (177,429 at five), so there is no guard on the shape.
    let five = steps_of(&STUCK_OUT_S, 5);
    println!("5 statements: {five:?}");
    // measured when set: 313,490 + 372,760
    assert!(
        five.0 <= 407_000,
        "5 statements took {} elaboration steps (bound 407,000; 313,490 when set)",
        five.0
    );
}

#[test]
fn the_order_on_terms_goes_through_a_graph_once() {
    // Otherwise: 840,162 elaboration steps at six statements, and refused at eight.
    let (eight, nine) = (steps_of(&PERMUTATION, 8), steps_of(&PERMUTATION, 9));
    println!("8 and 9 statements: {eight:?} {nine:?}");
    // measured when set: 364,234 + 97,127; 530,033 + 134,072
    assert!(
        eight.0 <= 474_000,
        "8 statements took {} elaboration steps (bound 474,000; 364,234 when set)",
        eight.0
    );
    // The shape: one statement more cost four- to sixfold. (1.46 when set.)
    assert!(
        nine.0 < eight.0 * 2,
        "one statement more takes {} steps for {}: twice as much or more",
        nine.0,
        eight.0
    );
}

/// A term that is rewritten under each of many binders is looked up among what was found at its own depth.
#[test]
fn one_term_under_many_binders_takes_steps_by_their_number() {
    let arrows = |each: &str| vec![each; 8000].join(" → ");
    let src = format!(
        "{PRELUDE}t : (P : ℕ → Type 0) (g : ℕ → ℕ) (x : ℕ) (e : g x ≡ x)\n  → ({})\n  → {}\nt P g x e h = simp e h\n",
        arrows("P x"),
        arrows("P (g x)")
    );
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let options = CheckOptions {
            natives,
            ..CheckOptions::on(stack)
        };
        let checked = check_file_with(&src, options);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        assert_eq!(d.status, Status::Admitted);
    });
}
