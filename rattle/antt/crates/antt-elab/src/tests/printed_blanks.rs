// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A blank as antt prints it, `?0 k` and `?ℓ3`, is read as a blank, and `_` is read as a level and where a type is read: a goal
//! that shows a blank can be pasted back.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, Status, check_file_with};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)

same {ℓ} : (A : Type ℓ) → A → A
same A a = a

";

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    with_flag(src, false, f)
}

/// `allow_holes`: `antt check --allow-holes`.
fn with_flag<R: Send + 'static>(
    src: &str,
    allow_holes: bool,
    f: impl FnOnce(&Checked) -> R + Send + 'static,
) -> R {
    let src = format!("{PRELUDE}{src}");
    antt_terms::with_large_stack(move |stack| {
        f(&check_file_with(
            &src,
            CheckOptions {
                allow_holes,
                ..CheckOptions::on(stack)
            },
        ))
    })
}

/// The kinds of `name`'s refusals; none if it is admitted.
fn refused(c: &Checked, name: &str) -> Vec<EK> {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    d.errors.iter().map(|e| e.kind.clone()).collect()
}

/// `name` is admitted. (That it has no error would not say so: an unsolved declaration has none.)
#[track_caller]
fn admitted(c: &Checked, name: &str) {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let owed: Vec<_> = d.obligations.iter().map(|o| &o.origin.describe).collect();
    assert_eq!(
        d.status,
        Status::Admitted,
        "{name}: {} {owed:?}",
        said(c, name)
    );
}

fn said(c: &Checked, name: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    (d.errors.iter().map(|e| e.message.to_string()))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Bare, and applied to variables, a dimension among them: each is the blank, which the type of `v` decides.
#[test]
fn a_printed_blank_is_read_with_the_variables_that_it_is_applied_to() {
    let src = "\
bare : (k : ℕ) → Vec ℕ k → Vec ℕ k
bare k v = let h : Vec ℕ ?0 = v in h

applied : (k : ℕ) → Vec ℕ k → Vec ℕ k
applied k v = let h : Vec ℕ (?12 k v) = v in h

to-a-dimension : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
to-a-dimension k v i = let h : Vec ℕ (?0 k i) = v in h
";
    with(src, |c| {
        for name in ["bare", "applied", "to-a-dimension"] {
            admitted(c, name);
        }
    });
}

/// An argument that is more than a variable is typed, and kept in the term for the kernel to type; the whole is still the blank alone
/// (as the rule now stands). The texts have the shapes of the goals of `port/collections`:
/// a function's blank at `n` and at `suc n`; a motive's, as a type, with a second argument that holds another blank; a projection of a variable.
#[test]
fn applied_to_more_than_variables_it_is_the_blank_and_they_are_typed() {
    let src = "\
a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-term k v = let h : Vec ℕ (?0 (suc k)) = v in h

an-item : (k : ℕ) → Vec ℕ k → Vec ℕ k
an-item k v = let h : Vec ℕ (?0 zero) = v in h

at-two-places : {β : Type 0} → (r : β → β → Type 0) → (f : ℕ → β) → ((n : ℕ) → r (f n) (f (suc n))) → (n : ℕ) → r (f n) (f (suc n))
at-two-places {β} r f h = let hh : (n : ℕ) → r (?0 β r f h n) (?0 β r f h (suc n)) = h in hh

step : {n : ℕ} → Vec ℕ n → Vec ℕ n
step v = v

as-a-type : (M : (k : ℕ) → Vec ℕ k → Type 0) → (s : (k : ℕ) → (v : Vec ℕ k) → M k v → M (suc k) (step (cons k zero v))) → (k : ℕ) → (v : Vec ℕ k) → M k v → M (suc k) (step (cons k zero v))
as-a-type M s = let hh : (k : ℕ) → (v : Vec ℕ k) → ?29 M s k v → ?29 M s (suc k) (step {n = ?28 M s k v} (cons k zero v)) = s in hh

a-projection : (p : ℕ × ℕ) → (f : ℕ → ℕ) → Vec ℕ (f p.0) → Vec ℕ (f p.0)
a-projection p f v = let h : Vec ℕ (?14 p f v p.0) = v in h
";
    with(src, |c| {
        for name in [
            "a-term",
            "an-item",
            "at-two-places",
            "as-a-type",
            "a-projection",
        ] {
            admitted(c, name);
        }
    });
}

/// No text is dropped unchecked: an ill-typed argument is refused at its own place, with the refusal that such a term gets anywhere. So is one
/// that has parts and whose type cannot be synthesized. A literal inside an argument is typed with it, also beside a literal that is passed over.
#[test]
fn an_argument_of_a_printed_blank_that_has_to_be_typed_and_cannot_be_is_refused() {
    let src = "\
data Bool : Type 0 where
  true false : Bool

ill-typed : (k : ℕ) → Vec ℕ k → Vec ℕ k
ill-typed k v = let h : Vec ℕ (?0 (suc true)) = v in h

as-a-type : (A : Type 0) → A → A
as-a-type A a = let h : ?0 A a (suc true) = a in h

a-function : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-function k v = let h : Vec ℕ (?0 k (λ x. x)) = v in h

a-text-inside : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-text-inside k v = let h : Vec ℕ (?0 k (suc \"ab\")) = v in h

beside-a-literal : (k : ℕ) → Vec ℕ k → Vec ℕ k
beside-a-literal k v = let h : Vec ℕ (?0 0 (suc true)) = v in h

a-cofibration : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
a-cofibration k v i = let h : Vec ℕ (?0 k (i = 0)) = v in h

a-dimension-behind-a-let : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
a-dimension-behind-a-let k v i = let h : Vec ℕ (?0 k (let a : ℕ = zero in i)) = v in h
";
    with(src, |c| {
        assert_eq!(
            refused(c, "ill-typed"),
            [EK::ConstructorOfWrongType],
            "{}",
            said(c, "ill-typed")
        );
        assert_eq!(
            refused(c, "as-a-type"),
            [EK::ConstructorOfWrongType],
            "{}",
            said(c, "as-a-type")
        );
        assert_eq!(
            refused(c, "a-function"),
            [EK::CannotInfer],
            "{}",
            said(c, "a-function")
        );
        assert_eq!(
            refused(c, "a-text-inside"),
            [EK::TypeMismatch],
            "{}",
            said(c, "a-text-inside")
        );
        assert_eq!(
            refused(c, "beside-a-literal"),
            [EK::ConstructorOfWrongType],
            "{}",
            said(c, "beside-a-literal")
        );
        assert_eq!(
            refused(c, "a-cofibration"),
            [EK::ExpectedType],
            "{}",
            said(c, "a-cofibration")
        );
        assert_eq!(
            refused(c, "a-dimension-behind-a-let"),
            [EK::ExpectedType],
            "{}",
            said(c, "a-dimension-behind-a-let")
        );
    });
}

/// A numeral or an end of the interval among the arguments is passed over as a variable is. Its meaning would come from the type of the blank's
/// parameter, which the text does not show. One inside a larger argument is typed with it. The last two are goals as antt prints them.
#[test]
fn a_numeral_or_an_end_among_the_arguments_of_a_printed_blank_is_passed_over() {
    let src = "\
data Two : ℕ → ℕ → Type 0 where
  two : (m n : ℕ) → Two m n

a-numeral : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-numeral k v = let h : Vec ℕ (?0 k 7) = v in h

an-end : (k : ℕ) → Vec ℕ k → Vec ℕ k
an-end k v = let h : Vec ℕ (?0 k 0) = v in h

beside-a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
beside-a-term k v = let h : Vec ℕ (?0 1 (suc k) 0) = v in h

inside-a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
inside-a-term k v = let h : Vec ℕ (?0 k (suc 7)) = v in h

as-a-type : (A : Type 0) → A → A
as-a-type A a = let h : ?0 A a 1 = a in h

under-a-dimension : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
under-a-dimension k v i = let h : Vec ℕ (?2 k i 1) = v in h

at-the-root : (k : ℕ) → Two k zero
at-the-root k = let h : Two (?0 k 0) 0 = two k zero in h

bound-by-a-let : (k : ℕ) → Two k k
bound-by-a-let k = let h : (let b : ℕ = ?0 k 0 in Two b b) = two k k in h
";
    with(src, |c| {
        for name in [
            "a-numeral",
            "an-end",
            "beside-a-term",
            "inside-a-term",
            "as-a-type",
            "under-a-dimension",
            "at-the-root",
            "bound-by-a-let",
        ] {
            admitted(c, name);
        }
    });
}

/// The argument does not decide the blank, which is what the expected type makes of it, whatever it was printed at.
#[test]
fn an_argument_of_a_printed_blank_does_not_decide_the_blank() {
    let src = "\
f : (k : ℕ) → Vec ℕ (suc k) → Vec ℕ (suc k)
f k v = let h : Vec ℕ (?0 k zero) = v in h
";
    with(src, |c| admitted(c, "f"));
}

/// A hole inside such an argument is a hole of the declaration, and so is a probe inside it or for the whole of it: none is lost.
#[test]
fn a_hole_or_a_probe_in_an_argument_of_a_printed_blank_is_a_goal() {
    let src = "\
a-hole-inside : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-hole-inside k v = let h : Vec ℕ (?0 (suc ?x)) = v in h

a-probe-inside : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-probe-inside k v = let h : Vec ℕ (?0 (suc {! k !})) = v in h

a-probe : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-probe k v = let h : Vec ℕ (?0 k {! suc k !}) = v in h
";
    with_flag(src, true, |c| {
        for name in ["a-hole-inside", "a-probe-inside", "a-probe"] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            assert_eq!(d.goals.len(), 1, "{name}: {:?}", d.goals);
            assert!(d.errors.is_empty(), "{name}: {}", said(c, name));
        }
    });
}

/// It is read where a written `let` is: after the rules that go by the expected type alone. So under a hypothesis that can never hold the
/// arguments are passed over with the rest, and under one that can they are typed under it.
#[test]
fn at_a_partial_type_its_arguments_are_read_under_the_hypothesis() {
    let src = "\
data Bool : Type 0 where
  true false : Bool

never : [ 0 = 1 ] → ℕ
never = ?0 (suc true)

under-it : (A : 𝕀 → Type 0) → (g : A 0 → ℕ) → (i : 𝕀) → (x : A i) → [ i = 0 ] → ℕ
under-it A g i x = ?0 (g x)
";
    with(src, |c| {
        admitted(c, "never");
        // (well typed under `i = 0`; the blank itself is owed, as `_` would be there)
        assert_eq!(refused(c, "under-it"), [], "{}", said(c, "under-it"));
    });
}

/// A projection belongs to the blank's spine, as an argument does: the whole is the blank. What is applied behind it is typed like any other argument.
#[test]
fn a_projection_of_a_printed_blank_is_the_blank() {
    let src = "\
by_number : (k : ℕ) → Vec ℕ k → Vec ℕ k
by_number k v = let h : Vec ℕ (?0 k).0 = v in h

by_name : (k : ℕ) → Vec ℕ k → Vec ℕ k
by_name k v = let h : Vec ℕ (?0 k).fst = v in h

bare : Vec ℕ zero → Vec ℕ zero
bare v = let h : Vec ℕ (?0).fst.1 = v in h

applied : (k : ℕ) → Vec ℕ k → Vec ℕ k
applied k v = let h : Vec ℕ (((?0 (suc k)).hom.at k (suc k)).1 k) = v in h

as_a_type : (k : ℕ) → Vec ℕ k → Vec ℕ k
as_a_type k v = let h : (?0 k).carrier (suc k) = v in h

twice : (k : ℕ) → Vec ℕ k × Vec ℕ (suc k) → ℕ
twice k v = let h : Vec ℕ (?0 k).0 × Vec ℕ (?0 k).0 = v in k

under_a_binder : ((n : ℕ) → Vec ℕ n) → ℕ
under_a_binder f = let h : (n : ℕ) → Vec ℕ (?0 n).1 = f in zero

ill_typed_before : (k : ℕ) → Vec ℕ k → Vec ℕ k
ill_typed_before k v = let h : Vec ℕ (?0 (suc v)).0 = v in h

ill_typed_behind : (k : ℕ) → Vec ℕ k → Vec ℕ k
ill_typed_behind k v = let h : Vec ℕ ((?0 k).0 (suc v)) = v in h

undecided : ℕ → ℕ
undecided k = let h : ℕ = (?0 k).0 in k
";
    with(src, |c| {
        for name in [
            "by_number",
            "by_name",
            "bare",
            "applied",
            "as_a_type",
            "twice",
            "under_a_binder",
        ] {
            admitted(c, name);
        }
        for name in ["ill_typed_before", "ill_typed_behind"] {
            assert_eq!(refused(c, name), [EK::TypeMismatch], "{}", said(c, name));
        }
        let d = c.decls.iter().find(|d| d.name == "undecided");
        assert_eq!(d.map(|d| d.status), Some(Status::Unsolved));
    });
}

/// Nothing else is read so: a named argument, a hole for a whole argument or under a projection (nothing says its type), a blank where no type is expected.
/// A written `_` that is applied or projected is refused as it always was.
#[test]
fn what_else_a_printed_blank_stands_under_is_refused() {
    let src = "\
projected_hole : (k : ℕ) → Vec ℕ k → Vec ℕ k
projected_hole k v = let h : Vec ℕ (?x).fst = v in h

hole_named_like_a_level : (k : ℕ) → Vec ℕ k → Vec ℕ k
hole_named_like_a_level k v = let h : Vec ℕ (?ℓ3 k).0 = v in h

synthesized : (k : ℕ) → ℕ
synthesized k = let h = (?0 k).0 in k

written_and_projected : (k : ℕ) → Vec ℕ k → Vec ℕ k
written_and_projected k v = let h : Vec ℕ (_).0 = v in h

named : (k : ℕ) → Vec ℕ k → Vec ℕ k
named k v = let h : Vec ℕ (?0 {n = k}) = v in h

a-hole : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-hole k v = let h : Vec ℕ (?0 k ?x) = v in h

written : (k : ℕ) → Vec ℕ k → Vec ℕ k
written k v = let h : Vec ℕ (_ k) = v in h

written-at-a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
written-at-a-term k v = let h : Vec ℕ (_ (suc k)) = v in h
";
    for allow_holes in [false, true] {
        with_flag(src, allow_holes, |c| {
            for name in [
                "projected_hole",
                "hole_named_like_a_level",
                "synthesized",
                "written_and_projected",
                "named",
                "a-hole",
                "written",
                "written-at-a-term",
            ] {
                assert_eq!(
                    refused(c, name),
                    [EK::CannotInfer],
                    "{name}: {}",
                    said(c, name)
                );
            }
        });
    }
}

/// It is no hole: with the flag or without it, the declaration is admitted whole and shows no goal.
#[test]
fn it_is_no_hole() {
    let src = "\
f : (k : ℕ) → Vec ℕ k → Vec ℕ k
f k v = let h : Vec ℕ (?0 k) = v in h
";
    for allow_holes in [false, true] {
        with_flag(src, allow_holes, |c| {
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            assert_eq!((d.status, d.assumed), (Status::Admitted, false));
            assert!(d.goals.is_empty(), "{:?}", d.goals);
        });
    }
}

/// One number written twice is two blanks.
#[test]
fn the_number_says_nothing() {
    let src = "\
f : (j k : ℕ) → Vec ℕ j → Vec ℕ k → ℕ
f j k v w = let h : Vec ℕ (?0 j k) = v in let i : Vec ℕ (?0 j k) = w in zero
";
    with(src, |c| admitted(c, "f"));
}

/// What nothing decides is owed as a `_` is, in the same words, with the flag too: it is never admitted by its signature.
#[test]
fn one_that_nothing_decides_is_owed_as_an_underscore_is() {
    let src = "\
printed : ℕ
printed = ?0

applied : ℕ → ℕ
applied k = ?0 k

written : ℕ
written = _
";
    for allow_holes in [false, true] {
        with_flag(src, allow_holes, |c| {
            let told = |name: &str| {
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                let owed =
                    (d.obligations.iter()).map(|o| (o.origin.describe.clone(), o.note.clone()));
                (
                    d.status,
                    d.assumed,
                    d.goals.len(),
                    d.errors.len(),
                    owed.collect::<Vec<_>>(),
                )
            };
            assert_eq!(
                (told("written").0, told("written").4.len()),
                (Status::Unsolved, 1)
            );
            assert_eq!(told("printed"), told("written"));
            assert_eq!(told("applied"), told("written"));
        });
    }
}

/// Whoever wrote `?0` hears what it was read as, once for a declaration: where the declaration is admitted, where it is unsolved and where it is
/// refused. A `_` draws no such note.
#[test]
fn its_author_is_told_what_it_was_read_as() {
    let src = "\
admitted : (k : ℕ) → Vec ℕ k → Vec ℕ k
admitted k v = let h : Vec ℕ (?7 k) = v in let i : Vec ℕ ?8 = v in h

unsolved : ℕ
unsolved = ?0

refused : ℕ
refused = let x = ?0 in zero

written : (k : ℕ) → Vec ℕ k → Vec ℕ k
written k v = let h : Vec ℕ _ = v in h
";
    with(src, |c| {
        let of = |name: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            (
                d.status,
                d.notes
                    .iter()
                    .map(|(_, said)| said.clone())
                    .collect::<Vec<_>>(),
            )
        };
        let note = |word: &str| {
            vec![format!(
                "`{word}` is no hole: antt reads it as `_`, with its arguments and projections, as it reads what a goal prints. For a hole, write `?`, or `?name` with a name that is not all digits"
            )]
        };
        assert_eq!(of("admitted"), (Status::Admitted, note("?7")));
        assert_eq!(of("unsolved"), (Status::Unsolved, note("?0")));
        assert_eq!(of("refused"), (Status::Rejected, note("?0")));
        assert_eq!(of("written"), (Status::Admitted, Vec::new()));
    });
}

/// The names among its arguments are looked up.
#[test]
fn a_name_among_its_arguments_has_to_be_in_scope() {
    let src = "\
f : (k : ℕ) → Vec ℕ k → Vec ℕ k
f k v = let h : Vec ℕ (?0 k nope) = v in h
";
    with(src, |c| {
        assert!(
            said(c, "f").contains("`nope` is not in scope"),
            "{}",
            said(c, "f")
        );
    });
}

/// A wrong word beside a blank is still refused.
#[test]
fn what_stands_beside_it_is_checked() {
    let src = "\
f : (k : ℕ) → Vec ℕ k → Vec ℕ k
f k v = let h : Vec (Vec ℕ zero) (?0 k) = v in h
";
    with(src, |c| assert_eq!(refused(c, "f"), [EK::TypeMismatch]));
}

/// `?` and a name that is more than digits is a hole, as before. So is `?ℓ3` where a term is read: antt prints none there.
#[test]
fn a_named_hole_is_still_a_hole() {
    let src = "\
f : ℕ
f = ?h0

g : ℕ
g = ?0h

level-like : ℕ
level-like = ?ℓ3
";
    with(src, |c| {
        for name in ["f", "g", "level-like"] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            assert_eq!(d.goals.len(), 1, "{name}");
        }
    });
}

/// A level's blank, written `_` or as antt prints it, alone or inside a level.
#[test]
fn a_blank_is_read_as_a_level() {
    let src = "\
argument : (A : Type 0) → A → A
argument A a = same {_} A a

printed : (A : Type 0) → A → A
printed A a = same {?ℓ7} A a

universe : (A : Type 0) → A → A
universe A a = let T : Type _ = A in a

printed-universe : (A : Type 0) → A → A
printed-universe A a = let T : Type ?ℓ0 = A in a

successor : (A : Type 0) → A → A
successor A a = let U : Type (_ + 1) = Type 0 in a

under-max {ℓ} : (A : Type ℓ) → A → A
under-max A a = let T : Type (_ ⊔ 0) = A in a
";
    with(src, |c| {
        for name in [
            "argument",
            "printed",
            "universe",
            "printed-universe",
            "successor",
            "under-max",
        ] {
            admitted(c, name);
        }
    });
}

/// A level with a blank under `⊔` is one blank with a condition: `ℓ ⊔ _` stands for the levels that are at least `ℓ`.
/// So a goal's `Type (ℓ ⊔ ?ℓ3)` is pasted back and solved. Otherwise the blank would stay open, since `ℓ ⊔ ?x = ℓ ⊔ κ` has no one
/// solution, and the declaration would be "unsolved".
#[test]
fn a_blank_under_a_maximum_is_solved() {
    let src = "\
beside-a-parameter {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
beside-a-parameter A B a = let T : Type (ℓ ⊔ ?ℓ3) = (A → B) in a

the-parameter-alone {ℓ} : (A : Type ℓ) → A → A
the-parameter-alone A a = let T : Type (ℓ ⊔ _) = A in a

two-blanks {ℓ} : (A : Type ℓ) → A → A
two-blanks A a = let T : Type (_ ⊔ ?ℓ1) = A in a

under-a-successor {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
under-a-successor A B a = let U : Type ((ℓ ⊔ _) + 1) = Type (ℓ ⊔ κ) in a

as-a-sort-is-printed {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
as-a-sort-is-printed A B a = let U : Type ((ℓ + 1) ⊔ (?ℓ3 + 1)) = Type (ℓ ⊔ κ) in a

beside-a-number {ℓ} : (A : Type (ℓ ⊔ 3)) → A → A
beside-a-number A a = let T : Type (_ ⊔ 3) = A in a

an-argument {ℓ κ} : (A : Type ℓ) (B : Type κ) → (A → B) → A → B
an-argument A B f = same {ℓ ⊔ _} (A → B) f
";
    with(src, |c| {
        for name in [
            "beside-a-parameter",
            "the-parameter-alone",
            "two-blanks",
            "under-a-successor",
            "as-a-sort-is-printed",
            "beside-a-number",
            "an-argument",
        ] {
            admitted(c, name);
        }
    });
}

/// The condition is held to: `ℓ ⊔ _` is never a level that is not at least `ℓ`. The refusal says so, where the level is written.
#[test]
fn a_blank_under_a_maximum_stands_for_no_lower_level() {
    let src = "\
f {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
f A B a = let T : Type (ℓ ⊔ _) = B in a

under-a-successor {ℓ κ} : (A : Type (κ + 1)) → A → A
under-a-successor A a = let T : Type ((ℓ ⊔ _) + 1) = A in a
";
    with(src, |c| {
        for (name, least, needed) in [("f", "ℓ", "κ"), ("under-a-successor", "ℓ + 1", "κ + 1")]
        {
            assert_eq!(refused(c, name), [EK::TypeMismatch], "{}", said(c, name));
            let words = format!(
                "the level that is written here is at least `{least}`, whatever stands for its blank, and the level that is needed here is `{needed}`, which is not"
            );
            assert!(said(c, name).contains(&words), "{}", said(c, name));
        }
    });
}

/// A blank stands for a level that can be written. Where each blank has an offset, the one blank has the least of them: `0 ⊔ (_ + 1)` is read as
/// `_ + 1` is, and `(ℓ ⊔ _) + 1` is the successor of a level. So neither is `ℓ ⊔ 1` or `κ ⊔ (ℓ + 1)`, though both are large enough: no level's
/// successor is one of those.
#[test]
fn a_blank_with_an_offset_stands_for_a_successor() {
    let src = "\
plain {ℓ} : (A : Type (ℓ ⊔ 1)) → A → A
plain A x = let T : Type (_ + 1) = A in x

beside-zero {ℓ} : (A : Type (ℓ ⊔ 1)) → A → A
beside-zero A x = let T : Type (0 ⊔ (_ + 1)) = A in x

under-a-successor {ℓ κ} : (A : Type (κ ⊔ (ℓ + 1))) → A → A
under-a-successor A x = let T : Type ((ℓ ⊔ _) + 1) = A in x
";
    with(src, |c| {
        for name in ["plain", "beside-zero", "under-a-successor"] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            assert_eq!(d.status, Status::Rejected, "{name}: {}", said(c, name));
        }
    });
}

/// Beside a parameter whose offset is below the blank's, the levels that the written one stands for are no such set, and it is read blank by blank,
/// as it was. It is solved where the solver can drop the parameter, and where only one level will do: `ℓ ⊔ (?x + 1) = ℓ ⊔ (κ + 1)` has the one
/// solution `κ`, since `?x + 1` cannot hold `ℓ` (the shape that seven goals of a math library print). Beside a number
/// that is high enough several will do, `κ` and `κ ⊔ 1` here, and it stays open. Where none will do it is refused.
#[test]
fn a_blank_with_an_offset_above_a_parameters_is_read_by_itself() {
    let src = "\
the-parameter-drops {ℓ} : (A : Type ℓ) → A → A
the-parameter-drops A a = let U : Type (ℓ ⊔ (_ + 1)) = Type ℓ in a

one-level-will-do {ℓ κ} : (A : Type (ℓ ⊔ (κ + 1))) → A → A
one-level-will-do A a = let T : Type (ℓ ⊔ (_ + 1)) = A in a

as-a-goal-prints-it {ℓ κ} : (A : Type (κ ⊔ (ℓ + 1))) → A → A
as-a-goal-prints-it A a = let T : Type (κ ⊔ (?ℓ31 + 1)) = A in a

several-will-do {ℓ κ} : (A : Type (ℓ ⊔ (κ + 1) ⊔ 2)) → A → A
several-will-do A a = let T : Type (ℓ ⊔ (_ + 1) ⊔ 2) = A in a

none-will-do {ℓ κ} : (A : Type (ℓ ⊔ (κ + 1))) → A → A
none-will-do A a = let T : Type (ℓ ⊔ (_ + 2)) = A in a
";
    with(src, |c| {
        for name in [
            "the-parameter-drops",
            "one-level-will-do",
            "as-a-goal-prints-it",
        ] {
            admitted(c, name);
        }
        let d = (c.decls.iter())
            .find(|d| d.name == "several-will-do")
            .expect("several-will-do");
        assert_eq!(d.status, Status::Unsolved, "{}", said(c, "several-will-do"));
        assert_eq!(
            refused(c, "none-will-do"),
            [EK::TypeMismatch],
            "{}",
            said(c, "none-will-do")
        );
    });
}

/// Two calls that differ in the order of two arguments come to the same equations on `x` in two orders, and no level solves both: `x` is `m`,
/// and `x` is a successor. Both are refused.
#[test]
fn equations_that_no_level_solves_are_refused_in_either_order() {
    let src = "\
h1 {κ x} : (A : Type (κ ⊔ (x + 1))) → (B : Type x) → ℕ
h1 A B = zero

h2 {κ x} : (B : Type x) → (A : Type (κ ⊔ (x + 1))) → ℕ
h2 B A = zero

the-join-first {κ m} : (A : Type (κ ⊔ (m + 1))) → ℕ
the-join-first A = h1 {κ, _} A (Type _)

the-join-last {κ m} : (A : Type (κ ⊔ (m + 1))) → ℕ
the-join-last A = h2 {κ, _} (Type _) A
";
    with(src, |c| {
        for name in ["the-join-first", "the-join-last"] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            assert_eq!(d.status, Status::Rejected, "{name}: {}", said(c, name));
        }
    });
}

/// One that nothing decides is owed once, however many blanks were written.
#[test]
fn a_blank_under_a_maximum_that_nothing_decides_is_owed_once() {
    let src = "\
f {ℓ} : (A : Type ℓ) → A → A
f A a = let g : Type (ℓ ⊔ _ ⊔ _) → A = λ X. a in a
";
    with(src, |c| {
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        assert_eq!(d.status, Status::Unsolved, "{}", said(c, "f"));
        let blank = "a level that is written as a blank";
        let owed = (d.obligations.iter()).filter(|o| o.origin.describe == blank);
        assert_eq!(owed.count(), 1, "{:?}", d.obligations);
    });
}

/// To read such a level posts no constraint, so a check that reads one and is refused for want of a type may still wait for that type (spec §4.5 "A
/// check waits for its type"). Here the `elim` has no motive until the later argument `big` decides `{B}`. The second text is the control, with the level written.
#[test]
fn a_check_that_reads_a_blank_under_a_maximum_may_still_wait() {
    let src = "\
data Big : Type 2 where
  big : Big

abbrev ap'' : {A B : Type 2} (f : A → B) → B → ℕ
ap'' f b = zero

abbrev t : ℕ
t = ap'' (λ (r : Big). elim (same {1 ⊔ _} Big r) [ big ↦ big ]) big

abbrev written : ℕ
written = ap'' (λ (r : Big). elim (same {2} Big r) [ big ↦ big ]) big

abbrev k {u} : ℕ → Big
k n = big

abbrev left-open : ℕ
left-open = ap'' (λ (r : Big). elim (k {1 ⊔ _} zero) [ big ↦ big ]) big
";
    with(src, |c| {
        admitted(c, "written");
        admitted(c, "t");
        // A check that is dropped takes its conditions with it. Nothing decides this level. The first try's blank is set to 0 when the try is dropped,
        // and 0 is not at least 1: were its condition still looked at, the declaration would be refused. The second try's blank is owed.
        let d = c
            .decls
            .iter()
            .find(|d| d.name == "left-open")
            .expect("left-open");
        assert_eq!(d.status, Status::Unsolved, "{}", said(c, "left-open"));
    });
}

/// One that nothing decides is owed, and told as a level that is written as a blank.
#[test]
fn a_levels_blank_that_nothing_decides_is_told() {
    let src = "\
f : ℕ
f = let U : Type (_ + 1) = Type _ in zero
";
    with(src, |c| {
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        assert_eq!(d.status, Status::Unsolved);
        let owed: Vec<_> = (d.obligations.iter())
            .map(|o| (o.origin.describe.as_str(), o.note.as_deref()))
            .collect();
        let blank = "a level that is written as a blank";
        assert!(
            owed.contains(&(blank, Some("nothing decides it: write the level"))),
            "{owed:?}"
        );
    });
}

/// In a signature a level's blank that nothing decides is owed like any other: the declaration is not admitted.
#[test]
fn a_signatures_blank_level_is_not_generalized() {
    let src = "\
f : (A : Type _) → A → A
f A a = a
";
    with(src, |c| {
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        assert_eq!(d.status, Status::Unsolved);
    });
}

/// A blank in a record's sort is the join of its fields' levels.
#[test]
fn a_records_level_is_found_from_its_fields() {
    let src = "\
record R {κ} (A : Type κ) : Type _ where
  a : A
  b : Type 0

record E : Type ?ℓ0 where

record F {κ} (A : Type κ) : Type (2 ⊔ _) where
  a : A

floor {κ} : Type κ → Type (2 ⊔ κ)
floor A = F A

joined {κ} : Type κ → Type (1 ⊔ κ)
joined A = R A

least : Type 0
least = E
";
    with(src, |c| {
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// The body of an `abbrev` that does not name itself and has no `unfolding` line decides the levels that its signature leaves open. No other body does.
#[test]
fn an_abbrevs_body_decides_an_open_level() {
    let src = "\
record Box {α β} (A : Type α) : Type (α ⊔ (β + 1)) where
  a : A
  b : Type β

abbrev family {κ} : Type κ → Type _
family M = M → Type 1

abbrev boxed : Box {_, _} ℕ
boxed = record { a = zero; b = Type 1 }

mod _ {ℓ} (A : Type ℓ) where
  abbrev inside : A → Type _
  inside x = A × Type 0

uses {κ} : (Type κ → Type (2 ⊔ κ)) × Box {0, 2} ℕ × Type 1
uses = (family, boxed, inside ℕ zero)

shut : Type _
shut = ℕ

abbrev recursive : ℕ → Type _
recursive zero = ℕ
recursive (suc n) = recursive n

Shut : Type 1
Shut = Type 0

in_it : Shut
unfolding Shut
in_it = ℕ

abbrev by_a_line : Type _
unfolding Shut
by_a_line = in_it

abbrev by_a_form : Type _
by_a_form = unfold Shut in in_it

abbrev a_term : Vec ℕ _
a_term = nil

mod _ (A : Type _) where
  abbrev of_the_header : Type _
  of_the_header = ℕ × A

record One {π} : Type π where

abbrev by_a_later_clause : ℕ → Type _
by_a_later_clause zero = One
by_a_later_clause (suc n) = ℕ

abbrev omitted : One
omitted = let it : One {3} = record {} in it

abbrev open_beside_a_hole : Type _
open_beside_a_hole = ?

abbrev decided_beside_a_hole : Type _
decided_beside_a_hole = let p : Type 0 = ? in p

abbrev beside_a_tactic : Type _
beside_a_tactic = let n : ℕ = ? in let m : ℕ = assumption in Vec ℕ m
";
    with(src, |c| {
        let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect(name);
        for name in [
            "family",
            "boxed",
            "inside",
            "uses",
            "omitted",
            "by_a_form",
            "by_a_later_clause",
        ] {
            assert_eq!(of(name).status, Status::Admitted, "{:?}", of(name).errors);
        }
        for name in ["shut", "recursive", "by_a_line", "a_term", "of_the_header"] {
            assert_eq!(of(name).status, Status::Unsolved, "{name}");
        }
        use crate::report::Signature;
        assert_eq!(of("decided_beside_a_hole").signature, Signature::Admitted);
        for name in ["open_beside_a_hole", "beside_a_tactic"] {
            assert_eq!(of(name).signature, Signature::HasHoles);
            let says = |(_, note): &(_, String)| note.contains("leaves a level to the body");
            assert!(of(name).notes.iter().any(says), "{name}");
        }
    });
}

/// Two calls of one family at levels that are not known to agree tell their universes first, so an open level costs no unfolding.
#[test]
fn a_level_is_read_off_two_calls_of_one_family() {
    for (sealed, sort) in [(false, "Type κ"), (true, "Type κ"), (false, "Sort {κ}")] {
        let word = if sealed { "" } else { "abbrev " };
        let opens = |k: u32| match sealed {
            true => format!("unfolding L{k}\n"),
            false => String::new(),
        };
        let layer = |k: u32| {
            format!(
                "{word}L{k} {{κ}} : ℕ → {sort}\n{}L{k} n = L{1} {{κ}} n × L{1} {{κ}} n\n\n",
                opens(k - 1),
                k - 1
            )
        };
        let src = format!(
            "record One {{π}} : Type π where\n\nabbrev Sort {{π}} : Type (π + 1)\nSort = Type π\n\n\
             {word}L0 {{κ}} : ℕ → {sort}\nL0 n = One\n\n{}\
             take {{κ}} : L20 {{κ}} zero → ℕ\ntake y = zero\n\n\
             omitted : L20 {{1}} zero → ℕ\n{1}omitted x = take x\n\n\
             written : L20 {{1}} zero → ℕ\n{1}written x = take {{1}} x\n",
            (1..=20).map(layer).collect::<String>(),
            opens(20)
        );
        with(&src, move |c| {
            let steps = |name: &str| {
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
                d.steps.elaboration
            };
            assert!(
                steps("omitted") < steps("written") + 1_000,
                "{sealed} {sort}"
            );
        });
    }
}

/// The levels at the end of a call's type meet those of the expected type before the arguments are checked, so no comparison is made for their sake.
#[test]
fn a_calls_levels_are_read_before_its_arguments() {
    let layer = |k: u32| {
        format!(
            "abbrev L{k} : ℕ → Type 0\nL{k} n = L{0} n × L{0} (suc n)\n\n",
            k - 1
        )
    };
    let src = format!(
        "record One {{π}} : Type π where\n\nabbrev L0 : ℕ → Type 0\nL0 n = One\n\n{}{}",
        (1..=8).map(layer).collect::<String>(),
        "\
record Box {π} (A : Type 0) : Type (π + 1) where
  holds : A → Type π

abbrev text {π} : {A : Type 0} → L8 zero → L8 zero → Box {π} A
text x y = record { holds = λ a. One }

mod _ (k : ℕ) (x : L8 k) where
  abbrev written : L8 k → Box {1} ℕ
  written = text {1} {A = ℕ} x

  abbrev omitted : L8 k → Box {1} ℕ
  omitted = text {A = ℕ} x

  abbrev blank : L8 k → Box {_} ℕ
  blank = text {1} {A = ℕ} x
"
    );
    with(&src, |c| {
        let steps = |name: &str| {
            admitted(c, name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            d.steps.elaboration
        };
        for name in ["omitted", "blank"] {
            assert!(steps(name) < steps("written") + 60, "{name}");
        }
    });
}

/// An inner call leaves the outer call's level alone, so it can still wait for `p`. A call in the wrong universe is refused whole.
#[test]
fn levels_read_ahead_cost_no_wait_and_no_words() {
    let src = "\
record One {π} : Type π where

record Box {π} (A : Type π) : Type π where

outer {π} : {T : Type 0} → ((ℕ → T) → Box (One {π})) → T → ℕ
outer g x = zero

inner : {A : Type 0} → (A → ℕ) → Box (One {0})
inner g = record {}

waits : ℕ × ℕ → ℕ
waits p = outer (λ h. inner (λ y. (h y).0)) p

at {π} : {A : Type 0} → One {π} → (A → ℕ) → Box (One {π})
at u g = record {}

waits_too : One {0} → ℕ × ℕ → ℕ
waits_too u p = outer (λ h. at u (λ y. (h y).0)) p

box {π} : (A : Type π) → Box A
box A = record {}

wrong {π} : (A : Type π) → Box ℕ
wrong A = box A
";
    with(src, |c| {
        admitted(c, "waits");
        admitted(c, "waits_too");
        let said = said(c, "wrong");
        assert!(said.contains("expected type `Box ℕ`"), "{said}");
    });
}

/// The `elim` waits for the level of `both`. Read at once, its `assumption` would meet `b` before its type is known.
#[test]
fn an_elim_in_a_call_still_waits_for_its_level() {
    let src = "\
record One {π} : Type π where

record At {π} (n : ℕ) : Type π where

both {π} : {A B : Type 0} → (A → B → One {π} × ℕ) → A → B → One {π} → (n : ℕ) → At {π} n
both f a b o n = record {}

k : ℕ → One {1} × ℕ
k n = (record {}, n)

of_one : One {0} → One {1} × ℕ
of_one x = (record {}, zero)

late : One {1} → ℕ → At {1} zero
late o r = both (λ a b. elim r [ zero ↦ k a | suc n ↦ of_one assumption ]) zero (same (One {0}) record {}) o zero
";
    with(src, |c| admitted(c, "late"));
}

/// If the two universes decide nothing yet, nothing is left waiting: a tactic's entry with a blank is read as before.
#[test]
fn universes_that_decide_nothing_leave_nothing_waiting() {
    let src = "\
record One {π} : Type π where

abbrev F {a b} : ℕ → Type (a ⊔ b)
F n = One {a} × One {b}

e {a b} : F {a, b} zero → (n : ℕ) → Path ℕ n n
e x n = λ _. n

g : F {0, 1} zero → (n : ℕ) → Path ℕ n n
g x n = search (e x _)
";
    with(src, |c| {
        let g = c.decls.last().expect("g");
        assert_eq!(g.status, Status::Admitted, "{:?}", g.errors);
    });
}

/// The signature of `W` decides the level that the block's header leaves open, and a use of `W` decides it for its neighbors. One that has decided a level otherwise is refused, and is told whose the other is.
#[test]
fn a_use_of_a_sibling_decides_a_level_of_the_header() {
    let src = "\
record Fml {l} : Type (l + 1) where
  p : Type l

mod _ {l} (T : Fml → ℕ) (F : ℕ → Type 0) where
  abbrev W : (q : Fml {l}) → F (T q) → Type 0
  W q x = ℕ

  other : (q : Fml {l}) (x : (n : ℕ) → F n) → W q (x _) → ℕ
  other q x n = n

  record Other (q : Fml {l}) (x : (n : ℕ) → F n) : Type 0 where
    it : W q (x _)

  data Another (q : Fml {l}) (x : (n : ℕ) → F n) : Type 0 where
    it : W q (x _) → Another q x

mod _ {l} (T : Fml → Fml → ℕ) (F : ℕ → Type 0) where
  abbrev V : (q : Fml {l}) → F (T q q) → Type 0
  V q x = ℕ

  lower : (p : Fml {0}) → ((y : _) → F (T p y)) → (q : Fml {l}) → V q _ → ℕ
  lower p y q n = n
";
    with(src, |c| {
        for name in ["other", "Other", "Another"] {
            admitted(c, name);
        }
        let said = said(c, "lower");
        assert!(said.contains("level argument {l} of `Fml`"), "{said}");
    });
}

/// A tactic that waits for an open level, or takes it for a fixed one, says whose it is.
#[test]
fn a_tactic_names_the_open_level_of_a_hypothesis() {
    let src = "\
big {l} : ℕ
big = zero

is {l} : Path ℕ (big {l}) zero
unfolding big
is = λ _. zero

found {l} : Path ℕ (big {l}) zero
found = let e = is in search

rewritten {l} : Path ℕ (suc (big {l})) (suc zero)
rewritten = let e = is in simp (e)
";
    with(src, |c| {
        let [.., found, rewritten] = &c.decls[..] else {
            unreachable!("four")
        };
        assert!(
            found.errors[0]
                .words()
                .contains("the level argument {l} of `is`"),
            "{found:?}"
        );
        let named = "lacks the level argument {l} of `is`";
        assert!(
            rewritten.notes.iter().any(|it| it.1.contains(named)),
            "{rewritten:?}"
        );
    });
}

/// A blank in a data type's sort is the join of the levels of its indices, its fields and what its recursive fields take.
#[test]
fn a_data_types_level_is_found_from_what_it_holds() {
    let src = "\
data W {a b} (A : Type a) (F : A → Type b) : Type _ where
  sup : (x : A) → (F x → W A F) → W A F

data Indexed : Type 1 → Type _ where

mutual
  data X : Type (1 ⊔ _) where
    x : Y → X
  data Y : Type (1 ⊔ _) where
    loop : (y : Y) (i : 𝕀) → Y [ i = 0 ↦ y ]

record One {π} : Type π where

data Late : Type _ where
  point : One → Late
  path again : (x : Late) → Path {3} Late x x

uses {a b} : ((A : Type a) → (A → Type b) → Type (a ⊔ b)) × Type 2 × Type 1 × Type 3
uses = (W, Indexed (Type 0), X, Late)
";
    with(src, |c| {
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// The level argument of a path constructor's type has to be written, or left out.
#[test]
fn a_path_constructors_level_is_not_left_blank() {
    let src = "\
data D : Type 0 where
  d : D
  loop : Path {_} D d d
";
    with(src, |c| {
        assert_eq!(refused(c, "D"), [EK::CannotInfer]);
        let said = said(c, "D");
        assert!(said.contains("a level cannot be left blank here"), "{said}");
    });
}

/// A blank type that nothing decides owes the type, and its universe level with it. Neither is told to write level arguments, which a blank has not.
#[test]
fn a_blank_type_that_nothing_decides_is_told() {
    let src = "\
f : ℕ
f = let g : _ → ℕ = λ x. zero in zero
";
    with(src, |c| {
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        assert_eq!(d.status, Status::Unsolved);
        let owed: Vec<_> = (d.obligations.iter())
            .map(|o| (o.origin.describe.as_str(), o.note.as_deref()))
            .collect();
        let level = (
            "the universe level of this blank, which stands as a type",
            Some("it is decided by the type that fills the blank: write that type"),
        );
        assert!(owed.contains(&level), "{owed:?}");
        assert_eq!(owed.len(), 2, "{owed:?}");
    });
}

/// `_`, or a printed blank, where a type is read: an annotation, a codomain, a binder's type.
#[test]
fn a_blank_is_read_where_a_type_is_read() {
    let src = "\
whole : (A : Type 0) → A → A
whole A a = let h : _ = a in h

codomain : (A : Type 0) → A → A
codomain A a = let f : A → _ = λ x. x in f a

printed : (A : Type 0) → A → A
printed A a = let f : A → ?3 A a = λ x. x in f a

binder : (A : Type 0) → A → A
binder A a = let f : A → A = λ (x : _). x in f a
";
    with(src, |c| {
        for name in ["whole", "codomain", "printed", "binder"] {
            admitted(c, name);
        }
    });
}

/// What a goal with a blank shows is read back at its hole, with the term put back.
#[test]
fn what_a_goal_with_a_blank_shows_is_read_back() {
    let pick = "\
pick : {A : Type 0} (n : ℕ) → Vec A n → ℕ
pick n v = n

";
    let shown = format!(
        "{pick}\
f : {{A : Type 0}} (k : ℕ) → Vec A k → ℕ
f {{A = A}} k v = pick ?a ?b
"
    );
    let goal = with(&shown, |c| {
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        d.goals[1].goal.as_ref().expect("a type").glued.clone()
    });
    assert_eq!(goal, "Vec (?2 A k v) (?0 A k v)");
    let pasted = format!(
        "{pick}\
f : {{A : Type 0}} (k : ℕ) → Vec A k → ℕ
f {{A = A}} k v = pick k (let h : {goal} = v in h)
"
    );
    with(&pasted, |c| admitted(c, "f"));
}
