// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An open metavariable that a goal shows at two places or more, or that an `elim` eliminates, is bound once by a typed `let` (spec §7.2, "A blank is bound
//! once"; `MetaCxt::blanks_bound_once`).
//!
//! Each case pins what the goal shows, and that antt reads it back: the print is written at the hole's own place, as the type of a `let` around the term
//! that stood there, in a text without a hole, and the declaration is admitted. In some of those texts the blank beside the hole is written out,
//! where the term alone does not decide it: what is held is the print.

use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Two : ℕ → ℕ → Type 0 where
  two : (m n : ℕ) → Two m n

data F : ℕ → Type 0 where
  mkF : (n : ℕ) → F n

data Same : (n : ℕ) → F n → F n → Type 0 where
  same : (n : ℕ) → (x : F n) → Same n x x

plus : ℕ → ℕ → ℕ
plus m n = m

";

fn check(text: &str, allow_holes: bool) -> Checked {
    check_under_the_bound(text, allow_holes, None)
}

/// [`check`], with the rule's bound set to `most`, if that is given, by a test's hook.
fn check_under_the_bound(text: &str, allow_holes: bool, most: Option<u64>) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        crate::elab::shows::blanks_bound_once::MOST_ENTERED.set(most);
        let options = CheckOptions {
            allow_holes,
            ..CheckOptions::on(stack)
        };
        let c = check_file_with(&src, options);
        crate::elab::shows::blanks_bound_once::MOST_ENTERED.set(None);
        c
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// What of a goal's record a case is about.
#[derive(Clone, Copy)]
enum Shows {
    /// the goal's type as stated
    Goal,
    /// the type in the line of this variable
    Line(&'static str),
    /// the value in the line of this variable
    Value(&'static str),
    /// the boundary, as `antt check` writes it
    Boundary,
}

/// A case: the declarations that it needs; the name of the definition, and its signature from the name on; its clause, with `▢` at the hole's place; what is looked at, and what
/// that shows; and the clause of the text without a hole, with `▢` for the print.
struct Case {
    needs: &'static str,
    name: &'static str,
    signature: &'static str,
    sketch: &'static str,
    shows: Shows,
    print: &'static str,
    pasted: &'static str,
}

/// Holds each of `cases` to its print, in one text, and to its print's reading back, in another.
#[track_caller]
fn hold(cases: &[Case]) {
    let text = |clause: &dyn Fn(&Case) -> String| -> String {
        (cases.iter())
            .map(|c| format!("{}\n{} {}\n{}\n\n", c.needs, c.name, c.signature, clause(c)))
            .collect()
    };
    let sketches = check(&text(&|c| c.sketch.replace('▢', "?")), true);
    for case in cases {
        let d = decl(&sketches, case.name);
        let [goal] = &d.goals[..] else {
            panic!("{} has not one goal: {:?}", case.name, d.errors)
        };
        let shown = match case.shows {
            Shows::Goal => goal.goal.as_ref().expect("a type").glued.clone(),
            Shows::Line(x) => {
                let line = goal.context.iter().find(|e| e.name == x).expect(x);
                line.ty.as_ref().expect("a type").glued.clone()
            }
            Shows::Value(x) => {
                let line = goal.context.iter().find(|e| e.name == x).expect(x);
                line.value.as_ref().expect("a value").glued.clone()
            }
            Shows::Boundary => (goal.boundary.iter())
                .map(|f| format!("{} ↦ {}", f.face, f.term.as_ref().expect("a term").glued))
                .collect::<Vec<_>>()
                .join(" | "),
        };
        assert_eq!(shown, case.print, "{}", case.name);
    }
    let pasted = check(&text(&|c| c.pasted.replace('▢', c.print)), false);
    for case in cases {
        let d = decl(&pasted, case.name);
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", case.name, d.errors);
    }
}

/// A blank that names a field of a `×` or of a record type is bound at the type of the field that it stands in.
#[test]
fn the_let_stands_at_a_fields_type() {
    hold(&[
        Case {
            needs: "use-f : (g : ℕ → ℕ × ℕ) → ((x : ℕ) × Two (g x).0 (g x).0) → ℕ\nuse-f g w = zero",
            name: "field",
            signature: ": (k : ℕ) → ℕ",
            sketch: "field k = use-f _ ▢",
            shows: Shows::Goal,
            print: "(x : ℕ) × (let b : ℕ = (?1 k x).0 in Two b b)",
            pasted: "field k = use-f (λ a. (a , a)) (let w : ▢ = (k , two k k) in w)",
        },
        Case {
            needs: "use-r : (g : ℕ → ℕ × ℕ) → record { x : ℕ ; y : Two (g x).0 (g x).0 } → ℕ\nuse-r g w = zero",
            name: "named",
            signature: ": (k : ℕ) → ℕ",
            sketch: "named k = use-r _ ▢",
            shows: Shows::Goal,
            print: "record {x : ℕ; y : let b : ℕ = (?1 k x).0 in Two b b}",
            pasted: "named k = use-r (λ a. (a , a)) (let w : ▢ = record { x = k ; y = two k k } in w)",
        },
        // (the third field names the first, and a field follows the `let`)
        Case {
            needs: "use-t : (g : ℕ → ℕ × ℕ) → record { x : ℕ ; y : ℕ ; z : Two (g x).0 (g x).0 ; u : ℕ } → ℕ\nuse-t g w = zero",
            name: "third",
            signature: ": (k : ℕ) → ℕ",
            sketch: "third k = use-t _ ▢",
            shows: Shows::Goal,
            print: "record {x : ℕ; y : ℕ; z : let b : ℕ = (?1 k x).0 in Two b b; u : ℕ}",
            pasted: "third k = use-t (λ a. (a , a)) (let w : ▢ = record { x = k ; y = k ; z = two k k ; u = k } in w)",
        },
    ]);
}

/// A `let` at a field's type whose variable the print does not show is left out, and the other `let`s stay.
#[test]
fn a_let_at_a_fields_type_that_shows_no_variable_leaves_the_other_lets() {
    hold(&[
        // (over the variable the printer leaves `{A = b'}` out, so the field's `let` shows no variable)
        Case {
            needs: "data W (A : Type 0) : Type 0 where\n  w : W A\n\nlw : {A : Type 0} → W A → ℕ\nlw x = zero\n\n\
                    use-l1 : (h : ℕ × ℕ) → (A : ℕ → Type 0) → ((fs : (x : ℕ) → W (A x)) → (Two h.0 h.0 × ((x : ℕ) × Two (lw (fs x)) (lw (fs x))))) → ℕ\nuse-l1 h A p = zero",
            name: "beside",
            signature: ": (k : ℕ) → ℕ",
            sketch: "beside k = use-l1 _ _ (λ fs. ▢)",
            shows: Shows::Goal,
            print: "let b : ℕ = (?1 k).0 in Two b b × ((x : ℕ) × Two (lw (fs x)) (lw (fs x)))",
            pasted: "beside k = use-l1 (k , k) (λ a. ℕ) (λ fs. let hh : ▢ = (two k k , (k , two (lw (fs k)) (lw (fs k)))) in hh)",
        },
        // (A label that hides a variable: the printer copies the record type twice and writes one copy. The `let` in the other is not asked about, so both `let`s stay.)
        Case {
            needs: "use-l6 : (m : ℕ) → (h : ℕ × ℕ) → (g : ℕ → ℕ → ℕ) → (Two h.0 h.0 × record { k : ℕ ; y : Two (g m k) (g m k) }) → ℕ\nuse-l6 m h g p = zero",
            name: "hidden",
            signature: ": (k : ℕ) → ℕ",
            sketch: "hidden k = use-l6 k _ _ ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = (?1 k).0 in Two b b × record {k as k' : ℕ; y : let b' : ℕ = ?2 k k k' in Two b' b'}",
            pasted: "hidden k = use-l6 k (k , k) (λ a c. c) (let w : ▢ = (two k k , record { k = k ; y = two k k }) in w)",
        },
        // (one metavariable at the root and in a field, under a label that hides a variable)
        Case {
            needs: "data WQ (p : ℕ × ℕ) : Type 0 where\n  wq : WQ p\n\nlwq : {p : ℕ × ℕ} → WQ p → ℕ\nlwq x = zero\n\n\
                    use-l13 : (m : ℕ) → (g : ℕ → ℕ × ℕ) → ((fs : (a : ℕ) → WQ (g a)) → (Two (g m).0 (g m).0 × record { k : ℕ ; y : Two (lwq (fs k)) (lwq (fs k)) })) → ℕ\nuse-l13 m g f = zero",
            name: "one-metavariable",
            signature: ": (k : ℕ) → ℕ",
            sketch: "one-metavariable k = use-l13 k _ (λ fs. ▢)",
            shows: Shows::Goal,
            print: "let b : ℕ = (?1 k k).0 in Two b b × record {k as k' : ℕ; y : Two (lwq (fs k')) (lwq (fs k'))}",
            pasted: "one-metavariable k = use-l13 k (λ a. (a , a)) (λ fs. let hh : ▢ = (two k k , record { k = k ; y = two (lwq (fs k)) (lwq (fs k)) }) in hh)",
        },
        // (in a face's value too)
        Case {
            needs: "use-lf : (h : ℕ × ℕ) → (A : ℕ → Type 0) → ((fs : (x : ℕ) → W (A x)) → (i : 𝕀) → Type 0 [ i = 0 ↦ Two h.0 h.0 × ((x : ℕ) × Two (lw (fs x)) (lw (fs x))) ]) → ℕ\nuse-lf h A p = zero",
            name: "face",
            signature: ": (k : ℕ) → ℕ",
            sketch: "face k = use-lf _ _ (λ fs i. ▢)",
            shows: Shows::Boundary,
            print: "i = 0 ↦ let b : ℕ = (?1 k).0 in Two b b × ((x : ℕ) × Two (lw (fs x)) (lw (fs x)))",
            pasted: "face k = use-lf (k , k) (λ a. ℕ) (λ fs i. let hh : Type 0 [ ▢ ] = Two k k × ((x : ℕ) × Two (lw (fs x)) (lw (fs x))) in hh)",
        },
    ]);
}

/// A `let` whose variable the print does not show is left out, and those of other blanks stay, of the same metavariable too. With it go those whose variables stood in its type
/// alone, however long the chain.
#[test]
fn a_let_that_shows_no_variable_leaves_the_other_lets() {
    hold(&[
        Case {
            needs: "data W (A : Type 0) : Type 0 where\n  w : W A\n\nlw : {A : Type 0} → W A → ℕ\nlw x = zero\n\n\
                    use-m : (h : ℕ → ℕ × ℕ) → (A : ℕ → Type 0) → ((fs : (x : ℕ) → W (A x)) → ((x : ℕ) × (Two (lw (fs x)) (lw (fs x)) × Two (h x).0 (h x).0))) → ℕ\nuse-m h A f = zero",
            name: "at-fields",
            signature: ": (k : ℕ) → ℕ",
            sketch: "at-fields k = use-m _ _ (λ fs. ▢)",
            shows: Shows::Goal,
            print: "(x : ℕ) × (let b' : ℕ = (?1 k x).0 in Two (lw (fs x)) (lw (fs x)) × Two b' b')",
            pasted: "at-fields k = use-m (λ a. (a , a)) (λ a. ℕ) (λ fs. let hh : ▢ = (k , (two (lw (fs k)) (lw (fs k)) , two k k)) in hh)",
        },
        Case {
            needs: "abbrev Ix : ℕ → Type 0\nIx n = ℕ\n\ndata WI (n : ℕ) : Type 0 where\n  wi : WI n\n\nlwi : {n : ℕ} → WI n → ℕ\nlwi y = zero\n\n\
                    use-c : (h : ℕ × ℕ) → (g1 : ℕ) → (g2 : Ix g1) → (g3 : Ix g2) → (g4 : Ix g3) → (g5 : Ix g4) → (g6 : Ix g5) → (g7 : Ix g6) → (g8 : Ix g7) → (g9 : Ix g8) → ((v : WI g9) → Two h.0 h.0 × Two (lwi v) (lwi v)) → ℕ\nuse-c h g1 g2 g3 g4 g5 g6 g7 g8 g9 f = zero",
            name: "a-chain",
            signature: ": (k : ℕ) → ℕ",
            sketch: "a-chain k = use-c _ _ _ _ _ _ _ _ _ _ (λ v. ▢)",
            shows: Shows::Goal,
            print: "let b : ℕ = (?1 k).0 in Two b b × Two (lwi v) (lwi v)",
            pasted: "a-chain k = use-c (k , k) k k k k k k k k k (λ v. let hh : ▢ = (two k k , two (lwi v) (lwi v)) in hh)",
        },
        Case {
            needs: "abbrev Tyy : {n : ℕ} → WI n → Type 0\nTyy v = ℕ\n\n\
                    use-p : (g1 : ℕ × ℕ) → (g2 : (v : WI g1.0) → Tyy v) → ((v : WI g1.0) → Two (g2 v) (g2 v)) → ℕ\nuse-p g1 g2 f = zero",
            name: "in-a-type",
            signature: ": (k : ℕ) → ℕ",
            sketch: "in-a-type k = use-p _ _ (λ v. ▢)",
            shows: Shows::Goal,
            print: "let b : _ = ?2 k v in Two b b",
            pasted: "in-a-type k = use-p (k , k) (λ v. k) (λ v. let hh : ▢ = two k k in hh)",
        },
        Case {
            needs: "data WN (n : ℕ × ℕ) : Type 0 where\n  wn : WN n\n\nlwn : {n : ℕ × ℕ} → WN n → ℕ\nlwn y = zero\n\n\
                    use_h : (h : ℕ → ℕ × ℕ) → ((p q : ℕ) → (fs : (x : ℕ) → WN (h x)) → Two (h p).0 (h p).0 × Two (lwn (fs q)) (lwn (fs q))) → ℕ\nuse_h h f = zero",
            name: "one_metavariable",
            signature: ": (k : ℕ) → ℕ",
            sketch: "one_metavariable k = use_h _ (λ p q fs. ▢)",
            shows: Shows::Goal,
            print: "let b : ℕ = (?1 k p).0 in Two b b × Two (lwn (fs q)) (lwn (fs q))",
            pasted: "one_metavariable k = use_h (λ a. (a , a)) (λ p q fs. let hh : ▢ = (two p p , two (lwn (fs q)) (lwn (fs q))) in hh)",
        },
        Case {
            needs: "both : (h : ℕ × ℕ) → (n : ℕ) → (WI n → Two h.0 h.0 → ℕ) → ℕ\nboth h n f = zero",
            name: "in_a_value",
            signature: ": (k : ℕ) → ℕ",
            sketch: "in_a_value k = both _ _ (λ v w. let t = two (lwi v) (lwi v) in ▢)",
            shows: Shows::Value("t"),
            print: "two (lwi v) (lwi v)",
            pasted: "in_a_value k = both (k , k) k (λ v w. let t : Two (lwi v) (lwi v) = ▢ in k)",
        },
    ]);
}

/// The value in a line of the context is treated as its type is.
#[test]
fn a_blank_in_an_entrys_value_is_bound() {
    hold(&[
        Case {
            needs: "same-two : (n : ℕ) → Two n n → ℕ\nsame-two n w = n",
            name: "twice-in-a-value",
            signature: ": (k : ℕ) → ℕ",
            sketch: "twice-in-a-value k = let t = two _ _ in let u = same-two _ t in ▢",
            shows: Shows::Value("t"),
            print: "let b : ℕ = ?1 k in two b b",
            pasted: "twice-in-a-value k = let t : Two k k = ▢ in k",
        },
        // (one place alone decides the blank: read as three blanks the text is refused, unsolved)
        Case {
            needs: "abbrev K : ℕ → ℕ\nK n = zero\n\nsk : (n : ℕ) → F (K n) → Two n n → F n\nsk n x y = mkF n",
            name: "one-place-decides",
            signature: ": (k : ℕ) → ℕ",
            sketch: "one-place-decides k = let t = sk _ (mkF _) (two _ _) in ▢",
            shows: Shows::Value("t"),
            print: "let b : ℕ = ?1 k in sk b (mkF (K b)) (two b b)",
            pasted: "one-place-decides k = let t : F k = ▢ in k",
        },
        // (the `let`'s type names a variable, and a binder stands between the line and the hole: the value is scoped at its own depth)
        Case {
            needs: "data Qn : ℕ → Type 0 where\n  qn : (n : ℕ) → Qn n\n\ndata TQ : (n : ℕ) → Qn n → Qn n → Type 0 where\n  tq : (n : ℕ) → (x y : Qn n) → TQ n x y\n\n\
                    same-tq : (n : ℕ) → (x : Qn n) → TQ n x x → ℕ\nsame-tq n x y = n",
            name: "under-a-later-binder",
            signature: ": (k : ℕ) → ℕ → ℕ",
            sketch: "under-a-later-binder k = let t = tq k _ _ in let u = same-tq k _ t in λ m. ▢",
            shows: Shows::Value("t"),
            print: "let b : Qn k = ?1 k in tq k b b",
            pasted: "under-a-later-binder k = let t : TQ k (qn k) (qn k) = ▢ in λ m. k",
        },
    ]);
}

/// One blank at two places. Read as two blanks the print fits here too; the `let` says that they are one. The name gives way to a variable's.
#[test]
fn a_blank_at_two_places_is_bound_once() {
    const USE: &str = "use-b : (b : ℕ) → Two b b → ℕ\nuse-b b w = b";
    hold(&[
        Case {
            needs: USE,
            name: "twice",
            signature: ": (k : ℕ) → ℕ",
            sketch: "twice k = use-b _ ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = ?1 k in Two b b",
            pasted: "twice k = use-b _ (let hh : ▢ = two (suc k) (suc k) in hh)",
        },
        Case {
            needs: "",
            name: "beside-a-b",
            signature: ": (b : ℕ) → ℕ",
            sketch: "beside-a-b b = use-b _ ▢",
            shows: Shows::Goal,
            print: "let b' : ℕ = ?1 b in Two b' b'",
            pasted: "beside-a-b b = use-b _ (let hh : ▢ = two (suc b) (suc b) in hh)",
        },
        Case {
            needs: "use-t : (A : Type 0) → (A → A) → ℕ\nuse-t A f = zero",
            name: "a-type",
            signature: ": (k : ℕ) → ℕ",
            sketch: "a-type k = use-t _ ▢",
            shows: Shows::Goal,
            print: "let b : Type 0 = ?1 k in b → b",
            pasted: "a-type k = use-t _ (let hh : ▢ = λ (x : ℕ). x in hh)",
        },
        Case {
            needs: "use-h : (b : ℕ) → (Two b b → F b) → ℕ\nuse-h b f = b",
            name: "a-line",
            signature: ": (k : ℕ) → ℕ",
            sketch: "a-line k = use-h _ (λ w. ▢)",
            shows: Shows::Line("w"),
            print: "let b : ℕ = ?1 k in Two b b",
            pasted: "a-line k = use-h _ (λ w. let c : ▢ = w in mkF (suc k))",
        },
    ]);
}

/// A blank at one place keeps its words, and so do two blanks on one metavariable: antt's reader takes a metavariable with all that it is applied to for
/// one `_`, so that is the blank. Each of them that stands twice has a `let` of its own.
#[test]
fn a_blank_is_a_metavariable_with_all_that_it_is_applied_to() {
    hold(&[
        Case {
            needs: "use-o : (b : ℕ) → F b → ℕ\nuse-o b w = b",
            name: "once",
            signature: ": (k : ℕ) → ℕ",
            sketch: "once k = use-o _ ▢",
            shows: Shows::Goal,
            print: "F (?1 k)",
            pasted: "once k = use-o _ (let hh : ▢ = mkF (suc k) in hh)",
        },
        Case {
            needs: "use-n : (g : ℕ → ℕ) → (k : ℕ) → Two (g k) (g (suc k)) → ℕ\nuse-n g k w = zero",
            name: "two-blanks",
            signature: ": (k : ℕ) → ℕ",
            sketch: "two-blanks k = use-n (λ y. _) k ▢",
            shows: Shows::Goal,
            print: "Two (?1 k k) (?1 k (suc k))",
            pasted: "two-blanks k = use-n (λ y. y) k (let hh : ▢ = two k (suc k) in hh)",
        },
        Case {
            needs: "use-m : (g : ℕ → ℕ) → (k : ℕ) → Two (g k) (g k) × Two (g (suc k)) (g (suc k)) → ℕ\nuse-m g k w = zero",
            name: "each-twice",
            signature: ": (k : ℕ) → ℕ",
            sketch: "each-twice k = use-m (λ y. _) k ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = ?1 k k in let b' : ℕ = ?1 k (suc k) in Two b b × Two b' b'",
            pasted: "each-twice k = use-m (λ y. y) k (let hh : ▢ = (two k k, two (suc k) (suc k)) in hh)",
        },
    ]);
}

/// A λ among a blank's arguments has no type when it is pasted, and a blank inside them is decided by nothing. Such an argument is left out. Two blanks that differ only in it stay two.
#[test]
fn an_argument_of_a_blank_that_could_not_be_read_is_left_out() {
    hold(&[
        Case {
            needs: "use-l : (g : (ℕ → ℕ) → ℕ) → F (g (λ x. suc x)) → ℕ\nuse-l g w = zero",
            name: "a-lambda",
            signature: ": (k : ℕ) → ℕ",
            sketch: "a-lambda k = use-l (λ f. _) ▢",
            shows: Shows::Goal,
            print: "F (?1 k)",
            pasted: "a-lambda k = use-l (λ f. f k) (let hh : ▢ = mkF (suc k) in hh)",
        },
        Case {
            needs: "use-b : (g : ℕ → ℕ) → (n : ℕ) → F (g (suc n)) → ℕ\nuse-b g n w = zero",
            name: "a-nest",
            signature: ": (k : ℕ) → ℕ",
            sketch: "a-nest k = use-b (λ y. _) _ ▢",
            shows: Shows::Goal,
            print: "F (?1 k)",
            pasted: "a-nest k = use-b (λ y. y) k (let hh : ▢ = mkF (suc k) in hh)",
        },
        Case {
            needs: "use-t : (g : (ℕ → ℕ) → ℕ) → Two (g (λ x. x)) (g (λ x. suc x)) → ℕ\nuse-t g w = zero",
            name: "still-two",
            signature: ": (k : ℕ) → ℕ",
            sketch: "still-two k = use-t (λ f. _) ▢",
            shows: Shows::Goal,
            print: "Two (?1 k) (?1 k)",
            pasted: "still-two k = use-t (λ f. f k) (let hh : ▢ = two k (suc k) in hh)",
        },
    ]);
}

/// A face's proof is left out before a bare blank too, and the blank reads back as the next argument.
#[test]
fn a_proof_before_a_bare_blank_is_left_out() {
    hold(&[
        Case {
            needs: "after : [ 0 = 0 ] → [ 1 = 1 ] → ℕ → ℕ → ℕ\nafter n a = n\n\nuse_a : (n : ℕ) → F (after n zero) → ℕ\nuse_a n w = zero",
            name: "two_proofs",
            signature: ": ℕ",
            sketch: "two_proofs = use_a _ ▢",
            shows: Shows::Goal,
            print: "F (after ?1 0)",
            pasted: "two_proofs = use_a zero (let hh : ▢ = mkF (after zero zero) in hh)",
        },
        Case {
            needs: "infix 4 ◌⊙◌\n◌⊙◌ : ℕ → [ 0 = 0 ] → ℕ → ℕ\nm ⊙ n = m\n\nuse_o : (m n : ℕ) → F (m ⊙ n) → ℕ\nuse_o m n w = zero",
            name: "an_operator",
            signature: ": ℕ",
            sketch: "an_operator = use_o zero _ ▢",
            shows: Shows::Goal,
            print: "F (0 ⊙ ?1)",
            pasted: "an_operator = use_o zero zero (let hh : ▢ = mkF (zero ⊙ zero) in hh)",
        },
        Case {
            needs: "",
            name: "under_a_face",
            signature: ": [ 0 = 0 ] → ℕ",
            sketch: "under_a_face = use_o zero _ ▢",
            shows: Shows::Goal,
            print: "F (0 ⊙ ?1)",
            pasted: "under_a_face = use_o zero zero (let hh : ▢ = mkF (zero ⊙ zero) in hh)",
        },
        Case {
            needs: "",
            name: "no_proof_before_it",
            signature: ": ℕ",
            sketch: "no_proof_before_it = use_o _ zero ▢",
            shows: Shows::Goal,
            print: "F (?1 ⊙ 0)",
            pasted: "no_proof_before_it = use_o zero zero (let hh : ▢ = mkF (zero ⊙ zero) in hh)",
        },
    ]);
}

/// A projection belongs to the blank, so `(?0 k).0` and `(?0 k).1` are two blanks, and no field is left that nothing decides. One that stands twice is bound at its field's type, of a
/// declared record too. Where the whole stands too, the whole is bound.
#[test]
fn a_projection_belongs_to_the_blank() {
    hold(&[
        Case {
            needs: "use-p : (p : ℕ × ℕ) → Two p.0 p.1 → ℕ\nuse-p p w = zero",
            name: "projected",
            signature: ": (k : ℕ) → ℕ",
            sketch: "projected k = use-p _ ▢",
            shows: Shows::Goal,
            print: "Two (?1 k).0 (?1 k).1",
            pasted: "projected k = use-p _ (let hh : ▢ = two k (suc k) in hh)",
        },
        Case {
            needs: "record Pt (A : Type 0) : Type 0 where\n  at : ℕ\n  tag : A\n  of : F at\n\nuse_r : (p : Pt ℕ) → Same p.at p.of p.of → ℕ\nuse_r p w = zero",
            name: "declared",
            signature: ": (p : Pt ℕ) → ℕ",
            sketch: "declared p = use_r _ ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = (?1 p).at in let b' : F b = (?1 p).of in Same b b' b'",
            pasted: "declared p = use_r p (let hh : ▢ = same p.at p.of in hh)",
        },
        Case {
            needs: "abbrev K : ℕ → ℕ\nK n = zero\n\ndata Whole : ℕ × ℕ → Type 0 where\n  whole : (p : ℕ × ℕ) → Whole p\n\nuse_w : (p : ℕ × ℕ) → Whole p × F (K p.0) → ℕ\nuse_w p w = zero",
            name: "beside_the_whole",
            signature: ": (p : ℕ × ℕ) → ℕ",
            sketch: "beside_the_whole p = use_w _ ▢",
            shows: Shows::Goal,
            print: "let b : ℕ × ℕ = ?1 p in Whole b × F (K b.0)",
            pasted: "beside_the_whole p = use_w p (let hh : ▢ = (whole p , mkF zero) in hh)",
        },
    ]);
}

/// antt asks what is eliminated for its type, so a blank there is bound. Nothing decides it in this goal, so the print is pasted around a hole.
#[test]
fn a_blank_that_is_eliminated_is_bound() {
    let text = |filling: &str| {
        format!(
            "use_e : (n : ℕ) → F (elim n as (λ y. ℕ) [ zero ↦ zero | suc m ↦ m ]) → ℕ\nuse_e n x = zero\n\nt : ℕ → ℕ\nt k = use_e _ {filling}\n"
        )
    };
    let shown = stated(&check(&text("?"), true), "t");
    assert_eq!(
        shown,
        "let b : ℕ = ?1 k in F (elim b as (λ y. ℕ) [ zero ↦ 0 | suc m ↦ m ])"
    );
    let pasted = check(&text(&format!("(let hh : {shown} = ? in hh)")), true);
    assert!(decl(&pasted, "t").errors.is_empty());
}

/// A blank in an eliminator's parameters is left out with them, so the eliminator keeps the form that antt reads.
#[test]
fn a_blank_in_an_eliminators_parameters_is_left_out() {
    hold(&[Case {
        needs: "data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\n\
                use_l : (g : ℕ → ℕ) → ((xs : L ((x : ℕ) × F (g (suc x)))) → F (elim xs as (λ y. ℕ) [ nil ↦ zero | cons a t ↦ zero ])) → ℕ\nuse_l g f = zero",
        name: "in_a_parameter",
        signature: ": (k : ℕ) → ℕ",
        sketch: "in_a_parameter k = use_l _ ▢",
        shows: Shows::Goal,
        print: "(xs : L ((x : ℕ) × F (?1 k (suc x)))) → F (elim xs as (λ y. ℕ) [ nil ↦ 0 | cons a t ↦ 0 ])",
        pasted: "in_a_parameter k = use_l (λ a. a) (let hh : ▢ = λ xs. mkF _ in hh)",
    }]);
}

/// The `let` stands at the outermost place where what the blank is applied to is in scope: above a binder that the blank does not name, under one that
/// it names, above a pretype too.
#[test]
fn the_let_stands_at_the_outermost_place_where_the_blank_is_in_scope() {
    hold(&[
        Case {
            needs: "use-f : (b : ℕ) → ((a : ℕ) → Two b b) → ℕ\nuse-f b f = zero",
            name: "above",
            signature: ": (k : ℕ) → ℕ",
            sketch: "above k = use-f _ ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = ?1 k in ℕ → Two b b",
            pasted: "above k = use-f _ (let hh : ▢ = λ a. two (suc k) (suc k) in hh)",
        },
        Case {
            needs: "use-g : (g : ℕ → ℕ) → ((a : ℕ) → Two (g a) (g a)) → ℕ\nuse-g g f = zero",
            name: "under",
            signature: ": ℕ",
            sketch: "under = use-g (λ y. _) ▢",
            shows: Shows::Goal,
            print: "(a : ℕ) → let b : ℕ = ?1 a in Two b b",
            pasted: "under = use-g (λ y. _) (let hh : ▢ = λ a. two (suc a) (suc a) in hh)",
        },
        Case {
            needs: "use-gp : (g : ℕ → ℕ × ℕ) → ((a : ℕ) → Two (g a).0 (g a).0) → ℕ\nuse-gp g f = zero",
            name: "under-projected",
            signature: ": ℕ",
            sketch: "under-projected = use-gp (λ y. _) ▢",
            shows: Shows::Goal,
            print: "(a : ℕ) → let b : ℕ = (?1 a).0 in Two b b",
            pasted: "under-projected = use-gp (λ y. (y , y)) (let hh : ▢ = λ a. two a a in hh)",
        },
        Case {
            needs: "use-q : (b : ℕ) → (𝕀 → Two b b) → ℕ\nuse-q b f = b",
            name: "a-pretype",
            signature: ": (k : ℕ) → ℕ",
            sketch: "a-pretype k = use-q _ ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = ?1 k in 𝕀 → Two b b",
            pasted: "a-pretype k = use-q _ (let hh : ▢ = λ i. two (suc k) (suc k) in hh)",
        },
        Case {
            needs: "use-h : (b : ℕ) → (i j : 𝕀) → hcom i j (Two b b) [ ] → ℕ\nuse-h b i j x = b",
            name: "a-composition",
            signature: ": (k : ℕ) → (i j : 𝕀) → hcom i j (Two k k) [ ] → ℕ",
            sketch: "a-composition k i j x = use-h _ i j ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = ?1 k i j x in hcom i j (Two b b) [ ]",
            pasted: "a-composition k i j x = use-h k i j (let hh : ▢ = x in hh)",
        },
        // (The call unfolds, so as two blanks the print is not decided: the one under the λ is dropped.)
        Case {
            needs: "Two2 : (𝕀 → ℕ) → ℕ → Type 0\nTwo2 f n = Two (f 0) n\n\nuse-b2 : (b : ℕ) → Two2 (λ i. b) b → ℕ\nuse-b2 b w = b",
            name: "under-a-dimension",
            signature: ": (k : ℕ) → ℕ\nunfolding Two2",
            sketch: "under-a-dimension k = use-b2 _ ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = ?1 k in Two2 (λ (i : 𝕀). b) b",
            pasted: "under-a-dimension k = use-b2 _ (let hh : ▢ = two (suc k) (suc k) in hh)",
        },
    ]);
}

/// A `let` stands above `[ φ ] →` only outside the binders of all the variables of `φ`: what holds on a face alone decides no blank that may mention them. Beneath a
/// disjunction antt reads no new blank.
#[test]
fn the_let_stands_above_a_hypothesis_only_outside_its_variables() {
    hold(&[
        Case {
            needs: "abbrev K : ℕ → ℕ\nK n = zero\n\nuse_b : (n : ℕ) → ((i : 𝕀) → F (K n) → [ i = 0 ] → F n) → ℕ\nuse_b n f = n",
            name: "both_sides",
            signature: ": (k : ℕ) → ℕ",
            sketch: "both_sides k = use_b _ ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = ?1 k in (i : 𝕀) → F (K b) → [ i = 0 ] → F b",
            pasted: "both_sides k = use_b k (let hh : ▢ = λ i x. mkF k in hh)",
        },
        Case {
            needs: "use_d : (n : ℕ) → ((i j : 𝕀) → [ i = 0 ∨ j = 0 ] → F n) → ℕ\nuse_d n f = n",
            name: "disjunction",
            signature: ": (k : ℕ) → ℕ",
            sketch: "disjunction k = use_d _ ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = ?1 k in (i : 𝕀) → (j : 𝕀) → [ i = 0 ∨ j = 0 ] → [ i = 0 ↦ F b | j = 0 ↦ F b ]",
            pasted: "disjunction k = use_d k (let hh : ▢ = λ i j. mkF k in hh)",
        },
        Case {
            needs: "use_j : (g : 𝕀 → ℕ) → ((i j : 𝕀) → [ i = 0 ] → Two (g j) (g j)) → ℕ\nuse_j g f = zero",
            name: "inside_its_binder",
            signature: ": (k : ℕ) → ℕ",
            sketch: "inside_its_binder k = use_j _ ▢",
            shows: Shows::Goal,
            print: "(i : 𝕀) → (j : 𝕀) → [ i = 0 ] → let b : ℕ = ?1 k j in Two b b",
            pasted: "inside_its_binder k = use_j (λ a. k) (let hh : ▢ = λ i j. two k k in hh)",
        },
        Case {
            needs: "use_c : (i : 𝕀) → (n : ℕ) → (ℕ → [ i = 0 ] → Two n n) → ℕ\nuse_c i n f = zero",
            name: "of_the_context",
            signature: ": (k : ℕ) → 𝕀 → ℕ",
            sketch: "of_the_context k i = use_c i _ ▢",
            shows: Shows::Goal,
            print: "ℕ → [ i = 0 ] → let b : ℕ = ?1 k 0 in Two b b",
            pasted: "of_the_context k i = use_c i k (let hh : ▢ = λ x. two k k in hh)",
        },
        Case {
            needs: "use_m : (X : (i : 𝕀) → [ i = 0 ] → Type 0) → ((i : 𝕀) → [ i = 0 ] → X i) → ℕ\nuse_m X f = zero",
            name: "made_beneath",
            signature: ": (k : ℕ) → ℕ",
            sketch: "made_beneath k = use_m (λ i. let n : ℕ = _ in Two n n) ▢",
            shows: Shows::Goal,
            print: "(i : 𝕀) → [ i = 0 ] → let b : ℕ = ?1 k 0 in Two b b",
            pasted: "made_beneath k = use_m (λ i. Two k k) (let hh : ▢ = λ i. two k k in hh)",
        },
    ]);
}

/// Where no one place covers a blank's places, and they end in variables of the term's own binders, the blank is bound without those, as a function. A place with
/// another argument there stays a blank of its own.
#[test]
fn a_blank_at_variables_of_the_terms_binders_is_bound_as_a_function() {
    hold(&[
        Case {
            needs: "abbrev K : ℕ → ℕ\nK n = zero\n\nuse_f : (g : (a : ℕ) → F a → ℕ) → ((x : ℕ) × (y : F x) × F (g x y) × F (K (g x y))) → ℕ\nuse_f g p = zero",
            name: "two_fields",
            signature: ": (k : ℕ) → ℕ",
            sketch: "two_fields k = use_f _ ▢",
            shows: Shows::Goal,
            print: "let b : (a : ℕ) → F a → ℕ = ?1 k in (x : ℕ) × (x' : F x) × F (b x x') × F (K (b x x'))",
            pasted: "two_fields k = use_f (λ a c. a) (let hh : ▢ = (k , mkF k , mkF k , mkF zero) in hh)",
        },
        Case {
            needs: "use_e : (g : 𝕀 → ℕ) → ((i : 𝕀) → Two (g i) (K (g i)) [ ]) → ℕ\nuse_e g p = zero",
            name: "a_dimension",
            signature: ": (k : ℕ) → ℕ",
            sketch: "a_dimension k = use_e _ ▢",
            shows: Shows::Goal,
            print: "let b : 𝕀 → ℕ = ?1 k in (i : 𝕀) → Two (b i) (K (b i)) [ ]",
            pasted: "a_dimension k = use_e (λ a. k) (let hh : ▢ = λ i. two k zero in hh)",
        },
        Case {
            needs: "use_s : (g : ℕ → ℕ) → ((x : ℕ) → Two (g x) (g (suc x))) → ℕ\nuse_s g p = zero",
            name: "another_argument",
            signature: ": (k : ℕ) → ℕ",
            sketch: "another_argument k = use_s _ ▢",
            shows: Shows::Goal,
            print: "(x : ℕ) → Two (?1 k x) (?1 k (suc x))",
            pasted: "another_argument k = use_s (λ a. a) (let hh : ▢ = λ x. two x (suc x) in hh)",
        },
    ]);
}

/// The blanks that the type of a blank holds are bound first, and the type names their variables. A level's blank in it stays: no `let` binds a level.
/// If one of them stands nowhere else, nothing may decide it, so the type is left to antt.
#[test]
fn the_blanks_of_the_type_are_bound_first() {
    hold(&[
        Case {
            needs: "use-s : (n : ℕ) → (x : F n) → Same n x x → ℕ\nuse-s n x w = n",
            name: "in-the-type",
            signature: ": (k : ℕ) → ℕ",
            sketch: "in-the-type k = use-s _ _ ▢",
            shows: Shows::Goal,
            print: "let b : ℕ = ?1 k in let b' : F b = ?2 k in Same b b' b'",
            pasted: "in-the-type k = use-s _ _ (let hh : ▢ = same (suc k) (mkF (suc k)) in hh)",
        },
        Case {
            needs: "abbrev Ix : ℕ → Type 0\nIx n = ℕ\n\nuse_i : (n : ℕ) → (x : Ix n) → Two x x → ℕ\nuse_i n x w = n",
            name: "in_the_type_alone",
            signature: ": (k : ℕ) → ℕ",
            sketch: "in_the_type_alone k = use_i _ _ ▢",
            shows: Shows::Goal,
            print: "let b : _ = ?2 k in Two b b",
            pasted: "in_the_type_alone k = use_i k k (let hh : ▢ = two k k in hh)",
        },
        Case {
            needs: "data Tag {ℓ ℓ'} (A : Type ℓ) : Type (ℓ ⊔ ℓ') where\n  tag : A → Tag A\n\ndata Eq2 {ℓ} (A : Type ℓ) : A → A → Type ℓ where\n  eq2 : (x : A) → Eq2 A x x\n\nuse-l {ℓ'} : (x : Tag {0, ℓ'} ℕ) → Eq2 (Tag {0, ℓ'} ℕ) x x → ℕ\nuse-l x w = zero",
            name: "a-level-in-the-type",
            signature: ": (k : ℕ) → (t : Tag {0, 1} ℕ) → ℕ",
            sketch: "a-level-in-the-type k t = use-l _ ▢",
            shows: Shows::Goal,
            print: "let b : Tag {0, ?ℓ1} ℕ = ?1 k t in Eq2 {?ℓ1} (Tag {0, ?ℓ1} ℕ) b b",
            pasted: "a-level-in-the-type k t = use-l _ (let hh : ▢ = eq2 t in hh)",
        },
    ]);
}

/// A path application is written as any application is, so it belongs to the blank: `?0 k i` and `?0 k j` are two blanks. One that stands twice is
/// bound at the family's type there.
#[test]
fn a_path_application_belongs_to_the_blank() {
    hold(&[
        Case {
            needs: "abbrev Loop : Type 0\nLoop = (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]\n\nuse-ij : (p : Loop) → ((i j : 𝕀) → Two (p i) (p j)) → ℕ\nuse-ij p f = zero",
            name: "at-two-dimensions",
            signature: ": (k : ℕ) → ℕ",
            sketch: "at-two-dimensions k = use-ij _ ▢",
            shows: Shows::Goal,
            print: "(i : 𝕀) → (j : 𝕀) → Two (?1 k i) (?1 k j)",
            pasted: "at-two-dimensions k = use-ij (λ i. zero) (let hh : ▢ = λ i j. two zero zero in hh)",
        },
        Case {
            needs: "use-ii : (p : (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]) → ((i : 𝕀) → Two (p i) (p i)) → ℕ\nuse-ii p f = zero",
            name: "at-one-dimension-twice",
            signature: ": (k : ℕ) → ℕ",
            sketch: "at-one-dimension-twice k = use-ii _ ▢",
            shows: Shows::Goal,
            print: "(i : 𝕀) → let b : ℕ = ?1 k i in Two b b",
            pasted: "at-one-dimension-twice k = use-ii (λ i. zero) (let hh : ▢ = λ i. two zero zero in hh)",
        },
        // (the metavariable's type unfolds to an extension type)
        Case {
            needs: "use-ll : (p : Loop) → ((i : 𝕀) → Two (p i) (p i)) → ℕ\nuse-ll p f = zero",
            name: "at-a-folded-type",
            signature: ": (k : ℕ) → ℕ",
            sketch: "at-a-folded-type k = use-ll _ ▢",
            shows: Shows::Goal,
            print: "(i : 𝕀) → let b : ℕ = ?1 k i in Two b b",
            pasted: "at-a-folded-type k = use-ll (λ i. zero) (let hh : ▢ = λ i. two zero zero in hh)",
        },
    ]);
}

/// A face's value is filled in when the task ends, as the goal is: here the argument after the hole decides the blank. In a face's value a blank
/// is bound as anywhere.
#[test]
fn a_face_is_filled_in_and_its_blanks_are_bound() {
    hold(&[
        Case {
            needs: "use-e : (b : ℕ) → ((i : 𝕀) → ℕ [ i = 0 ↦ b | i = 1 ↦ b ]) → F b → ℕ\nuse-e b p w = zero",
            name: "solved-later",
            signature: ": (k : ℕ) → ℕ",
            sketch: "solved-later k = use-e _ (λ i. ▢) (mkF k)",
            shows: Shows::Boundary,
            print: "i = 0 ↦ k | i = 1 ↦ k",
            pasted: "solved-later k = use-e _ (λ i. let hh : ℕ [ ▢ ] = k in hh) (mkF k)",
        },
        Case {
            needs: "use-d : (b : ℕ) → ((i : 𝕀) → ℕ [ i = 0 ↦ plus b b | i = 1 ↦ plus b b ]) → ℕ\nuse-d b p = zero",
            name: "twice-in-a-face",
            signature: ": (k : ℕ) → ℕ",
            sketch: "twice-in-a-face k = use-d _ (λ i. ▢)",
            shows: Shows::Boundary,
            print: "i = 0 ↦ let b : ℕ = ?1 k in plus b b | i = 1 ↦ let b : ℕ = ?1 k in plus b b",
            pasted: "twice-in-a-face k = use-d k (λ i. let hh : ℕ [ ▢ ] = plus k k in hh)",
        },
    ]);
}

/// A face's value that is a projection from a blank is shown as it is, and is read as a blank.
#[test]
fn a_face_that_is_a_projection_from_a_blank_is_read() {
    hold(&[Case {
        needs: "use-path : (p : ℕ × ℕ) → ((i : 𝕀) → ℕ [ i = 0 ↦ p.0 | i = 1 ↦ p.0 ]) → ℕ\nuse-path p q = zero",
        name: "stuck",
        signature: ": (q : ℕ × ℕ) → ℕ",
        sketch: "stuck q = use-path _ (λ i. ▢)",
        shows: Shows::Boundary,
        print: "i = 0 ↦ (?1 q).0 | i = 1 ↦ (?1 q).0",
        pasted: "stuck q = use-path q (λ i. let hh : ℕ [ ▢ ] = q.0 in hh)",
    }]);
}

/// A level in which a blank's offset is above a parameter's is the one kind that antt reads blank by blank. Here
/// several levels fit that blank, `κ` and `κ ⊔ 1`, so pasted as `2 ⊔ ℓ ⊔ (?ℓ0 + 1)` it stays open. The whole level is shown as `_`. A level that is read as one
/// blank keeps its words.
#[test]
fn a_level_that_is_read_blank_by_blank_is_shown_as_a_blank() {
    hold(&[
        Case {
            needs: "lv {κ x} : (A : Type (κ ⊔ (x + 1) ⊔ 2)) → A → ℕ\nlv A a = zero",
            name: "blank-by-blank",
            signature: "{ℓ κ} : (A : Type (ℓ ⊔ (κ + 1) ⊔ 2)) → A → ℕ",
            sketch: "blank-by-blank A a = lv {ℓ, _} ▢ a",
            shows: Shows::Goal,
            print: "Type _",
            pasted: "blank-by-blank A a = lv {ℓ, κ} (let hh : ▢ = A in hh) a",
        },
        Case {
            needs: "lw {κ x} : (A : Type (κ ⊔ x)) → A → ℕ\nlw A a = zero",
            name: "one-blank",
            signature: "{ℓ κ} : (A : Type (ℓ ⊔ κ)) → A → ℕ",
            sketch: "one-blank A a = lw {ℓ, _} ▢ a",
            shows: Shows::Goal,
            print: "Type (ℓ ⊔ ?ℓ0)",
            pasted: "one-blank A a = lw {ℓ, κ} (let hh : ▢ = A in hh) a",
        },
    ]);
}

/// [`beside_a_nest_with`] a hole at each place, under the rule's own bound.
fn beside_a_nest(depth: usize) -> Checked {
    beside_a_nest_with(depth, &|_| "?".to_string(), true, None)
}

/// A nest of calls whose implicit arguments repeat what stands inside: each level has three times the nodes of the one inside, 21,878 at `depth` 7. In the first three
/// definitions it is closed: `twice` has a goal that shows it beside one blank at two places, `once` beside the blank at one, `projected` beside a projection of a blank at two.
/// In `inner` the blank is the nest's innermost argument, so it stands at `3 ^ depth` places. In `over-w` that argument is a variable of the context, beside a blank at two
/// places. `filling` says what stands at the hole's place of the definition that it is told. `most`: as [`check_under_the_bound`]'s.
fn beside_a_nest_with(
    depth: usize,
    filling: &dyn Fn(&str) -> String,
    allow_holes: bool,
    most: Option<u64>,
) -> Checked {
    let nest = nest(depth);
    let around_a_blank = nest.replace("base", "(wy _)");
    let around_w = nest.replace("base", "(wy w)");
    let over_w = filling("over-w");
    let (once, twice) = (filling("once"), filling("twice"));
    let (projected, inner) = (filling("projected"), filling("inner"));
    let text = format!(
        "{NEST}
data Q : One → Type 0 where
  q : (o : One) → Q o

data Q1 : One → ℕ → Type 0 where
  q1 : (o : One) (m : ℕ) → Q1 o m

data Q2 : One → ℕ → ℕ → Type 0 where
  q2 : (o : One) (m n : ℕ) → Q2 o m n

use1 : {{o : One}} → (b : ℕ) → Q o → Q1 o b → One
use1 _ _ _ = one

use2 : {{o : One}} → (b : ℕ) → Q o → Q2 o b b → One
use2 _ _ _ = one

usep : {{o : One}} → (p : record {{ at : ℕ }}) → Q o → Q2 o p.at p.at → One
usep _ _ _ = one

wy : (n : ℕ) → Way n (tag n)
wy n = more zero (tag zero) base n (tag n)

same-q : {{o : One}} → Q o → Q o → One
same-q _ _ = one

once : ℕ → One
once w = use1 _ (q (done ({nest}))) {once}

twice : ℕ → One
twice w = use2 _ (q (done ({nest}))) {twice}

projected : ℕ → One
projected w = usep _ (q (done ({nest}))) {projected}

inner : ℕ → One
inner w = same-q (q (done ({around_a_blank}))) {inner}

over-w : ℕ → One
over-w w = use2 _ (q (done ({around_w}))) {over_w}
"
    );
    check_under_the_bound(&text, allow_holes, most)
}

fn nest(depth: usize) -> String {
    (0..depth).fold("base".to_string(), |inner, _| format!("step ({inner})"))
}

const NEST: &str = "data Tag : ℕ → Type 0 where
  tag : (n : ℕ) → Tag n

data One : Type 0 where
  one : One

data Way : (n : ℕ) → Tag n → Type 0 where
  base : Way zero (tag zero)
  more : (n : ℕ) (t : Tag n) → Way n t → (k : ℕ) (u : Tag k) → Way k u

done : {n : ℕ} {t : Tag n} → Way n t → One
done _ = one

mod _ {n : ℕ} {t : Tag n} (w : Way n t) where
  up : ℕ
  up = suc n

  upt : Tag up
  upt = tag up

  step : Way up upt
  step = more n t w up upt
";

fn stated(c: &Checked, name: &str) -> String {
    let goal = decl(c, name).goals[0].goal.as_ref();
    goal.expect("a type").glued.clone()
}

/// Of a term whose tree is past the rule's bound, the bound is on what the walks enter. To find the blanks they enter no part without an open metavariable, and to build the term
/// anew they go over such a part as a graph. So a goal is reached beside a part whose tree is large and whose graph is small: here more than `SHOWN_STEPS` nodes at depth 8, and
/// `3 ^ 24` times ten at 24. The text is short, since what is large in it is left out, and it reads back.
#[test]
fn a_goal_beside_a_part_whose_tree_is_large_is_reached() {
    for depth in [8, 24] {
        let c = beside_a_nest(depth);
        let (twice, projected) = (stated(&c, "twice"), stated(&c, "projected"));
        // (every level of this nest names `w`, which the `let` moves: the graph is gone over, not the tree)
        let over_w = stated(&c, "over-w");
        assert!(
            over_w.starts_with("let b : ℕ = ?1 w in Q2 (done (step ("),
            "{over_w}"
        );
        assert!(
            over_w.ends_with(" b b") && over_w.contains("(wy w)"),
            "{over_w}"
        );
        assert!(
            twice.starts_with("let b : ℕ = ?1 w in Q2 (done (step ("),
            "{twice}"
        );
        assert!(twice.ends_with(" b b"), "{twice}");
        let begins = projected.starts_with("let b : ℕ = (?1 w).at in Q2 (done (step (");
        assert!(begins && projected.ends_with(" b b"), "{projected}");
        let nest = nest(depth);
        let pasted = beside_a_nest_with(
            depth,
            &|name| match name {
                "once" => format!("(q1 (done ({nest})) w)"),
                "twice" => format!("(let hh : {twice} = q2 (done ({nest})) w w in hh)"),
                "projected" => {
                    format!("(let hh : {projected} = q2 (done ({nest})) w w in hh)")
                }
                "over-w" => {
                    let around_w = nest.replace("base", "(wy w)");
                    format!("(let hh : {over_w} = q2 (done ({around_w})) w w in hh)")
                }
                _ => format!("(q (done ({})))", nest.replace("base", "(wy w)")),
            },
            false,
            None,
        );
        for name in ["twice", "projected", "over-w"] {
            let d = decl(&pasted, name);
            assert_eq!(d.status, Status::Admitted, "{name} {depth}: {:?}", d.errors);
        }
    }
}

/// A blank that is applied, past its own context, to a nest. Its type is had by putting the nest into a codomain, a pass that goes by the tree. So all that a blank is applied
/// to is measured first, and this blank is left as it is, at no cost: the same text with the blank at one place takes as many steps but for a few. A blank of another hole of the
/// declaration is bound as ever.
#[test]
fn a_blank_that_is_applied_to_something_large_is_left() {
    let nest = nest(16);
    let text = |uses: &str| {
        format!(
            "{NEST}
data Q : One → Type 0 where
  q : (o : One) → Q o

data R : One → ℕ → Type 0 where
  r : (x : One) (y : ℕ) → R x y

data Q1f : (o : One) → ((y : ℕ) → R o y) → Type 0 where
  q1f : (o : One) (g : (y : ℕ) → R o y) → Q1f o g

data Q2f : (o : One) → ((y : ℕ) → R o y) → ((y : ℕ) → R o y) → Type 0 where
  q2f : (o : One) (g h : (y : ℕ) → R o y) → Q2f o g h

use1f : {{o : One}} → (f : (x : One) → (y : ℕ) → R x y) → Q o → Q1f o (f o) → One
use1f _ _ _ = one

use2f : {{o : One}} → (f : (x : One) → (y : ℕ) → R x y) → Q o → Q2f o (f o) (f o) → One
use2f _ _ _ = one

use-b : (b : ℕ) → Two b b → One
use-b _ _ = one

both : One → One → One
both _ _ = one

a : ℕ → One
a w = both ({uses} _ (q (done ({nest}))) ?) (use-b _ ?)
"
        )
    };
    let (once, twice) = (check(&text("use1f"), true), check(&text("use2f"), true));
    let goals = &decl(&twice, "a").goals;
    let shown = |k: usize| goals[k].goal.as_ref().expect("a type").glued.clone();
    assert!(
        shown(0).starts_with("Q2f (done (step (") && !shown(0).contains("let b"),
        "{}",
        shown(0)
    );
    assert!(
        shown(1).starts_with("let b : ℕ = ?") && shown(1).ends_with(" w in Two b b"),
        "{}",
        shown(1)
    );
    let steps = |c: &Checked| decl(c, "a").steps.elaboration;
    assert!(
        steps(&twice) < steps(&once) + 1_000,
        "{} {}",
        steps(&twice),
        steps(&once)
    );
}

/// A goal whose tree is within the bound is gone through whole, however often the walks look at a blank's own nodes. Here the blank stands at thousands of places, under the
/// `let`s by which the goal's sharing is shown, so each place is lowered to the root. Bound, the text is short. Unbound, each place keeps its implicit
/// arguments written, and the text is cut.
#[test]
fn a_goal_within_the_bound_is_gone_through_whole() {
    let around_b = nest(7).replace("base", "(wy b)");
    let c = check(
        &format!(
            "{NEST}
data Q : One → Type 0 where
  q : (o : One) → Q o

data Q2 : One → ℕ → ℕ → Type 0 where
  q2 : (o : One) (m n : ℕ) → Q2 o m n

wy : (n : ℕ) → Way n (tag n)
wy n = more zero (tag zero) base n (tag n)

pr : One → One → One
pr _ _ = one

use3 : (o : ℕ → One) → (b : ℕ) → Q (o b) → Q2 (o b) b b → One
use3 _ _ _ _ = one

a : ℕ → One
a w = use3 (λ b. pr (done ({around_b})) (pr (done ({around_b})) (pr (done ({around_b})) (pr (done ({around_b})) one)))) _ (q _) ?
"
        ),
        true,
    );
    let shown = stated(&c, "a");
    assert!(
        shown.starts_with("let b : ℕ = ?") && shown.ends_with(" b b"),
        "{}",
        shown.len()
    );
    assert!(!shown.contains('…'), "{}", shown.len());
}

/// The bound itself, set low by a test's hook, so that these small trees are past it. To find the two places of the blank in `Two (?0 k) (?0 k)` the first walk enters four nodes:
/// two applications and the blank twice. With a bound of 3 it gives out. With 4 it ends, and leaves no room for the type of the `let`. With 5 the blank is bound.
#[test]
fn a_walk_that_would_enter_more_than_its_bound_binds_nothing() {
    let shown = |most: u64| {
        let text = "use-b : (b : ℕ) → Two b b → ℕ\nuse-b b w = b\n\ntwice : (k : ℕ) → ℕ\ntwice k = use-b _ ?\n";
        stated(&check_under_the_bound(text, true, Some(most)), "twice")
    };
    assert_eq!(shown(3), "Two (?1 k) (?1 k)");
    assert_eq!(shown(4), "Two (?1 k) (?1 k)");
    assert_eq!(shown(5), "let b : ℕ = ?1 k in Two b b");
}

/// The goals of one declaration whose trees are past the bound share one grant, of four times the bound. With the bound at 5 the first of these eight goals spends it, or nearly.
/// The last is left as it is. Under the rule's own bound their trees are within it, and each is bound.
#[test]
fn the_goals_past_the_bound_share_one_grant() {
    let holes = (0..7).fold("(use-b _ ?)".to_string(), |rest, _| {
        format!("(plus (use-b _ ?) {rest})")
    });
    let text = format!(
        "use-b : (b : ℕ) → Two b b → ℕ\nuse-b b w = b\n\nmany : (k : ℕ) → ℕ\nmany k = {holes}\n"
    );
    let shown = |most: Option<u64>| -> Vec<String> {
        let c = check_under_the_bound(&text, true, most);
        (decl(&c, "many").goals.iter())
            .map(|g| g.goal.as_ref().expect("a type").glued.clone())
            .collect()
    };
    let low = shown(Some(5));
    assert_eq!(low.len(), 8);
    assert_eq!(low[0], "let b : ℕ = ?8 k in Two b b");
    // (each hole takes a number too)
    assert_eq!(low[7], "Two (?15 k) (?15 k)");
    assert!(
        shown(None)
            .iter()
            .all(|goal| goal.starts_with("let b : ℕ = ?"))
    );
}

/// A line's value whose tree is past the bound is left, and spends nothing of the grant. `v`, some `3 ^ 11` nodes with a blank in each, is a line of all five goals, whose own types are past
/// the bound too. If the rule went into it, it would give out at each goal, the grant would be spent after four, and the fifth goal would show `(?N k).0` twice.
#[test]
fn a_value_past_the_bound_spends_nothing_of_the_grant() {
    let c = check(
        "\
data Tag : ℕ → Type 0 where
  tag : (n : ℕ) → Tag n

data One : Type 0 where
  one : One

data Way : (n : ℕ) → Tag n → Type 0 where
  base : Way zero (tag zero)
  base2 : (n : ℕ) → Way n (tag n)
  more : (n : ℕ) (t : Tag n) → Way n t → (k : ℕ) (u : Tag k) → Way k u

done : {n : ℕ} {t : Tag n} → Way n t → One
done _ = one

mod _ {n : ℕ} {t : Tag n} (w : Way n t) where
  up : ℕ
  up = suc n

  upt : Tag up
  upt = tag up

  step : Way up upt
  step = more n t w up upt

data Q : One → Type 0 where
  q : (o : One) → Q o

data Q2 : One → ℕ → ℕ → Type 0 where
  q2 : (o : One) (m n : ℕ) → Q2 o m n

pr : One → One → One
pr _ _ = one

usef : {o : One} → (p : ℕ × ℕ) → Q o → (Q2 o p.0 p.0 → One) → One
usef p x f = one

ga : (k : ℕ) → One
ga k = let v = done (step (step (step (step (step (step (step (step (step (step (step (base2 _)))))))))))) in pr (usef _ (q (done (step (step (step (step (step (step (step (step (step (base)))))))))))) ?) (pr (usef _ (q (done (step (step (step (step (step (step (step (step (step (base)))))))))))) ?) (pr (usef _ (q (done (step (step (step (step (step (step (step (step (step (base)))))))))))) ?) (pr (usef _ (q (done (step (step (step (step (step (step (step (step (step (base)))))))))))) ?) (pr (usef _ (q (done (step (step (step (step (step (step (step (step (step (base)))))))))))) ?) (one)))))
",
        true,
    );
    let goals = &decl(&c, "ga").goals;
    assert_eq!(goals.len(), 5);
    for goal in goals {
        let shown = &goal.goal.as_ref().expect("a type").glued;
        assert!(shown.starts_with("let b : ℕ = (?"), "{shown}");
    }
}

/// What the goals past the bound can add to a declaration's steps is bounded, however many they are. The bound is set to 2,000 here, so the grant is 8,000. Each of twenty goals
/// holds four blanks of one metavariable, each at two places. The metavariable's type holds a nest of some 800 nodes, which is gone through for each blank's type, though that type
/// is `ℕ`: eighty times, were it not for the grant. (With the grant `twice` takes some 11,000 steps more than `once`. Without it, 100,000.) `once` is the same text with each blank at one place, of which the rule asks nothing. The small goal at the end is within the
/// bound, and is bound whatever the others have spent.
#[test]
fn many_goals_past_the_bound_add_a_bounded_number_of_steps() {
    let nest = nest(4);
    let text = |places: usize| {
        let shown = (0..4).rev().fold("one".to_string(), |rest, k| {
            (0..places).fold(rest, |rest, _| format!("pr (c (h x{k})) ({rest})"))
        });
        let holes = (0..20).fold("(usep _ (q one) ?)".to_string(), |rest, _| {
            format!("(pr (use-k _ (q (done ({nest}))) ?) {rest})")
        });
        format!(
            "{NEST}
data Q : One → Type 0 where
  q : (o : One) → Q o

data Q2 : One → ℕ → ℕ → Type 0 where
  q2 : (o : One) (m n : ℕ) → Q2 o m n

data Qk : One → Type 0 where
  qk : (o : One) → Qk o

pr : One → One → One
pr _ _ = one

c : ℕ → One
c _ = one

usep : {{o : One}} → (p : ℕ × ℕ) → Q o → Q2 o p.0 p.0 → One
usep _ _ _ = one

use-k : {{o : One}} → (h : Qk o → ℕ) → Q o → ((x0 x1 x2 x3 : Qk o) → Q ({shown})) → One
use-k _ _ _ = one

a : ℕ → One
a w = {holes}
"
        )
    };
    let (once, twice) = (
        check_under_the_bound(&text(1), true, Some(2_000)),
        check_under_the_bound(&text(2), true, Some(2_000)),
    );
    let steps = |c: &Checked| decl(c, "a").steps.elaboration;
    assert!(
        steps(&twice) < steps(&once) + 40_000,
        "{} {}",
        steps(&twice),
        steps(&once)
    );
    let last = decl(&twice, "a").goals.last().expect("a goal");
    let last = &last.goal.as_ref().expect("a type").glued;
    assert!(
        last.starts_with("let b : ℕ = (?") && last.ends_with(" w).0 in Q2 one b b"),
        "{last}"
    );
}

/// The second walk has the bound to itself, and enters more than the first: a `let` at the root moves `w`, which every level of this nest names. With a bound of 5 the first walk
/// ends and the type has its room, and the second walk gives out. What it has built is dropped.
#[test]
fn a_second_walk_that_gives_out_binds_nothing() {
    let c = beside_a_nest_with(3, &|_| "?".to_string(), true, Some(5));
    let shown = stated(&c, "over-w");
    assert!(
        shown.starts_with("Q2 (done (step (") && shown.ends_with(" (?1 w) (?1 w)"),
        "{shown}"
    );
    assert!(
        stated(&beside_a_nest(3), "over-w").starts_with("let b : ℕ = ?1 w in Q2 (done (step (")
    );
}

/// A blank at many places is bound: over its variable the implicit arguments are left out, and the text is short. At depth 24 the blank
/// stands at `3 ^ 24` places of the tree, and the walk goes by the graph.
#[test]
fn a_blank_at_more_places_than_a_walk_could_enter_is_bound() {
    let shown = stated(&beside_a_nest(3), "inner");
    assert!(shown.starts_with("let b : ℕ = ?"), "{shown}");
    assert!(
        shown.ends_with(" w in Q (done (step (step (step (wy b)))))"),
        "{shown}"
    );
    let shown = stated(&beside_a_nest(24), "inner");
    assert!(
        shown.starts_with("let b : ℕ = ?") && shown.len() < 300,
        "{shown}"
    );
}

/// To lay a `let` at the root moves every variable of the goal. A part that names none is not walked for that, however large its tree is: here
/// more than 20,000 nodes.
#[test]
fn a_closed_part_is_not_walked_again() {
    let c = beside_a_nest(7);
    let shown = stated(&c, "twice");
    assert!(shown.starts_with("let b : ℕ = ?1 w in Q2 (done (step (") && shown.ends_with(" b b"));
    let steps = |name: &str| decl(&c, name).steps.elaboration;
    assert!(
        steps("twice") < steps("once") + 1_000,
        "{} {}",
        steps("twice"),
        steps("once")
    );
}

/// The types of a goal's `let`s have one budget between them. Here the blank that stands twice has a type of some 22,000 nodes, which holds a blank whose type has
/// some 29,000, and the goal has taken 22,000 of the 65,536: each type fits in what is left, and the two together do not. So the type is left to antt.
#[test]
fn the_types_of_the_lets_share_one_budget() {
    let (seven, six) = (nest(7), nest(6));
    let c = check(
        &format!(
            "{NEST}
data D2 {{A : Type 0}} : A → A → Type 0 where
  d2 : (x y : A) → D2 x y

data C : One → One → Type 0 where
  cc : (o p : One) → C o p

data B : (o : One) → C (done ({seven})) (done ({six})) → Type 0 where
  bb : (o : One) (c : C (done ({seven})) (done ({six}))) → B o c

use3 : (c : C (done ({seven})) (done ({six}))) → (b : B (done ({seven})) c) → D2 b b → ℕ
use3 c b w = zero

t : (k : ℕ) → ℕ
t k = use3 _ _ ?
"
        ),
        true,
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::HasHoles,
        "{:?}",
        decl(&c, "t").errors
    );
    let shown = stated(&c, "t");
    assert!(shown.starts_with("let b : _ = ?2 k in D2 {A = B (done (") && shown.ends_with(" b b"));
}

/// The case of an `elim` is a run of λs, one for each field and each hypothesis, written or not. A blank that names the first of them is bound beneath the whole
/// run. With the `let` inside the run the printer would not know the case, and would write the eliminator in the kernel's form.
#[test]
fn the_let_stands_beneath_a_whole_run_of_lambdas() {
    hold(&[
        Case {
            needs: "data QN : ℕ → Type 0 where\n  qn : (n : ℕ) → QN n\n\nuse-two : (g : ℕ → ℕ) → (n : ℕ) → QN (elim n as (λ x. ℕ) [ zero ↦ zero | suc (m → h) ↦ plus (g m) (plus (g m) h) ]) → ℕ\nuse-two g n w = zero",
            name: "two-binders",
            signature: ": (n : ℕ) → ℕ",
            sketch: "two-binders n = use-two (λ a. _) n ▢",
            shows: Shows::Goal,
            print: "QN (elim n as (λ x. ℕ) [ zero ↦ 0 | suc (m → h) ↦ let b : ℕ = ?1 n m in plus b (plus b h) ])",
            pasted: "two-binders n = use-two (λ a. _) n (let hh : ▢ = qn (elim n as (λ x. ℕ) [ zero ↦ zero | suc (m → h) ↦ plus m (plus m h) ]) in hh)",
        },
        Case {
            needs: "use-one : (g : ℕ → ℕ) → (n : ℕ) → QN (elim n as (λ x. ℕ) [ zero ↦ zero | suc m ↦ plus (g m) (g m) ]) → ℕ\nuse-one g n w = zero",
            name: "one-written-binder",
            signature: ": (n : ℕ) → ℕ",
            sketch: "one-written-binder n = use-one (λ a. _) n ▢",
            shows: Shows::Goal,
            print: "QN (elim n as (λ x. ℕ) [ zero ↦ 0 | suc m ↦ let b : ℕ = ?1 n m in plus b b ])",
            pasted: "one-written-binder n = use-one (λ a. _) n (let hh : ▢ = qn (elim n as (λ x. ℕ) [ zero ↦ zero | suc m ↦ plus m m ]) in hh)",
        },
    ]);
}

/// The printer writes an implicit argument that holds a metavariable, and leaves out one that holds a variable which the other arguments tell. Here both places of the
/// blank are such arguments. With the `let`, `let b : Type 0 = ?0 k in Two (len xs) (len xs)`, nothing would decide the blank. So
/// the `let` is left out.
#[test]
fn a_let_whose_variable_would_not_be_written_is_not_shown() {
    hold(&[
        Case {
            needs: "data Lst (A : Type 0) : Type 0 where\n  lnil : Lst A\n  lcons : A → Lst A → Lst A\n\nlen : {A : Type 0} → Lst A → ℕ\nlen lnil = zero\nlen (lcons x xs) = suc (len xs)\n\nboth-len : (k : ℕ) → (xs : Lst (F k)) → Two (len xs) (len xs)\nboth-len k xs = two (len xs) (len xs)\n\nuse-len : (A : Type 0) → ((xs : Lst A) → Two (len xs) (len xs)) → ℕ\nuse-len A f = zero",
            name: "left-out",
            signature: ": (k : ℕ) → ℕ",
            sketch: "left-out k = use-len _ (λ xs. ▢)",
            shows: Shows::Goal,
            print: "Two (len xs) (len xs)",
            pasted: "left-out k = use-len _ (λ xs. let hh : ▢ = both-len k xs in hh)",
        },
        // (the type of the `let` would bind a `b` of its own and name it, which is no use of the variable of the `let`)
        Case {
            needs: "data W (f : (b : ℕ) → F b) : Type 0 where
  w : W f

lw : {f : (b : ℕ) → F b} → W f → ℕ
lw x = zero

both-lw : (k : ℕ) → (x : W (λ c. mkF c)) → Two (lw x) (lw x)
both-lw k x = two (lw x) (lw x)

use-lw : (f : (b : ℕ) → F b) → ((x : W f) → Two (lw x) (lw x)) → ℕ
use-lw f g = zero",
            name: "a-b-of-the-type",
            signature: ": (k : ℕ) → ℕ",
            sketch: "a-b-of-the-type k = use-lw _ (λ x. ▢)",
            shows: Shows::Goal,
            print: "Two (lw x) (lw x)",
            pasted: "a-b-of-the-type k = use-lw _ (λ x. let hh : ▢ = both-lw k x in hh)",
        },
        // (the `let` would stand at the root, so the `b` that is bound beneath it has another name)
        Case {
            needs: "data W2 (f : ℕ → ℕ) : Type 0 where\n  w2 : W2 f\n\nlw2 : {f : ℕ → ℕ} → W2 f → ℕ\nlw2 x = zero\n\nlater-b : (k : ℕ) → (x : W2 (λ c. c)) → (𝕀 → Two (lw2 x) (lw2 x)) → (b : ℕ) → F b → ℕ\nlater-b k x p b y = zero\n\nuse-lw2 : (f : ℕ → ℕ) → ((x : W2 f) → (𝕀 → Two (lw2 x) (lw2 x)) → (b : ℕ) → F b → ℕ) → ℕ\nuse-lw2 f g = zero",
            name: "a_b_beneath",
            signature: ": (k : ℕ) → ℕ",
            sketch: "a_b_beneath k = use-lw2 _ (λ x. ▢)",
            shows: Shows::Goal,
            print: "(𝕀 → Two (lw2 x) (lw2 x)) → (b' : ℕ) → F b' → ℕ",
            pasted: "a_b_beneath k = use-lw2 _ (λ x. let hh : ▢ = later-b k x in hh)",
        },
    ]);
}

/// A type that holds a mark is left to antt, but not where the variable is eliminated or applied.
#[test]
fn a_type_that_holds_a_mark_is_left_to_antt() {
    let low = format!(
        "{}pub record R : Type 0 where\n  b : ℕ\n\npub seen : {{n : ℕ}} → F n → ℕ\nseen x = zero\n\n\
         pub both : (r : R) (x : F r.b) → Two (seen x) (seen x) → ℕ\nboth r x t = zero\n\n\
         pub data Fam (n : ℕ) : Type 0 where\n  fam : Fam n\n\n\
         pub taken : (r : R) (x : Fam r.b) → F (elim x as (λ _. ℕ) [ fam ↦ zero ]) → ℕ\ntaken r x t = zero\n\npub one : (r : R) → F r.b\none r = mkF r.b\n\n\
         pub called : (r : R) (g : ℕ → F r.b) → ((x : ℕ) × F (seen (g x)) × F (seen (g x))) → ℕ\ncalled r g t = zero\n",
        PRE.replace("data ", "pub data ")
    );
    let with = |body: &str| {
        let top = format!(
            "from Low use ℕ, Two, two, F, Fam, fam, R, seen, both, taken, one, called\n\nt : R → ℕ\nt r = {body}\n"
        );
        let c = super::modules::run_as(&[("Low", &low)], "Top", &top);
        decl(&c, "t").clone()
    };
    let shown = |body: &str| with(body).goals[0].goal.clone().expect("a type").glued;
    let print = shown("both r _ ?");
    assert_eq!(print, "let b : _ = ?1 r in Two (seen b) (seen b)");
    let pasted = with(&format!("both r (one r) (let h : {print} = two _ _ in h)"));
    assert_eq!(pasted.status, Status::Admitted);
    for needed in ["taken r _ ?", "called r _ ?"].map(shown) {
        assert!(!needed.contains(": _ ="), "{needed}");
    }
}

/// So is a type that holds a name which antt made.
#[test]
fn a_type_that_holds_a_made_name_is_left_to_antt() {
    hold(&[Case {
        needs: "seen : {n : ℕ} → F n → ℕ\nseen x = zero\n\nuse2 : (n : ℕ) (x : F n) → Two (seen x) (seen x) → ℕ\nuse2 n x t = zero",
        name: "made",
        signature: ": (k : ℕ) → ℕ",
        sketch: "made k = use2 (unfold plus in plus k k) _ ▢",
        shows: Shows::Goal,
        print: "let b : _ = ?1 k in Two (seen b) (seen b)",
        pasted: "made k = use2 (unfold plus in plus k k) (mkF _) (let hh : ▢ = two _ _ in hh)",
    }]);
}

/// A text with `let`s is not shown in place of the text without them if it has a mark more, or does not parse where the other does.
#[test]
fn a_text_with_lets_has_no_mark_more_and_parses() {
    let fit = |text: &str, plain: &str| {
        let stack = antt_terms::StackBudget::UNLIMITED;
        crate::session::bound_text_is_no_worse(text, plain, stack)
    };
    assert!(fit("let b : ℕ = ?0 k in Two b b", "Two (?0 k) (?0 k)"));
    // a mark that the other text lacks, and one that it has too
    let marked = "let b : ‹private lib.Low.Hid› = ?0 k in Two (seen b) (seen b)";
    assert!(!fit(marked, "Two (seen (?0 k)) (seen (?0 k))"));
    assert!(fit(
        marked,
        "Two (‹private lib.Low.f› (?0 k)) (seen (?0 k))"
    ));
    // the kernel's form of an eliminator, which does not parse
    let kernels = "QN (elim ℕ {0} (λ x. ℕ) 0 (λ m. let b : ℕ = ?0 n m in λ h. plus b b) n)";
    let surfaces = "QN (elim n as (λ x. ℕ) [ zero ↦ 0 | suc m ↦ plus (?0 n m) (?0 n m) ])";
    assert!(!fit(kernels, surfaces));
    assert!(fit(kernels, kernels));
}
