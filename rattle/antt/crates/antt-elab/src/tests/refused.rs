// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type mismatch whose two types cannot be shown computed points at the place where conversion found them different
//! (`crate::elab::refused`).

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

/// `Row b big` takes more steps to compute than a display has, so a type that holds it has no computed form to show.
const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  false true : Bool

abbrev T : Bool → Type 0
T false = ⊥
T true = Unit {0}

abbrev ten : ℕ → ℕ
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))

abbrev plus : ℕ → ℕ → ℕ
plus zero k = k
plus (suc j) k = suc (plus j k)

abbrev times : ℕ → ℕ → ℕ
times zero m = zero
times (suc n) m = plus m (times n m)

abbrev odd : ℕ → Bool → Bool
odd zero b = b
odd (suc n) false = odd n true
odd (suc n) true = odd n false

-- (`none n` gives each row a call of its own: with `zero` the rows would share their sums)
abbrev none : ℕ → ℕ
none n = zero

data Counted : ℕ → Type 0 where
  counted : (n : ℕ) → Counted n

abbrev Row : Bool → ℕ → Type 0
Row b zero = ⊥
Row b (suc n) = T (odd (times (suc n) (ten (ten (none n)))) b) × Counted (times (suc n) (ten (ten (none n)))) × Row b n

abbrev big : ℕ
big = times (ten zero) (ten zero)

data Box : ℕ → Type 0 where
  box : (n : ℕ) → Box n

data Two (A B : Type 0) : Type 0 where
  two : A → B → Two A B

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let modules = &mut MemoryModules(Default::default());
        check_with(&src, "lib.App", modules, CheckOptions::on(stack))
    })
}

/// The words of `name`'s type mismatch.
fn mismatch(c: &Checked, name: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
    e.message.to_string()
}

const SILENT: &str = "what the two types compute to is not shown";
const POINTS: &str = "compared part by part, the two types first differ ";

/// The clause that points, from [`POINTS`] on, if the message has one. Beside long types it leads.
fn points(said: &str) -> Option<&str> {
    let at = said.find(POINTS)?;
    let clause = &said[at + POINTS.len()..];
    if at == 0 {
        clause.split("; ").next()
    } else {
        Some(clause)
    }
}

/// The two types differ in one number, beside a part that cannot be computed. The pair is shown, the right way round.
#[test]
fn the_pair_at_which_conversion_refused_is_shown() {
    let c = check(
        "f : (b : Bool) → Two (Row b big) (Box zero) → Two (Row b big) (Box (suc zero))
f b x = x
",
    );
    let said = mismatch(&c, "f");
    assert!(said.contains(SILENT), "{said}");
    assert_eq!(
        points(&said),
        Some("where one has `1` (expected) and the other has `0` (found)"),
        "{said}"
    );
}

/// Long types that have no normal form within the display's steps, but can be shown computed: the pair is found in what is shown.
#[test]
fn the_pair_is_told_of_long_types_that_are_shown_with_no_normal_form() {
    let c = check(
        "abbrev Waits : Bool → ℕ → Type 0
Waits b zero = ⊥
Waits b (suc n) = T (odd (times (suc n) (ten (ten (none n)))) b) × Waits b n

f : (b : Bool) → Two (Waits b big) (Box zero) → Two (Waits b big) (Box (suc zero))
f b x = x
",
    );
    let said = mismatch(&c, "f");
    assert!(
        said.contains("differ only where one has `1` (expected) and the other has `0` (found)"),
        "{said}"
    );
}

/// A half that cites a block's `abbrev` by its twin is shown like any other. No text can name a twin, but none has to: a refusal outside
/// the block prints the `abbrev`'s body in its place.
#[test]
fn a_pair_that_cites_a_twin_is_shown() {
    let c = check(
        "mod _ (f : ℕ → ℕ) (w : Box zero) where
  abbrev wrap : ℕ → ℕ
  wrap n = f n

  lem : (b : Bool) (p : ℕ → ℕ) (n : ℕ) → Two (Row b big) (Box (p (wrap n))) → Two (Row b big) (Box (p (wrap n)))
  lem b p n x = x

t : (f : ℕ → ℕ) (w : Box zero) (b : Bool) (p q : ℕ → ℕ) (n : ℕ) → Two (Row b big) (Box (p (f n))) → Two (Row b big) (Box (q (f n)))
t f w b p q n x = lem f w b p n x
",
    );
    let said = mismatch(&c, "t");
    assert!(said.contains(SILENT), "{said}");
    assert_eq!(
        points(&said),
        Some("where one has `q (f n)` (expected) and the other has `p (f n)` (found)"),
        "{said}"
    );
}

/// Under a binder that conversion went under, and with the clause's own names for the variables of the context, not the signature's. Where a half
/// shows such a binder, which the refusal's place does not bind, the sentence says beneath what the two stand.
#[test]
fn variables_have_the_names_that_the_refusal_gives_them() {
    let c = check(
        "h : (b : Bool) (p q : ℕ) → (ℕ → Two (Row b big) (Box p)) → ℕ → Two (Row b big) (Box q)
h b q p x = x

k : (b : Bool) → ((n : ℕ) → Two (Row b big) (Box n)) → (n : ℕ) → Two (Row b big) (Box (suc n))
k b x = x
",
    );
    assert_eq!(
        points(&mismatch(&c, "h")),
        Some("where one has `p` (expected) and the other has `q` (found)")
    );
    assert_eq!(
        points(&mismatch(&c, "k")),
        Some("where, beneath `(n : ℕ)`, one has `suc n` (expected) and the other has `n` (found)")
    );
    // (and as data)
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let beneath = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
        crate::elab::error::Related::RefusedAt { beneath, .. } => Some(&**beneath),
        _ => None,
    });
    assert_eq!(beneath, Some("(n : ℕ)"));
}

/// The binders go out with the two halves among the report's terms, so that a program can paste `λ (n : ℕ) (v : Box n). suc n` at the refusal's place,
/// where `suc n` names nothing. A later binder's type is printed beneath the earlier ones. The refusal's two types stand beneath nothing.
#[test]
fn the_terms_of_the_pair_say_beneath_which_binders_they_stand() {
    let c = check(
        "k : (b : Bool) → ((n : ℕ) (v : Box n) → Two (Row b big) (Box n)) → (n : ℕ) (v : Box n) → Two (Row b big) (Box (suc n))
k b x = x
",
    );
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
    let mut o = serde_json::json!({});
    crate::report::terms_json(&mut o, &e.message);
    crate::report::beneath_json(&mut o, &e.message, &e.related);
    let said: Vec<(&str, Option<&str>)> = (o["terms"].as_array().expect("terms").iter())
        .map(|t| (t["text"].as_str().expect("text"), t["beneath"].as_str()))
        .collect();
    let beneath = Some("(n : ℕ) (v : Box n)");
    assert_eq!(said.len(), 4, "{said:?}");
    assert!(
        said[..2].iter().all(|(_, beneath)| beneath.is_none()),
        "{said:?}"
    );
    assert_eq!(said[2..], [("suc n", beneath), ("n", beneath)], "{said:?}");
}

/// A binder's type that shows a variable which the clause passes over cannot be pasted at the refusal's place. The data then has the binders' names alone, which a `λ` takes;
/// the sentence keeps the type, which tells its reader what the binder is.
#[test]
fn a_binders_type_that_shows_a_variable_which_the_clause_passes_over_is_left_out_of_the_data() {
    let c = check(
        "k : {M : Type 0} (b : Bool) → ((m : M) (n : ℕ) → Two (Row b big) (Box n)) → (m : M) (n : ℕ) → Two (Row b big) (Box (suc n))
k b x = x
",
    );
    assert_eq!(
        points(&mismatch(&c, "k")),
        Some(
            "where, beneath `(m : M) (n : ℕ)`, one has `suc n` (expected) and the other has `n` (found)"
        )
    );
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let beneath = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
        crate::elab::error::Related::RefusedAt { beneath, .. } => Some(&**beneath),
        _ => None,
    });
    assert_eq!(beneath, Some("m n"));
}

/// A variable that only the pair shows, and that the clause passes over, is listed as not in scope. A binder that the pair stands beneath is not.
#[test]
fn a_variable_that_only_the_pair_shows_is_listed_as_not_in_scope() {
    let c = check(
        "abbrev W : {M : Type 0} → M → Bool → Type 0
W {M = M} m b = (n : ℕ) → Two (Row b big) (Two M (Box n))

k : {M : Type 0} (m : M) (b : Bool) → W m b → (n : ℕ) → Two (Row b big) (Box n)
k m b x = x
",
    );
    assert_eq!(
        points(&mismatch(&c, "k")),
        Some(
            "where, beneath `(n : ℕ)`, one has `Box n` (expected) and the other has `Two M (Box n)` (found)"
        )
    );
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let listed: Vec<&str> = (d.errors.iter().flat_map(|e| &e.related))
        .filter_map(|r| match r {
            crate::elab::error::Related::NotInScope { name } => Some(&**name),
            _ => None,
        })
        .collect();
    assert_eq!(listed, ["M"]);
}

/// What stands beneath must itself be fit to paste, as the two halves are.
/// A type is spelled as the sentence spells a term: a call of an abbrev that is stuck is shown as that call, not as the raw eliminator that it computes to.
/// A name that is a reserved word is escaped, as a text writes it, and one that stands escaped already is not escaped twice.
#[test]
fn the_binders_are_spelled_as_a_text_spells_them() {
    for (binders, n, beneath) in [
        (
            "(m : ℕ) (v : T (odd m b))",
            "m",
            "(m : ℕ) (v : T (odd m b))",
        ),
        ("(m : ℕ) (v : Row b m)", "m", "(m : ℕ) (v : Row b m)"),
        ("(«in» : ℕ)", "«in»", "(«in» : ℕ)"),
        ("(«use» : ℕ)", "«use»", "(«use» : ℕ)"),
        ("(max_len : ℕ)", "max_len", "(max_len : ℕ)"),
    ] {
        let c = check(&format!(
            "k : (b : Bool) → ({binders} → Two (Row b big) (Box {n})) → {binders} → Two (Row b big) (Box (suc {n}))
k b x = x
"
        ));
        let said = format!(
            "where, beneath `{beneath}`, one has `suc {n}` (expected) and the other has `{n}` (found)"
        );
        assert_eq!(points(&mismatch(&c, "k")), Some(&*said), "{binders}");
    }
}

/// A type that cannot be pasted is not given as if it could: the binders are then their names alone, in the sentence and in the data. Such is a type that
/// holds a mark, for a name that the place cannot write or on a name that a nearer one hides, one that names a definition which antt lifted out and no
/// text can name, and one that antt does not write out. (No text here reaches the marks `x@1` and `_@0`.)
#[test]
fn a_type_that_cannot_be_pasted_leaves_the_names_alone() {
    let k = |binders: &str| {
        format!(
            "k : (b : Bool) → ({binders} → Two (Row b big) (Box n)) → {binders} → Two (Row b big) (Box (suc n))
k b x = x
"
        )
    };
    let told = |c: &Checked| {
        let d = c.decls.iter().find(|d| d.name == "k").expect("k");
        let data = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
            crate::elab::error::Related::RefusedAt { beneath, .. } => Some(beneath.clone()),
            _ => None,
        });
        (points(&mismatch(c, "k")).map(str::to_string), data)
    };
    let pair = "one has `suc n` (expected) and the other has `n` (found)";
    let alone = |names: &str| {
        (
            Some(format!("where, beneath the binders `{names}`, {pair}")),
            Some(names.to_string()),
        )
    };
    // a mark: `W3` is a public abbrev of `S`, which is private to another module. (The road that this text takes is a gap, and not the rule: the abbrev
    // stands in a module below `S`'s, and a private type of a module above is not looked at yet. When that is cured this
    // text is refused, and this part wants another road or goes.)
    let src = format!("from A.M.C use W3\n\n{PRE}{}", k("(n : ℕ) (v : W3)"));
    let c = antt_terms::with_large_stack(move |stack| {
        let m = "pub mod C\n\ndata S : Type 0 where\n  s0 : S\n";
        let below = "from A.M use S\n\nabbrev pub W3 : Type 0\nW3 = S\n";
        let files = [("A.M", m), ("A.M.C", below)].map(|(n, t)| (n.to_string(), t.to_string()));
        let modules = &mut MemoryModules(files.into_iter().collect());
        check_with(&src, "lib.App", modules, CheckOptions::on(stack))
    });
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert_eq!(told(&c), alone("n v"));
    // (In `G i m`'s record type the label `i` hides the dimension, and the type mentions `m`, which stands after it. The field's binder gives way, and that can be pasted.)
    let c = check(
        "At : 𝕀 → ℕ → Type 0
At j m = ℕ

abbrev G : 𝕀 → ℕ → Type 0
G j m = record { i : ℕ ; y : At j m }

k : (i : 𝕀) (m : ℕ) → ((r : G i m) (n : ℕ) → Two (Row true big) (Box n)) → (r : G i m) (n : ℕ) → Two (Row true big) (Box (suc n))
k i m y = y
",
    );
    let typed = "(r : record {i as i' : ℕ; y : At i m}) (n : ℕ)";
    assert_eq!(told(&c).1.as_deref(), Some(typed));
    // (so too where it hides a term)
    let c = check(
        "abbrev G : ℕ → Type 0
G n = record { x : ℕ ; y : Box n }

k : (x : ℕ) → ((r : G x) (n : ℕ) → Two (Row true big) (Box n)) → (r : G x) (n : ℕ) → Two (Row true big) (Box (suc n))
k x y = y
",
    );
    let typed = "(r : record {x as x' : ℕ; y : Box x}) (n : ℕ)";
    assert_eq!(
        told(&c),
        (
            Some(format!("where, beneath `{typed}`, {pair}")),
            Some(typed.to_string())
        )
    );
    // a lifted name: what `unfold … in` makes
    let c = check(&format!(
        "infixl 6 ◌+◌
◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

abbrev U : ℕ → Type 0
U m = unfold ◌+◌ in Box (m + zero)

{}",
        k("(n : ℕ) (v : U n)")
    ));
    assert_eq!(told(&c), alone("n v"));
    // a type that antt does not write out
    let c = check(&format!(
        "abbrev Dbl : ℕ → Type 0
Dbl zero = ℕ
Dbl (suc n) = Dbl n × Dbl n

{}",
        k("(v : Dbl big) (n : ℕ)")
    ));
    assert_eq!(told(&c), alone("v n"));
}

/// The three ways in which the binders are written otherwise than by name and type. None of them arises in `lib` or the ports, so only these texts hold
/// them. A binder that has no name and that nothing shows is written `_`. Where the types take more than the sentence has room for, the sentence has the
/// names alone, which a `λ` takes too, and the data has the types. Where a type is cut, both have the names alone.
#[test]
fn the_binders_where_a_name_or_a_type_is_wanting() {
    let beneath_of = |c: &Checked| {
        let d = c.decls.iter().find(|d| d.name == "k").expect("k");
        (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
            crate::elab::error::Related::RefusedAt { beneath, .. } => Some(beneath.clone()),
            _ => None,
        })
    };
    let pair = "one has `suc n` (expected) and the other has `n` (found)";
    // no name
    let c = check(
        "k : (b : Bool) → (Bool → (n : ℕ) → Two (Row b big) (Box n)) → Bool → (n : ℕ) → Two (Row b big) (Box (suc n))
k b x = x
",
    );
    let said = format!("where, beneath `(_ : Bool) (n : ℕ)`, {pair}");
    assert_eq!(points(&mismatch(&c, "k")), Some(&*said));
    assert_eq!(beneath_of(&c).as_deref(), Some("(_ : Bool) (n : ℕ)"));
    // a long type
    let long = format!("{}Two ℕ ℕ{}", "Two ℕ (".repeat(59), ")".repeat(59));
    let c = check(&format!(
        "k : (b : Bool) → ((w : {long}) (n : ℕ) → Two (Row b big) (Box n)) → (w : {long}) (n : ℕ) → Two (Row b big) (Box (suc n))
k b x = x
"
    ));
    let said = format!("where, beneath the binders `w n`, {pair}");
    assert_eq!(points(&mismatch(&c, "k")), Some(&*said));
    assert_eq!(beneath_of(&c), Some(format!("(w : {long}) (n : ℕ)")));
    // a type past the cap at which a print is cut
    let longer = format!("{}Two ℕ ℕ{}", "Two ℕ (".repeat(599), ")".repeat(599));
    let c = check(&format!(
        "k : (b : Bool) → ((w : {longer}) (n : ℕ) → Two (Row b big) (Box n)) → (w : {longer}) (n : ℕ) → Two (Row b big) (Box (suc n))
k b x = x
"
    ));
    let said = format!("where, beneath the binders `w n`, {pair}");
    assert_eq!(points(&mismatch(&c, "k")), Some(&*said));
    assert_eq!(beneath_of(&c).as_deref(), Some("w n"));
    // The pair is printed beside it as it is beside a short type. Where a SIDE is cut, both sides are written with nothing left out; that a binder's
    // type is cut is no ground for that: `idl {A = ℕ} n` in both, not `idl {0} {A = ℕ} n` in the second.
    for w in ["ℕ", &*longer] {
        let c = check(&format!(
            "idl {{ℓ}} : {{A : Type ℓ}} → A → A
idl a = a

k : (b : Bool) → ((w : {w}) (n : ℕ) → Two (Row b big) (Box (idl n))) → (w : {w}) (n : ℕ) → Two (Row b big) (Box (suc (idl n)))
k b x = x
"
        ));
        let said = mismatch(&c, "k");
        let halves =
            "one has `suc (idl {A = ℕ} n)` (expected) and the other has `idl {A = ℕ} n` (found)";
        assert!(said.contains(halves), "{:?}", points(&said));
    }
}

/// A binder's type that begins with a bracket is written whole like any other: the binders do not fall back to their names alone. A binder that the
/// types name keeps that name though neither half shows it.
#[test]
fn the_binders_are_written_as_a_lambda_takes_them() {
    let c = check(
        "k : (b : Bool) → ((f : (m : ℕ) → Box m) (u : Bool) (n : ℕ) → Two (Row b big) (Box n)) → (f : (m : ℕ) → Box m) (u : Bool) (n : ℕ) → Two (Row b big) (Box (suc n))
k b x = x
",
    );
    assert_eq!(
        points(&mismatch(&c, "k")),
        Some(
            "where, beneath `(f : (m : ℕ) → Box m) (u : Bool) (n : ℕ)`, one has `suc n` (expected) and the other has `n` (found)"
        )
    );
}

/// What a side waits for is named, as the reader writes it.
#[test]
fn a_definition_that_a_side_waits_for_is_named() {
    let c = check(
        "one : ℕ
one = suc zero

s : (b : Bool) → Two (Row b big) (Box one) → Two (Row b big) (Box (suc zero))
s b x = x
",
    );
    assert_eq!(
        points(&mismatch(&c, "s")),
        Some(
            "where one has `1` (expected) and the other has `one` (found): the comparison waits for `one`, which does not unfold here"
        )
    );
}

/// A definition of another module that no line brings is named whole; behind `package.` where something nearer than the libraries is spelled like the first segment, as on the
/// `use` line that the term beside it supposes. (Under `use lib.Th as A` a text reads `A.C.one` through the qualifier.)
#[test]
fn a_definition_that_a_side_waits_for_is_named_behind_package_where_its_first_segment_is_hidden() {
    const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let rest = PRE.strip_prefix(NAT).expect("it begins so");
    for (header, module) in [("use lib.Th as A\n", "package.A.C"), ("", "A.C")] {
        let whole = format!("{module}.one");
        let src = format!(
            "{header}from {module} use ℕ, zero, suc\n\n{rest}s : (b : Bool) → Two (Row b big) (Box {whole}) → Two (Row b big) (Box (suc zero))\ns b x = x\n"
        );
        let c = antt_terms::with_large_stack(move |stack| {
            let files = [
                ("A.C", format!("pub {NAT}pub one : ℕ\none = suc zero\n")),
                ("lib.Th", "pub from A.C use ℕ\n".to_string()),
            ];
            let modules =
                &mut MemoryModules(files.into_iter().map(|(n, t)| (n.to_string(), t)).collect());
            check_with(&src, "lib.App", modules, CheckOptions::on(stack))
        });
        assert_eq!(
            points(&mismatch(&c, "s")),
            Some(&*format!(
                "where one has `1` (expected) and the other has `one` (found): the comparison waits for `{whole}`, which does not unfold here\n\
                 (to paste this, add: from {module} use one)"
            ))
        );
        // (and as data)
        let d = c.decls.iter().find(|d| d.name == "s").expect("s");
        let waits_for = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
            crate::elab::error::Related::RefusedAt { waits_for, .. } => Some(waits_for.clone()),
            _ => None,
        });
        assert_eq!(waits_for, Some(vec![whole]));
    }
}

/// The same goes out as data.
#[test]
fn the_pair_is_under_related_too() {
    let c = check(
        "one : ℕ
one = suc zero

s : (b : Bool) → Two (Row b big) (Box one) → Two (Row b big) (Box (suc zero))
s b x = x
",
    );
    let d = c.decls.iter().find(|d| d.name == "s").expect("s");
    let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
    let found = e.related.iter().find_map(|r| match r {
        crate::elab::error::Related::RefusedAt {
            sides, waits_for, ..
        } => {
            let sides = sides.as_ref().expect("a pair that can be read");
            let halves = sides
                .each_ref()
                .map(|(is, half)| format!("{is}: {}", &*half.print()));
            Some((halves, waits_for.clone()))
        }
        _ => None,
    });
    assert_eq!(
        found,
        Some((
            ["expected: 1".to_string(), "found: one".to_string()],
            vec!["one".to_string()]
        ))
    );
}

/// While anything of the declaration is open, "different" may only mean "not yet known": nothing is said. Here it is a hole that has
/// nothing to do with the two types; conversion reads more than them, so the test is not finer.
#[test]
fn nothing_is_said_while_something_is_open() {
    let c = check(
        "o : (b : Bool) → Two (Row b big) (Box zero) → Two ℕ (Two (Row b big) (Box (suc zero)))
o b x = two ? x
",
    );
    let said = mismatch(&c, "o");
    assert!(said.contains(SILENT), "{said}");
    assert_eq!(points(&said), None, "{said}");
}

/// Two functions that wait on one variable are compared by the code that they were compiled to: parameters, motives and cases. The two
/// first differ in a case, `zero` against `n`, which no author wrote. Nothing of it is shown. What such a computation waits for is said, if
/// that is a definition.
#[test]
fn the_code_of_two_eliminations_that_wait_is_not_shown() {
    let c = check(
        "abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

e : (b : Bool) (n : ℕ) → Two (Row b big) (Box (double n)) → Two (Row b big) (Box (plus n n))
e b n x = x

shut : ℕ
shut = zero

w : (b : Bool) → Two (Row b big) (Box (double shut)) → Two (Row b big) (Box (plus shut shut))
w b x = x
",
    );
    let said = mismatch(&c, "e");
    assert!(said.contains(SILENT), "{said}");
    assert_eq!(points(&said), None, "{said}");
    assert_eq!(
        points(&mismatch(&c, "w")),
        Some("at a computation that waits for `shut`, which does not unfold here")
    );
}

/// The same where the first difference in that code can be read, and would be shown: two motives, `ℕ → ℕ` and `List`.
#[test]
fn a_motive_is_not_shown() {
    let c = check(
        "data List : Type 0 where
  nil : List
  cons : ℕ → List → List

abbrev app : List → List → List
app nil ys = ys
app (cons x xs) ys = cons x (app xs ys)

abbrev map : (ℕ → ℕ) → List → List
map f nil = nil
map f (cons x xs) = cons (f x) (map f xs)

data BoxL : List → Type 0 where
  boxL : (l : List) → BoxL l

m : (b : Bool) (f : ℕ → ℕ) (xs ys : List) → Two (Row b big) (BoxL (map f (app xs ys)))
  → Two (Row b big) (BoxL (app (map f xs) (map f ys)))
m b f xs ys x = x
",
    );
    let said = mismatch(&c, "m");
    assert!(said.contains(SILENT), "{said}");
    assert_eq!(points(&said), None, "{said}");
}

/// Where the two types differ at their heads, the pair would be the two types over again.
#[test]
fn the_two_types_are_not_shown_again() {
    let c = check(
        "data Other (A B : Type 0) : Type 0 where
  other : A → B → Other A B

r : (b : Bool) → Two (Row b big) ℕ → Other (Row b big) ℕ
r b x = x
",
    );
    let said = mismatch(&c, "r");
    assert!(said.contains(SILENT), "{said}");
    assert_eq!(points(&said), None, "{said}");
}

/// An argument that a definition drops is compared in an optimistic attempt, which is no necessary part of the comparison. What differs there is
/// passed over, also two eliminations that wait.
#[test]
fn what_differs_in_an_attempt_is_passed_over() {
    let c = check(
        "abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

abbrev K : ℕ → ℕ → ℕ
K dropped kept = kept

a : (b : Bool) (n : ℕ) → Two (Row b big) (Two (Box (K (double n) zero)) (Box zero))
  → Two (Row b big) (Two (Box (K (plus n n) zero)) (Box (suc zero)))
a b n x = x
",
    );
    assert_eq!(
        points(&mismatch(&c, "a")),
        Some("where one has `1` (expected) and the other has `0` (found)")
    );
}

/// Two projections differ on sight, after the arguments before them were staged, and those hold. So the judgment that does not hold is not the
/// last that the handler was consulted on.
#[test]
fn a_refusal_that_was_met_after_other_judgments_were_staged_is_found() {
    let c = check(
        "q : (b : Bool) (p : ℕ → ℕ × ℕ) → Two (Row b big) (Box (p (plus zero zero)).0) → Two (Row b big) (Box (p zero).1)
q b p x = x
",
    );
    assert_eq!(
        points(&mismatch(&c, "q")),
        Some("where one has `(p 0).1` (expected) and the other has `(p (plus 0 0)).0` (found)")
    );
}

/// The other silent clause: the two computed texts agree for as many bytes as are printed. (They differ in two pairs, so the one
/// pair is not there to be told.)
#[test]
fn two_computed_texts_that_agree_as_far_as_they_are_printed_get_the_clause() {
    let c = check(
        "abbrev Nest : ℕ → Type 0 → Type 0
Nest zero X = X
Nest (suc n) X = Two ℕ (Nest n X)

abbrev deep : ℕ
deep = times (ten (ten zero)) (ten (ten (ten zero)))

i : Nest deep (Two (Box zero) (Box zero)) → Nest deep (Two (Box (suc zero)) (Box (suc (suc zero))))
i x = x
",
    );
    let said = mismatch(&c, "i");
    assert!(
        said.contains("bytes of the two types are identical"),
        "{said}"
    );
    assert_eq!(
        points(&said),
        Some("where one has `1` (expected) and the other has `0` (found)"),
        "{said}"
    );
}

/// A mismatch whose computed forms are shown is run once, and says what it said.
#[test]
fn a_mismatch_that_shows_what_its_types_compute_to_is_left_alone() {
    let c = check(
        "p : Box zero → Box (suc zero)
p x = x
",
    );
    let said = mismatch(&c, "p");
    assert!(!said.contains(SILENT) && points(&said).is_none(), "{said}");
}

/// Of two types of paths the ends are compared, so a refused `refl` is pointed at too. Where nothing on the way waits for a definition, no `unfolding` line is advised or tried; where something does, it is.
#[test]
fn a_refused_refl_is_pointed_at_by_its_ends() {
    let c = check(
        "abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path A a a
refl {a = a} = λ _. a

shut : ℕ → ℕ
shut n = n

abbrev Both : ℕ → Bool → ℕ → Type 0
Both n b m = Two (Box n) (Two (Row b big) (Box (shut m)))

apart : (b : Bool) (m : ℕ) → Path (Type 0) (Both 0 b m) (Both 1 b m)
apart b m = refl

waits : (b : Bool) (m : ℕ) → Path (Type 0) (Both m b m) (Both (shut m) b m)
waits b m = refl

One : Type 0
One = Unit {0}

by-eta : (b : Bool) (P : One → Type 0) (x y : One) → Path (Type 0) (Two (P x) (Two One (Row b big))) (Two (P y) (Two One (Row b big)))
by-eta b P x y = refl

three : ℕ → ℕ
three n = 3

both : (b : Bool) {n : ℕ} → Box (three n) → Path (Type 0) (Two (Row b big) (Two (Box (three 5)) (Box n))) (Two (Row b big) (Two (Box (three 5)) (Box 1))) → ℕ
both b x e = zero

solved : (b : Bool) → Box (three 0) → ℕ
solved b x = both b x refl
",
    );
    let said = mismatch(&c, "apart");
    let pair = "where one has `1` (expected) and the other has `0` (found)";
    assert_eq!(points(&said), Some(pair), "{said}");
    let tried = |name| {
        let d = c.decls.iter().find(|d| d.name == name).expect("reported");
        d.unfolding_help.is_some()
    };
    assert!(!said.contains("unfolding") && !tried("apart"), "{said}");
    let said = mismatch(&c, "waits");
    assert!(
        said.contains("waits for `shut`") && tried("waits"),
        "{said}"
    );
    // (nor where a shut type may have one element, or a blank was solved beneath a shut call)
    for name in ["by-eta", "solved"] {
        assert!(tried(name), "{}", mismatch(&c, name));
    }
}

/// The second side of a refused `refl` is put together from the first, and two sides that are cut are printed again without being computed again.
#[test]
fn the_normal_forms_of_a_refused_refl_take_one_task() {
    let src = format!(
        "{PRE}abbrev refl {{ℓ}} : {{A : Type ℓ}} {{a : A}} → Path A a a\nrefl {{a = a}} = λ _. a\n\n\
         abbrev up : ℕ → ℕ → ℕ\nup zero k = k\nup (suc n) k = suc (up n k)\n\nt : (k : ℕ) → Path ℕ (up 900 k) (up 900 (suc k))\nt k = refl\n"
    );
    let (c, begun) = antt_terms::with_large_stack(move |stack| {
        let modules = &mut MemoryModules(Default::default());
        let c = check_with(&src, "lib.App", modules, CheckOptions::on(stack));
        (c, crate::session::NORMAL_FORMS_BEGUN.get())
    });
    let said = mismatch(&c, "t");
    let pair = "where one has `suc k` (expected) and the other has `k` (found)";
    assert!(said.contains(pair), "{said}");
    assert_eq!(begun, 1);
    // (not where the ends differ in a binder's name, which the print shows)
    let c = check(
        "abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path A a a\nrefl {a = a} = λ _. a\n\n\
         t : Path (ℕ → ℕ) (λ a. plus 1 a) (λ a. a)\nt = refl {A = ℕ → ℕ} {a = λ z. plus 1 z}\n",
    );
    assert!(mismatch(&c, "t").contains("(λ z. suc z) (λ z. suc z)`"));
}
