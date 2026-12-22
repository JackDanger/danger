// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a newcomer meets in the first hour, and what antt then says: advice that can be written as it stands, a definition with holes that
//! does not compute, a hole with no type, and an `elim` on a term that is no variable.

use crate::session::{
    CheckOptions, Checked, DeclReport, MemoryModules, Status, check_file_with, check_with,
};

const PRE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl : {A : Type 0} {a : A} → a ≡ a
refl {a = a} = λ i. a

half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

pick : ℕ → ℕ
pick n = elim (half n) [ zero ↦ zero | suc k ↦ n ]

record Lift {ℓ κ} (A : Type ℓ) : Type (ℓ ⊔ κ) where
  lower : A

ph {ℓ κ} : {A : Type ℓ} → A → ℕ
ph a = zero

ph2 {ℓ κ} : {A : Type κ} → A → ℕ
ph2 a = zero

same : {A : Type 0} → A → A → ℕ
same a b = zero

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        check_file_with(
            &src,
            CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            },
        )
    })
}

/// [`check`] of `text` by itself, with nothing put in front of it; `steps`: the step limit, if not the default.
fn check_alone(text: &str, steps: Option<u64>) -> Checked {
    let src = text.to_string();
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        let limits = steps.map_or(limits, |steps| limits.with_max_steps(steps));
        check_file_with(
            &src,
            CheckOptions {
                allow_holes: true,
                ..CheckOptions::under(limits)
            },
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

fn refusal(d: &DeclReport) -> String {
    let words = d.errors.iter().map(|e| e.words().into_owned());
    words.collect::<Vec<_>>().join("\n")
}

/// The advice for a shared or hidden constructor passes when followed. An index that names a dimension is told why it is refused.
#[test]
fn a_shared_or_hidden_constructor_is_told_a_way_that_passes() {
    let fin = "data Fin : ℕ → Type 0 where\n  zero : {n : ℕ} → Fin (suc n)\n  suc : {n : ℕ} → Fin n → Fin (suc n)\n\n";
    let word = "infixr 15 while◌go◌\nwhile◌go◌ : ℕ → ℕ → ℕ\nwhile◌go◌ a b = a\n\ndata Ok : ℕ → Type 0 where\n  while : {n : ℕ} → Ok n\n\n";
    let ring = "data S : Type 0 where\n  b : S\n  l : b ≡ b\n\n";
    for (above, wrong, told, right) in [
        (
            fin,
            "t : (i : Fin zero) → suc i ≡ suc i\nt i = refl",
            "write it with its data type in front, `Fin.suc` or `ℕ.suc`, and its arguments after",
            "t : (i : Fin zero) → Fin.suc i ≡ suc i\nt i = refl",
        ),
        (
            fin,
            "t : Fin (suc zero)\nt = ℕ.zero",
            "write `Fin.zero` for the one that `Fin` has",
            "t : Fin (suc zero)\nt = Fin.zero",
        ),
        (
            word,
            "t : Ok zero\nt = while {n = zero}",
            "write `(while)`",
            "t : Ok zero\nt = (while) {n = zero}",
        ),
        (
            ring,
            "data t : S → Type 0 where\n  a : t b\n  p : (i : 𝕀) → t (l i) [ i = 0 ↦ a | i = 1 ↦ a ]",
            "write an `fcoe` along the path in a face",
            "data t : S → Type 0 where\n  a : t b\n  p : Path (t b) (fcoe 0 1 (i. t (l i)) a) a",
        ),
    ] {
        let said = refusal(decl(&check(&format!("{above}{wrong}\n")), "t"));
        assert!(said.contains(told), "{wrong}: {said}");
        let c = check(&format!("{above}{right}\n"));
        assert_eq!(decl(&c, "t").status, Status::Admitted, "{right}");
    }
    let said = refusal(decl(&check("t : ℕ\nt = half ({n = zero})\n"), "t"));
    assert!(!said.contains("part of an operator"), "{said}");
}

/// No walk doubles at each level of a nest of binder groups.
#[test]
fn a_nest_of_binder_groups_costs_its_text() {
    super::growth::grows_less_than(3, [30, 60], Status::Admitted, |n| {
        let (opens, closes) = ("(a b : ".repeat(n), ") → Type 0".repeat(n));
        format!("f : Type 1\nf = {opens}Type 0{closes}\n")
    });
}

/// What a writer from Agda is told when a shared constructor's name stands in a boundary, when a comma ends a λ, and when a mismatch is stuck on a refused definition.
#[test]
fn shared_constructors_and_commas_are_told_what_to_write() {
    for (text, name, says) in [
        (
            "data C : Type 0 where\n  zero : C\n  pt : ℕ → C\n  eq : pt zero ≡ zero\n",
            "C",
            "if another type's constructor is meant, write `ℕ.zero`",
        ),
        (
            "t : ℕ → ℕ × ℕ\nt = (λ x. x, x)\n",
            "t",
            "a comma ends the λ or `let` that binds it",
        ),
        (
            "t : ℕ → ℕ × ℕ\nt = (λ x. x, zero)\n",
            "t",
            "a comma ends a λ: if a tuple under it is meant, write `λ x. (a, b)`",
        ),
    ] {
        let said = refusal(decl(&check(text), name));
        assert!(said.contains(says), "{said}");
    }
    for text in [
        "t : ℕ\nt = (λ x. x, zero)\n",
        "t : ℕ → ℕ × ℕ\nt = ((λ x. x), zero)\n",
        "t : (ℕ → ℕ) × ℕ\nt = let f : ℕ → ℕ = λ y. y in (λ x. x, y)\n",
    ] {
        let said = refusal(decl(&check(text), "t"));
        assert!(!said.is_empty() && !said.contains("a comma ends"), "{said}");
    }
    let c = check("data C : Type 0 where\n  zero : C\n  pt : ℕ → C\n  eq : pt ℕ.zero ≡ zero\n");
    assert_eq!(refusal(decl(&c, "C")), "");
    // (a mismatch that is stuck on a refused definition begins with that)
    let c = check("abbrev p : ℕ → ℕ\np zero = zero\n\nt : p zero ≡ zero\nt = refl\n");
    let lines = decl(&c, "t").errors[0].lines(0);
    assert!(lines[0].starts_with("`p` stands by its signature alone, since it was refused"));
    // (a name of the prelude's is hidden by a constructor of that name, and is not shared)
    let c = check("data V : Type 0 where\n  tt : Id (Unit {0}) tt tt → V\n");
    assert!(refusal(decl(&c, "V")).contains("is not in scope in its own type"));
}

/// Before a projection the edit stands in brackets, since `both {A = ℕ}.0` is refused.
#[test]
fn the_advice_before_a_projection_can_be_written_as_it_stands() {
    let both = "both {ℓ} : {A : Type ℓ} → (A → A) × (A → A)\nboth = (λ x. x, λ x. x)\n\nk {ℓ} : {C : Type ℓ} → C → ℕ\nk c = zero\n\nup : ℕ\n";
    let c = check(&format!("{both}up = k both.0\n"));
    let edits = (decl(&c, "up").obligations.iter()).flat_map(|o| &o.decided_by);
    let edits: Vec<&str> = edits.map(|e| e.edit.as_str()).collect();
    assert_eq!(edits, ["(both {A = ▢})", "k { ▢ }"]);
    let c = check(&format!("{both}up = k (both {{A = ℕ}}).0\n"));
    assert_eq!(decl(&c, "up").status, Status::Admitted);
    let first = "first : {A : Type 0} → A × A\nfirst = ?\n\nup : ℕ\nup = first.0 zero\n";
    let said = refusal(decl(&check(first), "up"));
    assert!(
        said.contains("as `first {A = …}`, in brackets before the projection"),
        "{said}"
    );
}

/// A projection that was meant of a call is told where the brackets go.
#[test]
fn a_projection_that_was_meant_of_a_call_is_told_its_brackets() {
    let pairs = "one : ℕ → ℕ × ℕ\none n = (n, n)\n\ntwo : ℕ → ℕ → ℕ × ℕ\ntwo m n = (m, n)\n\nnone : ℕ → ℕ\nnone n = n\n\nup : ℕ → ℕ\n";
    for (body, said) in [
        ("one n.0", "write `(one n).0`"),
        ("two n n.1", "write `(two n n).1`"),
        ("two.0 n n", "put the call in brackets: `(two …).0`"),
        // (nothing where the brackets would not mend it)
        ("none n.0", ""),
        ("none.0 n", ""),
        ("two n.0 n", ""),
        ("one n.5", ""),
        ("one (n).0", ""),
    ] {
        let words = refusal(decl(&check(&format!("{pairs}up n = {body}\n")), "up"));
        let hint = words.split_once(" — ").map_or("", |(_, hint)| hint);
        assert!(
            hint.ends_with(said) && said.is_empty() == hint.is_empty(),
            "{words}"
        );
    }
}

/// The edit for a level argument that is not determined is the whole list, since level arguments are written all or none: what is
/// known stands in it, and with the blank filled it is admitted.
#[test]
fn the_advice_for_a_level_can_be_written_as_it_stands() {
    let c = check("up : Lift ℕ\nup = record { lower = zero }\n");
    let edits: Vec<&str> = (decl(&c, "up").obligations.iter())
        .flat_map(|o| &o.decided_by)
        .map(|e| e.edit.as_str())
        .collect();
    assert_eq!(edits, ["Lift {0, ▢}"]);
    let c = check("up : Lift {0, 1} ℕ\nup = record { lower = zero }\n");
    assert_eq!(decl(&c, "up").status, Status::Admitted);
    // (a level parameter of the declaration by its name)
    let c = check("up {μ} : (A : Type μ) → A → Lift A\nup A a = record { lower = a }\n");
    let edits: Vec<&str> = (decl(&c, "up").obligations.iter())
        .flat_map(|o| &o.decided_by)
        .map(|e| e.edit.as_str())
        .collect();
    assert_eq!(edits, ["Lift {μ, ▢}"]);
    // (A text that is read twice leaves its level arguments twice: an argument whose check is put off and taken up again, the
    // branches of a disjunction. The list is one reading's.)
    for text in [
        "up : ℕ → ℕ\nup n = same (elim (ph n) [ zero ↦ zero | suc k ↦ zero ]) n\n",
        "up : (i j : 𝕀) → ℕ [ i = 0 ∨ j = 0 ↦ ph zero ]\nup i j = zero\n",
    ] {
        let c = check(text);
        let edits = (decl(&c, "up").obligations.iter()).flat_map(|o| &o.decided_by);
        let edits: Vec<&str> = edits.map(|e| e.edit.as_str()).collect();
        assert!(
            !edits.is_empty() && edits.iter().all(|e| *e == "ph {0, ▢}"),
            "{text}{edits:?}"
        );
    }
    let c =
        check("up : ℕ → ℕ\nup n = same (elim (ph {0, 0} n) [ zero ↦ zero | suc k ↦ zero ]) n\n");
    assert_eq!(decl(&c, "up").status, Status::Admitted);
    // (Two readings' runs abut, and the open one is the run's FIRST: nothing of the earlier run's end is taken for it.)
    let sig = "up {μ} : (A : Type μ) → A → ℕ → ℕ\n";
    let c = check(&format!(
        "{sig}up A a n = same (elim (ph2 a) [ zero ↦ zero | suc k ↦ zero ]) n\n"
    ));
    let edits = (decl(&c, "up").obligations.iter()).flat_map(|o| &o.decided_by);
    let edits: Vec<&str> = edits.map(|e| e.edit.as_str()).collect();
    assert!(
        !edits.is_empty() && edits.iter().all(|e| *e == "ph2 { ▢, μ }"),
        "{edits:?}"
    );
    let c = check(&format!(
        "{sig}up A a n = same (elim (ph2 {{0, μ}} a) [ zero ↦ zero | suc k ↦ zero ]) n\n"
    ));
    assert_eq!(decl(&c, "up").status, Status::Admitted);
}

/// A definition that has holes stands by its signature alone. A refusal that shows it says so, whether or not an `unfolding` line names it.
#[test]
fn a_refusal_says_that_a_definition_with_holes_does_not_compute() {
    let says = "`m` stands by its signature alone, since it or its `mutual` block has holes, and nothing of its body computes until they are filled";
    for line in ["", "unfolding m\n"] {
        let c = check(&format!(
            "m : ℕ × ℕ\nm = (zero, ?)\n\nt : m.0 ≡ zero\n{line}t = refl\n"
        ));
        assert_eq!(decl(&c, "t").status, Status::Rejected);
        assert!(
            refusal(decl(&c, "t")).contains(says),
            "{}",
            refusal(decl(&c, "t"))
        );
    }
    // (filled, it computes under the line, and without the line the refusal speaks of the line alone)
    let c = check(
        "m : ℕ × ℕ\nm = (zero, zero)\n\nt : m.0 ≡ zero\nunfolding m\nt = refl\n\nu : m.0 ≡ zero\nu = refl\n",
    );
    assert_eq!(decl(&c, "t").status, Status::Admitted);
    let said = refusal(decl(&c, "u"));
    assert!(
        said.contains("`m` does not unfold here") && !said.contains("holes"),
        "{said}"
    );
    // (two of them)
    let c = check("a : ℕ\na = ?\n\nb : ℕ\nb = ?\n\nt : a ≡ b\nt = refl\n");
    let said = refusal(decl(&c, "t"));
    assert!(
        said.contains("`a`, `b` stand by their signatures alone"),
        "{said}"
    );
    // So too a tactic that has found nothing, once, over a hole and over a refused body; and not of a definition that it did not meet.
    for (body, since) in [("?", "it or its"), ("ℕ", "it was refused")] {
        for call in ["search", "cc e", "rw e", "simp e"] {
            let c = check(&format!(
                "abbrev up : ℕ → ℕ\nup n = {body}\n\nother : ℕ\nother = ?\n\nt : (n m : ℕ) → suc n ≡ m → up n ≡ m\nt n m e = {call}\n"
            ));
            let said = refusal(decl(&c, "t"));
            let says = format!("`up` stands by its signature alone, since {since}");
            assert_eq!(said.matches(&says).count(), 1, "{call}: {said}");
            assert!(!said.contains("`other`"), "{call}: {said}");
        }
    }
    // So too a refusal that compares nothing, and wants the type's head form.
    for text in [
        "t : F\nt = λ x. x\n",
        "t : F → ℕ\nt f = f zero\n",
        "t : F → ℕ\nt r = r.0\n",
        "t : F\nt = (zero, zero)\n",
        "t : G zero\nt = zero\n",
        "t : F\nt = 3\n",
        "t : F → ℕ\nt zero = zero\nt (suc n) = n\n",
    ] {
        let c = check(&format!(
            "abbrev F : Type 0\nF = ?\n\nabbrev G : ℕ → Type 0\nG n = F\n\n{text}"
        ));
        let said = refusal(decl(&c, "t"));
        assert!(
            said.contains("`F` stands by its signature alone"),
            "{text}{said}"
        );
    }
    let c = check("abbrev U : Type 1\nU = ?\n\nt : (A : U) → A → ℕ\nt A x = zero\n");
    let said = refusal(decl(&c, "t"));
    assert!(said.contains("`U` stands by its signature alone"), "{said}");
    // So too a boundary's refusal, which compares two values: at a path's end, at the end of a path constructor's case, where a tube
    // meets its cap, and at a cubical subtype. With the hole filled, each is admitted.
    let helper = "data W : Type 0 where\n  wr : ℕ → W\n\nabbrev unW : W → ℕ\nunW (wr m) = BODY\n\n\
                  data C : Type 0 where\n  base : C\n  loop : (i : 𝕀) → C [ i = 0 ↦ base | i = 1 ↦ base ]\n\n";
    let users = [
        "t : (m : ℕ) → unW (wr m) ≡ m\nt m = λ i. m\n",
        "t : C → ℕ\nt base = unW (wr zero)\nt (loop i) = zero\n",
        "t : (m : ℕ) → m ≡ m\nt m = λ i. hcom 0 1 m [ i = 0 ↦ _. unW (wr m) | i = 1 ↦ _. m ]\n",
        "abbrev into : (m : ℕ) → (i : 𝕀) → (ℕ [ i = 0 ↦ unW (wr m) ]) → ℕ\ninto m i x = zero\n\nt : (m : ℕ) → (i : 𝕀) → ℕ\nt m i = into m i m\n",
        // the helper reached through another definition, which the refusal shows in its place
        "abbrev g : ℕ → ℕ\ng m = unW (wr m)\n\nt : (m : ℕ) → g m ≡ m\nt m = λ i. m\n",
        // a comparison that had to wait for a blank: a tube against its cap, and a term against its cubical subtype
        "abbrev kk : ℕ → (c : ℕ) → c ≡ zero → ℕ\nkk x c e = x\n\nt : 𝕀 → ℕ\nt = λ i. let c : ℕ = _ in kk (hcom 0 1 c [ i = 0 ↦ j. unW (wr zero) ]) c refl\n",
        "abbrev kk : ℕ → (c : ℕ) → c ≡ zero → ℕ\nkk x c e = x\n\ninfix 5 ◌⊠◌\nabbrev ◌⊠◌ : (i : 𝕀) → (ℕ [ i = 0 ↦ unW (wr zero) ]) → ℕ\n◌⊠◌ = λ i n. n\n\nt : 𝕀 → ℕ\nt = λ i. let c : ℕ = _ in kk (i ⊠ c) c refl\n",
    ];
    let says = "`unW` stands by its signature alone, since it or its `mutual` block has holes, and nothing of its body computes until they are filled";
    // (and a constructor that lands at another index than the expected type's: two values again, in a `TypeMismatch`)
    let indexed = "data Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\nt : (m : ℕ) → Q (unW (wr m))\nt m = q m\n";
    let c = check(&format!("{}{indexed}", helper.replace("BODY", "?")));
    assert_eq!(decl(&c, "t").status, Status::Rejected);
    let said = refusal(decl(&c, "t"));
    assert!(
        said.contains("lands at index") && said.contains(says),
        "{said}"
    );
    let c = check(&format!("{}{indexed}", helper.replace("BODY", "m")));
    assert_eq!(decl(&c, "t").status, Status::Admitted);
    // (a helper with no arguments, of a cubical subtype, behind another definition)
    let c = check(
        "hs : ℕ [ 0 = 1 ↦ zero ]\nhs = ?\n\nabbrev g0 : ℕ\ng0 = hs\n\nt : g0 ≡ zero\nt = λ i. zero\n",
    );
    let said = refusal(decl(&c, "t"));
    assert!(
        said.contains("`hs` stands by its signature alone"),
        "{said}"
    );
    // (a helper that has no hole and merely does not unfold draws no such note)
    let shut = "unV : W → ℕ\nunV (wr m) = m\n\nabbrev g1 : ℕ → ℕ\ng1 m = unV (wr m)\n\nt : (m : ℕ) → g1 m ≡ m\nt m = λ i. m\n";
    let c = check(&format!("{}{shut}", helper.replace("BODY", "m")));
    assert_eq!(decl(&c, "t").status, Status::Rejected);
    let said = refusal(decl(&c, "t"));
    assert!(!said.contains("signature alone"), "{said}");
    for user in users {
        let c = check(&format!("{}{user}", helper.replace("BODY", "?")));
        let t = decl(&c, "t");
        assert_eq!(t.status, Status::Rejected, "{user}");
        assert_eq!(t.errors[0].kind.name(), "BoundaryMismatch", "{user}");
        assert!(refusal(t).contains(says), "{user}: {}", refusal(t));
        let c = check(&format!("{}{user}", helper.replace("BODY", "m")));
        assert_eq!(decl(&c, "t").status, Status::Admitted, "{user}");
    }
}

/// The note on a definition with holes goes by where the two sides of the failed comparison differ: it names what they are stuck on at each judgment that does not hold, down
/// to the one at which conversion answered "different". So the definition may stand further in than a side's head, behind another definition
/// that the refusal shows in its place. And where the sides differ before conversion comes to the definition, it is not named.
#[test]
fn a_refusal_names_the_definition_with_holes_that_its_sides_are_stuck_on_where_they_differ() {
    let above = "data W : Type 0 where\n  wr : ℕ → W\n\nabbrev unW : W → ℕ\nunW (wr m) = BODY\n\nabbrev g : ℕ → ℕ\ng m = unW (wr m)\n\n\
                 data Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\nabbrev kk : ℕ → (c : ℕ) → c ≡ zero → ℕ\nkk x c e = x\n\n\
                 data Q2 : ℕ → ℕ → Type 0 where\n  q2 : (a b : ℕ) → Q2 a b\n\ndata P : Type 0 where\n  mk : ℕ → ℕ → P\n\n\
                 abbrev pick2 : ℕ → ℕ\npick2 zero = suc zero\npick2 (suc n) = zero\n\n\
                 abbrev k10 : (c : ℕ) → Q (pick2 c) → c ≡ zero → ℕ\nk10 c p e = zero\n\n\
                 abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0\nFib A B f b = (a : A) × (f a ≡ b)\n\n\
                 abbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → x ≡ c)\n\n\
                 abbrev Eqv : (A B : Type 0) → Type 0\nEqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))\n\n\
                 abbrev T : 𝕀 → Type 0\nT i = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ ]\n\n";
    let says = "`unW` stands by its signature alone, since it or its `mutual` block has holes, and nothing of its body computes until they are filled";
    // the text of `t`; the kind of its refusal; whether it is admitted once the hole is filled
    let named = [
        // under a constructor, a λ and a pair, at a boundary
        (
            "t : (m : ℕ) → suc (g m) ≡ suc m\nt m = λ i. suc m\n",
            "BoundaryMismatch",
            true,
        ),
        (
            "t : ◌≡◌ {A = ℕ → ℕ} (λ n. g n) (λ n. n)\nt = λ i. λ n. n\n",
            "BoundaryMismatch",
            true,
        ),
        (
            "t : (m : ℕ) → ◌≡◌ {A = ℕ × ℕ} (g m, zero) (m, zero)\nt m = λ i. (m, zero)\n",
            "BoundaryMismatch",
            true,
        ),
        // at a constructor's index, and in two types
        (
            "t : (m : ℕ) → Q (suc (g m))\nt m = q (suc m)\n",
            "TypeMismatch",
            true,
        ),
        (
            "t : (m : ℕ) → Q m → Q (g m)\nt m x = x\n",
            "TypeMismatch",
            true,
        ),
        // the second index, while the first still waits for a blank
        (
            "abbrev k4 : (c m : ℕ) → Q2 (pick2 c) (g m) → c ≡ zero → ℕ\nk4 c m x e = zero\n\nt : (m : ℕ) → ℕ\nt m = let c : ℕ = _ in k4 c m (q2 (suc zero) m) refl\n",
            "TypeMismatch",
            true,
        ),
        // It goes by the first judgment that does not hold: the second fields differ too, so filling the hole does not mend this one.
        (
            "t : (m : ℕ) → mk (g m) zero ≡ mk m (suc zero)\nt m = λ i. mk m (suc zero)\n",
            "BoundaryMismatch",
            false,
        ),
        // a comparison that had to wait for a blank: a tube against its cap, and one that is worded as the bare pair, `… ≟ …`
        (
            "t : 𝕀 → ℕ\nt = λ i. let c : ℕ = _ in kk (hcom 0 1 c [ i = 0 ↦ j. g zero ]) c refl\n",
            "BoundaryMismatch",
            true,
        ),
        (
            "t : (x : Q (g zero)) → ℕ\nt x = let c : ℕ = _ in k10 c x refl\n",
            "TypeMismatch",
            false,
        ),
        // the premise of a `vin`, and that of a pair in a composite type
        (
            "t : (e : Eqv ℕ ℕ) (m : ℕ) (i : 𝕀) → V i ℕ ℕ e\nt e m i = vin i m (unW (wr (e.0 m)))\n",
            "BoundaryMismatch",
            true,
        ),
        (
            "t : (i : 𝕀) → T i\nt i = (unW (wr zero), zero)\n",
            "BoundaryMismatch",
            true,
        ),
        // On the way to where they differ: the last judgment is `m` against `n`, and above it `unW (wr m)` stands against `unW (wr n)`, which a constant `unW` would make equal.
        // (Filled with `m`, they differ.)
        (
            "t : (m n : ℕ) → suc (g m) ≡ suc (g n)\nt m n = λ i. suc (g n)\n",
            "BoundaryMismatch",
            false,
        ),
        (
            "t : (m n : ℕ) → Q (suc (g m)) → Q (suc (g n))\nt m n x = x\n",
            "TypeMismatch",
            false,
        ),
        // in the code of two eliminations that wait
        (
            "abbrev e1 : ℕ → ℕ\ne1 zero = g zero\ne1 (suc j) = j\n\nabbrev e2 : ℕ → ℕ\ne2 zero = zero\ne2 (suc j) = j\n\nt : (n : ℕ) → suc (e1 n) ≡ suc (e2 n)\nt n = λ i. suc (e2 n)\n",
            "BoundaryMismatch",
            true,
        ),
    ];
    // each refusal of a declaration is asked: two parts of a tuple
    let c = check(&format!(
        "{}t : (m n : ℕ) → (suc (g m) ≡ suc m) × (suc (g n) ≡ suc n)\nt m n = (λ i. suc m, λ i. suc n)\n",
        above.replace("BODY", "?")
    ));
    let both = &decl(&c, "t").errors;
    assert_eq!(both.len(), 2, "{both:?}");
    assert!(both.iter().all(|e| e.words().contains(says)), "{both:?}");
    // in a `mutual` block of functions
    let c = check(&format!(
        "{}mutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\n\
         mutual\n  t : E → (m : ℕ) → suc (g m) ≡ suc m\n  t ez m = λ i. suc m\n  t (es o) m = u o m\n  u : O → (m : ℕ) → suc (g m) ≡ suc m\n  u (os e) m = t e m\n",
        above.replace("BODY", "?")
    ));
    assert!(
        refusal(decl(&c, "t")).contains(says),
        "{}",
        refusal(decl(&c, "t"))
    );
    for (user, kind, fills) in named {
        let c = check(&format!("{}{user}", above.replace("BODY", "?")));
        let t = decl(&c, "t");
        assert_eq!(t.status, Status::Rejected, "{user}");
        assert_eq!(t.errors[0].kind.name(), kind, "{user}");
        assert!(refusal(t).contains(says), "{user}: {}", refusal(t));
        let c = check(&format!("{}{user}", above.replace("BODY", "m")));
        let admitted = decl(&c, "t").status == Status::Admitted;
        assert_eq!(admitted, fills, "{user}: {}", refusal(decl(&c, "t")));
    }
    // Other refusals that go through the door (`error::Why`): a binder's annotation; a written motive at its scrutinee; where a `com` lands; a call whose
    // implicit argument is written otherwise than the expected type has it. Each row names its refusal's kind and part of the sentence that it must reach: a text that another sentence refuses would
    // show nothing of its door.
    let doors = [
        (
            "t : (m : ℕ) → Q m → ℕ\nt m = λ (x : Q (g m)). zero\n",
            "TypeMismatch",
            "this binder is annotated `",
        ),
        (
            "t : (m n : ℕ) → Q m\nt m n = elim n as (λ _. Q (g m)) [ zero ↦ q (g m) | suc (k → h) ↦ h ]\n",
            "TypeMismatch",
            "the `as` motive at the scrutinee gives `",
        ),
        (
            "t : (m : ℕ) → Q m → Q m\nt m x = com 0 1 (_. Q (g m)) x [ ]\n",
            "TypeMismatch",
            "this `com` lands in `",
        ),
        (
            "data P3 (A : Type 0) (n : ℕ) : Type 0 where\n  mkp : P3 A n\n\nabbrev ff : {A : Type 0} → A → {b : ℕ} → P3 A b\nff x {b = b} = mkp\n\n\
             t : (m : ℕ) → P3 (ℕ → ℕ) m\nt m = ff (λ x. x) {b = g m}\n",
            "TypeMismatch",
            "`{b = ",
        ),
        // the two sides of a composite pair
        (
            "abbrev pick3 : ℕ → ℕ → ℕ\npick3 zero m = m\npick3 (suc k) m = zero\n\nabbrev T2 : 𝕀 → 𝕀 → Type 0\nT2 i j = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ | j = 0 ↦ _. ℕ ]\n\n\
             abbrev kT : (i j : 𝕀) → T2 i j → (c : ℕ) → c ≡ zero → ℕ\nkT i j x c e = zero\n\n\
             t : (m : ℕ) → 𝕀 → 𝕀 → ℕ\nt m = λ i j. let c : ℕ = _ in kT i j ([ i = 0 ↦ g m | j = 0 ↦ m ], pick3 c m) c (λ _. zero)\n",
            "BoundaryMismatch",
            "the two sides of this pair must agree",
        ),
    ];
    for (user, kind, holds) in doors {
        let c = check(&format!("{}{user}", above.replace("BODY", "?")));
        let t = decl(&c, "t");
        assert_eq!(t.status, Status::Rejected, "{user}");
        assert_eq!(t.errors[0].kind.name(), kind, "{user}");
        assert!(refusal(t).contains(holds), "{user}: {}", refusal(t));
        assert!(refusal(t).contains(says), "{user}: {}", refusal(t));
        let c = check(&format!("{}{user}", above.replace("BODY", "m")));
        assert_eq!(
            decl(&c, "t").status,
            Status::Admitted,
            "{user}: {}",
            refusal(decl(&c, "t"))
        );
    }
    // the equivalence of a `vproj`, whose reason went into its error past the door until the reason itself became a `Why`
    let vproj = |body: &str| {
        check(&format!(
            "{}abbrev selE : W → Eqv ℕ ℕ → Eqv ℕ ℕ\nselE (wr m) e = {body}\n\n\
             t : (e : Eqv ℕ ℕ) (m : ℕ) (i : 𝕀) (v : V i ℕ ℕ e) → ℕ\nt e m i v = vproj i v (selE (wr m) e)\n",
            above.replace("BODY", "m")
        ))
    };
    let c = vproj("?");
    let said = refusal(decl(&c, "t"));
    assert!(
        said.contains("the equivalence given to this `vproj`, `"),
        "{said}"
    );
    assert!(said.contains(&says.replace("unW", "selE")), "{said}");
    assert_eq!(decl(&vproj("e"), "t").status, Status::Admitted);
    // The two sides differ before conversion comes to `unW`: a constructor against another, with the call beneath one of them; first components or fields, with the call
    // in the second; an index that the message does not speak of. (The text of each hides `unW` behind another definition, so the sides as written do not show it.)
    let not_named = [
        "abbrev h : ℕ → ℕ\nh m = suc (unW (wr m))\n\nt : (m : ℕ) → h m ≡ zero\nt m = λ i. zero\n",
        "abbrev h : ℕ → ℕ\nh m = suc (unW (wr m))\n\nt : (m : ℕ) → Q zero → Q (h m)\nt m x = x\n",
        "abbrev h : ℕ → ℕ × ℕ\nh m = (zero, unW (wr m))\n\nt : (m : ℕ) → ◌≡◌ {A = ℕ × ℕ} (h m) (suc zero, m)\nt m = λ i. (suc zero, m)\n",
        "t : (m : ℕ) → mk zero (g m) ≡ mk (suc zero) m\nt m = λ i. mk (suc zero) m\n",
        "abbrev k4 : (c m : ℕ) → Q2 (g m) zero → ℕ\nk4 c m x = zero\n\nt : (m : ℕ) → ℕ\nt m = let c : ℕ = _ in k4 c m (q2 (pick2 c) (suc zero))\n",
    ];
    for user in not_named {
        let c = check(&format!("{}{user}", above.replace("BODY", "?")));
        let t = decl(&c, "t");
        assert_eq!(t.status, Status::Rejected, "{user}");
        assert!(
            !refusal(t).contains("signature alone"),
            "{user}: {}",
            refusal(t)
        );
    }
}

/// A refusal of the kernel's inside a declaration's elaboration names a definition with holes among the terms that it shows: here the
/// motive of an `rw`. The text is a fixture with one helper's body made a hole; as it stands the fixture is admitted.
#[test]
fn a_refusal_of_the_kernels_names_a_definition_with_holes_that_it_shows() {
    let whole =
        include_str!("../../../../fixtures/surface/accept/core/RwLeavesOpenWhatItOpened.antt");
    let body = "drops' n b = (nothing , (b , nothing))";
    assert!(whole.contains(body));
    let c = check_alone(&whole.replace(body, "drops' n b = ?"), None);
    let says = "`drops'` stands by its signature alone, since it or its `mutual` block has holes";
    let told: Vec<String> = (c.decls.iter())
        .filter(|d| d.errors.iter().any(|e| e.words().contains(says)))
        .map(|d| format!("{}: {}", d.name, d.errors[0].kind.name()))
        .collect();
    assert_eq!(
        told,
        [
            "two: RewriteMotiveIllTyped",
            "two-list: RewriteMotiveIllTyped"
        ]
    );
    let c = check_alone(whole, None);
    assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
}

/// A hole in an earlier declaration costs a later one nothing, and turns no right sketch into a refusal. In the first two texts the clause compiler's first
/// attempt reads the call's last argument at `F 0`, which is refused: by a constructor's index, and by the mode switch's mismatch. That refusal is caught, and the next attempt takes
/// the call. What a definition with holes may have to do with a refusal is therefore not sought where the refusal is made: with `unW` holed and with `unW` filled, `f` takes the
/// same steps, and at every step limit it ends alike. So too a member of a `mutual` block that is refused for good, in the third text.
#[test]
fn a_refusal_that_is_caught_costs_nothing_for_the_holes_of_earlier_declarations() {
    let above = "data W : Type 0 where\n  wr : ℕ → W\n\nabbrev unW : W → ℕ\nunW (wr m) = BODY\n\n\
                 data Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\n\
                 abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
                 abbrev bigA : ℕ\nbigA = dbl (dbl (dbl (dbl (suc (suc zero)))))\n\nabbrev bigB : ℕ\nbigB = suc bigA\n\n\
                 abbrev F : ℕ → Type 0\nF zero = Q bigA\nF (suc n) = Q bigB\n\n";
    let sketches = [
        "abbrev f : (n : ℕ) → ℕ → F n → ℕ\nf zero zero x = zero\nf zero (suc b) x = f ? b (q bigB)\nf (suc a) zero x = zero\nf (suc a) (suc b) x = zero\n",
        "abbrev f : (n : ℕ) → ℕ → Q bigB → F n → ℕ\nf zero zero y x = zero\nf zero (suc b) y x = f ? b y y\nf (suc a) zero y x = zero\nf (suc a) (suc b) y x = zero\n",
        "mutual\n  f : ℕ → Q bigA\n  f zero = q bigB\n  f (suc k) = q bigA\n\n  s : ℕ → ℕ\n  s zero = zero\n  s (suc n) = s n\n",
    ];
    let run = |text: &str, steps: Option<u64>| {
        let src = format!("{PRE}{text}");
        antt_terms::with_large_stack(move |stack| {
            let limits = antt_terms::store::Limits::on(stack);
            let limits = steps.map_or(limits, |steps| limits.with_max_steps(steps));
            check_file_with(
                &src,
                CheckOptions {
                    allow_holes: true,
                    ..CheckOptions::under(limits)
                },
            )
        })
    };
    for sketch in sketches {
        let [holed, filled] =
            ["?", "m"].map(|body| format!("{}{sketch}", above.replace("BODY", body)));
        let took = |c: &Checked| (decl(c, "f").status, decl(c, "f").steps.elaboration);
        let (whole, beside) = (run(&filled, None), run(&holed, None));
        let ends = match sketch.starts_with("mutual") {
            true => Status::Rejected,
            false => Status::HasHoles,
        };
        assert_eq!(took(&whole).0, ends, "{sketch}");
        // (the member is refused for a comparison, not for the block's shape)
        if ends == Status::Rejected {
            assert_eq!(decl(&whole, "f").errors[0].kind.name(), "TypeMismatch");
        }
        assert_eq!(took(&whole), took(&beside), "{sketch}");
        // (every limit from well below what `f` takes to a little past it)
        let takes = took(&whole).1;
        for limit in (takes / 2..takes + 200).step_by(7) {
            let ends = |c: &Checked| {
                let f = decl(c, "f");
                (
                    f.status,
                    f.errors.first().map(|e| e.kind.name().to_string()),
                )
            };
            let (filled, holed) = (run(&filled, Some(limit)), run(&holed, Some(limit)));
            assert_eq!(ends(&filled), ends(&holed), "{sketch} at {limit}");
        }
    }
}

/// A call that writes more arguments than its head takes is told so, beside the refusal of the argument that does not fit its place. With
/// an argument too many, the one that is refused is seldom the one too many.
#[test]
fn a_call_with_an_argument_too_many_is_told_so() {
    let above = "data Bool : Type 0 where\n  true false : Bool\n\ndata Unit : Type 0 where\n  tt : Unit\n\ndata Empty : Type 0 where\n\n\
                 So : Bool → Type 0\nSo true = Unit\nSo false = Empty\n\neven : ℕ → Bool\neven zero = true\neven (suc n) = false\n\n\
                 below : (a b : ℕ) → So (even a) → ℕ\nbelow a b t = a\n\nidf : {A : Type 0} → A → A\nidf x = x\n\n\
                 abbrev Fun : Type 0\nFun = ℕ → ℕ\n\nk : ℕ → Fun\nk n = λ m. n\n\nShut : Type 0\nShut = ℕ → ℕ\n\nks : ℕ → Shut\nunfolding Shut\nks n = λ m. n\n\n\
                 sq : (a : ℕ) → (i j : 𝕀) → ℕ [ i = 0 ↦ a ]\nsq a = λ i j. a\n\nflat : ℕ → (i j : 𝕀) → ℕ [ i = 0 ↦ zero ]\nflat a = λ i j. zero\n\ndep : (a : ℕ) → a ≡ a → ℕ\ndep a p = a\n\n\
                 app : {A B : Type 0} → (A → B) → A → B\napp f x = f x\n\nplus : ℕ → ℕ → ℕ\nplus n m = n\n\n\
                 abbrev Pick : Bool → Type 0\nPick true = ℕ → ℕ\nPick false = ℕ\n\nchosen : (c : Bool) → Pick c\nchosen true = λ n. n\nchosen false = zero\n\n";
    // (a control: what the rows call is there to be called)
    for d in &check(above).decls {
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
    }
    let told = |body: &str| {
        let c = check(&format!(
            "{above}t : (a b : ℕ) (i : 𝕀) → So (even a) → ℕ\nt a b i h = {body}\n"
        ));
        let d = decl(&c, "t");
        let first = d.errors.first();
        (
            d.status,
            first.map_or_else(String::new, |e| e.kind.name().to_string()),
            first.map_or_else(String::new, |e| e.words().into_owned()),
            first.map_or_else(Vec::new, |e| e.lines(0)),
        )
    };
    let left_over =
        |n: &str, head: &str| format!(" — this call writes {n} more than `{head}` takes");
    let also = |head: &str| {
        format!(
            " — this call also writes 1 explicit argument more than `{head}` takes: an argument after an extra one stands at the wrong place, so an extra one may be this argument or one before it"
        )
    };
    // the author's shape: `true` stands where the proof is wanted. The clause comes before the hint on what does not unfold
    let (_, kind, words, lines) = told("below a b true h");
    assert_eq!(kind, "ConstructorOfWrongType");
    assert!(words.contains(&also("below")), "{words}");
    assert!(
        words.find(&also("below")) < words.find(" — to compute this type further"),
        "{words}"
    );
    assert!(
        lines[0].starts_with("`true`, a constructor of `Bool`, is checked against"),
        "{lines:#?}"
    );
    // every argument fits its place, and some are left over
    let (_, kind, words, _) = told("below a b h h");
    assert_eq!(kind, "ExpectedFunctionType");
    assert!(
        words.ends_with(&left_over("1 explicit argument", "below")),
        "{words}"
    );
    assert!(
        told("below a b h h a")
            .2
            .ends_with(&left_over("2 explicit arguments", "below"))
    );
    // an implicit argument is not counted, written or not: left out, `true` fits and `a` is left over; written, `true` is refused
    assert!(
        told("idf true a")
            .2
            .ends_with(&left_over("1 explicit argument", "idf"))
    );
    assert!(told("idf {A = ℕ} true a").2.ends_with(&also("idf")));
    // Not said, since the call is not over: a result that computes to a function type; a signature that ends in an extension type, whose dimensions the skeleton leaves out.
    // Nor where antt cannot tell: a result that is stuck, on a definition which does not unfold here or on a variable; a type that depends on the refused argument, or on
    // what the refused argument has determined.
    assert_eq!(told("k a b").0, Status::Admitted);
    assert_eq!(told("app plus a b").0, Status::Admitted);
    // (Each row says what its refusal begins with: a row that is refused for something else would show nothing by the clause's absence.)
    let refused_true = "`true`";
    let applied = "write the line `unfolding Shut` under the signature, as its one such line: a trial run with it got past this refusal; this is applied to an argument but has type";
    for (body, kind, begins) in [
        ("k true b", "ConstructorOfWrongType", refused_true),
        ("sq true i i", "ConstructorOfWrongType", refused_true),
        // (the type after the refused argument does not mention it, so the walk comes to the extension type itself)
        ("flat true i i", "ConstructorOfWrongType", refused_true),
        ("ks true b", "ConstructorOfWrongType", refused_true),
        ("dep true refl b", "ConstructorOfWrongType", refused_true),
        ("app true a b", "TypeMismatch", refused_true),
        ("ks a b", "ExpectedFunctionType", applied),
    ] {
        let (status, its_kind, words, _) = told(body);
        assert_eq!(status, Status::Rejected, "{body}");
        assert_eq!(its_kind, kind, "{body}: {words}");
        assert!(words.starts_with(begins), "{body}: {words}");
        assert!(!words.contains("more than"), "{body}: {words}");
    }
    // (stuck on a variable of the declaration's own: with `true` for `c` the call is right)
    let c = check(&format!(
        "{above}t : (c : Bool) → ℕ → ℕ\nt c a = chosen c a\n"
    ));
    let e = &decl(&c, "t").errors[0];
    assert_eq!(e.kind.name(), "ExpectedFunctionType", "{}", e.words());
    assert!(
        e.words()
            .starts_with("this is applied to an argument but has type `Pick c`"),
        "{}",
        e.words()
    );
    assert!(!e.words().contains("more than"), "{}", e.words());
    // nor of a call that writes as many as its head takes; nor of a refusal further in, which is not this call's
    for body in ["below a b true", "below a (suc true) h h"] {
        let (status, kind, words, _) = told(body);
        assert_eq!(
            (status, &*kind),
            (Status::Rejected, "ConstructorOfWrongType"),
            "{body}: {words}"
        );
        assert!(!words.contains("more than"), "{body}: {words}");
    }
    // an argument that is itself a call with an argument left over: that call is told, and the one around it, which is over too, is not told beside it
    let (_, kind, words, _) = told("plus (plus a b a) b a");
    assert_eq!(kind, "ExpectedFunctionType");
    assert_eq!(words.matches("more than").count(), 1, "{words}");
    assert!(
        words.ends_with(&left_over("1 explicit argument", "plus")),
        "{words}"
    );
    // a recursive call, of which the clause compiler reads the arguments after the one that it recurs on
    let c = check("add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = add n m m\n");
    let said = refusal(decl(&c, "add"));
    assert!(
        said.ends_with(&left_over("1 explicit argument", "add")),
        "{said}"
    );
    // a constructor's call, a λ, a type that is a variable; and the same calls with the right count
    let more = "data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\ntw : ℕ → (ℕ → ℕ) → ℕ\ntw n f = f n\n\nid2 : (A : Type 0) → A → A\nid2 A a = a\n\n";
    for (text, ends) in [
        ("t : L → L\nt xs = cons zero zero xs\n", Some(also("cons"))),
        ("t : L → L\nt xs = cons zero zero\n", None),
        ("t : L → L\nt xs = cons zero (cons nil xs) xs\n", None),
        ("t : ℕ\nt = tw (λ x. x) zero (λ x. x)\n", Some(also("tw"))),
        ("t : ℕ\nt = tw (λ x. x) (λ x. x)\n", None),
        (
            "t : (A : Type 0) → A → A\nt A a = id2 A a zero\n",
            Some(left_over("1 explicit argument", "id2")),
        ),
        (
            "t : (A : Type 0) → A → A\nt A a = id2 A zero a\n",
            Some(also("id2")),
        ),
    ] {
        let said = refusal(decl(&check(&format!("{more}{text}")), "t"));
        match ends {
            Some(ends) => assert!(said.contains(&ends), "{text}{said}"),
            None => assert!(!said.contains("more than"), "{text}{said}"),
        }
    }
    // a lemma that ends in an equation: told when a term follows its last argument, or when an earlier argument is refused and terms alone follow; not told of a blank, a hole, a
    // dimension, or a path that was given no argument before the term; and no count at a path that may give a function
    let lemmas = "lem : (a : ℕ) → a ≡ a\nlem a = refl\n\nif : (a : ℕ) → a ≡ a → a ≡ a\nif a h = h\n\nfe : (a : ℕ) → a ≡ a → (i : 𝕀) → (ℕ → ℕ) [ ]\nfe a h = λ i x. x\n\n\
                  line : (P : Path (Type 0) ℕ (ℕ → ℕ)) → (a : ℕ) → a ≡ a → (i : 𝕀) → P i [ ]\nline P a h = λ i. coe 0 i (j. P j) a\n\n\
                  t : (a b : ℕ) (i : 𝕀) → a ≡ a → ((y : ℕ) → y ≡ y) → ℕ\n";
    let a_path = |of: &str| {
        format!(
            " — the call{of} is already a path here (a proof of an equation is one), and a path takes a dimension next: this argument may be one too many, or a dimension may be missing before it"
        )
    };
    for (body, ends) in [
        ("lem a b", Some(a_path(" of `lem`"))),
        ("lem a (suc b)", Some(a_path(" of `lem`"))),
        ("k a b", Some(a_path(""))),
        ("lem a _", None),
        ("lem a ?", None),
        ("lem a (i ∧ i)", None),
        ("h b", None),
        ("if a b h", Some(also("if"))),
        ("if a b 7", Some(also("if"))),
        ("if a b i", None),
        ("if a b b i", None),
        ("fe a b b", None),
        ("line ? a b b", None),
    ] {
        let c = check(&format!("{lemmas}t a b i h k = {body}\n"));
        assert_eq!(decl(&c, "line").status, Status::Admitted);
        let said = refusal(decl(&c, "t"));
        match ends {
            Some(ends) => assert!(said.contains(&ends), "{body}: {said}"),
            None => assert!(
                !said.contains("more than") && !said.contains("too many"),
                "{body}: {said}"
            ),
        }
    }
    // a proof's place is no written argument's
    let c = check("f : (i : 𝕀) → [ i = 0 ] → ℕ → ℕ\nf i n = n\n\nt : ℕ → ℕ → ℕ\nt a b = f 0 a b\n");
    let said = refusal(decl(&c, "t"));
    assert!(
        said.ends_with(&left_over("1 explicit argument", "f")),
        "{said}"
    );
}

/// `{-` opens a comment, also where a brace and a name were meant.
#[test]
fn a_brace_before_a_dash_is_told_to_leave_a_space() {
    let stopped = |text| {
        check_alone(text, None)
            .stopped
            .expect("it does not lex")
            .words()
            .into_owned()
    };
    let advice = "leave a space: `{ -`";
    assert!(stopped("open r use f.{-x, y}\n").contains(advice));
    assert!(!stopped("{- never closed\n").contains(advice));
}

/// A type that stands inside another type in its own field: the refusal's kind and its first words, on one line and in lines, say that nested recursion is not supported, and
/// nothing in it says that the type is not strictly positive, which it may well be. What to write instead comes after the sentence.
#[test]
fn a_type_inside_another_type_in_its_own_field_is_told_of_nested_recursion_first() {
    let list = "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\nabbrev Same : Type 0 → Type 0\nSame A = A\n\n";
    let first = "nested recursion is not supported: here `T` stands inside another type, `";
    // the field; what the way round begins with, or holds
    for (field, way) in [
        (
            "List T",
            "if `List` only stores values of the type being declared, declare a copy of it",
        ),
        ("ℕ → List T", "and write the copy for `List T`"),
        ("ℕ × T", "give the constructor one field for each component"),
        (
            "Same T",
            "`Same` is a definition, which antt does not look through here",
        ),
    ] {
        let c = check(&format!(
            "{list}data T : Type 0 where\n  leaf : T\n  node : ({field}) → T\n"
        ));
        let e = &decl(&c, "T").errors[0];
        assert_eq!(e.kind.name(), "NestedRecursion", "{field}");
        assert!(e.words().starts_with(first), "{field}: {}", e.words());
        let lines = e.lines(0);
        assert!(lines[0].starts_with(first), "{field}: {lines:#?}");
        let at = lines.iter().position(|l| l.contains(way));
        assert!(at.is_some_and(|at| at > 0), "{field}: {lines:#?}");
        assert!(
            !e.words().contains("not strictly positive"),
            "{field}: {}",
            e.words()
        );
    }
    // a truly negative occurrence is what it was, also where another type stands inside it or around it
    for field in ["T → ℕ", "List T → ℕ", "List (T → ℕ)"] {
        let c = check(&format!(
            "{list}data T : Type 0 where\n  leaf : T\n  node : ({field}) → T\n"
        ));
        let e = &decl(&c, "T").errors[0];
        assert_eq!(e.kind.name(), "NotStrictlyPositive", "{field}");
        assert!(
            e.words().contains("(strict positivity)"),
            "{field}: {}",
            e.words()
        );
    }
    // nothing that a type can be headed by: no nesting, and a kind that says "against the text" to a front end
    for field in ["(T , T)", "cons T nil", "λ X. T"] {
        let c = check(&format!(
            "{list}data T : Type 0 where\n  leaf : T\n  node : ({field}) → T\n"
        ));
        let e = &decl(&c, "T").errors[0];
        assert_eq!(e.kind.name(), "NotASignature", "{field}: {}", e.words());
        assert!(
            e.words().contains("is not of that form"),
            "{field}: {}",
            e.words()
        );
        assert!(
            !e.words().contains("nested recursion"),
            "{field}: {}",
            e.words()
        );
    }
    // (a control: what the rows stand on is admitted, and so is the way round that the first is told)
    let c = check(&format!(
        "{list}mutual\n  data T : Type 0 where\n    leaf : T\n    node : ListT → T\n  data ListT : Type 0 where\n    nilT : ListT\n    consT : T → ListT → ListT\n"
    ));
    for d in &c.decls {
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
    }
}

/// A hole where nothing says its type: the advice names forms that antt has.
#[test]
fn a_hole_with_no_type_is_told_what_antt_has() {
    let c = check("t : ℕ\nt = ? zero\n");
    let said = refusal(decl(&c, "t"));
    assert!(
        said.contains("nothing here says what type this hole has"),
        "{said}"
    );
    assert!(
        said.contains("`let x : A = ? in t`") && !said.contains("annotation"),
        "{said}"
    );
    let c = check("t : ℕ\nt = let f : ℕ → ℕ = ? in f zero\n");
    assert!(decl(&c, "t").errors.is_empty() && decl(&c, "t").goals.len() == 1);
}

/// Both ways in which one first writes a constructor that makes a type a set are refused, and both refusals say where the way is told.
#[test]
fn a_set_truncation_is_told_where_the_way_is() {
    for con in ["trunc : IsSet T", "trunc : (x y : T) (p q : x ≡ y) → p ≡ q"] {
        let c = check(&format!("data T : Type 0 where\n  c : T\n  {con}\n"));
        let said = refusal(decl(&c, "T"));
        assert!(
            said.contains("a hub and spokes: antt's docs/primer-cubes.md, \"Set truncation and set quotients\""),
            "{con}: {said}"
        );
    }
}

fn told_of_the_term(d: &DeclReport) -> usize {
    let told = |n: &&crate::report::Note| {
        n.kind == crate::report::NoteKind::ElimOnATerm
            && n.words().contains("is on a term, not a variable")
    };
    d.noted.iter().filter(told).count()
}

/// An `elim` on a term that is no variable leaves the term in the cases' goals. Where such an `elim` is refused or has holes, and
/// the goal may depend on the term, a note says so. The two ways on that it names are admitted.
#[test]
fn an_elim_on_a_term_says_that_the_goal_keeps_the_term() {
    let sig = "p : (n : ℕ) → half n ≡ zero → pick n ≡ zero\nunfolding pick\n";
    let c = check(&format!(
        "{sig}p n e = elim (half n) [ zero ↦ refl | suc k ↦ refl ]\n"
    ));
    assert_eq!(decl(&c, "p").status, Status::Rejected);
    assert_eq!(told_of_the_term(decl(&c, "p")), 1);
    let c = check(&format!(
        "{sig}p n e = elim (half n) [ zero ↦ ?a | suc k ↦ ?b ]\n"
    ));
    assert_eq!(decl(&c, "p").goals.len(), 2);
    assert_eq!(told_of_the_term(decl(&c, "p")), 1);
    // the ways on
    let c = check(&format!("{sig}p n e = rw (e, pick)\n"));
    assert_eq!(
        decl(&c, "p").status,
        Status::Admitted,
        "{}",
        refusal(decl(&c, "p"))
    );
    let c = check(
        "q : (n : ℕ) → pick n ≡ pick n\nunfolding pick\nq n = elim (half n) as (λ h. let r : ℕ = elim h [ zero ↦ zero | suc k ↦ n ] in r ≡ r) [ zero ↦ refl | suc k ↦ refl ]\n",
    );
    assert_eq!(
        decl(&c, "q").status,
        Status::Admitted,
        "{}",
        refusal(decl(&c, "q"))
    );
    // nothing is said: of a variable; of a goal that shows no variable of the context, though it binds one; of a hole in the scrutinee
    // alone; of an `elim` that is admitted; under a written motive
    for text in [
        "p : (n : ℕ) → n ≡ n\np n = elim n [ zero ↦ ?a | suc k ↦ ?b ]\n",
        "p : ℕ → ℕ\np n = elim (half n) [ zero ↦ ?a | suc k ↦ ?b ]\n",
        "p : ℕ → (x : ℕ) → x ≡ x\np n = elim (half n) [ zero ↦ ?a | suc k ↦ ?b ]\n",
        "p : (n : ℕ) → n ≡ n\np n = elim (half ?s) [ zero ↦ refl | suc k ↦ refl ]\n",
        "p : (n : ℕ) → n ≡ n\np n = elim (half n) [ zero ↦ refl | suc k ↦ refl ]\n",
        "p : (n : ℕ) → n ≡ n\np n = elim (half n) as (λ h. n ≡ n) [ zero ↦ ?a | suc k ↦ ?b ]\n",
    ] {
        assert_eq!(told_of_the_term(decl(&check(text), "p")), 0, "{text}");
    }
    // of a term whose type tells of its arguments, only if a goal names it, or a case is refused
    let decide = "decide : (n : ℕ) → Dec (n ≡ zero)\ndecide n = ?\n\nsure : {A : Type 0} → Dec A → ℕ\nsure d = zero\n\ninfix 5 ◌¿\n◌¿ : (n : ℕ) → Dec (n ≡ zero)\nn ¿ = ?\n\n";
    for (goal, of, told) in [
        ("n ≡ n", "decide n", 0),
        ("n ≡ n", "r.0", 0),
        ("sure (decide n) ≡ n", "decide n", 1),
        ("sure r.0 ≡ n", "r.0", 1),
        ("sure (decide n) ≡ n", "scratch.T.decide n", 1),
        ("sure (n ¿) ≡ n", "n ¿", 1),
        ("n ≡ n", "n ¿", 0),
    ] {
        let c = check(&format!(
            "{decide}p : (n : ℕ) (r : Dec (n ≡ n) × ℕ) → {goal}\np n r = elim ({of}) [ yes e ↦ ?a | no e ↦ ?b ]\n"
        ));
        assert_eq!(told_of_the_term(decl(&c, "p")), told, "{goal}, {of}");
    }
    let c = check(&format!(
        "{decide}p : (n : ℕ) → n ≡ zero\np n = elim (decide n) [ yes e ↦ e | no e ↦ refl ]\n"
    ));
    assert_eq!(told_of_the_term(decl(&c, "p")), 1);
}

/// Slips that a course's authors met: each refusal names the slip, and the text that does as it says is admitted.
#[test]
fn a_plain_slip_is_named() {
    let paths = "infixr 30 ◌∙◌\n◌∙◌ : {a b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\np ∙ q = ?\n\nsym : {a b : ℕ} → a ≡ b → b ≡ a\nsym p = ?\n\n\
        ap : (f : ℕ → ℕ) {a b : ℕ} → a ≡ b → f a ≡ f b\nap f p = λ i. f (p i)\n\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\na + b = a\n\n\
        data Ask : Type 0 where\n  ask : ℕ → Ask\n\n";
    for (ty, slip, told, mended) in [
        (
            "(n : ℕ) → n ≡ n",
            "t = refl",
            "a function is wanted here",
            "t n = refl",
        ),
        (
            "((n : ℕ) → n ≡ zero) → (m : ℕ) → zero ≡ m",
            "t law m = sym law m",
            "this is a function: an argument may be missing",
            "t law m = sym (law m)",
        ),
        (
            "(n : ℕ) → pick n ≡ pick n",
            "t n = n",
            "expected type `pick n ≡ pick n`, but this has type `ℕ` — an equation is to be proved here, and this proves none",
            "t n = refl",
        ),
        (
            "Unit {0}",
            "t = refl",
            "this proves an equation, and none is wanted here",
            "t = tt",
        ),
        (
            "(m n : ℕ) → m ≡ n → suc m ≡ suc n",
            "t m n p = suc p",
            "write a path library's `ap suc p`",
            "t m n p = ap suc p",
        ),
        (
            "(a b c : ℕ) → b ≡ a → b ≡ c → a ≡ c",
            "t a b c p q = p ∙ q ∙ refl",
            "the slip may lie here, or in `p`, which decided the implicit argument {b} of `◌∙◌` (a path library's `sym`",
            "t a b c p q = sym p ∙ q ∙ refl",
        ),
        (
            "(f g : ℕ → ℕ) (x : ℕ) → f x ≡ x → g x ≡ x → f x ≡ g x",
            "t f g x p q = sym p ∙ sym q",
            "the slip may lie here, or in `sym p`, which decided the implicit argument {b} of `◌∙◌`",
            "t f g x p q = p ∙ sym q",
        ),
        (
            "(a b : ℕ) → a ≡ b → half a ≡ a → half b ≡ b",
            "t a b e h = rw e at h ?",
            "the call `rw e at h` is a whole term, and takes nothing after it",
            "t a b e h = let k = rw e at h in ?",
        ),
        (
            "((a b : ℕ) → a + b ≡ a) → (n : ℕ) → n + n ≡ n",
            "t law n = rw law n n refl",
            "put it inside the list's parentheses",
            "t law n = rw (law n n) refl",
        ),
    ] {
        let c = check(&format!("{paths}t : {ty}\n{slip}\n"));
        let said = refusal(decl(&c, "t"));
        assert!(said.contains(told), "{slip}: {said}");
        assert!(!said.contains("not unfold"), "{slip}: {said}");
        let c = check(&format!("{paths}t : {ty}\n{mended}\n"));
        assert_eq!(refusal(decl(&c, "t")), "", "{mended}");
    }
    let said = |text: &str| refusal(decl(&check(&format!("{paths}{text}")), "t"));
    let tight = said("t : (m n: ℕ) → ℕ\nt m n = m\n");
    assert!(tight.contains("read as a part of `n:`"), "{tight}");
    for binder in ["n:ℕ", "n :ℕ"] {
        let tight = said(&format!("t : ({binder}) → ℕ\nt n = n\n"));
        assert!(tight.contains("a space on each side"), "{tight}");
    }
    for (text, told) in [
        ("t : ℕ → ℕ\nt = λ n: ℕ. n\n", "read as a part of `n:`"),
        (
            "t : ℕ\nt = let n:ℕ = zero in n\n",
            "read as a part of `n:ℕ`",
        ),
        ("t : {n:ℕ} → ℕ\nt = zero\n", "a `:` that touches a name"),
        (
            "infixr 2 ◌≡⟨◌⟩◌\n◌≡⟨◌⟩◌ : ℕ → ℕ → ℕ → ℕ\na ≡⟨ b ⟩ c = a\n\nt : ℕ\nt = zero ≡ ⟨ zero ⟩ zero\n",
            "write `≡⟨` with no space",
        ),
        (
            "record L : Type 0 where\n  all : ℕ\n\nt : L → L\nt l = l { all = zero }\n",
            "write `record r { all = … }`",
        ),
        (
            "record M : Type 0 where\n  n : ℕ\n  ok : ℕ\n\ndata E : M → M → Type 0 where\n\nby : {x y : M} → E x y → x.n ≡ zero → y.n ≡ zero\nby e p = ?\n\nt : (m k : M) → m.n ≡ zero → k.n ≡ zero\nt m k p = by (search) p\n",
            "({x} beside it is not determined yet either",
        ),
        (
            "data B {ℓ} (A : Type ℓ) : Type ℓ where\n\nt {ℓ} : ((A : Type ℓ) → B A → ℕ) → B ℕ → ℕ\nt k b = k _ b\n",
            "the universe levels `ℓ` and `0` cannot be made equal",
        ),
    ] {
        let said = said(text);
        assert!(said.contains(told), "{said}");
    }
    let op = "record Op : Type 0 where\n  op : ℕ\n\n";
    let c = check(&format!(
        "{op}record R (c : Op) : Type 0 where\n  open c use op\n"
    ));
    let stopped = c.stopped.expect("it does not parse");
    assert!(stopped.words().contains("in a `mod _` block that binds"));
    let c = check(&format!(
        "{op}mod _ (c : Op) where\n  open c use op\n  record t : Type 0 where\n    x : op ≡ op\n"
    ));
    assert_eq!(refusal(decl(&c, "t")), "");
    let glued = said("record L : Type 0 where\n  all : ℕ\n\nt : L → ℕ\nt l = l.all+l.all\n");
    assert!(
        glued.contains("an operator that touches a label"),
        "{glued}"
    );
    let lawful = said("a:b : ℕ\na:b = zero\n\nt : (nope a:b) → ℕ\nt n = n\n");
    assert!(!lawful.contains("read as a part"), "{lawful}");
    let remark = said("t : ℕ\nt = (nope zero -- note: none\n  )\n");
    assert!(!remark.contains("read as a part"), "{remark}");
    // texts that draw no such hint
    for (text, untold) in [
        ("t : ℕ → (i : 𝕀) → ℕ [ ]\nt n = suc n\n", "`ap"),
        ("t : ℕ → (i j : 𝕀) → ℕ [ ]\nt n = n\n", "equation"),
        (
            "data W : ℕ → Type 0 where\n  w : {n : ℕ} → W n\n\nt : w {n = zero} ≡ w {n = zero}\nt = w\n",
            "`ap w",
        ),
        ("t : ℕ → ℕ\nt n = same n (ask n)\n", "sym"),
        ("t : ℕ → ℕ\nt = λ a::b. a\n", "read as a part"),
        (
            "data B {ℓ} (A : Type ℓ) : Type ℓ where\n\nt {ℓ} : (A : Type ℓ) → B ℕ → B A\nt A b = b\n",
            "levels",
        ),
        (
            "t : (a b c : ℕ) → a ≡ b → b ≡ a → a ≡ c\nt a b c p q = ◌∙◌ {c = c} p q\n",
            "may lie",
        ),
        (
            "t : (a b c : ℕ) → a ≡ b + a → b + b ≡ c → a ≡ c\nt a b c p q = p ∙ q ∙ refl\n",
            "may lie",
        ),
    ] {
        let said = said(text);
        assert!(!said.is_empty() && !said.contains(untold), "{said}");
    }
    let c = check("t : (cap : ℕ) → cap ≡ zero\nt cap = refl\n");
    assert!(decl(&c, "t").noted.is_empty(), "{:?}", decl(&c, "t").noted);
    let c = check("t : ℕ → ℕ\nt n = elim n [ zero ↦ n | suc k ↦ k]\n");
    let stopped = c.stopped.expect("it does not parse");
    assert!(stopped.words().contains("`k]` was read as one name"));
}

/// A name that the file declares further down is told so, with the line. Not one that is declared nowhere, or in a comment, nor one that
/// only a `where` block further down declares.
#[test]
fn a_name_that_is_declared_further_down_is_told_so() {
    let lines = PRE.lines().count();
    let c = check("shelf : ℕ → ℕ\nshelf n = helper n\n\npub helper : ℕ → ℕ\nhelper n = n\n");
    let said = refusal(decl(&c, "shelf"));
    let wanted = format!(
        "`helper` is not in scope: the file declares it further down, at line {}, and a declaration sees only what stands above it or in its `mutual` block",
        lines + 4
    );
    assert!(said.contains(&wanted), "{said}");
    let c = check("shelf : Box\nshelf = zero\n\ndata Box : Type 0 where\n  box : Box\n");
    assert!(refusal(decl(&c, "shelf")).contains("further down, at line"));
    for text in [
        "shelf : ℕ → ℕ\nshelf n = helper n\n",
        "shelf : ℕ → ℕ\nshelf n = helper n\n\n{-\nhelper : ℕ → ℕ\nhelper n = n\n-}\n",
        "shelf : ℕ → ℕ\nshelf n = helper n\n\nother : ℕ → ℕ\nother n = helper n\n  where\n    helper : ℕ → ℕ\n    helper m = m\n",
    ] {
        let said = refusal(decl(&check(text), "shelf"));
        assert!(
            said.contains("`helper` is not in scope") && !said.contains("further down"),
            "{said}"
        );
    }
}

/// A name of the prelude that the file declares further down is refused wherever it would be the prelude's, and what antt says there does not write it bare.
#[test]
fn a_prelude_name_above_the_files_own_is_refused_and_not_advised() {
    let own = "\ndata Dec : Type 0 where\n  no : Dec\n\nabbrev Path : Type 1\nPath = Type 0\n";
    let said = |text: &str| refusal(decl(&check(&format!("{text}{own}")), "t"));
    for (text, refused) in [
        ("t : Prim.Dec ℕ\nt = Dec.yes zero\n", true),
        ("t : Prim.Dec ℕ → ℕ\nt (yes n) = n\nt (no _) = zero\n", true),
        ("t : Prim.Dec ℕ\nt = yes zero\n", false),
        ("t : ℕ → ℕ\nt Path = let Dec = Path in Dec\n", false),
    ] {
        let said = said(text);
        assert_eq!(said.contains("further down, at line"), refused, "{said}");
        assert_eq!(said.is_empty(), !refused, "{said}");
    }
    let missing = said("t : Prim.Dec ℕ → ℕ\nt (yes n) = n\n");
    assert!(missing.contains("`t (Prim.no _) = …`"), "{missing}");
    let at_a_path = said("t : (p : Prim.Path ℕ zero zero) → ℕ\nt p = same p zero\n");
    assert!(!at_a_path.contains("`Path "), "{at_a_path}");
}

/// What an `open` line brings covers the prelude's name in the block of that line: above it the name is refused, and is not shown bare.
#[test]
fn a_prelude_name_above_an_open_line_that_brings_it_is_refused() {
    let head = "record R : Type 1 where\n  ⊥ : Type 0\n\nabbrev mk : Type 0 → R\nmk A = record { ⊥ = A }\n\n";
    let t = |by: &str| format!("{by}t : ⊥ → ⊥\n{by}t x = x\n{by}open mk ℕ use ⊥\n");
    let block = "mod _ (n : ℕ) where\n  open mk ℕ use ⊥\n  u : ⊥\n  u = n\n\n";
    for (text, name, refused) in [
        (t(""), "t", true),
        (format!("mod _ (n : ℕ) where\n{}", t("  ")), "t", true),
        (
            format!("f : ℕ\nf = zero\n  where\n{}", t("    ")),
            "f",
            true,
        ),
        (format!("t : ¬ ⊥\nt x = x\n\n{block}"), "t", false),
        (format!("{block}t : ¬ ⊥\nt x = x\n"), "t", false),
        (
            "open mk ⊥ use ⊥\nt : ⊥ → Prim.⊥\nt x = x\n".into(),
            "t",
            false,
        ),
    ] {
        let said = refusal(decl(&check(&format!("{head}{text}")), name));
        assert_eq!(
            said.contains("an `open` or `use` line brings it further down"),
            refused,
            "{said}"
        );
        assert_eq!(said.is_empty(), !refused, "{said}");
    }
    let c = check(&format!("{head}t : Prim.⊥\nt = ?\n\nopen mk ℕ use ⊥\n"));
    assert_eq!(decl(&c, "t").goals[0].goal_text(), "Prim.⊥");
}

/// A constructor that another name hides, or that several data types declare, is refused with the advice to write its data type in front, where that passes.
#[test]
fn a_constructor_that_is_not_meant_is_told_its_type() {
    let types = "data M : Type 0 where\n  z : M\n\ndata N : Type 0 where\n  z : N\n\nrecord C (A : Type 0) : Type 0 where\n  z : A\n\ninstance abbrev c : C N\nc = record { z = z }\n\n\
                 f : {A : Type 0} ⦃c : C A⦄ → A → N\nf x = z\n\ng : {A B : Type 0} ⦃c : C A⦄ → B → N\ng x = z\n\n";
    let above =
        |t: &str| format!("t : N\nt = u\n  where\n    u : N\n    u = {t}\n    open c use z\n");
    let said = |text: &str| refusal(decl(&check_alone(&format!("{types}{text}"), None), "t"));
    for (text, told) in [
        (above("@"), true),
        ("t : N\nt = f @\n".to_string(), true),
        (above("unfold @ in N.z"), false),
        (above("(λ (N : Type 0) (M : Type 0). @) M M"), false),
        ("t : N\nt = g @\n".to_string(), false),
    ] {
        let said_of = |name| said(&text.replace('@', name));
        assert_eq!(said_of("z").contains("`N.z`"), told, "{}", said_of("z"));
        assert_eq!(said_of("N.z").is_empty(), told, "{}", said_of("N.z"));
    }
    let both = "To mean the constructor `z`, write `M.z` or `N.z`";
    assert!(said(&above("z")).ends_with(both), "{}", said(&above("z")));
}

/// A name above an `open` line that brings it is refused, whether a `use` line brings it, the file declares it, or it means nothing yet. A binder or a nearer block keeps its name.
#[test]
fn any_name_above_an_open_line_that_brings_it_is_refused() {
    let head = "data N : Type 0 where\n  z : N\n\nrecord R : Type 0 where\n  x : N\n\nabbrev r : R\nr = record { x = z }\n\n";
    let in_where = |above: &str| format!("t : N\nt = u\n  where\n{above}    open r use x\n");
    let uses = "    u : N\n    u = x\n";
    let nearer = "    u : N\n    u = x\n      where\n        x : N\n        x = z\n";
    for (lines, text, refused) in [
        (
            "from Prim use tt as x\n",
            "t : Unit {0}\nt = x\n\nopen r use x\n".to_string(),
            true,
        ),
        ("", "t : N\nt = x\n\nopen r use x\n".to_string(), true),
        ("", format!("x : N\nx = z\n\n{}", in_where(uses)), true),
        ("", format!("open r use x\n\n{}", in_where(uses)), true),
        ("", in_where(nearer), false),
        (
            "",
            "t : N → N\nt x = x\n\nopen r use x\n".to_string(),
            false,
        ),
    ] {
        let said = refusal(decl(
            &check_alone(&format!("{lines}{head}{text}"), None),
            "t",
        ));
        assert_eq!(
            said.contains("an `open` or `use` line brings it further down"),
            refused,
            "{text}: {said}"
        );
        assert_eq!(said.is_empty(), !refused, "{text}: {said}");
    }
}

/// Behind the dot of a projection a reserved word is read as a label, and is shown so. A label with a `_` keeps its marks.
#[test]
fn a_reserved_word_is_shown_bare_behind_a_dot() {
    let c = check(
        "record R : Type 1 where\n  «data» : Type 0\n  a_b : Type 0\n\nt : (r : R) → r.«data» → r.a_b\nt r = ?\n\nu : (r : R) → r.data → r.«data»\nu r x = x\n",
    );
    let goal = decl(&c, "t").goals[0].goal_text();
    assert_eq!(goal, "r.data → r.a_b");
    assert_eq!(decl(&c, "u").status, Status::Admitted);
}

/// A trial run that is refused in the declaration's own words does not tell them once more. `one_place_apart` finds the one short place at which two long
/// refusals differ.
#[test]
fn a_trial_runs_note_does_not_repeat_a_long_refusal() {
    let c =
        check("p : (n m : ℕ) → half m ≡ zero → pick n ≡ zero\nunfolding pick\np n m e = rw e\n");
    let p = decl(&c, "p");
    let note = (p.notes.iter().map(|n| &n.1))
        .find(|n| n.contains("a trial run of this declaration"))
        .expect("a trial run's note");
    assert!(
        note.contains("was refused in the same words. It had the line `unfolding pick half`, which may be needed all the same."),
        "{note}"
    );
    assert!(!note.contains("no occurrence"), "{note}");
    use crate::report::one_place_apart;
    let long = |mid: &str| {
        format!(
            "{} {mid} {}",
            "a ".repeat(30).trim_end(),
            "z ".repeat(30).trim_end()
        )
    };
    assert_eq!(
        one_place_apart(&long("x"), &long("y w")),
        Some(("a x z".into(), "a y w z".into()))
    );
    assert_eq!(
        one_place_apart(&long("b. x, y. It"), &long("b. w. It")),
        Some(("x, y".into(), "w".into()))
    );
    assert_eq!(
        one_place_apart(&long("`λ x. f`"), &long("`λ y. f`")),
        Some(("`λ x. f`".into(), "`λ y. f`".into()))
    );
    assert_eq!(one_place_apart(&long("x. y"), &long("w")), None);
    assert_eq!(one_place_apart(&(long("x") + "."), &long("x")), None);
    assert_eq!(one_place_apart(&long("x"), &long("x")), None);
    assert_eq!(one_place_apart("a x z", "a y z"), None);
    assert_eq!(
        one_place_apart(&long("x"), &long("1 2 3 4 5 6 7 8 9")),
        None
    );
}

/// A λ at a path type binds a dimension, and whoever applies its variable is told so.
#[test]
fn a_dimension_takes_no_argument() {
    let c = check("t : (n : ℕ) → n ≡ n\nt n = λ k. k zero\n");
    let said = refusal(decl(&c, "t"));
    assert!(
        said.starts_with("this is a dimension, of type `𝕀`, and takes no argument"),
        "{said}"
    );
}

/// A `use` group with several names that the module does not offer: one check tells them all, the private ones apart from those that are not
/// found. The names that can be had are not listed, nor one twice. A child module is asked of no table.
#[test]
fn a_use_groups_names_that_cannot_be_had_are_told_together() {
    let stopped = |app: &'static str| {
        antt_terms::with_large_stack(move |stack| {
            let low = "pub mod Sub\n\npub data N : Type 0 where\n  z : N\n\npub a : N\na = z\n\npub le_trans : N\nle_trans = z\n\npub ◌≤◌ : N → N → N\n◌≤◌ a b = a\n\npub a≢b : N\na≢b = z\n\npub a!b : N\na!b = z\n\nb : N\nb = z\n\nc : N\nc = z\n";
            let files = [("lib.Low", low), ("lib.Low.Sub", "")];
            let mut low = MemoryModules(
                (files
                    .into_iter()
                    .map(|(m, t)| (m.to_string(), t.to_string())))
                .collect(),
            );
            let c = check_with(app, "lib.App", &mut low, CheckOptions::on(stack));
            c.stopped.expect("the header is refused").message.finding()
        })
    };
    let said = stopped("pub from lib.Low use N, b, a, c, d, z, e, c, Sub\n");
    assert!(
        said.contains("has no `b` that can be named from here: it is private to `lib.Low`"),
        "{said}"
    );
    assert!(
        said.ends_with(". Further on in this line, private: `c`; not found: `d`, `e`"),
        "{said}"
    );
    let said = stopped("pub from lib.Low use b, le-trans\n");
    assert!(
        said.ends_with("not found: `le-trans` (did you mean `le_trans`?)"),
        "{said}"
    );
    let said = stopped("from lib.Low use ◌<=◌\n");
    assert!(said.contains("did you mean `◌≤◌`?"), "{said}");
    let said = stopped("pub from lib.Low use a!=b\n");
    assert!(said.contains("did you mean `a≢b`?"), "{said}");
    // (the first is not found, a later one is private)
    let said = stopped("pub from lib.Low use d, c\n");
    assert!(
        said.contains("has no `d` that can be named from here")
            && said.ends_with(". Further on in this line, private: `c`"),
        "{said}"
    );
    let said = stopped("pub from lib.Low use N, a, d\n");
    assert!(
        said.ends_with("has no `d` that can be named from here"),
        "{said}"
    );
}

/// A variable whose name wants an escape is stated with it where a refusal says that it is not in scope.
#[test]
fn a_variable_that_is_not_in_scope_is_stated_with_its_escape() {
    let c = check(
        "data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nt : («in» : ℕ) → P «in»\nt _ = mk zero\n",
    );
    let said = refusal(decl(&c, "t"));
    assert!(said.contains("`«in»` is not in scope here"), "{said}");
}

/// An index whose type mentions a type of its own block is told that induction-induction is absent, and the second way round passes: raw types, then families over them.
#[test]
fn induction_induction_is_named_and_the_way_round_passes() {
    let c = check_alone(
        "mutual\n  data C : Type 0 where\n    ext : (g : C) → T g → C\n  data T : C → Type 0 where\n    star : (g : C) → T g\n\n\
         mutual\n  data Ctx : Type 0 where\n    nil : Ctx\n    snoc : Ctx → Ty → Ctx\n  data Ty : Type 0 where\n    base : Ctx → Ty\n\n\
         mutual\n  data IsCtx : Ctx → Type 0 where\n    nil : IsCtx nil\n    snoc : (g : Ctx) (a : Ty) → IsCtx g → IsTy g a → IsCtx (snoc g a)\n  \
         data IsTy : Ctx → Ty → Type 0 where\n    base : (g : Ctx) → IsCtx g → IsTy g (base g)\n",
        None,
    );
    let said = refusal(decl(&c, "T"));
    assert!(said.contains("no inductive-inductive types"), "{said}");
    for name in ["Ctx", "Ty", "IsCtx", "IsTy"] {
        assert!(decl(&c, name).errors.is_empty(), "{name}");
    }
}

/// A match on an equation between two constructors of a type with path constructors is refused, and what the refusal advises passes. At another family the advice is an equation.
#[test]
fn an_equation_at_a_type_with_paths_is_told_to_carry_a_family_along() {
    let c = check_alone(
        "data No : Type 0 where\ndata Yes : Type 0 where\n  yes : Yes\n\ndata S : Type 0 where\n  n s : S\n  m : (a : No) (i : 𝕀) → S [ i = 0 ↦ n | i = 1 ↦ s ]\n\n\
         abbrev F : S → Type 0\nF n = Yes\nF s = No\nF (m a i) = elim a [ ]\n\n\
         refused : Id S n s → No\nrefused e = elim e [ ]\n\n\
         advised : Id S n s → No\nadvised e = elim e as (λ k _. F k) [ Prim.refl ↦ yes ]\n\n\
         data P : S → Type 0 where\n  p : P n\n\nother : P s → No\nother x = elim x [ ]\n",
        None,
    );
    let said = refusal(decl(&c, "refused"));
    assert!(said.contains("`elim e as (λ k _. F k)"), "{said}");
    assert!(!said.contains("as a further argument"), "{said}");
    assert!(decl(&c, "advised").errors.is_empty());
    let said = refusal(decl(&c, "other"));
    assert!(said.contains("as a further argument"), "{said}");
}

/// Each refusal says what to write.
#[test]
fn a_refl_at_a_path_a_bare_arrow_and_a_missing_mod_line_are_told_the_way() {
    let said = |c: Checked| {
        let of_decls = c.decls.iter().flat_map(|d| &d.errors);
        (c.stopped.iter().chain(of_decls))
            .map(|e| e.words().into_owned())
            .collect::<String>()
    };
    let path =
        "data N : Type 0 where\n  z : N\n\nt : (i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ]\nt = refl\n";
    let refl = said(check_alone(path, None));
    assert!(
        refl.contains("; bring in the `refl` of paths with a `use` line"),
        "{refl}"
    );
    let arrow = said(check("t : (n m : ℕ) → n ≡ m → m ≡ n\nt n m p = rw ← p\n"));
    assert!(arrow.contains("`rw (← e) t`"), "{arrow}");
    let at_a_function = said(check_alone(
        "data N : Type 0 where\n  z : N\n\nt : N → N\nt = refl\n",
        None,
    ));
    assert!(!at_a_function.contains("of paths"), "{at_a_function}");
    let tree = super::modules::Tree::new(
        "no-mod-line",
        &[
            ("antt-project.json", r#"{"name":"lib"}"#),
            ("src/Lib.antt", "pub mod R\n"),
            ("src/Laws.antt", "abbrev pub x : Type 1\nx = Type 0\n"),
            ("src/R.antt", "from lib.Laws use x\n\ny : Type 1\ny = x\n"),
        ],
    );
    // (the tree's maker gives every file its line)
    std::fs::write(tree.path("src/Lib.antt"), "pub mod R\n").unwrap();
    let line = said(super::modules::check_file(&tree, "src/R.antt"));
    assert!(line.contains("`lib` wants `mod Laws`"), "{line}");
}

/// `V`, `vin`, `vproj`, `in_s` and `out_s` are names of `Prim`: a text may bind or declare them, reaches the form by `Prim.V`, and is shown it so.
#[test]
fn the_names_of_the_forms_that_bind_nothing_may_be_shadowed() {
    let c = check(
        "dim : (V : Type 0) → V → V\ndim V vin = vin\n\nrecord R : Type 0 where\n  out_s : ℕ\n\ninS : R → ℕ\ninS vproj = vproj.out_s\n",
    );
    let admitted = c.decls.iter().all(|d| d.status == Status::Admitted);
    assert!(
        c.stopped.is_none() && admitted,
        "{:?} {:#?}",
        c.stopped,
        c.decls
    );
    let line = "(V : Type 0) (e : Equiv V V) (i : 𝕀) → Prim.V i V V e → ℕ";
    let c = check(&format!(
        "t : {line}\nt V e i vproj = Prim.vproj i vproj e\n"
    ));
    let t = (c.decls.iter().find(|d| d.name == "t")).expect("it is reported");
    let said = t.errors[0].words().into_owned();
    assert!(said.contains("this has type `V`"), "{said}");
    let c = check(&format!("t : {line}\nt V e i x = x\n"));
    let t = (c.decls.iter().find(|d| d.name == "t")).expect("it is reported");
    let said = t.errors[0].words().into_owned();
    assert!(said.contains("`Prim.V i V V e`"), "{said}");
    let line = line
        .replace("(V :", "(Prim V :")
        .replace("Prim.V", "package.Prim.V");
    let c = check(&format!("t : {line}\nt Prim V e i x = x\n"));
    let t = (c.decls.iter().find(|d| d.name == "t")).expect("it is reported");
    let said = t.errors[0].words().into_owned();
    assert!(said.contains("`package.Prim.V i V V e`"), "{said}");
    let c = check(&format!(
        "Prim : ℕ\nPrim = zero\n\nt : {}\nt V e i x = x\n",
        line.replace("(Prim V :", "(V :")
    ));
    let t = (c.decls.iter().find(|d| d.name == "t")).expect("it is reported");
    let said = t.errors[0].words().into_owned();
    assert!(said.contains("`package.Prim.V i V V e`"), "{said}");
    // (a `let` ends a call, as it ended the keyword's form)
    let c = check(
        "u : (A : Type 0) (e : Equiv A A) (i : 𝕀) → (V i A A let y = e in y) → A\nu A e i v = vproj i v let y = e in y\n",
    );
    let admitted = c.decls.iter().all(|d| d.status == Status::Admitted);
    assert!(c.stopped.is_none() && admitted, "{:#?}", c.decls);
    let short = check("t : Type 1\nt = V ℕ\n");
    assert!(
        format!("{:?}", short.decls).contains("V r A B e"),
        "{:#?}",
        short.decls
    );
}

/// Three kindred cases: a constructor that is spelled like a derived definition is read behind its type, `refl` at a path in any type, and a child module named `Prim`.
#[test]
fn a_derived_name_a_path_in_any_type_and_a_child_named_prim() {
    let c = check(
        "data T : Type 0 where\n  Above Below : T\n\nx : T\nx = T.Below\n\ny : T\ny = Below\n",
    );
    let status = |name: &str| (c.decls.iter().find(|d| d.name == name)).expect("it is reported");
    assert_eq!(status("x").status, Status::Admitted);
    assert_eq!(status("y").status, Status::Admitted);
    let c = check_alone(
        "t : (A : Type 0) (a : A) → Path A a a\nt A a = refl\n",
        None,
    );
    let said = c.decls[0].errors[0].words().into_owned();
    assert!(said.contains("the `refl` of paths"), "{said}");
    let tree = super::modules::Tree::new(
        "a-child-named-prim",
        &[
            ("antt-project.json", r#"{"name":"lib"}"#),
            ("src/C/Prim.antt", ""),
            (
                "src/C.antt",
                "t : (Equiv A : Type 0) → package.Prim.Equiv A A → A\nt Equiv A e = e\n",
            ),
        ],
    );
    let c = super::modules::check_file(&tree, "src/C.antt");
    let said = c.decls[0].errors[0].words().into_owned();
    assert!(said.contains("`package.Prim.Equiv A A`"), "{said}");
}

/// A projection by a label that no record in reach has is told the record's fields: those that can be named there, and of many those that begin most like the label.
#[test]
fn a_field_that_is_nowhere_is_told_the_fields_that_there_are() {
    let fields: String = (0..44).map(|k| format!("  step-{k} : ℕ\n")).collect();
    let c = check(&format!(
        "record R : Type 0 where\n{fields}  if-k-eq-LEAF : ℕ\n  if-i-len : ℕ\n\nt : R → ℕ\nt r = r.if-k-eq2\n"
    ));
    let t = (c.decls.iter().find(|d| d.name == "t")).expect("it is reported");
    let said = t.errors[0].words().into_owned();
    assert!(
        said.contains(" named here are `if-k-eq-LEAF`, `if-i-len`, `step-0`, ")
            && said.ends_with("`step-37`, and 6 more"),
        "{said}"
    );
    let low = "pub record S : Type 1 where\n  pub seen : Type 0\n  kept : Type 0\n\npub record H : Type 1 where\n  kept : Type 0\n";
    let files = [("lib", "pub mod Low\npub mod App\n"), ("lib.Low", low)];
    let app =
        "from lib.Low use S, H\n\ns : S → Type 0\ns r = r.nope\n\nh : H → Type 0\nh r = r.nope\n";
    let c = super::modules::run_as(&files, "lib.App", app);
    let said = |name| super::modules::told_of(&c, name).1.expect("refused").1;
    let some = "record `S` has no field `nope` — the fields that can be named here are `seen`";
    assert_eq!(said("s"), some);
    let none = "record `H` has no field `nope` — it has no field that can be named here";
    assert_eq!(said("h"), none);
    // a label that is nearly right, wherever a field is named
    let records = "record R : Type 0 where\n  in_ok-new : ℕ\n  other : ℕ\n\nabbrev L : Type 0\nL = record { in_ok-new : ℕ }\n\n";
    for text in [
        "t : R → ℕ\nt r = r.in_ok_new\n",
        "t : L → ℕ\nt r = r.in_ok_new\n",
        "t : R\nt = record { in_ok_new = zero; other = zero }\n",
        "t : L\nt = record { in_ok_new = zero }\n",
    ] {
        let said = refusal(decl(&check(&format!("{records}{text}")), "t"));
        assert!(said.contains(" (did you mean `in_ok-new`?) — "), "{said}");
    }
}

/// The commonest slips of an agent that wrote proofs of whole crates: a wrong count of projections, a tuple too long, a misspelled name behind a module.
#[test]
fn a_field_at_another_depth_a_tuple_too_long_and_a_name_nearly_right() {
    const RECORDS: &str = "record A : Type 0 where\n  x : ℕ\n\nrecord B (n : ℕ) : Type 0 where\n  before : A\n  y : ℕ\n\nrecord C : Type 0 where\n  before : B zero\n  z : ℕ\n\n";
    for (body, told) in [
        ("c.x", "further in has one: write `.before.before.x`"),
        ("c.before.x", "further in has one: write `.before.x`"),
        (
            "c.before.before.z",
            "leave out the `.before.before` in front of `.z`",
        ),
        (
            "c.before.before.y",
            "leave out the `.before` in front of `.y`",
        ),
    ] {
        let c = check(&format!("{RECORDS}t : C → ℕ\nt c = {body}\n"));
        let t = (c.decls.iter().find(|d| d.name == "t")).expect("it is reported");
        let said = t.errors[0].words().into_owned();
        assert!(said.contains(told), "{body}: {said}");
    }
    // (no advice to leave out what the text does not write: an opened name is a projection too)
    let opened = "mod _ (c : C) where\n  open c use before as q\n\n  t : ℕ\n  t = q.before.z\n";
    let c = check(&format!("{RECORDS}{opened}"));
    let t = (c.decls.iter().find(|d| d.name == "t")).expect("it is reported");
    let of_a = "record `A` has no field `z` — the fields that can be named here are `x`";
    assert_eq!(&*t.errors[0].words(), of_a);
    let in_a_comment = opened.replace("q.before.z", "(q -- was c.before\n    ).z");
    let c = check(&format!("{RECORDS}{in_a_comment}"));
    let t = (c.decls.iter().find(|d| d.name == "t")).expect("it is reported");
    let of_b = "record `B` has no field `z` — the fields that can be named here are `before`, `y`";
    assert_eq!(&*t.errors[0].words(), of_b);
    let c = check("t : ℕ × (ℕ × ℕ)\nt = (zero , zero , zero)\n");
    let t = (c.decls.iter().find(|d| d.name == "t")).expect("it is reported");
    let said = t.errors[0].words().into_owned();
    assert!(said.contains("a tuple inside the tuple"), "{said}");
    let tree = super::modules::Tree::new(
        "a-name-nearly-right",
        &[
            ("antt-project.json", r#"{"name":"lib"}"#),
            (
                "src/M.antt",
                "abbrev pub length-set : Type 1\nlength-set = Type 0\n",
            ),
            ("src/L.antt", "from lib.M use length-sets\n"),
            ("src/T.antt", "t : Type 1\nt = lib.M.lengthSet\n"),
        ],
    );
    for file in ["src/L.antt", "src/T.antt"] {
        let c = super::modules::check_file(&tree, file);
        let first = c
            .stopped
            .iter()
            .chain(c.decls.iter().flat_map(|d| &d.errors));
        let said: String = first.map(|e| e.words().into_owned()).collect();
        assert!(said.contains("did you mean `length-set`?"), "{said}");
    }
}

/// A binder that does not fit a constructor's field or a section's place is told the `unfolding` line for the field's type.
#[test]
fn a_binder_at_a_shut_field_is_told_what_to_unfold() {
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n\nK : Type 0\nK = ℕ\n\ndata B : Type 0 where\n  one : K → B\n\n\
        infixl 5 ◌⊕◌\n◌⊕◌ : K → K → B\na ⊕ b = one a\n\n";
    for text in ["t : ℕ → B\nt = one\n", "t : K → ℕ → B\nt k = (k ⊕◌)\n"] {
        let src = format!("{head}{text}");
        let c = antt_terms::with_large_stack(move |stack| crate::session::check_file(&src, stack));
        let said = c.decls.last().expect("t").errors[0].words().to_string();
        assert!(said.starts_with("write the line `unfolding K`"), "{said}");
    }
}

/// A name that a module lacks, and that none of its names is near, is told the names that begin alike, the most alike first: on a `use` line and in a term. No private name is among them.
#[test]
fn a_name_that_a_module_lacks_is_told_those_that_begin_alike() {
    let item =
        |mark: &str, name: &str| format!("abbrev {mark}{name} : Type 1\n{name} = Type 0\n\n");
    let low: String = ["left", "length-map", "length-app-nil", "lemma"]
        .map(|name| item("pub ", name))
        .concat()
        + &item("", "length-append-kept");
    let files = [("lib", "pub mod Low\npub mod App\n"), ("lib.Low", &*low)];
    let alike = "from here (names in it that begin alike: `length-app-nil`, `length-map`)";
    for (app, end) in [
        ("from lib.Low use length-append\n", alike),
        ("t : Type 1\nt = lib.Low.lengthAppend\n", alike),
        ("from lib.Low use lens\n", "that can be named from here"),
    ] {
        let c = super::modules::run_as(&files, "lib.App", app);
        let mut errors = (c.stopped.iter()).chain(c.decls.iter().flat_map(|d| &d.errors));
        let said = errors.next().expect("refused").words().into_owned();
        assert!(said.ends_with(end), "{said}");
    }
}

/// Refusals that could send a writer the wrong way: each text is told the way out, and the text that takes it is admitted.
#[test]
fn a_system_a_paths_end_and_a_dependent_field_are_told_the_way() {
    let circle = "data S : Type 0 where\n  base : S\n  loop : base ≡ base\n\n";
    let at = "abbrev at : (φ : 𝔽) → ([ φ ] → ℕ) → ℕ → [ φ ] → ℕ\nat φ u n = u\n\nabbrev on : (φ : 𝔽) → ([ φ ] → ℕ) → [ φ ] → ℕ\non φ u = u\n\n\
              t : (i : 𝕀) → [ i = 0 ] → ℕ\n";
    let fin = "data Fin : ℕ → Type 0 where\n  fz : {n : ℕ} → Fin (suc n)\n  fs : {n : ℕ} → Fin n → Fin (suc n)\n\n\
               abbrev pred : {n : ℕ} → Fin n → Fin (suc n) → Fin n\npred d fz = d\npred d (fs i) = i\n\n\
               t : {n : ℕ} (i j : Fin n) → fs i ≡ fs j → i ≡ j\n";
    let system = "if the system is an argument, put it in parentheses";
    for (above, wrong, told, right) in [
        (
            at,
            "t i = at (i = 0) [ i = 0 ↦ zero ] zero",
            system,
            "t i = at (i = 0) ([ i = 0 ↦ zero ]) zero",
        ),
        (
            at,
            "t i = on (i = 0) [ i = 0 ↦ zero ]",
            system,
            "t i = on (i = 0) ([ i = 0 ↦ zero ])",
        ),
        (
            &*format!("{circle}t : S → ℕ\nt base = zero\n"),
            "t (loop i) = refl {a = t base} i",
            "if the call passes an end of `loop`",
            "t (loop i) = refl {a = zero} i",
        ),
        (
            fin,
            "t i j p = cc",
            "define by cases an `abbrev`",
            "t i j p = λ k. pred i (p k)",
        ),
    ] {
        let said = refusal(decl(&check(&format!("{above}{wrong}\n")), "t"));
        assert!(said.contains(told), "{wrong}: {said}");
        let c = check(&format!("{above}{right}\n"));
        assert_eq!(decl(&c, "t").status, Status::Admitted, "{right}");
    }
    // (a dimension that is an argument is no end of a path)
    let c = check("t : ℕ → 𝕀 → ℕ\nt zero i = zero\nt (suc n) i = t (suc (suc n)) i\n");
    assert!(!refusal(decl(&c, "t")).contains("passes an end"));
}

/// Each wrong text is told a way out, and the text that takes it is admitted.
#[test]
fn a_class_a_call_and_a_hypothesis_are_told_a_way_that_passes() {
    let list = "data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\n";
    let laws = "w : ℕ → ℕ\nw n = zero\n\nlaw : (n : ℕ) → w (suc n) ≡ w n\nunfolding w\nlaw n = refl\n\nfar : {m : ℕ} (n c : ℕ) → c ≡ m → w n ≡ zero\nunfolding w\nfar n c e = refl\n\n\
                id' {ℓ} : (A : Type ℓ) → A → A\nid' A a = a\n\nv : ℕ → ℕ\nv n = suc zero\n\nup : (n : ℕ) → v n ≡ suc (w n)\nunfolding v w\nup n = refl\n\n\
                abbrev F : ℕ → ℕ → ℕ\nF m zero = zero\nF m (suc k) = v m\n\n";
    for (above, wrong, told, right) in [
        (
            laws,
            "t : (P : ℕ → Type 0) (n : ℕ) → P (w (suc n)) → P (w n)\nt P n h = rw law at id' {0} (P (w (suc n))) h",
            "`at` takes one item, here `id'`",
            "t : (P : ℕ → Type 0) (n : ℕ) → P (w (suc n)) → P (w n)\nt P n h = rw law at (id' {0} (P (w (suc n))) h)",
        ),
        (
            laws,
            "t : (P : ℕ → ℕ → Type 0) (m n : ℕ) → P (F m (v m)) (suc (w n)) → P (F m (v m)) (v n)\nt P m n h = rw up h",
            "rewrote `v m`, one of several parts that fit",
            "t : (P : ℕ → ℕ → Type 0) (m n : ℕ) → P (F m (v m)) (suc (w n)) → P (F m (v m)) (v n)\nt P m n h = rw (up n) h",
        ),
        (
            laws,
            "t : (k : ℕ) → w k ≡ zero\nt k = rw far refl",
            "argument 1 (`m`) of the 4",
            "t : (k : ℕ) → w k ≡ zero\nt k = rw (far {m = k} _ k refl) refl",
        ),
        (
            list,
            "t : (k : ℕ) {A : Type 0} → A → L A\nt = elim [ zero ↦ λ a. nil | suc (k → r) ↦ λ a. cons a (r a) ]",
            "give it `{A}` as an explicit argument, as in `r _ …`",
            "t : (k : ℕ) {A : Type 0} → A → L A\nt = elim [ zero ↦ λ a. nil | suc (k → r) ↦ λ a. cons a (r _ a) ]",
        ),
        (
            list,
            "t : ℕ → ℕ → {A : Type 0} → A → L A\nt = λ n. let m = n in elim [ zero ↦ λ a. nil | suc (k → r) ↦ λ a. cons a (r a) ]",
            "give it `{A}` as an explicit argument, as in `r _ …`",
            "t : ℕ → ℕ → {A : Type 0} → A → L A\nt = λ n. let m = n in elim [ zero ↦ λ a. nil | suc (k → r) ↦ λ a. cons a (r _ a) ]",
        ),
        (
            list,
            "t : {A B : Type 0} → L A → L B → L B\nt = elim [ nil ↦ λ m. m | cons a (l → r) ↦ λ m. r m ]",
            "bind them on the left",
            "t : {A B : Type 0} → L A → L B → L B\nt {A} {B} = elim [ nil ↦ λ m. m | cons a (l → r) ↦ λ m. r m ]",
        ),
    ] {
        let said = refusal(decl(&check(&format!("{above}{wrong}\n")), "t"));
        assert!(said.contains(told), "{wrong}: {said}");
        let c = check(&format!("{above}{right}\n"));
        assert_eq!(decl(&c, "t").status, Status::Admitted, "{right}");
    }
    // (where these do not bear, they are not said)
    for (text, unsaid) in [
        (
            "t : (bare : (n : ℕ) → n ≡ w n) (P : ℕ → Type 0) (n : ℕ) → (ℕ → P n) → P (w n)\nt bare P n h = rw bare at h zero",
            "takes one item",
        ),
        (
            "data W : Type 0 where\n  leaf : W\n  node : (ℕ → W) → W\n\nt : W → {A : Type 0} → A → A\nt = elim [ leaf ↦ λ a. a | node (g → r) ↦ λ a. r leaf _ a ]",
            "is a variable",
        ),
    ] {
        let said = refusal(decl(&check(&format!("{laws}{text}\n")), "t"));
        assert!(!said.contains(unsaid), "{said}");
    }
}

/// A side that is not computed is told so.
#[test]
fn a_side_that_is_not_computed_is_told() {
    let [x, y, z] = ["x", "y", "z"].map(|it| it.repeat(30));
    let c = check(&format!(
        "Hom : ℕ → ℕ → Type 0\nHom x y = ℕ\n\nabbrev Arrow : ℕ → ℕ → Type 0\nArrow x y = Hom x y\n\nabbrev To : ℕ → ℕ → Type 0\nTo x y = Hom x y\n\n\
         comp : {{x y z : ℕ}} → Arrow x y → Arrow y z → ℕ\ncomp f g = zero\n\n\
         t : ({x} {y} {z} : ℕ) → To {x} {y} → To {y} {z} → ℕ\nt {x} {y} {z} f g = comp g f\n"
    ));
    let said = refusal(decl(&c, "t"));
    assert!(said.contains("with a `?` is not computed"), "{said}");
}

/// A name whose line in a block was refused is told to mend that line.
#[test]
fn a_name_whose_line_was_refused_is_told_the_way_on() {
    let blocks =
        "mod P where\n  pub p : ℕ\n  p = zero\n\nmod Q where\n  pub from P use p, nope\n\n";
    let said = refusal(decl(&check(&format!("{blocks}t : ℕ\nt = Q.p\n")), "t"));
    assert!(said.contains("or mend that line"), "{said}");
}
