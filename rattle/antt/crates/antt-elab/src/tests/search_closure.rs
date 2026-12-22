// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search` asks congruence closure at its own goal, once, after all its searches (spec §4.13, "The closure"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Status, check_file};

/// `E` is the enum of Rattle's plainest contract: `match p { P(y) => y, Q => 0 }` under `requires p ≡ P w ensures r ≡ w`. `Kind` and `code-of` are a table function's: in an arm of
/// `match k { .. }` the need is `zero ≡ code-of k`, and a hypothesis has the arm's equation. `endless` computes for longer than a call may take.
const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data E : Type 0 where
  P : ℕ → E
  Q : E

data Kind : Type 0 where
  A : Kind
  B : Kind
  C : ℕ → Kind

abbrev code-of : Kind → ℕ
code-of A = zero
code-of B = suc zero
code-of (C n) = n

record Arm (k v : Kind) : Type 0 where
  given : k ≡ v

abbrev pick : ℕ → ℕ → ℕ
pick x _ = x

abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

abbrev idle : ℕ → ℕ
idle zero = zero
idle (suc n) = idle n

abbrev endless : ℕ
endless = idle (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (suc zero)))))))))))))))))))))))))))

record Known : Type 0 where
  p : E
  y : ℕ
  w : ℕ
  matched : p ≡ P y
  required : p ≡ P w

abbrev T : ℕ → Type 0
T zero = ℕ → ℕ
T (suc _) = ℕ
"#;

/// What became of `it`, which `text` declares.
struct Told {
    status: Status,
    /// of its first error: the kind, what it found, and all its words
    kind: Option<EK>,
    found: String,
    words: String,
    notes: Vec<String>,
}

fn told(text: &str) -> Told {
    let src = format!("{PRE}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("`it` has a report");
        let first = d.errors.first();
        Told {
            status: d.status,
            kind: first.map(|e| e.kind.clone()),
            found: first.map(|e| e.message.finding()).unwrap_or_default(),
            words: first.map(|e| e.words().into_owned()).unwrap_or_default(),
            notes: d.notes.iter().map(|(_, m)| m.to_string()).collect(),
        }
    })
}

#[test]
fn what_only_the_closure_proves() {
    for text in [
        // (the two arms: a constructor is injective; two constructors are apart)
        "it : (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w\nit p y w m r = search",
        "it : (p : E) (w : ℕ) → p ≡ Q → p ≡ P w → zero ≡ w\nit p w m r = search",
        // (by the fields of a hypothesis; by transitivity and congruence alone)
        "it : (c : Known) → c.y ≡ c.w\nit c = search",
        "it : (f : ℕ → ℕ) (a b c : ℕ) → a ≡ b → c ≡ b → f a ≡ f c\nit f a b c p q = search",
        // (by the fields of a listed term and of a listed name that are records, which no hypothesis's field is)
        "it : (f : ℕ → Known) → (f zero).y ≡ (f zero).w\nit f = search (f zero)",
        "axiom known : Known\n\nit : known.y ≡ known.w\nit = search known",
        // (by declared names that are paths as they stand)
        "axiom p : E\naxiom y : ℕ\naxiom w : ℕ\naxiom matched : p ≡ P y\naxiom required : p ≡ P w\n\nit : y ≡ w\nit = search (matched, required)",
        // (A table function's arms. An equation has put a constructor in `k`'s place, and `code-of` computes there: the equation a hypothesis, a field, a field with a bound value, a `let`.)
        "it : (k : Kind) → k ≡ A → zero ≡ code-of k\nit k e = search",
        "it : (k : Kind) (c : Arm k A) → zero ≡ code-of k\nit k c = search",
        "it : (k : Kind) (n : ℕ) (c : Arm k (C n)) → n ≡ code-of k\nit k n c = search",
        "it : (k : Kind) (c : Arm k A) → zero ≡ code-of k\nit k c = let e = c.given in search",
        // (Past the small shares the goal's sides are computed at their heads. Each throws away parts that would take the whole call, and the two are of unlike shapes, so congruence does not do.)
        "it : (c : Known) → pick c.y endless ≡ pick (pick c.w endless) endless\nit c = search",
    ] {
        let it = told(text);
        assert_eq!(
            (it.status, it.kind),
            (Status::Admitted, None),
            "{text}: {}",
            it.found
        );
    }
}

#[test]
fn what_the_closure_does_not_prove_either() {
    // (the false twin of a table function's arm)
    let it = told("it : (k : Kind) (c : Arm k B) → zero ≡ code-of k\nit k c = search");
    assert_eq!(
        (it.status, it.kind),
        (Status::Rejected, Some(EK::NoProofFound)),
        "{}",
        it.found
    );
}

#[test]
fn cc_enters_a_function_type() {
    for text in [
        "it : (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w\nit = cc",
        "it : (y : ℕ) → suc y ≡ zero → ⊥\nit = cc",
        "it : (y w v : ℕ) (f : ℕ → y ≡ w) → w ≡ v → v ≡ y\nit y w v f = cc (f y)",
        "it : (y w : ℕ) → ℕ × (w ≡ y) → y ≡ w\nit y w = cc",
        // (it waits for `x`, as under a λ)
        "wrap : {b c x : ℕ} → (b ≡ x → b ≡ c) → x ≡ c → ℕ\nwrap f p = zero\n\nit : (b c : ℕ) → c ≡ c → ℕ\nit b c p = wrap {b = b} {c = c} (cc) p",
    ] {
        let it = told(text);
        assert_eq!(it.status, Status::Admitted, "{text}: {}", it.found);
    }
    let it = told("it : (y w v : ℕ) → y ≡ w → y ≡ v\nit = cc");
    assert!(it.found.contains("were taken: `y ≡ w`"), "{}", it.found);
}

/// The closure is asked at the call's own goal alone.
#[test]
fn where_the_closure_is_not_asked() {
    for text in [
        // (a lemma's premise)
        "it : (R : ℕ → Type 0) (by : (y w : ℕ) → y ≡ w → R w) (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → R w\nit R by p y w m r = search by",
        // (a function type that ends in a path: `search` enters it, and the closure is not asked under `search`'s own binders)
        "it : (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w\nit p y w = search",
        // (a part that is one)
        "it : (p : E) (y w : ℕ) → (y ≡ y) × (p ≡ P y → p ≡ P w → y ≡ w)\nit p y w = search",
    ] {
        let it = told(text);
        assert_eq!(
            (it.status, it.kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{text}"
        );
        let entered = text.ends_with("w = search");
        assert_eq!(it.found.contains("bind them, `λ x. search …`"), entered);
    }
}

#[test]
fn what_the_refusal_says_of_the_closure() {
    // (there are equations, and they leave the sides apart)
    let apart = told("it : (a b c : ℕ) → a ≡ b → a ≡ c\nit a b c p = search").found;
    assert!(
        apart.contains("Congruence closure does not join the two sides: `cc` in place of `search` goes further, and says which equations it took"),
        "{apart}"
    );
    // (a small share has left something out, so `cc` would compute more)
    let cut_short = told(
        "it : (f : ℕ → ℕ) (a b c : ℕ) → a ≡ b → f (pick a endless) ≡ f c\nit f a b c p = search",
    )
    .found;
    assert!(
        cut_short.contains("`cc` in place of `search` goes further, and says what it left out")
            && cut_short.contains("Not every way was tried"),
        "{cut_short}"
    );
    // (the laws of constructors were broken off)
    let deep = |n: usize| format!("{}zero{}", "(suc ".repeat(n), ")".repeat(n));
    let (l, r) = (deep(500), deep(501));
    let broken_off = told(&format!(
        "it : (k : ℕ) → {l} ≡ {r} → k ≡ zero\nit k e = search"
    ))
    .found;
    assert!(
        broken_off.contains("Not every way was tried"),
        "{broken_off}"
    );
    // (a bound of the walk over the fields leaves something out too)
    let deep = format!("{}ℕ{}", "(ℕ × ".repeat(70), ")".repeat(70));
    let walked = told(&format!("it : (a b : ℕ) → {deep} → T a\nit a b p = search")).found;
    assert!(walked.contains("Not every way was tried"), "{walked}");
    // (they join the sides, and the types bear no proof that is read off: `t` of the equation's line stands at a type that is stuck)
    let ill_typed = told(
        "it : (t : (n : ℕ) → T n) (f : ℕ → ℕ) (m n : ℕ) → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))\nit t f m n p = search",
    )
    .found;
    assert!(
        ill_typed.contains("Congruence closure joins the goal's two sides, but no proof that it gives is well typed"),
        "{ill_typed}"
    );
    // (there is no equation to go by, and then nothing is computed either; the goal is no path)
    for text in [
        "it : (a b : ℕ) → a ≡ b\nit a b = search",
        "it : (f : ℕ → ℕ) (a b : ℕ) → f (pick a endless) ≡ f b\nit f a b = search",
        "it : (a b : ℕ) → a ≡ b → E → ℕ → Known\nit a b p e n = search",
    ] {
        let said = told(text).found;
        assert!(!said.contains("ongruence closure"), "{text}: {said}");
    }
}

/// Nothing bounds one evaluation but the call's ceiling. The closure is asked when the refusal is written: what stops the task in it says that the closure was under way, and what the
/// searches had come to.
#[test]
fn what_stops_the_closure_tells_what_the_searches_had_come_to() {
    let it = told("it : (f : ℕ → ℕ) (x y : ℕ) → x ≡ endless → f x ≡ f y\nit f x y h = search");
    assert_eq!(it.kind, Some(EK::TacticRefused), "{}", it.words);
    for part in [
        "`search` broke off",
        "while deciding whether congruence closure joins the goal's two sides, for `search`",
        "What the searches had come to: `search`: no proof of `f x ≡ f y` was found",
    ] {
        assert!(it.words.contains(part), "{part}: {}", it.words);
    }
}

/// The notes on a proof that the closure found are those on a proof that a search found.
#[test]
fn the_notes_on_a_proof_by_the_closure() {
    let arm = "(p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w";
    let notes = |text: String| {
        let it = told(&text);
        assert_eq!(it.status, Status::Admitted, "{text}: {}", it.found);
        it.notes.join("\n")
    };
    // (an entry that the proof did not take is told as idle, and one that it took is not)
    let idle = notes(format!(
        "it : (lemma : (n : ℕ) → suc n ≡ suc n) {arm}\nit lemma p y w m r = search (lemma, m)"
    ));
    assert!(idle.contains("`search` made no use of `lemma`"), "{idle}");
    assert!(!idle.contains("`m`"), "{idle}");
    // (a listed record of which the proof took a field was of use)
    let record =
        notes("it : (f : ℕ → Known) → (f zero).y ≡ (f zero).w\nit f = search (f zero)".to_string());
    assert!(!record.contains("made no use of"), "{record}");
    // (beside a path that the proof did not take, before the record or after it, the path alone is told; and a listed record of which no field was taken is told)
    let idle_path = "axiom same : zero ≡ zero\n\n";
    for list in ["(f zero, same)", "(same, f zero)"] {
        let beside = notes(format!(
            "{idle_path}it : (f : ℕ → Known) → (f zero).y ≡ (f zero).w\nit f = search {list}"
        ));
        assert!(
            beside.contains("`search` made no use of `same`"),
            "{list}: {beside}"
        );
        assert!(!beside.contains("`f zero`"), "{list}: {beside}");
    }
    // (a term that fills an argument of a lemma which runs forward was of use)
    let forward = notes(
        "record Tag : Type 0 where\n  tag : ℕ\n\ndata V (n : ℕ) : Type 0 where\n  v : V n\n\ndata W (n : ℕ) : Type 0 where\n  w : ℕ → W n\n\n\
         step : ⦃t : Tag⦄ {n : ℕ} → V n → W n\nstep ⦃t⦄ _ = w t.tag\n\nfin : {n : ℕ} → W n → E\nfin _ = Q\n\n\
         it : Tag → V zero → E\nit q x = search only (step, fin, x, q)"
            .to_string(),
    );
    assert!(!forward.contains("made no use of"), "{forward}");
    let other = notes("it : (c d : Known) → c.y ≡ c.w\nit c d = search d".to_string());
    assert!(other.contains("`search` made no use of `d`"), "{other}");
    // (an entry that ends in a path and rewrites nothing is told where no proof is found, which is not so here; a marked one is told in any case)
    let wild = "axiom wild : (n : ℕ) → n ≡ zero\n\n";
    let unmarked = notes(format!("{wild}it : {arm}\nit p y w m r = search wild"));
    assert!(!unmarked.contains("does not rewrite by"), "{unmarked}");
    let marked = notes(format!("{wild}it : {arm}\nit p y w m r = search (← wild)"));
    assert!(marked.contains("`search` does not rewrite by"), "{marked}");
    // (where others read the proof, the note says what found it)
    let read = notes(format!("abbrev it : {arm}\nit p y w m r = search"));
    assert!(
        read.contains("so the proof that it found is part of what others read")
            && read.contains("congruence closure, which found this proof"),
        "{read}"
    );
}

/// A hypothesis that has nothing to do with the goal, and computes to much, took the proof away: it spent the small shares of the closure's first turn
/// before any term was written anew, so that `code-of k` was never computed at `A`. The fault showed after a `match`, where other fields of the context unfold to machine values. The goal's own
/// sides are written anew, and computed, ahead of the rest. By `cc`, which goes on to whole shares, the proof was found, at over a hundred times the steps.
#[test]
fn a_hypothesis_that_computes_to_much_does_not_starve_the_goals_own_sides() {
    const MUCH: &str = "data L : Type 0 where
  nil : L
  cons : ℕ → L → L

abbrev down : ℕ → L
down zero = nil
down (suc n) = cons n (down n)

-- 2 ^ 9
abbrev some : ℕ
some = double (double (double (double (double (double (double (double (double (suc zero)))))))))
";
    for (signature, by) in [
        // (before the arm's equation, and after it)
        (
            "(k : Kind) (xs : L) → xs ≡ down some → k ≡ A → zero ≡ code-of k\nit k xs much arm",
            "search",
        ),
        (
            "(k : Kind) (xs : L) → k ≡ A → xs ≡ down some → zero ≡ code-of k\nit k xs arm much",
            "search",
        ),
        // (the arm's equation is a field of a record; the arm binds a field)
        (
            "(k : Kind) (xs : L) → xs ≡ down some → Arm k B → suc zero ≡ code-of k\nit k xs much arm",
            "search",
        ),
        (
            "(k : Kind) (n : ℕ) (xs : L) → xs ≡ down some → k ≡ C n → n ≡ code-of k\nit k n xs much arm",
            "search",
        ),
        (
            "(k : Kind) (xs : L) → xs ≡ down some → k ≡ A → zero ≡ code-of k\nit k xs much arm",
            "cc",
        ),
        // (the term that is stuck stands under a constructor)
        (
            "(k : Kind) (xs : L) → xs ≡ down some → k ≡ B → suc (suc zero) ≡ suc (code-of k)\nit k xs much arm",
            "search",
        ),
    ] {
        let text = format!("{MUCH}\nit : {signature} = {by}");
        let it = told(&text);
        assert_eq!(it.status, Status::Admitted, "{text}: {}", it.words);
    }
    // (Under a stuck head nothing is computed ahead: a part there may be one that the proof has no need of, and nothing bounds what it takes. `cc` comes to it in its whole turn.)
    let under_a_function = "(f : ℕ → ℕ) (k : Kind) (xs : L) → xs ≡ down (double (double (double some))) → k ≡ A → f zero ≡ f (code-of k)\nit f k xs much arm";
    assert_eq!(
        told(&format!("{MUCH}\nit : {under_a_function} = search")).status,
        Status::Rejected
    );
    assert_eq!(
        told(&format!("{MUCH}\nit : {under_a_function} = cc")).status,
        Status::Admitted
    );
    // (a false twin of each kind is refused)
    for signature in [
        "(k : Kind) (xs : L) → xs ≡ down some → k ≡ B → zero ≡ code-of k\nit k xs much arm",
        "(k : Kind) (n : ℕ) (xs : L) → xs ≡ down some → k ≡ C n → suc n ≡ code-of k\nit k n xs much arm",
    ] {
        let text = format!("{MUCH}\nit : {signature} = search");
        let it = told(&text);
        assert_eq!(
            (it.status, it.kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{text}"
        );
    }
}

/// A constructor's application does not tell its own type, so the closure reads the normal form of the type at which it stands. Where that takes longer than the bound,
/// the reading is thrown away, and the steps are spent all the same. A call of `search` that fails may have many such types in reach: for it the bound is 10,000 steps, where `cc`
/// has 50,000.
#[test]
fn a_type_that_is_long_to_read_costs_search_little() {
    // (each hypothesis stands at a type of its own, whose index is a numeral of 131,072 and more: far longer to read than either bound allows)
    let large = (0..17).fold("(suc zero)".to_string(), |inner, _| {
        format!("(double {inner})")
    });
    let hypotheses: String = (0..8)
        .map(|n| {
            let index = (0..n).fold(large.clone(), |inner, _| format!("(suc {inner})"));
            format!("(t{n} : Tag {index}) → t{n} ≡ tag → ")
        })
        .collect();
    let names: String = (0..8).map(|n| format!("t{n} e{n} ")).collect();
    let text = |call: &str| {
        format!(
            "data Tag (n : ℕ) : Type 0 where\n  tag : Tag n\n\nit : (a b : ℕ) → {hypotheses}a ≡ b\nit a b {names}= {call}"
        )
    };
    let steps = |text: &str| {
        let src = format!("{PRE}\n{text}\n");
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = (c.decls.iter().find(|d| d.name == "it")).expect("`it` has a report");
            (d.status, super::search::own_steps(d))
        })
    };
    let (status, by_search) = steps(&text("search"));
    assert_eq!(status, Status::Rejected);
    // (eight readings that are thrown away)
    assert!(by_search < 120_000, "{by_search} steps");
    let (status, by_cc) = steps(&text("cc"));
    assert_eq!(status, Status::Rejected);
    assert!(by_cc > by_search + 30_000, "{by_cc} steps");
}

#[test]
fn a_type_that_is_left_unread_still_ends_the_first_turn() {
    let large = (0..17).fold("(suc zero)".to_string(), |inner, _| {
        format!("(double {inner})")
    });
    let text = format!(
        "data Tag (n : ℕ) : Type 0 where\n  tag : Tag n\n\ndata Empty : Type 0 where\n\nabbrev seq : ℕ → ℕ → ℕ\nseq zero y = y\nseq (suc _) y = y\n\n\
         abbrev mk : (x : ℕ) → Tag {large}\nmk = λ x. tag\n\n\
         it : (a b : E) (g : (x : ℕ) → Tag {large}) (u v : ℕ) (f : ℕ → ℕ) → mk ≡ g → pick u v ≡ u → ◌≡◌ {{A = ℕ → ℕ}} (λ x. suc (seq endless x)) f → Empty → a ≡ b\n\
         it a b g u v f e1 e2 e3 z = search"
    );
    let told = told(&text);
    assert_eq!(told.status, Status::Admitted, "{}", told.words);
}
