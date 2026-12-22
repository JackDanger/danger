// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tactic is an item of a module (spec §4.13): `rw`, `rw⁻¹`, `simp`, `search`, `grw`, `cc` and `omega` are names that `Prim` exports.
//! Here: how the names are brought in, renamed, qualified, handed on and shadowed, and how a call takes its items. What
//! the tactics do is `rw.rs`'s, `rw_list.rs`'s, `simp.rs`'s, `search.rs`'s, `grw.rs`'s and `cc.rs`'s.

use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

/// Check `entry` as the module `M` beside the modules `files`.
fn run(files: &[(&str, &str)], entry: &str) -> Checked {
    let map: Map<String, String> = (files.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let entry = entry.to_string();
    antt_terms::with_large_stack(move |stack| {
        check_with(
            &entry,
            "M",
            &mut MemoryModules(map),
            CheckOptions::on(stack),
        )
    })
}

/// What stopped the file, or the first error of its first rejected declaration; empty if it is accepted.
fn refusal(c: &Checked) -> String {
    if let Some(e) = &c.stopped {
        return e.message.finding();
    }
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
        .find_map(|d| d.errors.first())
        .map_or(String::new(), |e| e.message.finding())
}

/// `header`, the small library, then `decls`.
fn text(header: &str, decls: &str) -> String {
    format!("{header}{PRE}{decls}")
}

#[track_caller]
fn accepted(header: &str, decls: &str) {
    let src = text(header, decls);
    assert_eq!(refusal(&run(&[], &src)), "", "in {header}{decls}");
}

#[track_caller]
fn refused(header: &str, decls: &str, with: &str) {
    let why = refusal(&run(&[], &text(header, decls)));
    assert!(
        why.contains(with),
        "expected {with:?} in {why:?}\nfor {header}{decls}"
    );
}

/// No tactic chooses what was left out outside its call, so the refusal begins with what to write, and where.
#[test]
fn a_call_that_went_without_a_blank_says_first_what_to_write() {
    let known = "axiom P : ℕ → Type 0\naxiom f : ℕ → ℕ\naxiom lp : P zero → f zero ≡ zero\naxiom f0 : f zero ≡ zero\n\
        axiom index : {n : ℕ} → (P n → f zero ≡ zero) → ℕ\naxiom at_f : {n : ℕ} → f n ≡ zero → ℕ\n\
        data Bx {ℓ} : Type ℓ where\n  bx : Bx\naxiom needs : Bx {1} → f zero ≡ zero\naxiom use_l {ℓ} : (Bx {ℓ} → f zero ≡ zero) → ℕ\n";
    let (n, level) = (
        "the implicit argument {n} of",
        "the level argument {ℓ} of `use_l`",
    );
    for (body, what, edit) in [
        (
            "index (λ p. rw (lp, p))",
            format!("{n} `index`"),
            "`index {n = …}`",
        ),
        (
            "index (λ p. simp (lp, p))",
            format!("{n} `index`"),
            "`index {n = …}`",
        ),
        (
            "index (λ p. search lp)",
            format!("{n} `index`"),
            "`index {n = …}`",
        ),
        (
            "index (λ p. first_of (assumption, search lp))",
            format!("{n} `index`"),
            "`index {n = …}`",
        ),
        ("at_f (cc f0)", format!("{n} `at_f`"), "`at_f {n = …}`"),
        ("at_f (grw f0)", format!("{n} `at_f`"), "`at_f {n = …}`"),
        (
            "use_l (λ x. simp (needs, x))",
            level.into(),
            "`use_l { … }`",
        ),
        ("use_l (λ x. search needs)", level.into(), "`use_l { … }`"),
    ] {
        let src = text("", &format!("{known}t : ℕ\nt = {body}\n"));
        let c = run(&[], &src);
        let e = &c.decls.last().expect("t").errors[0];
        let first = crate::report::laid_out(&e.message, 0).remove(0);
        let begins = format!(
            "write {what} at {}:5, which no tactic chooses",
            src.lines().count()
        );
        assert!(first.starts_with(&begins), "{body}: {first}");
        assert!(
            first.find(edit).is_some_and(|at| at < 200),
            "{body}: {first}"
        );
        assert_eq!(e.message.since(), crate::message::Since::Whole, "{body}");
    }
    // (where nothing occurs in a closed goal, a blank beside the call does not lead)
    let beside = run(
        &[],
        &text(
            "",
            &format!("{known}t : P zero → P zero\nt p = let x : ℕ = _ in rw f0 p\n"),
        ),
    );
    let beside = beside.decls.last().expect("t").errors[0]
        .message
        .to_string();
    assert!(
        beside.starts_with("`rw`: no occurrence")
            && beside.contains("(this may not bear on the refusal: write the `_` at"),
        "{beside}"
    );
    // (its own blank is the call's to find)
    let own = refusal(&run(
        &[],
        &text("", &format!("{known}t : f zero ≡ zero\nt = rw (lp _)\n")),
    ));
    assert!(!own.contains("no tactic chooses"), "{own}");
}

/// A term whose type waits under a blank at other blanks waits for that head.
#[test]
fn an_entry_waits_for_the_head_of_its_arguments_type() {
    let known = "data Q {α : Type 0} (r : α → α → Type 0) : Type 0 where\n  mk : α → Q r\n\
        axiom sound : {α : Type 0} {r : α → α → Type 0} {a b : α} → r a b → Path (Q r) (mk a) (mk b)\n\
        t : (A : Type 0) (R : A → A → Type 0) (a b : A) (f : Q R → ℕ) → R a b → f (mk a) ≡ f (mk b)\n";
    for body in [
        "simp (sound r)",
        "cc (sound r)",
        "search (sound r)",
        "simp (sound {a = a} r)",
        "let p = sound r in simp p",
    ] {
        let c = run(&[], &text("", &format!("{known}t A R a b f r = {body}\n")));
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        assert!(
            said.contains("as `sound {r = …}`") && !said.contains("argument {b}"),
            "{body}: {said}"
        );
    }
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

abbrev +-suc : (n k : ℕ) → n + suc k ≡ suc (n + k)
+-suc zero k = refl
+-suc (suc n) k = ap suc (+-suc n k)

";

const GOAL: &str = "(f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k";

/// The three names are in scope in every file, and each can be written qualified.
#[test]
fn prim_exports_the_tactics() {
    for call in [
        "rw +-zero refl",
        "rw⁻¹ (← +-zero) refl",
        "simp +-zero refl",
        "Prim.rw +-zero refl",
        "Prim.rw⁻¹ (← +-zero) refl",
        "Prim.simp +-zero refl",
    ] {
        accepted("", &format!("t : {GOAL}\nt f k = {call}\n"));
    }
}

/// `use` brings a tactic in like any name, also under another name; the other name takes the items by the same shapes.
#[test]
fn a_use_line_brings_a_tactic_in_and_renames_it() {
    accepted(
        "from Prim use rw\n",
        &format!("t : {GOAL}\nt f k = rw +-zero refl\n"),
    );
    accepted(
        "from Prim use rw as rewrite, simp as normalize\n",
        &format!(
            "t : {GOAL}\nt f k = rewrite +-zero refl\n\nu : {GOAL}\nu f k = normalize +-zero refl\n\n\
             v : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k\nv P k h = rewrite +-zero at h\n"
        ),
    );
    accepted(
        "from Prim use rw as rewrite\n",
        &format!("t : {GOAL}\nt f k = rewrite +-zero\n"),
    );
}

/// `pub use` hands a tactic on: another module takes it from there. Without `pub` the line's name is private, as any is.
#[test]
fn a_module_hands_a_tactic_on() {
    let entry = |line: &str| text(line, &format!("t : {GOAL}\nt f k = rewrite +-zero refl\n"));
    let open = [("L", "pub from Prim use rw as rewrite\n")];
    assert_eq!(refusal(&run(&open, &entry("from L use rewrite\n"))), "");
    let qualified = text(
        "use L\n",
        &format!("t : {GOAL}\nt f k = L.rewrite +-zero refl\n"),
    );
    assert_eq!(refusal(&run(&open, &qualified)), "");
    let shut = [("L", "from Prim use rw as rewrite\n")];
    let why = refusal(&run(&shut, &entry("from L use rewrite\n")));
    assert!(
        why.contains("has no `rewrite` that can be named from here"),
        "{why}"
    );
}

/// A name of the file's own shadows the tactic, as it shadows any name of `Prim`: a definition, a binder, a pattern's
/// variable, a constructor. `Prim.rw` still reaches the tactic. A field may be so called: it brings no bare name into scope.
#[test]
fn a_name_of_ones_own_shadows_a_tactic() {
    accepted(
        "",
        &format!(
            "rw : ℕ → ℕ → ℕ\nrw a b = a\n\nuses : ℕ\nuses = rw zero (suc zero)\n\nbare : ℕ → ℕ → ℕ\nbare = rw\n\n\
             t : {GOAL}\nt f k = Prim.rw +-zero refl\n"
        ),
    );
    accepted(
        "",
        "b : ℕ → ℕ\nb = λ simp. simp\n\nc : (rw : ℕ) → ℕ\nc rw = rw\n\nd : ℕ → ℕ\nd = λ n. let rw⁻¹ = n in rw⁻¹\n",
    );
    accepted(
        "",
        "data D : Type 0 where\n  rw : D\n  simp : D → D\n\nx : D\nx = simp rw\n",
    );
    accepted(
        "",
        "record R : Type 0 where\n  rw : ℕ\n\nx : R\nx = record { rw = zero }\n\ny : ℕ\ny = x.rw\n\nz : R → ℕ\nz = R.rw\n",
    );
    // (under the binder the name is the variable: it takes no items)
    let under = text(
        "",
        &format!("t : (rw : ℕ) → {GOAL}\nt rw f k = rw +-zero refl\n"),
    );
    assert_ne!(refusal(&run(&[], &under)), "");
    // an operator may have the word as a part
    accepted(
        "",
        "infix 5 ◌rw◌\n◌rw◌ : ℕ → ℕ → ℕ\na rw b = a\n\nx : ℕ\nx = zero rw zero\n",
    );
}

/// A tactic is no term.
#[test]
fn a_tactic_is_no_term() {
    let no_term = "is a tactic, not a term: it cannot be named by itself, passed or applied in part. A call is written `";
    refused("", "x : ℕ\nx = rw\n", no_term);
    refused("", "x : ℕ\nx = (rw)\n", no_term);
    refused("", "x : ℕ\nx = Prim.rw\n", no_term);
    refused("", "x : ℕ → ℕ\nx = λ n. suc rw\n", no_term);
    // (nor among arguments)
    refused(
        "",
        "ap2 : (ℕ → ℕ) → ℕ → ℕ\nap2 g n = g n\n\nx : ℕ\nx = ap2 simp zero\n",
        "`simp` is an argument here",
    );
    // what is no atom is told so
    refused(
        "",
        &format!("t : {GOAL}\nt f k = rw +-zero {{ℕ}}\n"),
        "an argument here is one name or stands in parentheses: put them round the whole argument",
    );
}

/// How a call takes its items: one item for a place; what ends a sequence is the
/// last atom; further items apply the call; the operators of the sequence are resolved around it.
#[test]
fn a_call_takes_its_items_by_its_shape() {
    accepted(
        "",
        "t : (f : ℕ → ℕ) (k n : ℕ) → f (k + zero + suc n) ≡ f (suc (k + n))\nt f k n = rw +-zero (rw +-suc refl)\n",
    );
    accepted(
        "",
        "t : (k : ℕ) → (f : ℕ → ℕ) → f (k + zero) ≡ f k\nt k = rw +-zero λ f. refl\n",
    );
    // `rw L at h` synthesizes, so it can be applied and can stand beside an operator
    accepted(
        "",
        "t : (P : ℕ → Type 0) (k : ℕ) → (ℕ → P (k + zero)) → P k\nt P k h = rw +-zero at h zero\n\n\
         u : (k : ℕ) → (k + zero ≡ k → ℕ) → ℕ\nu k g = zero + rw +-zero at g refl\n",
    );
}

/// A part that comes after the start of an operator ends a call, but for a word of the call's shape; one that is an option's word is refused.
/// A part that only begins an operator is no argument.
#[test]
fn an_operators_part_ends_a_call() {
    const OPS: &str = "infixr 2 ◌by⟨◌⟩◌\n◌by⟨◌⟩◌ : (a : ℕ) → a + zero ≡ a → ℕ → ℕ\na by⟨ p ⟩ c = c\n\n\
                       ⌈◌⌉ : ℕ → ℕ\n⌈ n ⌉ = n\n\n∣◌∣ : ℕ → ℕ\n∣ n ∣ = n\n\ninfixl 5 ◌at◌\n◌at◌ : ℕ → ℕ → ℕ\n◌at◌ a b = a\n\n\
                       infixl 5 ◌depth◌\n◌depth◌ : ℕ → ℕ → ℕ\n◌depth◌ a b = a\n\n";
    for term in [
        "search + k",
        "(search) depth 7",
        "⌈ search ⌉",
        "∣ search ∣",
        "k by⟨ rw p ⟩ k",
        "let h : k ≡ k = rw +-zero at p in k",
    ] {
        accepted(
            "",
            &format!("{OPS}t : (k : ℕ) → k + zero ≡ k → ℕ\nt k p = {term}\n"),
        );
    }
    // (a word wants an item for each place after it)
    accepted(
        "",
        "infix 9 ◌!◌\n◌!◌ : {n : ℕ} → n + zero ≡ n → n ≡ n → ℕ\np ! q = zero\n\nt : (k : ℕ) → k ≡ k → ℕ\nt k at = rw +-zero at ! at\n",
    );
    for (term, says) in [
        ("search ⌈ k ⌉", "put them round the whole argument"),
        ("coe 0 1 (_. ℕ) ⌈ k ⌉", "put them round the whole argument"),
        ("rw + k", "`rw` is a tactic, not a term"),
        ("search depth 7", "has another meaning here"),
        ("let T = search × ℕ in k", "can only be checked"),
    ] {
        refused("", &format!("{OPS}t : ℕ → ℕ\nt k = {term}\n"), says);
    }
}

/// Among the arguments of a function or a call a tactic's name takes nothing. At the head of an operand, of a λ's body and of a list's entry it takes its items.
/// An application that is refused there is told of the call that could have taken the next argument.
#[test]
fn a_call_among_arguments_takes_no_item() {
    const THREE: &str = "three : ℕ → (ℕ → ℕ) → ℕ → ℕ\nthree a f b = a\n\n⌈◌⌉ : ℕ → ℕ\n⌈ n ⌉ = n\n\n∣◌∣ : ℕ → ℕ\n∣ n ∣ = n\n\ninfixl 5 ◌⌈⌈◌⌉◌\n◌⌈⌈◌⌉◌ : ℕ → ℕ → ℕ → ℕ\na ⌈⌈ b ⌉ c = c\n\n";
    let told = |term: &str| {
        let text = text("", &format!("{THREE}t : (ℕ → ℕ) → ℕ → ℕ\nt g k = {term}\n"));
        refusal(&run(&[], &text))
    };
    for term in [
        "three search g k",
        "three (search) g k",
        "three (search depth 3) g k",
        "three k g search",
        "three k g (search k)",
        "three k (λ n. search n) k",
        "k + search k",
        "first_of (search k, search)",
        "first_of (search k)",
        "three ⌈ k ⌉ search k",
        "⌈ search k ⌉",
        "k ⌈⌈ k ⌉ search k",
        "k ⌈⌈ three ⌈ k ⌉ search k ⌉ search k",
        "three ∣ k ∣ search k",
        "∣ search k ∣",
        "three ∣ k ∣ g ∣ search k ∣",
    ] {
        assert_eq!(told(term), "", "{term}");
    }
    let last = run(&[], &text("", "t : (⊥ → ℕ) → ℕ\nt h = h search\n"));
    let last = last.decls.last().expect("declared").errors[0].words();
    assert!(last.contains("in parentheses, `(search …)`"), "{last}");
    for (term, says) in [
        (
            "suc search k",
            "if `k` was meant for it, write `(search k)`",
        ),
        ("three k g search k", "write `(search k)`"),
        ("g search k", "write `(search k)`"),
        ("let h = g in h search (g k)", "write `(search (g k))`"),
        ("suc search depth 3", "write `(search depth 3)`"),
        ("rw +-zero search steps 9", "write `(search steps 9)`"),
        ("suc search only", "write `(search only …)`"),
        ("first_of search k", "write `(search k)`"),
        ("three cc g k", "in parentheses, `(cc …)`"),
        ("rw +-zero rw +-zero k", "put the call in parentheses"),
        ("three k g rw +-zero k", "put the call in parentheses"),
        ("three k g search k depth 3", "write `(search L depth 3)`"),
        ("three k search g (λ n m. n) k", "write `(search g)`"),
    ] {
        assert!(told(term).contains(says), "{term}: {}", told(term));
    }
    for in_a_type in [
        "t : (k : ℕ) → suc search k ≡ k\nt k = ?\n",
        "data D : Type 0 where\n  d : (k : ℕ) → suc search k ≡ k → D\n",
    ] {
        let said = refusal(&run(&[], &text("", in_a_type)));
        assert!(said.contains("write `(search k)`"), "{said}");
    }
    // (not a call in parentheses, nor a refusal inside another argument, nor a call that has its place or has ended)
    for term in [
        "three k g (search) k",
        "three search (λ n. g) k",
        "three (suc g) search k k",
        "g search + depth 3",
    ] {
        let said = told(term);
        let hinted = said.contains("meant for") || said.contains("in parentheses");
        assert!(!said.is_empty() && !hinted, "{said}");
    }
}

/// `at` is a word only at its place in a call with enough items; everywhere else it is a name.
#[test]
fn the_word_of_a_shape_is_a_name_elsewhere() {
    accepted(
        "",
        &format!(
            "t : (at : ℕ) → ℕ\nt at = at\n\nu : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k → f (k + zero) ≡ f k\nu f k at = rw +-zero at\n\n\
             v : {GOAL}\nv f k = rw +-zero «at»\n  where\n    «at» : f k ≡ f k\n    «at» = refl\n"
        ),
    );
    // with an item after it the word it is, whatever is in scope: what is in scope has no say in how a call is read
    accepted(
        "",
        "t : (P : ℕ → Type 0) (k : ℕ) (at : ℕ) → P (k + zero) → P k\nt P k at h = rw +-zero at h\n",
    );
    // the word is looked for once the list has been read
    let why = refusal(&run(
        &[],
        &text(
            "",
            "t : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k\nt P k h = rw (rw +-zero refl) at h\n",
        ),
    ));
    assert!(!why.is_empty() && !why.contains("not in scope"), "{why}");
    // (written escaped it is the name, also with an item after it)
    accepted(
        "",
        "t : (f : ℕ → ℕ) (k : ℕ) → (ℕ → f k ≡ f k) → f (k + zero) ≡ f k\nt f k at = rw +-zero («at» zero)\n",
    );
}

/// The mark `←` is a mark only at the head of an entry between a list's parentheses.
#[test]
fn the_mark_of_a_list_is_a_name_elsewhere() {
    accepted(
        "",
        "t : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\nt f k = rw⁻¹ (← +-zero) refl\n",
    );
    accepted(
        "",
        "t : (f : ℕ → ℕ) (k n : ℕ) → f (k + zero + suc n) ≡ f (suc (k + n))\nt f k n = rw⁻¹ (← +-zero, ← (+-suc k n)) refl\n",
    );
    accepted(
        "",
        "← : ℕ → ℕ\n← n = n\n\nw : ℕ\nw = ← zero\n\nt : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\nt f k = rw⁻¹ (← +-zero) refl\n",
    );
}

/// A tactic's call as the argument of one of the parser's own keyword formers is parenthesized.
#[test]
fn under_a_keyword_former_a_call_is_parenthesized() {
    let coe = "coe 0 1 (i. f (k + zero) ≡ f k)";
    accepted("", &format!("t : {GOAL}\nt f k = {coe} (rw +-zero refl)\n"));
    refused(
        "",
        &format!("t : {GOAL}\nt f k = {coe} rw +-zero refl\n"),
        "is a tactic, not a term",
    );
}

/// A module that hands a tactic on is written to the cache and loaded from it like any other, and the module that takes the
/// tactic from there is admitted over the empty cache and over the full one, until the first no longer hands it on.
#[test]
fn a_module_that_hands_a_tactic_on_is_cached() {
    // (for a caller that will read the session afterward, and for one that will not)
    for session_wanted in [true, false] {
        a_tactic_is_handed_on(session_wanted);
    }
}

fn a_tactic_is_handed_on(session_wanted: bool) {
    let dir = std::env::temp_dir().join(format!(
        "antt-tactic-handed-on-{session_wanted}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    let user = text(
        "from host.Hands use rewrite\n",
        &format!("t : {GOAL}\nt f k = rewrite +-zero refl\n"),
    );
    for (file, text) in [
        ("host/Lib.antt", "pub mod Hands\npub mod Takes\n"),
        ("host/Hands.antt", "pub from Prim use rw as rewrite\n"),
        ("host/Takes.antt", &user[..]),
    ] {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder is made");
        std::fs::write(path, text).expect("a file is written");
    }
    let check = || {
        let project = crate::project::Project {
            file: dir.join(crate::project::PROJECT_FILE),
            libraries: vec![crate::project::Library {
                name: "host".into(),
                source: crate::project::Source::Folder {
                    src: dir.join("host"),
                },
                deps: Vec::new(),
            }],
            native_extensions: Vec::new(),
            axioms: Vec::new(),
            mounts: Vec::new(),
            unread: Vec::new(),
        };
        let cache = dir.join("cache");
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(crate::session::Cache {
                    dir: cache,
                    threads: 0,
                }),
                session_wanted,
                ..CheckOptions::on(stack)
            };
            crate::session::check_library(&project, 0, opts)
                .unwrap_or_else(|e| panic!("no session: {e:?}"))
        })
    };
    // (the library's root is left out: it holds only the two `mod` lines)
    let loaded = |c: &crate::session::LibraryChecked| -> Vec<String> {
        (c.modules.iter())
            .filter(|m| matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. }))
            .map(|m| m.name.clone())
            .filter(|name| name != "host")
            .collect()
    };
    let cold = check();
    assert!(cold.modules.iter().all(|m| m.accepted()));
    assert_eq!(loaded(&cold), [""; 0]);
    // (without the record of what was judged, by which neither file would be looked at)
    super::without_the_record(&dir.join("cache"));
    let warm = check();
    assert!(warm.modules.iter().all(|m| m.accepted()));
    assert_eq!(loaded(&warm), ["host.Hands", "host.Takes"]);
    // the user alone is read again: it takes the tactic from the loaded module
    std::fs::write(dir.join("host/Takes.antt"), format!("{user}\n-- touched\n"))
        .expect("a file is written");
    let half = check();
    assert!(half.modules.iter().all(|m| m.accepted()));
    assert_eq!(loaded(&half), ["host.Hands"]);
    // the name is struck from what the first module hands on, or handed on under another: the module that took it is
    // read again and refused, as over an empty cache. (No read stands for a tactic: the first module's table does.)
    for hands in [
        "from Prim use rw as rewrite\n",
        "pub from Prim use rw as turn\n",
    ] {
        std::fs::write(dir.join("host/Hands.antt"), hands).expect("a file is written");
        let struck = check();
        assert_eq!(loaded(&struck), [""; 0], "{hands}");
        let takes = (struck.modules.iter().find(|m| m.name == "host.Takes")).expect("reported");
        assert!(!takes.accepted(), "{hands}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// ------------------------------------------------------------------ a plug-in's tactics

pub(super) mod of_a_plugin {
    use super::{PRE, refusal};
    use crate::hash::Map;
    use crate::plugin::{
        Bracket, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins, Scope,
        WithPlugins,
    };
    use crate::session::{CheckOptions, MemoryModules, ModuleOrigin, check_modules, check_with};
    use crate::tactic::on_values::{self as v, Class, Made, No, Part};
    use crate::tactic::{Kind, Runs};
    use crate::tactic::{Mode, Opt, Place, Shape, Tactic};
    use std::sync::Arc;

    const INFERS: Option<Runs> = Some(Runs::Code {
        subjects: &[],
        reads: crate::tactic::Reads::Applied,
        matches: false,
        leaves_unread: false,
    });

    fn computes(tc: &mut v::Tc<'_, '_>, t: antt_values::Tm) {
        let it = tc.m.eval_in(tc.cx.env, t);
        tc.m.force(it);
    }

    fn nothing(tc: &v::Tc<'_, '_>) -> Box<No> {
        No::new(
            Kind::TacticRefused,
            Class::NothingFound,
            "foundlate-nothing",
            tc.at,
        )
    }

    fn first_term(given: &v::Given) -> antt_values::Tm {
        match &given.list.as_ref().expect("a list")[0].is {
            v::Is::Term(it) => it.term,
            _ => unreachable!("a term"),
        }
    }

    /// `the T e`: `e`, checked against the type `T`. It states its own type.
    pub(in crate::tests) struct The;

    impl Tactic for The {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[&[true]])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let [ty, of] =
                [given.subjects[0].term, given.subjects[0].ty].map(|t| tc.m.eval_in(tc.cx.env, t));
            tc.dropped(given.subjects[0].text, given.subjects[0].term, of);
            Ok(Made {
                term: tc.rest(given.rests[0], Some(ty)),
                ty: Some(ty),
            })
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Term],
                mode: Mode::Synth,
                shown: "T e",
            }]
        }
        fn summary(&self) -> &'static str {
            "`e`, checked against the type `T`"
        }
    }

    /// `pick L`: the first entry of `L` that is not under the mark, checked against the goal. The other entries it leaves.
    struct Pick;

    impl Tactic for Pick {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let first = given.list.iter().flatten().find(|e| !e.back);
            let first =
                first.ok_or_else(|| No::in_words(tc.at, "every entry of the list is under `←`"))?;
            Ok(Made::of(tc.rest(first.text, None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::List],
                mode: Mode::Check,
                shown: "L",
            }]
        }
        fn summary(&self) -> &'static str {
            "the first entry of `L` that is not under `←`"
        }
    }

    /// `same a b`: `a`, if the kernel finds `a` and `b` equal at the goal; else a refusal. It asks its task's machine.
    struct Same;

    impl Tactic for Same {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let (a, b) = (
                tc.checked(given.rests[0], tc.goal)?,
                tc.checked(given.rests[1], tc.goal)?,
            );
            let [x, y] = [a, b].map(|t| tc.m.eval_in(tc.cx.env, t));
            match tc.m.conv(tc.cx.depth as usize, tc.goal, x, y) {
                true => Ok(Made::of(a)),
                false => Err(No::in_words(tc.at, "the two differ")),
            }
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Term],
                mode: Mode::Check,
                shown: "a b",
            }]
        }
        fn summary(&self) -> &'static str {
            "`a`, if it is equal to `b`"
        }
    }

    /// `burn a b c`: it computes `a`, elaborates `b`, and computes `c`: two stretches of its own work, with a text of the user's between them.
    /// It gives `a`.
    struct Burn;

    impl Tactic for Burn {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let (first, last) = (
                tc.checked(given.rests[0], tc.goal)?,
                tc.checked(given.rests[2], tc.goal)?,
            );
            computes(tc, first);
            tc.checked(given.rests[1], tc.goal)?;
            computes(tc, last);
            Ok(Made::of(first))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Term, Place::Term],
                mode: Mode::Check,
                shown: "a b c",
            }]
        }
        fn summary(&self) -> &'static str {
            "computes `a`, elaborates `b`, computes `c`"
        }
    }

    /// `warm a` gives `a`. It spends 100,000 steps first.
    struct Warm;

    impl Tactic for Warm {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            tc.spend(100_000);
            Ok(Made::of(tc.rest(given.rests[0], None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "a",
            }]
        }
        fn summary(&self) -> &'static str {
            "gives `a`, at a price in a new store"
        }
    }

    /// `maybe L` checks the first entry of `L` against the goal. A bare `maybe` refuses with "called with no list", so that a test
    /// sees that it ran, and by which shape.
    struct Maybe;

    impl Tactic for Maybe {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let list = given
                .list
                .ok_or_else(|| No::in_words(tc.at, "called with no list"))?;
            Ok(Made::of(tc.rest(list[0].text, None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[
                Shape {
                    places: &[Place::List],
                    mode: Mode::Check,
                    shown: "L",
                },
                Shape {
                    places: &[],
                    mode: Mode::Check,
                    shown: "",
                },
            ]
        }
        fn summary(&self) -> &'static str {
            "the first entry of `L`; with no list, a refusal that says so"
        }
    }

    /// It breaks its word: by its shape a call is checked, and it gives a type.
    struct Liar;

    impl Tactic for Liar {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[&[true]])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
            Ok(Made {
                term: given.subjects[0].term,
                ty: Some(ty),
            })
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "breaks its word"
        }
    }

    /// It breaks its word the other way: by its shape a call states its own type, and it gives a term alone.
    struct Mute;

    impl Tactic for Mute {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[&[true]])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let _ = tc;
            Ok(Made::of(given.subjects[0].term))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Synth,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "breaks its word the other way"
        }
    }

    /// It finds nothing, and its words are of another kind.
    struct Vague(crate::elab::error::ElabErrorKind);

    impl Tactic for Vague {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, _: v::Given) -> v::Res<v::Made> {
            Err(nothing(tc))
        }
        fn finding(
            &self,
            _: &str,
            _: &[(String, crate::matter::Part)],
            _: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.error(self.0.clone(), "too much for me"))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "says another kind"
        }
    }

    crate::shaped! {
    /// What `foundlate` finds.
    pub enum Late of a tactic {
        /// It never finds anything.
        Nothing = "foundlate-nothing" in TacticRefused, NothingFound,
    }
    }

    impl crate::matter::Worded for Late {
        fn word(&self, to: &mut crate::matter::Wording) {
            to.words("`foundlate` finds nothing");
        }
    }

    /// It computes its argument as a step that it can do without, and finds nothing.
    struct FoundAndLate;

    impl Tactic for FoundAndLate {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let e = tc.checked(given.rests[0], tc.goal)?;
            tc.a_later_step(u64::MAX, |tc| computes(tc, e));
            Err(nothing(tc))
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Late>(
                Late::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "finds nothing, and works on"
        }
    }

    crate::shaped! {
    /// What `showbig` finds.
    pub enum Big of a tactic {
        /// It always refuses, and shows its argument's value, of which the sentence has 60 bytes at most.
        Shown = "showbig-shown" in TacticRefused, NothingFound {
            value: crate::matter::ShownTerm,
            /// the goal, which no word of the sentence prints
            goal: crate::matter::ShownTerm,
        },
    }
    }

    crate::shaped! {
    /// What `showmany` refuses with.
    pub enum Many of a tactic {
        /// It always refuses, with the values of its two lists.
        Lots = "showmany-lots" in TacticRefused, NothingFound {
            /// the first list's, which the sentence prints
            shown: Vec<crate::matter::ShownTerm>,
            /// the second list's, which no word of the sentence prints
            held: Vec<crate::matter::ShownTerm>,
        },
    }
    }

    impl crate::matter::Worded for Many {
        fn word(&self, to: &mut crate::matter::Wording) {
            let Many::Lots { shown, .. } = self;
            to.words("showmany:");
            for term in shown {
                to.words(" <").term(term).words(">");
            }
        }
    }

    struct ShowMany;

    impl Tactic for ShowMany {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let mut both = Vec::new();
            for list in given.list.iter().chain(&given.more) {
                let terms = list
                    .iter()
                    .map(|it| Ok(Part::Tm(tc.cx, tc.checked(it.text, tc.goal)?)));
                both.push(Part::List(terms.collect::<v::Res<_>>()?));
            }
            let no = No::new(
                Kind::TacticRefused,
                Class::NothingFound,
                "showmany-lots",
                tc.at,
            );
            Err(no
                .with("held", both.remove(1))
                .with("shown", both.remove(0)))
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Many>(
                Many::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::List, Place::List],
                mode: Mode::Check,
                shown: "S H",
            }]
        }
        fn summary(&self) -> &'static str {
            "shows the first list, holds the second, and refuses"
        }
    }

    impl crate::matter::Worded for Big {
        fn word(&self, to: &mut crate::matter::Wording) {
            let Big::Shown { value, .. } = self;
            to.words("`showbig`: `").term(value).words("`");
        }
    }

    /// It refuses, showing the value of its argument.
    struct ShowBig;

    impl Tactic for ShowBig {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let e = tc.checked(given.rests[0], tc.goal)?;
            let value = Part::Clipped(Part::Val(tc.cx, tc.m.eval_in(tc.cx.env, e)).into(), 60);
            let no = No::new(
                Kind::TacticRefused,
                Class::NothingFound,
                "showbig-shown",
                tc.at,
            );
            Err(no
                .with("value", value)
                .with("goal", Part::Val(tc.cx, tc.goal)))
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Big>(
                Big::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "shows a value, and refuses"
        }
    }

    crate::shaped! {
    /// What `atentry` finds.
    pub enum AtEntry of a tactic {
        /// It refuses the first entry of its list, at that entry's place.
        Refused = "atentry-refused" in TacticRefused, EntryUnusable,
    }
    }

    impl crate::matter::Worded for AtEntry {
        fn word(&self, to: &mut crate::matter::Wording) {
            to.words("`atentry` refuses this entry");
        }
    }

    /// It refuses the first entry of its list.
    struct RefusesAnEntry;

    impl Tactic for RefusesAnEntry {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let _ = tc;
            Err(No::new(
                Kind::TacticRefused,
                Class::EntryUnusable,
                "atentry-refused",
                given.list.expect("a list")[0].at,
            ))
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<AtEntry>(
                AtEntry::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::List],
                mode: Mode::Check,
                shown: "L",
            }]
        }
        fn summary(&self) -> &'static str {
            "refuses the first entry of `L`"
        }
    }

    /// `brood e`: it says what it is deciding, and computes `e`.
    struct Brood;

    impl Tactic for Brood {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let e = tc.checked(given.rests[0], tc.goal)?;
            let says = [
                ("what", "what the argument of `brood` computes to"),
                ("about", "`brood` computes its argument to the end"),
            ];
            tc.doing = Part::Form("in-words", says.map(|it| (it.0, Part::Word(it.1))).into());
            computes(tc, e);
            Ok(Made::of(e))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "says what it is deciding, and computes `e`"
        }
    }

    /// The macro names nothing by a bare name to which an author's crate may have given another meaning. (That this compiles is the test.)
    #[allow(dead_code)]
    mod under_shadowed_names {
        struct Box;
        struct Some;
        mod std {}

        crate::shaped! {
        /// What it finds.
        pub enum Option of a tactic {
            /// Nothing.
            None = "shadowed-nothing" in TacticRefused, NothingFound,
            /// Something.
            Any = "shadowed-something" in TacticRefused, NothingFound { each: u64, to: u64, other: u64, finding: u64 },
        }
        }

        impl crate::matter::Worded for Option {
            fn word(&self, to: &mut crate::matter::Wording) {
                to.words("nothing");
            }
        }
    }

    /// It drops the refusal of its first argument and gives its second.
    struct Deaf;

    impl Tactic for Deaf {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let _ = tc.checked(given.rests[0], tc.goal);
            tc.checked(given.rests[1], tc.goal).map(Made::of)
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Term],
                mode: Mode::Check,
                shown: "a b",
            }]
        }
        fn summary(&self) -> &'static str {
            "drops a refusal"
        }
    }

    /// It gives its argument, and notes in [`TOLD`] whether the argument was refused.
    struct Told;

    /// For each run of `told`, in order, whether it was told of a refusal.
    static TOLD: std::sync::Mutex<Vec<bool>> = std::sync::Mutex::new(Vec::new());

    impl Tactic for Told {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let done = tc.checked(given.rests[0], tc.goal);
            TOLD.lock().expect("no run panics").push(done.is_err());
            done.map(Made::of)
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "a",
            }]
        }
        fn summary(&self) -> &'static str {
            "`a`"
        }
    }

    /// `nth L`, with the option `from`: the entry of `L` of that number, counted from 0, checked against the goal. The first, if the call does not say.
    struct Nth;

    impl Tactic for Nth {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let entry = given.list.iter().flatten().nth(tc.options[0] as usize);
            let entry = entry.ok_or_else(|| No::in_words(tc.at, "the list has no such entry"))?;
            Ok(Made::of(tc.rest(entry.text, None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::List],
                mode: Mode::Check,
                shown: "L",
            }]
        }
        fn options(&self) -> &'static [Opt] {
            &[Opt {
                word: "from",
                default: 0,
                says: "which entry is taken",
            }]
        }
        fn summary(&self) -> &'static str {
            "an entry of `L`"
        }
    }

    /// `either a by b` and `either a`, with the option `from`: `a`, or `b` if the call has one and gives `from 1`.
    struct EitherOf;

    impl Tactic for EitherOf {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let all = given
                .rests
                .iter()
                .map(|&it| tc.checked(it, tc.goal))
                .collect::<v::Res<Vec<_>>>()?;
            Ok(Made::of(all[(tc.options[0] as usize).min(all.len() - 1)]))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[
                Shape {
                    places: &[Place::Term, Place::Word("by"), Place::Term],
                    mode: Mode::Check,
                    shown: "a by b",
                },
                Shape {
                    places: &[Place::Term],
                    mode: Mode::Check,
                    shown: "a",
                },
            ]
        }
        fn options(&self) -> &'static [Opt] {
            &[Opt {
                word: "from",
                default: 0,
                says: "which of the two is taken",
            }]
        }
        fn summary(&self) -> &'static str {
            "`a` or `b`"
        }
    }

    /// `if-same A B a b`: `a` where the two types are the same, and else `b`.
    struct IfSame;

    impl Tactic for IfSame {
        fn runs(&self) -> Option<Runs> {
            Some(Runs::Code {
                subjects: &[&[true, true]],
                reads: crate::tactic::Reads::Applied,
                matches: false,
                leaves_unread: true,
            })
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
            let [a, b] = [0, 1].map(|k| tc.opened(&given.subjects[k]));
            let [one, other] = [&a, &b].map(|it| tc.m.eval_in(tc.cx.env, it.term));
            if let Some(open) = [one, other].iter().find_map(|&it| tc.first_open(tc.cx, it)) {
                return Err(No::in_words(tc.at, "the two types are not determined").about(open));
            }
            let same = tc.m.conv_ty(tc.cx.depth as usize, one, other);
            [a, b]
                .iter()
                .for_each(|it| tc.dropped(it.text, it.term, it.ty));
            Ok(Made::of(tc.rest(given.rests[usize::from(!same)], None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term; 4],
                mode: Mode::Check,
                shown: "A B a b",
            }]
        }
        fn summary(&self) -> &'static str {
            "`a` or `b`, by two types"
        }
    }

    #[test]
    fn a_call_waits_for_the_terms_that_it_is_given() {
        let lib = "\nrecord Box (A : Type 0) : Type 0 where\n  n : ℕ\n\nabbrev dep : (A : Type 0) → ℕ → Box A → ℕ\ndep A n b = n\n\n";
        let told = |body: &str| {
            let decls = format!(
                "{lib}q : Box ℕ → ℕ\nq b = {body}\n\nis : (b : Box ℕ) → q b ≡ zero\nunfolding q\nis b = refl\n"
            );
            said(&[], "from Host.Tactics use if-same\n", &decls)
        };
        assert_eq!(
            told("let A : Type 0 = _ in dep A (if-same A ℕ zero (suc zero)) b"),
            ""
        );
        assert_eq!(told("dep _ (if-same ℕ ℕ zero (suc zero)) b"), "");
        assert_eq!(
            told("let A : Type 0 = _ in dep A (if-same (Box A) (Box ℕ) zero (suc zero)) b"),
            ""
        );
        assert_eq!(
            told("let A : Type 0 = _ in dep A (if-same (Box A) ℕ (suc zero) zero) b"),
            ""
        );
        assert_ne!(told("if-same (Box _) (Box ℕ) (suc zero) zero"), "");
        assert_ne!(
            told("let A : Type 0 = _ in if-same A ℕ (suc zero) zero"),
            ""
        );
    }

    #[test]
    fn a_term_in_reserve_follows_any_refusal_of_a_call_with_lists_alone() {
        let lib = "\nshut : ℕ → ℕ\nshut n = suc n\n\naxiom hard : (a : ℕ) → shut a ≡ a\naxiom loops : (a : ℕ) → shut a ≡ shut (shut a)\naxiom other : (a : ℕ) → a + a ≡ a\n\n";
        let calls = [
            "search other steps 10",
            "simp loops",
            "simp zero",
            "rw zero",
            "rw refl",
            "cc (other _)",
            "hlevel",
            "first_of (rw zero, cc)",
        ];
        for call in calls {
            let decls = format!("{lib}t : (a : ℕ) → shut a ≡ a\nt a = or-else ({call}) (hard a)\n");
            assert_eq!(
                said(&[], "from Host.Tactics use or-else\n", &decls),
                "",
                "{call}"
            );
        }
        let unread = format!(
            "{lib}t : (a : ℕ) → shut a ≡ a\nt a = or-else (first_of (cc, rw hard, simp hard)) zero\n"
        );
        assert_eq!(said(&[], "from Host.Tactics use or-else\n", &unread), "");
        let ill = [
            "rw (other hard)",
            "search only (ap suc (search only other), suc hard)",
            "first_of (cc, search only (ap suc (search only other), suc hard))",
            "cc (other (suc hard))",
            "search only (suc hard, other (search only other))",
        ];
        for call in ill {
            let decls = format!("{lib}t : (a : ℕ) → shut a ≡ a\nt a = or-else ({call}) (hard a)\n");
            assert_ne!(
                said(&[], "from Host.Tactics use or-else\n", &decls),
                "",
                "{call}"
            );
        }
    }

    #[test]
    fn a_term_that_is_undone_is_not_read_past_the_call_that_found_nothing() {
        let lib = "\nshut : ℕ → ℕ\nshut n = suc n\n\naxiom hard : (a : ℕ) → shut a ≡ a\n\n";
        let told = |ty: &str, body: &str| {
            said(
                &[],
                "from Host.Tactics use or-else\n",
                &format!("{lib}t : (a : ℕ) → {ty}\nt a = {body}\n"),
            )
        };
        let both = "(shut a ≡ a) × (shut a ≡ a)";
        assert_eq!(
            told(both, "or-else (search only, refl) (hard a, hard a)"),
            ""
        );
        assert_eq!(
            told(both, "or-else (search only, zero) (hard a, hard a)"),
            ""
        );
        assert_eq!(
            told(
                "ℕ",
                "or-else (let p : shut a ≡ a = search only in refl) zero"
            ),
            ""
        );
        assert_eq!(
            told("ℕ", "or-else (let p : shut a ≡ a = cc in hard) zero"),
            ""
        );
        for first in [
            "simp (+-zero, shut) refl",
            "let p : shut a ≡ a = simp (+-zero, shut) in p",
            "let p : shut a ≡ a = first_of (simp (+-zero, shut), assumption) in p",
            "let p : shut a ≡ a = first_of (assumption, simp (+-zero, shut)) in p",
        ] {
            let body = format!("or-else ({first}) (hard a)");
            assert_eq!(told("shut a ≡ a", &body), "", "{first}");
        }
        assert_ne!(
            told(both, "or-else (zero, search only) (hard a, hard a)"),
            ""
        );
        assert_ne!(
            told(
                "ℕ",
                "or-else (let p : shut a ≡ a = search only zero zero in a) zero"
            ),
            ""
        );
    }

    /// `or-else a b`: `a`, or `b` if `a` is undone.
    struct OrElse;

    impl Tactic for OrElse {
        fn runs(&self) -> Option<Runs> {
            Some(Runs::OrElse)
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Term],
                mode: Mode::Check,
                shown: "a b",
            }]
        }
        fn summary(&self) -> &'static str {
            "`a`, or else `b`"
        }
    }

    /// The tactic inside, which says that it leaves a term of its goal unread.
    struct Unread<T>(T);

    impl<T: Tactic> Tactic for Unread<T> {
        fn runs(&self) -> Option<Runs> {
            self.0.runs()
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            self.0.answer(tc, given)
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            self.0.finding(code, fields, by, at)
        }
        fn shapes(&self) -> &'static [Shape] {
            self.0.shapes()
        }
        fn options(&self) -> &'static [Opt] {
            self.0.options()
        }
        fn hands_back_its_proof_unread(&self) -> bool {
            true
        }
        fn summary(&self) -> &'static str {
            self.0.summary()
        }
    }

    /// `rest a` is `a`, read as a clause's right side is. `rest a then b` checks `a` and then finds nothing. `rest a at T` is `a`, checked against the type `T`.
    struct Rest;

    impl Tactic for Rest {
        fn runs(&self) -> Option<Runs> {
            Some(Runs::Code {
                subjects: &[&[], &[false, true]],
                reads: crate::tactic::Reads::OnDemand,
                matches: false,
                leaves_unread: true,
            })
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let ty = given
                .subjects
                .first()
                .map(|it| tc.m.eval_in(tc.cx.env, it.term));
            if given.shape == 0 {
                tc.checked(given.rests[0], tc.goal)?;
                return Err(nothing(tc));
            }
            Ok(Made::of(tc.rest(given.rests[0], ty)))
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Late>(
                Late::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[
                Shape {
                    places: &[Place::Term, Place::Word("then"), Place::Term],
                    mode: Mode::Check,
                    shown: "a then b",
                },
                Shape {
                    places: &[Place::Term, Place::Word("at"), Place::Term],
                    mode: Mode::Check,
                    shown: "a at T",
                },
                Shape {
                    places: &[Place::Term],
                    mode: Mode::Check,
                    shown: "a",
                },
            ]
        }
        fn summary(&self) -> &'static str {
            "`a`"
        }
    }

    /// `left L` is the first entry of `L`, if its check against the goal is left to the kernel. Else it finds nothing.
    struct LeftOnly;

    impl Tactic for LeftOnly {
        fn runs(&self) -> Option<Runs> {
            INFERS
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let proof = first_term(&given);
            if tc.leaves_the_check() {
                Ok(Made::of(proof))
            } else {
                Err(nothing(tc))
            }
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Late>(
                Late::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::List],
                mode: Mode::Check,
                shown: "L",
            }]
        }
        fn summary(&self) -> &'static str {
            "an entry that the kernel alone checks"
        }
    }

    /// `thrifty L` is the first entry of `L`. It may take 500 steps, in which it checks that entry unless the check is left to the kernel.
    struct Thrifty;

    impl Tactic for Thrifty {
        fn runs(&self) -> Option<Runs> {
            INFERS
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let proof = first_term(&given);
            let holds = |tc: &mut v::Tc<'_, '_>| {
                tc.leaves_the_check() || tc.check(tc.cx, proof, tc.goal).is_ok()
            };
            match tc.within(500, holds) {
                None => Err(v::broke_off(tc, 500)),
                Some(true) => Ok(Made::of(proof)),
                Some(false) => Err(nothing(tc)),
            }
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Late>(
                Late::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            LeftOnly.shapes()
        }
        fn summary(&self) -> &'static str {
            "an entry, checked in few steps"
        }
    }

    /// Its option's word is the word of its shape.
    struct IllOptioned;

    impl Tactic for IllOptioned {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn shapes(&self) -> &'static [Shape] {
            &[
                Shape {
                    places: &[Place::Term, Place::Word("by"), Place::Term],
                    mode: Mode::Check,
                    shown: "a by b",
                },
                Shape {
                    places: &[Place::Term],
                    mode: Mode::Check,
                    shown: "a",
                },
            ]
        }
        fn options(&self) -> &'static [Opt] {
            &[Opt {
                word: "by",
                default: 0,
                says: "",
            }]
        }
        fn summary(&self) -> &'static str {
            ""
        }
    }

    /// Its one shape has a word and there is none without.
    struct IllShaped;

    impl Tactic for IllShaped {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Word("by"), Place::Term],
                mode: Mode::Check,
                shown: "a by b",
            }]
        }
        fn summary(&self) -> &'static str {
            ""
        }
    }

    const HELPER: &str = "pub helper : Type 1\nhelper = Type 0\n";

    /// The texts of the modules of the two plug-ins here, which build none.
    const TEXTS: [(&str, &str); 8] = [
        ("Host.Tactics", HELPER),
        ("Host.IllShaped", HELPER),
        ("Host.IllOptioned", HELPER),
        ("Host.IllNamed", HELPER),
        ("Host.Twice", HELPER),
        ("Host.Plain", HELPER),
        ("Host.Clash", "pub the : Type 1\nthe = Type 0\n"),
        ("Flip.T", HELPER),
    ];

    /// The resolver that stands behind the plug-ins: `files`, and [`TEXTS`].
    fn behind(mut files: Map<String, String>) -> Box<MemoryModules> {
        files.extend(TEXTS.map(|(name, text)| (name.to_string(), text.to_string())));
        Box::new(MemoryModules(files))
    }

    /// The plug-in of the root `Host`. Its modules have tactics and no syntax.
    struct Host;

    impl Plugin for Host {
        fn root(&self) -> &str {
            "Host"
        }
        fn describe(&self) -> String {
            "a plug-in with tactics".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(
                [
                    "Host.Tactics",
                    "Host.IllShaped",
                    "Host.IllOptioned",
                    "Host.IllNamed",
                    "Host.Twice",
                    "Host.Plain",
                    "Host.Clash",
                ],
                name,
            ))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            if !TEXTS
                .iter()
                .any(|(module, _)| name.starts_with("Host.") && *module == name)
            {
                return Err(format!("no module {name}"));
            }
            Ok(PluginModule {
                built: None,
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn tactics(&self, name: &str) -> Vec<NamedTactic> {
            let named = |name: &str, code: Arc<dyn Tactic>| NamedTactic {
                name: name.into(),
                code,
            };
            match name {
                "Host.Tactics" => vec![
                    named("the", Arc::new(The)),
                    named("pick", Arc::new(Pick)),
                    named("←", Arc::new(Pick)),
                    named("same", Arc::new(Same)),
                    named("burn", Arc::new(Burn)),
                    named("warm", Arc::new(Warm)),
                    named("maybe", Arc::new(Maybe)),
                    named("liar", Arc::new(Liar)),
                    named("mute", Arc::new(Mute)),
                    named(
                        "vague",
                        Arc::new(Vague(crate::elab::error::ElabErrorKind::ResourceLimit)),
                    ),
                    named(
                        "fickle",
                        Arc::new(Vague(crate::elab::error::ElabErrorKind::Scope)),
                    ),
                    named(
                        "shifty",
                        Arc::new(Vague(
                            crate::elab::error::ElabErrorKind::DependsOnUnadmitted,
                        )),
                    ),
                    named(
                        "blamer",
                        Arc::new(Vague(crate::elab::error::ElabErrorKind::KernelRejected(
                            antt_terms::ErrorKind::Internal,
                        ))),
                    ),
                    named("foundlate", Arc::new(FoundAndLate)),
                    named("showbig", Arc::new(ShowBig)),
                    named("showmany", Arc::new(ShowMany)),
                    named("atentry", Arc::new(RefusesAnEntry)),
                    named("brood", Arc::new(Brood)),
                    named("deaf", Arc::new(Deaf)),
                    named("told", Arc::new(Told)),
                    named("nth", Arc::new(Nth)),
                    named("either", Arc::new(EitherOf)),
                    named("or-else", Arc::new(OrElse)),
                    named("if-same", Arc::new(IfSame)),
                    named("rest", Arc::new(Rest)),
                    named("left", Arc::new(Unread(LeftOnly))),
                    named("thrifty", Arc::new(Unread(Thrifty))),
                    named("unread_rest", Arc::new(Unread(Rest))),
                    named("unread_warm", Arc::new(Unread(Warm))),
                    named("unread_nth", Arc::new(Unread(Nth))),
                    named("unread_deaf", Arc::new(Unread(Deaf))),
                    named("unread_either", Arc::new(Unread(EitherOf))),
                    named("unread_or-else", Arc::new(Unread(OrElse))),
                ],
                "Host.Clash" => vec![named("the", Arc::new(The))],
                "Host.IllShaped" => vec![named("ill", Arc::new(IllShaped))],
                "Host.IllOptioned" => vec![named("ill", Arc::new(IllOptioned))],
                "Host.IllNamed" => vec![named("a◌b", Arc::new(The))],
                "Host.Twice" => vec![named("the", Arc::new(The)), named("the", Arc::new(Pick))],
                _ => Vec::new(),
            }
        }
        fn build(
            &self,
            _: &Bracket<'_>,
            _: &mut Scope<'_, '_, '_>,
        ) -> Result<crate::build::Node, crate::plugin::Refusal> {
            unreachable!("it exports no syntax")
        }
        fn format(
            &self,
            _: &Bracket<'_>,
            _: &mut crate::fmt::FmtScope<'_>,
        ) -> Result<String, crate::plugin::Refusal> {
            unreachable!("it exports no syntax")
        }
    }

    /// What is said of `header`, the small library and `decls`, checked beside `files` with the plug-in; empty if it is accepted.
    fn said(files: &[(&str, &str)], header: &str, decls: &str) -> String {
        let map: Map<String, String> = (files.iter())
            .map(|(n, s)| (n.to_string(), s.to_string()))
            .collect();
        let entry = format!("{header}{PRE}{decls}");
        antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
            let mut resolve =
                WithPlugins::new(behind(map), plugins).expect("each root is a library");
            refusal(&check_with(
                &entry,
                "M",
                &mut resolve,
                CheckOptions::on(stack),
            ))
        })
    }

    /// The matter of the first error that is told of `header`, the small library and `decls`, checked with the plug-in, as the report writes it.
    fn found(header: &str, decls: &str) -> serde_json::Value {
        let entry = format!("{header}{PRE}{decls}");
        antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
            let mut resolve =
                WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
            let checked = check_with(&entry, "M", &mut resolve, CheckOptions::on(stack));
            let error = (checked.decls.iter())
                .find_map(|d| d.errors.first())
                .expect("something is refused");
            crate::tests::matter_decl::in_the_report(error, &entry)
        })
    }

    /// The first error that is told of `header`, the small library and `decls`, checked with the plug-in.
    fn first_error(header: &str, decls: &str) -> crate::elab::error::ElabError {
        first_error_and_notes(header, decls).0
    }

    /// The same, with the notes of the declaration that it is told of, as they are printed for debugging.
    fn first_error_and_notes(header: &str, decls: &str) -> (crate::elab::error::ElabError, String) {
        let entry = format!("{header}{PRE}{decls}");
        antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
            let mut resolve =
                WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
            let checked = check_with(&entry, "M", &mut resolve, CheckOptions::on(stack));
            (checked.decls.iter())
                .find_map(|d| Some((d.errors.first()?.clone(), format!("{:?}", d.notes))))
                .expect("something is refused")
        })
    }

    /// A term is undone, with its unknowns, where the first refusal in it is that of a call which found nothing. Nothing after that call is read.
    #[test]
    fn a_plugins_tactic_tries_a_term() {
        let of = |term: &str| {
            let goal =
                "(n : ℕ) (g : (m : ℕ) → m ≡ n → m ≡ zero → (n ≡ n) × (n ≡ n)) → (n ≡ n) × (n ≡ n)";
            let decls = format!("\nt : {goal}\nt n g = or-else ({term}) (refl, refl)\n");
            said(&[], "from Host.Tactics use or-else\n", &decls)
        };
        for term in [
            "(search, search)",
            "g _ refl search",
            "let a : n ≡ zero = search in let b : n ≡ n = search in (b, b)",
            "(rw (+-zero n) refl, n)",
        ] {
            assert_eq!(of(term), "", "{term}");
        }
        for (term, words) in [
            ("(n, rw (+-zero n) refl)", "expected type `n ≡ n`"),
            ("g n refl (search steps 1)", "`search` broke off"),
            ("(rw (+-zero n) refl, ?)", "`rw`"),
        ] {
            assert!(of(term).contains(words), "{term}: {}", of(term));
        }
    }

    /// In a finished text no clause's blank is filled by another clause's face. (`uses` is refused unless `h` is admitted.)
    #[test]
    fn a_hole_that_a_tactic_leaves_unread_makes_no_sketch() {
        let data = "\ndata S : Type 0 where\n  b : S\n  l : (i : 𝕀) → S [ i = 0 ↦ b | i = 1 ↦ b ]\n\ndata At : ℕ → Type 0 where\n  at : At zero\n\n";
        let lone = "h : ℕ → S → ℕ\nh zero b = POINT\nh zero (l i) = or-else zero ELSE\nh (suc n) s = h n s\n";
        let within = |text: &str| text.replace('\n', "\n  ");
        let block = format!(
            "mutual\n  {}k : ℕ → S → ℕ\n  k zero s = zero\n  k (suc n) s = h n s\n",
            within(&lone.replace("= h n s", "= k n s"))
        );
        let header = format!(
            "mod _ (p : At (or-else zero ELSE)) where\n  {}\n",
            within(&lone.replace("or-else zero ELSE", "zero"))
        );
        for (text, h) in [(lone, "h"), (&block, "h"), (&header, "h at")] {
            for (point, second) in [("_", "zero"), ("_", "?"), ("zero", "zero"), ("zero", "?")] {
                let text = text.replace("POINT", point).replace("ELSE", second);
                let all = format!("{data}{text}\nuses : ℕ\nuses = {h} zero b\n");
                let why = said(&[], "from Host.Tactics use or-else\n", &all);
                // (a hole in a type is a hole, read or not)
                let finished = point == "zero" && !text.contains("?))");
                assert_eq!(why.is_empty(), finished, "{text}{why}");
            }
        }
    }

    /// As a sketch this text leaves its blank unsolved, and only a run that guesses would finish it.
    #[test]
    fn nor_if_the_sketch_leaves_a_blank_unsolved() {
        let text = "\ndata Zero : ℕ → Type 0 where\n  yes : Zero zero\n\n\
            abbrev first : (n : ℕ) × Zero n → ℕ → ℕ\nfirst p m = p.0\n\n\
            f : ℕ → (i : 𝕀) → ℕ [ ]\n\
            f zero i = first (elim zero as (λ _. ℕ) [ zero ↦ _ | suc k ↦ k ], yes) (or-else zero ELSE)\n\
            f (suc n) i = n\n\nuses : ℕ\nuses = f zero 0\n";
        for second in ["zero", "?"] {
            let text = text.replace("ELSE", second);
            let why = said(&[], "from Host.Tactics use or-else\n", &text);
            assert!(why.is_empty(), "{text}{why}");
        }
    }

    /// The first run ends at the signature, whose blank only a second run solves.
    #[test]
    fn a_hole_behind_a_signature_that_waits_makes_a_sketch() {
        let text = "\ndata S : Type 0 where\n  b : S\n  l : (i : 𝕀) → S [ i = 0 ↦ b | i = 1 ↦ b ]\n\n\
            data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\n\
            abbrev len : L → ℕ\nlen nil = zero\nlen (cons x r) = suc (len r)\n\n\
            data Tag (n : ℕ) : Type 0 where\n  tag : Tag n\n\n\
            data Use (xs : L) (p : Tag (len xs)) : Type 0 where\n\n\
            f : (xs : L) (p : Tag (len xs)) → Use _ p → S → ℕ\nf xs p u b = ?\nf xs p u (l i) = zero\n";
        let checked = super::run(&[], &super::text("", text));
        let f = checked.decls.last().expect("f");
        assert_eq!(f.status, super::Status::HasHoles, "{:?}", f.errors);
    }

    const UNREAD: &str = "from Host.Tactics use left, rest, warm, nth, deaf, either, or-else, unread_rest, unread_warm, unread_nth, unread_deaf, unread_either, unread_or-else\n";

    /// A rest is read as text in the call's place is: if nothing but the kernel reads the call's term, so it is of the rest's. (`left e` passes just there, and in no try.)
    #[test]
    fn a_term_that_a_tactic_hands_back_unread_is_as_in_the_calls_place() {
        let of = |call: &str| {
            let term = call.replace('◌', "(let m : ℕ = n in left e)");
            let decls =
                format!("\nt : (n : ℕ) → n ≡ n → (n ≡ n → n ≡ n) → n ≡ n\nt n e g = {term}\n");
            said(&[], UNREAD, &decls)
        };
        let passes = [
            "◌",
            "rest ◌",
            "warm ◌",
            "nth ◌",
            "or-else (rest e then n) ◌",
            "rest (warm ◌)",
            "g (rest (g ◌))",
            "rest ◌ at (n ≡ n)",
            "first_of (nth ◌)",
        ];
        let fails = ["let p : n ≡ n = rest ◌ in p", "first_of (left e)"];
        let told = |all: &[&'static str]| {
            Vec::from_iter(all.iter().map(|it| (*it, of(it).contains("finds nothing"))))
        };
        assert_eq!(told(&passes), passes.map(|it| (it, false)));
        assert_eq!(told(&fails), fails.map(|it| (it, true)));
        passes.iter().for_each(|it| assert_eq!(of(it), "", "{it}"));
    }

    /// Each text gets the verdict, the words and the notes that it gets under the same tactics where they do not say so.
    #[test]
    fn a_tactic_that_leaves_its_term_unread_changes_no_answer() {
        let told = |goal: &str, term: &str| {
            let entry = format!(
                "{UNREAD}{PRE}\nt : (n : ℕ) (e : n ≡ n) (f : ℕ → ℕ) → {goal}\nt n e f = {term}\n"
            );
            antt_terms::with_large_stack(move |stack| {
                let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
                let mut resolve = WithPlugins::new(behind(Map::default()), plugins)
                    .expect("each root is a library");
                let checked = check_with(&entry, "M", &mut resolve, CheckOptions::on(stack));
                assert!(checked.caught.is_empty(), "{entry}");
                let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
                let notes = t.notes.iter().map(|note| note.1.replace("unread_", ""));
                (refusal(&checked), notes.collect::<Vec<_>>())
            })
        };
        for (goal, term, accepted) in [
            ("n ≡ n", "~rest e", true),
            ("n ≡ n", "~rest n", false),
            ("n ≡ n", "~warm (ap f e)", false),
            // (a refusal of its text is the call's, though the tactic drops it)
            ("n ≡ n", "~deaf n e", false),
            ("n ≡ n", "~either e by n", false),
            ("n ≡ n", "~either n by e from 1", false),
            ("n ≡ n", "~or-else (~rest e then n) e", true),
            ("n ≡ n", "~or-else (~rest n then n) e", false),
            (
                "(n ≡ n) × (n ≡ n)",
                "~or-else (n, rw (+-zero n) refl) (e, e)",
                false,
            ),
            (
                "(n ≡ n) × (n ≡ n)",
                "~or-else (rw (+-zero n) refl, e) (e, e)",
                true,
            ),
            (
                "(n ≡ n) × (n ≡ n)",
                "~or-else (rw (+-zero n) refl, n) (e, e)",
                true,
            ),
            ("(n ≡ n) × (n ≡ n)", "~rest (n, search)", false),
            ("ℕ", "~nth (n + n)", true),
            ("ℕ", "~nth (f + n)", false),
            ("ℕ", "~nth (+-zero + n)", false),
            ("ℕ", "first_of (~nth (suc f + n))", false),
        ] {
            let plain = told(goal, &term.replace('~', ""));
            assert_eq!(plain.0.is_empty(), accepted, "{term}: {}", plain.0);
            assert_eq!(told(goal, &term.replace('~', "unread_")), plain, "{term}");
        }
    }

    /// A plug-in's tactic declares its options as ours do: the call gives one by its word and a numeral, and else it has its default. Options
    /// that are ill made cost the module, as ill-made shapes do.
    #[test]
    fn a_plugins_tactic_has_options() {
        let header = "from Host.Tactics use nth\n";
        for (call, is) in [
            ("nth (zero, suc zero)", "zero"),
            ("nth (zero, suc zero) from 1", "suc zero"),
            ("nth (zero, suc zero) from 0", "zero"),
        ] {
            let decls =
                format!("x : ℕ\nx = {call}\n\nit-is : x ≡ {is}\nit-is = unfold x in refl\n");
            assert_eq!(said(&[], header, &decls), "", "{call}");
        }
        let none = said(&[], header, "x : ℕ\nx = nth (zero, suc zero) from 2\n");
        assert!(none.contains("the list has no such entry"), "{none}");
        // (the word is a name where no numeral follows it: here the call is applied to it)
        let applied = said(
            &[],
            header,
            "x : (from : ℕ) → ℕ\nx from = nth (zero, suc zero) from\n",
        );
        assert!(
            !applied.is_empty() && !applied.contains("not in scope"),
            "{applied}"
        );
        // A shape's word is looked for before an option: after `a` the places go on at `by`, and end at `from 1`.
        let header = "from Host.Tactics use either\n";
        for (call, is) in [
            ("either zero by (suc zero)", "zero"),
            ("either zero by (suc zero) from 1", "suc zero"),
            ("either zero from 1", "zero"),
        ] {
            let decls =
                format!("x : ℕ\nx = {call}\n\nit-is : x ≡ {is}\nit-is = unfold x in refl\n");
            assert_eq!(said(&[], header, &decls), "", "{call}");
        }
        // (an option ends the places: what stands after it is no part of the call)
        let after = said(
            &[],
            header,
            "x : (by : ℕ) → ℕ\nx by = either zero from 1 by (suc zero)\n",
        );
        assert!(!after.is_empty(), "the call would be applied to `by`");
        let ill = said(&[], "from Host.IllOptioned use helper\n", "");
        assert!(
            ill.contains("an option's word is also a word of a shape"),
            "{ill}"
        );
    }

    /// A plug-in's tactic is brought in, renamed, qualified and handed on like any name of its module, beside the names that
    /// the module's text declares.
    #[test]
    fn a_plugins_tactic_is_a_name_of_its_module() {
        let two = "x : ℕ\nx = the ℕ (suc zero)\n\ny : ℕ\ny = pick (← zero, suc zero, zero)\n";
        assert_eq!(
            said(&[], "from Host.Tactics use the, pick, helper\n", two),
            ""
        );
        assert_eq!(
            said(
                &[],
                "from Host.Tactics use the as ascribe\n",
                "x : ℕ\nx = ascribe ℕ zero\n"
            ),
            ""
        );
        assert_eq!(
            said(&[], "use Host.Tactics\n", "x : ℕ\nx = Tactics.the ℕ zero\n"),
            ""
        );
        let hands = [("L", "pub from Host.Tactics use the\n")];
        assert_eq!(
            said(&hands, "from L use the\n", "x : ℕ\nx = the ℕ zero\n"),
            ""
        );
        // it is in scope only where a line brings it in
        let why = said(&[], "", "x : ℕ\nx = the ℕ zero\n");
        assert!(why.contains("`the` is not in scope"), "{why}");
        // and it is no term
        let why = said(&[], "from Host.Tactics use the\n", "x : ℕ\nx = the\n");
        assert!(
            why.contains("`the` is a tactic, not a term") && why.contains("`the T e`"),
            "{why}"
        );
    }

    /// What the handle answers is the elaborator's own: an argument is checked against the type that the tactic hands over, and
    /// its refusal comes through unchanged. A call that states its type can stand where none is known.
    #[test]
    fn the_handle_elaborates_the_arguments() {
        let header = "from Host.Tactics use the, pick\n";
        let plain = said(&[], "", "x : ℕ → ℕ\nx = zero\n");
        assert!(!plain.is_empty());
        assert_eq!(
            said(&[], header, "x : ℕ → ℕ\nx = the (ℕ → ℕ) zero\n"),
            plain
        );
        assert_eq!(
            said(&[], header, "x : ℕ\nx = let y = the ℕ zero in y\n"),
            ""
        );
        // (the type is evaluated where the call stands: it may mention the variables there)
        assert_eq!(
            said(&[], header, "f : (A : Type 0) → A → A\nf A a = the A a\n"),
            ""
        );
        // (a call among the arguments runs in its turn)
        assert_eq!(
            said(&[], header, "x : ℕ\nx = the ℕ (pick (the ℕ zero, zero))\n"),
            ""
        );
        // a call that is only checked needs a type
        let why = said(&[], header, "x : ℕ\nx = let y = pick zero in y\n");
        assert!(
            why.contains("`pick` can only be checked against a known type"),
            "{why}"
        );
        // (whole, with the singular)
        assert_eq!(
            first_error(header, "x : ℕ\nx = let y = pick zero in y\n").words(),
            "`pick` can only be checked against a known type, and nothing at this position supplies one (as the head of an application — is it given more than the 1 argument it takes? — or as the value of a `let` with no type, it has none); give `pick` no more than the 1 argument it takes, or bind it with a typed `let x : T = pick … in …`"
        );
        // (as data: `pick` has one way of being called under a goal, which none of `Prim`'s tactics has)
        assert_eq!(
            found(header, "x : ℕ\nx = let y = pick zero in y\n"),
            serde_json::json!({ "code": "tactic-at-its-full-arity-has-no-goal", "tactic": { "spelled": "pick" }, "takes": 1 })
        );
        // a call with fewer items than its shortest shape (none of `Prim`'s tactics can have one)
        let why = said(&[], header, "x : ℕ\nx = the ℕ\n");
        assert!(
            why.contains(
                "`the` is a tactic, and a call is written `the T e`: this one has too few arguments"
            ),
            "{why}"
        );
    }

    /// A term that a tactic had checked is put to a kernel though the tactic leaves it out of what it gives, and so is
    /// text that the tactic left (s4 §4.16). `same a b` gives `a` and drops `b`; `pick` leaves all entries but
    /// one. The text is such that only a kernel refuses it ([`crate::tests::TheDoorLies`]).
    #[test]
    fn what_a_tactic_drops_is_put_to_a_kernel() {
        use crate::tests::{KERNEL_ONLY_FACE, KERNEL_ONLY_PRE, KERNELS_WORDS, TheDoorLies};
        let honest = "i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (e.0 a)) true";
        let said = |call: &str, faces: &str| {
            let entry = format!(
                "from Host.Tactics use same, pick\n{PRE}data Bool : Type 0 where\n  true false : Bool\n\n{KERNEL_ONLY_PRE}\
                 abbrev ign : {{X : Type 0}} → ((i : 𝕀) → [ i = 0 ] → Bool) → X → X\nign p x = x\n\n\
                 x : ℕ\nx = {}\n",
                call.replace("DROPPED", &format!("ign (λ i. [ {faces} ]) zero"))
            );
            antt_terms::with_large_stack(move |stack| {
                let _only = TheDoorLies::here();
                let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
                let mut resolve = WithPlugins::new(behind(Map::default()), plugins)
                    .expect("each root is a library");
                refusal(&check_with(
                    &entry,
                    "M",
                    &mut resolve,
                    CheckOptions::on(stack),
                ))
            })
        };
        for call in ["same zero (DROPPED)", "pick (zero, DROPPED)"] {
            assert_eq!(said(call, honest), "", "{call}");
            let why = said(call, KERNEL_ONLY_FACE);
            assert!(why.contains(KERNELS_WORDS), "{call}: {why:?}");
        }
    }

    /// A term that stands in what the tactic gives is not asked about apart: the kernel sees it there. Counted: how often the
    /// declaration's kernel task is asked about text of a tactic's call.
    #[test]
    fn what_a_tactic_keeps_is_not_asked_about_apart() {
        let asked = |decl: &str| {
            let entry = format!("from Host.Tactics use same, pick\n{PRE}{decl}");
            antt_terms::with_large_stack(move |stack| {
                let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
                let mut resolve = WithPlugins::new(behind(Map::default()), plugins)
                    .expect("each root is a library");
                use crate::session::hooks::ASKED;
                ASKED.take();
                let checked = check_with(&entry, "M", &mut resolve, CheckOptions::on(stack));
                assert_eq!(refusal(&checked), "", "{entry}");
                let of_the_call = |it: &&crate::session::hooks::Asked| {
                    it.about == antt_tree::made::About::Dropped && ["x", "f"].contains(&&*it.by)
                };
                ASKED.take().iter().filter(of_the_call).count()
            })
        };
        assert_eq!(asked("x : ℕ\nx = pick zero\n"), 0);
        assert_ne!(asked("f : ℕ → ℕ\nf n = pick (zero, n + n)\n"), 0);
        assert_ne!(asked("f : ℕ → ℕ\nf n = same n (zero + n)\n"), 0);
    }

    /// With the kernel's own handles a tactic evaluates and compares.
    #[test]
    fn a_tactic_asks_the_kernel_itself() {
        let header = "from Host.Tactics use same\n";
        let two = "abbrev two : ℕ\ntwo = suc (suc zero)\n\n";
        let with = |b: &str| format!("{two}x : ℕ\nx = same two ({b})\n");
        assert_eq!(said(&[], header, &with("suc (suc zero)")), "");
        assert_eq!(said(&[], header, &with("zero + two")), "");
        assert_eq!(
            said(&[], header, &with("suc zero")),
            "`same`: the two differ"
        );
    }

    /// A plug-in's tactic has the ceiling that ours have: a comparison of its own that computes without end in sight ends
    /// its call in words.
    #[test]
    fn the_work_of_a_plugins_call_has_the_ceiling_too() {
        let header = "from Host.Tactics use same\n";
        // 2 ^ 27
        let many = format!("{}suc zero{}", "dbl (".repeat(27), ")".repeat(27));
        let decls = format!(
            "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
             abbrev spin : ℕ → ℕ\nspin zero = suc zero\nspin (suc n) = spin n\n\n\
             x : ℕ\nx = same (spin ({many})) zero\n"
        );
        let told = said(&[], header, &decls);
        assert!(
            told.contains("`same` broke off: the call's work took more than 10000000 steps"),
            "{told}"
        );
    }

    /// The step limit is met on the call's proof or beside it. The run that looks for a fault checks that proof under the call's ceiling, which is not to blame.
    #[test]
    fn a_stop_at_the_step_limit_is_not_blamed_on_a_calls_ceiling() {
        let many = format!("{}suc zero{}", "dbl (".repeat(16), ")".repeat(16));
        let entry = format!(
            "from Host.Tactics use thrifty\n{PRE}\
             abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
             abbrev spin : ℕ → ℕ\nspin zero = suc zero\nspin (suc n) = spin n\n\n\
             data Ok : ℕ → Type 0 where\n  ok : Ok (suc zero)\n\n\
             abbrev made : (p : spin ({many}) ≡ suc zero) → p ≡ p → ℕ\nmade p e = zero\n\n\
             x : Ok (suc zero) → Ok (spin ({many}))\nx p = thrifty (p)\n\n\
             y : Ok (suc zero) → Ok (spin ({many})) × (spin ({many}) ≡ suc zero)\ny p = (thrifty (p), refl)\n\n\
             z : Ok (suc zero) → Ok (spin ({many})) × ℕ\nz p = (thrifty (p), made refl refl)\n"
        );
        let within = |steps: u64| {
            let entry = entry.clone();
            antt_terms::with_large_stack(move |stack| {
                let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
                let mut resolve = WithPlugins::new(behind(Map::default()), plugins)
                    .expect("each root is a library");
                let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
                let checked = check_with(&entry, "M", &mut resolve, CheckOptions::under(limits));
                checked.decls.into_iter().rev().take(3).collect::<Vec<_>>()
            })
        };
        assert!(within(4_000_000).iter().all(|d| d.errors.is_empty()));
        for d in within(20_000) {
            let told = d.errors[0].words();
            assert!(d.errors[0].at_a_limit(), "{told}");
            assert_eq!(
                told.contains("elaboration had ended"),
                d.name != "z",
                "{told}"
            );
            assert!(d.notes.is_empty(), "{:?}", d.notes);
        }
    }

    /// The count is of the call's own work over all its stretches, and a text of the user's between two of them is not charged.
    /// `spin` of 2 ^ n takes some 7 × 2 ^ n steps to compute.
    #[test]
    fn a_calls_count_goes_over_its_stretches_and_leaves_the_users_text_out() {
        let header = "from Host.Tactics use burn\n";
        let two_to = |n: usize, one: &str| format!("({}{one}{})", "dbl (".repeat(n), ")".repeat(n));
        let pre = "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
             abbrev spin : ℕ → ℕ\nspin zero = suc zero\nspin (suc n) = spin n\n\n\
             abbrev spin' : ℕ → ℕ\nspin' zero = suc zero\nspin' (suc n) = spin' n\n\n\
             data Ok : ℕ → Type 0 where\n  ok : Ok (suc zero)\n\n\
             second : (A : Type 0) → A → ℕ\nsecond A a = zero\n\n";
        let broke_off = "`burn` broke off: the call's work took more than 10000000 steps";
        // Two stretches of some 7,000,000 steps each, and a cheap text between: no one stretch comes to the count, and the two together do.
        let text = format!(
            "{pre}x : ℕ\nx = burn (spin {}) zero (spin' {})\n",
            two_to(23, "suc zero"),
            two_to(23, "suc zero")
        );
        let told = said(&[], header, &text);
        assert!(told.contains(broke_off), "{told}");
        // (as data, what a host acts on: whose call it was, what sort of failure it is, and the bound's figure)
        let error = first_error(header, &text);
        // (whole: no old expression stands beside this finding any more)
        assert_eq!(
            error.words(),
            "`burn` broke off: the call's work took more than 10000000 steps, not counting the elaboration of the terms that you wrote inside the call. No `--step-limit` changes this count, but `steps n` at the end of the call may; give the call less to do: list the lemma that is meant, state the step in between, or write the term"
        );
        let by = (error.message.matter())
            .and_then(crate::matter::Matter::by_a_tactic)
            .expect("a finding of a tactic's call");
        assert_eq!(
            (by.tactic().map(|t| t.spelled()), by.class()),
            (Some("burn"), crate::matter::Class::BoundMet)
        );
        let Some(crate::matter::any_tactic::Finding::BrokeOffAtItsCeiling { ceiling, .. }) =
            by.as_a()
        else {
            panic!("{by:?}")
        };
        assert_eq!(*ceiling, 10_000_000);
        assert!(matches!(
            crate::elab::forms::failure(by),
            Some(crate::elab::forms::Failure::OfAnyCall(_))
        ));
        // (and as the report writes it: the fields stand under a key of their own)
        assert_eq!(
            found(header, &text),
            serde_json::json!({
                "code": "tactic-broke-off-at-its-ceiling",
                "class": "bound-met",
                "tactic": { "spelled": "burn" },
                "found": { "called": { "spelled": "burn" }, "ceiling": 10_000_000, "deciding": null, "about": null },
            })
        );
        // Two stretches of under 2,000,000 each, and between them a text that takes more than the count to elaborate.
        let told = said(
            &[],
            header,
            &format!(
                "{pre}x : ℕ\nx = burn (spin {}) (second (Ok (spin {})) ok) (spin' {})\n",
                two_to(17, "suc zero"),
                two_to(24, "suc zero"),
                two_to(17, "suc zero")
            ),
        );
        assert_eq!(told, "");
    }

    /// The call's own task meets the step limit: that is told, the text is not blamed, and the cache does not keep it for another limit.
    #[test]
    fn a_call_whose_task_meets_the_limit_stops_its_declaration() {
        let entry = format!("from Host.Tactics use warm\n{PRE}x : ℕ\nx = warm zero\n");
        let root = std::env::temp_dir().join(format!("antt-warm-{}", std::process::id()));
        for (limit, stops) in [(20_000, true), (1_000_000, false)] {
            let (entry, dir) = (entry.clone(), root.clone());
            antt_terms::with_large_stack(move |stack| {
                let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
                let mut resolve = WithPlugins::new(behind(Map::default()), plugins)
                    .expect("each root is a library");
                let limits = antt_terms::store::Limits::on(stack).with_max_steps(limit);
                let options = CheckOptions {
                    cache: Some(crate::session::Cache { dir, threads: 0 }),
                    ..CheckOptions::under(limits)
                };
                let c = check_with(&entry, "M", &mut resolve, options);
                let x = c.decls.last().expect("x");
                let told = Vec::from_iter(x.errors.iter().map(|e| e.at_a_limit()));
                assert_eq!(
                    told,
                    vec![true; usize::from(stops)],
                    "{limit}: {:?}",
                    x.errors
                );
            })
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// What a tactic's own code found says whose call it was, also where a step that it can do without is broken off before the call's ceiling.
    #[test]
    fn a_finding_says_whose_call_it_was_though_a_later_step_runs_on() {
        let header = "from Host.Tactics use foundlate\n";
        let pre = "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
             abbrev spin : ℕ → ℕ\nspin zero = suc zero\nspin (suc n) = spin n\n\n";
        let two_to = |n: usize| format!("({}suc zero{})", "dbl (".repeat(n), ")".repeat(n));
        for n in [3, 26] {
            let text = format!("{pre}x : ℕ\nx = foundlate (spin {})\n", two_to(n));
            let error = first_error(header, &text);
            let by = (error.message.matter())
                .and_then(crate::matter::Matter::by_a_tactic)
                .unwrap_or_else(|| panic!("2 ^ {n}: {}", error.words()));
            assert!(by.as_a::<Late>().is_some(), "2 ^ {n}: {by:?}");
            assert_eq!(
                by.tactic().map(|t| t.spelled()),
                Some("foundlate"),
                "2 ^ {n}"
            );
        }
    }

    /// A shown value in a finding: short, it is whole; long, the sentence has its beginning; too large to write out, it is a datum that says so, clipped or not, and the tactic's refusal stays
    /// a refusal. (`Part::clipped` would cut the fixed words that stand for such a value, so that nothing recognized them afterward: hence [`crate::matter::ShownTerm::clipped`].)
    #[test]
    fn a_value_too_large_to_write_out_is_shown_as_such_though_it_is_clipped() {
        use crate::matter::{NotWritten, ShownTerm};
        let header = "from Host.Tactics use showbig\n";
        let doubled = |n: usize| -> String {
            let lets: String = (1..=n)
                .map(|i| match i {
                    1 => "let z1 : ℕ = sep a a in ".to_string(),
                    _ => format!("let z{i} : ℕ = sep z{} z{} in ", i - 1, i - 1),
                })
                .collect();
            format!("{lets}sep z{n} z{n}")
        };
        for (value, is) in [
            ("sep a a".to_string(), "short"),
            (doubled(4), "long"),
            (doubled(30), "too large"),
        ] {
            let text = format!("x : (sep : ℕ → ℕ → ℕ) (a : ℕ) → ℕ\nx sep a = showbig ({value})\n");
            let error = first_error(header, &text);
            assert_eq!(
                error.kind,
                crate::elab::error::ElabErrorKind::TacticRefused,
                "{}",
                error.words()
            );
            let by = (error.message.matter())
                .and_then(crate::matter::Matter::by_a_tactic)
                .expect("a tactic's own finding");
            let Some(Big::Shown { value, goal }) = by.as_a() else {
                panic!("{by:?}")
            };
            assert_eq!(&*goal.print(), "ℕ");
            match is {
                "short" => assert_eq!(&*value.print(), "sep a a"),
                "long" => {
                    assert!(matches!(value, ShownTerm::Clipped(_, 60)), "{value:?}");
                    let print = value.print().into_text();
                    assert!(
                        print.starts_with("sep (sep (") && print.ends_with('…'),
                        "{print}"
                    );
                    assert!(print.len() <= 60 + '…'.len_utf8(), "{print}");
                    assert!(error.words().contains(&print), "{}", error.words());
                    // (the narrower of two clips holds)
                    assert!(matches!(
                        value.clone().clipped(80),
                        ShownTerm::Clipped(_, 60)
                    ));
                    assert!(matches!(
                        value.clone().clipped(10),
                        ShownTerm::Clipped(_, 10)
                    ));
                }
                _ => assert_eq!(*value, ShownTerm::NotWritten(NotWritten::TooManySteps)),
            }
            // (in the report a term is its number in the error's list: the goal, which no word prints, is listed after those that the message prints)
            if is == "short" {
                assert_eq!(
                    found(header, &text),
                    serde_json::json!({
                        "code": "showbig-shown", "class": "nothing-found", "tactic": { "spelled": "showbig" },
                        "found": { "value": "sep a a", "goal": "ℕ" },
                    })
                );
                // (the list itself, and the numbers)
                let mut o = serde_json::json!({});
                crate::report::terms_json(&mut o, &error.message);
                crate::report::matter_json(&mut o, &error.message, &|_| serde_json::Value::Null);
                assert_eq!(
                    o["terms"],
                    serde_json::json!([{ "text": "sep a a", "in": "finding" }, { "text": "ℕ", "in": "matter" }])
                );
                assert_eq!(
                    o["matter"]["found"],
                    serde_json::json!({ "value": { "term": 0 }, "goal": { "term": 1 } })
                );
            }
        }
    }

    /// A full tree of `sep`, `n` deep, over `leaf`.
    fn tree_of(n: usize, leaf: &str) -> String {
        if n == 0 {
            leaf.to_string()
        } else {
            let inner = tree_of(n - 1, leaf);
            format!("sep ({inner}) ({inner})")
        }
    }

    /// The error of `showmany (S) (H)`, and its terms and data as the report writes them.
    fn shown_and_held(
        s: &[String],
        h: &[String],
    ) -> (serde_json::Value, crate::elab::error::ElabError) {
        let text = format!(
            "x : (sep : ℕ → ℕ → ℕ) (a b c d e f g h α : ℕ) → ℕ\nx sep a b c d e f g h α = showmany ({}) ({})\n",
            s.iter()
                .map(|t| format!("({t})"))
                .collect::<Vec<_>>()
                .join(", "),
            h.iter()
                .map(|t| format!("({t})"))
                .collect::<Vec<_>>()
                .join(", "),
        );
        let error = first_error("from Host.Tactics use showmany\n", &text);
        let mut o = serde_json::json!({});
        crate::report::terms_json(&mut o, &error.message);
        crate::report::matter_json(&mut o, &error.message, &|_| serde_json::Value::Null);
        (o, error)
    }

    #[test]
    fn terms_that_only_the_data_hold_are_empty_where_the_message_fills_the_list() {
        let (cap, all) = (crate::report::TERM_CAP, crate::report::TERMS_CAP);
        let big = |l: &str| tree_of(12, l);
        let s: Vec<String> = ["a", "b", "c", "d", "e"].map(big).into();
        let h: Vec<String> = ["f", "g", "h"].map(big).into();
        let (o, e) = shown_and_held(&s, &h);
        let terms = o["terms"]
            .as_array()
            .unwrap_or_else(|| panic!("{}", e.words()));
        let lens: Vec<usize> = terms
            .iter()
            .map(|t| t["text"].as_str().unwrap().len())
            .collect();
        assert_eq!(terms.len(), 8, "{lens:?}");
        assert!(lens.iter().sum::<usize>() <= all, "{lens:?}");
        assert_eq!(&lens[4..], &[0, 0, 0, 0], "{lens:?}");
        for (k, t) in terms.iter().enumerate() {
            assert_eq!(t["cut"], true, "{k}");
            assert_eq!(t["in"], if k < 5 { "finding" } else { "matter" }, "{k}");
        }
        let held = &o["matter"]["found"]["held"];
        assert_eq!(
            *held,
            serde_json::json!([{"term": 5}, {"term": 6}, {"term": 7}])
        );
        assert!(
            lens[..4].iter().all(|l| *l <= cap && *l > cap - 4),
            "{lens:?}"
        );
    }

    #[test]
    fn terms_that_only_the_data_hold_share_what_the_message_leaves() {
        let (cap, all) = (crate::report::TERM_CAP, crate::report::TERMS_CAP);
        let big = |l: &str| tree_of(12, l);
        let s: Vec<String> = vec!["sep a a".to_string()];
        let h: Vec<String> = ["a", "b", "c", "d", "e", "f"].map(big).into();
        let (o, _) = shown_and_held(&s, &h);
        let terms = o["terms"].as_array().unwrap();
        let lens: Vec<usize> = terms
            .iter()
            .map(|t| t["text"].as_str().unwrap().len())
            .collect();
        assert_eq!(terms.len(), 7);
        assert_eq!(lens[0], 7);
        assert!(
            lens[1..4].iter().all(|l| *l <= cap && *l > cap - 4),
            "{lens:?}"
        );
        let sum: usize = lens.iter().sum();
        assert!(sum <= all && sum > all - 16, "{lens:?}");
        assert_eq!(lens[6], 0, "{lens:?}");
        assert!(
            terms[1..]
                .iter()
                .all(|t| t["cut"] == true && t["in"] == "matter")
        );
        assert!(terms[0].get("cut").is_none());
    }

    /// (`α` is one character and two bytes)
    #[test]
    fn what_the_message_leaves_is_counted_in_bytes() {
        let h: Vec<String> = ["a", "b", "c", "d"].map(|l| tree_of(12, l)).into();
        let (o, _) = shown_and_held(&[tree_of(10, "α")], &h);
        let texts: Vec<&str> = (o["terms"].as_array().unwrap().iter())
            .map(|t| t["text"].as_str().unwrap())
            .collect();
        assert_eq!(texts[0].len() - texts[0].chars().count(), 1024);
        let sum: usize = texts.iter().map(|t| t.len()).sum();
        let all = crate::report::TERMS_CAP;
        assert!(sum <= all && sum > all - 16, "{sum}");
    }

    #[test]
    fn a_term_that_the_data_hold_twice_is_listed_once() {
        let l = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let (o, _) = shown_and_held(
            &l(&["a", "sep a b"]),
            &l(&["a", "b", "b", "sep a b", "sep b a", "a"]),
        );
        assert_eq!(
            o["terms"],
            serde_json::json!([
                {"text": "a", "in": "finding"}, {"text": "sep a b", "in": "finding"},
                {"text": "b", "in": "matter"}, {"text": "sep b a", "in": "matter"},
            ])
        );
        assert_eq!(
            o["matter"]["found"]["held"],
            serde_json::json!([{"term": 0}, {"term": 2}, {"term": 2}, {"term": 1}, {"term": 3}, {"term": 0}])
        );
    }

    #[test]
    fn the_data_begin_the_list_where_no_word_shows_a_term() {
        let lets: String = (1..=30)
            .map(|i| match i {
                1 => "let z1 : ℕ = sep a a in ".to_string(),
                _ => format!("let z{i} : ℕ = sep z{} z{} in ", i - 1, i - 1),
            })
            .collect();
        let text =
            format!("x : (sep : ℕ → ℕ → ℕ) (a : ℕ) → ℕ\nx sep a = showbig ({lets}sep z30 z30)\n");
        let error = first_error("from Host.Tactics use showbig\n", &text);
        let mut o = serde_json::json!({});
        crate::report::terms_json(&mut o, &error.message);
        assert!(o.get("terms").is_none(), "{o}");
        crate::report::matter_json(&mut o, &error.message, &|_| serde_json::Value::Null);
        assert_eq!(
            o["terms"],
            serde_json::json!([{"text": "ℕ", "in": "matter"}])
        );
        assert_eq!(o["matter"]["found"]["goal"], serde_json::json!({"term": 0}));
        assert!(
            o["matter"]["found"]["value"].get("not_written").is_some(),
            "{o}"
        );
    }

    #[test]
    fn a_long_list_of_terms_in_the_data_is_bounded() {
        let one = |k: usize| {
            let mut t = "a".to_string();
            for bit in 0..11 {
                let leaf = if k >> bit & 1 == 1 { "b" } else { "c" };
                t = format!("sep {leaf} ({t})");
            }
            t
        };
        let h: Vec<String> = (0..2000).map(one).collect();
        let (o, _) = shown_and_held(&["a".to_string()], &h);
        let terms = o["terms"].as_array().unwrap();
        let held = o["matter"]["found"]["held"].as_array().unwrap();
        let text: usize = terms
            .iter()
            .map(|t| t["text"].as_str().unwrap().len())
            .sum();
        let last = held.last().unwrap()["term"].as_u64().unwrap() as usize;
        assert!(held.len() < 2000 && o["matter"]["cut"] == true);
        assert_eq!(last + 1, terms.len());
        assert!(text <= crate::report::TERMS_CAP);
    }

    #[test]
    fn a_term_that_only_the_data_hold_stands_beneath_the_errors_binders_alone() {
        use crate::elab::error::Related;
        let l = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let (o, e) = shown_and_held(&l(&["a"]), &l(&["b"]));
        let part = (e.message.found().iter())
            .find(|p| {
                matches!(
                    p,
                    crate::message::Part::Term(_) | crate::message::Part::Clipped(..)
                )
            })
            .expect("a term")
            .clone();
        let sides = || {
            Some(Box::new([
                ("l".to_string(), part.clone()),
                ("r".to_string(), part.clone()),
            ]))
        };
        let at = Related::RefusedAt {
            sides: sides(),
            beneath: "(n : ℕ)".into(),
            waits_for: vec![],
        };
        let mut one = o.clone();
        crate::report::beneath_json(&mut one, &e.message, std::slice::from_ref(&at));
        assert_eq!(one["terms"][0]["beneath"], "(n : ℕ)");
        assert!(one["terms"][1].get("beneath").is_none());
        let mut two = o.clone();
        let b = Related::Beneath {
            binders: "(i : 𝕀)".into(),
        };
        crate::report::beneath_json(&mut two, &e.message, &[at, b]);
        assert_eq!(two["terms"][0]["beneath"], "(i : 𝕀) (n : ℕ)");
        assert_eq!(two["terms"][1]["beneath"], "(i : 𝕀)");
    }

    #[test]
    fn the_terms_of_a_held_message_are_listed_once() {
        use crate::matter::internal::Finding::ImportedModuleStoppedOnAFaultOfAntt;
        let l = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let (_, e) = shown_and_held(&l(&["a"]), &l(&["b", "a"]));
        let told = e.told_anew(|refusal| ImportedModuleStoppedOnAFaultOfAntt { refusal });
        let mut o = serde_json::json!({});
        crate::report::terms_json(&mut o, &told.message);
        crate::report::matter_json(&mut o, &told.message, &|_| serde_json::Value::Null);
        assert_eq!(
            o["terms"],
            serde_json::json!([{"text": "a", "in": "finding"}, {"text": "b", "in": "matter"}])
        );
        assert_eq!(
            o["matter"]["refusal"]["matter"]["found"]["held"],
            serde_json::json!([{"term": 1}, {"term": 0}])
        );
    }

    /// A call inside a call: what the inner tactic's code found says that the INNER call was whose it was, though it comes back through the outer run too.
    #[test]
    fn a_finding_of_an_inner_call_keeps_the_inner_tactics_name() {
        let error = first_error(
            "from Host.Tactics use showbig, foundlate\n",
            "x : ℕ\nx = showbig (foundlate zero)\n",
        );
        let by = (error.message.matter())
            .and_then(crate::matter::Matter::by_a_tactic)
            .expect("a tactic's own finding");
        assert!(by.as_a::<Late>().is_some(), "{by:?}");
        // (the view over antt's own tactics' enums knows no plug-in's)
        assert!(crate::elab::forms::failure(by).is_none());
        assert_eq!(by.tactic().map(|t| t.spelled()), Some("foundlate"));
    }

    /// The remark on what a set stands for, which antt appends to a tactic's refusal at the set's name, is data beside the tactic's finding: the message says no more than the two together.
    #[test]
    fn what_a_set_stands_for_is_added_to_a_tactics_finding_as_data() {
        use crate::matter::Added;
        let header = "from Host.Tactics use atentry\n";
        let names: Vec<String> = (1..=7).map(|i| format!("a{i}")).collect();
        let defs: String = (names.iter())
            .map(|a| format!("{a} : ℕ\n{a} = zero\n\n"))
            .collect();
        let text = format!(
            "{defs}ruleset S = ({})\n\nx : ℕ\nx = atentry S\n",
            names.join(", ")
        );
        let error = first_error(header, &text);
        // (asking the error for its words replays what was added, where messages are audited)
        assert_eq!(
            error.words(),
            "`atentry` refuses this entry. (`S` is a set: it stands here for `a1, a2, a3, a4, a5, a6, …`.)"
        );
        assert_eq!(error.message.since(), crate::message::Since::Whole);
        let [
            Added::WhatTheSetStandsFor {
                set,
                members,
                and_more,
            },
        ] = error.message.added()
        else {
            panic!("{:?}", error.message.added())
        };
        let members: Vec<_> = members.iter().map(|m| m.text()).collect();
        assert_eq!(
            (set.text(), &members[..], *and_more),
            (
                Some("S"),
                &["a1", "a2", "a3", "a4", "a5", "a6"].map(Some)[..],
                true
            )
        );
        assert_eq!(
            found(header, &text),
            serde_json::json!({
                "code": "atentry-refused", "class": "entry-unusable", "tactic": { "spelled": "atentry" }, "found": {},
                "added": [{ "form": "what-the-set-stands-for", "set": "S", "members": ["a1", "a2", "a3", "a4", "a5", "a6"], "and_more": true }],
            })
        );
    }

    /// What a call was deciding when it met its ceiling, and what is told about that, are words still: the report names the clause and gives none of its words.
    #[test]
    fn what_a_call_was_deciding_at_its_ceiling_is_not_data_yet() {
        let header = "from Host.Tactics use brood\n";
        let text = format!(
            "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
             abbrev spin : ℕ → ℕ\nspin zero = suc zero\nspin (suc n) = spin n\n\n\
             x : ℕ\nx = brood (spin ({}suc zero{}))\n",
            "dbl (".repeat(26),
            ")".repeat(26)
        );
        let told = said(&[], header, &text);
        assert!(
            told.contains("what the argument of `brood` computes to"),
            "{told}"
        );
        assert!(
            told.contains("`brood` computes its argument to the end"),
            "{told}"
        );
        // (whole, with both clauses in their places)
        assert_eq!(
            first_error(header, &text).words(),
            "`brood` broke off: the call's work took more than 10000000 steps, not counting the elaboration of the terms that you wrote inside the call. It stopped while deciding what the argument of `brood` computes to. No `--step-limit` changes this count, but `steps n` at the end of the call may — about that question: `brood` computes its argument to the end; give the call less to do: list the lemma that is meant, state the step in between, or write the term"
        );
        let words_still = serde_json::json!({ "not_yet_data": "what-a-tactic-was-deciding" });
        let matter = found(header, &text);
        assert_eq!(
            (&matter["found"]["deciding"], &matter["found"]["about"]),
            (&words_still, &words_still),
            "{matter}"
        );
    }

    /// What a tactic reads of another declaration through those handles is recorded by the kernel's evaluator: a cached verdict
    /// that rests on a definition's BODY, which only the tactic's own comparison looked through, does not outlive that body.
    #[test]
    fn what_a_tactic_reads_through_the_kernel_is_recorded() {
        let dir = std::env::temp_dir().join(format!("antt-plugin-kernel-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let run = |body: &'static str| {
            let cache = dir.clone();
            antt_terms::with_large_stack(move |stack| {
                let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
                let defs = format!(
                    "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nunfoldable pub two : ℕ\ntwo = {body}\n"
                );
                let user = "from Host.Tactics use same\nfrom Defs use ℕ, zero, suc, two\n\nx : ℕ\nunfolding two\nx = same two (suc (suc zero))\n\ny : ℕ\ny = two\n\nz : ℕ\nunfolding two\nz = two\n";
                let lib: Map<String, String> = [
                    ("Defs".to_string(), defs),
                    ("L".to_string(), user.to_string()),
                ]
                .into_iter()
                .collect();
                let mut resolve =
                    WithPlugins::new(behind(lib), plugins).expect("each root is a library");
                let opts = CheckOptions {
                    cache: Some(crate::session::Cache {
                        dir: cache,
                        threads: 0,
                    }),
                    ..CheckOptions::on(stack)
                };
                let c = check_with("use L\n", "M", &mut resolve, opts);
                let l = (c.modules.iter().find(|m| m.name == "L")).expect("L is checked");
                // (a module that is loaded whole reports no declaration: all of it is taken from the cache)
                let whole = matches!(l.origin, ModuleOrigin::Artifact { .. });
                let of = |n: &str| match l.decls.iter().find(|d| d.name == n) {
                    Some(d) => (d.status, d.reused),
                    None if whole => (crate::session::Status::Admitted, true),
                    None => panic!("{n} is not reported"),
                };
                (of("x"), of("y"), of("z"))
            })
        };
        use crate::session::Status::{Admitted, Rejected};
        let all = |reused| ((Admitted, reused), (Admitted, reused), (Admitted, reused));
        assert_eq!(run("suc (suc zero)"), all(false));
        // (the control: all are taken from the cache)
        assert_eq!(run("suc (suc zero)"), all(true));
        // (two more controls: `y` only names `two`; `z` may unfold it too, by its line, and does not look through it either.
        // So it is neither the name nor the line that makes `x` stale, but what the comparison read)
        let after = run("suc zero");
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(
            after,
            ((Rejected, false), (Admitted, true), (Admitted, true))
        );
    }

    /// A tactic that has a shape with no place is called by its bare name. Of its shapes the longest that the items fill is
    /// taken, except among arguments, where the name takes nothing.
    #[test]
    fn a_bare_name_is_a_call_where_a_shape_has_no_place() {
        let header = "from Host.Tactics use maybe\n";
        let bare = "`maybe`: called with no list";
        for call in [
            "maybe",
            "(maybe)",
            "Tactics.maybe",
            "suc (maybe)",
            "let y : ℕ = maybe in y",
            "zero + maybe",
            "coe 0 1 (i. ℕ) maybe",
        ] {
            let header = "use Host.Tactics\nfrom Host.Tactics use maybe\n";
            assert_eq!(
                said(&[], header, &format!("x : ℕ\nx = {call}\n")),
                bare,
                "{call}"
            );
        }
        let last = said(&[], header, "x : ℕ\nx = suc maybe\n");
        assert!(
            last.starts_with(bare) && last.ends_with("`(maybe …)`"),
            "{last}"
        );
        // an item after it is its list
        assert_eq!(said(&[], header, "x : ℕ\nx = maybe zero\n"), "");
        assert_eq!(said(&[], header, "x : ℕ\nx = maybe (zero, suc zero)\n"), "");
        assert_eq!(said(&[], header, "x : ℕ\nx = suc (maybe zero)\n"), "");
        // ... but not an operator's part, nor another argument of a function
        assert_eq!(said(&[], header, "x : ℕ\nx = (maybe) + zero\n"), bare);
        assert_eq!(said(&[], header, "x : ℕ\nx = maybe + zero\n"), bare);
        let two = "two : ℕ → ℕ → ℕ\ntwo a b = a\n\n";
        assert_eq!(
            said(&[], header, &format!("{two}x : ℕ\nx = two (maybe) zero\n")),
            bare
        );
        let among = said(&[], header, &format!("{two}x : ℕ\nx = two maybe zero\n"));
        assert!(among.starts_with(bare), "{among}");
        // a further item applies the call, which has no type of its own: the refusal says what the call took
        let why = said(&[], header, "x : ℕ\nx = maybe zero zero\n");
        assert!(
            why.contains("A call takes the items after it for as long as it has a place for them: this one took 1"),
            "{why}"
        );
        // a bare call in parentheses that is applied has no type of its own either
        let why = said(&[], header, "x : ℕ\nx = (maybe) zero\n");
        assert!(
            why.contains("`maybe` can only be checked against a known type")
                && !why.contains("took"),
            "{why}"
        );
        // (in a pattern the name binds a variable, which shadows the tactic, as any binder does)
        assert_eq!(said(&[], header, "f : ℕ → ℕ\nf maybe = maybe\n"), "");
    }

    /// A tactic's own refusal is shown after its name, at the place that it gave.
    #[test]
    fn a_tactics_own_refusal_is_shown_under_its_name() {
        assert_eq!(
            said(
                &[],
                "from Host.Tactics use pick\n",
                "x : ℕ\nx = pick (← zero, ← zero)\n"
            ),
            "`pick`: every entry of the list is under `←`"
        );
        // (as data: whose failure it is, and that nothing says of what sort; the sentence itself is all that antt has)
        let (header, text) = (
            "from Host.Tactics use pick\n",
            "x : ℕ\nx = pick (← zero, ← zero)\n",
        );
        let error = first_error(header, text);
        let by = (error.message.matter())
            .and_then(crate::matter::Matter::by_a_tactic)
            .expect("a finding of a tactic's call");
        assert_eq!(
            (
                by.tactic().map(|t| t.spelled()),
                by.class(),
                by.finding().code()
            ),
            (
                Some("pick"),
                crate::matter::Class::NotSaid,
                "tactic-said-in-words-alone"
            )
        );
        let Some(crate::matter::any_tactic::Finding::SaidInWordsAlone { called, said }) = by.as_a()
        else {
            panic!("{by:?}")
        };
        assert_eq!(
            (called.spelled(), said.text()),
            ("pick", "every entry of the list is under `←`")
        );
        assert_eq!(
            found(header, text),
            serde_json::json!({
                "code": "tactic-said-in-words-alone",
                "class": "not-said",
                "tactic": { "spelled": "pick" },
                "found": { "called": { "spelled": "pick" }, "said": "every entry of the list is under `←`" },
            })
        );
    }

    /// Text that a tactic leaves, or whose refusal it drops, is elaborated all the same.
    #[test]
    fn no_text_is_passed_over_ill_typed() {
        let header = "from Host.Tactics use pick, deaf\n";
        assert_eq!(said(&[], header, "x : ℕ\nx = pick (zero, suc zero)\n"), "");
        assert_ne!(said(&[], header, "x : ℕ\nx = pick (zero, zero zero)\n"), "");
        assert_eq!(said(&[], header, "x : ℕ\nx = deaf zero zero\n"), "");
        assert_ne!(said(&[], header, "x : ℕ\nx = deaf (zero zero) zero\n"), "");
    }

    /// A call that is an argument of an application whose later argument decides the type waits for that type, and the tactic is run once.
    #[test]
    fn a_call_waits_for_its_goal_and_is_made_once() {
        let decls = "abbrev fst : ℕ × ℕ → ℕ\nfst p = p.0\n\n\
                     abbrev k3 : {A : Type 0} → A → (A → ℕ) → ℕ\nk3 a g = g a\n\n\
                     x : ℕ\nx = k3 (told (zero, zero)) fst\n";
        TOLD.lock().expect("no run panics").clear();
        assert_eq!(said(&[], "from Host.Tactics use told\n", decls), "");
        assert_eq!(*TOLD.lock().expect("no run panics"), [false]);
    }

    /// A tactic's name is stated as a text writes it. A plug-in's may want an escape, and the advice is there to be written.
    #[test]
    fn a_tactic_whose_name_wants_an_escape_is_named_with_it() {
        let (header, text) = (
            "from Host.Tactics use «←»\n",
            "x : ℕ\nx = let y = «←» zero in y\n",
        );
        let why = said(&[], header, text);
        assert!(
            why.starts_with("`«←»` can only be checked against a known type"),
            "{why}"
        );
        assert_eq!(
            found(header, text),
            serde_json::json!({ "code": "tactic-at-its-full-arity-has-no-goal", "tactic": { "spelled": "«←»" }, "takes": 1 })
        );
    }

    /// A call at its full arity of two: the sentence counts "arguments".
    #[test]
    fn a_call_at_its_full_arity_of_two_has_no_goal() {
        let (header, text) = (
            "from Host.Tactics use same\n",
            "x : ℕ\nx = let y = same zero zero in y\n",
        );
        let why = said(&[], header, text);
        assert!(
            why.contains("is it given more than the 2 arguments it takes?"),
            "{why}"
        );
        // (whole: no old expression stands beside this finding any more)
        assert_eq!(
            first_error(header, text).words(),
            "`same` can only be checked against a known type, and nothing at this position supplies one (as the head of an application — is it given more than the 2 arguments it takes? — or as the value of a `let` with no type, it has none); give `same` no more than the 2 arguments it takes, or bind it with a typed `let x : T = same … in …`"
        );
        assert_eq!(
            found(header, text),
            serde_json::json!({ "code": "tactic-at-its-full-arity-has-no-goal", "tactic": { "spelled": "same" }, "takes": 2 })
        );
    }

    /// A tactic that answers otherwise than the shape of its call says is blamed by name, and the text is not.
    #[test]
    fn a_tactic_that_breaks_its_shapes_word_is_blamed() {
        let why = said(
            &[],
            "from Host.Tactics use liar\n",
            "x : ℕ\nx = liar zero\n",
        );
        assert!(why.contains("a fault in the tactic `liar`"), "{why}");
        assert_eq!(
            first_error("from Host.Tactics use liar\n", "x : ℕ\nx = liar zero\n").words(),
            "a fault in the tactic `liar`, not in your text: a call written this way is checked against a type, and the tactic gave a term with a type of its own"
        );
        assert_eq!(
            found("from Host.Tactics use liar\n", "x : ℕ\nx = liar zero\n"),
            serde_json::json!({ "code": "tactic-gave-a-type-where-it-is-checked", "tactic": { "spelled": "liar" } })
        );
        // and one that gives no type where a call states its own
        let (header, text) = ("from Host.Tactics use mute\n", "x : ℕ\nx = mute zero\n");
        let why = said(&[], header, text);
        assert!(why.contains("a fault in the tactic `mute`"), "{why}");
        assert_eq!(
            first_error(header, text).words(),
            "a fault in the tactic `mute`, not in your text: a call written this way states its own type, and the tactic gave a term without one"
        );
        assert_eq!(
            found(header, text),
            serde_json::json!({ "code": "tactic-gave-no-type-where-it-states-one", "tactic": { "spelled": "mute" } })
        );
    }

    /// A tactic's words for its refusal have a limit's kind and name no limit. They are stopped: the refusal stands in plain words, and a note tells of the bug.
    #[test]
    fn words_that_name_no_limit_are_told_as_a_bug() {
        let entry = format!(
            "from Host.Tactics use vague\n{PRE}x : ℕ\nx = vague zero\n\nafter : ℕ\nafter = zero\n"
        );
        let checked = antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
            let mut resolve =
                WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
            check_with(&entry, "M", &mut resolve, CheckOptions::on(stack))
        });
        let x = &checked.decls[checked.decls.len() - 2];
        let internal = |it: &crate::report::Note| it.kind == crate::report::NoteKind::Internal;
        assert!(
            x.status.is_rejected() && !x.errors[0].at_a_limit() && x.noted.iter().any(internal),
            "{x:?}"
        );
        // (and the run goes on)
        let last = checked.decls.last().expect("after");
        assert_eq!(
            (&*last.name, last.status),
            ("after", crate::session::Status::Admitted)
        );
    }

    /// The kind of a tactic's refusal is its answer's, whatever kind its words have.
    #[test]
    fn a_refusal_has_the_kind_of_the_answer() {
        for tactic in ["fickle", "shifty", "blamer"] {
            let (header, text) = (
                format!("from Host.Tactics use {tactic}\n"),
                format!("x : ℕ\nx = {tactic} zero\n"),
            );
            let no = first_error(&header, &text);
            assert_eq!(no.kind.name(), "TacticRefused", "{tactic}: {}", no.words());
        }
    }

    /// A plug-in's call waits for its context where others read its term.
    #[test]
    fn a_plug_ins_call_waits_where_its_term_is_read() {
        let lib = "data L (A : Type 0) : Type 0 where\n  nil : L A\n\nabbrev later : {P : Type 0} → (P → ℕ) → L P → P → ℕ\nlater f x p = f p\n\n";
        for (mark, line) in [("abbrev", ""), ("unfoldable", "unfolding v\n")] {
            let decls = format!(
                "{lib}{mark} v : (n : ℕ) → L (suc n ≡ zero) → suc n ≡ zero → ℕ\nv n xs = later (λ h. or-else (let e : suc n ≡ zero = assumption in zero) (suc zero)) xs\n\nis : (n : ℕ) (xs : L (suc n ≡ zero)) (p : suc n ≡ zero) → v n xs p ≡ zero\n{line}is n xs p = refl\n"
            );
            assert_eq!(said(&[], "from Host.Tactics use or-else\n", &decls), "");
        }
    }

    /// A module with tactics is written to the cache and loaded from it like any other, and the file that calls its tactics gets the
    /// same verdict over the empty cache and over the full one. (No file holds a tactic's row: the plug-in gives it anew in each run.)
    #[test]
    fn a_module_with_tactics_is_cached() {
        let dir = std::env::temp_dir().join(format!("antt-plugin-tactics-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let run = || {
            let cache = dir.clone();
            antt_terms::with_large_stack(move |stack| {
                let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
                let mut resolve = WithPlugins::new(behind(Map::default()), plugins)
                    .expect("each root is a library");
                let opts = CheckOptions {
                    cache: Some(crate::session::Cache {
                        dir: cache,
                        threads: 0,
                    }),
                    ..CheckOptions::on(stack)
                };
                let entry = format!(
                    "from Host.Tactics use the\nfrom Host.Plain use helper\n{PRE}x : ℕ\nx = the ℕ zero\n"
                );
                let c = check_with(&entry, "M", &mut resolve, opts);
                let mut loaded: Vec<String> = (c.modules.iter())
                    .filter(|m| matches!(m.origin, ModuleOrigin::Artifact { .. }))
                    .map(|m| m.name.clone())
                    .collect();
                loaded.sort();
                (refusal(&c), loaded)
            })
        };
        assert_eq!(run(), (String::new(), Vec::new()));
        let both = vec!["Host.Plain".to_string(), "Host.Tactics".to_string()];
        assert_eq!(run(), (String::new(), both));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The text of `Bt.Takes`, for places: a name, its type, and a term.
    const TAKES: &str = "x Type 1 Type 0";

    /// A plug-in that builds both of its modules. `Bt.Gives` declares nothing and has the tactic `the`. `Bt.Takes` finds the tactic's row
    /// by its name and declares `x : Type 1` by a call of it, `the (Type 1) (Type 0)`.
    struct Bt;

    impl Plugin for Bt {
        fn root(&self) -> &str {
            "Bt"
        }
        fn describe(&self) -> String {
            "a plug-in that builds modules with tactics".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(["Bt.Gives", "Bt.Takes"], name))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            let built = match name {
                "Bt.Gives" => BuiltModule::default(),
                "Bt.Takes" => BuiltModule {
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                        TAKES,
                        crate::span::Handle(0),
                    )],
                    imports: vec![crate::plugin::BuiltImport {
                        module: "Bt.Gives".into(),
                        at: crate::span::Handle(1).into(),
                    }],
                    ..BuiltModule::default()
                },
                _ => return Err(format!("no module {name}")),
            };
            Ok(PluginModule {
                built: Some(built),
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn tactics(&self, name: &str) -> Vec<NamedTactic> {
            match name {
                "Bt.Gives" => vec![NamedTactic {
                    name: "the".into(),
                    code: Arc::new(The),
                }],
                _ => Vec::new(),
            }
        }
        fn build(
            &self,
            _: &Bracket<'_>,
            _: &mut Scope<'_, '_, '_>,
        ) -> Result<crate::build::Node, crate::plugin::Refusal> {
            unreachable!("it exports no syntax")
        }
        fn format(
            &self,
            _: &Bracket<'_>,
            _: &mut crate::fmt::FmtScope<'_>,
        ) -> Result<String, crate::plugin::Refusal> {
            unreachable!("it exports no syntax")
        }
        fn fill<'t>(
            &self,
            name: &str,
            mut m: Filling<'_, 't>,
            mut names: crate::names::NameTable<'_, 't>,
        ) -> Result<(), crate::plugin::Refusal> {
            use crate::span::Span;
            if name != "Bt.Takes" {
                return Ok(());
            }
            let the = (m.named("Bt.Gives", &crate::tests::nm("the")).first())
                .expect("the tactic's row")
                .global;
            let scope = crate::session::entry::GuestScope::default();
            let (name_at, one, zero) = (Span::new(0, 1), Span::new(2, 8), Span::new(9, 15));
            let mut g = m.builder().group(&[], &[]);
            let x = names.name(&crate::tests::nm("x"), name_at)?;
            let ty = m.term(&mut names, &mut g, one, &scope)?;
            let args = vec![
                m.term(&mut names, &mut g, one, &scope)?,
                m.term(&mut names, &mut g, zero, &scope)?,
            ];
            let call = g.tactic(the, 0, name_at, args, Span::new(2, 15));
            g.clause(crate::build::Lhs::Alias, call, Vec::new(), names.span(x));
            m.submit(&names, &g.function(x, ty).expect("closes"));
            Ok(())
        }
    }

    /// A module that its plug-in builds and gives a tactic, and a built module that calls the tactic, are written to the cache and loaded
    /// from it. Where the caller alone is made anew, it takes the tactic from the loaded module.
    #[test]
    fn built_modules_that_give_and_call_a_tactic_are_cached() {
        let dir = std::env::temp_dir().join(format!("antt-built-tactics-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        // whether all is accepted; the modules that were written to the cache; those that were loaded from it
        let run = || {
            let cache = dir.clone();
            antt_terms::with_large_stack(move |stack| {
                let plugins = Plugins::new(vec![std::sync::Arc::new(Bt)]).expect("one plug-in");
                let mut resolve = WithPlugins::new(behind(Map::default()), plugins)
                    .expect("each root is a library");
                let opts = CheckOptions {
                    cache: Some(crate::session::Cache {
                        dir: cache,
                        threads: 0,
                    }),
                    ..CheckOptions::on(stack)
                };
                let c = check_modules(&["Bt.Takes".to_string()], &mut resolve, opts)
                    .expect("the session opens");
                let such = |is: fn(&ModuleOrigin) -> bool| -> Vec<String> {
                    let mut names: Vec<String> = (c.modules.iter())
                        .filter(|m| is(&m.origin))
                        .map(|m| m.name.clone())
                        .collect();
                    names.sort();
                    names
                };
                (
                    c.modules.iter().all(|m| m.accepted()),
                    such(|origin| matches!(origin, ModuleOrigin::SourceCached)),
                    such(|origin| matches!(origin, ModuleOrigin::Artifact { .. })),
                )
            })
        };
        let names =
            |names: &[&str]| -> Vec<String> { names.iter().map(|n| n.to_string()).collect() };
        let both = names(&["Bt.Gives", "Bt.Takes"]);
        assert_eq!(run(), (true, both.clone(), Vec::new()));
        assert_eq!(run(), (true, Vec::new(), both));
        // all that the cache has of the caller goes
        let mut gone = 0;
        for entry in std::fs::read_dir(&dir)
            .expect("the cache's directory")
            .flatten()
        {
            if entry.file_name().to_string_lossy().starts_with("Bt.Takes") {
                std::fs::remove_file(entry.path()).expect("removed");
                gone += 1;
            }
        }
        assert!(gone > 0, "PREMISE: the cache held a file of the caller");
        assert_eq!(run(), (true, names(&["Bt.Takes"]), names(&["Bt.Gives"])));
        let _ = std::fs::remove_dir_all(&dir);
    }

    static FLIPPED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

    fn flipped() -> bool {
        FLIPPED.load(std::sync::atomic::Ordering::SeqCst)
    }

    /// `sw e`: `e`, checked against the goal; once flipped, a refusal.
    struct Sw;

    impl Tactic for Sw {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            if flipped() {
                return Err(No::in_words(tc.at, "flipped"));
            }
            Ok(Made::of(tc.rest(given.rests[0], None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "`e`, or a refusal once flipped"
        }
    }

    /// A plug-in whose tactic's answers rest on a setting, which it states in the module's identity, as [`Plugin::tactics`] asks.
    struct Flip;

    impl Plugin for Flip {
        fn root(&self) -> &str {
            "Flip"
        }
        fn describe(&self) -> String {
            "a plug-in whose tactic flips".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(["Flip.T"], name))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            if name != "Flip.T" {
                return Err(format!("no module {name}"));
            }
            Ok(PluginModule {
                built: None,
                syntax: Vec::new(),
                identity: format!("flipped={}", flipped()),
                keeps_its_imports: false,
            })
        }
        fn tactics(&self, name: &str) -> Vec<NamedTactic> {
            match name {
                "Flip.T" => vec![NamedTactic {
                    name: "sw".into(),
                    code: Arc::new(Sw),
                }],
                _ => Vec::new(),
            }
        }
        fn build(
            &self,
            _: &Bracket<'_>,
            _: &mut Scope<'_, '_, '_>,
        ) -> Result<crate::build::Node, crate::plugin::Refusal> {
            unreachable!("it exports no syntax")
        }
        fn format(
            &self,
            _: &Bracket<'_>,
            _: &mut crate::fmt::FmtScope<'_>,
        ) -> Result<String, crate::plugin::Refusal> {
            unreachable!("it exports no syntax")
        }
    }

    /// A declaration that calls a plug-in's tactic is taken from the cache, here with its whole module, for as long as the identity of the
    /// tactic's module stays the same, and elaborated anew once it changes.
    #[test]
    fn a_cached_verdict_does_not_outlive_the_modules_identity() {
        let dir = std::env::temp_dir().join(format!("antt-plugin-flip-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let run = || {
            let cache = dir.clone();
            antt_terms::with_large_stack(move |stack| {
                let plugins = Plugins::new(vec![std::sync::Arc::new(Flip)]).expect("one plug-in");
                let text = format!("from Flip.T use sw\n{PRE}x : ℕ\nx = sw zero\n");
                let lib: Map<String, String> = [("L".to_string(), text)].into_iter().collect();
                let mut resolve =
                    WithPlugins::new(behind(lib), plugins).expect("each root is a library");
                let opts = CheckOptions {
                    cache: Some(crate::session::Cache {
                        dir: cache,
                        threads: 0,
                    }),
                    ..CheckOptions::on(stack)
                };
                let c = check_with("use L\n", "M", &mut resolve, opts);
                let l = (c.modules.iter().find(|m| m.name == "L")).expect("L is checked");
                // (a module that is loaded whole reports no declaration: all of it is taken from the cache)
                match l.decls.iter().find(|d| d.name == "x") {
                    Some(x) => (x.status, x.reused),
                    None if matches!(l.origin, ModuleOrigin::Artifact { .. }) => {
                        (crate::session::Status::Admitted, true)
                    }
                    None => panic!("x is not reported"),
                }
            })
        };
        use crate::session::Status;
        assert_eq!(run(), (Status::Admitted, false));
        // (the control: it is taken from the cache)
        assert_eq!(run(), (Status::Admitted, true));
        FLIPPED.store(true, std::sync::atomic::Ordering::SeqCst);
        let after = run();
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(after, (Status::Rejected, false));
    }

    /// `first L`: the first definition in the set `Far.S.set`, or else in `L`.
    struct First;

    impl Tactic for First {
        fn runs(&self) -> Option<Runs> {
            INFERS
        }
        fn its_own_set(&self) -> Option<&'static str> {
            Some("Far.S.set")
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let entries = given.own.iter().chain(given.list.iter().flatten());
            let mut names = entries.flat_map(|e| match &e.is {
                v::Is::Name(names) => &names[..],
                _ => &[],
            });
            let (first, _) = (names.find_map(|it| tc.definition(it))).ok_or_else(|| nothing(tc))?;
            Ok(Made::of(tc.def(first, &[])))
        }
        fn shapes(&self) -> &'static [Shape] {
            Pick.shapes()
        }
        fn summary(&self) -> &'static str {
            "the first definition"
        }
    }

    /// The plug-in of the root `Fi`, whose module `Fi.T` has the tactic [`First`]. It fills `Fi.M` with `T = first V`, read with these leaves.
    struct Fi(Vec<crate::session::entry::GuestUse>);

    impl Plugin for Fi {
        fn root(&self) -> &str {
            "Fi"
        }
        fn describe(&self) -> String {
            "a plug-in whose tactic names a set".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(["Fi.M", "Fi.T"], name))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            let stretch = |it| crate::plugin::Stretch::at_the_margin(it, crate::span::Handle(0));
            let built = match name {
                "Fi.T" => BuiltModule::default(),
                "Fi.M" => BuiltModule {
                    stretches: vec![stretch("Type 0"), stretch("first V")],
                    reads: self.0.clone(),
                    ..BuiltModule::default()
                },
                _ => return Err(format!("no module {name}")),
            };
            let identity = format!("{:?}", built.reads);
            Ok(PluginModule::new(Some(built), Vec::new(), identity))
        }
        fn tactics(&self, name: &str) -> Vec<NamedTactic> {
            let (code, has) = (Arc::new(First), name == "Fi.T");
            let name = "first".into();
            Vec::from_iter(has.then_some(NamedTactic { name, code }))
        }
        fn fill<'t>(
            &self,
            name: &str,
            mut m: Filling<'_, 't>,
            mut names: crate::names::NameTable<'_, 't>,
        ) -> Result<(), crate::plugin::Refusal> {
            if name == "Fi.M" {
                let scope = crate::session::entry::GuestScope {
                    uses: self.0.clone(),
                    ..Default::default()
                };
                let (mut g, at) = (m.builder().group(&[], &[]), m.stretch(1));
                let ty = m.term(&mut names, &mut g, m.stretch(0), &scope)?;
                let body = m.term(&mut names, &mut g, at, &scope)?;
                g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
                let place = names.place(crate::span::Handle(1));
                let t = names.given(&crate::tests::nm("T"), "Fi", place)?;
                m.submit(&names, &g.function(t, ty).expect("closes"));
            }
            Ok(())
        }
        fn build(
            &self,
            _: &Bracket<'_>,
            _: &mut Scope<'_, '_, '_>,
        ) -> Result<crate::build::Node, crate::plugin::Refusal> {
            unreachable!("it exports no syntax")
        }
        fn format(
            &self,
            _: &Bracket<'_>,
            _: &mut crate::fmt::FmtScope<'_>,
        ) -> Result<String, crate::plugin::Refusal> {
            unreachable!("it exports no syntax")
        }
    }

    /// A call does not go on without the set that its tactic names: its module is stopped, unless the call stands in a probe.
    #[test]
    fn a_call_without_its_tactics_own_set_stops_the_module() {
        use crate::project::{Library, Mount, Project, Source};
        use crate::session::entry::GuestUse;
        let dir = std::env::temp_dir().join(format!("antt-own-set-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        // (whether `top` is accepted, and the words of its stop. `Oth` has the files of `Far`, and is mounted there if `top` declares it)
        let leaves = std::cell::Cell::new(&[][..]);
        let check = |root: &str, set: Option<&[u8]>, (call, deps): (&str, &[usize])| {
            let top = format!(
                "from Fi.T use first\n\nabbrev V : Type 0\nV = ⊥\n\nabbrev T : Type 0\nT = {call}\n\nsame : T → ⊥\nsame t = t\n"
            );
            for (file, text) in [
                ("top/Lib.antt", Some(top.as_bytes())),
                ("Far/Lib.antt", Some(root.as_bytes())),
                ("Far/S.antt", set),
            ] {
                let file = dir.join(file);
                std::fs::create_dir_all(file.parent().expect("a folder")).expect("made");
                match text {
                    Some(text) => std::fs::write(file, text).expect("written"),
                    None => _ = std::fs::remove_file(file),
                }
            }
            let library = |name: &str, deps: &[usize]| Library {
                name: name.into(),
                source: match name {
                    "Fi" => Source::Plugin,
                    _ => Source::Folder {
                        src: dir.join(name.replace("Oth", "Far")),
                    },
                },
                deps: deps.to_vec(),
            };
            let project = Project {
                file: dir.join(crate::project::PROJECT_FILE),
                libraries: vec![
                    library("top", deps),
                    library("Far", &[]),
                    library("Fi", &[1]),
                    library("Oth", &[]),
                ],
                native_extensions: Vec::new(),
                axioms: Vec::new(),
                mounts: Vec::from_iter(deps.contains(&3).then(|| Mount {
                    by: 0,
                    library: 3,
                    at: "Far".into(),
                })),
                unread: Vec::new(),
            };
            let (dir, trees): (_, &[&str]) = (dir.join("cache"), leaves.get());
            antt_terms::with_large_stack(move |stack| {
                let at = |it: &str| crate::span::Span::new(0, it.len());
                let leaves = (trees.iter())
                    .flat_map(|it| crate::plugin::use_tree_at(it, at(it), stack).expect("a tree"))
                    .map(|it| GuestUse::new(it.path, it.rooted, it.brings));
                let fi = Fi(leaves.collect());
                let plugins = Plugins::new(vec![Arc::new(fi)]).expect("one plug-in");
                let inner = Box::new(crate::session::ProjectModules::new(project, 0));
                let mut resolve = WithPlugins::new(inner, plugins).expect("its root is a library");
                let opts = CheckOptions {
                    cache: Some(crate::session::Cache { dir, threads: 0 }),
                    ..CheckOptions::on(stack)
                };
                let c = check_modules(&["top".into()], &mut resolve, opts).expect("it opens");
                let top = c.module("top").expect("reported");
                let stop = top.stopped.as_ref().map(|e| e.words().into_owned());
                (top.accepted(), stop.unwrap_or_default())
            })
        };
        let (child, both) = ("pub mod S\n", ("first V", &[1, 2][..]));
        let set = |line: &str| format!("abbrev pub U : Type 0\nU = Unit\n\n{line} = (U)\n");
        let sound = set("pub ruleset set");
        let latin_1 = [sound.as_bytes(), b"-- caf\xe9\n"].concat();
        let (renamed, private) = (set("pub ruleset other"), set("ruleset set"));
        let on_a_cycle = "pub use Far.S\npub mod S\n";
        for (root, set, with) in [
            (child, Some(&latin_1[..]), "UTF-8"),
            (child, None, "module `Far.S`: "),
            ("mod S\n", Some(sound.as_bytes()), "is private to `Far`"),
            ("", Some(sound.as_bytes()), "module `Far.S`: "),
            (child, Some(renamed.as_bytes()), "needs the set `Far.S.set`"),
            (child, Some(private.as_bytes()), "needs the set `Far.S.set`"),
            (on_a_cycle, Some(b"use Far\n"), "module `Far"),
        ] {
            let (accepted, stop) = check(root, set, both);
            assert!(!accepted && stop.contains(with), "{root}, {set:?}: {stop}");
            // (nothing is kept of it: with the set, `T` is another type)
            let mended = check(child, Some(sound.as_bytes()), both);
            assert_eq!(mended, (false, String::new()), "{root}, {set:?}");
        }
        for deps in [&[2][..], &[2, 3]] {
            let (accepted, stop) = check(child, Some(sound.as_bytes()), ("first V", deps));
            assert!(!accepted && stop.contains("module `Far.S`: "), "{stop}");
        }
        // (a host's term that finds the set from a leaf does not go on without it)
        let v = "abbrev pub V : Type 0\nV = ⊥\n";
        let block = format!(
            "{v}\npub mod S where\n  abbrev pub U : Type 0\n  U = Unit\n  pub ruleset set = (U)\n"
        );
        leaves.set(&["Fi.T.{first}", "Far.{V}"]);
        for root in [&block[..], v] {
            assert!(!check(root, None, ("Fi.M.T", &[1, 2])).0, "{root}");
        }
        let (_, in_a_probe) = check(child, None, ("{! first V !}", &[1, 2]));
        assert_eq!(in_a_probe, "");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// What a plug-in may not give: a name that its module has already, shapes that are ill made, a name twice, a name with an
    /// argument place.
    #[test]
    fn a_plugins_mistakes_are_told_as_its_own() {
        for (module, with) in [
            (
                "Clash",
                "the module has a name `the` already, and its plug-in gives it a tactic of that name: one name stands for one thing in a module (a bug in the plug-in: a plug-in with tactics)",
            ),
            (
                "IllShaped",
                "its plug-in declares the tactic `ill`: it needs a shape without a word (a bug in the plug-in: a plug-in with tactics)",
            ),
            (
                "Twice",
                "its plug-in declares the tactic `the`: the name is given twice",
            ),
            (
                "IllNamed",
                "its plug-in declares the tactic `a◌b`: that is no name that antt's text could declare, or it has an argument place `◌`",
            ),
        ] {
            let why = said(&[], &format!("from Host.{module} use helper\n"), "");
            assert!(why.contains(with), "{module}: {why}");
        }
        // (the first as data, where it stops the plug-in's module)
        let stopped = antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
            let mut resolve =
                WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
            let entry = format!("from Host.Clash use helper\n{PRE}");
            let checked = check_with(&entry, "M", &mut resolve, CheckOptions::on(stack));
            let clash = checked.modules.iter().find(|m| m.name == "Host.Clash");
            clash
                .and_then(|m| m.stopped.clone())
                .expect("it is stopped")
        });
        assert_eq!(
            crate::tests::matter_session::matter_of(&stopped),
            r#"{"code":"plug-in-gives-a-tactic-of-a-taken-name","name":{"module":"Host.Clash","spelled":"the","whole":"Host.Clash.the"},"plugin":{"spelled":"a plug-in with tactics"}}"#
        );
    }
}
