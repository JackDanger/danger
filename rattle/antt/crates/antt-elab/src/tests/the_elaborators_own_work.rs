// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a blank costs where its type or its value is large as a tree, and what is told of a blank that is left open.

use super::growth::grows_less_than;
use crate::elab::error::ElabError;
use crate::session::{CheckOptions, Checked, Status, check_file_with};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tr : Type 0 where
  leaf : ℕ → Tr
  node : Tr → Tr → Tr

data P : Tr → Type 0 where
  mkP : (s : Tr) → P s

data Pin : (Tr → Tr → Tr) → Type 0 where
  pin : (f : Tr → Tr → Tr) → Pin f

take : (A : Type 0) → A → ℕ
take A a = zero

both : ℕ → ℕ → ℕ
both a b = a

keep : {A B : Type 0} → A → B → B
keep a b = b

idf : {B : Type 0} → B → B
idf b = b

record One : Type 0 where

-- (by cases, so that under a variable in the place of `n` the field's type is stuck, and the formers do not say the universe of `b.T`)
abbrev Sel : ℕ → Type 1
Sel zero = Type 0
Sel (suc n) = Type 0

record Box (n : ℕ) : Type 1 where
  T : Sel n

-- takes 2 ^ n steps
abbrev g : ℕ → ℕ → ℕ
g zero b = b
g (suc a) b = g a (suc (g a b))

abbrev F : ℕ → Type 0
F zero = One
F (suc n) = One

data Eqv : ℕ → ℕ → Type 0 where
  rf : (n : ℕ) → Eqv n n

data Is : ℕ → Type 0 where
  is : (n : ℕ) → Is n

data VV : ℕ → Type 0 where
  mk : (n : ℕ) → VV n

wait : {a b : ℕ} → Eqv (g a zero) (suc b) → Is a → ℕ
wait e i = zero

abbrev Tel : ℕ → (Tr → Tr → Tr) → Tr → Type 0
Tel zero f s = ℕ
Tel (suc n) f s = P s → Tel n f (f s s)

via : {f : Tr → Tr → Tr} → (s : Tr) → (n : ℕ) → Tel n f s → Pin f → ℕ
via s n h p = zero

";

fn with<R: Send + 'static>(
    src: &str,
    steps: Option<u64>,
    f: impl FnOnce(&Checked) -> R + Send + 'static,
) -> R {
    let src = format!("{PRELUDE}{src}");
    antt_terms::with_large_stack(move |stack| {
        let on = CheckOptions::on(stack);
        let options = CheckOptions {
            limits: steps.map_or(on.limits, |n| on.limits.with_max_steps(n)),
            ..on
        };
        f(&check_file_with(&src, options))
    })
}

/// `t s = via s depth (λ h₁ … h_depth. body) (pin node)`: the state of each hypothesis stands on `{f}`, which is solved after `body` is read.
fn through_a_later_solution(depth: usize, body: &str) -> String {
    let number = (0..depth).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let hypotheses: Vec<String> = (1..=depth).map(|i| format!("h{i}")).collect();
    format!(
        "t : (s : Tr) → ℕ\nt s = via s {number} (λ {}. {body}) (pin node)\n",
        hypotheses.join(" ")
    )
}

fn refusal(c: &Checked) -> ElabError {
    let t = c.decls.iter().find(|d| d.name == "t").expect("t");
    assert_eq!(t.status, Status::Rejected);
    assert!(t.errors[0].at_a_limit(), "{}", t.errors[0].words());
    t.errors[0].clone()
}

/// The state of each hypothesis holds the one before it twice, through a blank that is solved late: few nodes, and a tree of 2ⁿ. Neither to tell of a blank beneath them nor to solve one by
/// the last of them writes that tree out.
#[test]
fn a_blank_beneath_a_chain_that_runs_through_a_later_solution_costs_the_chain() {
    for (body, want) in [
        ("take ℕ _", Status::Unsolved),
        ("both (take ℕ _) (take ℕ _)", Status::Unsolved),
        ("take ℕ ?", Status::HasHoles),
        ("keep LAST zero", Status::Admitted),
        ("take ℕ zero", Status::Admitted),
    ] {
        grows_less_than(16, [10, 40], want, |n| {
            format!(
                "{PRELUDE}{}",
                through_a_later_solution(n, &body.replace("LAST", &format!("h{n}")))
            )
        });
    }
}

/// Nothing else decides the blank, so the cases of `dear` are run, and the first would take 2 ^ 30 steps, far past their share. The blank is told as unsolved.
#[test]
fn a_stop_in_a_case_that_is_run_for_a_blank_leaves_it_unsolved() {
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
        data Tag (n : N) : Type 0 where\n  tag : Tag n\n\
        abbrev double : N → N\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\
        abbrev two-to : N → N\ntwo-to zero = 1\ntwo-to (suc n) = double (two-to n)\n\
        abbrev last : N → N → N\nlast zero m = m\nlast (suc n) m = last n n\n\
        abbrev dear : N → N\ndear zero = last (two-to 30) zero\ndear (suc n) = n\n\
        abbrev it : (n : N) → Tag (dear n) → N\nit n t = n\n\
        t : (x : N) → Tag (dear x) → N\nt x h = it _ h\n";
    with(text, None, |c| {
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Unsolved, "{:?}", t.errors);
    });
}

/// Of a note on what would fit a blank, the words that name the term and the blank.
fn what_fits(words: &str) -> &str {
    let first = words.split(". ").next().unwrap_or("");
    first.split(": write it").next().unwrap_or("")
}

/// A trial run guesses what is open, for a note alone. `fits`: each blank is told its term, by the names of the text, and stays unsolved. `wrong`: the
/// guess is refuted later, so nothing is told. `half`: a blank is left that no call shows, so nothing is told either. `case`: the text may not write `y` inside the case.
/// `sig`: blanks of a signature. `bad`: with them guessed the body is refused, so nothing is told. `form`: the guess is the constant of an `unfold … in`, which has no text.
#[test]
fn a_note_says_what_would_fit_a_blank() {
    let text = "data B : Type 0 where\n  yes no : B\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        left : (a b : B) → Tag (and a b) → B\nleft a b t = a\n\
        two-ways : (a b : B) → Tag (and a b) → Tag (and b a) → B\ntwo-ways a b t u = a\n\
        more : (a b c : B) → Tag (and a b) → B\nmore a b c t = a\n\
        fits : (f : B → B) (x y : B) → Tag (and (f x) y) → B\nfits g u v t = left _ _ t\n\
        wrong : (x y : B) → Tag (and x y) → Tag (and (and x y) yes) → B\nwrong x y t u = two-ways _ _ t u\n\
        half : (x y : B) → Tag (and x y) → B\nhalf x y t = more _ _ _ t\n\
        case : (x y : B) → Tag (and x y) → B\ncase x y t = elim y [ yes ↦ left _ _ t | no ↦ no ]\n\
        sig : (x y : B) (t : Tag (and x y)) → Tag (left _ _ t) → B\nsig x y t p = x\n\
        bad : (x y : B) (t : Tag (and x y)) → Tag (left _ _ t) → B\nbad x y t p = p\n\
        form : (l : B) × Path B l l\nform = (unfold left in left yes yes tag, λ i. _)\n";
    with(text, None, |c| {
        let told = |name: &str| -> Vec<String> {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            let first = |words: &String| what_fits(words).to_string();
            d.notes.iter().map(|(_, words)| first(words)).collect()
        };
        assert_eq!(told("fits"), ["`(g u)` fits `_`", "`v` fits `_`"]);
        // (the first sentence is the note's first line)
        let fits = c.decls.iter().find(|d| d.name == "fits").expect("declared");
        let first = fits.notes[0].1.split(". ").next();
        assert!(first.is_some_and(|first| first.contains("`search L`")));
        assert!(told("wrong").is_empty() && told("half").is_empty());
        assert_eq!(told("sig"), ["`x` fits `_`", "`y` fits `_`"]);
        assert!(told("bad").is_empty());
        assert!(!told("form").iter().any(|it| it.contains(" fits ")));
        assert_eq!(told("case"), ["`x` fits `_`"]);
    });
}

/// A tactic's call that is refused for a blank in what it rewrites is told what fits, and stays refused. `wrong`: with the guess the call finds nothing to rewrite, so nothing is told.
#[test]
fn a_note_says_what_would_fit_a_blank_that_a_call_needs() {
    let text = "data B : Type 0 where\n  yes no : B\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        left : (a b : B) → Tag (and a b) → Tag a\nleft a b t = tag\n\
        by-rw : (x y z : B) → Path B x z → Tag (and x y) → Tag z\nby-rw x y z e t = rw e at (left _ _ t)\n\
        by-simp : (x y z : B) → Path B x z → Tag (and x y) → Tag z\nby-simp x y z e t = simp e at (left _ _ t)\n\
        wrong : (x y z : B) → Path B y z → Tag (and x y) → Tag z\nwrong x y z e t = rw e at (left _ _ t)\n";
    with(text, None, |c| {
        let told = |name: &str| -> Vec<&str> {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Rejected, "{name}");
            d.notes.iter().map(|(_, words)| what_fits(words)).collect()
        };
        assert_eq!(told("by-rw"), ["`x` fits `_`", "`y` fits `_`"]);
        assert_eq!(told("by-simp"), told("by-rw"));
        assert!(told("wrong").is_empty());
    });
    // (what the guess lets the run come to is dear, in place or in a call: the refusal stays, and names no limit)
    let dear = "data N : Type 0 where\n  z : N\n  s : N → N\n\
        abbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\
        abbrev ex : N → N\nex z = s z\nex (s n) = dbl (ex n)\n\
        abbrev ev : N → B\nev z = yes\nev (s z) = no\nev (s (s n)) = ev n\n\
        in-place : (x y w : B) → Path B x w → Tag (and x y) → Path B (ev (ex 30)) yes\n\
        in-place x y w e t = let h : Tag w = rw e at (left _ _ t) in λ i. yes\n\
        in-a-call : (x y w : B) → Path B x w → Tag (and x y) → Path B (ev (ex 30)) yes\n\
        in-a-call x y w e t = let h : Tag w = rw e at (left _ _ t) in cc\n\
        bounded : (x y w : B) → Path B x w → Tag (and x y) → Path B (ev (ex 18)) yes\n\
        bounded x y w e t = let h : Tag w = rw e at (left _ _ t) in λ i. yes\n";
    with(&format!("{text}{dear}"), Some(300_000), |c| {
        for d in c.decls.iter().filter(|d| d.name.starts_with("in-")) {
            assert!(!d.errors[0].at_a_limit(), "{}: {:?}", d.name, d.errors);
        }
    });
    // (the run's bound holds after the call, so it does not finish this one)
    let only = dear.replace("ex 30", "ex 1");
    with(&format!("{text}{only}"), None, |c| {
        let told = |name: &str| (c.decls.iter()).any(|d| d.name == name && !d.notes.is_empty());
        assert!(told("in-place") && !told("bounded"));
    });
}

/// A clause that covers several cases is read once for each, and what is told of a blank serves them all: the clause's own name for the case's value, where it has the blank's type. `same`: one
/// term in each case. `forced`: one case needs no guess. `unnamed`, `hidden` and `matched`: the text has no name that it may write for the value. `first`: the call is refused, and the blank is told all the same.
#[test]
fn a_note_on_a_blank_serves_every_case_that_its_clause_covers() {
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
        data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\
        data Tag (n : N) : Type 0 where\ndata Shows (l : L N) : Type 0 where\n\
        abbrev len : {A : Type 0} → L A → N\nlen nil = zero\nlen (cons x xs) = suc (len xs)\n\
        one : (a : L N) → Tag (len a) → N\none a t = zero\n\
        lists : (a : L (L N)) → Tag (len a) → N\nlists a t = zero\n\
        name : (c : L N) → Tag (len c) → N\nname (cons a (cons b c)) t = zero\nname c t = one _ t\n\
        inside : (c : L N) → Tag (len (cons zero c)) → N\ninside nil t = zero\ninside c t = one _ t\n\
        typed : L N → Tag (len {A = L N} nil) → N\ntyped (cons a c) t = zero\ntyped c t = lists _ t\n\
        same : L N → Tag (len {A = N} nil) → N\nsame (cons a (cons b c)) t = zero\nsame c t = one _ t\n\
        abbrev G : N → L N → Type 0\nG zero l = Shows l\nG (suc n) l = Tag (len l)\n\
        abbrev pick : N → L N → L N\npick zero l = l\npick (suc n) l = nil\n\
        at : (n : N) (l : L N) → G n l → N\nat n l g = n\n\
        forced : (n : N) (l : L N) → G n (pick n l) → N\nforced (suc (suc k)) l g = zero\nforced n l g = at n _ g\n\
        unnamed : (c : L N) → Tag (len c) → N\nunnamed (cons a (cons b c)) t = zero\nunnamed _ t = one _ t\n\
        hidden : (c : L N) → Tag (len c) → N\nhidden (cons a (cons b c)) t = zero\nhidden c t = let c : N = zero in one _ t\n\
        matched : (c : L N) → Tag (len c) → N\nmatched (cons a (cons b c)) t = zero\nmatched c t = elim c [ cons a (cons b d) ↦ zero | _ ↦ one _ t ]\n\
        first : (c : L N) → Tag (len c) → N\nfirst nil t = zero\nfirst c t = let k = one _ t in search\n";
    with(text, None, |c| {
        for (name, told) in [
            ("name", Some("`c` fits `_`")),
            ("inside", Some("`(cons 0 c)` fits `_`")),
            ("typed", Some("`nil` fits `_`")),
            ("same", Some("`nil` fits `_`")),
            ("forced", Some("`(pick n l)` fits `_`")),
            ("unnamed", None),
            ("hidden", None),
            ("matched", None),
        ] {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            assert_eq!(d.notes.first().map(|n| what_fits(&n.1)), told, "{name}");
            let note = d.obligations[0].note.as_deref().unwrap_or_default();
            assert!(note.contains("checked in each case"), "{name}: {note}");
        }
        let first = c.decls.last().expect("declared");
        assert_eq!(first.errors[0].kind.name(), "RewriteUndetermined");
        assert_eq!(
            first.notes.first().map(|n| what_fits(&n.1)),
            Some("`c` fits `_`")
        );
    });
}

/// A blank is told also where no comparison waits for it: a record of which one field is decided, and an argument that a family does not read. `alias`: by the name that a pattern gives to an
/// implicit argument. `eta`: a record whose decided field is a function is told whole.
#[test]
fn a_note_says_what_would_fit_a_blank_that_nothing_waits_for() {
    let text = "record Two : Type 0 where\n  one : ℕ\n  two : ℕ\n\
        abbrev By : Two → Type 0\nBy p = Is p.one\n\
        by : (p : Two) → By p → ℕ\nby p h = zero\n\
        field : (p : Two) → By p → ℕ\nfield p h = by _ h\n\
        abbrev Fam : ℕ → ℕ → Type 0\nFam unread c = F c\n\
        axiom made : (unread c : ℕ) → Fam unread c\n\
        unread : (x c : ℕ) → Fam x c\nunread x c = made _ c\n\
        alias : {s : ℕ} (c : ℕ) → Is s → Fam s c\nalias c (is s) = made _ c\n\
        record Fn : Type 0 where\n  at : ℕ → ℕ\n  more : ℕ\n\
        abbrev At : Fn → Type 0\nAt r = (n : ℕ) → Is (r.at n)\n\
        on : (r : Fn) → At r → ℕ\non r h = zero\n\
        eta : (g : ℕ → Fn) → At (g zero) → ℕ\neta g h = on _ h\n";
    with(text, None, |c| {
        let told = ["field", "unread", "alias", "eta"].map(|name| {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            d.notes.first().map(|n| what_fits(&n.1).to_string())
        });
        assert_eq!(
            told.map(Option::unwrap_or_default),
            [
                "`p` fits `_`",
                "`x` fits `_`",
                "`s` fits `_`",
                "`(g 0)` fits `_`"
            ]
        );
    });
}

/// A blank under a dimension is told the term that all the faces show, and nothing where they differ.
#[test]
fn a_note_says_what_would_fit_a_blank_that_waits_on_faces() {
    let text = "same : (a b : ℕ) → (i : 𝕀) → (ℕ × ℕ) [ i = 0 ↦ (a, b) | i = 1 ↦ (a, b) ]\nsame a b = λ i. (_, b)\n\
        differ : (a b : ℕ) → (i : 𝕀) → (ℕ × ℕ) [ i = 0 ↦ (a, b) | i = 1 ↦ (b, b) ]\ndiffer a b = λ i. (_, b)\n";
    with(text, None, |c| {
        let told = ["same", "differ"].map(|name| {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            d.notes.first().map(|n| what_fits(&n.1).to_string())
        });
        assert_eq!(told, [Some("`a` fits `_`".to_string()), None]);
    });
}

/// A blank in a `where`-bound function is refused, with what was tried for it and what would fit.
#[test]
fn a_blank_in_a_where_function_is_told_what_was_tried_and_what_fits() {
    let text = "abbrev pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\
        at : (n : ℕ) → Is (pred n) → ℕ\nat n p = n\n\
        t : (f : ℕ → ℕ) → ((n : ℕ) → Is (pred (f n))) → ℕ\nt f h = go zero\n  where\n    go : ℕ → ℕ\n    go m = at _ (h (suc m))\n";
    with(text, None, |c| {
        let t = c.decls.iter().find(|d| d.name == "t").expect("declared");
        let said = t.errors[0].words();
        assert!(said.contains("tried: `pred (?"), "{said}");
        assert_eq!(what_fits(&t.notes[0].1), "`(f (suc m))` fits `_`");
    });
}

/// What is told of a blank leaves out an implicit argument that a written variable tells: in the note, in the blank's type and on a `tried:` line.
#[test]
fn what_is_told_of_a_blank_is_printed_as_one_writes_it() {
    let text = "data B : Type 0 where\n  yes no : B\n\
        data Tag (b : B) : Type 0 where\ndata Of (b : B) : Type 0 where\n\
        infixl 6 ◌⊕◌\n◌⊕◌ : {A : Type 0} → A → A → B\na ⊕ b = yes\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        left : (a b : B) → Tag (and a b) → B\nleft a b t = a\n\
        fits : (x y : B) → Tag (and (x ⊕ y) y) → B\nfits x y t = left _ _ t\n\
        wants : (b : B) → Of b → B\nwants b u = b\n\
        typed : (x y : B) → B\ntyped x y = wants (x ⊕ y) _\n";
    with(text, None, |c| {
        let said = |name: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let blocks = crate::report::obligations_text(name, &d.obligations, |_| String::new());
            let notes = d.notes.iter().map(|(_, words)| words.clone());
            notes.chain(blocks).collect::<Vec<_>>().join("\n")
        };
        let fits = said("fits");
        assert!(fits.contains("`(x ⊕ y)` fits `_`"), "{fits}");
        assert!(fits.contains("≟ `and (x ⊕ y) y`"), "{fits}");
        let typed = said("typed");
        assert!(typed.contains("a term of type `Of (x ⊕ y)`"), "{typed}");
    });
}

/// A blank under a λ that is applied to terms which are no variables, also beside a variable that stands twice and that a hypothesis names: the other side is told. In `later` only a guess frees the other side of the variable that stands twice. In `wrong` the two ends want two terms; in `part` the other side has its type only at `suc n`.
#[test]
fn a_note_says_what_would_fit_a_blank_that_is_applied_to_a_term() {
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
        data Two (a b : N) : Type 0 where\n\
        axiom carry : (F : N → Type 0) (x y : N) → F x → F y\n\
        fits : (k n m : N) → Two (suc k) (suc n) → Two (suc k) (suc m)\nfits k n m = carry (λ x. Two _ x) (suc n) (suc m)\n\
        axiom at_two : (F : N → N → Type 0) (x y : N) → F x y → N\n\
        twice : (k n m : N) → Two n m → Two k n → N\ntwice k n m e u = at_two (λ x y. Two _ x) n (suc m) u\n\
        abbrev plus : N → N → N\nplus zero b = b\nplus (suc a) b = suc (plus a b)\n\
        axiom sum : (a b : N) → Two (plus a b) zero → N\naxiom at_one : (F : N → Type 0) (x : N) → F x → N\n\
        later : (k l n : N) → ((a : N) → Two (suc a) n) → Two (plus k l) zero → N\n\
        later k l n u v = let a : N = _ in plus (at_one (λ x. Two _ x) n (u a)) (sum a _ v)\n\
        abbrev T : N → Type 0\nT zero = N\nT (suc n) = N × N\n\
        axiom at : (F : (x : N) → T x → Type 0) (x : N) → ((p : T x × N) → F x p.0) → N\n\
        part : (n : N) → ((p : (N × N) × N) → Two p.0.0 zero) → N\npart n w = at (λ x y. Two _ zero) (suc n) w\n\
        wrong : (k n m : N) → Two k (suc n) → Two n (suc m)\nwrong k n m = carry (λ x. Two _ x) (suc n) (suc m)\n";
    with(text, None, |c| {
        let told = |name: &str| -> Vec<String> {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            let first = |words: &String| what_fits(words).to_string();
            d.notes.iter().map(|(_, words)| first(words)).collect()
        };
        assert_eq!(told("fits"), ["`(N.suc k)` fits `_`"]);
        assert_eq!(told("twice"), ["`k` fits `_`"]);
        assert_eq!(told("later")[1], "`(N.suc k)` fits `_`");
        assert!(told("wrong").is_empty() && told("part").is_empty());
    });
}

/// A tuple pattern has made the blank a product, and its second component stays open: the whole blank is told, where it stands.
#[test]
fn a_note_says_what_would_fit_a_blank_that_a_pattern_took_apart() {
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\ndata B : Type 0 where\n  yes no : B\n\
        axiom app : {A : Type 0} → (A → N) → A → N\n\
        left_out : N\nleft_out = app (λ (x, y). suc x) (zero, yes)\n\
        written : N\nwritten = let f : _ → N = λ (x, y). suc x in f (zero, yes)\n";
    with(text, None, |c| {
        for (name, what) in [
            ("left_out", "the implicit argument {A} of `app`"),
            ("written", "`_`"),
        ] {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            let words = format!("`(N × B)` fits {what}");
            assert!(d.notes.iter().any(|(_, it)| it.starts_with(&words)));
        }
    });
}

/// A tactic is refused since its goal names a blank that is open. The trial run guesses before that, and the notes tell the blanks, not the tactic's term. In `wrong` the tactic fails under the guess.
#[test]
fn a_note_says_what_would_fit_where_a_tactic_waits_for_the_blank() {
    let text = "data B : Type 0 where\n  yes no : B\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        data Fact (b : B) : Type 0 where\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        left : (a b : B) → Tag (and a b) → Fact a → B\nleft a b t u = a\n\
        fits : (x y : B) → Tag (and x y) → Fact x → B\nfits x y t u = left _ _ t assumption\n\
        wrong : (x y : B) → Tag (and x y) → Fact y → B\nwrong x y t u = left _ _ t assumption\n";
    with(text, None, |c| {
        let told = |name: &str| -> Vec<String> {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert!(d.status.is_rejected(), "{name}: {:?}", d.status);
            let first = |words: &String| what_fits(words).to_string();
            d.notes.iter().map(|(_, words)| first(words)).collect()
        };
        assert_eq!(told("fits"), ["`x` fits `_`", "`y` fits `_`"]);
        assert!(told("wrong").is_empty());
    });
}

/// `opened` unfolds `and`, under which its blanks stand. The other blanks stand under a dimension, a face and a cofibration; `whole`'s is at a record.
/// What would fit in `form` names the constant of an `unfold … in`, which no text can write.
#[test]
fn a_note_says_what_would_fit_under_unfolding_a_dimension_or_a_face() {
    let text = "data B : Type 0 where\n  yes no : B\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        and : B → B → B\nand yes b = b\nand no b = no\n\
        left : (a b : B) → Tag (and a b) → B\nleft a b t = a\n\
        opened : (y : B) → Tag (and yes y) → B\nunfolding and\nopened y h = left _ _ h\n\
        abbrev or : B → B → B\nor yes b = yes\nor no b = b\n\
        one : (a b : B) → Tag (or a b) → B\none a b t = a\n\
        line : (y : B) → Tag (or yes y) → (i : 𝕀) → B\nline y h i = one _ _ h\n\
        face : (y : B) → Tag (or yes y) → (i : 𝕀) → [ i = 0 ] → B\nface y h i = [ i = 0 ↦ one _ _ h ]\n\
        cof : (y : B) → Tag (or yes y) → (φ : 𝔽) → B\ncof y h φ = one _ _ h\n\
        of-a-pair : (p : B × B) → Tag (or p.0 p.1) → B\nof-a-pair p t = p.0\n\
        whole : (p : B × B) → Tag (or p.0 p.1) → (i : 𝕀) → B\nwhole p h i = of-a-pair _ h\n\
        form : (n : B) → (let q : B = (unfold and in and yes n) in Tag (or q yes)) → B\nform n h = one _ _ h\n";
    with(text, None, |c| {
        let says = |name: &str, what: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            d.notes.iter().any(|(_, words)| words.contains(what))
        };
        for name in ["opened", "line", "face", "cof"] {
            assert!(says(name, "`yes` fits `_`"), "{name}");
        }
        assert!(says("whole", "`p` fits `_`"));
        assert!(!says("form", "unfold"));
    });
}

/// The other side is no call as it stands: `All (cons n v)` has computed, and its second part is the eliminator, stuck on `v`.
#[test]
fn a_note_says_what_the_other_side_is_stuck_on() {
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
        data Vec : N → Type 0 where\n  nil : Vec zero\n  cons : (n : N) → Vec n → Vec (suc n)\n\
        abbrev All : (n : N) → Vec n → Type 0\nAll n nil = N\nAll n (cons k v) = N × All k v\n\
        it : (n : N) (v : Vec n) → All n v → N\nit n v t = n\n\
        t : (n : N) (v : Vec n) → All (suc n) (cons n v) → N\nt n v h = it n _ h.1\n";
    with(text, None, |c| {
        let t = c.decls.last().expect("declared");
        assert_eq!(t.status, Status::Unsolved, "{:?}", t.errors);
        let told = (t.notes.iter()).any(|(_, words)| words.starts_with("`v` fits `_`"));
        assert!(told, "{:?}", t.notes);
    });
}

/// Two calls are the better guide, so they are taken first: `A w zero _` computes to what `w` would fit, and `G zero _` is met by `G zero nil`.
#[test]
fn a_guess_goes_by_the_calls_first() {
    let text = r#"data Vec : ℕ → Type 0 where
  nil : Vec zero
  cons : (n : ℕ) → Vec n → Vec (suc n)
data Is : ℕ → Type 0 where
  is : (b : ℕ) → Is b
abbrev R : (n : ℕ) → Vec n → ℕ
R n nil = zero
R n (cons k v) = suc zero
abbrev A : (w : Vec zero) → (n : ℕ) → Vec n → ℕ
A w n nil = R zero w
A w n (cons k u) = suc (suc zero)
abbrev G : (n : ℕ) → Vec n → ℕ
G n nil = zero
G n (cons k x) = suc zero
takes : (w : Vec zero) (v : Vec zero) → Is (A w zero v) → Is (G zero v) → ℕ
takes w v a b = zero
t : (w : Vec zero) → Is (R zero w) → Is (G zero nil) → ℕ
t w a b = takes w _ a b
"#;
    with(text, None, |c| {
        let t = c.decls.last().expect("declared");
        let told = (t.notes.iter()).any(|(_, words)| words.starts_with("`nil` fits `_`"));
        assert!(told, "{:?}", t.notes);
    });
}

/// A run that keeps a pair to guess by may stand, so it computes nothing for it: to compare `W A1` with `W A2` would pass the step limit.
#[test]
fn to_keep_a_pair_for_a_guess_costs_nothing() {
    let text = r#"abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)
abbrev mul : ℕ → ℕ → ℕ
mul zero m = zero
mul (suc n) m = add m (mul n m)
abbrev Down : ℕ → Type 0
Down zero = ℕ
Down (suc n) = Down n
abbrev c10 : ℕ
c10 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
abbrev a3 : ℕ
a3 = mul c10 (mul c10 c10)
abbrev a4 : ℕ
a4 = mul c10 a3
abbrev A1 : Type 0
A1 = Down (mul a3 a4)
abbrev A2 : Type 0
A2 = Down (mul a4 a3)
data W (A : Type 0) : Type 0 where
  w1 : W A
  w2 : W A
abbrev h2 : W A2 → ℕ
h2 w1 = zero
h2 w2 = suc zero
abbrev h : W A2 → W A1 → ℕ
h w0 w1 = h2 w0
h w0 w2 = zero
data L : Type 0 where
  end : L
  more : ℕ → L → L
abbrev length : L → ℕ
length end = zero
length (more x l) = suc (length l)
data Is : ℕ → Type 0 where
  is : (b : ℕ) → Is b
data Is1 : W A1 → Type 0 where
  is1 : (b : W A1) → Is1 b
takes : (w0 : W A2) (w : W A1) (l : L) → Is (h w0 w) → Is1 w → Is (length l) → ℕ
takes w0 w l a b c = zero
t : (w0 : W A2) (xs : L) → Is (h2 w0) → Is1 w1 → Is (length xs) → ℕ
t w0 xs a b c = takes w0 _ _ a b c
"#;
    with(text, None, |c| {
        let t = c.decls.last().expect("declared");
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    });
}

/// The first try at `(second …).f` is dropped, since `v`'s type is not known yet. A pair that it kept names a blank of its own, which nothing may solve.
#[test]
fn a_pair_that_a_dropped_try_kept_is_not_guessed_by() {
    let text = "data B : Type 0 where\n  yes no : B\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        record R : Type 0 where\n  f : B\n  g : B\n\
        abbrev held : B → B → Type 0\nheld d k = Tag k\n\
        keeps : (d k : B) → held d k → B\nkeeps d k t = k\n\
        abbrev at : (B → B) → B → Type 0\nat f k = Tag (f k)\n\
        uses : (f : B → B) (k : B) → at f k → B\nuses f k t = k\n\
        second : {A : Type 0} → B → A → A\nsecond b x = x\n\
        all : B → R → B → B\nall a r b = a\n\
        t : (f : B → B) (d k : B) → held d k → at f k → ((A : Type 0) → A) → B\n\
        t f d k h u any = let v = any _ in all (second (keeps _ k h) v).f v (uses _ _ u)\n";
    with(text, None, |c| {
        let d = c.decls.last().expect("declared");
        assert_eq!(d.status, Status::Unsolved, "{:?}", d.errors);
        for fits in ["`d` fits `_`", "`f` fits `_`"] {
            let told = d.notes.iter().any(|(_, words)| words.contains(fits));
            assert!(told, "{fits}: {:?}", d.notes);
        }
    });
}

/// A blank of a record type is told whole, once: as the term whose fields were guessed, if that has the blank's type, or as the record of them.
#[test]
fn a_note_says_what_would_fit_a_blank_at_a_record() {
    let text = "data B : Type 0 where\n  yes no : B\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        record In : Type 0 where\n  f : B → B\n  g : B\n\
        record Db : Type 0 where\n  at : In\n  h : B\n\
        record World : Type 0 where\n  db : Db\n\
        abbrev held : Db → B → Type 0\nheld d k = Tag (d.at.f k)\n\
        keeps : (d : Db) (k : B) → held d k → B\nkeeps d k t = k\n\
        bare : (d : Db) (k : B) → held d k → B\nbare d k t = keeps _ _ t\n\
        path : (w : World) (k : B) → held w.db k → B\npath w k t = keeps _ _ t\n\
        built : (d : Db) (k : B) → held record { at = d.at; h = k } k → B\nbuilt d k t = keeps _ _ t\n\
        record At (b : B) : Type 0 where\n  f : B → B\n\
        abbrev seen : At yes → B → Type 0\nseen a k = Tag (a.f k)\n\
        takes : (a : At yes) (k : B) → seen a k → B\ntakes a k t = k\n\
        other : (a : At no) (k : B) → seen record { f = a.f } k → B\nother a k t = takes _ _ t\n\
        data Wp : Type 0 where\n  wrap : (B → B) → B → Wp\n\
        data Same (a : Wp) : Wp → Type 0 where\n  same : Same a a\n\
        abbrev at-g : In → Type 0\nat-g i = Tag (i.f i.g)\n\
        under : (c : Wp) (e : B → In) (k : B) → ((z : B) → Same c (wrap (e z).f (e z).g)) → at-g (e k) → B\nunder c e k p t = k\n\
        pruned : (x : In) (k : B) → at-g x → B\npruned x k t = under _ (λ z. _) k (λ z. same) t\n";
    with(text, None, |c| {
        for (name, whole) in [
            ("bare", "`d` fits `_`"),
            ("path", "`w.db` fits `_`"),
            ("built", "h = k})` fits `_`"),
            ("other", "`(record {f = a.f})` fits `_`"),
        ] {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            let told = |what: &str| d.notes.iter().any(|(_, words)| words.contains(what));
            let both = told(whole) && told("`k` fits `_`");
            assert!(
                d.notes.len() == 2 && both && told("`search L`") && told("a guess too"),
                "{name}: {:?}",
                d.notes
            );
        }
        let pruned = &c.decls.last().expect("declared").notes;
        let told = |what: &str| pruned.iter().any(|(_, words)| words.contains(what));
        assert!(told("`x` fits `_`") && !told("component"), "{pruned:?}");
    });
}

/// As it is folded, what the blank has to equal names `p`, which the blank cannot, and `dbl` drops it only at its end. Its normal form is a tree of 2ⁿ leaves and a graph of n nodes.
/// (`join` is abstract: the kernel would make one value of equal constructors.)
#[test]
fn a_blank_that_equals_a_large_tree_costs_its_graph() {
    grows_less_than(8, [10, 40], Status::Admitted, |depth| {
        format!(
            "{PRELUDE}join : Tr → Tr → Tr\njoin a b = node a b\n\n\
             abbrev dbl : {{x : Tr}} → ℕ → Tr → P x → Tr\ndbl zero s p = s\ndbl (suc n) s p = dbl n (join s s) p\n\n\
             data IsT : Tr → Type 0 where\n  isT : (a : Tr) → IsT a\n\n\
             needs : (s : Tr) → (a : Tr) → (P s → IsT a) → ℕ\nneeds s a f = zero\n\n\
             t : (s : Tr) → ℕ\nt s = needs s _ (λ p. isT (dbl {} s p))\n",
            numeral(depth)
        )
    });
}

/// A limit that falls in the kernel's check of what is left to it names the item and the limit, and shows the two types.
#[test]
fn a_stop_in_the_kernels_check_is_told_with_the_two_types() {
    let text = format!(
        "t : Eqv (g {0} zero) (g {0} (suc zero))\nt = rf _\n",
        numeral(24)
    );
    with(&text, Some(400_000), |c| {
        let e = refusal(c);
        assert!(
            e.words()
                .contains("stopped at the step limit (400000 steps"),
            "{}",
            e.words()
        );
        assert!(
            e.expected().is_some() && e.actual().is_some(),
            "{}",
            e.words()
        );
    });
}

fn numeral(n: usize) -> String {
    (0..n).fold("zero".to_string(), |n, _| format!("(suc {n})"))
}

/// The look at a blank's type computes what the text asks for. The limit stops it, also in a field and in a block's header.
#[test]
fn the_look_at_a_blanks_type_is_stopped_by_the_limit() {
    let spin = "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev pow : ℕ → ℕ\npow zero = 1\npow (suc n) = dbl (pow n)\n\n\
                abbrev last : ℕ → ℕ\nlast zero = zero\nlast (suc n) = last n\n\n";
    let dear = "F (last (pow 30))";
    for text in [
        format!("{spin}t : ℕ\nt = take ({dear}) _\n"),
        format!(
            "{spin}record R2 : Type 0 where\n  a : One\n  b : {dear}\n\nt : ℕ\nt = take R2 _\n"
        ),
        format!("{spin}mod _ (v : VV (take ({dear}) _)) where\n  t : ℕ\n  t = zero\n"),
    ] {
        with(&text, Some(100_000), |c| {
            let e = refusal(c);
            assert_eq!(
                e.limit,
                Some(crate::elab::error::Limit::Steps),
                "{}",
                e.words()
            );
            assert!(e.words().starts_with("in its elaboration"), "{}", e.words());
        });
    }
}

/// Blanks in a nest of pairs whose types double through a later solution.
#[test]
fn blanks_in_a_nest_whose_types_double_cost_the_nest() {
    let prelude = "\
record One2 (y : Tr) : Type 0 where

abbrev F2 : ℕ → Tr → Type 0
F2 zero y = One2 y
F2 (suc n) y = One2 y

data Pair (A B : Type 0) : Type 0 where
  mkp : A → B → Pair A B

abbrev TT : ℕ → ℕ → (Tr → Tr → Tr) → Tr → Type 0
TT m zero f s = F2 (g m zero) s
TT m (suc n) f s = Pair (P s) (TT m n f (f s s))

wp : {f : Tr → Tr → Tr} → (s : Tr) → (m : ℕ) → (n : ℕ) → TT m n f s → Pin f → ℕ
wp s m n x q = zero

";
    grows_less_than(16, [8, 32], Status::Unsolved, |depth| {
        let tuple = (0..depth).fold("_".to_string(), |t, _| format!("(mkp _ {t})"));
        format!(
            "{PRELUDE}{prelude}t : ℕ\nt = wp (leaf zero) {} {} {tuple} (pin node)\n",
            numeral(4),
            numeral(depth)
        )
    });
}

/// Texts in which the steps go to a universe, a comparison that is run again, a type with one element, a long numeral or a deep nest. Each ends as it should; under a limit that it passes it is
/// refused for the limit, or for what the limit refused, and for nothing else.
#[test]
fn a_limit_refuses_dear_work_for_a_blank_as_a_limit() {
    let universe = |depth, body: &str| {
        let signature = "abbrev Sig : Type 1\nSig = (n : ℕ) (b : Box (g 12 n)) (y : b.T) (s : Tr) → ℕ\n\nt : Sig\nt = λ n b y s.";
        through_a_later_solution(depth, body).replace("t : (s : Tr) → ℕ\nt s =", signature)
    };
    let g2 = "abbrev g2 : ℕ → ℕ → ℕ\ng2 zero b = b\ng2 (suc a) b = g2 a (suc (g2 a b))\n\n";
    let blank = |b: char| format!("take (F (g 14 {b})) _");
    let deep = 200_000;
    for (text, want) in [
        (universe(14, "take ℕ (keep (idf y) zero)"), Status::Admitted),
        (universe(2, "take ℕ (keep y zero)"), Status::Admitted),
        ("t : ℕ\nt = wait (rf _) (is 14)\n".into(), Status::Admitted),
        (
            "cc : VV (g 12 zero)\ncc = mk _\n\nt : ℕ\nt = both (wait (rf _) (is 12)) (take (VV (g 12 (suc zero))) cc)\n".into(),
            Status::Rejected,
        ),
        (
            "abbrev hh : ℕ → ℕ\nhh zero = zero\nhh (suc n) = suc n\n\n\
             wk : {a0 a1 a2 d : ℕ} → Eqv (g a2 zero) (suc d) → Eqv (hh a1) (suc a2) → Eqv (hh a0) (suc a1) → Is a0 → ℕ\nwk e2 e1 e0 i = zero\n\n\
             t : ℕ\nt = wk (rf _) (rf _) (rf _) (is 15)\n"
                .into(),
            Status::Admitted,
        ),
        ("record R2 : Type 0 where\n  a : One\n  b : F (g 14 zero)\n\nt : ℕ\nt = take R2 _\n".to_string(), Status::Admitted),
        ("mod _ (v : VV (take (F (g 14 zero)) _)) where\n  t : ℕ\n  t = zero\n".to_string(), Status::Admitted),
        (format!("t : (a b : ℕ) → ℕ\nt a b = both ({}) ({})\n", blank('a'), blank('b')), Status::Admitted),
        (
            format!(
                "{g2}data Ix : ℕ → Type 0 where\n  ix : (n : ℕ) → Ix n\n\nabbrev Sort : ℕ → Type 1\nSort zero = Type 0\nSort (suc k) = Type 0\n\n\
                 dep : (k n : ℕ) → Ix n → Sort k\ndep zero n i = ℕ\ndep (suc k) n i = ℕ\n\n\
                 record Rv : Type 0 where\n  v : dep zero (g 13 zero) (ix (g2 13 zero))\n\nt : Rv → ℕ\n\
                 t r = let e : Eqv (g 12 (suc zero)) (g2 12 (suc zero)) = rf (g 12 (suc zero)) in keep (idf r.v) zero\n"
            ),
            Status::Admitted,
        ),
        (through_a_later_solution(3, &format!("both (take ℕ _) {}", numeral(800))), Status::Unsolved),
        (through_a_later_solution(3, &format!("take (VV {}) _", numeral(30_000))), Status::Unsolved),
        (through_a_later_solution(8, &format!("both (take ℕ zero) {}", numeral(40_000))), Status::Admitted),
        (
            format!("idn : ℕ → ℕ\nidn n = n\n\nt : ℕ\nt = both (wait (rf _) (is 12)) ({}zero{})\n", "idn (".repeat(deep), ")".repeat(deep)),
            Status::Admitted,
        ),
    ] {
        let of_t = |c: &Checked| c.decls.iter().find(|d| d.name == "t").expect("t").clone();
        let (whole, shown) = (with(&text, None, of_t), &text[..text.len().min(200)]);
        let first = whole.errors.first();
        assert_eq!(whole.status, want, "{shown}: {first:?}");
        assert!(first.is_none_or(|e| !e.at_a_limit()), "{shown}: {first:?}");
        let most = whole.steps.largest_task;
        for tenths in [3, 6, 9] {
            let t = with(&text, Some(most.elaboration.max(most.kernel) * tenths / 10), of_t);
            let stopped = t.status == Status::Skipped || t.errors.first().is_some_and(ElabError::at_a_limit);
            let alike = t.status == want && t.errors.first().map(|e| e.kind.name()) == first.map(|e| e.kind.name());
            assert!(stopped || alike, "{shown}: at {tenths} tenths {:?}", t.errors.first());
        }
    }
}

/// A declaration that ends tells in `steps.spent` of the work that no text asks for, with the blank that the text leaves out.
#[test]
fn a_declaration_that_ends_tells_of_the_elaborators_own_work() {
    let spin = "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev pow : ℕ → ℕ\npow zero = 1\npow (suc n) = dbl (pow n)\n\n\
                abbrev last : ℕ → ℕ\nlast zero = zero\nlast (suc n) = last n\n\n";
    let waits = "t : ℕ\nt = wait (rf _) (is 14)\n";
    for (text, doing, whose) in [
        (waits, "retrying", None),
        (
            waits,
            "reading-back",
            Some("the implicit argument {b} of `wait`"),
        ),
        (
            "t : ℕ\nt = take (F (last (pow 15))) _\n",
            "one-element",
            Some("`_`"),
        ),
        (
            "mod _ (v : VV (take (F (last (pow 15))) _)) where\n  t : ℕ\n  t = wait (rf _) (is 3)\n",
            "",
            None,
        ),
    ] {
        with(&format!("{spin}{text}"), None, move |c| {
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(t.status, Status::Admitted, "{text}");
            let rows = t.spent.as_ref().map_or(&[][..], |it| &it.own_work);
            let told = Vec::from_iter(
                rows.iter()
                    .map(|it| (&*it.doing, it.whose.as_ref().map(|it| &*it.describe))),
            );
            match doing {
                // (no place in a header is named)
                "" => assert!(told.iter().all(|it| it.1.is_none()), "{rows:?}"),
                _ => assert!(told.contains(&(doing, whose)), "{text}: {rows:?}"),
            }
            assert!(
                rows.windows(2).all(|two| two[0].steps >= two[1].steps),
                "{rows:?}"
            );
        });
    }
}
