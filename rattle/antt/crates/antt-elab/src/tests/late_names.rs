// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One name, one variable, in all that a refusal prints. The name that a binder without a name of its own is
//! given while a term that mentions it is printed hangs on the context, and not on which such binders the term mentions: printed
//! one by one, the two sides of a refusal called two such binders `x`, or `h`. And the two sides are printed by one assignment of
//! names, so that a name which only one of them shows moves the variables in both or in neither.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, MemoryModules, check_file, check_with};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tg (n : ℕ) : Type 0 where
  tg : Tg n

G : (n : ℕ) (y : Tg n) → Type 0
G n y = ℕ
";

/// After [`PRE`]: a way to a term that mentions a variable which is bound as `_`. With `f (mk _ p) = let t : Tg n = _ in let a : W n t = p in …`
/// the blank is solved by the first field.
const UNNAMED: &str = "
data W (n : ℕ) (y : Tg n) : Type 0 where
  w : W n y

data P (n : ℕ) : Type 0 where
  mk : (x : Tg n) → W n x → P n
";

/// `app` checked as `lib.App` beside `low` as `lib.Low`; the first refusal of `name`.
fn beside(low: &str, app: &str, name: &'static str) -> String {
    let (low, app) = (low.to_string(), app.to_string());
    antt_terms::with_large_stack(move |stack| {
        let mut low = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
        let c = check_with(&app, "lib.App", &mut low, CheckOptions::on(stack));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        d.errors.first().expect("a refusal").message.finding()
    })
}

fn mismatch(c: &Checked, name: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
    e.message.finding()
}

/// Two unnamed induction hypotheses of a recursion, one on each side of a refusal: each is shown as its call, also where no text writes that call.
#[test]
fn two_unnamed_induction_hypotheses_are_two_calls_in_one_message() {
    let src = format!(
        "{PRE}
data Tree : Type 0 where
  leaf : Tree
  node : Tree → Tree → Tree

abbrev sz : Tree → ℕ
sz leaf = zero
sz (node l r) = suc (sz l)

data Wide : Type 0 where
  tip : Wide
  fork : (ℕ → Wide) → (ℕ → Wide) → Wide

f : Wide → (m : ℕ) → Tg m
f tip m = tg
f (fork l r) m = let p : (ℕ → ℕ) → Tg m = λ k. f (l (k m)) m in let q : (ℕ → ℕ) → Tg m = λ k. f (r (k m)) m in let a : G m (p (λ z. z)) = ? in let b : G m (q (λ z. z)) = a in tg

plain : (t : Tree) → Tg (sz t)
plain leaf = tg
plain (node l r) = let a : G (sz l) (plain l) = ? in let b : G (sz r) (plain r) = a in tg
"
    );
    with(&src, |c| {
        let said = mismatch(c, "f");
        assert!(
            said.contains("expected type `G m (f (r m) m)`, but this has type `G m (f (l m) m)`"),
            "{said}"
        );
        let said = mismatch(c, "plain");
        assert!(
            said.contains(
                "expected type `G (sz r) (plain r)`, but this has type `G (sz l) (plain l)`"
            ),
            "{said}"
        );
    });
}

/// Two `_` patterns. Nobody can write their variables, but a blank is solved by one where a later field's type names it.
#[test]
fn two_unnamed_arguments_have_two_names_in_one_message() {
    let src = format!(
        "{PRE}{UNNAMED}
n2 : P zero → P (suc zero) → ℕ
n2 (mk _ p) (mk _ q) = let t : Tg zero = _ in let a : W zero t = p in let s : Tg (suc zero) = _ in let b : W (suc zero) s = q in let u : G zero t = ? in let v : G (suc zero) s = u in zero
"
    );
    with(&src, |c| {
        let said = mismatch(c, "n2");
        assert!(
            said.contains("expected type `G 1 x'`, but this has type `G 0 x`"),
            "{said}"
        );
    });
}

/// An item `hl`, which the header brings and only the found type shows, is kept from the variables: the field `hl`, which
/// the pattern leaves as `_`, gives way.
#[test]
fn a_name_that_one_side_alone_shows_moves_the_variables_in_both_sides() {
    let low = format!(
        "{}
pub G2 : (k n : ℕ) (y : Tg n) → Type 0
G2 k n y = ℕ

pub data W (n : ℕ) (y : Tg n) : Type 0 where
  w : W n y

pub data P (n : ℕ) : Type 0 where
  mk : (hl : Tg n) → W n hl → (hr : Tg n) → W n hr → P n

pub hl : ℕ
hl = zero
",
        PRE.replace("data ", "pub data ")
            .replace("\nG : ", "\npub G : ")
    );
    let app = "from lib.Low use ℕ, zero, suc, Tg, tg, G, G2, W, P, mk, hl

f : (m : ℕ) → P m → Tg m
f m (mk _ u _ v) = let p : Tg m = _ in let x : W m p = u in let q : Tg m = _ in let y : W m q = v in let a : G2 hl m p = ? in let b : G m q = a in tg
";
    let said = beside(&low, app, "f");
    assert!(
        said.contains("expected type `G m hr`, but this has type `G2 hl m hl'`"),
        "{said}"
    );
}

/// A binder of a printed term itself keeps off the names that the other side gives to variables of the context. Printed by itself,
/// the found type, which does not mention the second argument, called its own binder `x'`.
#[test]
fn a_binder_of_one_side_keeps_off_the_variables_that_the_other_side_names() {
    let src = format!(
        "{PRE}{UNNAMED}
n2 : P zero → P (suc zero) → ℕ
n2 (mk _ p) (mk _ q) = let t : Tg zero = _ in let a : W zero t = p in let s : Tg (suc zero) = _ in let b : W (suc zero) s = q in let u : (k : ℕ) × Tg k × G zero t = ? in let v : G (suc zero) s = u in zero
"
    );
    with(&src, |c| {
        let said = mismatch(c, "n2");
        assert!(
            said.contains("expected type `G 1 x'`, but this has type `(x'' : ℕ) × Tg x'' × G 0 x`"),
            "{said}"
        );
    });
}

/// The same at a refusal that is no type mismatch. `vin`'s last premise: the item `x` in one value, the `_` argument
/// in the other.
#[test]
fn an_item_and_an_unnamed_variable_of_one_spelling_are_told_apart_in_another_refusal_too() {
    let nat = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
    let said = beside(
        &format!("{nat}\npub data Tg (n : ℕ) : Type 0 where\n  tg : Tg n\n\npub x : ℕ\nx = zero\n"),
        "from lib.Low use ℕ, zero, suc, Tg, tg, x

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × Path B (f a) b
abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((y : C) → Path C y c)
abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

k : ((e : Eqv ℕ (Tg zero)) (j : 𝕀) → V j ℕ (Tg zero) e) → ℕ
k _ = zero

data W (y : Tg zero) : Type 0 where
  w : W y

data P : Type 0 where
  mk : (x : Tg zero) → W x → P

bad : P → ℕ
bad (mk _ p) = let t : Tg zero = _ in let a : W t = p in k (λ e j. vin j x t)
",
        "bad",
    );
    assert!(said.contains("`e.0 x`, but it is `x'`"), "{said}");
}

/// A binder that only got the name of an `open` line as a hint does not show it: the variable of `λ _. ?` against `(𝟙 : A) → …` is
/// printed `𝟙'`, because `𝟙` would be read as the opened name. A binder that the source writes `𝟙` hides the opened name, and
/// keeps it.
#[test]
fn a_binder_without_a_name_does_not_take_a_name_that_an_open_line_brought() {
    let src = format!(
        "{PRE}
Same : {{A : Type 0}} → A → A → Type 0
Same {{A = A}} a b = A

record Mag (A : Type 0) : Type 0 where
  mul : A → A → A
  one : A

abbrev Fam : {{A : Type 0}} → Mag A → Type 0
Fam {{A = A}} M = (𝟙 : A) → Same 𝟙 M.one

mod _ (M : Mag ℕ) where
  open M use one as 𝟙
  unnamed : Fam M
  unnamed = λ _. ?
  written : Fam M
  written = λ 𝟙. ?
  other : Fam M
  other = λ w. ?
  both : Fam M × Fam M
  both = (λ _. ? , λ 𝟙. ?)

mod _ (M : Mag ℕ) where
  no-open-line : Fam M
  no-open-line = λ _. ?
"
    );
    with(&src, |c| {
        let goals = |name: &str| -> Vec<String> {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
            // (whether `Same`'s implicit argument is shown is another rule's matter)
            let shown = |g: &crate::report::Goal| {
                g.goal
                    .as_ref()
                    .expect("a goal")
                    .glued
                    .replace("{A = ℕ} ", "")
            };
            d.goals.iter().map(shown).collect()
        };
        let goal = |name: &str| goals(name).remove(0);
        assert_eq!(
            ["unnamed", "written", "other", "no-open-line"].map(goal),
            ["Same 𝟙' 𝟙", "Same 𝟙 M.one", "Same w 𝟙", "Same 𝟙 M.one"]
        );
        // (a text that binds the spelling somewhere writes the field by the name nowhere; the name is kept from its `_` all the same)
        assert_eq!(goals("both"), ["Same 𝟙' M.one", "Same 𝟙 M.one"]);
    });
}

/// A sentence of a refusal, and a pattern that a refusal proposes, write an item the way a term printed at that place would: in the best way that
/// nothing hides there, and whole only where each is hidden. It is a
/// `where` function that hides a way at one place: a variable of the declaration's own text removes the way for the whole declaration. The clause
/// that is proposed is pasted in, and read.
#[test]
fn a_sentence_and_a_proposed_pattern_take_the_next_way_that_is_free() {
    // (the first refusal of `t`, if it has one)
    let checked = |app: &str| -> Option<String> {
        let files = [
            (
                "lib.Low",
                "pub record R : Type 1 where\n  pub f : Type 0\n\npub data Two : Type 0 where\n  ff tt : Two\n",
            ),
            ("lib.Zed", "pub from lib.Low use R, Two, ff, tt\n"),
        ];
        let app = app.to_string();
        antt_terms::with_large_stack(move |stack| {
            let files = files.map(|(name, text)| (name.to_string(), text.to_string()));
            let mut modules = MemoryModules(files.into_iter().collect());
            let c = check_with(&app, "lib.App", &mut modules, CheckOptions::on(stack));
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            d.errors.first().map(|e| e.words().into_owned())
        })
    };
    let block = |wheres: &str| -> String {
        let bound: String = (wheres.split_whitespace())
            .map(|name| format!("\n    {name} : Type 1\n    {name} = Type 0"))
            .collect();
        match bound.is_empty() {
            true => bound,
            false => format!("\n  where{bound}"),
        }
    };
    // the record's name in a sentence
    for (wheres, said) in [
        ("", "record `R` has no field"),
        ("R", "record `Z.R` has no field"),
        ("R Z", "record `lib.Low.R` has no field"),
    ] {
        let words = checked(&format!(
            "from lib.Low use R\nuse lib.Zed as Z\n\nabbrev t : (r : lib.Low.R) → Type 0\nt r = r.nope{}\n",
            block(wheres)
        ))
        .expect("a refusal");
        assert!(words.contains(said), "{wheres}: {words}");
    }
    // the constructor in the clause that is proposed for a case which is missing
    for (wheres, proposed, not) in [("", "L.tt", "Zed.tt"), ("L", "Zed.tt", "L.tt")] {
        let text = |more: &str| {
            format!(
                "use lib.Low as L\nuse lib.Zed as Zed\n\nabbrev t : lib.Low.Two → Type 1\nt lib.Low.ff = Type 0{more}{}\n",
                block(wheres)
            )
        };
        let words = checked(&text("")).expect("a refusal");
        assert!(
            super::told_to_write_whole(&words) == [format!("t {proposed} = …")]
                && !words.contains(not),
            "{wheres}: {words}"
        );
        assert_eq!(
            checked(&text(&format!("\nt {proposed} = Type 0"))),
            None,
            "{wheres}"
        );
    }
}

/// A binder whose name antt picks is not spelled like a part of the name of an operator that is in scope where the text is shown: no binder can be
/// written so. Each print is pasted back and read. An operator that is declared below is not in
/// scope yet, one behind a qualifier is never written in operator form, and `count_0` is no operator's name.
#[test]
fn a_printed_binder_is_not_spelled_like_a_part_of_an_operators_name() {
    const IS: &str = "
data Is : ℕ → Type 0 where
  is : (n : ℕ) → Is n

record Ops : Type 0 where
  ◌x◌ : ℕ → ℕ → ℕ
";
    const OPERATOR: &str = "
infixl 6 ◌x◌
abbrev pub ◌x◌ : ℕ → ℕ → ℕ
n x m = n
";
    const ELIM: &str = "Is (elim n as (λ m. ℕ) [ zero ↦ zero | suc _ ↦ zero ])";
    // (the goal of `t`, if it has one, the lines of its context, and `t`'s refusals)
    let checked = |low: String, app: String| {
        antt_terms::with_large_stack(move |stack| {
            let mut low = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
            let c = check_with(&app, "lib.App", &mut low, CheckOptions::on(stack));
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let errors: Vec<String> = d.errors.iter().map(|e| e.words().into_owned()).collect();
            let goal = d.goals.first();
            let context: Vec<String> = (goal.iter().flat_map(|g| &g.context))
                .map(|line| line.name.clone())
                .collect();
            let shown = goal.and_then(|g| g.goal.as_ref()).map(|g| g.glued.clone());
            (shown, context, errors)
        })
    };
    // (the binders named `x` stand above the operator, where `x` is no part yet)
    let low = format!(
        "{}\nabbrev pub count_0 : ℕ\ncount_0 = zero\n\nabbrev pub F : Type 0\nF = (x : ℕ) → ℕ\n\n\
         pub data T : Type 0 where\n  mk : (x : ℕ) → T\n{OPERATOR}",
        PRE.replace("data ℕ", "pub data ℕ")
    );
    let (plain, primed) = ("suc x ↦ 0", "suc x' ↦ 0");
    let names = "from lib.Low use ℕ, zero, suc";
    let simple = format!("t : (n : ℕ) → {ELIM}\nt n = ");
    for (what, header, above, clause, after, case) in [
        ("no operator", names, "", &*simple, "", plain),
        ("declared above", names, OPERATOR, &simple, "", primed),
        ("declared below", names, "", &simple, OPERATOR, plain),
        (
            "brought",
            "from lib.Low use ℕ, zero, suc, ◌x◌",
            "",
            &simple,
            "",
            primed,
        ),
        (
            "behind a qualifier",
            "from lib.Low use ℕ, zero, suc\nuse lib.Low as Q",
            "",
            &simple,
            "",
            plain,
        ),
        (
            "a where function",
            names,
            "",
            &simple,
            "  where\n    infixl 6 ◌x◌\n    ◌x◌ : ℕ → ℕ → ℕ\n    a x b = a\n",
            primed,
        ),
        (
            "a variable",
            names,
            "",
            &format!("t : (ℕ → ℕ → ℕ) → (n : ℕ) → {ELIM}\nt ◌x◌ n = "),
            "",
            primed,
        ),
        (
            "an open line",
            names,
            "abbrev ops : Ops\nops = record { ◌x◌ = λ a b. a }\n\nopen ops use ◌x◌\n",
            &simple,
            "",
            primed,
        ),
    ] {
        let text = |body: &str| format!("{header}\n{IS}{above}\n{clause}{body}\n{after}");
        let (shown, _, errors) = checked(low.clone(), text("?"));
        let shown = shown.unwrap_or_else(|| panic!("{what}: a goal: {errors:?}"));
        assert!(shown.contains(case), "{what}: {shown}");
        let (_, _, errors) = checked(
            low.clone(),
            text(&format!("let pasted : {shown} = ? in pasted")),
        );
        assert!(errors.is_empty(), "{what}: {shown}: {errors:?}");
    }
    // `count_0` is no operator's name, so `count` is no part: a binder of another module's keeps its name
    let text = format!(
        "from lib.Low use ℕ, zero, suc, count_0\n{IS}\ndata Of (A : Type 0) : Type 0 where\n  of : Of A\n\n\
         t : Of ((count : ℕ) → Is count)\nt = ?\n"
    );
    let (shown, _, errors) = checked(low.clone(), text);
    assert_eq!(
        shown.as_deref(),
        Some("Of ((count : ℕ) → Is count)"),
        "{errors:?}"
    );
    // a variable of the context whose name is only a hint, from another module's binder
    for (header, name) in [
        ("from lib.Low use ℕ, zero, suc, F", "x"),
        ("from lib.Low use ℕ, zero, suc, F, ◌x◌", "x'"),
    ] {
        let (_, context, errors) = checked(low.clone(), format!("{header}\n\nt : F\nt _ = ?\n"));
        assert_eq!(context, [name], "{header}: {errors:?}");
    }
    // the variable in a case that a refusal proposes, named after the constructor's field, or left unnamed
    for (header, proposed) in [
        ("from lib.Low use ℕ, zero, suc, T, mk", "mk x"),
        ("from lib.Low use ℕ, zero, suc, T, mk, ◌x◌", "mk _"),
    ] {
        let text = format!("{header}\n\nt : T → ℕ\nt u = elim u as (λ _. ℕ) [ ]\n");
        let (_, _, errors) = checked(low.clone(), text);
        assert!(
            errors.iter().any(|e| e.contains(&format!("{proposed} ↦"))),
            "{header}: {errors:?}"
        );
    }
}

/// An operator comes into scope, and a saved text follows: the group's own text is the same, and its record is held to the question whether `x` is a
/// part of an operator's name. Over the cache as from scratch: for an operator that a `use` line comes to bring, and for
/// one that comes to be declared above.
#[test]
fn an_operator_that_comes_into_scope_moves_a_saved_binder() {
    let dir = std::env::temp_dir().join(format!("antt-an-operator-comes-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write("antt-project.json", r#"{"name":"lib"}"#);
    write("src/Lib.antt", "pub mod Low\npub mod App\n");
    const OPERATOR: &str = "infixl 6 ◌x◌\nabbrev pub ◌x◌ : ℕ → ℕ → ℕ\nn x m = n\n";
    write(
        "src/Low.antt",
        &format!("pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{OPERATOR}"),
    );
    let app = |names: &str, above: &str| {
        let text = format!(
            "from lib.Low use {names}\n\ndata Is : ℕ → Type 0 where\n  is : (n : ℕ) → Is n\n\n{above}\n\
             t : (n : ℕ) → Is (elim n as (λ m. ℕ) [ zero ↦ zero | suc _ ↦ zero ])\nt n = ?\n"
        );
        write("src/App.antt", &text);
    };
    let case = |cache: bool| {
        let (path, cache_dir) = (dir.join("src/App.antt"), dir.join("cache"));
        antt_terms::with_large_stack(move |stack| {
            let src = std::fs::read_to_string(&path).unwrap();
            let cache = cache.then_some(crate::session::Cache {
                dir: cache_dir,
                threads: 0,
            });
            // (with holes allowed `t` is admitted by its signature, so that its group has a record, which holds the goal's text)
            let opts = CheckOptions {
                cache,
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let c = crate::session::check_path(&path, &src, opts);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let goal = &t.goals[0].goal.as_ref().expect("a goal").glued;
            let from = goal.find("suc ").expect("the case");
            goal[from..]
                .split(" ↦")
                .next()
                .expect("a pattern")
                .to_string()
        })
    };
    for (names, above, pattern) in [
        ("ℕ, zero, suc", "", "suc x"),
        ("ℕ, zero, suc, ◌x◌", "", "suc x'"),
        ("ℕ, zero, suc", "", "suc x"),
        ("ℕ, zero, suc", OPERATOR, "suc x'"),
        ("ℕ, zero, suc", "", "suc x"),
    ] {
        app(names, above);
        assert_eq!(case(false), pattern, "{names}, {above:?}, from scratch");
        for _ in 0..2 {
            assert_eq!(case(true), pattern, "{names}, {above:?}, over the cache");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// An item cannot be renamed. Where its one bare word is a part of the name of an operator in scope, `x` under a later `_x_`, the word would be
/// read as the part: antt writes `(x)`, which is always the name, and the print reads back.
#[test]
fn a_printed_item_that_is_spelled_like_a_part_of_an_operators_name_stands_in_parentheses() {
    let text = |operator: &str, ty: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n\nx : N\nx = z\n\ndata P : N → Type 0 where\n  mk : (n : N) → P n\n\n\
             {operator}u : {ty}\nu = mk (x)\n\nt : {ty}\nt = ?h\n"
        )
    };
    let shown = |operator: &str, ty: &str| {
        with(&text(operator, ty), |c| {
            let said: Vec<String> = (c.stopped.iter())
                .chain(c.decls.iter().flat_map(|d| &d.errors))
                .map(|e| e.message.finding().to_string())
                .collect();
            assert_eq!(said, [""; 0]);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let stack = antt_terms::StackBudget::UNLIMITED;
            (
                t.goals[0].goal_text(),
                c.type_of("u", stack).expect("admitted"),
            )
        })
    };
    let operator = "infixl 6 ◌x◌\n◌x◌ : N → N → N\na x b = a\n\n";
    let (goal, ty) = shown(operator, "P (x)");
    assert_eq!((&*goal, &*ty), ("P (x)", "P (x)"));
    // (pasted in the type's place, it gives itself)
    assert_eq!(shown(operator, &goal).0, goal);
    // (with no such operator the word stands bare)
    let (goal, ty) = shown("", "P (x)");
    assert_eq!((&*goal, &*ty), ("P x", "P x"));
    // (a variable in view that is an operator counts too)
    let under = "f : (◌x◌ : N → N → N) → P (x)\nf ◌x◌ = ?g\n\n";
    let goal = with(&text(under, "P (x)"), |c| {
        let f = c.decls.iter().find(|d| d.name == "f").expect("f");
        f.goals[0].goal_text()
    });
    assert_eq!(goal, "P (x)");
    // (a constructor at the head of an `elim`'s case: the print is a term that antt takes, and gives itself)
    let cases = |body: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n\ndata D : Type 0 where\n  x : N → D\n\nabbrev f : D → N\nf (x n) = n\n\n\
             {operator}abbrev g : D → N\ng = {body}\n"
        )
    };
    let nf = |body: &str| {
        with(&cases(body), |c| {
            let said: Vec<String> = (c.stopped.iter())
                .chain(c.decls.iter().flat_map(|d| &d.errors))
                .map(|e| e.message.finding().to_string())
                .collect();
            assert_eq!(said, [""; 0]);
            c.normal_form("g").expect("admitted")
        })
    };
    let printed = nf("f");
    assert!(printed.contains("(x) n ↦"), "{printed}");
    assert_eq!(nf(&printed), printed);
}

/// So does a variable. It was bound before the operator came into view, so it keeps its name, and under the operator that name is read as the part: `λ x _x_. (x)`.
/// The operator is a later binder of the printed term, a later variable of the context, an item of the block whose parameter the variable is, a `where` function, or a later
/// field of the variable's own record. Each goal is pasted as the type of a `let` at its hole, and shows itself again.
#[test]
fn a_printed_variable_that_is_spelled_like_a_part_of_a_later_operators_name_stands_in_parentheses()
{
    const PRE: &str = "data N : Type 0 where\n  z : N\n\ndata P : N → Type 0 where\n  mk : (n : N) → P n\n\n\
                       G : (n : N) → P n → Type 0\nG n p = N\n\n";
    let checked = |text: &str, ask: fn(&Checked) -> String| {
        with(&format!("{PRE}{text}"), move |c| {
            let said: Vec<String> = (c.stopped.iter())
                .chain(c.decls.iter().flat_map(|d| &d.errors))
                .map(|e| e.message.finding().to_string())
                .collect();
            assert_eq!(said, [""; 0]);
            ask(c)
        })
    };
    let nf = |body: &str| {
        let text = format!("abbrev u : (x : N) → (◌x◌ : N → N → N) → N\nu = {body}\n");
        checked(&text, |c| c.normal_form("u").expect("admitted"))
    };
    assert_eq!(nf("λ x ◌x◌. (x)"), "λ x ◌x◌. (x)");
    assert_eq!(nf("λ x ◌y◌. x"), "λ x ◌y◌. x");
    // the text, with `#` for the body that has the hole
    for text in [
        "t : (x : N) → (◌x◌ : N → N → N) → P (x)\nt x ◌x◌ = #\n",
        "mod _ (x : N) where\n  infixl 6 ◌x◌\n  ◌x◌ : N → N → N\n  a x b = a\n\n  t : P (x)\n  t = #\n",
        "t : (x : N) → P x\nt x = #\n  where\n    infixl 6 ◌x◌\n    ◌x◌ : N → N → N\n    a x b = a\n",
    ] {
        let goal = |body: &str| {
            checked(&text.replace('#', body), |c| {
                let t = c.decls.iter().find(|d| d.name == "t").expect("t");
                t.goals[0].goal_text()
            })
        };
        assert_eq!(goal("?h"), "P (x)", "{text}");
        assert_eq!(goal("let it : P (x) = ?h in it"), "P (x)", "{text}");
    }
    // (In a formula antt reads a name and no term: there a dimension stands bare, and `(x) = 1` is refused.)
    let in_a_face = |body: &str| {
        format!(
            "mod _ (x y : 𝕀) where\n  infixl 6 ◌x◌\n  ◌x◌ : N → N → N\n  a x b = a\n\n  \
             t : (B : Type 0) (b : B) (Z : B → Type 0) → Z (hcom 0 1 b [ x = 1 ∧ y = 0 ↦ j. b ])\n  t B b Z = {body}\n"
        )
    };
    let goal = |body: &str| {
        checked(&in_a_face(body), |c| {
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            t.goals[0].goal_text()
        })
    };
    let shown = goal("?h");
    assert!(shown.contains("[ x = 1 ∧ y = 0 ↦ j. b ]"), "{shown}");
    assert_eq!(goal(&format!("let it : {shown} = ?h in it")), shown);
    // (so does a cofibration variable that is a face by itself)
    let a_variable = |body: &str| {
        format!(
            "mod _ (φ : 𝔽) where\n  infixl 6 ◌φ◌\n  ◌φ◌ : N → N → N\n  a φ b = a\n\n  \
             t : (B : Type 0) (b : B) (Z : B → Type 0) → Z (hcom 0 1 b [ φ ↦ j. b ])\n  t B b Z = {body}\n"
        )
    };
    let goal = |body: &str| {
        checked(&a_variable(body), |c| {
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            t.goals[0].goal_text()
        })
    };
    let shown = goal("?h");
    assert!(shown.contains("[ φ ↦ j. b ]"), "{shown}");
    assert_eq!(goal(&format!("let it : {shown} = ?h in it")), shown);
    let in_a_record =
        "record Q (x : N) : Type 0 where\n  infixl 6 ◌x◌\n  ◌x◌ : N → N → N\n  k : G (x) ?h\n";
    let goal = checked(in_a_record, |c| {
        let q = c.decls.iter().find(|d| d.name == "Q").expect("Q");
        q.goals[0].goal_text()
    });
    assert_eq!(goal, "P (x)");
}

/// A label of a record type cannot be renamed either: it is part of the type. So it may be spelled like a part of the name of an operator in scope, where any other binder is refused
/// (spec §2.4). Below `_x_` a goal shows `record {x : N}`, and that text is read there as the same type. A later field's type writes the label `(x)`.
#[test]
fn a_record_types_label_may_be_spelled_like_a_part_of_an_operators_name() {
    let text = |ty: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n\ndata P : N → Type 0 where\n  mk : (n : N) → P n\n\nabbrev T : Type 0\nT = record {{ x : N }}\n\n\
             abbrev D : Type 0\nD = record {{ x : N ; y : P x }}\n\ninfixl 6 ◌x◌\n◌x◌ : N → N → N\na x b = a\n\n\
             t : {ty}\nt = ?h\n\nsame : T → record {{ x : N }}\nsame r = r\n\nsame-too : D → record {{ x : N ; y : P (x) }}\nsame-too r = r\n\n\
             made : record {{ x : N ; y : P (x) }}\nmade = record {{ x = z ; y = mk z }}\n"
        )
    };
    let shown = |ty: &str| {
        with(&text(ty), |c| {
            let said: Vec<String> = (c.stopped.iter())
                .chain(c.decls.iter().flat_map(|d| &d.errors))
                .map(|e| e.message.finding().to_string())
                .collect();
            assert_eq!(said, [""; 0]);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let goal = t.goals[0].goal.as_ref().expect("a type");
            (goal.normal.clone()).unwrap_or_else(|| t.goals[0].goal_text())
        })
    };
    assert_eq!(shown("T"), "record {x : N}");
    assert_eq!(shown("record {x : N}"), "record {x : N}");
    // (a later field's type shows the label in parentheses, as any variable under the operator, and that text is read as the same type)
    assert_eq!(shown("D"), "record {x : N; y : P (x)}");
    assert_eq!(
        shown("record {x : N; y : P (x)}"),
        "record {x : N; y : P (x)}"
    );
    // (any other binder so spelled is refused as before)
    let refused = with(
        "data N : Type 0 where\n  z : N\n\ninfixl 6 ◌x◌\n◌x◌ : N → N → N\na x b = a\n\nf : N → N\nf = λ x. z\n",
        |c| {
            format!(
                "{:?}",
                c.decls
                    .iter()
                    .flat_map(|d| &d.errors)
                    .map(|e| e.message.finding().to_string())
                    .collect::<Vec<_>>()
            )
        },
    );
    assert!(refused.contains("cannot be bound here"), "{refused}");
}

/// So too in three places more: a clause or a case that a refusal proposes, which is there to be pasted; a constructor whose spelling two data
/// types share, which its own module writes by the bare word; and an item that is spelled like a part of one of the prelude's operators.
#[test]
fn an_item_spelled_like_a_part_stands_in_parentheses_in_a_proposal_and_where_it_is_shared() {
    const N: &str = "data N : Type 0 where\n  z : N\n\n";
    const OPERATOR: &str = "infixl 6 ◌x◌\n◌x◌ : N → N → N\na x b = a\n\n";
    let said = |text: &str| {
        with(text, |c| {
            (c.stopped
                .iter()
                .chain(c.decls.iter().flat_map(|d| &d.errors)))
            .map(|e| e.message.to_string())
            .collect::<Vec<String>>()
        })
    };
    // the data type's first constructor; the clause and the case that are proposed for it, under the operator and with none
    for (x, [clause, case], [bare_clause, bare_case]) in [
        (
            "x : N → D",
            ["f ((x) _) = …", "(x) _ ↦ …"],
            ["f (x _) = …", "x _ ↦ …"],
        ),
        ("x : D", ["f (x) = …", "(x) ↦ …"], ["f x = …", "x ↦ …"]),
    ] {
        let text = |operator: &str, body: &str| {
            format!("{N}data D : Type 0 where\n  {x}\n  y : D\n\n{operator}f : D → N\n{body}\n")
        };
        for (operator, clause, case) in [(OPERATOR, clause, case), ("", bare_clause, bare_case)] {
            let refused = said(&text(operator, "f y = z"));
            assert!(
                refused.len() == 1 && super::told_to_write_whole(&refused[0]) == [clause],
                "{refused:?}"
            );
            let pasted = format!("f y = z\n{}", clause.replace('…', "z"));
            assert_eq!(said(&text(operator, &pasted)), [""; 0], "{pasted}");
            // (a body that is nothing but `elim d [ ]` is a split of the function's own: what is missing is told as a clause)
            for (cases, told) in [("y ↦ z", case), ("", clause)] {
                let refused = said(&text(operator, &format!("f d = elim d [ {cases} ]")));
                assert!(
                    refused.len() == 1
                        && (super::told_to_write_whole(&refused[0]).iter()).any(|t| t == told),
                    "{refused:?}"
                );
            }
            let pasted = format!("f d = elim d [ y ↦ z | {} ]", case.replace('…', "z"));
            assert_eq!(said(&text(operator, &pasted)), [""; 0], "{pasted}");
        }
    }
    // what stands above `t`; the type of `t` as it is written, which is what the goal and `antt type` show
    let shown = |above: &str, ty: &str| {
        let text = format!("{N}{above}u : {ty}\nu = mk _\n\nt : {ty}\nt = ?h\n");
        with(&text, |c| {
            let refused: Vec<_> = c.decls.iter().flat_map(|d| &d.errors).collect();
            assert!(c.stopped.is_none() && refused.is_empty(), "{refused:?}");
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let stack = antt_terms::StackBudget::UNLIMITED;
            (
                t.goals[0].goal_text(),
                c.type_of("u", stack).expect("admitted"),
            )
        })
    };
    let both = |text: &str| (text.to_string(), text.to_string());
    let shared = "data D : Type 0 where\n  x : D\n\ndata E : Type 0 where\n  x : E\n\n\
                  data P : D → Type 0 where\n  mk : (d : D) → P d\n\n";
    assert_eq!(
        shown(&format!("{shared}{OPERATOR}"), "P (x)"),
        both("P (x)")
    );
    assert_eq!(shown(shared, "P (x)"), both("P x"));
    let not = "data P : N → Type 0 where\n  mk : (n : N) → P n\n\n¬ : N\n¬ = z\n\n";
    assert_eq!(shown(not, "P (¬)"), both("P (¬)"));
}

/// An operator one of whose parts is also a name of the file is printed prefix, and so is a proposed clause: in operator form the word would be refused (spec §2.4, R1).
#[test]
fn an_operator_whose_part_is_a_name_of_the_file_is_printed_prefix() {
    let text = "data N : Type 0 where\n  z : N\n\ninfix 5 big◌\ndata D : Type 0 where\n  big◌ : N → D\n  big : N → D\n\n\
                data P : D → Type 0 where\n  p : (d : D) → P d\n\nu : P (big◌ z)\nu = p (big◌ z)\n\nf : D → N\nf ((big) n) = n\n";
    let (ty, refused) = antt_terms::with_large_stack(move |stack| {
        let c = crate::session::check_file(text, stack);
        let f = c.decls.iter().find(|d| d.name == "f").expect("f");
        (
            c.type_of("u", stack).expect("admitted"),
            f.errors[0].message.to_string(),
        )
    });
    assert_eq!(ty, "P (big◌ z)");
    assert!(refused.contains("f (big◌ _) = "), "{refused}");
}

/// What a refusal proposes is there to be pasted. A function that is spelled like a part of an operator's name stands in parentheses at the head
/// of a proposed clause. No proposed variable takes a field's name that is such a part, also where an `open` line or a `where` block brings the operator. The
/// constructor stands in parentheses there too. And an `elim` with no case is told a path constructor's case with its dimension.
#[test]
fn what_a_refusal_proposes_under_an_operator_is_read_when_pasted() {
    const N: &str = "data N : Type 0 where\n  z : N\n\n";
    const DECLARED: &str = "infixl 6 ◌x◌\n◌x◌ : N → N → N\na x b = a\n\n";
    const OPENED: &str = "record Ops : Type 0 where\n  infixl 6 ◌x◌\n  ◌x◌ : N → N → N\n\nops : Ops\nops = record { ◌x◌ = λ p q. p }\n\n\
                          open ops use ◌x◌\n\n";
    const WHERE: &str = "\n  where\n    infixl 6 ◌x◌\n    ◌x◌ : N → N → N\n    a x b = a";
    let said = |text: &str| {
        with(text, |c| {
            (c.stopped
                .iter()
                .chain(c.decls.iter().flat_map(|d| &d.errors)))
            .map(|e| e.message.to_string())
            .collect::<Vec<String>>()
        })
    };
    // `text` is refused with one message, which says to write `proposed`; `pasted`, the same text with the proposal filled in, is admitted
    let holds = |text: &str, proposed: &str, pasted: &str| {
        let refused = said(text);
        assert!(
            refused.len() == 1
                && (super::told_to_write_whole(&refused[0]).iter()).any(|told| told == proposed),
            "{proposed}: {refused:?}"
        );
        assert_eq!(said(pasted), [""; 0], "{pasted}");
    };
    // (the function's own name)
    let d = "data D : Type 0 where\n  w : D\n  y : D\n\n";
    for (f, head) in [("x", "(x)"), ("¬", "(¬)"), ("g", "g")] {
        // (the operator is declared above, brought by an `open` line, or declared in the first clause's `where` block)
        for (above, block) in [(DECLARED, ""), (OPENED, ""), ("", WHERE)] {
            let text =
                |more: &str| format!("{N}{d}{above}{f} : D → N\n{head} y = z{block}\n{more}");
            holds(
                &text(""),
                &format!("{head} w = …"),
                &text(&format!("{head} w = z\n")),
            );
        }
    }
    // (a field named `x`, and a constructor `x`, below an `open` line that brings `_x_`)
    let fields = "data D : Type 0 where\n  c : (x : N) → D\n  y : D\n\n";
    let cons = "data D : Type 0 where\n  x : N → D\n  y : D\n\n";
    for (data, clause, case) in [
        (fields, "f (c _) = …", "c _ ↦ …"),
        (cons, "f ((x) _) = …", "(x) _ ↦ …"),
    ] {
        let text = |body: &str| format!("{N}{data}{OPENED}f : D → N\n{body}\n");
        let filled = |proposed: &str| proposed.replace('…', "z");
        holds(
            &text("f y = z"),
            clause,
            &text(&format!("f y = z\n{}", filled(clause))),
        );
        let cases = |more: &str| text(&format!("f d = elim d [ y ↦ z{more} ]"));
        holds(&cases(""), case, &cases(&format!(" | {}", filled(case))));
        // (the operator is a `where` block's)
        let text =
            |more: &str| format!("{N}{data}f : D → N\nf d = elim d [ y ↦ z{more} ]{WHERE}\n");
        holds(&text(""), case, &text(&format!(" | {}", filled(case))));
    }
    // (no operator is needed for this one)
    let circle = "data S : Type 0 where\n  b : S\n  l : (i : 𝕀) → S [ i = 0 ↦ b | i = 1 ↦ b ]\n\n";
    let text = |cases: &str| format!("{N}{circle}f : S → N\nf s = elim s [ {cases} ]\n");
    holds(&text("b ↦ z"), "l _ ↦ …", &text("b ↦ z | l _ ↦ z"));
    // (fields come before dimensions, and each dimension has its `_`)
    let square = "data T : Type 0 where\n  b : T\n  \
                  sq : (n : N) (i j : 𝕀) → T [ i = 0 ↦ b | i = 1 ↦ b | j = 0 ↦ b | j = 1 ↦ b ]\n\n";
    let text = |cases: &str| format!("{N}{square}f : T → N\nf t = elim t [ {cases} ]\n");
    holds(
        &text("b ↦ z"),
        "sq n _ _ ↦ …",
        &text("b ↦ z | sq n _ _ ↦ z"),
    );
}

/// A constructor whose spelling two data types of ANOTHER module share is written behind its type, also under an operator that has the word for a part: the bare word
/// that the header brings may be the other type's.
#[test]
fn a_shared_constructor_of_another_module_stays_behind_its_type_under_an_operator() {
    let low = "pub data D : Type 0 where\n  x : D\n\npub data E : Type 0 where\n  x : E\n";
    let app = "from lib.Low use D, E, E.x\n\ndata N : Type 0 where\n  z : N\n\ninfixl 6 ◌x◌\n◌x◌ : N → N → N\na x b = a\n\n\
               data P : D → Type 0 where\n  mk : (d : D) → P d\n\nt : P D.x\nt = ?h\n";
    let goal = antt_terms::with_large_stack(move |stack| {
        let files = [("lib.Low".to_string(), low.to_string())];
        let mut resolve = crate::session::MemoryModules(files.into_iter().collect());
        let options = crate::session::CheckOptions::on(stack);
        let c = crate::session::check_with(app, "lib.App", &mut resolve, options);
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert!(c.stopped.is_none() && t.errors.is_empty(), "{:?}", t.errors);
        t.goals[0].goal_text()
    });
    assert_eq!(goal, "P D.x");
}

/// What a refusal proposes writes an operator in operator form only where that form is read: a fixity for it is in scope, or it is closed and needs none. With no fixity
/// `w + b = ?` is refused when pasted ("no fixity for it is in scope"), and the prefix form is read. So for the function that the clauses define, and for a
/// constructor in a pattern. Met in real text: `◌≟◌`, `_choose_` and three more of the cubical port have no fixity line.
#[test]
fn an_operator_with_no_fixity_in_scope_is_proposed_in_prefix_form() {
    const PRE: &str =
        "data N : Type 0 where\n  z : N\n\ndata D : Type 0 where\n  w : D\n  y : D\n\n";
    let said = |text: &str| {
        with(text, |c| {
            (c.stopped
                .iter()
                .chain(c.decls.iter().flat_map(|d| &d.errors)))
            .map(|e| e.message.to_string())
            .collect::<Vec<String>>()
        })
    };
    // `text("")` is refused with one message, whose proposed clauses are `proposed`; with them filled in after it, the text is admitted
    let holds = |text: &dyn Fn(&str) -> String, proposed: &[&str]| {
        let refused = said(&text(""));
        assert_eq!(refused.len(), 1, "{refused:?}");
        let lines = super::told_to_write_whole(&refused[0]);
        assert_eq!(lines, proposed, "{refused:?}");
        let filled: String = lines.iter().map(|l| l.replace('…', "z") + "\n").collect();
        assert_eq!(said(&text(&filled)), [""; 0], "{filled}");
    };
    // (the function)
    for (fixity, first, proposed) in [
        ("", "◌+◌ y b = z", "◌+◌ w b = …"),
        ("infixl 6 ◌+◌\n", "y + b = z", "w + b = …"),
    ] {
        holds(
            &|more| format!("{PRE}{fixity}◌+◌ : D → D → N\n{first}\n{more}"),
            &[proposed],
        );
    }
    // (a closed operator needs no fixity)
    holds(
        &|more| format!("{PRE}⟦◌⟧ : D → N\n⟦ y ⟧ = z\n{more}"),
        &["⟦ w ⟧ = …"],
    );
    // (a constructor)
    for (fixity, proposed) in [
        ("", "f (◌+´◌ _ _) = …"),
        ("infixl 6 ◌+´◌\n", "f (_ +´ _) = …"),
    ] {
        let data = "data E : Type 0 where\n  ◌+´◌ : D → D → E\n  e : E\n\n";
        holds(
            &|more| format!("{PRE}{fixity}{data}f : E → N\nf e = z\n{more}"),
            &[proposed],
        );
    }
    // (a case of an `elim`)
    let data = "data E : Type 0 where\n  ◌+´◌ : D → D → E\n  e : E\n\n";
    let cases = |more: &str| format!("{PRE}{data}f : E → N\nf x = elim x [ e ↦ z{more} ]\n");
    let refused = said(&cases(""));
    assert!(
        refused.len() == 1 && super::told_to_write_whole(&refused[0]) == ["◌+´◌ _ _ ↦ …"],
        "{refused:?}"
    );
    assert_eq!(said(&cases(" | ◌+´◌ _ _ ↦ z")), [""; 0]);
    // A function of a `mod _` block, a member of a `mutual` block and a `where`-bound function are proposed in prefix form whatever fixity lines there are: the
    // module's list of operators holds none of them. The last is spelled like a top-level operator that has a fixity, which is not its own.
    holds(
        &|more| {
            let more = more.replace('\n', "\n  ");
            format!(
                "{PRE}mod _ (A : Type 0) where\n  infixl 6 ◌+◌\n  ◌+◌ : D → D → N\n  y + b = z\n  {more}\n"
            )
        },
        &["◌+◌ w b = …"],
    );
    holds(
        &|more| {
            let more = more.replace('\n', "\n  ");
            format!(
                "{PRE}mutual\n  data Ev : Type 0 where\n    ez : Ev\n    es : Od → Ev\n  data Od : Type 0 where\n    os : Ev → Od\n\n\
                 infixl 6 ◌+◌\nmutual\n  ◌+◌ : Ev → D → N\n  ez + b = z\n  {more}\n  g : Od → N\n  g (os e) = e + w\n"
            )
        },
        &["◌+◌ (es _) b = …"],
    );
    holds(
        &|more| {
            let more = more.replace('\n', "\n    ");
            format!(
                "{PRE}infixl 6 ◌+◌\n◌+◌ : D → D → N\na + b = z\n\nh : D → N\nh d = z\n  where\n    ◌+◌ : D → D → N\n    ◌+◌ y b = z\n    {more}\n"
            )
        },
        &["◌+◌ w b = …"],
    );
}

/// In a pattern too, something nearer can hide a constructor of its spelling: a parameter of the `mod _` block around a declaration, and, in a case of an `elim`, a
/// `where`-bound function or a `let` around it. `f (c _) = ?` is then refused when pasted ("a constructor was expected"). So a refusal proposes such a constructor of the module's own behind its data type, `D.c`, as a printed term has it.
/// An operator goes the same way, in prefix form. (A constructor that a `use` line brings is written whole, as before:
/// `tests::implicits`, `a_proposed_pattern_names_no_variable_like_a_constructor_that_the_declaration_binds_anew`.)
#[test]
fn a_constructor_that_the_declaration_hides_is_proposed_behind_its_type() {
    const PRE: &str = "data N : Type 0 where\n  z : N\n\ninfixl 6 ◌+´◌\ndata D : Type 0 where\n  c : N → D\n  ◌+´◌ : N → N → D\n  y : D\n\n";
    let said = |text: &str| {
        let text = text.to_string();
        antt_terms::with_large_stack(move |stack| {
            let mut none = MemoryModules(Default::default());
            let c = check_with(&text, "lib.App", &mut none, CheckOptions::on(stack));
            (c.stopped
                .iter()
                .chain(c.decls.iter().flat_map(|d| &d.errors)))
            .map(|e| e.message.to_string())
            .collect::<Vec<String>>()
        })
    };
    // `text(&[])` is refused with one message, which says to write `proposed`, each ending as `ends`; `text` of them, with `with` for each `…`, is admitted
    let filled_with =
        |with: &str, text: &dyn Fn(&[String]) -> String, ends: &str, proposed: &[&str]| {
            let refused = said(&text(&[]));
            assert_eq!(refused.len(), 1, "{refused:?}");
            let lines = super::told_to_write_whole(&refused[0]);
            assert!(lines.iter().all(|l| l.ends_with(ends)), "{refused:?}");
            assert_eq!(lines, proposed, "{refused:?}");
            let filled: Vec<String> = lines.iter().map(|l| l.replace('…', with)).collect();
            assert_eq!(said(&text(&filled)), [""; 0], "{filled:?}");
        };
    let holds = |text: &dyn Fn(&[String]) -> String, ends: &str, proposed: &[&str]| {
        filled_with("z", text, ends, proposed)
    };
    let clauses = |more: &[String]| more.iter().map(|l| format!("  {l}\n")).collect::<String>();
    let cases = |more: &[String]| more.iter().map(|l| format!(" | {l}")).collect::<String>();
    let in_a_block = |block: &'static str| {
        move |more: &[String]| format!("{PRE}{block}\n  f : D → N\n  f y = z\n{}", clauses(more))
    };
    let beside = |block: &'static str| {
        move |more: &[String]| {
            format!(
                "{PRE}f : D → N\nf d = elim d [ y ↦ z{} ]\n{block}",
                cases(more)
            )
        }
    };
    // (nothing hides them)
    let plain = in_a_block("mod _ (k : N) where");
    holds(&plain, " = …", &["f (c _) = …", "f (_ +´ _) = …"]);
    // (parameters of the block)
    let parameters = in_a_block("mod _ (c : N) (◌+´◌ : N → N → N) where");
    holds(
        &parameters,
        " = …",
        &["f (D.c _) = …", "f (D.◌+´◌ _ _) = …"],
    );
    // (a `where`-bound function, in a case of an `elim`)
    let function = beside("  where\n    c : N\n    c = z\n");
    holds(&function, " ↦ …", &["D.c _ ↦ …", "_ +´ _ ↦ …"]);
    // (a `let` around the `elim`: this is why a variable that the declaration binds counts)
    let under_a_let = |more: &[String]| {
        format!(
            "{PRE}f : D → N\nf d = let c : N = z in elim d [ y ↦ z{} ]\n",
            cases(more)
        )
    };
    holds(&under_a_let, " ↦ …", &["D.c _ ↦ …", "_ +´ _ ↦ …"]);
    // (an operator of a `where` block that shares a part with the constructor: the two would be read together)
    let sharer = beside("  where\n    ◌+´◌+´◌ : N → N → N → N\n    ◌+´◌+´◌ p q r = p\n");
    holds(&sharer, " ↦ …", &["c _ ↦ …", "◌+´◌ _ _ ↦ …"]);
    // (so would such an operator that a `let` or a clause's pattern binds around the `elim`)
    for (takes, left, around) in [
        ("", "", "let ◌+´◌+´◌ : N = z in "),
        ("N → ", "◌+´◌+´◌ ", ""),
    ] {
        let under_it = |more: &[String]| {
            let more = cases(more);
            format!("{PRE}f : {takes}D → N\nf {left}d = {around}elim d [ y ↦ z{more} ]\n")
        };
        holds(&under_it, " ↦ …", &["c _ ↦ …", "◌+´◌ _ _ ↦ …"]);
    }
    // (or an earlier pattern of the proposed clause)
    let after_it =
        |more: &[String]| format!("{PRE}f : N → D → N\nf ◌+´◌+´◌ y = z\n{}\n", more.join("\n"));
    holds(
        &after_it,
        " = …",
        &["f ◌+´◌+´◌ (c _) = …", "f ◌+´◌+´◌ (◌+´◌ _ _) = …"],
    );
    // (the function's own operator goes the same way)
    let own = |more: &[String]| {
        format!(
            "{PRE}infixl 6 ◌+◌\n◌+◌ : N → D → N\n◌+◌ ◌+◌+◌ y = z\n{}\n",
            more.join("\n")
        )
    };
    holds(
        &own,
        " = …",
        &["◌+◌ ◌+◌+◌ (c _) = …", "◌+◌ ◌+◌+◌ (_ +´ _) = …"],
    );
    // (A variable that would take an operator's name from a field of another declaration is written `_`: the declaration binds no such operator, so nothing else that is
    // proposed reckons with it. After `◌+´◌+´◌` the pattern `(_ +´ _)` is refused, and after `_c_` the word `c` is read as the part.)
    for field in ["◌+´◌+´◌", "◌c◌"] {
        let after_a_field = |more: &[String]| {
            format!(
                "{PRE}data G : Type 0 where\n  g : ({field} : N) → D → G\n\nf : G → N\nf (g _ y) = z\n{}\n",
                more.join("\n")
            )
        };
        holds(
            &after_a_field,
            " = …",
            &["f (g _ (c _)) = …", "f (g _ (_ +´ _)) = …"],
        );
    }
    // (a constructor of the data type in hand hides another type's)
    let in_a_data_type = |more: &[String]| {
        format!(
            "data N : Type 0 where\n  z : N\n\ndata E : Type 0 where\n  c : E\n  g : N → E\n\n\
             data D (x : E) : Type 0 where\n  c : D x\n  h : elim x as (λ _. Type 0) [ g _ ↦ N{} ] → D x\n",
            cases(more)
        )
    };
    filled_with("N", &in_a_data_type, " ↦ …", &["E.c ↦ …"]);
}

/// The list of the parts of the prelude's operators is what the prelude's text declares.
#[test]
fn the_parts_of_the_preludes_operators_are_those_of_its_text() {
    let code = (crate::session::PRIM_SRC.lines()).map(|l| l.split("--").next().unwrap_or(l));
    let mut parts: Vec<&str> = (code.flat_map(str::split_whitespace))
        .flat_map(crate::elab::parts_of)
        .collect();
    parts.sort_unstable();
    parts.dedup();
    let mut listed = crate::elab::PARTS_OF_THE_PRELUDES_OPERATORS;
    listed.sort_unstable();
    assert_eq!(parts, listed);
}

/// A name that a goal's type shows is reserved before the context's binders are named, and a shadowed binder keeps off it. So it does where the names stand in marks, in
/// which a suffix stands inside the marks: beside a definition `a_b3` the outer `a_b` is shown as its like `x` is beside `x3`.
#[test]
fn a_shadowed_binder_in_marks_keeps_off_a_name_that_the_goal_shows() {
    let shown = |x: &str, x3: &str| {
        let src = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n\ndata Vc : ℕ → Type 0 where\n  vc : (n : ℕ) → Vc n\n\n\
             abbrev {x3} : ℕ\n{x3} = zero\n\n\
             abbrev g : ({x} : ℕ) → Vc {x} → ({x} : ℕ) → Vc {x3} → ℕ\ng = λ {x}. λ q. λ {x}. λ r. ?\n"
        );
        with(&src, |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let d = c.decls.iter().find(|d| d.name == "g").expect("declared");
            crate::report::context_lines(&d.goals[0])
        })
    };
    let plain = shown("x", "x3");
    assert!(plain.iter().any(|l| l == "q : Vc x4"), "{plain:#?}");
    let in_marks = shown("a_b", "a_b3");
    assert!(in_marks.iter().any(|l| l == "q : Vc a_b4"), "{in_marks:#?}");
    assert!(in_marks.iter().any(|l| l == "r : Vc a_b3"), "{in_marks:#?}");
}

/// The fourth binder `x_` of a nest is not shown as `x_3`, which is how a text writes another name: not among a goal's variables, and not
/// in a term, where the binder took that variable's place when the print was pasted.
#[test]
fn a_shadowed_binder_that_ends_with_a_hole_keeps_off_the_atom_of_its_characters() {
    let src = format!(
        "{PRE}
data P : ℕ → ℕ → ℕ → ℕ → ℕ → Type 0 where

data Q : (ℕ → ℕ → ℕ → ℕ → Type 0) → Type 1 where

outermost : (a b c d e : ℕ) → P a b c d e
outermost x_3 = λ x◌. λ x◌. λ x◌. λ x◌. ?

innermost : (a b c d e : ℕ) → P a b c d e
innermost = λ x◌. λ x◌. λ x◌. λ x◌. λ x_3. ?

written : (x_3 : ℕ) → Q (λ x◌. λ x◌. λ x◌. λ x◌. P x_3 x◌ 0 0 0)
written x_3 = ?

pasted : (x_3 : ℕ) → Q (λ a b c d. P x_3 d 0 0 0) → Q (λ x◌ x◌' x◌'' x◌'3. P x_3 x◌'3 0 0 0)
pasted x_3 q = q
"
    );
    with(&src, |c| {
        let decl = |name: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
            d
        };
        let goal = |name: &str| &decl(name).goals[0].goal.as_ref().expect("a type").glued;
        assert_eq!(goal("outermost"), "P x_3 x◌' x◌'' x◌'3 x◌");
        assert_eq!(goal("innermost"), "P x◌' x◌'' x◌'3 x◌ x_3");
        assert_eq!(goal("written"), "Q (λ x◌ x◌' x◌'' x◌'3. P x_3 x◌'3 0 0 0)");
        decl("pasted");
    });
}

/// A comparison that waited names a variable `x` as the text does, also where the components of a pair that the match has opened stand before it.
#[test]
fn a_written_x_keeps_its_name_behind_the_components_of_a_pair() {
    let src = include_str!(
        "../../../../fixtures/surface/reject/clauses/AProjectionReadOffACallWaitsForItsColumn.antt"
    );
    with(src, |c| {
        let said = mismatch(c, "f");
        assert!(said.contains("`fstP (mk (suc a) (x, y))`"), "{said}");
    });
}

/// A recursive call that names a `let` is shown only where that `let` stands: not at another binder of its level, name and type, and not at another term in its stead.
/// One that was read under a face is shown only where the face holds.
#[test]
fn a_call_is_shown_only_where_its_lets_and_its_face_stand() {
    let src = format!(
        "{PRE}
g : ℕ → (ℕ → ℕ) → ℕ
g a b = a

beside : ℕ → ℕ → ℕ
beside k zero = k
beside k (suc n) = let r : ℕ = beside k n in g (let j : ℕ = k in beside j n) (λ j. let h : Tg r = j in k)

past : ℕ → ℕ → ℕ → ℕ
past a zero = λ k. k
past a (suc n) = λ k. let r : ℕ → ℕ = λ y. past a n y in g (let j : ℕ = a in past j n j) (let h : Tg (r k) = k in r)

under : ℕ → ℕ → ℕ
under k zero = k
under k (suc n) = let j : ℕ = k in let h : Tg (under j n) = k in k

faced : 𝕀 → ℕ → ℕ
faced a zero = zero
faced a (suc n) = let r : ℕ = faced 0 n in hcom 0 1 r [ a = 0 ↦ j. faced a n | a = 1 ↦ j. let h : Tg r = n in r ]
"
    );
    with(&src, |c| {
        for (name, call) in [
            ("beside", "`Tg (beside k n)`"),
            ("past", "`Tg (past a n k)`"),
            ("under", "`Tg (under j n)`"),
            ("faced", "`Tg (faced 0 n)`"),
        ] {
            let said = mismatch(c, name);
            assert!(said.contains(call), "{said}");
        }
    });
}

/// A refusal in lines shows a term whole, also behind a name that ends in a backtick.
#[test]
fn a_backtick_in_a_name_costs_a_refusal_no_comma() {
    let long = "a".repeat(90);
    let tuple = format!("({long}, b`, {long}, {long})");
    let src = format!(
        "{PRE}
data Q (t : ℕ × ℕ × ℕ × ℕ) : Type 0 where

f : ({long} b` : ℕ) → Q {tuple} → ℕ
f {long} b` q = q
"
    );
    with(&src, move |c| {
        let lines = c.decls.last().expect("f").errors[0].lines(0);
        assert!(lines.iter().any(|it| it.contains(&tuple)), "{lines:#?}");
    });
}

/// A binder that is primed off an item does not take the name of another binder that no text can write.
#[test]
fn a_prime_does_not_take_another_binders_name() {
    let src = format!(
        "{PRE}
x : ℕ
x = zero

w : {{x x' : ℕ}} → Tg x → Tg x' → Tg x'
w p q = p
"
    );
    let c = beside("", &src, "w");
    assert!(
        c.contains("expected type `Tg x'`, but this has type `Tg x''`"),
        "{c}"
    );
    // (nor the signature's name of one that the clause renames, at once or in a refusal that comes late)
    let renamed = src.replace("w p q", "w {x' = b} p q");
    let c = beside("", &renamed, "w");
    assert!(c.contains("this has type `Tg x''`"), "{c}");
    let field = format!(
        "{src}\ndata V : Type 0 where\n  v : {{x x' : ℕ}} → Tg x → Tg x' → V\n\nu : V → ℕ\nu (v {{x' = b}} p q) = p\n"
    );
    let c = beside("", &field, "u");
    assert!(c.contains("this has type `Tg x''`"), "{c}");
    let late = renamed.replace("= p\n", "= let r : Tg _ = p in (λ (s : Tg b). s) r\n");
    let c = beside("", &late, "w");
    assert!(c.contains("x''") && !c.contains("x'`"), "{c}");
}

/// A variable that no text can write is not shown by the name that a signature gives to another argument: pasted, that name is told to be the argument.
#[test]
fn an_unnamed_variable_keeps_off_the_name_of_another_argument() {
    const V: &str = "
data V : ℕ → Type 0 where
  nil : V zero
  cons : {n : ℕ} → V n → V (suc n)
  same : {n : ℕ} → Tg n → V n

ap : ((n : ℕ) → Tg n → ℕ) → ℕ
ap g = zero
";
    let unnamed = |text: &str| {
        with(&format!("{PRE}{V}\n{text}"), |c| {
            let goal = &c.decls.last().expect("a declaration").goals[0];
            let out = goal.context.iter().filter(|e| !e.in_scope);
            out.map(|e| &*e.name).collect::<Vec<_>>().join(" ")
        })
    };
    let rest = "f _ = zero\n";
    for (text, shown) in [
        // (the argument is matched, is the field itself, is renamed, or is bound after the field)
        (format!("f : {{n : ℕ}} → V n → ℕ\nf (cons v) = ?\n{rest}"), "n'"),
        (format!("f : {{n : ℕ}} → V n → ℕ\nf (same t) = ?\n{rest}"), "n"),
        ("f : (n : ℕ) → V zero → V n → ℕ\nf b nil (same t) = ?\nf _ _ _ = zero\n".into(), ""),
        ("f : (n m : ℕ) → V m → ℕ\nf b _ (cons v) = ?\nf _ _ _ = zero\n".into(), "n'"),
        ("f : {n : ℕ} → Tg n → ℕ\nf {n = b} t = ap (λ _ e. ?)\n".into(), "n'"),
        ("f : {n : ℕ} → Tg n → ℕ\nf = λ {n = b} t. ap (λ _ e. ?)\n".into(), "n'"),
        ("f : (m : ℕ) → V m → {n : ℕ} → Tg n → ℕ\nf _ (cons v) t = ?\nf _ _ _ = zero\n".into(), "n' n"),
        ("f : (m : ℕ) → V m → {n : ℕ} → Tg n → ℕ\nf _ (cons v) = λ t. ?\nf _ _ = λ t. zero\n".into(), "n' n"),
        // (a record field's binder, and one of a type that unfolds, is no argument)
        ("record M : Type 0 where\n  map : {n : ℕ} → Tg n → ℕ\n\nf : {n : ℕ} → Tg n → M\nf t = record { map = λ e. ? }\n".into(), "n n'"),
        ("abbrev T : ℕ → Type 0\nT k = (n : ℕ) → Tg n → Tg k → ℕ\n\nf : {n : ℕ} → Tg n → T n\nf t _ a b = ?\n".into(), "n n'"),
        // (of two signatures the inner one's)
        ("f : {n : ℕ} → Tg n → ℕ\nf t = g t\n  where\n    g : {n : ℕ} → Tg n → ℕ\n    g u = ?\n".into(), "n' n"),
        ("f : {n : ℕ} → V n → ℕ\nf t = g t\n  where\n    g : {n : ℕ} → V n → ℕ\n    g (same u) = ?\n    g _ = zero\n".into(), "n' n"),
        // (nor by a name that a `*` would bring, from the opened record or from one that it opens)
        ("record A : Type 0 where\n  n : ℕ\n\nrecord B : Type 0 where\n  a : A\n  open a use *\n  t : Tg (ap (λ _ e. ?))\n".into(), "n'"),
        ("record A : Type 0 where\n  n : ℕ\n\nrecord B : Type 0 where\n  a : A\n  open a use *\n\nrecord C : Type 0 where\n  b : B\n  open b use *\n  t : Tg (ap (λ _ e. ?))\n".into(), "n'"),
    ] {
        assert_eq!(unnamed(&text), shown, "{text}");
    }
    // (so too in a refusal, at once or late, and at a blank)
    let f = "f : {n : ℕ} → V n → V n\nf (cons v) = BODY\nf w = w\n";
    for body in ["v", "let r : V _ = v in (λ (s : V (suc _)). s) r"] {
        let c = beside("", &format!("{PRE}{V}\n{}", f.replace("BODY", body)), "f");
        assert!(
            c.contains("n'") && !c.contains(" n`") && !c.contains(" n)"),
            "{c}"
        );
    }
    // (a clause of names that the compiler of matches takes, and does not split)
    let g = "f : {n : ℕ} → Tg n → ℕ\nf t = zero\n  where\n    g : {n : ℕ} → Tg n → ℕ\n    g u = let r : Tg zero = u in g u\n";
    let c = beside("", &format!("{PRE}{V}\n{g}"), "f");
    assert!(c.contains("this has type `Tg n`"), "{c}");
    let blank = format!(
        "{PRE}{V}\n{}",
        f.replace("BODY", "(λ (s : Tg _). cons v) _")
    );
    with(&blank, |c| {
        let o = &c.decls.last().expect("f").obligations[0];
        assert!(o.ty.glued.starts_with("(n' : ℕ)"), "{}", o.ty.glued);
    });
}

/// A projection from a variable that no text can write is not written as a path, and the variable is primed off a tactic of the prelude: the print would be read as that path or call.
#[test]
fn an_unnamed_variable_keeps_off_a_paths_beginning_and_a_tactic() {
    const LOW: &str =
        "pub record Pt : Type 1 where\n  pub x : Type 0\n\npub data B (p : Pt) : Type 0 where\n";
    for (name, shown) in [
        ("lib", "`(lib).x`"),
        ("Low", "`(Low).x`"),
        ("search", "`search'.x`"),
        ("p", "`p.x`"),
    ] {
        let app = format!(
            "use lib.Low\nfrom lib.Low use Pt, B\n\nf : {{{name} : Pt}} → B {name} → {name}.x\nf v = v\n"
        );
        let said = beside(LOW, &app, "f");
        assert!(said.contains(shown), "{said}");
    }
    // (a library with which a `use` line begins)
    for root in ["", "package."] {
        let said = antt_terms::with_large_stack(move |stack| {
            let mut low = MemoryModules([("far.Low".into(), LOW.into())].into_iter().collect());
            let app = format!(
                "from {root}far.Low use Pt, B\n\nf : {{far : Pt}} → B far → far.x\nf v = v\n"
            );
            let c = check_with(&app, "lib.App", &mut low, CheckOptions::on(stack));
            c.decls[0].errors[0].message.finding()
        });
        assert!(said.contains("`(far).x`"), "{said}");
    }
    let blank = "record Pt : Type 1 where\n  x : Type 0\n\ndata B (p : Pt) : Type 0 where\n\n\
                 k : (p : Pt) → B p → p.x → Pt\nk p b a = p\n\nf : {Prim : Pt} → B Prim → Pt\nf v = k _ v _\n";
    with(blank, |c| {
        let open = &c.decls.last().expect("f").obligations[0];
        assert_eq!(open.decided_by[0].slot_type.glued, "(Prim).x");
    });
}

#[test]
fn the_let_of_a_pattern_under_a_lambda_is_printed_and_reads_back() {
    let decl =
        "\nt : (Q : (ℕ × ℕ → ℕ) → Type 0) → Q (λ p. let (a, b) = p in b) → ℕ\nt Q x = zero\n";
    let shown = with(&format!("{PRE}{decl}"), |c| {
        (c.type_of("t", antt_terms::StackBudget::UNLIMITED)).expect("admitted")
    });
    let back = format!("{PRE}{decl}\nback : {shown}\nback = t\n");
    with(&back, move |c| {
        let refused = c.decls.iter().flat_map(|d| &d.errors).next();
        assert!(c.stopped.is_none() && refused.is_none(), "{shown}");
    });
}
