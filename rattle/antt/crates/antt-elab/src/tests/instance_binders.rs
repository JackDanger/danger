// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The binder `⦃x : A⦄` and what is written for it (spec §4.11): what is refused and in which words, what is printed, and what a checked file keeps.
//! (What is admitted: `fixtures/surface/accept/core/InstanceArgumentsAreGivenInTheirBrackets.antt`.)

use super::matter_term::{check, short};
use crate::session::{Cache, CheckOptions, MemoryModules, ModuleOrigin, Status, check_modules};

const PRE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub record Pointed (A : Type 0) : Type 0 where
  pub point : A

abbrev pub at_zero : Pointed ℕ
at_zero = record { point = zero }

pub f : {A : Type 0} ⦃o : Pointed A⦄ → A → A
f a = a

pub data Over ⦃o : Pointed ℕ⦄ : Type 0 where
  over : Over

pub data Box : Type 0 where
  box : ⦃o : Pointed ℕ⦄ → ℕ → Box

";

/// Each row: a text after [`PRE`], which ends in `t`; the matter of `t`'s first error, or of the error that stops the file; its words, whole.
#[test]
fn what_is_refused_has_its_fields_and_its_words() {
    let mut wrong = Vec::new();
    for (text, matter, words) in [
        (
            "t : ℕ\nt = f {o = at_zero} zero\n",
            r#"{"binder":"⦃o⦄","binds":false,"code":"in-other-brackets"}"#,
            "`o` is an instance argument, and goes in the brackets of its binder; write `⦃o = …⦄`",
        ),
        (
            "t : {A : Type 0} → A → A\nt ⦃A⦄ a = a\n",
            r#"{"binder":"A","binds":true,"code":"in-other-brackets"}"#,
            "`A` is no instance argument, and goes in the brackets of its binder; write `{A}` or `{A = …}`",
        ),
        (
            "t : ℕ\nt = f ⦃p = at_zero⦄ zero\n",
            r#"{"code":"no-implicit-argument-of-that-name","expected":["A","⦃o⦄"],"given":"⦃p⦄","names_a_field":false,"the_block_gives_it":false}"#,
            "`⦃p = …⦄`: no implicit argument `p` is expected here, only `{A}`, `⦃o⦄`",
        ),
        (
            "t : {A : Type 0} ⦃o : Pointed A⦄ → A → A\nt ⦃p⦄ a = a\n",
            r#"{"code":"pattern-names-no-implicit","here":["A","⦃o⦄"],"nth":3,"of":"t","written":"⦃p⦄"}"#,
            "`⦃p⦄`: the signature has no implicit `p` at this position; name one of the implicit arguments that the signature has at this position: `{A}`, `⦃o⦄`",
        ),
        (
            "t : ⦃o : Pointed ℕ⦄ → ℕ → ℕ\nt ⦃o⦄ ⦃o = p⦄ a = a\n",
            r#"{"before_the_next_explicit":true,"code":"implicit-named-again","implicit":"⦃o⦄","in_the_match":null,"of":"t"}"#,
            "`⦃o = …⦄`: a pattern before this one already names `t`'s implicit `⦃o⦄`, and `t` has no further `⦃o⦄` before its next explicit argument; remove this pattern, or write it in place of the earlier one",
        ),
        (
            "t : ⦃o : Pointed ℕ⦄ → ℕ → ℕ\nt = λ ⦃p⦄ n. n\n",
            r#"{"code":"names-no-implicit-of-the-signature","here":["⦃o⦄"],"written":"⦃p⦄"}"#,
            "`⦃p⦄` names no implicit argument of the signature at this position; the implicit(s) here: `⦃o⦄` (an instance binder stands where its `⦃…⦄` does in the signature, under the signature's name, or `⦃x = y⦄` to rename)",
        ),
        (
            "t : (⦃o : Pointed ℕ⦄ → ℕ) → ℕ\nt g = zero\n",
            r#"{"binder":"⦃o⦄","code":"implicit-binder-inside-a-type"}"#,
            "an instance binder `⦃x : A⦄` may stand only in the leading telescope of a declared type — the signature of a definition, a `where` function or a constructor, the type of a declared record's field — or among the parameters of `data`, `record` or `mod _`, or the indices of `data`; inside another type write `(x : A)` (implicitness is not part of a type)",
        ),
        (
            "t : ℕ\nt = f ⦃at_zero⦄ zero\n",
            r#"{"code":"instance-argument-with-no-value"}"#,
            "an instance argument is given by its binder's name: write `⦃x = e⦄`",
        ),
        (
            "t : Type 0\nt = Over ⦃o : Pointed ℕ⦄\n",
            r#"{"code":"instance-binder-inside-an-expression"}"#,
            "an instance binder `⦃x : A⦄` can only begin a function type, `⦃x : A⦄ → B`; inside an expression `⦃x = e⦄` gives an instance argument by name",
        ),
        (
            "t : ℕ\nt = f ⦃⦄ zero\n",
            r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-in-instance-brackets"},"found":{"form":"right-instance-bracket"}}"#,
            "expected a name (an instance argument has one, used or not): `⦃x : A⦄` binds it, `⦃x = e⦄` gives it, and a pattern or a λ takes it by `⦃x⦄` or `⦃x = y⦄`, found `⦄`",
        ),
    ] {
        let src = format!("{PRE}{text}");
        let c = check(src.clone());
        let of_t = |c: &crate::session::Checked| c.decls.last()?.errors.first().cloned();
        let e = (c.stopped.clone().or_else(|| of_t(&c))).expect("a refusal");
        let found = (short(&e, &src).to_string(), e.message.to_string());
        if (&*found.0, &*found.1) != (matter, words) {
            wrong.push(format!("{text}{}\n{}\n", found.0, found.1));
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// A sentence that tells how to bind or where to move an instance argument writes its brackets.
#[test]
fn advice_writes_the_brackets_of_the_binder() {
    for (text, part) in [
        (
            "t : ⦃o : Pointed ℕ⦄ → ℕ\nt = o.point\n",
            "bind it on the left of the clause, `t ⦃o = o⦄ … = …`",
        ),
        (
            "t : ⦃o : Pointed ℕ⦄ → ℕ → ℕ\nt = λ n ⦃o⦄. n\n",
            "exactly where its `⦃…⦄` stands in the signature",
        ),
        (
            "t : Box → ℕ\nt (box ⦃p⦄ n) = n\n",
            "`box` has no implicit field called `p`; name one of its implicit fields: `⦃o⦄`",
        ),
        (
            "t : ℕ → ℕ\nt (suc ⦃p⦄ n) = n\nt zero = zero\n",
            "it has no implicit field at all; take the pattern for `p` out",
        ),
        (
            "t : Box → ℕ\nt (box n ⦃o⦄) = n\n",
            "`⦃o = …⦄` is written too late",
        ),
        ("t : ⦃n : ℕ⦄ → ℕ\nt ⦃n = zero⦄ = zero\n", "t ⦃n = suc"),
    ] {
        let c = check(format!("{PRE}{text}"));
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        assert!(said.contains(part), "{said}");
    }
}

/// One that is left out at a type with a hole waits for the hole, and the edit has its brackets.
#[test]
fn an_omitted_instance_argument_waits_with_its_edit() {
    let text = "data In (A : Type 0) : Type 0 where\n  put : ⦃o : Pointed A⦄ → In A\n\n\
                g : (A : Type 0) ⦃o : Pointed A⦄ → ℕ\ng A = zero\n\nh : (A : Type 0) → In A → ℕ\nh A i = zero\n\n";
    for (t, what, edit) in [
        (
            "t : ℕ\nt = g ?\n",
            "the implicit argument ⦃o⦄ of `g`",
            "g … ⦃o = ▢⦄",
        ),
        (
            "t : ℕ\nt = h ? put\n",
            "the implicit field ⦃o⦄ of constructor `put`",
            "(put ⦃o = ▢⦄)",
        ),
    ] {
        let c = check(format!("{PRE}{text}{t}"));
        let t = c.decls.last().expect("t");
        let [owed] = &t.goals[0].decides[..] else {
            panic!("{:?} {:?}", t.errors, t.obligations)
        };
        assert_eq!(t.status, Status::HasHoles);
        assert_eq!(owed.origin.describe, what);
        assert_eq!(owed.decided_by[0].edit, edit);
    }
}

/// A declared type, a goal and its context are printed with the brackets, and an instance argument is written.
#[test]
fn a_print_has_the_brackets() {
    let text = "record Has : Type 1 where\n  get : {A : Type 0} ⦃o : Pointed A⦄ → A → A\n\n\
                Is : ℕ → Box → Type 0\nIs n b = ℕ\n\n\
                t : (n : ℕ) (h : Has) → Over ⦃o = at_zero⦄ → Is (f ⦃o = at_zero⦄ n) (box ⦃o = at_zero⦄ n)\nt n h x = ?\n\n\
                u : ℕ → ⦃o : Pointed ℕ⦄ → ℕ\nu = ?\n\n\
                Same : ⦃A : Type 0⦄ → A → A → Type 0\nSame a b = ℕ\n\n\
                v : (n : ℕ) → Same ⦃A = ℕ⦄ zero n\nv n = ?\n";
    let c = check(format!("{PRE}{text}"));
    for (name, ty) in [
        ("f", "{A : Type 0} → ⦃o : Pointed A⦄ → A → A"),
        ("Has.get", "Has → {A : Type 0} → ⦃o : Pointed A⦄ → A → A"),
    ] {
        assert_eq!(c.ty(name).as_deref(), Some(ty));
    }
    let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
    let goal = &of("t").goals[0];
    let stated = "Is (f ⦃o = at_zero⦄ n) (box ⦃o = at_zero⦄ n)  (unfolded";
    assert!(goal.goal_text().starts_with(stated), "{}", goal.goal_text());
    // (also where the arguments beside it would tell an implicit one)
    assert_eq!(of("v").goals[0].goal_text(), "Same ⦃A = ℕ⦄ 0 n");
    let context = goal.context_text();
    assert!(context.contains("x : Over ⦃o = at_zero⦄"), "{context}");
    let get = &goal.records[0].fields[0];
    assert_eq!(
        crate::report::implicit_arguments(&get.implicit).as_deref(),
        Some("implicit: {A} ⦃o⦄")
    );
    let noted = format!("{:?}", of("u").noted);
    assert!(noted.contains("or writes `⦃o⦄` at its place"), "{noted}");
}

/// A checked file keeps the kind of each position, and a user of a binder whose brackets have changed is checked again.
#[test]
fn a_checked_file_keeps_the_kind() {
    let dir = std::env::temp_dir().join(format!("antt-instance-rows-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    // whether `Base` came from its file, and whether `Top` is admitted
    let run = |base: &str, top: &str| {
        let top = format!("from Base use ℕ, zero, At, at, g\n\nt : ℕ\nt = {top}\n");
        let files = [("Base", base.to_string()), ("Top", top)].map(|(m, text)| (m.into(), text));
        let cache = Cache {
            dir: dir.clone(),
            threads: 0,
        };
        antt_terms::with_large_stack(move |stack| {
            let options = CheckOptions {
                cache: Some(cache),
                ..CheckOptions::on(stack)
            };
            let mut modules = MemoryModules(files.into_iter().collect());
            let c = check_modules(&["Top".to_string()], &mut modules, options).expect("opens");
            let base = &c.module("Base").expect("reported").origin;
            (matches!(base, ModuleOrigin::Artifact { .. }), c.accepted())
        })
    };
    let base = |binder: &str| {
        format!(
            "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data At : ℕ → Type 0 where\n  at : At zero\n\npub g : {binder} → At n → ℕ\ng a = zero\n"
        )
    };
    let (instance, implicit) = (base("⦃n : ℕ⦄"), base("{n : ℕ}"));
    assert_eq!(run(&instance, "g ⦃n = zero⦄ at"), (false, true));
    assert_eq!(run(&instance, "g {n = zero} at"), (true, false));
    assert_eq!(run(&instance, "g ⦃n = zero⦄ at"), (true, true));
    assert_eq!(run(&implicit, "g ⦃n = zero⦄ at"), (false, false));
    assert_eq!(run(&implicit, "g {n = zero} at"), (true, true));
    let _ = std::fs::remove_dir_all(&dir);
}
