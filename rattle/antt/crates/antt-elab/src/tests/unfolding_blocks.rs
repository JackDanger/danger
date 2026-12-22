// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `mutual` block of functions unfolds as a whole (spec §4.14): one symbol, every member sealed under it, what is
//! said of bodies said of the block.

use crate::session::{Checked, Fault, FaultAt, Status, check_file, check_file_with_fault};
use antt_terms::globals::DefBody;
use antt_terms::syntax::Tm;

/// ℕ, paths with `refl`, the two sorts `E` and `O` of one mutual signature, and an abstract `double`.
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\nmutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\ndouble : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n";

/// `{marks}mutual`, then `line`, then two functions `{p}E` and `{p}O` that call each other.
fn block(marks: &str, line: &str, p: &str) -> String {
    format!(
        "{marks}mutual\n{line}  {p}E : E → ℕ\n  {p}E ez = zero\n  {p}E (es o) = suc ({p}O o)\n  {p}O : O → ℕ\n  {p}O (os e) = suc ({p}E e)\n"
    )
}

fn run(text: String) -> Checked {
    antt_terms::with_large_stack(move |_| {
        check_file(&format!("{PRE}{text}"), antt_terms::StackBudget::UNLIMITED)
    })
}

/// The declarations that are not admitted, each with its first error's words.
fn refused(c: &Checked) -> Vec<(String, String)> {
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
        .map(|d| {
            let words = d.errors.first().map(|e| e.message.finding());
            (d.name.clone(), words.unwrap_or_default())
        })
        .collect()
}

/// The kernel gets ONE symbol for the block, named after all its functions and bounded by what the block's line names. Each function is a
/// sealed constant whose face is that symbol, over a definition of its own that holds its body.
#[test]
fn a_block_has_one_symbol_and_each_function_is_sealed_under_it() {
    let c = run(block("", "  unfolding double\n", "d"));
    assert_eq!(refused(&c), []);
    let (g, ts) = (&c.globals, c.globals.terms());
    let item = |n: &str| g.lookup(&super::own(n)).unwrap_or_else(|| panic!("no {n}"));
    let symbol = item("@{dE,dO}");
    let DefBody::Symbol(bound) = g.def(symbol).expect("admitted").body else {
        panic!("no symbol")
    };
    assert_eq!(ts.get(bound), Tm::CofSym(item("@{double}")));
    for f in ["dE", "dO"] {
        let sealed = g.def(item(f)).expect("admitted");
        assert_eq!(sealed.body, DefBody::Sealed, "{f}");
        let Tm::SubTy(_, face, _) = ts.get(sealed.ty) else {
            panic!("{f} has no face")
        };
        assert_eq!(ts.get(face), Tm::CofSym(symbol), "{f}");
        assert!(g.def(item(&format!("{f}.@unfolding"))).is_some());
        assert!(
            g.lookup(&super::own(&format!("@{{{f}}}"))).is_none(),
            "{f} has a symbol of its own"
        );
    }
}

/// To name either function on a line unfolds both, and what the block's own line names. With no line a function is stuck, and the refusal
/// names the whole block.
#[test]
fn to_name_one_function_unfolds_the_block() {
    let lemma =
        |name: &str, line: &str, claim: &str| format!("{name} : {claim}\n{line}{name} = refl\n");
    let d = block("", "  unfolding double\n", "d");
    let c = run(format!(
        "{d}{}{}{}{}",
        lemma("by-e", "unfolding dE\n", "dO (os ez) ≡ suc zero"),
        lemma("by-o", "unfolding dO\n", "dE (es (os ez)) ≡ suc (suc zero)"),
        lemma(
            "through",
            "unfolding dO\n",
            "double (suc zero) ≡ suc (suc zero)"
        ),
        lemma("stuck", "", "dE ez ≡ zero"),
    ));
    let refused = refused(&c);
    let [(name, words)] = &refused[..] else {
        panic!("{refused:?}")
    };
    assert_eq!(name, "stuck");
    assert!(
        words.contains("`dE` (which belongs to the `mutual` block of `dE` and `dO`"),
        "{words}"
    );
}

/// Only a function of the block is said to belong to it. An `abbrev` whose line names a block's function has the block's symbol for its
/// face, and is no member.
#[test]
fn what_merely_unfolds_a_block_is_not_said_to_belong_to_it() {
    let c = run(format!(
        "{}abbrev k : ℕ\nunfolding dE\nk = dE ez\n\nstuck : k ≡ zero\nstuck = refl\n",
        block("", "", "d")
    ));
    let refused = refused(&c);
    let [(name, words)] = &refused[..] else {
        panic!("{refused:?}")
    };
    assert_eq!(name, "stuck");
    assert!(words.contains("`k` does not unfold here"), "{words}");
    assert!(!words.contains("belongs to"), "{words}");
}

/// `abbrev mutual`: no symbol. With no line the functions are ordinary definitions; with one they unfold exactly where what it names does.
#[test]
fn an_abbreviation_block_has_no_symbol() {
    let c = run(format!(
        "{}{}plain : aE (es (os ez)) ≡ suc (suc zero)\nplain = refl\n\
         with : bE (es (os ez)) ≡ suc (suc zero)\nunfolding double\nwith = refl\n\
         without : bE (es (os ez)) ≡ suc (suc zero)\nwithout = refl\n",
        block("abbrev ", "", "a"),
        block("abbrev ", "  unfolding double\n", "b"),
    ));
    let names: Vec<String> = refused(&c).into_iter().map(|r| r.0).collect();
    assert_eq!(names, ["without"]);
    let g = &c.globals;
    let body = |n: &str| &g.def(g.lookup(&super::own(n)).expect(n)).expect(n).body;
    assert!(
        matches!(body("aE"), DefBody::Checked(_)),
        "{:?}",
        body("aE")
    );
    assert_eq!(*body("bE"), DefBody::Sealed);
    for s in ["@{aE,aO}", "@{bE,bO}"] {
        assert!(g.lookup(&super::own(s)).is_none(), "{s}");
    }
}

/// What is said of bodies is said of the block, once, at its head. Each misplacement is refused in words, on a function of the block, and the
/// file goes on.
#[test]
fn a_mark_or_a_line_in_the_wrong_place_is_refused() {
    let member = |mark: &str, under: &str| {
        block("", "", "x").replace("  xE : E → ℕ\n", &format!("  {mark}xE : E → ℕ\n{under}"))
    };
    let data = |marks: &str, line: &str| {
        format!(
            "{marks}mutual\n{line}  data xE : Type 0 where\n    p : xE\n    q : Q → xE\n  data Q : Type 0 where\n    r : xE → Q\n"
        )
    };
    let late = block("", "", "x").replace("  xO : O → ℕ\n", "  unfolding double\n  xO : O → ℕ\n");
    for (text, words) in [
        (
            member("unfoldable ", ""),
            "`unfoldable` stands on the block (`unfoldable mutual`) and not on a member",
        ),
        (
            member("abbrev ", ""),
            "`abbrev` stands on the block (`abbrev mutual`) and not on a member",
        ),
        (
            member("", "  unfolding double\n"),
            "it has one `unfolding` line, which comes first inside the block",
        ),
        (
            late,
            "it has one `unfolding` line, which comes first inside the block",
        ),
        (
            data("unfoldable ", ""),
            "holds only data types, which have no body to unfold: remove `unfoldable`",
        ),
        (
            data("abbrev ", ""),
            "holds only data types, which have no body to unfold: remove `abbrev`",
        ),
        (
            data("", "  unfolding double\n"),
            "holds only data types, which have no body to unfold: remove `unfolding`",
        ),
        (
            block("", "  unfolding xO\n", "x"),
            "`xO` is a function of the `mutual` block that this line belongs to",
        ),
        (
            block("unfoldable abbrev ", "", "x"),
            "it unfolds everywhere already and `unfoldable` has nothing to allow",
        ),
    ] {
        let c = run(format!("{text}after : ℕ\nafter = zero\n"));
        let refused = refused(&c);
        assert_eq!(refused.len(), 2, "{text}: {refused:?}");
        assert_eq!(refused[0].0, "xE", "{text}: {refused:?}");
        assert!(refused[0].1.contains(words), "{text}: {refused:?}");
    }
}

/// A block of data types AND functions is refused whole, as ever, whatever stands at its head; the file goes on.
#[test]
fn a_mixed_block_is_refused_in_words_whatever_its_marks() {
    for (marks, line) in [
        ("", ""),
        ("unfoldable ", ""),
        ("abbrev ", ""),
        ("", "  unfolding double\n"),
    ] {
        let c = run(format!(
            "{marks}mutual\n{line}  data P : Type 0 where\n    p : P\n  f : P → ℕ\n  f p = zero\nafter : ℕ\nafter = zero\n"
        ));
        let names: Vec<String> = refused(&c).into_iter().map(|r| r.0).collect();
        assert_eq!(names, ["P", "f"], "{marks}{line}");
    }
}

/// The block is one unit: if the kernel refuses its second function, the symbol and the first function's two items go too.
#[test]
fn a_block_that_the_kernel_refuses_leaves_nothing() {
    let held = |fault: bool| {
        antt_terms::with_large_stack(move |stack| {
            let text = format!("{PRE}{}", block("", "", "d"));
            let c = match fault {
                false => check_file(&text, stack),
                true => check_file_with_fault(
                    &text,
                    crate::session::CheckOptions::on(stack),
                    Fault {
                        declaration: "dO".to_string(),
                        at: FaultAt::Door,
                    },
                ),
            };
            ["@{dE,dO}", "dE", "dE.@unfolding", "dO"].map(|n| c.globals.name_taken(&super::own(n)))
        })
    };
    assert_eq!(held(false), [true; 4]);
    assert_eq!(held(true), [false; 4]);
}

/// How a text shows a symbol's name: the one definition, or the set, each name written as a text writes it.
#[test]
fn a_symbols_name_is_shown_as_what_unfolds_under_it() {
    use crate::names::written;
    assert_eq!(written("@{double}"), "double");
    assert_eq!(written("lib.M.@{double}"), "lib.M.double");
    assert_eq!(written("@{even,odd}"), "{even, odd}");
    assert_eq!(written("lib.M.@{◌+◌,in}"), "lib.M.{◌+◌, «in»}");
    assert_eq!(
        crate::elab::symbol_members("lib.M.@{even,odd}"),
        Some(("lib.M.", vec!["even", "odd"]))
    );
    assert_eq!(crate::elab::symbol_members("lib.M.even"), None);
}

const TWO: &str = "double (suc zero) ≡ suc (suc zero)";

/// The hashes of each of `names`, of its symbol and of the definition that holds its body.
fn sealed_as(c: &Checked, names: &[&str]) -> Vec<String> {
    use antt_text::digest::Hashed as _;
    let item = |n: String| c.globals.lookup(&super::own(&n));
    (names.iter())
        .flat_map(|n| {
            [
                n.to_string(),
                format!("@{{{n}}}"),
                format!("{n}.@unfolding"),
            ]
        })
        .map(|n| {
            let hashes = |d| (c.globals.iface_hash(d), c.globals.body_hash(d));
            format!("{n} {:?}", item(n.clone()).map(hashes))
        })
        .collect()
}

/// The line of a `mod _` block is the line written on each definition in it, in inner blocks and on `mutual` blocks too.
#[test]
fn the_line_of_a_module_block_is_each_definition_s() {
    let text = |block: &str, each: &str, inner: &str, both: &str, of_mutual: &str| {
        format!(
            "one : ℕ\none = suc zero\n\nmod _ (n : ℕ) where\n{block}  data P : Type 0 where\n    p : P\n  a : {TWO}\n{each}  a = refl\n  b : one ≡ suc zero\n  unfolding one double\n  b = refl\n  \
             abbrev T : Type 0\n  T = ℕ\n  t : T\n{each}  t = n\n  mod _ where\n{inner}    c : double one ≡ suc (suc zero)\n{both}    c = refl\n  \
             mutual\n{of_mutual}    f : {TWO}\n    f = refl\n  d : {TWO}\n{each}  d = refl\nafter : ℕ\nafter = double zero\n"
        )
    };
    let line = "  unfolding double\n";
    let by_the_blocks = run(text(line, "", "    unfolding one\n", "", ""));
    let written_out = run(text(
        "",
        line,
        "",
        "    unfolding one double\n",
        "    unfolding double\n",
    ));
    assert_eq!(refused(&by_the_blocks), []);
    let names = ["a", "b", "T", "t", "c", "f", "d", "after"];
    assert_eq!(
        sealed_as(&by_the_blocks, &names),
        sealed_as(&written_out, &names)
    );
}

/// It reaches no signature, no `abbrev` and nothing after the block, and it stands first or nowhere.
#[test]
fn the_line_of_a_module_block_reaches_no_further() {
    let head = "mod _ where\n  unfolding double\n";
    for (text, who, words) in [
        (
            format!("{head}  a : (p : {TWO}) → p ≡ refl → ℕ\n  a _ _ = zero\n"),
            "a",
            "double",
        ),
        (
            format!("{head}  abbrev a : {TWO}\n  a = refl\n"),
            "a",
            "unfolding double",
        ),
        (
            format!("{head}  a : ℕ\n  a = zero\nb : {TWO}\nb = refl\n"),
            "b",
            "unfolding double",
        ),
        (
            "mod _ where\n  unfolding a\n  a : ℕ\n  a = zero\n".to_string(),
            "a",
            "`a`",
        ),
        (
            format!(
                "record R : Type 0 where\n  double : ℕ\nmod _ (r : R) where\n  unfolding double\n  a : {TWO}\n  a = refl\n  open r use double\n"
            ),
            "a",
            "further down",
        ),
        (
            "mod _ (x : ℕ) where\n  unfolding x\n  a : ℕ\n  a = zero\n".to_string(),
            "a",
            "a local variable",
        ),
    ] {
        let refused = refused(&run(text.clone()));
        assert_eq!(refused.len(), 1, "{text}: {refused:?}");
        assert_eq!(refused[0].0, who, "{text}: {refused:?}");
        assert!(refused[0].1.contains(words), "{text}: {refused:?}");
    }
    for text in [
        format!("{head}  unfolding refl\n  a : ℕ\n  a = zero\n"),
        "mod _ where\n  infix 4 ◌≡◌\n  unfolding double\n  a : ℕ\n  a = zero\n".to_string(),
        "unfolding double\na : ℕ\na = zero\n".to_string(),
    ] {
        let c = run(text.clone());
        let said = format!("{:?}{:?}", c.stopped, c.decls);
        assert!(said.contains("first in a `mod _ where` block"), "{text}");
    }
}

/// A name that does nothing on the line is told of once, at the line. The line that a refusal advises leaves the block's names out.
#[test]
fn what_is_said_of_a_block_s_line_is_said_once() {
    let text = "one : ℕ\none = suc zero\nmod _ where\n  unfolding refl double\n  a : ℕ\n  a = zero\n  b : ℕ\n  b = zero\n  c : double one ≡ suc (suc zero)\n  c = refl\n";
    let c = run(text.to_string());
    let notes =
        (c.decls.iter().flat_map(|d| &d.notes)).filter(|n| n.1.contains("the name does nothing"));
    let whole = format!("{PRE}{text}");
    let at: Vec<&str> = notes.map(|n| n.0.text(&whole)).collect();
    assert_eq!(at, ["refl"]);
    let help = c.decls.last().and_then(|d| d.unfolding_help.as_ref());
    assert_eq!(help.and_then(|h| h.line.as_deref()), Some("unfolding one"));
}
