// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which `unfolding` line does a refused declaration need? (spec §4.14, "What a refusal asked for".) A refusal holds the
//! abstract definitions that it waited on, as data, and the session says what came of running the declaration again with them unfolded.

use crate::elab::error::Related;
use crate::hash::Map;
use crate::report::{HelpOutcome, TRIAL_RUNS, TRIAL_SHARE, UnfoldingHelp};
use crate::session::{
    CheckOptions, Checked, DeclReport, MemoryModules, Status, check_file_with, check_with,
};
use antt_text::digest::Hashed as _;

/// ℕ, pairs of types by a function of a Boolean, paths with `refl`, and four abstract definitions: `double`; `twice`, whose own line
/// names `double`; `flag`, a Boolean; `Pick`, a type that is computed from a Boolean.
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\ndouble : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\ntwice : ℕ → ℕ\nunfolding double\ntwice n = double n\n\nflag : Bool\nflag = true\n\nPick : Bool → Type 0\nPick true = ℕ × ℕ\nPick false = ℕ\n\n";

fn run(text: &str) -> Checked {
    let text = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| check_file_with(&text, CheckOptions::on(stack)))
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"))
}

/// The short names of what `d`'s first error asked for.
fn asked(d: &DeclReport) -> Vec<String> {
    (d.errors[0].related.iter())
        .filter_map(|r| match r {
            Related::Abstract { definition } | Related::Guessed { definition } => {
                Some(definition.rsplit('.').next().unwrap().to_string())
            }
            _ => None,
        })
        .collect()
}

fn help(d: &DeclReport) -> &UnfoldingHelp {
    (d.unfolding_help.as_deref())
        .unwrap_or_else(|| panic!("no help for {}: {:?}", d.name, d.errors))
}

fn added(h: &UnfoldingHelp) -> Vec<&str> {
    (h.added.iter())
        .map(|a| a.declared_as.as_deref().unwrap())
        .collect()
}

/// A proof by computation with no line: the refusal asks for the definition that stands between the two sides, the run with it on the
/// line is admitted, and the declaration is refused all the same. Nothing of the run is left in the kernel.
#[test]
fn a_proof_by_computation_is_told_its_line() {
    let c = run("four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\nfour = refl\n");
    let d = decl(&c, "four");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), ["double"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!(added(h), ["double"]);
    assert_eq!(h.line.as_deref(), Some("unfolding double"));
    assert!(h.steps > 0);
    assert!(
        d.notes
            .iter()
            .any(|(_, n)| n
                .contains("That run had the line `unfolding double` under its signature.")),
        "{:?}",
        d.notes
    );
    assert!(c.globals.lookup(&super::own("four")).is_none());
    assert!(c.globals.lookup(&super::own("four.@unfolding")).is_none());
}

/// The line that it is told does admit it.
#[test]
fn the_line_that_is_told_is_enough() {
    let c = run(
        "four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\nunfolding double\nfour = refl\n",
    );
    let d = decl(&c, "four");
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert!(d.unfolding_help.is_none());
}

/// A composition's tube that starts at its cap only where a definition unfolds: the refusal asks for it, as a path's boundary does.
/// So does a tube that agrees with an earlier one only there, and a face of a system. The two sides are called by
/// what they are where the session tells what they compute to.
#[test]
fn a_tube_that_does_not_start_at_its_cap_is_told_its_line() {
    let (two, four) = ("suc (suc zero)", "suc (suc (suc (suc zero)))");
    let c = run(&format!(
        "n2 : ℕ\nn2 = {two}\n\nn4 : ℕ\nn4 = {four}\n\n\
         cap : (i : 𝕀) → ℕ\nunfolding n2 n4\ncap i = hcom 0 1 n4 [ i = 0 ↦ j. double n2 ]\n\n\
         line : 𝕀 → ℕ\nline j = {four}\n\nabbrev wl : 𝕀 → ℕ\nwl j = line j\n\n\
         tubes : (i k : 𝕀) → ℕ\ntubes i k = hcom 0 1 (line 0) [ i = 0 ↦ j. wl j | k = 0 ↦ j. line 0 ]\n\n\
         faces : (i k : 𝕀) → [ i = 0 ∨ k = 0 ] → ℕ\nunfolding n2 n4\nfaces i k = [ i = 0 ↦ n4 | k = 0 ↦ double n2 ]\n"
    ));
    for (name, on, line, sides) in [
        (
            "cap",
            "double",
            "unfolding n2 n4 double",
            Some("`double 2` (this tube) and `4` (the cap)"),
        ),
        ("tubes", "line", "unfolding line", None),
        (
            "faces",
            "double",
            "unfolding n2 n4 double",
            Some("`double 2` (this face) and `4` (the earlier face)"),
        ),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(
            d.errors[0].kind.name(),
            "BoundaryMismatch",
            "{:?}",
            d.errors
        );
        assert_eq!(asked(d), [on], "{:?}", d.errors);
        let h = help(d);
        assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
        assert_eq!(h.line.as_deref(), Some(line));
        let words = d.errors[0].words().into_owned();
        // (what the two compute to is told where that says more than the sentence does)
        assert!(sides.is_none_or(|s| words.contains(s)), "{name}: {words}");
    }
    let said = |name| decl(&c, name).errors[0].words().into_owned();
    assert!(
        said("cap").contains("this tube starts with `double n2`"),
        "{}",
        said("cap")
    );
    assert!(
        said("tubes").contains("tubes must agree"),
        "{}",
        said("tubes")
    );
}

/// The words have steps of their own: under each step limit at which such a refusal is found, it says all that it says under none.
#[test]
fn no_step_limit_cuts_the_words_of_a_tubes_refusal() {
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndbl : N → N\ndbl n = n\n\n\
                cap : (i : 𝕀) → N\ncap i = hcom 0 1 (s (s (s (s z)))) [ i = 0 ↦ j. dbl (s (s z)) ]\n\n\
                faces : (i k : 𝕀) → [ i = 0 ∨ k = 0 ] → N\nfaces i k = [ i = 0 ↦ s (s z) | k = 0 ↦ dbl (s z) ]\n";
    let said: Vec<String> = antt_terms::with_large_stack(move |stack| {
        (1..400)
            .step_by(7)
            .flat_map(|steps| {
                let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
                let c = check_file_with(text, CheckOptions::under(limits));
                ["cap", "faces"].map(|name| decl(&c, name).errors[0].clone())
            })
            .filter(|e| e.kind.name() == "BoundaryMismatch")
            .map(|e| e.words().to_string())
            .collect()
    });
    let sentences = [
        "this tube starts with `dbl 2` (at `j = 0`), but the cap is `4` there",
        "this face is `dbl 1`, but the earlier face on `i = 0` is `2` there",
    ];
    for sentence in sentences {
        assert!(
            said.iter().any(|words| words.contains(sentence)),
            "{said:?}"
        );
    }
    let whole = |words: &String| sentences.iter().any(|it| words.contains(it));
    assert!(said.iter().all(whole), "{said:?}");
}

/// A pattern that does not fit the type of its place, where that type is only sealed: the refusal asks for the definition that the type
/// waits on, as the elaborator's other refusals about a type's shape do. One row for each site that asks.
#[test]
fn a_pattern_at_a_sealed_type_is_told_its_line() {
    let c = run(
        "Two : Type 0\nTwo = ℕ × ℕ\n\nNat : Type 0\nNat = ℕ\n\ndata Void : Type 0 where\n\nNo : Type 0\nNo = Void\n\n\
         fst : Two → ℕ\nfst (a , b) = a\n\n\
         pred : Nat → ℕ\npred zero = zero\npred (suc n) = n\n\n\
         out : No → ℕ\nout x = elim x [ ]\n\n\
         Fun : Type 0\nFun = ℕ → ℕ\n\nmore : ℕ → Fun\nmore zero b = b\nmore (suc a) b = a\n\n\
         stated : Nat → ℕ\nstated x = elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ n ]\n\n\
         inferred : Nat → ℕ\ninferred x = let y = elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ n ] in y\n\n\
         bare : Fun\nbare = elim [ zero ↦ zero | suc n ↦ n ]\n",
    );
    for (name, kind, on) in [
        ("fst", "ExpectedRecord", "Two"),
        ("pred", "ExpectedDataType", "Nat"),
        ("out", "ExpectedDataType", "No"),
        ("more", "ExpectedFunctionType", "Fun"),
        ("stated", "ExpectedDataType", "Nat"),
        ("inferred", "ExpectedDataType", "Nat"),
        ("bare", "ExpectedFunctionType", "Fun"),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(d.errors[0].kind.name(), kind, "{:?}", d.errors);
        assert_eq!(asked(d), [on], "{:?}", d.errors);
        let h = help(d);
        assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
        assert_eq!(h.line.as_deref(), Some(&*format!("unfolding {on}")));
        let words = d.errors[0].words().into_owned();
        assert!(
            words.contains(&format!("{on}`, which does not unfold here")),
            "{name}: {words}"
        );
    }
}

/// The same where the variable is bound anew by a split on a path constructor before it, so that its type is asked for with that split's cubes opened.
#[test]
fn a_pattern_at_a_sealed_type_behind_a_path_constructor_is_told_its_line() {
    let c = run(
        "data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
         Two : Type 0\nTwo = ℕ × ℕ\n\nNat : Type 0\nNat = ℕ\n\n\
         F : S¹ → Type 0\nF base = Two\nF (loop i) = Two\n\nG : S¹ → Type 0\nG base = Nat\nG (loop i) = Nat\n\n\
         f : (s : S¹) → F s → ℕ\nunfolding F\nf base (a , b) = a\nf (loop i) (a , b) = a\n\n\
         g : (s : S¹) → G s → ℕ\nunfolding G\ng base zero = zero\ng base (suc n) = n\ng (loop i) zero = zero\ng (loop i) (suc n) = n\n",
    );
    for (name, kind, on, line) in [
        ("f", "ExpectedRecord", "Two", "unfolding F Two"),
        ("g", "ExpectedDataType", "Nat", "unfolding G Nat"),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.errors[0].kind.name(), kind, "{:?}", d.errors);
        assert_eq!(asked(d), [on], "{:?}", d.errors);
        let h = help(d);
        assert_eq!(h.outcome, HelpOutcome::Admitted, "{h:?}");
        assert_eq!(h.line.as_deref(), Some(line));
    }
}

/// A named pattern for which the type has no implicit argument: no line cures it, so it asks for nothing, and what is left of the type, which nothing has
/// looked at, is not computed for it.
#[test]
fn a_named_pattern_with_no_implicit_argument_asks_for_nothing() {
    let c = run(
        "Fun : Type 0\nFun = ℕ → ℕ\n\nimp : ℕ → Fun\nimp {x = a} zero = zero\nimp {x = a} (suc b) = b\n",
    );
    let d = decl(&c, "imp");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.errors[0].kind.name(), "TypeMismatch");
    assert_eq!(asked(d), [""; 0], "{:?}", d.errors);
    assert!(d.unfolding_help.is_none(), "{:?}", d.unfolding_help);
    let words = d.errors[0].words().into_owned();
    assert!(!words.contains("does not unfold"), "{words}");
}

/// Where the walk over a mismatch's two sides finds nothing, it is made once more, and "waits on" then follows the Kan operations too: a
/// coercion to its line of types and then to the term that it carries, a composition to its type and then to its cap, and `vproj`, `cap` and `tcoe`
/// to what they take apart. In none of these texts does the refused declaration mention the definition, so no hint names it.
#[test]
fn what_a_stuck_kan_operation_waits_on_is_asked_for() {
    for (text, name, on) in [
        (
            "Same : ℕ ≡ ℕ\nSame = refl\n\nabbrev carry : ℕ → ℕ\ncarry a = coe 0 1 (i. Same i) a\n\nmoved : carry zero ≡ zero\nmoved = refl\n",
            "moved",
            "Same",
        ),
        (
            "data Bx (A : Type 0) : Type 0 where\n  mk : A → Bx A\n\nsb : Bx ℕ\nsb = mk zero\n\nabbrev mv : Bx ℕ\nmv = coe 0 1 (i. Bx ((refl {a = ℕ}) i)) sb\n\ntc : mv ≡ mk zero\ntc = refl\n",
            "tc",
            "sb",
        ),
        (
            "record One : Type 0 where\n\nT : Type 0\nT = One\n\nabbrev U : Type 0\nU = T\n\nabbrev sq : U → 𝕀 → U\nsq a i = hcom 0 1 a [ i = 0 ↦ _. a ]\n\nhc : (a : U) (i : 𝕀) → sq a i ≡ a\nhc a i = refl\n",
            "hc",
            "T",
        ),
        (
            "sn : ℕ\nsn = zero\n\nabbrev hn : 𝕀 → ℕ\nhn i = hcom 0 1 sn [ i = 0 ↦ _. sn ]\n\nhd : (i : 𝕀) → hn i ≡ zero\nhd i = refl\n",
            "hd",
            "sn",
        ),
        (
            "abbrev Pth : (A : Type 0) → A → A → Type 0\nPth A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0\nFib A B f b = (a : A) × Pth B (f a) b\n\nabbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → Pth C x c)\n\nabbrev Eqv : (A B : Type 0) → Type 0\nEqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))\n\nvvv : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e\nvvv A B e i a = vin i a (e.0 a)\n\nabbrev vw : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → B\nvw A B e i a = vproj i (vvv A B e i a) e\n\nvp : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → vw A B e i a ≡ e.0 a\nvp A B e i a = refl\n",
            "vp",
            "vvv",
        ),
        (
            "abbrev Cm : 𝕀 → Type 0\nCm j = hcom 0 1 ℕ [ j = 0 ↦ z. ℕ ]\n\ncv : (j : 𝕀) → Cm j\ncv j = ([ j = 0 ↦ zero ], zero)\n\nabbrev capv : 𝕀 → ℕ\ncapv j = cap (cv j)\n\ncp : (j : 𝕀) → capv j ≡ zero\ncp j = refl\n",
            "cp",
            "cv",
        ),
        (
            "data Ix (A : Type 0) : ℕ → Type 0 where\n  mkI : Ix A zero\n\nsv : Ix ℕ zero\nsv = mkI\n\nabbrev mvI : Ix ℕ zero\nmvI = coe 0 1 (i. Ix ((refl {a = ℕ}) i) zero) sv\n\nabbrev mvJ : Ix ℕ zero\nmvJ = coe 0 1 (i. Ix ((refl {a = ℕ}) i) zero) mkI\n\ntj : mvI ≡ mvJ\ntj = refl\n",
            "tj",
            "sv",
        ),
    ] {
        let c = run(text);
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert!(
            !d.errors[0].words().contains("does not unfold here"),
            "{name}"
        );
        assert_eq!(asked(d), [on], "{name}: {:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs),
            (&HelpOutcome::Admitted, 1),
            "{name}: {h:?}"
        );
        assert_eq!(
            h.line.as_deref(),
            Some(&*format!("unfolding {on}")),
            "{name}"
        );
    }
}

/// antt tries what its own hint advises. A λ against a variable: neither waits on anything, so the walks find nothing, and the
/// refusal's words say that `both` does not unfold here. That is asked for and tried. Where the two are different whatever unfolds, the
/// trial says so. The arguments of a variable's call are no ground to give up: `g zero` and `g (suc zero)` are equal at a record type with no fields.
#[test]
fn what_a_refusals_own_hint_advises_to_unfold_is_tried() {
    let c = run("both : (ℕ → ℕ) → ℕ → ℕ\nboth f x = f x\n\n\
         eta : (f : ℕ → ℕ) → (λ x. both f x) ≡ f\neta f = refl\n\n\
         wrong : (f : ℕ → ℕ) → (λ x. suc (both f x)) ≡ f\nwrong f = refl\n\n\
         record One : Type 0 where\n\ndata Q (u : One) (h : ℕ → ℕ) : Type 0 where\n  mkQ : Q u h\n\n\
         onefold : (g : ℕ → One) (f : ℕ → ℕ) → Q (g zero) (λ x. both f x) → Q (g (suc zero)) f\nonefold g f q = q\n");
    for (name, outcome) in [
        ("eta", HelpOutcome::Admitted),
        ("wrong", HelpOutcome::StillRefused),
        ("onefold", HelpOutcome::Admitted),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected);
        assert!(d.errors[0].words().contains("`both` does not unfold here"));
        assert_eq!(asked(d), ["both"], "{:?}", d.errors);
        let h = help(d);
        assert_eq!((&h.outcome, h.runs), (&outcome, 1), "{h:?}");
    }
}

/// A type that is wanted in head form and waits on a definition that the text does not mention at that place: `Pick` is on
/// the line, and `Pick flag` waits on `flag`. The line is given whole: what is written first, then what is added.
#[test]
fn a_stuck_type_asks_for_what_it_waits_on() {
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , zero)\n");
    let d = decl(&c, "pair");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), ["flag"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!(h.line.as_deref(), Some("unfolding Pick flag"));
}

/// So does a type that was synthesized and is then taken apart: what is applied, what is projected from by place or by
/// field, and the signature that a clause's pattern binds from.
#[test]
fn a_stuck_type_that_is_taken_apart_asks_too() {
    let c = run(
        "Fun : Type 0\nFun = ℕ → ℕ\n\nrecord R : Type 0 where\n  f : ℕ\n\nRR : Type 0\nRR = R\n\n\
         app : Fun → ℕ\napp g = g zero\n\nleft : Pick true → ℕ\nleft p = p.0\n\nget : RR → ℕ\nget r = r.f\n\n\
         same : Fun\nsame n = n\n",
    );
    for (name, waits_on) in [
        ("app", "Fun"),
        ("left", "Pick"),
        ("get", "RR"),
        ("same", "Fun"),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert_eq!(asked(d), [waits_on], "{name}: {:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs),
            (&HelpOutcome::Admitted, 1),
            "{name}: {h:?}"
        );
        assert_eq!(added(h), [waits_on], "{name}");
    }
}

/// Definitions that unfold everywhere: `big n` is 2ⁿ, whose normal form takes more steps than a display may for `n = 18`; `pick` takes its first
/// argument apart and never looks at its second; `program` hides `flag'`, an abstract number, from whoever reads the text.
const HEAVY: &str = "abbrev twofold : ℕ → ℕ\ntwofold zero = zero\ntwofold (suc n) = suc (suc (twofold n))\n\nabbrev big : ℕ → ℕ\nbig zero = suc zero\nbig (suc n) = twofold (big n)\n\nabbrev pick : ℕ → ℕ → ℕ\npick zero m = zero\npick (suc n) m = zero\n\nflag' : ℕ\nflag' = suc zero\n\nabbrev program : ℕ\nprogram = flag'\n\n";

/// A proof by computation over a path type, where neither side's normal form can be computed and the two sides' heads are not stuck. What a
/// half is stuck on shows in its head form, which leaves `big 18` as it stands: also under a constructor, where the text does not
/// mention the definition, and where the halves are two calls of one function whose arguments differ for good.
#[test]
fn what_a_side_is_stuck_on_below_its_head_is_asked_for() {
    for (name, signature) in [
        ("a", "pick flag' (big 18) ≡ zero"),
        ("b", "suc (pick flag' (big 18)) ≡ suc zero"),
        ("c", "pick program (big 18) ≡ zero"),
        ("d", "pick flag' (big 17) ≡ pick flag' (big 18)"),
    ] {
        // (under a variable: a closed side may take more steps)
        let c = run(&format!(
            "{HEAVY}{name} : ℕ → {signature}\n{name} x = refl\n"
        ));
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert!(
            d.errors[0].words().contains("neither could be computed"),
            "{name}: {}",
            d.errors[0].words()
        );
        assert_eq!(asked(d), ["flag'"], "{name}: {:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs, h.line.as_deref()),
            (&HelpOutcome::Admitted, 1, Some("unfolding flag'")),
            "{name}: {h:?}"
        );
    }
}

/// Two calls of one function whose head forms are too large to read back are passed over, and the calls within them are computed.
#[test]
fn calls_whose_head_forms_are_too_large_are_passed_over() {
    let lets: String = (1..=20)
        .map(|k| match k {
            1 => "let a1 : T = node leaf leaf in ".to_string(),
            k => format!("let a{k} : T = node a{} a{} in ", k - 1, k - 1),
        })
        .collect();
    let c = run(&format!(
        "{HEAVY}data T : Type 0 where\n  leaf : T\n  node : T → T → T\n  tag : ℕ → T → T\n\nabbrev outer : ℕ → T\nouter x = {lets}tag x a20\n\nt : outer (pick flag' (big 17)) ≡ outer (pick flag' (big 18))\nt = refl\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
    assert_eq!(help(d).line.as_deref(), Some("unfolding flag'"));
}

/// What a run has built up before it is stuck can be too large to read back: `keep` takes a tree of 2²⁰ leaves apart and hands half of it on
/// to a function that is stuck on `flag'`. What the value is stuck on is read off the value, so it is asked for all the same.
#[test]
fn what_a_value_is_stuck_on_is_asked_for_though_its_head_form_is_too_large() {
    let c = run(&format!(
        "{HEAVY}data T : Type 0 where\n  leaf : T\n  node : T → T → T\n\nabbrev grow : ℕ → T → T\ngrow zero t = t\ngrow (suc n) t = grow n (node t t)\n\nabbrev pickT : ℕ → T → ℕ\npickT zero t = zero\npickT (suc n) t = zero\n\nabbrev keep : T → ℕ → ℕ\nkeep leaf n = zero\nkeep (node a b) n = pickT n a\n\nt : keep (grow 20 leaf) flag' ≡ zero\nt = refl\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    assert!(
        d.errors[0].words().contains("neither could be computed"),
        "{}",
        d.errors[0].words()
    );
    assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs, h.line.as_deref()),
        (&HelpOutcome::Admitted, 1, Some("unfolding flag'")),
        "{h:?}"
    );
}

/// Two calls of one abstract function whose arguments are both too large to read back, and stuck on nothing: those are walked as they
/// stand, differ for good, and so the function is asked for. (A first form of the change above took them for "nothing to be had", and
/// lost this.)
#[test]
fn arguments_too_large_to_read_back_are_walked_as_they_stand() {
    let c = run(&format!(
        "{HEAVY}data T : Type 0 where\n  leaf : T\n  node : T → T → T\n\nabbrev grow : ℕ → T → T\ngrow zero t = t\ngrow (suc n) t = grow n (node t t)\n\nabbrev grow' : ℕ → T → T\ngrow' zero t = node t leaf\ngrow' (suc n) t = grow' n (node t t)\n\ndata Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nf : T → ℕ\nf t = zero\n\nabbrev hA : ℕ\nhA = f (grow 20 leaf)\n\nabbrev hB : ℕ\nhB = f (grow' 20 leaf)\n\nt : two hA zero ≡ two hB zero\nt = refl\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), ["f"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some("unfolding f")),
        "{h:?}"
    );
}

/// A run that is refused in the words of the declaration's own refusal does not have them said again, and the note says what antt then
/// does not know. (`big 18` is not `zero`, whatever unfolds.) So too where the text names `flag'`: the declaration's own refusal then goes on
/// with a hint on `flag'`, which the run's does not have; in both it says that the comparison waits for `flag'`.
#[test]
fn a_run_that_is_refused_in_the_same_words_does_not_repeat_them() {
    for stuck in ["program", "flag'"] {
        let c = run(&format!(
            "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nt : two (pick {stuck} (big 18)) (big 18) ≡ two zero zero\nt = refl\n"
        ));
        a_run_in_the_same_words(&c);
    }
}

/// `t` of `c` is told so.
fn a_run_in_the_same_words(c: &Checked) {
    let d = decl(c, "t");
    let h = help(d);
    assert_ne!(h.refusal.as_deref(), Some(&*d.errors[0].words()));
    assert_eq!(
        (&h.outcome, h.runs, h.refused_alike),
        (&HelpOutcome::StillRefused, 1, true),
        "{h:?}"
    );
    assert!(
        (d.notes.iter())
            .any(|(_, n)| n.contains("was refused in the same words. It had the line `unfolding flag'`, which may be needed all the same.")),
        "{:?}",
        d.notes
    );
}

/// A comparison that had to wait for a metavariable, and failed once that was solved, asks as one that fails at once does. `a` is checked
/// first, against `P (pick ?n zero)`, which waits for `?n`; `b` decides `?n` to be `flag'`; and `pick flag' zero` is stuck.
/// The second text is under a binder of the term's own, the next two under a dimension and a face. In the last
/// both sides hold a call that is still folded, so the refusal is also told what the two compute to; and they differ for good.
#[test]
fn a_comparison_that_waited_asks_too() {
    let families = "data P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\ndata Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\ntake : {n : ℕ} → P (pick n zero) → Q n → ℕ\ntake a b = zero\n\n";
    let families =
        format!("{families}take' : {{n : ℕ}} → P (pick n (big 4)) → Q n → ℕ\ntake' a b = zero\n\n");
    use HelpOutcome::{Admitted, StillRefused};
    for (signature, body, outcome) in [
        ("P zero → Q flag' → ℕ", "t a b = take a b", Admitted),
        (
            "ℕ → P zero → Q flag' → ℕ",
            "t = λ k a b. take a b",
            Admitted,
        ),
        (
            "(i : 𝕀) → P zero → Q flag' → ℕ",
            "t = λ i a b. take a b",
            Admitted,
        ),
        (
            "(i : 𝕀) → [ i = 0 ] → P zero → Q flag' → ℕ",
            "t = λ i a b. take a b",
            Admitted,
        ),
        ("P (big 4) → Q flag' → ℕ", "t a b = take' a b", StillRefused),
    ] {
        let c = run(&format!("{HEAVY}{families}t : {signature}\n{body}\n"));
        let d = decl(&c, "t");
        assert_eq!(d.status, Status::Rejected, "{body}");
        let words = d.errors[0].words();
        assert!(words.contains("had to wait for a metavariable"), "{words}");
        let computed = words.contains("computed as far as they go, the two sides are");
        assert!(computed || !body.contains("take'"), "{words}");
        assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs, h.line.as_deref()),
            (&outcome, 1, Some("unfolding flag'")),
            "{h:?}"
        );
    }
}

/// Here neither side is stuck on the definition: it stands in a case of a call that waits for a variable.
#[test]
fn a_comparison_that_waited_asks_for_what_its_sides_show() {
    let families = "abbrev after : ℕ → ℕ → ℕ\nafter zero b = b\nafter (suc a) b = after a b\n\n\
                    data P : ℕ → Type 0 where\n\ndata Q : ℕ → Type 0 where\n\n\
                    take : {n : ℕ} → P (after n zero) → Q n → ℕ\ntake a b = zero\n\nnone : ℕ → ℕ\nnone n = zero\n\nabbrev Far : ℕ → Type 0\nFar k = P (after k (none k))\n\n";
    let face = "(i : 𝕀) → [ i = 0 ] → ";
    for (under, binder, given) in [
        ("", "", "P (after k (none k))"),
        (face, "i ", "P (after k (none k))"),
        (face, "i ", "Far k"),
    ] {
        let c = run(&format!(
            "{families}t : (k : ℕ) → {under}{given} → Q k → ℕ\nt = λ k {binder}a b. take a b\n"
        ));
        let d = decl(&c, "t");
        let words = d.errors[0].words();
        assert!(words.contains("had to wait for a metavariable"), "{words}");
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (&HelpOutcome::Admitted, Some("unfolding none")),
            "{h:?}"
        );
    }
}

/// A stuck call whose case is too large has no normal form, and is still shown computed: where nothing else is found the walk goes by that, and sees through `via` beneath the binder.
#[test]
fn sides_that_are_only_shown_computed_are_walked_so() {
    let c = run(&format!(
        "{HEAVY}data P : ℕ → Type 0 where\n\nabbrev heavy : ℕ → ℕ\nheavy zero = big 18\nheavy (suc n) = zero\n\n\
         shut : ℕ → Type 0\nshut n = P (heavy n)\n\nabbrev via : ℕ → Type 0\nvia n = shut n\n\n\
         t : ((n : ℕ) → P (heavy n)) → (n : ℕ) → via n\nt f = f\n"
    ));
    let h = help(decl(&c, "t"));
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some("unfolding shut"))
    );
}

/// Both sides hold a blank beneath a binder, where no head form is had, or a number that is too large to compute. They are computed around it.
#[test]
fn sides_are_computed_as_far_as_they_go() {
    let c = run(&format!(
        "{HEAVY}data P : ℕ → ℕ → Type 0 where\n  p : (a b : ℕ) → P a b\n\nshut : ℕ → ℕ\nshut n = n\n\nabbrev via : ℕ → ℕ\nvia n = shut n\n\n\
         large : ((n : ℕ) → P n (suc (big 24))) → (n : ℕ) → P (via n) (suc (big 24))\nlarge f = f\n\n\
         any : {{k : ℕ}} → (n : ℕ) → P n k\nany {{k}} n = p n k\n\nto : {{k : ℕ}} → ((n : ℕ) → P (via n) k) → P zero k → ℕ\nto f x = zero\n\n\
         t : P zero zero → ℕ\nt x = to any x\n"
    ));
    for name in ["t", "large"] {
        let h = help(decl(&c, name));
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (&HelpOutcome::Admitted, Some("unfolding shut"))
        );
    }
}

/// A side that holds an unsolved `_` cannot be evaluated by a later task, but the half that is stuck holds none, and is computed.
#[test]
fn a_side_with_an_unsolved_blank_does_not_hide_what_the_other_half_is_stuck_on() {
    let c = run(&format!(
        "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nabbrev both : ℕ → Two\nboth zero = two zero zero\nboth (suc n) = two zero zero\n\nis : (x y : Two) → x ≡ y → ℕ\nis x y p = zero\n\nt : ℕ\nt = is (both (pick program (big 18))) (two zero _) refl\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs, h.line.as_deref()),
        (&HelpOutcome::Admitted, 1, Some("unfolding flag'")),
        "{h:?}"
    );
}

/// The side that holds nothing undetermined is computed for the refusal's words, though the other side holds something, if the two have different
/// heads as quoted. So a test that is false is told as the empty type that it computes to, beside a `tt`; and a name that
/// stands for a function type is told as that type, beside a `refl` whose arguments are open. The control: under one head, `◌≡◌`, nothing is computed, since it would only unfold that head on one side.
/// (The comparison that had to WAIT is tried over the native numbers: `a_false_test_of_two_numerals_is_told_as_the_empty_type`,
/// `crates/antt/tests/cli_native_flag.rs`. Over these unary ones the solver's own record of it reads `Empty` already.)
#[test]
fn a_side_that_holds_nothing_undetermined_is_computed_though_the_other_does() {
    const TESTS: &str = "data Empty : Type 0 where\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        abbrev Leaf : Type 0\nLeaf = (x : ℕ) → x ≡ x\n\nabbrev two : ℕ\ntwo = suc (suc zero)\n\n\
        big-number-one-hundred : ℕ\nbig-number-one-hundred = zero\n\n";
    const COMPUTED: &str = "computed as far as they go, the two types are ";
    for (declaration, computed) in [
        (
            "x : T (ltb (suc (suc zero)) (suc zero))\nx = tt\n",
            Some("`Empty` (expected) and `Unit {?ℓ0}` (found)"),
        ),
        (
            "x : Leaf\nx = refl\n",
            Some("`(x : ℕ) → Path ℕ x x` (expected) and `◌≡◌ {?ℓ0} {A = ?0} ?1 ?1` (found)"),
        ),
        (
            "same : (a b : ℕ) → a ≡ suc b → ℕ\nsame a b p = a\n\nx : ℕ\nx = same two _ (refl {a = zero})\n",
            None,
        ),
        // (nor a normal form that the clause could not quote whole: `a_long_normal_form_is_told_by_its_beginning_after_the_refusals_own_sentence`)
        (
            "data Wide : (a b c d e f g h : ℕ) → Type 0 where\n\nabbrev Long : Type 0\n\
             Long = Wide big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred\n\nx : Long\nx = refl\n",
            None,
        ),
    ] {
        let c = run(&format!("{TESTS}{declaration}"));
        let d = decl(&c, "x");
        assert_eq!(d.status, Status::Rejected, "{declaration}");
        let words = d.errors[0].words();
        match computed {
            Some(sides) => assert!(words.contains(&format!("{COMPUTED}{sides}")), "{words}"),
            None => assert!(!words.contains(COMPUTED), "{words}"),
        }
        assert!(
            asked(d).is_empty() && d.unfolding_help.is_none(),
            "{:?}",
            d.errors
        );
    }
}

/// Beside a side that holds something undetermined, a normal form of more than 160 bytes is told by its beginning, in a clause AFTER the refusal's own
/// sentence, whose first words stay as they were. So a long function type behind a name shows as a function type,
/// beside a `refl`. The control: a short one is
/// told whole and in front, and gets no such clause.
///
/// Whether it is told goes by the text with no call shown; what is told is the text with calls shown. Where that reads as the quoted side does, `Fam n`,
/// nothing is shown, and no raw eliminator; where it is short, it is quoted whole. The plain reading has the plain text's beginning in both cases.
#[test]
fn a_long_normal_form_is_told_by_its_beginning_after_the_refusals_own_sentence() {
    const WIDE: &str = "Wide big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred";
    let tests = format!(
        "big-number-one-hundred : ℕ\nbig-number-one-hundred = zero\n\n\
        data Wide : (a b c d e f g h : ℕ) → Type 0 where\n\n\
        abbrev Long : Type 0\nLong = {WIDE}\n\n\
        abbrev Leaf : Type 0\n\
        Leaf = (first-argument-of-the-leaf : ℕ) (second-argument-of-the-leaf : ℕ) (third-argument-of-the-leaf : ℕ) (fourth-argument-of-the-leaf : ℕ) → Wide first-argument-of-the-leaf second-argument-of-the-leaf third-argument-of-the-leaf fourth-argument-of-the-leaf zero zero zero zero\n\n\
        abbrev Short : Type 0\nShort = (x : ℕ) → x ≡ x\n\n\
        abbrev Fam : ℕ → Type 0\nFam zero = {WIDE}\nFam (suc n) = {WIDE}\n\n\
        abbrev Alias : ℕ → Type 0\nAlias n = Fam n\n\n"
    );
    const COMPUTED: &str = " — computed as far as it goes, the expected one ";
    enum Told {
        Begins(&'static str),
        Is(&'static str),
        OnlyPlainly,
        Not,
    }
    for (declaration, first, told) in [
        (
            "x : Long\nx = refl\n",
            "expected type `Long`",
            Told::Begins("Wide big-number-one-hundred big-number-one-hundred "),
        ),
        (
            "x : Leaf\nx = refl\n",
            "expected type `Leaf`",
            Told::Begins("(first-argument-of-the-leaf : ℕ) → (second-argument-of-the-leaf : ℕ) → "),
        ),
        (
            "x : (n : ℕ) → Fam n\nx n = refl\n",
            "expected type `Fam n`",
            Told::OnlyPlainly,
        ),
        (
            "x : (n : ℕ) → Alias n\nx n = refl\n",
            "expected type `Alias n`",
            Told::Is("Fam n"),
        ),
        (
            "x : Short\nx = refl\n",
            "computed as far as they go",
            Told::Not,
        ),
    ] {
        let c = run(&format!("{tests}{declaration}"));
        let d = decl(&c, "x");
        assert_eq!(d.status, Status::Rejected, "{declaration}");
        let (words, plain) = (d.errors[0].words(), d.errors[0].plain_words());
        assert!(words.starts_with(first), "{words}");
        // (an error's summary begins with the refusal's own sentence, as it did)
        assert!(
            matches!(told, Told::Not) || crate::report::summary(&words).starts_with(first),
            "{words}"
        );
        match told {
            Told::Begins(text) => {
                let (_, clause) = words
                    .split_once(&format!("{COMPUTED}begins `"))
                    .expect(&words);
                assert!(clause.starts_with(text), "{words}");
                let quoted = clause.split('`').next().expect("a part");
                assert!(
                    quoted.ends_with(" …") && quoted.len() <= 160 + " …".len(),
                    "{words}"
                );
            }
            Told::Is(text) => {
                assert!(words.contains(&format!("{COMPUTED}is `{text}`")), "{words}");
                assert!(plain.contains(&format!("{COMPUTED}begins `")), "{plain}");
            }
            Told::OnlyPlainly => {
                assert!(!words.contains(COMPUTED), "{words}");
                assert!(plain.contains(&format!("{COMPUTED}begins `")), "{plain}");
            }
            Told::Not => assert!(
                !words.contains(COMPUTED) && !plain.contains(COMPUTED),
                "{words}"
            ),
        }
    }
}

/// Of two wrong fields of one record value the earlier is told first, though its comparison had to wait and the later one's failed at once; the later
/// is told after it. The control: with the first field right the second is told as ever. A comparison that failed at a LATER place of
/// the text than the refusal is told after it, one between two refusals between them, and of two that failed both are told.
#[test]
fn a_comparison_that_waits_and_fails_is_told_before_a_later_refusal() {
    const TESTS: &str = "data Empty : Type 0 where\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        data Lt : ℕ → ℕ → Type 0 where\n  lit : {a b : ℕ} → T (ltb a b) → Lt a b\n\n\
        record Owed : Type 0 where\n  first : Lt (suc (suc zero)) (suc zero)\n  second : Bool\n\n\
        record Fine : Type 0 where\n  first : Lt zero (suc zero)\n  second : Bool\n\n\
        record Mid : Type 0 where\n  a : Bool\n  first : Lt (suc (suc zero)) (suc zero)\n  b : Bool\n\n\
        record Late : Type 0 where\n  first : Lt (suc (suc zero)) (suc zero)\n  third : Lt (suc (suc (suc zero))) (suc zero)\n\n";
    for (ty, fields, told) in [
        (
            "Owed",
            "first = lit tt ; second = zero",
            &["`Unit {0}`", "`Bool`"][..],
        ),
        ("Fine", "first = lit tt ; second = zero", &["`Bool`"]),
        // (fields are checked in the order in which they are declared: here `lit tt` is read first, and stands later in the text)
        (
            "Owed",
            "second = zero ; first = lit tt",
            &["`Bool`", "`Unit {0}`"],
        ),
        // (a failure between two refusals has its place between them)
        (
            "Mid",
            "a = zero ; first = lit tt ; b = zero",
            &["`Bool`", "`Unit {0}`", "`Bool`"],
        ),
        // (each comparison that waited and failed is told, with no refusal beside them)
        (
            "Late",
            "first = lit tt ; third = lit tt",
            &["`Unit {0}`", "`Unit {0}`"],
        ),
        // (`first` is read first, and fails first: the order is the text's all the same)
        (
            "Late",
            "third = lit tt ; first = lit tt",
            &["`Unit {0}`", "`Unit {0}`"],
        ),
    ] {
        let c = run(&format!("{TESTS}r : {ty}\nr = record {{ {fields} }}\n"));
        let d = decl(&c, "r");
        assert_eq!(
            (d.status, d.errors.len()),
            (Status::Rejected, told.len()),
            "{ty}: {:?}",
            d.errors
        );
        for (error, told) in d.errors.iter().zip(told) {
            assert!(error.words().contains(told), "{ty}: {}", error.words());
        }
        let in_the_order_of_the_text =
            (d.errors.windows(2)).all(|w| w[0].span.end <= w[1].span.start);
        assert!(in_the_order_of_the_text, "{fields}: {:?}", d.errors);
    }
}

/// Three cases of comparisons that waited and failed. The first was seen to give two
/// errors with the test for an overlap taken out, and the second with the test for the place taken out of `Elab::horizon`.
#[test]
fn which_late_failures_are_told() {
    use crate::elab::error::ElabErrorKind as EK;
    const TESTS: &str = "data Empty : Type 0 where\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        data Lt : ℕ → ℕ → Type 0 where\n  lit : {a b : ℕ} → T (ltb a b) → Lt a b\n\n\
        data P (A B : Type 0) : Type 0 where\n  mk : A → B → P A B\n\n\
        data Lt2 : ℕ → ℕ → Type 0 where\n  lit2 : {a b : ℕ} → P (T (ltb a b)) (T (ltb b a)) → Lt2 a b\n\n\
        g : Lt (suc (suc zero)) (suc zero) → Bool\ng _ = true\n\n";
    for (text, kinds) in [
        // one whose text lies within a refusal's is not told: `tt` fails late, and the call that holds it is refused at once
        ("r : ℕ\nr = g (lit tt)\n", &[EK::TypeMismatch][..]),
        // two at one place are told once: the comparison at `p` comes to two, and both fail
        (
            "r : P Prim.Unit Prim.Unit → Lt2 (suc zero) (suc zero)\nr p = lit2 p\n",
            &[EK::TypeMismatch],
        ),
        // in a function by clauses each is told, through all the clauses
        (
            "r : Bool → Lt (suc (suc zero)) (suc zero) × Lt (suc (suc (suc zero))) (suc zero)\n\
             r true = (lit tt , lit tt)\nr false = (lit tt , lit tt)\n",
            &[
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
            ],
        ),
    ] {
        let c = run(&format!("{TESTS}{text}"));
        let d = decl(&c, "r");
        let told: Vec<_> = d.errors.iter().map(|e| e.kind.clone()).collect();
        assert_eq!(
            (d.status, &told[..]),
            (Status::Rejected, kinds),
            "{text}: {:?}",
            d.errors
        );
        let in_the_order_of_the_text =
            (d.errors.windows(2)).all(|w| w[0].span.end <= w[1].span.start);
        assert!(in_the_order_of_the_text, "{text}: {:?}", d.errors);
    }
}

/// Where one of the comparisons that waited and failed is no last word on the text, the first in time is told alone: by its kind
/// the session goes on to another attempt at the declaration, and it goes by the first error. The text is
/// the fixture `reject/clauses/ASiblingsSecondIndexIsTypedOverTheFieldsFirstTwin`, in which a sibling's call fails late twice: its first index as
/// a `NotStructural`, and the type of its second as a `TypeMismatch`. With the guard taken out both are told. (No text is known in which the order
/// of the two decides whether the declaration is admitted.)
#[test]
fn a_late_failure_that_is_no_last_word_is_told_alone() {
    use crate::elab::error::ElabErrorKind as EK;
    let c = run(
        "data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
        abbrev F : ℕ → Type 0\nF zero = ℕ → ℕ\nF (suc n) = ℕ\n\n\
        abbrev sel2 : ℕ → ℕ\nsel2 zero = zero\nsel2 (suc m) = suc zero\n\n\
        abbrev pty2 : (m : ℕ) → (ℕ → ℕ) → F (sel2 m)\npty2 zero g = g\npty2 (suc m) g = zero\n\n\
        mutual\n  data E : (n : ℕ) → F n → Type 0 where\n    e0 : (n : ℕ) (z : F n) → E n z\n    e1 : (z : ℕ → ℕ) → O zero z → E zero z\n  \
        data O : (n : ℕ) → F n → Type 0 where\n    o0 : (n : ℕ) (z : F n) → O n z\n    o1 : (n : ℕ) (z : F n) → E n z → O n z\n\n\
        abbrev mutual\n  dE : (n : ℕ) → (z : F n) → E n z → ℕ\n  dE n z (e0 n' z') = zero\n  \
        dE n z (e1 z' o) = let m : ℕ = _ in let r : ℕ = dO (sel2 m) (pty2 m z') o in let e : Eq ℕ m (suc zero) = rfl in suc r\n  \
        dO : (n : ℕ) → (z : F n) → O n z → ℕ\n  dO n z (o0 n' z') = zero\n  dO n z (o1 n' z' x) = suc (dE n' z' x)\n",
    );
    let d = decl(&c, "dE");
    let told: Vec<_> = d.errors.iter().map(|e| e.kind.clone()).collect();
    assert_eq!(
        (d.status, &told[..]),
        (Status::Rejected, &[EK::NotStructural][..]),
        "{:?}",
        d.errors
    );
}

/// Each wrong field of a record value is told, in the order in which the fields are read. A field whose
/// type hangs on a wrong field's value is not read, so nothing is said of it that may only follow from that fault; the fields after it are read. A
/// hole in a later field still shows its goal.
#[test]
fn each_wrong_field_of_a_record_value_is_told() {
    const TESTS: &str = "data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
        record Three : Type 0 where\n  a : Bool\n  b : ℕ\n  c : Bool\n\n\
        record Hangs : Type 0 where\n  n : ℕ\n  p : Eq ℕ n (suc zero)\n  r : Eq ℕ n zero\n  q : Bool\n\n";
    for (ty, fields, at, goals) in [
        (
            "Three",
            "a = zero ; b = true ; c = zero",
            &["zero", "true", "zero"][..],
            0,
        ),
        (
            "Three",
            "a = zero ; b = zero ; c = zero",
            &["zero", "zero"],
            0,
        ),
        ("Three", "a = true ; b = zero ; c = zero", &["zero"], 0),
        ("Three", "a = zero ; b = ? ; c = true", &["zero"], 1),
        // (Were `p` read, its `rfl` would take `n` to be `suc zero`, and `r` would be refused for that. Neither is read, since `n` is not known.)
        (
            "Hangs",
            "n = true ; p = rfl ; r = rfl ; q = zero",
            &["true", "zero"],
            0,
        ),
        // (the fields are read in the order in which they are declared, whatever the order of the text)
        (
            "Three",
            "c = zero ; b = true ; a = false",
            &["true", "zero"],
            0,
        ),
    ] {
        let text = format!("{TESTS}r : {ty}\nr = record {{ {fields} }}\n");
        let (c, whole) = (run(&text), format!("{PRE}{text}"));
        let d = decl(&c, "r");
        let places: Vec<&str> = (d.errors.iter())
            .map(|e| &whole[e.span.start as usize..e.span.end as usize])
            .collect();
        assert_eq!(
            (d.status, &places[..], d.goals.len()),
            (Status::Rejected, at, goals),
            "{fields}: {:?}",
            d.errors
        );
    }
}

/// The first error keeps what is computed for its words after the task, and with that what it asks for, whatever is told after it: another wrong
/// field, or a comparison that waited and failed at a later place.
#[test]
fn the_first_error_keeps_what_it_asks_for() {
    const TESTS: &str = "data Empty : Type 0 where\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        data Lt : ℕ → ℕ → Type 0 where\n  lit : {a b : ℕ} → T (ltb a b) → Lt a b\n\n\
        record Two : Type 0 where\n  four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\n  flag : Bool\n\n\
        record Both : Type 0 where\n  four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\n  two : twice (suc zero) ≡ suc (suc zero)\n\n\
        record Late : Type 0 where\n  first : Lt (suc (suc zero)) (suc zero)\n  four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\n\n";
    for (ty, fields, errors) in [
        // (the control: alone, the refusal asks for `double`)
        ("Two", "four = refl ; flag = true", 1),
        ("Two", "four = refl ; flag = zero", 2),
        // (the second refusal has sides to compute too: as the change first landed, they took the place of the first one's, and the first asked
        // for nothing)
        ("Both", "four = refl ; two = refl", 2),
        ("Late", "four = refl ; first = lit tt", 2),
    ] {
        let c = run(&format!("{TESTS}r : {ty}\nr = record {{ {fields} }}\n"));
        let d = decl(&c, "r");
        assert_eq!(
            (d.status, d.errors.len()),
            (Status::Rejected, errors),
            "{fields}: {:?}",
            d.errors
        );
        assert_eq!(asked(d), ["double"], "{fields}: {:?}", d.errors);
    }
}

/// So with the components of a tuple.
#[test]
fn each_wrong_component_of_a_tuple_is_told() {
    const TESTS: &str = "data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n";
    for (ty, value, at, goals) in [
        (
            "Bool × ℕ × Bool",
            "(zero , true , zero)",
            &["zero", "true", "zero"][..],
            0,
        ),
        ("Bool × ℕ × Bool", "(true , true , false)", &["true"], 0),
        ("Bool × ℕ × Bool", "(zero , ? , true)", &["zero"], 1),
        // (Were the second component read, its `rfl` would take `n` to be `suc zero`, and the third would be refused for that. Neither is read, since
        // their types hang on the first, which is wrong.)
        (
            "(n : ℕ) × Eq ℕ n (suc zero) × Eq ℕ n zero × Bool",
            "(true , rfl , rfl , zero)",
            &["true", "zero"],
            0,
        ),
        // (a tuple within a tuple: its wrong components are listed where they stand)
        (
            "Bool × (ℕ × Bool) × ℕ",
            "(zero , (true , zero) , false)",
            &["zero", "true", "zero", "false"],
            0,
        ),
    ] {
        let text = format!("{TESTS}r : {ty}\nr = {value}\n");
        let (c, whole) = (run(&text), format!("{PRE}{text}"));
        let d = decl(&c, "r");
        let places: Vec<&str> = (d.errors.iter())
            .map(|e| &whole[e.span.start as usize..e.span.end as usize])
            .collect();
        assert_eq!(
            (d.status, &places[..], d.goals.len()),
            (Status::Rejected, at, goals),
            "{value}: {:?}",
            d.errors
        );
    }
}

/// A field that names a declaration which was not admitted is no wrong field: the record value ends there, and the declaration is skipped as before,
/// whatever its later fields are.
#[test]
fn a_field_that_names_what_was_not_admitted_ends_the_record_value() {
    let c = run(
        "record Two : Type 0 where\n  a : Bool\n  b : Bool\n\nbroken : Bool\nbroken = zero\n\nr : Two\nr = record { a = broken ; b = zero }\n",
    );
    let d = decl(&c, "r");
    assert_eq!(
        (d.status, d.errors.len()),
        (Status::Skipped, 1),
        "{:?}",
        d.errors
    );
}

/// A limit that is met in a field after a wrong one does not take the refusal's place: the declaration is refused for its fault. The control: with the
/// first field right, the second does meet the limit.
#[test]
fn a_limit_in_a_later_field_leaves_the_refusal() {
    let under_few_steps = |first: &str| {
        let text = format!(
            "{PRE}{HEAVY}record Two : Type 0 where\n  a : Bool\n  b : big 30 ≡ suc (big 30)\n\nr : Two\nr = record {{ a = {first} ; b = refl }}\n"
        );
        antt_terms::with_large_stack(move |stack| {
            let limits = antt_terms::store::Limits::on(stack).with_max_steps(200_000);
            let c = check_file_with(&text, CheckOptions::under(limits));
            let d = decl(&c, "r");
            (d.errors[0].limit.is_some(), d.errors[0].words().to_string())
        })
    };
    assert!(under_few_steps("true").0);
    let (at_a_limit, words) = under_few_steps("zero");
    assert!(!at_a_limit && words.contains("`Bool`"), "{words}");
}

/// After a tactic's refusal in a `let`'s value the body is read with a hole for it, so a comparison that needs the value is not told. It is not read where it could solve a blank, nor after plain data.
#[test]
fn what_follows_a_let_whose_proof_was_not_found_is_told() {
    const NO: &str = "data No (n : ℕ) : Type 0 where\n\ndata P (n : ℕ) : Type 0 where\n  p : P n\n\n\
        data Is (n : ℕ) : Type 0 where\n  is : P n → Is n\n\nat : {n : ℕ} (m : ℕ) → Is m → Is n\nat m h = is p\n\n";
    for (value, errors) in [
        (
            "let a : P zero = search in let b : P n = search in is search",
            2,
        ),
        (
            "let a : P zero = search in let b : P n = search in let c : P (suc n) = search in zero",
            4,
        ),
        (
            "let a : P zero = search in let b : P zero = search in is search",
            2,
        ),
        ("let a : P zero × Bool = (search , zero) in zero", 2),
        (
            "let a : Bool × P n = search in let e : a.0 ≡ true = refl in is p",
            1,
        ),
        ("let a : Bool = search in zero", 1),
        ("at _ (let a : P zero = search in zero)", 1),
    ] {
        let c = run(&format!("{NO}r : (n : ℕ) → Is n\nr n = {value}\n"));
        let d = decl(&c, "r");
        assert_eq!(d.errors.len(), errors, "{value}: {:?}", d.errors);
    }
}

/// At such a limit the wrong parts of the tuples inside are told too.
#[test]
fn a_limit_leaves_the_refusals_of_the_inner_tuples_too() {
    let text = format!(
        "{PRE}{HEAVY}r : Bool × (ℕ → Bool × (Bool × big 30 ≡ suc (big 30)))\nr = (zero , λ n. (zero , (zero , refl)))\n"
    );
    let told = antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(200_000);
        let c = check_file_with(&text, CheckOptions::under(limits));
        let errors = &decl(&c, "r").errors;
        (errors.len(), errors.iter().any(|e| e.limit.is_some()))
    });
    assert_eq!(told, (3, false));
}

/// A large type of the part after a wrong one is looked at as a graph: as a tree this one has 2⁴⁰ nodes.
#[test]
fn each_wrong_part_is_told_under_a_type_that_doubles() {
    let level = |k: u32| format!("Bool × (let u{} : ℕ = two u{k} u{k} in ", k + 1);
    let levels: String = (0..40).map(level).collect();
    let c = run(&format!(
        "two : ℕ → ℕ → ℕ\ntwo a b = a\n\nr : (u0 : ℕ) → {levels}u40 ≡ u40{}\nr u = {}refl{}\n",
        ")".repeat(40),
        "(zero , ".repeat(40),
        ")".repeat(40),
    ));
    let d = decl(&c, "r");
    assert_eq!(d.errors.len(), 40, "{:?}", d.notes);
}

/// Not so where a side mentions the constant that an `unfold … in` of the declaration stands for: after the task that constant is no
/// longer in view, so nothing of either side is computed, as for normal forms. What the form names is asked for.
#[test]
fn a_side_with_a_blank_and_an_unfold_in_is_not_computed() {
    let c = run(&format!(
        "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nabbrev both : ℕ → Two\nboth zero = two zero zero\nboth (suc n) = two zero zero\n\nis : (x y : Two) → x ≡ y → ℕ\nis x y p = zero\n\nt : ℕ\nt = is (both (unfold double in pick program (big 18))) (two zero _) refl\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    let words = d.errors[0].words();
    assert!(!words.contains("computed as far as they go"), "{words}");
    assert_eq!(asked(d), ["double"]);
}

/// Nor is the OTHER side computed then, though it holds nothing undetermined and has another head. Were it, and did its normal form take too long, what
/// the refusal asks for would be sought in head forms over that side's context, and a part of the open side that names the constant would be
/// evaluated when the constant is gone. (`big 18` has too large a normal form.)
#[test]
fn beside_an_open_side_with_an_unfold_in_the_other_side_is_not_computed_either() {
    let c = run(&format!(
        "{HEAVY}data D : ℕ → ℕ → Type 0 where\n  d : (a b : ℕ) → D a b\n\nmk : (a b : ℕ) → D a b\nmk a b = d a b\n\n\
         abbrev W : ℕ → Type 0\nW n = D n zero\n\nt : W (big 18)\nt = mk (unfold double in double zero) _\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    let words = d.errors[0].words();
    assert!(words.contains("expected type `W (big 18)`"), "{words}");
    assert!(!words.contains("computed as far as they go"), "{words}");
    assert_eq!(asked(d), ["double"]);
}

/// A real mismatch of that kind, with no abstract definition in the way, still asks for nothing and costs no run.
#[test]
fn two_heavy_sides_that_differ_for_good_ask_for_nothing() {
    let c = run(&format!(
        "{HEAVY}bad : pick zero (big 18) ≡ suc (big 18)\nbad = refl\n"
    ));
    let d = decl(&c, "bad");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), [""; 0], "{:?}", d.errors);
    assert!(d.unfolding_help.is_none());
}

/// A side that holds a metavariable has no normal form that a later task could compute. The two sides are then walked as the
/// refusal quotes them: `?A × ?B` against `Pick true` asks for `Pick`.
#[test]
fn a_side_with_a_metavariable_is_walked_as_it_is_quoted() {
    let c = run(
        "fst : {A B : Type 0} → A × B → A\nfst p = p.0\n\nfirst : Pick true → ℕ\nfirst p = fst p\n",
    );
    let d = decl(&c, "first");
    assert_eq!(d.status, Status::Rejected);
    assert!(d.errors[0].words().contains('?'), "{:?}", d.errors);
    assert_eq!(asked(d), ["Pick"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
}

/// In a quoted side a definition that is on the line can stand folded. It does unfold there, so it is not said to be waited on, and the
/// walk finds nothing: with `Pick` on the line, `?A × ?B` against `Pick flag`. Then what the two sides' values are stuck on at their
/// heads is asked for, and that is `flag`. So too where `Pick` unfolds because a name on the line entails it: `Pick2`'s own line names it.
#[test]
fn what_unfolds_at_the_refusal_is_not_asked_for_and_what_the_value_is_stuck_on_is() {
    const FST: &str = "fst : {A B : Type 0} → A × B → A\nfst p = p.0\n\n";
    const PICK2: &str = "Pick2 : Bool → Type 0\nunfolding Pick\nPick2 b = Pick b\n\n";
    for line in ["Pick", "Pick2"] {
        let c = run(&format!(
            "{FST}{PICK2}first : Pick flag → ℕ\nunfolding {line}\nfirst p = fst p\n"
        ));
        let d = decl(&c, "first");
        assert_eq!(d.status, Status::Rejected, "{line}");
        assert!(d.errors[0].words().contains('?'), "{line}: {:?}", d.errors);
        assert_eq!(asked(d), ["flag"], "{line}: {:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs),
            (&HelpOutcome::Admitted, 1),
            "{line}: {h:?}"
        );
        assert_eq!(h.line.as_deref(), Some(&*format!("unfolding {line} flag")));
    }
}

/// So are two sides of which one takes more steps to compute than a display may take: each holds `huge`, 2¹⁸ written out.
/// Nothing about the message changes: it says that the sides could not be computed.
#[test]
fn a_side_that_is_too_long_to_compute_is_walked_as_it_is_quoted() {
    let c = run(
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
         abbrev exp : ℕ → ℕ\nexp zero = suc zero\nexp (suc n) = dbl (exp n)\n\n\
         abbrev six : ℕ\nsix = suc (suc (suc (suc (suc (suc zero)))))\n\n\
         abbrev huge : ℕ\nhuge = exp (dbl (suc (suc (suc six))))\n\n\
         data Wrap : ℕ → ℕ → Type 0 where\n  wrap : (m n : ℕ) → Wrap m n\n\n\
         keep : Wrap (double (suc zero)) huge → Wrap (suc (suc zero)) huge\nkeep w = w\n",
    );
    let d = decl(&c, "keep");
    assert_eq!(d.status, Status::Rejected);
    let said = format!("{:?}", d.errors[0].message);
    assert!(said.contains("neither could be computed"), "{said}");
    assert_eq!(asked(d), ["double"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!(added(h), ["double"]);
}

/// With no line at all it takes two rounds: `Pick` first, and then what `Pick flag` waits on.
#[test]
fn each_round_adds_what_the_last_refusal_asked_for() {
    let c = run("pair : Pick flag\npair = (zero , zero)\n");
    let h = help(decl(&c, "pair"));
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 2), "{h:?}");
    assert_eq!(added(h), ["Pick", "flag"]);
}

/// To unfold `twice` is to unfold what its own line names, so `double` is never asked for.
#[test]
fn what_a_name_entails_is_not_added() {
    let c = run("two : twice (suc zero) ≡ suc (suc zero)\ntwo = refl\n");
    let h = help(decl(&c, "two"));
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!(added(h), ["twice"]);
}

/// A wrong proof is not helped: with the definition unfolded the two sides differ for good, nothing more is asked for, and
/// the note says that the trial run was refused too.
#[test]
fn a_wrong_proof_gets_no_line_that_helps() {
    let c = run("three : double (suc zero) ≡ suc (suc (suc zero))\nthree = refl\n");
    let d = decl(&c, "three");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs),
        (&HelpOutcome::StillRefused, 1),
        "{h:?}"
    );
    assert!(h.refusal.is_some() && h.asks_still.is_empty());
    assert!(
        d.notes.iter().any(|(_, n)| n.contains("was refused too")),
        "{:?}",
        d.notes
    );
}

/// Where no abstract definition stands in the way nothing is asked for and nothing is run.
#[test]
fn an_ordinary_mismatch_costs_no_run() {
    let c = run("bad : ℕ\nbad = true\n\nworse : suc zero ≡ zero\nworse = refl\n");
    for name in ["bad", "worse"] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected);
        assert!(
            asked(d).is_empty() && d.unfolding_help.is_none(),
            "{name}: {:?}",
            d.unfolding_help
        );
    }
}

/// Two calls of one abstract definition: what stands between their arguments is asked for first.
#[test]
fn of_two_calls_of_one_definition_the_arguments_come_first() {
    let c = run("same : double (twice zero) ≡ double zero\nsame = refl\n");
    let d = decl(&c, "same");
    assert_eq!(asked(d), ["twice"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, added(h)),
        (&HelpOutcome::Admitted, vec!["twice"]),
        "{h:?}"
    );
}

/// Two calls of one abstract definition whose arguments differ for good: the definition itself is asked for. (`const` takes
/// every number to zero.)
#[test]
fn of_two_calls_whose_arguments_differ_the_definition_is_asked_for() {
    let c =
        run("const : ℕ → ℕ\nconst n = zero\n\nsame : const zero ≡ const (suc zero)\nsame = refl\n");
    let d = decl(&c, "same");
    assert_eq!(asked(d), ["const"], "{:?}", d.errors);
    assert_eq!(help(d).outcome, HelpOutcome::Admitted, "{:?}", help(d));
}

/// Both sides wait for one abstract definition through an elimination, and differ in what its call is applied to: what stands
/// between those arguments is asked for, and not the definition that both wait for. (`pred` is on the line. To unfold `twice` is to unfold `double` too, which its own line names.)
#[test]
fn two_terms_that_wait_for_one_definition_are_walked_on() {
    let c = run(
        "pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\nsame : pred (double (twice zero)) ≡ pred (double zero)\nunfolding pred\nsame = refl\n",
    );
    let d = decl(&c, "same");
    assert_eq!(asked(d), ["twice"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some("unfolding pred twice")),
        "{h:?}"
    );
}

/// Of two calls of one abstract definition, ALL the arguments are walked before the definition itself is thought of: the
/// first arguments differ for good, and something stands between the second.
#[test]
fn the_arguments_of_a_call_are_taken_together() {
    let c = run(
        "snd : ℕ → ℕ → ℕ\nsnd a b = b\n\nsame : snd zero (twice zero) ≡ snd (suc zero) zero\nsame = refl\n",
    );
    let d = decl(&c, "same");
    assert_eq!(asked(d), ["twice"], "{:?}", d.errors);
    // with `twice` unfolded the second arguments agree, the first still differ, and now `snd` is asked for
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs, added(h)),
        (&HelpOutcome::Admitted, 2, vec!["twice", "snd"]),
        "{h:?}"
    );
}

/// A declaration with a hole, refused for want of a name: with the line the refusal is gone and the hole is left.
#[test]
fn a_declaration_with_a_hole_is_told_its_line_too() {
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , ?)\n");
    let d = decl(&c, "pair");
    assert_eq!(d.status, Status::Rejected);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::HolesLeft, Some("unfolding Pick flag")),
        "{h:?}"
    );
    assert!(
        d.notes
            .iter()
            .any(|(_, n)| n.contains("was not refused: it has holes, as the text has. That run had the line `unfolding Pick flag` under its signature.")),
        "{:?}",
        d.notes
    );
}

/// A declaration with a probe is not run again.
#[test]
fn a_declaration_with_a_probe_is_not_run_again() {
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , {! zero !})\n");
    let d = decl(&c, "pair");
    assert_eq!(d.status, Status::Rejected);
    assert!(d.unfolding_help.is_none(), "{:?}", d.unfolding_help);
}

/// A chain of `n` abstract types, each of which is the next, the last a pair of numbers; and a pair at the first.
fn chain(n: usize) -> String {
    let links: String = (0..n)
        .rev()
        .map(|k| match k + 1 == n {
            true => format!("T{k} : Type 0\nT{k} = ℕ × ℕ\n\n"),
            false => format!("T{k} : Type 0\nT{k} = T{}\n\n", k + 1),
        })
        .collect();
    format!("{links}pair : T0\npair = (zero , zero)\n")
}

/// Each run shows one link more. As many runs as [`TRIAL_RUNS`] are made: a chain of so many is told its line.
#[test]
fn a_chain_as_long_as_the_bound_is_told_its_line() {
    let c = run(&chain(TRIAL_RUNS as usize));
    let h = help(decl(&c, "pair"));
    assert_eq!(
        (&h.outcome, h.runs),
        (&HelpOutcome::Admitted, TRIAL_RUNS),
        "{h:?}"
    );
    // (a text with no `use` line has a header all the same)
    assert!(!h.as_declared);
    let names: Vec<String> = (0..TRIAL_RUNS).map(|k| format!("T{k}")).collect();
    assert_eq!(h.line, Some(format!("unfolding {}", names.join(" "))));
}

/// With one link more, what the last run waits on is told, and not tried. The note gives the bound.
#[test]
fn after_the_last_run_what_is_still_asked_for_is_told() {
    let c = run(&chain(TRIAL_RUNS as usize + 1));
    let d = decl(&c, "pair");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs),
        (&HelpOutcome::StillRefused, TRIAL_RUNS),
        "{h:?}"
    );
    assert_eq!(added(h).len(), TRIAL_RUNS as usize);
    let still: Vec<&str> = h
        .asks_still
        .iter()
        .map(|a| a.declared_as.as_deref().unwrap())
        .collect();
    assert_eq!(still, [format!("T{TRIAL_RUNS}")]);
    assert!(
        d.notes
            .iter()
            .any(|(_, n)| n.contains("or not to its end: antt makes 16 trial runs at most")),
        "{:?}",
        d.notes
    );
}

/// Where the runs give out, the note lists all that the definitions lead to, so that one more check is enough. With those names added the declaration is admitted.
#[test]
fn where_the_runs_give_out_all_that_the_definitions_lead_to_is_told() {
    let links = TRIAL_RUNS as usize + 4;
    let c = run(&chain(links));
    let d = decl(&c, "pair");
    let h = help(d);
    let rest: Vec<String> = (TRIAL_RUNS as usize..links)
        .map(|k| format!("T{k}"))
        .collect();
    let told = format!(
        "add these names to that `unfolding` line too: `{}`.",
        rest.join(" ")
    );
    assert!(
        d.notes.iter().any(|(_, n)| n.contains(&told)),
        "{:?}",
        d.notes
    );
    let line = format!("{} {}", h.line.as_deref().unwrap(), rest.join(" "));
    let c = run(&chain(links).replace("pair : T0\n", &format!("pair : T0\n{line}\n")));
    assert_eq!(decl(&c, "pair").status, Status::Admitted);
    // (not where they are too many to be of use)
    let c = run(&chain(TRIAL_RUNS as usize + crate::report::MOST_LED_TO + 2));
    assert!(help(decl(&c, "pair")).leads_to.is_empty());
}

/// A trial run is advice, made when the refusal is in hand, so it gets a share of a task's steps and not all of them. With
/// `sealed` unfolded the comparison does not end within any limit here. The run stops at the share, and the help says that it came to no verdict.
#[test]
fn a_trial_run_that_does_not_end_stops_at_its_share_of_the_steps() {
    const STEPS: u64 = 200_000;
    let text =
        format!("{PRE}{HEAVY}sealed : ℕ\nsealed = big 30\n\nw : sealed ≡ suc (big 30)\nw = refl\n");
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(STEPS);
        let c = check_file_with(&text, CheckOptions::under(limits));
        let d = decl(&c, "w");
        assert_eq!(d.status, Status::Rejected);
        assert!(d.errors[0].limit.is_none(), "{:?}", d.errors);
        assert_eq!(asked(d), ["sealed"], "{:?}", d.errors);
        let h = help(d);
        assert!(
            matches!(&h.outcome, HelpOutcome::NotKnown(why) if why.contains("a resource limit")),
            "{h:?}"
        );
        // (with the run that says where it stopped)
        let share = STEPS / TRIAL_SHARE;
        assert!(
            h.runs == 1 && (share..=2 * share).contains(&h.steps),
            "{h:?}"
        );
    });
}

/// Modules for the tests of how a line writes a name: `L.A` and `L.B` each have an `unfoldable` definition `function`; `L.C` has an
/// abbreviation of `L.B`'s; `L.D` passes `L.B`'s on without the right to unfold it.
fn two_functions() -> Map<String, String> {
    let base = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Two : ℕ → ℕ → Type 0 where\n  two : (m n : ℕ) → Two m n\n";
    let function = |body: &str| {
        format!("from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = {body}\n")
    };
    [
        (
            "L",
            "pub mod Base\npub mod A\npub mod B\npub mod C\npub mod D\n".to_string(),
        ),
        ("L.Base", base.to_string()),
        ("L.A", function("suc zero")),
        ("L.B", function("suc (suc zero)")),
        (
            "L.C",
            "from L.Base use ℕ\nfrom L.B use function\nabbrev pub through : ℕ\nthrough = function\n"
                .to_string(),
        ),
        ("L.D", "pub from L.B use function\n".to_string()),
    ]
    .into_iter()
    .map(|(n, s)| (n.to_string(), s))
    .collect()
}

/// The module `M` beside [`two_functions`]: `uses`, then `t` at `Two {one} {other}`, which is `two 1 2`, with `line` under its signature.
fn reads_two(uses: &str, one: &str, other: &str, line: &str) -> Checked {
    reads_two_as(uses, one, other, line, false)
}

/// [`reads_two`]. `no_whole_path`: the help takes no whole path for a name, as where the session cannot tell whether a line may write one
/// (`THE_HELP_TAKES_NO_WHOLE_PATH`).
fn reads_two_as(uses: &str, one: &str, other: &str, line: &str, no_whole_path: bool) -> Checked {
    let text = format!(
        "from L.Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two {one} {other}\n{line}t = two (suc zero) (suc (suc zero))\n"
    );
    antt_terms::with_large_stack(move |stack| {
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(no_whole_path);
        check_with(
            &text,
            "M",
            &mut MemoryModules(two_functions()),
            CheckOptions::on(stack),
        )
    })
}

/// The trial runs add definitions, not names: so the test of a line that antt advises is to write it. Each name stands on it as the file
/// can write it: behind its module's qualifier, behind another name for the module, by the name that `as` gives it, or bare.
#[test]
fn the_line_that_is_advised_can_be_written() {
    for (uses, one, other, line) in [
        (
            "use L.A\nuse L.B\n",
            "A.function",
            "B.function",
            "unfolding A.function B.function",
        ),
        (
            "use L.A as X\nuse L.B as Y\n",
            "X.function",
            "Y.function",
            "unfolding X.function Y.function",
        ),
        (
            "from L.A use function as fa\nfrom L.B use function as fb\n",
            "fa",
            "fb",
            "unfolding fa fb",
        ),
        (
            "from L.A use function\nuse L.B\n",
            "function",
            "B.function",
            "unfolding function B.function",
        ),
    ] {
        let c = reads_two(uses, one, other, "");
        let d = decl(&c, "t");
        assert_eq!(d.status, Status::Rejected, "{uses}");
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (&HelpOutcome::Admitted, Some(line)),
            "{uses}: {h:?}"
        );
        let written = reads_two(uses, one, other, &format!("{line}\n"));
        assert_eq!(
            decl(&written, "t").status,
            Status::Admitted,
            "{uses}: {:?}",
            decl(&written, "t").errors
        );
        // (the note's list: each as it is written here, then its whole name)
        let here = line.split(' ').nth(1).unwrap();
        assert!(
            (d.notes.iter()).any(|(_, n)| n.contains(&format!("Added: `{here}` (`L.A.function`), "))
                && n.contains("These suffice; fewer may do. Each added name stands on that line as this file can write it there.")),
            "{:?}",
            d.notes
        );
    }
}

/// Another module's `abbrev` with an `unfolding` line unfolds where the names of its line do, so those are advised, if this module may unfold them all.
#[test]
fn an_abbreviation_with_a_line_is_opened_by_what_its_line_names() {
    let a = "from L.Base use ℕ, zero, suc\nunfoldable pub open' : ℕ\nopen' = zero\n\npub shut : ℕ\nshut = zero\n\nunfoldable mutual\n  own : ℕ → ℕ\n  own zero = zero\n  own (suc n) = member n\n\n  pub member : ℕ → ℕ\n  member zero = zero\n  member (suc n) = own n\n\n";
    // (`face`: what module `L` says of `A`; `from`: the module whose names the text uses)
    let checked = |line: &str, (face, from): (&str, &str), t: &str| {
        let mut modules = two_functions();
        let lined = format!(
            "{a}abbrev pub T : ℕ\nunfolding {line}\nT = zero\n\nabbrev pub F : Type 0\nunfolding {line}\nF = ℕ → ℕ\n\nabbrev pub G : ℕ × ℕ → ℕ × ℕ\nunfolding {line}\nG p = p\n"
        );
        modules.insert("L.A".to_string(), lined);
        modules.insert("L".to_string(), format!("pub mod Base\n{face}"));
        let text = format!("from L.Base use ℕ, zero, suc, Two\nfrom {from} use T, F, G\n{t}");
        antt_terms::with_large_stack(move |stack| {
            let options = CheckOptions::on(stack);
            check_with(&text, "M", &mut MemoryModules(modules), options)
        })
    };
    const TOLD: &str = "is an `abbrev` with an `unfolding` line, and unfolds only where";
    let public = ("pub mod A\n", "L.A");
    let (terms, types) = (
        "t : Two zero zero → Two T T\nt x = x\n",
        "t : F\nt = λ n. n\n",
    );
    let matched = "data E : ℕ × ℕ → Type 0 where\n  e : (c d : ℕ) → E (suc c, d)\n\nt : (p : ℕ × ℕ) → E (G p) → ℕ\nt p (e c d) = d\n";
    for (line, t, advised) in [
        ("open'", terms, Some("L.A.open'")),
        ("open' own", terms, Some("L.A.open' L.A.member")),
        ("open'", types, Some("L.A.open'")),
        ("open' shut", terms, None),
        ("shut", types, None),
    ] {
        let c = checked(line, public, t);
        let d = decl(&c, "t");
        let (said, h) = (d.errors[0].words(), help(d));
        let told = said.contains(TOLD);
        assert_eq!(told, advised.is_some(), "{said}");
        assert_eq!(said.contains("may not unfold"), !told, "{said}");
        let advised = advised.map(|names| format!("unfolding {names}"));
        assert_eq!(h.line, advised, "{h:?}");
        assert_eq!(h.outcome == HelpOutcome::Admitted, told, "{h:?}");
    }
    // (no run opens what no path leads to)
    let c = checked("open'", ("mod A\npub from L.A use T, F, G\n", "L"), types);
    assert_eq!(help(decl(&c, "t")).runs, 0);
    // in a match; in a signature; through a module that passes the names on
    let passed = ("mod A\npub from L.A use T, F, G, open'\n", "L");
    for (face, t, told) in [
        (public, matched, TOLD),
        (
            public,
            matched,
            "where `G`, which is sealed here, is unfolded",
        ),
        (
            public,
            "t : (f : F) → Two (f zero) zero\nt = ?\n",
            "write `unfold … in` with that named",
        ),
        (passed, types, "`L.open'` does: name that"),
        (
            passed,
            types,
            "only if `L` passes the name on by a line marked `unfoldable pub`",
        ),
    ] {
        let c = checked("open'", face, t);
        let said = decl(&c, "t").errors[0].words().into_owned();
        assert!(said.contains(told), "{said}");
    }
}

/// An entry of `simp`'s list that does not unfold is asked for like anything else that a refusal waits on, so the line comes as the file
/// can write it. (Guards against a known fault, in which the refusal asked for nothing, and its advice spelled the line by the name that the definition was
/// declared by, `unfolding function`, which this file cannot write.)
#[test]
fn an_entry_of_simps_list_that_does_not_unfold_is_asked_for() {
    let base = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n";
    let a = "from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ → ℕ\nfunction zero = zero\nfunction (suc n) = suc (suc (function n))\n";
    let modules = || -> Map<String, String> {
        [
            ("L", "pub mod Base\npub mod A\n"),
            ("L.Base", base),
            ("L.A", a),
        ]
        .into_iter()
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect()
    };
    let reads = |line: &str| {
        let text = format!(
            "from L.Base use ℕ, zero, suc, ◌≡◌, refl\nuse L.A as Q\nt : (f : ℕ → ℕ) (e : (n : ℕ) → f n ≡ n) (k : ℕ) → f (Q.function zero) ≡ zero\n{line}t f e k = simp (e, Q.function) refl\n"
        );
        antt_terms::with_large_stack(move |stack| {
            check_with(
                &text,
                "M",
                &mut MemoryModules(modules()),
                CheckOptions::on(stack),
            )
        })
    };
    let c = reads("");
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    let words = d.errors[0].words();
    assert!(
        words.contains("`function` does not unfold here, so its calls cannot be opened")
            && words.contains(
                "name it on an `unfolding` line of its own under this declaration's signature, by whatever name this file has for it"
            )
            && !words.contains("`unfolding function`"),
        "{words}"
    );
    assert_eq!(asked(d), ["function"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs, h.line.as_deref()),
        (&HelpOutcome::Admitted, 1, Some("unfolding Q.function")),
        "{h:?}"
    );
    let written = reads("unfolding Q.function\n");
    assert_eq!(
        decl(&written, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&written, "t").errors
    );
}

/// A definition that the file has no name for comes in through another module's abbreviation, and no `use` line names its module. The line writes it by its
/// module's whole path, which is read with no `use` line. Written, the line is admitted.
#[test]
fn a_definition_that_the_file_has_no_name_for_is_written_by_its_whole_path() {
    let c = reads_two(
        "use L.A\nfrom L.C use through\n",
        "A.function",
        "through",
        "",
    );
    let d = decl(&c, "t");
    let h = help(d);
    let line = "unfolding A.function L.B.function";
    assert_eq!(
        (&h.outcome, h.line.as_deref(), &h.with_use_lines),
        (&HelpOutcome::Admitted, Some(line), &None),
        "{h:?}"
    );
    let written: Vec<Option<&str>> = h.added.iter().map(|a| a.written_as.as_deref()).collect();
    assert_eq!(written, [Some("A.function"), Some("L.B.function")], "{h:?}");
    assert!(
        (d.notes.iter()).any(|(_, n)| n.contains(line)
            && n.contains("Each added name stands on that line as this file can write it there.")
            && !n.contains("No line is given")),
        "{:?}",
        d.notes
    );
    let whole = reads_two(
        "use L.A\nfrom L.C use through\n",
        "A.function",
        "through",
        &format!("{line}\n"),
    );
    assert_eq!(
        decl(&whole, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&whole, "t").errors
    );
}

/// Where the session cannot tell whether the line may write that path, no line is advised. The note says for which definition antt knows no name, and
/// spells the `use` line that would give it one and the `unfolding` line as it would then read. Written, the two are admitted.
#[test]
fn no_line_is_advised_that_the_file_cannot_write() {
    let c = reads_two_as(
        "use L.A\nfrom L.C use through\n",
        "A.function",
        "through",
        "",
        true,
    );
    let d = decl(&c, "t");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, None),
        "{h:?}"
    );
    let written: Vec<Option<&str>> = h.added.iter().map(|a| a.written_as.as_deref()).collect();
    assert_eq!(written, [Some("A.function"), None], "{h:?}");
    assert!(
        (d.notes.iter()).any(|(_, n)| n
            .contains("was admitted by the kernel. That run had more unfolded, which is listed after \"Added:\". antt tried what this refusal may wait on. Nothing of the trial is kept: the declaration stays refused. Added: `A.function` (`L.A.function`), `L.B.function`. These suffice; fewer may do.")
            && n.contains(
                "No line is given: antt knows no name that this declaration's `unfolding` line may write for `L.B.function`. With `use L.B as X` added to the file's header, the line under this declaration's signature could read `unfolding A.function X.function`. antt has not tried that: it needs `L.B.function` to be `pub`, in a module that this file can name. (A `use` line that cannot be written stops the check of the whole file: if in doubt, add one at a time.) The other added names are given as this file can write them there."
            )),
        "{:?}",
        d.notes
    );
    let with = h.with_use_lines.as_ref().expect("use lines");
    assert_eq!(
        (with.uses.as_slice(), with.line.as_str()),
        (
            &["use L.B as X".to_string()][..],
            "unfolding A.function X.function"
        )
    );
    let done = reads_two(
        "use L.A\nfrom L.C use through\nuse L.B as X\n",
        "A.function",
        "through",
        "unfolding A.function X.function\n",
    );
    assert_eq!(
        decl(&done, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&done, "t").errors
    );
}

/// A line that the text has already is kept as it is written, also where it goes on over a second line of the text.
#[test]
fn a_line_that_goes_on_over_two_lines_is_kept_as_written() {
    let uses = "use L.A as X\nuse L.B as Y\n\nfunction : ℕ\nfunction = zero\n\nthird : ℕ\nthird = suc (suc zero)\n";
    let c = reads_two(
        uses,
        "X.function",
        "third",
        "unfolding X.function\n  Y.function\n",
    );
    let h = help(decl(&c, "t"));
    let line = "unfolding X.function Y.function third";
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some(line)),
        "{h:?}"
    );
    let written = reads_two(uses, "X.function", "third", &format!("{line}\n"));
    assert_eq!(
        decl(&written, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&written, "t").errors
    );
}

/// So too for a definition that has a hole, whose row is not an abstract definition's.
#[test]
fn a_name_on_the_second_line_is_kept_whatever_its_row_is() {
    let mut modules = two_functions();
    modules.insert(
        "L.B".to_string(),
        "from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n\nunfoldable pub holey : ℕ\nholey = ?\n".to_string(),
    );
    let text = "from L.Base use ℕ, zero, suc, Two, two\nuse L.A as X\nuse L.B as Y\n\nt : Two X.function Y.function\nunfolding X.function\n  Y.holey\nt = two (suc zero) (suc (suc zero))\n";
    let c = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(text, "M", &mut MemoryModules(modules), opts)
    });
    let h = help(decl(&c, "t"));
    assert_eq!(
        h.line.as_deref(),
        Some("unfolding X.function Y.holey Y.function"),
        "{h:?}"
    );
}

/// A run that was refused too, with something unfolded for which antt knows no name: the note says what was unfolded, and why it shows no line.
#[test]
fn a_refused_run_without_a_line_says_what_it_unfolded() {
    let c = reads_two("from L.C use through\n", "through", "zero", "");
    let h = help(decl(&c, "t"));
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::StillRefused, Some("unfolding L.B.function")),
        "{h:?}"
    );
    let c = reads_two_as("from L.C use through\n", "through", "zero", "", true);
    let d = decl(&c, "t");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::StillRefused, None),
        "{h:?}"
    );
    assert!(
        (d.notes.iter()).any(|(_, n)| n.contains("was refused too. That run had `L.B.function` unfolded too.")
            && n.contains("No line is given: antt knows no name that this declaration's `unfolding` line may write for `L.B.function`.")),
        "{:?}",
        d.notes
    );
}

/// Two roads to one definition: `function` through `L.D`, whose `pub use` does not pass the right to unfold on, and `Y.function` from its
/// own module. The line writes the one that such a line may write. With the first road alone it writes the whole path of the definition's own module.
#[test]
fn a_name_that_came_by_a_road_without_the_right_is_not_advised() {
    let by_two = "use L.A\nfrom L.D use function\nuse L.B as Y\n";
    let c = reads_two(by_two, "A.function", "function", "");
    let h = help(decl(&c, "t"));
    let line = "unfolding A.function Y.function";
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some(line)),
        "{h:?}"
    );
    let written = reads_two(by_two, "A.function", "function", &format!("{line}\n"));
    assert_eq!(
        decl(&written, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&written, "t").errors
    );
    let by_one = "use L.A\nfrom L.D use function\n";
    let c = reads_two(by_one, "A.function", "function", "");
    let h = help(decl(&c, "t"));
    let line = "unfolding A.function L.B.function";
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some(line)),
        "{h:?}"
    );
    let written = reads_two(by_one, "A.function", "function", &format!("{line}\n"));
    assert_eq!(
        decl(&written, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&written, "t").errors
    );
    // (and that name on a line is refused)
    let bad = reads_two(
        by_one,
        "A.function",
        "function",
        "unfolding A.function function\n",
    );
    assert!(
        decl(&bad, "t").errors[0]
            .words()
            .contains("`function` cannot be unfolded here"),
        "{:?}",
        decl(&bad, "t").errors
    );
}

/// (Where the session cannot tell whether the line may write a whole path: `THE_HELP_TAKES_NO_WHOLE_PATH`.)
/// What the note without a line spells out can be written: the `use` lines into the header, the line under the signature. The name after `as`
/// occurs nowhere in the file's text: `X` does, here, and in the later texts `X1` does too, as a declaration, as a parameter of the block around
/// the declaration (a first form offered that one), and in a comment. The definition came in through another module's abbreviation,
/// or by a road without the right to unfold it.
#[test]
fn what_the_note_without_a_line_spells_out_can_be_written() {
    const THROUGH: &str = "use L.A as X\nfrom L.C use through\n";
    for (uses, other, block, under) in [
        (THROUGH.to_string(), "through", "", "X1"),
        (
            "use L.A as X\nfrom L.D use function\n".to_string(),
            "function",
            "",
            "X1",
        ),
        (
            format!("{THROUGH}\nX1 : ℕ\nX1 = zero\n"),
            "through",
            "",
            "X2",
        ),
        (
            THROUGH.to_string(),
            "through",
            "mod _ (X1 : ℕ) where\n",
            "X2",
        ),
        (
            format!("{THROUGH}-- X1, in a comment\n"),
            "through",
            "",
            "X2",
        ),
    ] {
        let pad = if block.is_empty() { "" } else { "  " };
        let at = |more: &str, line: &str| {
            let text = format!(
                "from L.Base use ℕ, zero, suc, Two, two\n{more}{uses}\n{block}{pad}t : Two X.function {other}\n{line}{pad}t = two (suc zero) (suc (suc zero))\n"
            );
            antt_terms::with_large_stack(move |stack| {
                crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
                check_with(
                    &text,
                    "M",
                    &mut MemoryModules(two_functions()),
                    CheckOptions::on(stack),
                )
            })
        };
        let c = at("", "");
        let h = help(decl(&c, "t"));
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (&HelpOutcome::Admitted, None),
            "{uses}: {h:?}"
        );
        let with = h.with_use_lines.as_ref().expect("use lines");
        assert_eq!(with.uses, [format!("use L.B as {under}")], "{uses}{block}");
        assert_eq!(
            with.line,
            format!("unfolding X.function {under}.function"),
            "{uses}{block}"
        );
        let c = at(
            &format!("{}\n", with.uses.join("\n")),
            &format!("{pad}{}\n", with.line),
        );
        assert_eq!(
            decl(&c, "t").status,
            Status::Admitted,
            "{uses}{block}: {:?}",
            decl(&c, "t").errors
        );
    }
}

/// The table of a plug-in's module hides a row that is not `pub`, like any other module's, so no `use` line is spelled out for such a
/// definition, though the file may name the module.
#[test]
fn no_use_line_is_spelled_out_for_a_private_definition_of_a_plug_ins_module() {
    use crate::plugin::{Bracket, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins};
    struct Gives;
    impl Plugin for Gives {
        fn root(&self) -> &str {
            "G"
        }
        fn describe(&self) -> String {
            "a giver of modules, of antt's tests".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(
                ["G.Base", "G.Private", "G.Private.Kid", "G.Public", "G.Via"],
                name,
            ))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            // (it builds none: the resolver behind it has their texts)
            if !["G.Base", "G.Private", "G.Private.Kid", "G.Public", "G.Via"].contains(&name) {
                return Err(format!("no module `{name}`"));
            }
            Ok(PluginModule {
                built: None,
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn build<'t>(
            &self,
            _: &Bracket<'_>,
            _: &mut Scope<'_, '_, 't>,
        ) -> Result<crate::build::Node, Refusal> {
            unreachable!("it has no syntax")
        }
        fn format(
            &self,
            _: &Bracket<'_>,
            _: &mut crate::fmt::FmtScope<'_>,
        ) -> Result<String, Refusal> {
            unreachable!("it has no syntax")
        }
    }
    let check_at = |uses: &str, one: &str, line: &str| {
        let text = format!(
            "from G.Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two {one} through\n{line}t = two (suc zero) (suc (suc zero))\n"
        );
        antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![
                std::sync::Arc::new(Gives) as std::sync::Arc<dyn Plugin>
            ])
            .expect("one root");
            // (An `abbrev pub` of `G.Private` itself may not come to its private `function`. One of a module below it still may, where the
            // definition is marked `unfoldable`: that is a known gap. When it is closed, this case wants another road or goes.)
            let texts = [
                ("G.Base", two_functions()["L.Base"].clone()),
                (
                    "G.Private",
                    "from G.Base use ℕ, zero, suc\nunfoldable function : ℕ\nfunction = suc (suc zero)\n"
                        .to_string(),
                ),
                (
                    "G.Private.Kid",
                    "from G.Base use ℕ\nfrom G.Private use function\nabbrev pub through : ℕ\nthrough = function\n"
                        .to_string(),
                ),
                (
                    "G.Public",
                    "from G.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\nabbrev mid : ℕ\nmid = function\nabbrev pub through : ℕ\nthrough = mid\n"
                        .to_string(),
                ),
                (
                    "G.Via",
                    "from G.Base use ℕ\nfrom G.Public use function\nabbrev pub by : ℕ\nby = function\n"
                        .to_string(),
                ),
                // (a plain library beside the plug-in's)
                ("L", "pub mod A\npub mod W\n".to_string()),
                (
                    "L.A",
                    "from G.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc zero\n"
                        .to_string(),
                ),
                (
                    "L.W",
                    "from G.Base use ℕ\nfrom L.A use function\nabbrev pub also : ℕ\nalso = function\n"
                        .to_string(),
                ),
            ];
            let texts = Map::from_iter(texts.map(|(name, text)| (name.to_string(), text)));
            let mut resolve = WithPlugins::new(Box::new(MemoryModules(texts)), plugins)
                .expect("each root is a library");
            check_with(&text, "M", &mut resolve, CheckOptions::on(stack))
        })
    };
    let check = |uses: &str, line: &str| check_at(uses, "(suc zero)", line);
    let c = check("from G.Private.Kid use through\n", "");
    let h = help(decl(&c, "t"));
    assert_eq!(
        (&h.outcome, h.line.as_deref(), &h.with_use_lines, &h.no_use_line[..]),
        (
            &HelpOutcome::Admitted,
            None,
            &None,
            &["No `use` line of this file can bring `G.Private.function` in from `G.Private`: it is private to `G.Private` and the modules below it, and to be named from here it wants `pub` where `G.Private` declares it".to_string()][..]
        ),
        "{h:?}"
    );
    // (what was spelled out before, written)
    let c = check(
        "from G.Private.Kid use through\nuse G.Private as X\n",
        "unfolding X.function\n",
    );
    let said = decl(&c, "t").errors[0].message.finding();
    assert!(
        said.starts_with("`X.function` cannot be named here: it is private to `G.Private`"),
        "{said}"
    );
    // a definition that is `pub` there is named as before, and the line holds
    let c = check("from G.Public use through\n", "");
    let h = help(decl(&c, "t"));
    assert_eq!(
        (h.line.as_deref(), h.no_use_line.len()),
        (Some("unfolding G.Public.function"), 0),
        "{h:?}"
    );
    let c = check(
        "from G.Public use through\n",
        "unfolding G.Public.function\n",
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // Where no `use` line names the plug-in's module, its whole path is read all the same. So it is advised, as a file's module's is,
    // and no `use` line is spelled out. Written, it is admitted.
    let via = "from G.Via use by as through\n";
    let spelled = |c: &Checked| {
        let h = help(decl(c, "t"));
        let with = h.with_use_lines.as_ref();
        (
            h.line.clone(),
            with.map(|w| (w.uses.join("; "), w.line.clone())),
        )
    };
    assert_eq!(
        spelled(&check(via, "")),
        (Some("unfolding G.Public.function".to_string()), None)
    );
    let c = check(via, "unfolding G.Public.function\n");
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // (so is what was spelled out until then)
    let c = check(
        &format!("{via}use G.Public as X\n"),
        "unfolding X.function\n",
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // Of two definitions without a name, one is a plain library's and one the plug-in's: each stands on the line by its whole path.
    let both = format!("{via}from L.W use also\n");
    let (line, with) = spelled(&check_at(&both, "also", ""));
    assert_eq!(with, None);
    let line = line.expect("a line");
    assert_eq!(line, "unfolding L.A.function G.Public.function");
    let c = check_at(&both, "also", &format!("{line}\n"));
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
}

/// (Where the session cannot tell whether the line may write a whole path: `THE_HELP_TAKES_NO_WHOLE_PATH`.)
/// The `use` line that the note spells out is held to what a `use` line of the file is held to. A definition in a module whose `mod` line is not
/// `pub`, and a definition that is not `pub` itself, can be reached through an abbreviation, and no `use` line of the file can bring either in from its own module. Written
/// all the same, the first `use` line stops the check of the whole file. So no line is spelled out, and the note says what is wanting.
#[test]
fn no_use_line_is_spelled_out_that_the_file_cannot_write() {
    // (how an entry goes on for a definition that is `pub`, where antt knows of no module that passes it on)
    const KNOWS_OF_NONE: &str = ". Or another module that this file can name could pass the definition on by a line marked `unfoldable pub`, and a `use` line bring it in from there. Among the modules that this file's imports reach, antt knows of none that does";
    const PRIVATE: &str = "No `use` line of this file can bring `L.B.function` in from `L.B`: module `L.B` is private to `L` and the modules below it: to be named from elsewhere it wants `pub mod B` in `L`";
    let check_at = |modules: &Map<String, String>, uses: &str, one: &str, line: &str| {
        let text = format!(
            "from L.Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two {one} through\n{line}t = two (suc zero) (suc (suc zero))\n"
        );
        let modules = modules.clone();
        antt_terms::with_large_stack(move |stack| {
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            check_with(
                &text,
                "M",
                &mut MemoryModules(modules),
                CheckOptions::on(stack),
            )
        })
    };
    let check = |modules: &Map<String, String>, uses: &str, line: &str| {
        check_at(modules, uses, "(suc zero)", line)
    };
    let with = |module: &str, text: &str| {
        let mut modules = two_functions();
        modules.insert(module.to_string(), text.to_string());
        modules
    };
    let private_module = with(
        "L",
        "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\n",
    );
    // (An `abbrev pub` of `L.B` itself may not come to its private `function`. One of a module below it still may, where the definition is
    // marked `unfoldable`: that is a known gap. When it is closed, this case wants another road or goes.)
    let mut private_definition = with(
        "L.B",
        "pub mod Kid\nfrom L.Base use ℕ, zero, suc\nunfoldable function : ℕ\nfunction = suc (suc zero)\n",
    );
    private_definition.insert(
        "L.B.Kid".to_string(),
        "from L.Base use ℕ\nfrom L.B use function\nabbrev pub through : ℕ\nthrough = function\n"
            .to_string(),
    );
    for (modules, uses, why) in [
        (&private_module, "from L.C use through\n", format!("{PRIVATE}{KNOWS_OF_NONE}")),
        // (no module can pass on what is not `pub`, so nothing is said of that)
        (
            &private_definition,
            "from L.B.Kid use through\n",
            "No `use` line of this file can bring `L.B.function` in from `L.B`: it is private to `L.B` and the modules below it, and to be named from here it wants `pub` where `L.B` declares it".to_string(),
        ),
    ] {
        let c = check(modules, uses, "");
        let d = decl(&c, "t");
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.line.as_deref(), &h.with_use_lines, &h.no_use_line[..]),
            (&HelpOutcome::Admitted, None, &None, &[why.clone()][..]),
            "{h:?}"
        );
        // (that is all: nothing is said of a `use` line that could be written)
        let other = crate::report::BY_ANOTHER_NAME;
        let said = format!("may write for `L.B.function`. {other}. {why}.");
        assert!(
            (d.notes.iter()).any(|(_, n)| n.ends_with(&said))
                && !(d.notes.iter()).any(|(_, n)| n.contains("added to the file's header")),
            "{:?}",
            d.notes
        );
    }
    // of two definitions without a name, one in the private module: the sentence names that one, and the other is spoken of apart
    let mut two = private_module.clone();
    two.insert(
        "L.C".to_string(),
        "from L.Base use ℕ\nuse L.A as A\nfrom L.B use function\nabbrev pub also : ℕ\nalso = A.function\nabbrev pub through : ℕ\nthrough = function\n".to_string(),
    );
    let c = check_at(&two, "from L.C use also, through\n", "also", "");
    let d = decl(&c, "t");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref(), &h.with_use_lines),
        (&HelpOutcome::Admitted, None, &None),
        "{h:?}"
    );
    let nameless = (h.added.iter()).filter(|a| a.written_as.is_none());
    assert_eq!(nameless.count(), 2, "{h:?}");
    assert_eq!(h.no_use_line, [format!("{PRIVATE}{KNOWS_OF_NONE}")]);
    let said = format!(
        "{PRIVATE}{KNOWS_OF_NONE}. Each of the others gets one from a `use` line that brings the definition itself in from its own module, where "
    );
    assert!(
        d.notes.iter().any(|(_, n)| n.contains(&said)),
        "{:?}",
        d.notes
    );
    // ("from `L.B`": another module can pass the definition on, and from there a line of the file brings it)
    let mut passed_on = private_module.clone();
    passed_on.insert(
        "L.D".to_string(),
        "unfoldable pub from L.B use function\n".to_string(),
    );
    let c = check(
        &passed_on,
        "from L.C use through\nfrom L.D use function\n",
        "unfolding function\n",
    );
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);

    // A MODULE THAT PASSES THE DEFINITION ON takes the place of the one that declares it, in the line that is spelled out: if the
    // file's imports reach it, the file can name it, and from there the definition may be unfolded. Here the parent does, as a
    // parent often does for what stands behind a private `mod` line; `L.C` takes the definition from there, so the file reaches it
    let lines = |c: &Checked| {
        let h = help(decl(c, "t"));
        let with = h.with_use_lines.as_ref();
        (
            with.map(|w| (w.uses.join("; "), w.line.clone())),
            h.no_use_line.clone(),
        )
    };
    let spelled = |uses: &str, line: &str| (Some((uses.to_string(), line.to_string())), Vec::new());
    let none_is_known = (None, vec![format!("{PRIVATE}{KNOWS_OF_NONE}")]);
    let facade = "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\nunfoldable pub from L.B use function\n";
    let from_the_parent =
        "from L.Base use ℕ\nfrom L use function\nabbrev pub through : ℕ\nthrough = function\n";
    let mut held = with("L", facade);
    held.insert("L.C".to_string(), from_the_parent.to_string());
    let c = check(&held, "from L.C use through\n", "");
    assert_eq!(lines(&c), spelled("use L as X", "unfolding X.function"));
    let said = "With `use L as X` added to the file's header, the line under this declaration's signature could read `unfolding X.function`. (This file cannot name `L.B`. `L` passes on the definitions of `L.B` that the line names.) antt has not tried these lines. (A `use` line";
    assert!(
        decl(&c, "t").notes.iter().any(|(_, n)| n.contains(said)),
        "{:?}",
        decl(&c, "t").notes
    );
    let c = check(
        &held,
        "from L.C use through\nuse L as X\n",
        "unfolding X.function\n",
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // (Where the file's own scope covers `L`, here by the name that a line gives another module, the line that is spelled out begins at the libraries, and is read when it is
    // pasted.)
    let under_a_cover = |uses: &str, line: &str| {
        let text = format!(
            "from package.L.Base use ℕ, zero, suc, Two, two\nfrom package.L.C use through\nuse package.L.A as L\n{uses}\nt : Two (suc zero) through\n{line}t = two (suc zero) (suc (suc zero))\n"
        );
        let modules = held.clone();
        antt_terms::with_large_stack(move |stack| {
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            check_with(
                &text,
                "M",
                &mut MemoryModules(modules),
                CheckOptions::on(stack),
            )
        })
    };
    let c = under_a_cover("", "");
    assert_eq!(
        lines(&c),
        spelled("use package.L as X", "unfolding X.function")
    );
    assert!(
        (decl(&c, "t").notes.iter()).any(|(_, n)| n.contains("With `use package.L as X` added")),
        "{:?}",
        decl(&c, "t").notes
    );
    let c = under_a_cover("use package.L as X\n", "unfolding X.function\n");
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // (a name of the file's own cannot clash with it: the definition comes behind a name that occurs nowhere in the file)
    let c = check(&held, "from L.C use through\nfrom L.A use function\n", "");
    assert_eq!(lines(&c), spelled("use L as X", "unfolding X.function"));
    let c = check(
        &held,
        "from L.C use through\nfrom L.A use function\nuse L as X\n",
        "unfolding X.function\n",
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // the same parent, which no import of the file reaches: nothing is known of what it passes on, and the entry says how far antt knows
    assert_eq!(
        lines(&check(&with("L", facade), "from L.C use through\n", "")),
        none_is_known
    );
    // a plain `pub use`: from there the definition cannot be unfolded
    let mut shut = with("L", &facade.replace("unfoldable pub from", "pub from"));
    shut.insert("L.C".to_string(), from_the_parent.to_string());
    assert_eq!(
        lines(&check(&shut, "from L.C use through\n", "")),
        none_is_known
    );
    // a module that the file cannot name either
    let through_d =
        "from L.Base use ℕ\nfrom L.D use function\nabbrev pub through : ℕ\nthrough = function\n";
    let mut out_of_reach = with("L", "pub mod Base\npub mod A\nmod B\npub mod C\nmod D\n");
    out_of_reach.insert(
        "L.D".to_string(),
        "unfoldable pub from L.B use function\n".to_string(),
    );
    out_of_reach.insert("L.C".to_string(), through_d.to_string());
    assert_eq!(
        lines(&check(&out_of_reach, "from L.C use through\n", "")),
        none_is_known
    );
    // one that passes it on under another name does not take the module's place, since the `unfolding` line is made with the name
    // that the definition was declared by; the entry names it, and the name
    let mut renamed = private_module.clone();
    renamed.insert(
        "L.D".to_string(),
        "unfoldable pub from L.B use function as other\n".to_string(),
    );
    renamed.insert(
        "L.C".to_string(),
        "from L.Base use ℕ\nfrom L.D use other\nabbrev pub through : ℕ\nthrough = other\n"
            .to_string(),
    );
    assert_eq!(
        lines(&check(&renamed, "from L.C use through\n", "")),
        (
            None,
            vec![format!(
                "{PRIVATE}. But `L.D` passes the definition on as `other`, and a `use` line can bring it in from there"
            )]
        )
    );
    let c = check(
        &renamed,
        "from L.C use through\nfrom L.D use other\n",
        "unfolding other\n",
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // of two that pass it on, the first in the order of the names
    let mut two_pass = with("L", facade);
    two_pass.insert(
        "L.D".to_string(),
        "unfoldable pub from L.B use function\n".to_string(),
    );
    two_pass.insert(
        "L.C".to_string(),
        "from L.Base use ℕ\nfrom L.D use function\nuse L as Root\nabbrev pub through : ℕ\nthrough = function\n".to_string(),
    );
    assert_eq!(
        lines(&check(&two_pass, "from L.C use through\n", "")),
        spelled("use L as X", "unfolding X.function")
    );
    let c = check(
        &two_pass,
        "from L.C use through\nuse L as X\n",
        "unfolding X.function\n",
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // an imported module's report is held to the same, by what ITS imports reach
    let mut imported = held.clone();
    imported.insert(
        "N".to_string(),
        "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\npub other : ℕ\nother = zero\nt : Two (suc zero) through\nt = two (suc zero) (suc (suc zero))\n".to_string(),
    );
    let c = antt_terms::with_large_stack(move |stack| {
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
        check_with(
            "from N use other\n",
            "M",
            &mut MemoryModules(imported),
            CheckOptions::on(stack),
        )
    });
    let n = (c.modules.iter().find(|m| m.name == "N")).expect("reported");
    let with_lines = help(n.decls.iter().find(|d| d.name == "t").expect("reported"))
        .with_use_lines
        .clone();
    assert_eq!(
        with_lines.map(|w| (w.uses.join("; "), w.line)),
        Some(("use L as X".to_string(), "unfolding X.function".to_string()))
    );
    let mut imported = held.clone();
    imported.insert(
        "N".to_string(),
        "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\nuse L as X\npub other : ℕ\nother = zero\nt : Two (suc zero) through\nunfolding X.function\nt = two (suc zero) (suc (suc zero))\n".to_string(),
    );
    let c = antt_terms::with_large_stack(move |stack| {
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
        check_with(
            "from N use other\n",
            "M",
            &mut MemoryModules(imported),
            CheckOptions::on(stack),
        )
    });
    let n = (c.modules.iter().find(|m| m.name == "N")).expect("reported");
    let t = n.decls.iter().find(|d| d.name == "t").expect("reported");
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    // A module's table is asked as THE FILE sees it. The file stands below `L.P`, which has the definition by a private
    // `unfoldable use`: a row that an outsider does not see. It comes before `L.R.Q`, which passes the definition on to all
    let below: Map<String, String> = [
        ("L", "pub mod Base\npub mod R\npub mod P\n"),
        ("L.Base", two_functions()["L.Base"].as_str()),
        ("L.R", "mod B\npub mod Q\npub mod C\n"),
        ("L.R.B", "from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n"),
        ("L.R.Q", "unfoldable pub from L.R.B use function\n"),
        ("L.R.C", "from L.Base use ℕ\nfrom L.R.B use function\nfrom L.P use other\nabbrev pub through : ℕ\nthrough = function\n"),
        ("L.P", "pub mod M\nfrom L.Base use ℕ, zero\nunfoldable from L.R.Q use function\npub other : ℕ\nother = zero\n"),
    ]
    .into_iter()
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .collect();
    let from_below = |more: &str, line: &str| {
        let text = format!(
            "from L.Base use ℕ, zero, suc, Two, two\nfrom L.R.C use through\n{more}\nt : Two (suc zero) through\n{line}t = two (suc zero) (suc (suc zero))\n"
        );
        // (the `mod M` line of `L.P` wants the child's text to be there)
        let mut modules = below.clone();
        modules.insert("L.P.M".to_string(), text.clone());
        antt_terms::with_large_stack(move |stack| {
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            check_with(
                &text,
                "L.P.M",
                &mut MemoryModules(modules),
                CheckOptions::on(stack),
            )
        })
    };
    assert_eq!(
        lines(&from_below("", "")),
        spelled("use L.P as X", "unfolding X.function")
    );
    let c = from_below("use L.P as X\n", "unfolding X.function\n");
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // a module that the header has a name for gets no second one, which would stop the file. (The name is hidden where the line
    // stands, or antt would have written the definition behind it.) The entry speaks, and what it says holds
    for header in ["use L as Q\n", "use L\n"] {
        let in_a_block = |more: &str, line: &str| {
            let text = format!(
                "from L.Base use ℕ, zero, suc, Two, two\n{header}from L.C use through\n{more}\nmod _ (L : ℕ) (Q : ℕ) where\n  t : Two (suc zero) through\n{line}  t = two (suc zero) (suc (suc zero))\n"
            );
            let modules = held.clone();
            antt_terms::with_large_stack(move |stack| {
                crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
                check_with(
                    &text,
                    "M",
                    &mut MemoryModules(modules),
                    CheckOptions::on(stack),
                )
            })
        };
        assert_eq!(
            lines(&in_a_block("", "")),
            (
                None,
                vec![format!(
                    "{PRIVATE}. But `L` passes the definition on, and a `use` line can bring it in from there"
                )]
            ),
            "{header}"
        );
        let c = in_a_block("from L use function\n", "  unfolding function\n");
        assert_eq!(
            decl(&c, "t").status,
            Status::Admitted,
            "{header}: {:?}",
            decl(&c, "t").errors
        );
    }
    // a name that begins with `-` can stand after the dot
    let mut dashed = with("L", &facade.replace("use function", "use -f"));
    dashed.insert(
        "L.B".to_string(),
        "from L.Base use ℕ, zero, suc\nunfoldable pub -f : ℕ\n-f = suc (suc zero)\n".to_string(),
    );
    dashed.insert(
        "L.C".to_string(),
        "from L.Base use ℕ\nfrom L use -f\nabbrev pub through : ℕ\nthrough = -f\n".to_string(),
    );
    assert_eq!(
        lines(&check(&dashed, "from L.C use through\n", "")),
        spelled("use L as X", "unfolding X.-f")
    );
    let c = check(
        &dashed,
        "from L.C use through\nuse L as X\n",
        "unfolding X.-f\n",
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // one parent passes on what two private modules declare: one line names it, and both names stand behind that line's name
    let of_two: Map<String, String> = [
        ("L", "pub mod Base\nmod A\nmod B\npub mod C\nunfoldable pub from L.A use fa\nunfoldable pub from L.B use fb\n"),
        ("L.Base", two_functions()["L.Base"].as_str()),
        ("L.A", "from L.Base use ℕ, zero, suc\nunfoldable pub fa : ℕ\nfa = suc zero\n"),
        ("L.B", "from L.Base use ℕ, zero, suc\nunfoldable pub fb : ℕ\nfb = suc (suc zero)\n"),
        ("L.C", "from L.Base use ℕ\nfrom L use fa, fb\nabbrev pub also : ℕ\nalso = fa\nabbrev pub through : ℕ\nthrough = fb\n"),
    ]
    .into_iter()
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .collect();
    let c = check_at(&of_two, "from L.C use also, through\n", "also", "");
    let (Some((uses, line)), entries) = lines(&c) else {
        panic!("{:?}", help(decl(&c, "t")))
    };
    assert_eq!((uses.as_str(), entries.len()), ("use L as X", 0));
    assert!(
        line == "unfolding X.fa X.fb" || line == "unfolding X.fb X.fa",
        "{line}"
    );
    let c = check_at(
        &of_two,
        "from L.C use also, through\nuse L as X\n",
        "also",
        &format!("{line}\n"),
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // of two definitions that the line takes from ONE private module the parent passes on one: it cannot take that module's
    // place, and each entry says what is so of its own definition
    let mut one_of_a_module = of_two.clone();
    one_of_a_module.insert(
        "L".to_string(),
        "pub mod Base\nmod B\npub mod C\nunfoldable pub from L.B use fb\n".to_string(),
    );
    one_of_a_module.insert(
        "L.B".to_string(),
        "from L.Base use ℕ, zero, suc\nunfoldable pub fa : ℕ\nfa = suc zero\nunfoldable pub fb : ℕ\nfb = suc (suc zero)\n".to_string(),
    );
    one_of_a_module.insert(
        "L.C".to_string(),
        "from L.Base use ℕ\nfrom L.B use fa\nfrom L use fb\nabbrev pub also : ℕ\nalso = fa\nabbrev pub through : ℕ\nthrough = fb\n".to_string(),
    );
    let c = check_at(&one_of_a_module, "from L.C use also, through\n", "also", "");
    let (with_lines, mut entries) = lines(&c);
    entries.sort();
    assert_eq!(
        (with_lines, entries),
        (
            None,
            vec![
                format!(
                    "{}{KNOWS_OF_NONE}",
                    PRIVATE.replace("L.B.function", "L.B.fa")
                ),
                format!(
                    "{}. But `L` passes the definition on, and a `use` line can bring it in from there",
                    PRIVATE.replace("L.B.function", "L.B.fb")
                ),
            ]
        )
    );
    // two modules out of reach, and only one has such a module: no line can be spelled out whole, and each entry says its own
    let mut one_of_two = with("L", &facade.replace("pub mod A", "mod A"));
    one_of_two.insert(
        "L.C".to_string(),
        "from L.Base use ℕ\nuse L.A as A\nfrom L use function\nabbrev pub also : ℕ\nalso = A.function\nabbrev pub through : ℕ\nthrough = function\n".to_string(),
    );
    let c = check_at(&one_of_two, "from L.C use also, through\n", "also", "");
    let (with_lines, mut entries) = lines(&c);
    entries.sort();
    assert_eq!(
        (with_lines, entries),
        (
            None,
            vec![
                format!(
                    "{}{KNOWS_OF_NONE}",
                    PRIVATE.replace("L.B", "L.A").replace("mod B", "mod A")
                ),
                format!(
                    "{PRIVATE}. But `L` passes the definition on, and a `use` line can bring it in from there"
                ),
            ]
        )
    );
    // A MODULE THAT IMPORTS THIS ONE is not named, though it passes the definition on and the session holds its table: the line
    // would close a cycle. Here `N` is an imported module, whose report is held to the same
    let mut cycle = with("L", &format!("{facade}from N use other\n"));
    cycle.insert(
        "N".to_string(),
        "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\npub other : ℕ\nother = zero\nt : Two (suc zero) through\nt = two (suc zero) (suc (suc zero))\n".to_string(),
    );
    let c = antt_terms::with_large_stack(move |stack| {
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
        check_with(
            "from L use function\n",
            "M",
            &mut MemoryModules(cycle),
            CheckOptions::on(stack),
        )
    });
    let n = (c.modules.iter().find(|m| m.name == "N")).expect("reported");
    let h = help(n.decls.iter().find(|d| d.name == "t").expect("reported"));
    assert_eq!(
        (&h.with_use_lines, &h.no_use_line[..]),
        (&None, &[format!("{PRIVATE}{KNOWS_OF_NONE}")][..]),
        "{h:?}"
    );
    // a definition that is not `pub`, in a module that is private too: both are said at once
    let mut both = private_module.clone();
    for name in ["L.B", "L.B.Kid"] {
        both.insert(name.to_string(), private_definition[name].clone());
    }
    both.insert(
        "L.C".to_string(),
        "from L.Base use ℕ\nuse L.B.Kid as B\nabbrev pub through : ℕ\nthrough = B.through\n"
            .to_string(),
    );
    let c = check(&both, "from L.C use through\n", "");
    assert_eq!(
        help(decl(&c, "t")).no_use_line,
        [format!(
            "{PRIVATE}; and the definition itself is private to `L.B` and the modules below it, and to be named from here it wants `pub` where `L.B` declares it"
        )]
    );
    // what was spelled out before, written: the one stops the file, and the other is refused for what it lacks
    let line = "unfolding X.function\n";
    let stopped = check(
        &private_module,
        "from L.C use through\nuse L.B as X\n",
        line,
    );
    let stopped = stopped
        .stopped
        .expect("the file is stopped")
        .words()
        .into_owned();
    assert!(
        stopped.contains("is private to `L` and the modules below it"),
        "{stopped}"
    );
    let refused = check(
        &private_definition,
        "from L.B.Kid use through\nuse L.B as X\n",
        line,
    );
    let refused = decl(&refused, "t").errors[0].words().into_owned();
    assert!(
        refused.contains(
            "`X.function` cannot be named here: it is private to `L.B` and the modules below it"
        ),
        "{refused}"
    );
}

/// (Where the session cannot tell whether the line may write a whole path: `THE_HELP_TAKES_NO_WHOLE_PATH`.)
/// [`what_two_notes_spell_out_can_be_written_together`] where a module stands for another that the file cannot name: it too has one name
/// in all the notes of the file. (A second form kept, note by note, the name of the module that it stood for. Then one parent had two
/// names, or two modules one, and what two notes spelled out, written together, stopped the file.)
#[test]
fn a_module_that_passes_definitions_on_has_one_name_in_all_the_notes_of_a_file() {
    let base = two_functions()["L.Base"].clone();
    let among = |modules: &[(&str, &str)]| -> Map<String, String> {
        (modules.iter().map(|(n, s)| (n.to_string(), s.to_string())))
            .chain([("L.Base".to_string(), base.clone())])
            .collect()
    };
    // `t` wants `fb` unfolded, and `u` wants `fa`
    let at = |modules: &Map<String, String>, more: &str, [t, u]: [&str; 2]| {
        let text = format!(
            "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use also, through\n{more}\nt : Two (suc zero) through\n{t}t = two (suc zero) (suc (suc zero))\n\nu : Two also (suc (suc zero))\n{u}u = two (suc zero) (suc (suc zero))\n"
        );
        let modules = modules.clone();
        antt_terms::with_large_stack(move |stack| {
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            check_with(
                &text,
                "M",
                &mut MemoryModules(modules),
                CheckOptions::on(stack),
            )
        })
    };
    let lines = |c: &Checked, name: &str| {
        let with = help(decl(c, name)).with_use_lines.clone();
        with.map(|w| (w.uses.join("; "), w.line))
    };
    let spelled = |uses: &str, line: &str| Some((uses.to_string(), line.to_string()));
    const FA: &str = "from L.Base use ℕ, zero, suc\nunfoldable pub fa : ℕ\nfa = suc zero\n";
    const FB: &str = "from L.Base use ℕ, zero, suc\nunfoldable pub fb : ℕ\nfb = suc (suc zero)\n";
    const C: &str = "from L.Base use ℕ\nfrom L use fa, fb\nabbrev pub also : ℕ\nalso = fa\nabbrev pub through : ℕ\nthrough = fb\n";
    for (what, modules) in [
        (
            "one parent passes on what two private modules declare",
            among(&[
                (
                    "L",
                    "pub mod Base\nmod A\nmod B\npub mod C\nunfoldable pub from L.A use fa\nunfoldable pub from L.B use fb\n",
                ),
                ("L.A", FA),
                ("L.B", FB),
                ("L.C", C),
            ]),
        ),
        (
            "it passes one definition on, and declares the other",
            among(&[
                (
                    "L",
                    "pub mod Base\nmod B\npub mod C\nfrom L.Base use ℕ, zero, suc\nunfoldable pub from L.B use fb\nunfoldable pub fa : ℕ\nfa = suc zero\n",
                ),
                ("L.B", FB),
                ("L.C", C),
            ]),
        ),
    ] {
        let c = at(&modules, "", ["", ""]);
        let (Some((t_uses, t_line)), Some((u_uses, u_line))) = (lines(&c, "t"), lines(&c, "u"))
        else {
            panic!(
                "{what}: {:?} {:?}",
                help(decl(&c, "t")),
                help(decl(&c, "u"))
            )
        };
        assert_eq!(t_uses, u_uses, "{what}");
        assert!(
            t_uses.starts_with("use L as X") && !t_uses.contains(';'),
            "{what}: {t_uses}"
        );
        let c = at(
            &modules,
            &format!("{t_uses}\n"),
            [&format!("{t_line}\n"), &format!("{u_line}\n")],
        );
        assert!(c.stopped.is_none(), "{what}: {:?}", c.stopped);
        for name in ["t", "u"] {
            assert_eq!(
                decl(&c, name).status,
                Status::Admitted,
                "{what}: {name}: {:?}",
                decl(&c, name).errors
            );
        }
    }
    // Two modules each pass on one definition of one private module. That module has one name to give, and the first takes it. For the
    // second no line is spelled out, and the entry speaks
    let two_passers = among(&[
        (
            "L",
            "pub mod Base\nmod B\npub mod C\npub mod P\npub mod Q\n",
        ),
        (
            "L.B",
            "from L.Base use ℕ, zero, suc\nunfoldable pub fa : ℕ\nfa = suc zero\nunfoldable pub fb : ℕ\nfb = suc (suc zero)\n",
        ),
        ("L.P", "unfoldable pub from L.B use fa\n"),
        ("L.Q", "unfoldable pub from L.B use fb\n"),
        (
            "L.C",
            "from L.Base use ℕ\nfrom L.P use fa\nfrom L.Q use fb\nabbrev pub also : ℕ\nalso = fa\nabbrev pub through : ℕ\nthrough = fb\n",
        ),
    ]);
    let c = at(&two_passers, "", ["", ""]);
    assert_eq!(lines(&c, "t"), spelled("use L.Q as X", "unfolding X.fb"));
    assert_eq!(lines(&c, "u"), None);
    let [entry] = &help(decl(&c, "u")).no_use_line[..] else {
        panic!("{:?}", help(decl(&c, "u")))
    };
    assert!(
        entry.ends_with(
            ". But `L.P` passes the definition on, and a `use` line can bring it in from there"
        ),
        "{entry}"
    );
    let c = at(
        &two_passers,
        "use L.Q as X\nfrom L.P use fa\n",
        ["unfolding X.fb\n", "unfolding fa\n"],
    );
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    for name in ["t", "u"] {
        assert_eq!(
            decl(&c, name).status,
            Status::Admitted,
            "{name}: {:?}",
            decl(&c, name).errors
        );
    }
}

/// (Where the session cannot tell whether the line may write a whole path: `THE_HELP_TAKES_NO_WHOLE_PATH`.)
/// What two notes of one file spell out can be written together: a module has one name in all of them, and two modules have two.
#[test]
fn what_two_notes_spell_out_can_be_written_together() {
    let mut modules = two_functions();
    modules.insert(
        "L.C".to_string(),
        "from L.Base use ℕ\nuse L.A as A\nuse L.B as B\nabbrev pub through : ℕ\nthrough = B.function\n\nabbrev pub by-a : ℕ\nby-a = A.function\n".to_string(),
    );
    let at = |more: &str, lines: [&str; 3]| {
        let [t, u, v] = lines;
        let text = format!(
            "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through, by-a\n{more}\nt : Two (suc zero) through\n{t}t = two (suc zero) (suc (suc zero))\n\nu : Two by-a (suc (suc zero))\n{u}u = two (suc zero) (suc (suc zero))\n\nv : Two (suc zero) through\n{v}v = two (suc zero) (suc (suc zero))\n"
        );
        let modules = modules.clone();
        antt_terms::with_large_stack(move |stack| {
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            check_with(
                &text,
                "M",
                &mut MemoryModules(modules),
                CheckOptions::on(stack),
            )
        })
    };
    let c = at("", ["", "", ""]);
    let with = |name: &str| {
        let w = help(decl(&c, name)).with_use_lines.clone();
        w.unwrap_or_else(|| panic!("no use lines for {name}"))
    };
    let [t, u, v] = ["t", "u", "v"].map(with);
    assert_eq!(
        (t.uses.as_slice(), t.line.as_str()),
        (&["use L.B as X".to_string()][..], "unfolding X.function")
    );
    assert_eq!(
        (u.uses.as_slice(), u.line.as_str()),
        (&["use L.A as X1".to_string()][..], "unfolding X1.function")
    );
    assert_eq!(v, t);
    let c = at(
        "use L.B as X\nuse L.A as X1\n",
        [
            "unfolding X.function\n",
            "unfolding X1.function\n",
            "unfolding X.function\n",
        ],
    );
    for name in ["t", "u", "v"] {
        assert_eq!(
            decl(&c, name).status,
            Status::Admitted,
            "{name}: {:?}",
            decl(&c, name).errors
        );
    }
}

/// The module that passes the definition on is private too, and the file comes to it through a row of its parent. And a definition that is passed on with no right to unfold costs
/// the help no line, if the declaration does without it.
#[test]
fn a_definition_behind_two_private_modules_is_written_through_a_row_or_left_off() {
    let at = |mark: &str, rest: &str| {
        let text =
            format!("from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\n\n{rest}");
        let mut modules = two_functions();
        let face = "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\nmod P\npub use L.P.F\n";
        let c = "from L.Base use ℕ\nuse L.F\nabbrev pub through : ℕ\nthrough = F.function\n";
        let e = format!("{mark}pub from L.B use function\n");
        for (module, text) in [
            ("L", face),
            ("L.C", c),
            ("L.P", "pub mod F\n"),
            ("L.P.F", &*e),
        ] {
            modules.insert(module.to_string(), text.to_string());
        }
        antt_terms::with_large_stack(move |stack| {
            let modules = &mut MemoryModules(modules);
            check_with(&text, "M", modules, CheckOptions::on(stack))
        })
    };
    let needs = |line: &str| {
        format!("t : Two (suc zero) through\n{line}t = two (suc zero) (suc (suc zero))\n")
    };
    let c = at("unfoldable ", &needs(""));
    let line = help(decl(&c, "t")).line.clone();
    assert_eq!(line.as_deref(), Some("unfolding L.F.function"));
    let c = at("unfoldable ", &needs("unfolding L.F.function\n"));
    assert_eq!(decl(&c, "t").status, Status::Admitted);
    let c = at("", &needs(""));
    assert_eq!(help(decl(&c, "t")).line, None);
    let spares = "own : ℕ\nown = through\n\nt : Two zero own\nt = two zero through\n";
    let c = at("", spares);
    let h = help(decl(&c, "t"));
    assert_eq!((h.line.as_deref(), h.runs), (Some("unfolding own"), 2));
}

/// The file cannot name the module that declares the definition: its `mod` line is not `pub`. The line writes the definition by the whole path of a module that passes it
/// on with the right to unfold, if the file's imports reach that module and the file can name it. Written, the line is admitted. With a plain
/// `pub use` there is no such path, and no line.
#[test]
fn a_definition_of_a_module_out_of_reach_is_written_through_a_module_that_passes_it_on() {
    let at = |facade: &str, line: &str| {
        let text = format!(
            "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\n\nt : Two (suc zero) through\n{line}t = two (suc zero) (suc (suc zero))\n"
        );
        let mut modules = two_functions();
        modules.insert(
            "L".to_string(),
            format!(
                "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\n{facade} from L.B use function\n"
            ),
        );
        modules.insert(
            "L.C".to_string(),
            "from L.Base use ℕ\nfrom L use function\nabbrev pub through : ℕ\nthrough = function\n"
                .to_string(),
        );
        antt_terms::with_large_stack(move |stack| {
            check_with(
                &text,
                "M",
                &mut MemoryModules(modules),
                CheckOptions::on(stack),
            )
        })
    };
    let c = at("unfoldable pub", "");
    let h = help(decl(&c, "t"));
    assert_eq!(
        (
            &h.outcome,
            h.line.as_deref(),
            &h.with_use_lines,
            h.no_use_line.len()
        ),
        (
            &HelpOutcome::Admitted,
            Some("unfolding L.function"),
            &None,
            0
        ),
        "{h:?}"
    );
    let c = at("unfoldable pub", "unfolding L.function\n");
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    let c = at("pub", "");
    let h = help(decl(&c, "t"));
    assert_eq!(
        (h.line.as_deref(), &h.with_use_lines, h.no_use_line.len()),
        (None, &None, 1),
        "{h:?}"
    );
    // an imported module's report is held to the same, by what ITS imports reach
    let mut modules = two_functions();
    modules.insert(
        "L".to_string(),
        "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\nunfoldable pub from L.B use function\n"
            .to_string(),
    );
    modules.insert(
        "L.C".to_string(),
        "from L.Base use ℕ\nfrom L use function\nabbrev pub through : ℕ\nthrough = function\n"
            .to_string(),
    );
    modules.insert(
        "N".to_string(),
        "from L.Base use ℕ, zero, suc, Two, two\nfrom L.C use through\npub other : ℕ\nother = zero\nt : Two (suc zero) through\nt = two (suc zero) (suc (suc zero))\n".to_string(),
    );
    let c = antt_terms::with_large_stack(move |stack| {
        check_with(
            "from N use other\n",
            "M",
            &mut MemoryModules(modules),
            CheckOptions::on(stack),
        )
    });
    let n = (c.modules.iter().find(|m| m.name == "N")).expect("reported");
    let h = help(n.decls.iter().find(|d| d.name == "t").expect("reported"));
    assert_eq!(h.line.as_deref(), Some("unfolding L.function"), "{h:?}");
}

/// What the `unfolding` line takes from a module, the file may come to write some other way; then that module gets no `use` line. Where it goes on to stand for
/// another module, from which the line does take something, it gets its line for that.
#[test]
fn a_module_gets_a_use_line_only_for_what_the_line_takes_from_it() {
    use crate::report::{LineName, WithUseLines};
    let behind = |of: usize, declared: &str| LineName::Behind {
        of,
        declared: declared.to_string(),
    };
    let mut with = WithUseLines::new(
        [("mid.P", "X"), ("deep.B", "X1")].map(|(m, under)| (m.to_string(), under.to_string())),
        vec![behind(0, "own"), behind(1, "function")],
        Vec::new(),
    );
    assert_eq!(with.uses, ["use mid.P as X", "use deep.B as X1"]);
    with.written_here("mid.P", "own", "mid.P.own");
    assert_eq!(
        (with.uses.join("; ").as_str(), with.line.as_str()),
        ("use deep.B as X1", "unfolding mid.P.own X1.function")
    );
    assert!(with.through("deep.B", "mid.P", "X"));
    assert_eq!(
        (with.uses.join("; ").as_str(), with.line.as_str()),
        ("use mid.P as X", "unfolding mid.P.own X.function")
    );
}

/// A module that the header brings in under a name can have no second one, so no `use … as` line is spelled out for it: here both that name and
/// the library's are hidden where the line stands. (A third form spelled one out, and a reader who pasted it had the whole file stopped:
/// "one name per module in a file".) The line writes the whole path behind `package.`, which nothing hides. Where the session cannot
/// tell whether it may, the note falls back on its general sentence, and what that says can be done.
#[test]
fn no_second_name_is_spelled_out_for_a_module_that_has_one() {
    let at_as = |more: &str, line: &str, no_whole_path: bool| {
        let text = format!(
            "from L.Base use ℕ, zero, suc, Two, two\nuse L.B as Q\nfrom L.C use through\n{more}\nmod _ (L : ℕ) (Q : ℕ) where\n  t : Two (suc zero) through\n{line}  t = two (suc zero) (suc (suc zero))\n"
        );
        antt_terms::with_large_stack(move |stack| {
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(no_whole_path);
            check_with(
                &text,
                "M",
                &mut MemoryModules(two_functions()),
                CheckOptions::on(stack),
            )
        })
    };
    let at = |more: &str, line: &str| at_as(more, line, true);
    let c = at_as("", "", false);
    let h = help(decl(&c, "t"));
    let line = "unfolding package.L.B.function";
    assert_eq!(
        (&h.outcome, h.line.as_deref(), &h.with_use_lines),
        (&HelpOutcome::Admitted, Some(line), &None),
        "{h:?}"
    );
    let c = at_as("", &format!("  {line}\n"), false);
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    let c = at("", "");
    let d = decl(&c, "t");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref(), &h.with_use_lines),
        (&HelpOutcome::Admitted, None, &None),
        "{h:?}"
    );
    assert!(
        (d.notes.iter()).any(|(_, n)| n.contains(
            "A `use` line that brings the definition itself in from its own module gives it one"
        )),
        "{:?}",
        d.notes
    );
    let c = at("from L.B use function\n", "  unfolding function\n");
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
}

/// A longer spelling that cannot be written where the line stands is not advised. A block's parameter hides the library that the whole name begins with, or a qualifier whose
/// module has no item of its own; a `use` line brings a name that is spelled like the library, so that the whole name is no path.
/// What is advised is the whole path, behind `package.` where its first name is hidden. Written, it is admitted.
#[test]
fn a_longer_spelling_that_cannot_be_written_at_the_place_is_not_advised() {
    let mut modules = two_functions();
    modules.insert(
        "L".to_string(),
        "pub mod Base\npub mod A\npub mod B\npub mod C\npub mod D\npub mod E\npub mod F\n"
            .to_string(),
    );
    modules.insert("L.E".to_string(), "pub use L.B as BB\n".to_string());
    modules.insert(
        "L.F".to_string(),
        "from L.Base use ℕ, zero\npub L : ℕ\nL = zero\n".to_string(),
    );
    let b = modules["L.B"].clone() + "\npub other : ℕ\nother = zero\n";
    modules.insert("L.B".to_string(), b);
    for (uses, block, name) in [
        (
            "from L.B use other\n",
            "mod _ (L : ℕ) where\n",
            "package.L.B.function",
        ),
        ("use L.E as Q\n", "mod _ (Q : ℕ) where\n", "L.B.function"),
        (
            "from package.L.F use L\nfrom package.L.B use function\n\nfunction : ℕ\nfunction = zero\n",
            "",
            "package.L.B.function",
        ),
    ] {
        let pad = if block.is_empty() { "" } else { "  " };
        let at = |line: &str| {
            let text = format!(
                "from package.L.Base use ℕ, zero, suc, Two, two\nuse package.L.A as X\nfrom package.L.C use through\n{uses}\n{block}{pad}t : Two X.function through\n{line}{pad}t = two (suc zero) (suc (suc zero))\n"
            );
            let modules = modules.clone();
            antt_terms::with_large_stack(move |stack| {
                check_with(
                    &text,
                    "M",
                    &mut MemoryModules(modules),
                    CheckOptions::on(stack),
                )
            })
        };
        let c = at("");
        let h = help(decl(&c, "t"));
        let line = format!("unfolding X.function {name}");
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (&HelpOutcome::Admitted, Some(&*line)),
            "{uses}{block}: {h:?}"
        );
        let c = at(&format!("{pad}{line}\n"));
        assert_eq!(
            decl(&c, "t").status,
            Status::Admitted,
            "{uses}{block}: {:?}",
            decl(&c, "t").errors
        );
    }
}

/// Where a `use` line names a definition's module and brings the definition under no name that can be written at the place, the line writes
/// its whole name: the line brings something else of the module, or a block's parameter hides the qualifier. And
/// behind a module that was passed on it writes `Q.AA.f`.
#[test]
fn the_line_writes_a_name_the_long_way_where_there_is_no_shorter() {
    let mut modules = two_functions();
    modules.insert(
        "L".to_string(),
        "pub mod Base\npub mod A\npub mod B\npub mod C\npub mod D\npub mod E\n".to_string(),
    );
    modules.insert("L.E".to_string(), "pub use L.B as BB\n".to_string());
    let b = modules["L.B"].clone() + "\npub other : ℕ\nother = zero\n";
    modules.insert("L.B".to_string(), b);
    for (uses, block, name) in [
        (
            "from L.B use other\nfrom L.C use through\n",
            "",
            "L.B.function",
        ),
        (
            "use L.B\nfrom L.C use through\n",
            "mod _ (B : ℕ) where\n",
            "L.B.function",
        ),
        ("use L.E as Q\nfrom L.C use through\n", "", "Q.BB.function"),
    ] {
        let pad = if block.is_empty() { "" } else { "  " };
        let at = |line: &str| {
            let text = format!(
                "from L.Base use ℕ, zero, suc, Two, two\nuse L.A as X\n{uses}\n{block}{pad}t : Two X.function through\n{line}{pad}t = two (suc zero) (suc (suc zero))\n"
            );
            let modules = modules.clone();
            antt_terms::with_large_stack(move |stack| {
                check_with(
                    &text,
                    "M",
                    &mut MemoryModules(modules),
                    CheckOptions::on(stack),
                )
            })
        };
        let c = at("");
        let h = help(decl(&c, "t"));
        let line = format!("unfolding X.function {name}");
        assert_eq!(
            (&h.outcome, h.line.as_deref(), &h.with_use_lines),
            (&HelpOutcome::Admitted, Some(line.as_str()), &None),
            "{uses}: {h:?}"
        );
        let c = at(&format!("{pad}{line}\n"));
        assert_eq!(
            decl(&c, "t").status,
            Status::Admitted,
            "{uses}: {:?}",
            decl(&c, "t").errors
        );
    }
}

/// A `_` stands applied to a proof for each definition on the line, so in a run's refusal it has one more than in the declaration's own.
/// The two count as the same words, and are not said twice. (A face's proof is not written,
/// so they are one text.)
#[test]
fn a_run_whose_refusal_differs_by_a_blanks_stars_alone_does_not_repeat_it() {
    let c = run(&format!(
        "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nabbrev both : ℕ → Two\nboth zero = two zero zero\nboth (suc n) = two zero zero\n\nis : (x y : Two) → x ≡ y → ℕ\nis x y p = zero\n\nt : ℕ\nt = is (both (pick program (big 18))) (two (suc zero) _) refl\n"
    ));
    let d = decl(&c, "t");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs, h.refused_alike),
        (&HelpOutcome::StillRefused, 1, true),
        "{h:?}"
    );
    assert_eq!(h.refusal.as_deref(), Some(&*d.errors[0].words()), "{h:?}");
}

/// Two `use` lines bring one definition under one bare name, one of them by a road without the right to unfold it. "The same thing brought
/// by two lines is one entry, with the marks of both" (s3): in either order the name may stand on a line, and the help advises it.
#[test]
fn the_right_to_unfold_counts_whichever_use_line_brings_it() {
    for uses in [
        "use L.A as X\nfrom L.D use function\nfrom L.B use function\n",
        "use L.A as X\nfrom L.B use function\nfrom L.D use function\n",
    ] {
        let c = reads_two(uses, "X.function", "function", "");
        let h = help(decl(&c, "t"));
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (
                &HelpOutcome::Admitted,
                Some("unfolding X.function function")
            ),
            "{uses}: {h:?}"
        );
        let written = reads_two(
            uses,
            "X.function",
            "function",
            "unfolding X.function function\n",
        );
        assert_eq!(
            decl(&written, "t").status,
            Status::Admitted,
            "{uses}: {:?}",
            decl(&written, "t").errors
        );
    }
}

/// What the declaration's own text binds is not in scope on its line: a λ that binds `function`, or `A`, hides neither spelling there.
#[test]
fn what_the_body_binds_hides_nothing_on_the_line() {
    for (uses, one, binder, line) in [
        (
            "from L.A use function\n",
            "function",
            "function",
            "unfolding function",
        ),
        ("use L.A\n", "A.function", "A", "unfolding A.function"),
    ] {
        let text = |line: &str| {
            format!(
                "from L.Base use ℕ, zero, suc, Two, two\n{uses}\nt : ℕ → Two {one} zero\n{line}t = λ {binder}. two (suc zero) zero\n"
            )
        };
        let check = |text: String| {
            antt_terms::with_large_stack(move |stack| {
                check_with(
                    &text,
                    "M",
                    &mut MemoryModules(two_functions()),
                    CheckOptions::on(stack),
                )
            })
        };
        let c = check(text(""));
        let h = help(decl(&c, "t"));
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (&HelpOutcome::Admitted, Some(line)),
            "{h:?}"
        );
        let c = check(text(&format!("{line}\n")));
        assert_eq!(
            decl(&c, "t").status,
            Status::Admitted,
            "{:?}",
            decl(&c, "t").errors
        );
    }
}

/// Under `mod _ (A : ℕ)` nothing can be written behind the qualifier `A`, on a line either: that spelling is not advised. The whole name is,
/// and it can be written. Behind another name for the module the shorter one can.
#[test]
fn a_qualifier_that_a_block_hides_is_not_advised() {
    let text = |uses: &str, goal: &str, line: &str| {
        format!(
            "from L.Base use ℕ, zero, suc, Two, two\n{uses}\nabbrev Goal : Type 0\nGoal = Two {goal}\n\nmod _ (A : ℕ) where\n  t : Goal\n{line}  t = two (suc zero) (suc (suc zero))\n"
        )
    };
    let check = |text: String| {
        antt_terms::with_large_stack(move |stack| {
            check_with(
                &text,
                "M",
                &mut MemoryModules(two_functions()),
                CheckOptions::on(stack),
            )
        })
    };
    let c = check(text("use L.A\nuse L.B\n", "A.function B.function", ""));
    let h = help(decl(&c, "t"));
    let line = "unfolding L.A.function B.function";
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some(line)),
        "{h:?}"
    );
    let c = check(text(
        "use L.A\nuse L.B\n",
        "A.function B.function",
        &format!("  {line}\n"),
    ));
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    let uses = "use L.A as X\nuse L.B\n";
    let c = check(text(uses, "X.function B.function", ""));
    let h = help(decl(&c, "t"));
    let line = "unfolding X.function B.function";
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some(line)),
        "{h:?}"
    );
    let c = check(text(uses, "X.function B.function", &format!("  {line}\n")));
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
}

/// From another module a definition that is not marked `unfoldable` cannot be added: nothing is run, and the note says what can be
/// done. One that is marked can.
#[test]
fn what_the_module_may_not_unfold_is_told_and_not_tried() {
    let lib = |mark: &str| {
        format!(
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{mark}pub Two : Type 0\nTwo = ℕ × ℕ\n"
        )
    };
    let check = |mark: &str| {
        let map: Map<String, String> = [("L", "pub mod A\n".to_string()), ("L.A", lib(mark))]
            .into_iter()
            .map(|(n, s)| (n.to_string(), s))
            .collect();
        antt_terms::with_large_stack(move |stack| {
            check_with(
                "from L.A use ℕ, zero, Two\npair : Two\npair = (zero , zero)\n",
                "M",
                &mut MemoryModules(map),
                CheckOptions::on(stack),
            )
        })
    };
    let c = check("");
    let d = decl(&c, "pair");
    let h = help(d);
    // (no run, no line)
    assert_eq!(
        (&h.outcome, h.runs, h.line.as_deref()),
        (&HelpOutcome::MayNot, 0, None),
        "{h:?}"
    );
    assert_eq!(
        (
            h.shut.len(),
            h.shut[0].may_unfold,
            h.shut[0].definition.as_str()
        ),
        (1, false, "L.A.Two")
    );
    assert!(
        d.notes
            .iter()
            .any(|(_, n)| n.contains("this module may not unfold by name: `Two` (`L.A.Two`)")),
        "{:?}",
        d.notes
    );
    let c = check("unfoldable ");
    let h = help(decl(&c, "pair"));
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some("unfolding Two")),
        "{h:?}"
    );
}

/// A tactic's refusal names what its goal waits on and the module may not unfold, if nothing can be unfolded. `rw` and `simp` with no last term ask as the others do. A trial that passes is told in front.
#[test]
fn a_search_that_found_nothing_tells_what_the_module_may_not_unfold() {
    let lib = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n
infix 4 ◌≡◌\nabbrev pub ◌≡◌ : ℕ → ℕ → Type 0\na ≡ b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n
pub shut : ℕ → ℕ\nshut n = n\n\nunfoldable pub ajar : ℕ → ℕ\najar n = n\n
unfoldable pub off : ℕ → ℕ\noff n = n\n\nabbrev pub far : ℕ → Type 0\nfar n = off n ≡ zero\n";
    let rows = [
        ("shut n ≡ zero", "search", HelpOutcome::MayNot),
        ("shut n ≡ zero", "cc", HelpOutcome::MayNot),
        ("shut n ≡ zero", "rw e", HelpOutcome::MayNot),
        ("ajar n ≡ zero", "simp e", HelpOutcome::Admitted),
        ("far n", "simp e", HelpOutcome::Admitted),
        ("ajar (shut n) ≡ zero", "search", HelpOutcome::StillRefused),
    ];
    for (goal, call, outcome) in rows {
        let map: Map<String, String> = [("L", "pub mod A\n"), ("L.A", lib)]
            .into_iter()
            .map(|(n, s)| (n.to_string(), s.to_string()))
            .collect();
        let text = format!(
            "from L.A use ℕ, zero, ◌≡◌, shut, ajar, far\nt : (n : ℕ) → n ≡ zero → {goal}\nt n e = {call}\n"
        );
        let c = antt_terms::with_large_stack(move |stack| {
            check_with(&text, "M", &mut MemoryModules(map), CheckOptions::on(stack))
        });
        let h = help(decl(&c, "t"));
        assert_eq!(h.outcome, outcome, "{goal} by {call}: {h:?}");
        let shut: Vec<_> = h.shut.iter().map(|it| it.definition.as_str()).collect();
        assert_eq!(shut == ["L.A.shut"], goal.contains("shut"), "{h:?}");
        let said = decl(&c, "t").errors[0].words();
        let leads = ["ajar", "L.A.off"].map(|it| format!("write the line `unfolding {it}` under"));
        let leads = leads.iter().any(|it| said.starts_with(it));
        assert_eq!(leads, outcome == HelpOutcome::Admitted, "{said}");
    }
}

/// What stands below a declaration that was run again is what stands below one that was not: the content hashes of a later
/// definition are the same, and so is its report.
#[test]
fn a_trial_run_leaves_what_follows_as_it_was() {
    let after = "after : double (suc zero) ≡ suc (suc zero)\nunfolding double\nafter = refl\n";
    let helped = run(&format!(
        "four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\nfour = refl\n\n{after}"
    ));
    let plain = run(&format!(
        "four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\nfour = zero\n\n{after}"
    ));
    assert!(
        decl(&helped, "four").unfolding_help.is_some()
            && decl(&plain, "four").unfolding_help.is_none()
    );
    let hashes = |c: &Checked| {
        ["after", "after.@unfolding"].map(|n| {
            let d = c.globals.lookup(&super::own(n)).expect(n);
            (
                c.globals.iface_hash(d).expect(n),
                c.globals.body_hash(d).expect(n),
            )
        })
    };
    assert_eq!(hashes(&helped), hashes(&plain));
    assert_eq!(decl(&helped, "after").steps, decl(&plain, "after").steps);
}

/// A side that is plainly its own normal form is walked with the other like any: where the two differ for good, an abstract
/// definition further in is not asked for, and nothing is run.
#[test]
fn a_plain_side_that_differs_for_good_asks_for_nothing() {
    let c = run(
        "data Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\nbad : (n : ℕ) → Box (double n ≡ n) → ℕ\nbad n b = b\n",
    );
    let d = decl(&c, "bad");
    assert_eq!(d.status, Status::Rejected);
    assert!(
        asked(d).is_empty() && d.unfolding_help.is_none(),
        "{:?} {:?}",
        d.errors,
        d.unfolding_help
    );
}

/// A text that has a definition under another name keeps that name on the line that it is told.
#[test]
fn the_written_names_stay_as_they_are_written() {
    let lib = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Bool : Type 0 where\n  true false : Bool\n\nunfoldable pub flag : Bool\nflag = true\n\nunfoldable pub Pick : Bool → Type 0\nPick true = ℕ × ℕ\nPick false = ℕ\n";
    let map: Map<String, String> = [("L", "pub mod A\n"), ("L.A", lib)]
        .into_iter()
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let c = antt_terms::with_large_stack(move |stack| {
        check_with(
            "from L.A use ℕ, zero, flag, Pick as Choose\npair : Choose flag\nunfolding Choose\npair = (zero , zero)\n",
            "M",
            &mut MemoryModules(map),
            CheckOptions::on(stack),
        )
    });
    let h = help(decl(&c, "pair"));
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some("unfolding Choose flag")),
        "{h:?}"
    );
}

/// An `abbrev` is told what a line does to it.
#[test]
fn an_abbreviation_is_told_what_a_line_does_to_it() {
    let c = run("abbrev pair : Pick flag\nunfolding Pick\npair = (zero , zero)\n");
    let d = decl(&c, "pair");
    assert!(help(d).of_an_abbreviation);
    assert!(
        d.notes
            .iter()
            .any(|(_, n)| n.contains("This declaration is an `abbrev`")),
        "{:?}",
        d.notes
    );
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , zero)\n");
    assert!(!help(decl(&c, "pair")).of_an_abbreviation);
}

/// The note where no line is given, each sentence written out. One definition added, for which antt knows no name: nothing is said of
/// "other" names, nor of a line to be written. Two added, one of them so, in a run that was refused. One added that has a name, where a
/// name of the text's own line could not be read.
#[test]
fn the_note_without_a_line_says_nothing_that_is_not_so() {
    let asked = |definition: &str, written_as: Option<&str>| crate::report::Asked {
        definition: definition.to_string(),
        mounted: None,
        declared_as: Some(definition.rsplit('.').next().unwrap().to_string()),
        written_as: written_as.map(str::to_string),
        may_unfold: true,
        left_out: false,
        behind_package: false,
    };
    let help = |outcome: HelpOutcome, added: Vec<crate::report::Asked>| UnfoldingHelp {
        outcome,
        added,
        shut: Vec::new(),
        asks_still: Vec::new(),
        leads_to: Vec::new(),
        line: None,
        as_declared: false,
        of_an_abbreviation: false,
        runs: 1,
        steps: 7,
        with_use_lines: None,
        no_use_line: Vec::new(),
        refusal: None,
        refused_alike: false,
        apart_at: None,
        found_no_proof: false,
        of_a_mismatch: true,
        under_what_is_shown: false,
        on_the_line: None,
    };
    assert_eq!(
        crate::report::unfolding_help_text(&help(
            HelpOutcome::Admitted,
            vec![asked("L.B.f", None)]
        )),
        "a trial run of this declaration was admitted by the kernel. That run had more unfolded, which is listed after \"Added:\". antt tried what this refusal may wait on. Nothing of the trial is kept: the declaration stays refused. Added: `L.B.f`. These suffice; fewer may do. No line is given: antt knows no name that this declaration's `unfolding` line may write for `L.B.f`. A `use` line that brings the definition itself in from its own module gives it one, where such a line can be written: the definition must be `pub`, and its module one that this file can name."
    );
    assert_eq!(
        crate::report::unfolding_help_text(&help(
            HelpOutcome::StillRefused,
            vec![asked("L.A.g", Some("A.g")), asked("L.B.f", None)]
        )),
        "a trial run of this declaration was refused too. That run had `A.g` (`L.A.g`), `L.B.f` unfolded too. antt tried what this refusal may wait on. No line is given: antt knows no name that this declaration's `unfolding` line may write for `L.B.f`. A `use` line that brings the definition itself in from its own module gives it one, where such a line can be written: the definition must be `pub`, and its module one that this file can name. The other added names are given as this file can write them there."
    );
    assert_eq!(
        crate::report::unfolding_help_text(&help(
            HelpOutcome::Admitted,
            vec![asked("L.A.g", Some("A.g"))]
        )),
        "a trial run of this declaration was admitted by the kernel. That run had more unfolded, which is listed after \"Added:\". antt tried what this refusal may wait on. Nothing of the trial is kept: the declaration stays refused. Added: `A.g` (`L.A.g`). These suffice; fewer may do. No line is given, because a name on the declaration's own `unfolding` line could not be read off the text. The added names are given as this file can write them there."
    );
    let mut led = help(HelpOutcome::StillRefused, Vec::new());
    for (written, told) in [(None, true), (Some("B.f"), false)] {
        led.leads_to = vec![asked("L.B.f", written)];
        let said = crate::report::unfolding_help_text(&led);
        assert_eq!(said.contains("a module that passes it on"), told, "{said}");
    }
}

/// The note names a definition by its whole name too, and so do the words of a refusal that wants a type in head form. Where something nearer than the
/// libraries is spelled like that name's first segment, the whole name stands behind `package.`, as it does in a printed term. Bare, it is not read as the definition there:
/// `A.B.z` is the constructor `z` of the type `B` behind the qualifier `A`, and `N.Top.z` is refused beside a type `N`. What the note writes is
/// pasted into the file, and is read as the definition.
#[test]
fn a_whole_name_whose_first_segment_is_hidden_stands_behind_package() {
    let sub = |ty: &str| {
        format!(
            "pub data {ty} : Type 0 where\n  z : {ty}\n  y : {ty}\n\npub data Qz : {ty} → Type 0 where\n  qz : (n : {ty}) → Qz n\n"
        )
    };
    // (an abstract `z`, which is not the constructor of that spelling; a type that mentions it; and an abstract type)
    let over = |from: &str, ty: &str| {
        format!(
            "from package.{from} use {ty}, y, Qz\n\npub z : {ty}\nz = y\n\nabbrev pub F : Type 0\nF = Qz z\n\npub T : Type 0\nT = {ty} → {ty}\n"
        )
    };
    let files = [
        ("A.Sub", sub("B")),
        ("A.B", over("A.Sub", "B")),
        ("lib.Th", "pub from A.Sub use B\n".to_string()),
        ("N.Sub", sub("N")),
        ("N.Top", over("N.Sub", "N")),
    ];
    let checked = |header: &str, other: &str, [of_c, of_g]: [&str; 2], module: &str| {
        let text = format!(
            "{header}\nabbrev c : Id (Type 0) (Qz {other}) F\nc = refl\n{of_c}\nabbrev d : Id (Type 0) (Qz {module}.z) F\nd = refl\n\ng : T\ng = λ x. x\n{of_g}"
        );
        let files: Map<String, String> = (files.iter())
            .map(|(name, text)| (name.to_string(), text.clone()))
            .collect();
        antt_terms::with_large_stack(move |stack| {
            check_with(
                &text,
                "lib.App",
                &mut MemoryModules(files),
                CheckOptions::on(stack),
            )
        })
    };
    const HELPER: &str = "  where\n    A : Type 0\n    A = F\n";
    // what hides the library's name; the header; what `c` has where `F` has the definition; the `where` blocks of `c` and of `g`; the definitions' module as `c`'s note states it, and as `g`'s
    // refusal does
    for (what, header, other, helpers, in_c, in_g) in [
        (
            "a qualifier",
            "use lib.Th as A\nfrom package.A.B use F, T\nfrom package.A.Sub use Qz\n",
            "A.B.z",
            ["", ""],
            "package.A.B",
            "package.A.B",
        ),
        (
            "a type",
            "from package.N.Sub use N, Qz\nfrom package.N.Top use F, T\n",
            "N.z",
            ["", ""],
            "package.N.Top",
            "package.N.Top",
        ),
        // (only one of the two has the `where` function: the place decides, not the header)
        (
            "a `where` function of `c`",
            "from A.B use F, T\nfrom A.Sub use Qz, y\n",
            "y",
            [HELPER, ""],
            "package.A.B",
            "A.B",
        ),
        (
            "a `where` function of `g`",
            "from A.B use F, T\nfrom A.Sub use Qz, y\n",
            "y",
            ["", HELPER],
            "A.B",
            "package.A.B",
        ),
        // (the control)
        (
            "nothing",
            "from A.B use F, T\nfrom A.Sub use Qz, y\n",
            "y",
            ["", ""],
            "A.B",
            "A.B",
        ),
    ] {
        let c = checked(header, other, helpers, in_c);
        let refused = decl(&c, "c");
        assert_eq!(refused.status, Status::Rejected, "{what}");
        let named = format!("this module may not unfold by name: `z` (`{in_c}.z`).");
        assert!(
            refused.notes.iter().any(|(_, note)| note.contains(&named)),
            "{what}: {:?}",
            refused.notes
        );
        let pasted = decl(&c, "d");
        assert_eq!(
            pasted.status,
            Status::Admitted,
            "{what}: {:?}",
            pasted.errors
        );
        let stuck = decl(&c, "g");
        let said = stuck.errors[0].message.to_string();
        let named = format!("antt would have to unfold `{in_g}.T`, which does not unfold here");
        assert!(said.contains(&named), "{what}: {said}");
    }
}

/// A lemma for the searches below, a type that is computed from a Boolean, and a second abstract Boolean behind the first.
const SEARCHED: &str = "abbrev plus : ℕ → ℕ → ℕ\nplus zero n = n\nplus (suc m) n = suc (plus m n)\n\n\
     plus-zero : (n : ℕ) → plus n zero ≡ n\nplus-zero zero = refl\nplus-zero (suc n) = λ i. suc (plus-zero n i)\n\n\
     abbrev Spec : Bool → ℕ → Type 0\nSpec true n = plus n zero ≡ n\nSpec false n = ℕ\n\n\
     behind : Bool\nbehind = flag\n\n\
     data Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\n";

/// A search that finds nothing because the goal is stuck asks for what the goal is stuck on: `simp`, `rw` by a term and by a lemma whose
/// argument is left open. The refusal's own words do not move.
#[test]
fn a_search_that_found_nothing_asks_for_what_the_goal_is_stuck_on() {
    let c = run(&format!(
        "{SEARCHED}by-simp : (n : ℕ) → Spec flag n\nby-simp n = simp (plus-zero) refl\n\n\
         by-rw : (n : ℕ) → Spec flag n\nby-rw n = rw (plus-zero n) refl\n\n\
         by-lemma : (n : ℕ) → Spec flag n\nby-lemma n = rw plus-zero refl\n"
    ));
    for name in ["by-simp", "by-rw", "by-lemma"] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert_eq!(asked(d), ["flag"], "{name}: {:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs, h.line.as_deref()),
            (&HelpOutcome::Admitted, 1, Some("unfolding flag")),
            "{name}: {h:?}"
        );
    }
}

/// The stuck part may stand below the goal's head, and one definition behind another: each run's refusal asks again.
#[test]
fn a_search_asks_below_the_head_and_again_after_each_run() {
    let c = run(&format!(
        "{SEARCHED}boxed : (n : ℕ) → Box (Spec behind n)\nboxed n = simp (plus-zero) (box refl)\n"
    ));
    let d = decl(&c, "boxed");
    assert_eq!(asked(d), ["behind"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs, h.line.as_deref()),
        (&HelpOutcome::Admitted, 2, Some("unfolding behind flag")),
        "{h:?}"
    );
}

/// A search that finds nothing in a goal where nothing is stuck asks for nothing, and costs no run. Nor does an abstract definition
/// count that stands in the goal and is not waited for: beneath `double`'s stuck call, which is asked for, `flag` is not looked at.
#[test]
fn a_search_asks_for_nothing_where_nothing_is_stuck() {
    let c = run(&format!(
        "{SEARCHED}plain : (n : ℕ) → n ≡ n\nplain n = simp (plus-zero) refl\n\n\
         abbrev pickℕ : Bool → ℕ\npickℕ true = zero\npickℕ false = zero\n\n\
         outer : double (pickℕ flag) ≡ double (pickℕ flag)\nouter = simp (plus-zero) refl\n"
    ));
    let d = decl(&c, "plain");
    assert_eq!(d.status, Status::Rejected);
    assert!(asked(d).is_empty() && d.unfolding_help.is_none(), "{d:?}");
    let d = decl(&c, "outer");
    assert_eq!(asked(d), ["double"], "{:?}", d.errors);
}

/// `search` and `cc` ask as the rewriting tactics do. `search`: the goal is stuck at its head. `cc`: the goal is stuck on its way to a path
/// type; or it is a path, and an end of it is stuck on `double`, which computes once the hypothesis has joined `n` to `zero`. The refusals keep their kinds.
#[test]
fn a_search_or_a_cc_that_found_no_proof_asks_for_what_the_goal_is_stuck_on() {
    use crate::elab::error::ElabErrorKind as EK;
    let c = run(&format!(
        "{SEARCHED}by-search : (n : ℕ) → Spec flag n\nby-search n = search (plus-zero)\n\n\
         no-path : (n : ℕ) → zero ≡ n → Spec flag n\nno-path n e = cc (plus-zero n)\n\n\
         by-cc : (n : ℕ) → n ≡ zero → double n ≡ zero\nby-cc n e = cc\n"
    ));
    for (name, kind, on, line) in [
        ("by-search", EK::NoProofFound, "flag", "unfolding flag"),
        ("no-path", EK::RewriteNeedsPath, "flag", "unfolding flag"),
        ("by-cc", EK::NoProofFound, "double", "unfolding double"),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert_eq!(d.errors[0].kind, kind, "{name}: {:?}", d.errors);
        assert_eq!(asked(d), [on], "{name}: {:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs, h.line.as_deref()),
            (&HelpOutcome::Admitted, 1, Some(line)),
            "{name}: {h:?}"
        );
    }
}

/// Of a run in which the search found no proof either, the note quotes the beginning alone.
#[test]
fn a_second_search_in_vain_is_quoted_in_short() {
    let c = run(&format!(
        "{SEARCHED}still : (n m : ℕ) → Spec flag n × (n ≡ m)\nstill n m = search (plus-zero)\n"
    ));
    let d = decl(&c, "still");
    let whole = help(d).refusal.as_deref().expect("the run was refused");
    let quoted = (d.notes.iter())
        .find_map(|(_, note)| note.split_once("That run's refusal: "))
        .map(|(_, quoted)| quoted);
    assert!(
        whole.len() > 600
            && quoted.is_some_and(|it| it.starts_with("`search`: no proof of") && it.len() < 400),
        "{whole}\n{quoted:?}"
    );
}

/// Where nothing in the goal is stuck they ask for nothing, and no run is made.
#[test]
fn a_search_or_a_cc_asks_for_nothing_where_nothing_is_stuck() {
    let c = run(
        "by-search : (n m : ℕ) → n ≡ m\nby-search n m = search\n\nby-cc : (n m : ℕ) → n ≡ m\nby-cc n m = cc\n",
    );
    for name in ["by-search", "by-cc"] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert!(
            asked(d).is_empty() && d.unfolding_help.is_none(),
            "{name}: {d:?}"
        );
    }
}

/// `t : keep (k ∷ … ∷ []) ≡ k ∷ … ∷ []` by `refl`, over the `n` numbers from `from` on, where `keep` is the identity on lists and abstract.
fn kept(from: usize, n: usize) -> Checked {
    let numbers: Vec<String> = (from..from + n).map(|k| k.to_string()).collect();
    let list = format!("{} ∷ []", numbers.join(" ∷ "));
    run(&format!(
        "infixr 5 ◌∷◌\ndata List : Type 0 where\n  [] : List\n  ◌∷◌ : ℕ → List → List\n\nkeep : List → List\nkeep xs = xs\n\nt : keep ({list}) ≡ {list}\nt = refl\n"
    ))
}

/// On one line the advice on a definition that does not unfold stands last, after both types, as ever. In lines the tried line stands first, and each type ends a
/// line that begins with what it is. So whoever sees only the beginning of each line sees what to write, where the two differ, and how each type begins.
#[test]
fn in_lines_what_to_do_comes_before_two_long_types() {
    let c = kept(100, 30);
    let e = &decl(&c, "t").errors[0];
    let words = e.words();
    let at = |what: &str| {
        words
            .find(what)
            .unwrap_or_else(|| panic!("no {what}: {words}"))
    };
    assert!(
        at("expected type `") < at("`keep` does not unfold here"),
        "{words}"
    );
    let lines = e.lines(0);
    assert!(
        lines[0].starts_with("write the line `unfolding keep`"),
        "{lines:#?}"
    );
    assert!(
        lines[1].starts_with("  as printed, the two types differ only where one has"),
        "{lines:#?}"
    );
    let begins = |with: &str| lines.iter().filter(|line| line.starts_with(with)).count();
    assert_eq!(
        (
            begins("  expected type `keep (100 ∷ 101 ∷ "),
            begins("  but this has type `keep (100 ∷ 101 ∷ ")
        ),
        (1, 1),
        "{lines:#?}"
    );
    // (what to write follows the fact at once: "`keep` does not unfold here: if the body needs it, " is 51 bytes)
    let at = |line: &String| line.find("name it on an `unfolding` line");
    assert!(
        lines.iter().find_map(at).is_some_and(|at| at < 70),
        "{lines:#?}"
    );
}

/// Two types that take too long to write out are quoted as far as they were written out. Those terms are
/// for the words alone: there are no terms to look through, so the advice is about what the declaration's text mentions, the refusal
/// holds that as what it may wait on, and the trial run is made as ever.
#[test]
fn two_types_that_are_not_written_out_still_get_their_advice() {
    let c = kept(100, 200);
    let d = decl(&c, "t");
    let words = d.errors[0].words();
    assert!(!words.contains(crate::elab::NOT_SHOWN), "{words}");
    assert!(!words.contains("identical"), "{}", &words[..300]);
    assert!(
        words.contains("expected type `keep (100 ∷ 101 ∷ "),
        "{words}"
    );
    assert!(words.contains(" — `keep` does not unfold here"), "{words}");
    assert!(d.errors[0].lines(0)[0].starts_with("write the line `unfolding keep`"));
    assert_eq!(asked(d), ["keep"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some("unfolding keep")),
        "{h:?}"
    );
}

/// That advice is about what the text mentions, whether or not the refusal waits on it. So it is given only where few definitions would be tried: with
/// `keep` and three that do not matter all four are named and tried together; with five, nothing is said, as a list of all the lemmas of
/// a proof would point at nothing.
#[test]
fn the_advice_for_types_that_are_not_written_out_is_bounded() {
    let numbers: Vec<String> = (100..300).map(|k| k.to_string()).collect();
    let list = format!("{} ∷ []", numbers.join(" ∷ "));
    let with = |others: usize| {
        let names: Vec<String> = (0..others).map(|k| format!("o{k}")).collect();
        let declared: String = names
            .iter()
            .map(|o| format!("{o} : ℕ\n{o} = zero\n\n"))
            .collect();
        let lets: String = names
            .iter()
            .map(|o| format!("let x{o} = {o} in "))
            .collect();
        run(&format!(
            "infixr 5 ◌∷◌\ndata List : Type 0 where\n  [] : List\n  ◌∷◌ : ℕ → List → List\n\nkeep : List → List\nkeep xs = xs\n\n{declared}t : keep ({list}) ≡ {list}\nt = {lets}refl\n"
        ))
    };
    let c = with(3);
    let mut names = asked(decl(&c, "t"));
    names.sort();
    assert_eq!(
        names,
        ["keep", "o0", "o1", "o2"],
        "{:?}",
        decl(&c, "t").errors
    );
    let c = with(4);
    let d = decl(&c, "t");
    assert!(
        asked(d).len() < 2 && !d.errors[0].words().contains("`o0`"),
        "{:?}",
        d.errors
    );
    assert!(!d.errors[0].words().contains("identical"), "{:?}", d.errors);
}

/// In a signature no `unfolding` line counts, so the hint there advises other things, what to write first.
#[test]
fn in_a_signature_the_hint_advises_unfold_in() {
    // (also of a definition that the text does not write, and at an index)
    let c = run(
        "data V : ℕ → Type 0 where\n  nil : V zero\n\nat : (n : ℕ) → V (double n) → ℕ\nat n v = n\n\n\
         index : at zero nil ≡ zero\nindex = ?\n\ntypes : (v : V zero) → at zero v ≡ zero\ntypes v = ?\n",
    );
    for name in ["index", "types"] {
        let said = decl(&c, name).errors[0].words();
        let hint = "`double` does not unfold here: in a definition's signature";
        assert_eq!(said.matches(hint).count(), 1, "{said}");
    }
    let c = run(
        "data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\ndata S : P (suc (suc zero)) → Type 0 where\n  s : (p : P (suc (suc zero))) → S p\n\nt : (q : P (double (suc zero))) → S q → ℕ\nt _ _ = zero\n",
    );
    let words = decl(&c, "t").errors[0].words().into_owned();
    assert!(
        words.contains("`double` does not unfold here: in a definition's signature, write `unfold … in` with it named around the part that has to compute, in brackets (if that leaves a blank open, as on the left of `≡`, around the whole equation); or mark `abbrev` what the type has to compute with; or define the type you need in a separate definition that has an `unfolding` line, and use its name (a signature,"),
        "{words}"
    );
}

/// The hint on a definition that does not unfold names what the text mentions, whether or not the refusal hangs on it. It leads the lines only where a
/// trial run that unfolded nothing but what it names was refused no more. Here the two lists differ in a number, so unfolding `keep` mends nothing:
/// where they differ leads, and the hint follows.
#[test]
fn a_hint_leads_only_where_a_trial_run_bore_it_out() {
    let list = |from: usize| {
        let numbers: Vec<String> = (from..from + 30).map(|k| k.to_string()).collect();
        format!("{} ∷ []", numbers.join(" ∷ "))
    };
    let c = run(&format!(
        "infixr 5 ◌∷◌\ndata List : Type 0 where\n  [] : List\n  ◌∷◌ : ℕ → List → List\n\nkeep : List → List\nkeep xs = xs\n\nt : keep ({}) ≡ {}\nt = refl\n",
        list(100),
        list(200)
    ));
    let d = decl(&c, "t");
    let help = d.unfolding_help.as_ref().expect("a trial run was made");
    assert_eq!(
        help.outcome,
        crate::report::HelpOutcome::StillRefused,
        "{help:?}"
    );
    let lines = d.errors[0].lines(0);
    assert!(!lines[0].contains("does not unfold here"), "{lines:#?}");
    assert!(lines[0].contains("the two types"), "{lines:#?}");
    let hint = lines
        .iter()
        .position(|line| line.starts_with("  `keep` does not unfold here: if the body needs it, "));
    let sentence = lines
        .iter()
        .position(|line| line.starts_with("  expected type "));
    assert!(hint.is_some() && hint < sentence, "{lines:#?}");
    // (where the trial run is admitted the hint leads: `in_lines_what_to_do_comes_before_two_long_types`)
}

/// So too the hint of a refusal that wanted a type in head form and found it stuck, "to compute this type further antt would have to unfold …". That the
/// type is stuck is known; that the cure is to make it compute is not. In `uses` a call has an argument too many, so a constructor stands where a proof is wanted: no
/// line mends that, and the sentence leads, with the constructor's type and the type that it is checked against. In `mended` the line is all that is missing, and the hint leads.
#[test]
fn a_hint_on_a_type_that_is_stuck_leads_only_where_a_trial_run_bore_it_out() {
    let c = run(
        "data Unit : Type 0 where\n  tt : Unit\n\ndata Empty : Type 0 where\n\n\
         So : Bool → Type 0\nSo true = Unit\nSo false = Empty\n\n\
         even : ℕ → Bool\neven zero = true\neven (suc n) = false\n\n\
         a-lemma-with-a-long-name-about-even-numbers : (a-number another-number : ℕ) → So (even a-number) → ℕ\n\
         a-lemma-with-a-long-name-about-even-numbers a b t = a\n\n\
         uses : (a-number another-number : ℕ) → So (even a-number) → ℕ\n\
         uses a-number another-number h = a-lemma-with-a-long-name-about-even-numbers a-number another-number true h\n\n\
         Two : Type 0\nTwo = Bool\n\nmended : Two\nmended = true\n",
    );
    let hint = "to compute this type further antt would have to unfold `";
    let d = decl(&c, "uses");
    assert_eq!(d.errors[0].kind.name(), "ConstructorOfWrongType");
    assert_ne!(help(d).outcome, HelpOutcome::Admitted, "{:?}", help(d));
    let lines = d.errors[0].lines(0);
    assert!(
        lines[0].starts_with("`true`, a constructor of `Bool`, is checked against `So (even a-number)`, which is not a data type"),
        "{lines:#?}"
    );
    assert!(
        lines[1..]
            .iter()
            .any(|line| line.trim_start().starts_with(hint)),
        "{lines:#?}"
    );
    // (on one line nothing moves: the hint stands after the sentence, as ever)
    let words = d.errors[0].words();
    assert!(
        words.find("is checked against") < words.find(hint),
        "{words}"
    );
    let d = decl(&c, "mended");
    assert_eq!(
        d.errors[0].kind.name(),
        "ConstructorOfWrongType",
        "{:?}",
        d.errors
    );
    assert_eq!(help(d).outcome, HelpOutcome::Admitted, "{:?}", help(d));
    let (lines, line) = (d.errors[0].lines(0), "write the line `unfolding ");
    assert!(lines[0].starts_with(line), "{lines:#?}");
    // (the first refusal of a declaration has the line, and the hint leads the others: the run got past them all)
    let c = run(
        "Two : Type 0\nTwo = Bool\n\nrecord R : Type 0 where\n  first-field : Two\n  second-field : Two\n\nboth : R\nboth = record { first-field = true ; second-field = false }\n",
    );
    let d = decl(&c, "both");
    assert_eq!(help(d).outcome, HelpOutcome::Admitted, "{:?}", help(d));
    assert_eq!(d.errors.len(), 2, "{:?}", d.errors);
    for (e, first) in d.errors.iter().zip([line, hint]) {
        assert!(e.lines(0)[0].starts_with(first), "{:#?}", e.lines(0));
    }
}

/// What a trial run adds to the line is what stands between the two normal forms. The hint names what the text mentions and the printed terms show. The
/// two can differ. Here the run that is admitted unfolds `secret`, which the text does not mention, and the hint is about `double`, which stands alike on
/// both sides: no run bore that hint out, so it does not lead.
#[test]
fn a_trial_run_that_unfolded_something_else_bears_no_hint_out() {
    let c = run(
        "data P : Type 0 where\n  mk : ℕ → ℕ → P\n\nsecret : ℕ\nsecret = zero\n\nabbrev shown : ℕ\nshown = secret\n\nt : mk (double zero) shown ≡ mk (double zero) zero\nt = refl\n",
    );
    let d = decl(&c, "t");
    let help = d.unfolding_help.as_ref().expect("a trial run was made");
    assert_eq!(
        help.outcome,
        crate::report::HelpOutcome::Admitted,
        "{help:?}"
    );
    let added: Vec<Option<&str>> = (help.added.iter())
        .map(|a| a.declared_as.as_deref())
        .collect();
    assert_eq!(added, [Some("secret")], "{help:?}");
    let lines = d.errors[0].lines(0);
    assert!(
        lines.len() > 1 && !lines[0].contains("does not unfold here"),
        "{lines:#?}"
    );
    assert!(
        lines
            .iter()
            .any(|line| line.starts_with("  `double` does not unfold here: ")),
        "{lines:#?}"
    );
}

/// A trial run that leaves only the text's own holes was refused no more, so its line leads as an admitted one's does.
#[test]
fn the_line_of_a_trial_run_that_leaves_only_holes_leads() {
    let numbers: Vec<String> = (100..130).map(|k| k.to_string()).collect();
    let list = format!("{} ∷ []", numbers.join(" ∷ "));
    let c = run(&format!(
        "infixr 5 ◌∷◌\ndata List : Type 0 where\n  [] : List\n  ◌∷◌ : ℕ → List → List\n\nkeep : List → List\nkeep xs = xs\n\nt : (keep ({list}) ≡ {list}) × ℕ\nt = (refl , ?)\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected, "{:?}", d.errors);
    assert_eq!(
        help(d).outcome,
        HelpOutcome::HolesLeft,
        "{:?}",
        d.unfolding_help
    );
    let lines = d.errors[0].lines(0);
    assert!(
        lines[0].starts_with("write the line `unfolding keep`"),
        "{lines:#?}"
    );
}

/// A definition that the module may not unfold does not end the search for what a refusal waits on. The found side comes from a lemma of a
/// `mod _` block, and its head is the block's own `abbrev`, cited by its twin, which has as many arguments as the call on the other side. Beneath them
/// stand two transparent calls of unlike lengths, which hide `sealed`, and a metavariable against a call of `barred`, which this module may not unfold. No line of
/// this module can name `barred`: the search goes on, and the line that is needed is tried.
#[test]
fn what_may_not_be_unfolded_does_not_end_the_search() {
    let low = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data E : ℕ → ℕ → Type 0 where
  mkE : (a b : ℕ) → E a b

pub data W : ℕ → Type 0 where
  mkW : (n : ℕ) → W n

abbrev pub Ent : ℕ → ℕ → Type 0
Ent a b = E a b

pub trans : {a b c : ℕ} → Ent a b → Ent b c → Ent a c
trans {a} {b} {c} _ _ = mkE a c

pub barred : ℕ → ℕ
barred n = n

unfoldable pub sealed : ℕ → ℕ
sealed n = n

abbrev pub longer : ℕ → ℕ → ℕ
longer n _ = sealed n

abbrev pub shorter : ℕ → ℕ
shorter n = n

mod _ (k : ℕ) (w : W k) where
  abbrev pub Ent' : ℕ → ℕ → Type 0
  Ent' a b = E a b

  pub lem : (n : ℕ) → Ent' (longer n zero) (barred n)
  lem n = mkE (longer n zero) (barred n)
";
    let app = "\
from L.Low use ℕ, zero, E, mkE, W, Ent, trans, barred, sealed, shorter, lem

t : (k : ℕ) (w : W k) (n : ℕ) → Ent (shorter n) (barred n)
t k w n = trans (lem k w n) (mkE _ _)
";
    let c = antt_terms::with_large_stack(move |stack| {
        let low = [("L.Low".to_string(), low.to_string())];
        let modules = &mut MemoryModules(low.into_iter().collect());
        check_with(app, "L.App", modules, CheckOptions::on(stack))
    });
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    let h = help(d);
    assert_eq!(h.outcome, HelpOutcome::Admitted, "{h:?}");
    assert_eq!(h.line.as_deref(), Some("unfolding sealed"));
}

/// The walk between a refusal's two sides puts a twin's body in for its call. The found side comes from a lemma of a `mod _` block, and is
/// a call of the block's own `abbrev`, cited by its twin: one argument, against the two of `E n n`. Left folded, the two are unlike, and nothing is asked for; no
/// head form is computed either, since the side holds something undetermined. With the body put in it is `E (sealed ?) (sealed ?)`, and `sealed` stands against `n`.
#[test]
fn a_twins_call_is_read_through() {
    let low = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data E : ℕ → ℕ → Type 0 where
  mkE : (a b : ℕ) → E a b

pub data W : ℕ → Type 0 where
  mkW : (n : ℕ) → W n

unfoldable pub sealed : ℕ → ℕ
sealed n = n

mod _ (k : ℕ) (w : W k) where
  abbrev pub Both : ℕ → Type 0
  Both a = E a a

  pub lem : (n : ℕ) → Both (sealed n)
  lem n = mkE (sealed n) (sealed n)
";
    let app = "\
from L.Low use ℕ, E, W, sealed, lem

t : (k : ℕ) (w : W k) (n : ℕ) → E n n
t k w n = lem k w _
";
    let c = antt_terms::with_large_stack(move |stack| {
        let low = [("L.Low".to_string(), low.to_string())];
        let modules = &mut MemoryModules(low.into_iter().collect());
        check_with(app, "L.App", modules, CheckOptions::on(stack))
    });
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    let h = help(d);
    assert_eq!(h.outcome, HelpOutcome::Admitted, "{h:?}");
    assert_eq!(h.line.as_deref(), Some("unfolding sealed"));
}

/// The sentences on why no `use` line can be written state a module's name as a text must write it: a library called `package` and a module called `open` are spelled like
/// keywords: a text has `«package».open` for the path (after a dot a name needs no marks), and `mod «open»`.
#[test]
fn a_module_spelled_like_a_keyword_is_stated_as_a_text_writes_it() {
    let base = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Two : ℕ → ℕ → Type 0 where\n  two : (m n : ℕ) → Two m n\n";
    let check = |root: &str, open: &str, kid: Option<&str>, uses: &str| {
        let mut modules: Map<String, String> = [
            ("package", root),
            ("package.Base", base),
            ("package.open", open),
            (
                "package.C",
                // (the path as the sentences state it: so it is read back)
                "from «package».Base use ℕ\nfrom «package».open use function\nabbrev pub through : ℕ\nthrough = function\n",
            ),
        ]
        .into_iter()
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
        if let Some(kid) = kid {
            modules.insert("package.open.Kid".to_string(), kid.to_string());
        }
        let text = format!(
            "from «package».Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two (suc zero) through\nt = two (suc zero) (suc (suc zero))\n"
        );
        antt_terms::with_large_stack(move |stack| {
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            check_with(
                &text,
                "M",
                &mut MemoryModules(modules),
                CheckOptions::on(stack),
            )
        })
    };
    let public = "from «package».Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n";
    // the module is private; then the definition is
    for (c, begins) in [
        (
            check(
                "pub mod Base\nmod «open»\npub mod C\n",
                public,
                None,
                "from «package».C use through\n",
            ),
            "No `use` line of this file can bring `«package».open.function` in from `«package».open`: module `«package».open` is private to `«package»` and the modules below it: to be named from elsewhere it wants `pub mod «open»` in `«package»`",
        ),
        (
            check(
                "pub mod Base\npub mod «open»\npub mod C\n",
                "pub mod Kid\nfrom «package».Base use ℕ, zero, suc\nunfoldable function : ℕ\nfunction = suc (suc zero)\n",
                Some(
                    "from «package».Base use ℕ\nfrom «package».«open» use function\nabbrev pub through : ℕ\nthrough = function\n",
                ),
                "from «package».«open».Kid use through\n",
            ),
            "No `use` line of this file can bring `«package».open.function` in from `«package».open`: it is private to `«package».open` and the modules below it, and to be named from here it wants `pub` where `«package».open` declares it",
        ),
    ] {
        let h = help(decl(&c, "t"));
        assert_eq!(h.no_use_line.len(), 1, "{h:?}");
        assert!(h.no_use_line[0].starts_with(begins), "{:?}", h.no_use_line);
        // (nowhere in the sentence does the library's name stand raw)
        let bare = h.no_use_line[0].replace("«package»", "");
        assert!(!bare.contains("package"), "{:?}", h.no_use_line);
    }
}

/// The sentences on why a module cannot be named: each states a module as a text must write it, its head too. The last is antt's own advice for a path behind
/// `package.`, not `package.package.open`, which antt refuses.
#[test]
fn why_a_module_cannot_be_named_states_it_as_a_text_writes_it() {
    use crate::message::{ImportRefused, PathCame, WhyNot};
    let said =
        |written: &str, why: WhyNot| ImportRefused::new(written, Some("user.S"), why).words();
    for (is, ought) in [
        (
            said(
                "package.open",
                WhyNot::private("package", "open", Some("package.in"), false),
            ),
            "module `«package».open`: is private to `«package»` and the modules below it: to be named from `«package».in` it wants `pub mod «open»` in `«package»`",
        ),
        (
            said(
                "package.open",
                WhyNot::not_passed_on("package.open", "package", "open"),
            ),
            "module `«package».open` is private to `«package»` and the modules below it, so `pub use` cannot pass it on: it wants `pub mod «open»` in `«package»`, or `use` here without `pub`",
        ),
        (
            said("in", WhyNot::no_plugin("package")),
            "module `«in»`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `«package»` here; check or format this file with the program that embeds antt together with that plug-in (antt's docs/surface-syntax.md, on imported syntax)",
        ),
    ] {
        assert_eq!(is, ought);
    }
    let no_child = said(
        "package.in",
        WhyNot::no_child_to_give_syntax("package", "in"),
    );
    assert!(
        no_child.starts_with("module `«package».in`: module `«package»` has no child `«in»`, "),
        "{no_child}"
    );
    let beginning = said("in", WhyNot::no_such_beginning("in", "package", false));
    assert!(
        beginning.starts_with("module `«in»`: not found: `«in»` is no child of "),
        "{beginning}"
    );
    let behind = said(
        "open",
        WhyNot::at_the_top("open", "package", PathCame::BehindPackage),
    );
    assert!(
        behind.ends_with("The module `«open»` of `«package»` is written `package.«package».open`"),
        "{behind}"
    );
    // (that spelling is read)
    let modules: Map<String, String> = [
        ("package", "pub mod «open»\npub mod Up\n"),
        ("package.open", "pub data One : Type 0 where\n  one : One\n"),
        (
            "package.Up",
            "from package.«package».open use One, one\npub it : One\nit = one\n",
        ),
    ]
    .into_iter()
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .collect();
    let c = antt_terms::with_large_stack(move |stack| {
        check_with(
            "from «package».Up use it\nfrom «package».open use One\nt : One\nt = it\n",
            "M",
            &mut MemoryModules(modules),
            CheckOptions::on(stack),
        )
    });
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
}

/// The rest of the note: the whole name by which it tells of a definition that it has no name for has its module as a text must write it.
#[test]
fn the_notes_whole_names_state_a_module_as_a_text_writes_it() {
    let base = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Two : ℕ → ℕ → Type 0 where\n  two : (m n : ℕ) → Two m n\n";
    let modules: Map<String, String> = [
        ("package", "pub mod Base\nmod «open»\npub mod C\n"),
        ("package.Base", base),
        (
            "package.open",
            "from «package».Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n",
        ),
        (
            "package.C",
            "from «package».Base use ℕ\nfrom «package».open use function\nabbrev pub through : ℕ\nthrough = function\n",
        ),
    ]
    .into_iter()
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .collect();
    let c = antt_terms::with_large_stack(move |stack| {
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
        check_with(
            "from «package».Base use ℕ, zero, suc, Two, two\nfrom «package».C use through\n\nt : Two (suc zero) through\nt = two (suc zero) (suc (suc zero))\n",
            "M",
            &mut MemoryModules(modules),
            CheckOptions::on(stack),
        )
    });
    let d = decl(&c, "t");
    let note = (d.notes.iter().map(|(_, n)| n.as_str()))
        .find(|n| n.contains("Added: "))
        .expect("the help's note");
    assert!(note.contains("Added: `«package».open.function`."), "{note}");
    assert!(
        note.contains("may write for `«package».open.function`."),
        "{note}"
    );
    assert!(!note.replace("«package»", "").contains("package"), "{note}");
}

/// An import cycle is told by the modules' names as a text must write them.
#[test]
fn an_import_cycle_states_its_modules_as_a_text_writes_them() {
    let modules: Map<String, String> = [
        ("package", "pub mod A\npub mod B\n"),
        (
            "package.A",
            "from «package».B use b\npub data One : Type 0 where\n  a : One\n",
        ),
        (
            "package.B",
            "from «package».A use a\npub data Two : Type 0 where\n  b : Two\n",
        ),
    ]
    .into_iter()
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .collect();
    let c = antt_terms::with_large_stack(move |stack| {
        check_with(
            "from «package».A use a\n",
            "M",
            &mut MemoryModules(modules),
            CheckOptions::on(stack),
        )
    });
    let said = format!("{:?}", c.stopped.as_ref().map(|e| e.message.finding()));
    assert!(
        said.contains("import cycle: «package».A → «package».B → «package».A"),
        "{said}"
    );
}

/// The help of a refusal that is kept is read from the record, and is not worded again. The run that made it could not tell whether a line may write a path; a later run could, and says what the first said.
#[test]
fn the_help_of_a_kept_refusal_is_not_worded_again() {
    let dir = std::env::temp_dir().join(format!("antt-help-kept-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let m = "from L.Base use ℕ, zero, suc, Two, two\nuse L.A\nfrom L.C use through\n\nt : Two A.function through\nt = two (suc zero) (suc (suc zero))\n";
    let run = |above: &str, no_whole_path: bool| {
        let mut texts = two_functions();
        texts.insert("M".to_string(), m.to_string());
        texts.insert("Q".to_string(), format!("use M\n{above}"));
        let dir = dir.clone();
        antt_terms::with_large_stack(move |stack| {
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(no_whole_path);
            let opts = CheckOptions {
                cache: Some(crate::session::Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            let roots = ["M".to_string(), "Q".to_string()];
            let checked = crate::session::check_modules(&roots, &mut MemoryModules(texts), opts);
            let m = checked.expect("the session opens");
            let m = m
                .modules
                .into_iter()
                .find(|m| m.name == "M")
                .expect("reported");
            let t = m
                .decls
                .into_iter()
                .find(|d| d.name == "t")
                .expect("its row");
            (m.checked_file, t.unfolding_help.expect("its help").line)
        })
    };
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    assert_eq!(run("", true).1, None);
    assert!(matches!(run("", true), (Held(StandsAsJudged), None)));
    let (came, line) = run("-- an edit\n", false);
    assert!(matches!(came, Held(_)) && !matches!(came, Held(StandsAsJudged)));
    assert_eq!(line, None);
    let _ = std::fs::remove_dir_all(&dir);
}

/// The names on the line of `d`'s refusal that tells what is sealed.
fn sealed(d: &DeclReport) -> Option<String> {
    let said = d.errors[0].words();
    let line = said.split("an `unfolding` line may name them: ").nth(1)?;
    Some(line.lines().next()?.replace(['`', ','], ""))
}

/// `vin` and `vproj` ask for what the type is stuck on.
#[test]
fn a_form_of_a_v_type_asks_for_what_its_type_is_stuck_on() {
    let c = run(
        "P : ℕ ≡ ℕ\nP = refl\n\nup : (i : 𝕀) → P i\nup i = vin i zero zero\n\ndown : (i : 𝕀) → P i → ℕ\ndown i x = vproj i x zero\n",
    );
    for name in ["up", "down"] {
        assert_eq!(asked(decl(&c, name)), ["P"], "{name}");
    }
}

/// A call asks for what its goal, its list and the types around name: a line tells that, with no trial.
#[test]
fn a_call_asks_for_what_its_types_name() {
    let more = "axiom ax : ℕ → ℕ\n\nabbrev wrap : ℕ\nwrap = double zero\n\nsame : (n : ℕ) → n ≡ n\nsame n = refl\n\naxiom listed : (n : ℕ) → ax n ≡ twice zero\n\n";
    let hypothesis = "(n : ℕ) → n ≡ double zero → same n ≡ same (n) → ax n ≡ ax n → n ≡ zero";
    let of = |ty: &str, line: &str, body: &str| {
        let c = run(&format!("{more}t : {ty}\n{line}t n e p q = {body}\n"));
        let d = decl(&c, "t");
        let line = d.unfolding_help.as_ref().and_then(|it| it.line.clone());
        (asked(d).join(" "), sealed(d), line)
    };
    let (told, tried) = (Some("double".into()), Some("unfolding double".into()));
    let double = || "double".to_string();
    assert_eq!(of(hypothesis, "", "cc"), (double(), told.clone(), None));
    let row = "first_of (assumption, cc)";
    assert_eq!(of(hypothesis, "", row), (double(), told.clone(), None));
    // (what the goal is stuck on is tried, as ever)
    let stuck = hypothesis.replace("→ n ≡ zero", "→ double zero ≡ zero");
    assert_eq!(of(&stuck, "", "cc"), (double(), None, tried.clone()));
    let behind = hypothesis.replace("→ n ≡ zero", "→ wrap ≡ zero");
    assert_eq!(of(&behind, "", "cc"), (double(), None, tried));
    assert_eq!(of(hypothesis, "", "cc steps 1"), (double(), told, None));
    let opened = of(hypothesis, "unfolding double\n", "cc steps 1");
    assert_eq!(opened, (String::new(), None, None));
    // (a signature is read with nothing unfolded)
    let c = run("t : (p : double zero ≡ zero) → p ≡ (cc steps 1) → ℕ\nt p q = zero\n");
    assert_eq!(sealed(decl(&c, "t")), None);
    // (the goal's first, then the list's, then the nearest; four at most)
    let many = "(n : ℕ) → Pick flag → n ≡ double zero → n ≡ ax n → flag ≡ flag";
    let told = of(many, "", "cc (listed n) steps 1").1;
    assert_eq!(told.as_deref(), Some("flag twice double Pick"));
}

/// So too where the run's limit stops the call, and where the host wants no help; a name is told only if the text can write it on a line.
#[test]
fn what_is_sealed_is_told_where_no_trial_runs() {
    let text = format!(
        "{PRE}{HEAVY}t : (n : ℕ) → n ≡ double zero → big (big (big (suc (suc zero)))) ≡ n → n ≡ zero\nt n e p = cc\n"
    );
    let lib = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\n\
               mod X where\n  unfoldable pub one : ℕ\n  one = zero\n\n  unfoldable pub two : ℕ\n  two = zero\n\n\
               pub from X use one\nunfoldable pub from X use two as other\n\npub shut : ℕ\nshut = zero\n";
    let uses = "from L use ℕ, P, one, other, shut\n\nt : P one → P shut → P other\nt p q = search steps 1\n";
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(20_000);
        let unhelped = CheckOptions {
            no_advice: true,
            ..CheckOptions::on(stack)
        };
        let short = text.replace("→ big (big (big (suc (suc zero)))) ≡ n ", "→ n ≡ n ");
        for (text, options) in [(&text, CheckOptions::under(limits)), (&short, unhelped)] {
            let c = check_file_with(text, options);
            let d = decl(&c, "t");
            assert_eq!(
                (asked(d), sealed(d)),
                (vec!["double".into()], Some("double".into()))
            );
            assert!(d.unfolding_help.is_none());
        }
        let mut lib = MemoryModules([("L".to_string(), lib.to_string())].into_iter().collect());
        let c = check_with(uses, "M", &mut lib, CheckOptions::on(stack));
        let d = decl(&c, "t");
        assert_eq!(
            (asked(d), sealed(d)),
            (vec!["two".into()], Some("other".into()))
        );
        // (by its own path, if no line names its module)
        let far = "pub data ℕ : Type 0 where\n  zero : ℕ\n\nunfoldable pub f : ℕ\nf = zero\n";
        let near =
            "from A use ℕ, f\n\naxiom pub P : ℕ → Type 0\n\nabbrev pub G : Type 0\nG = P f → P f\n";
        let both = [("A", far), ("B", near)].map(|it| (it.0.to_string(), it.1.to_string()));
        let text = "from B use G\n\nt : G\nt p = cc steps 1\n";
        let mut both = MemoryModules(both.into_iter().collect());
        let c = check_with(text, "M", &mut both, CheckOptions::on(stack));
        assert_eq!(sealed(decl(&c, "t")).as_deref(), Some("A.f"));
    });
}
