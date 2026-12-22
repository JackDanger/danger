// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The look-up of an omitted `⦃x⦄` (spec §4.11a): the words of its refusals, what `use` brings, and what the cache goes by.
//! (What is admitted and refused in one file: `fixtures/surface/*/core/AnOmittedInstance*.antt`.)

use super::matter_term::{check, short};
use crate::records::ReadKind;
use crate::session::{
    Cache, CheckOptions, MemoryModules, NotUsed, RecordUse, Status, check_modules,
};

const CLASS: &str = "\
pub data N : Type 0 where
  z : N
  s : N → N

pub record C (A : Type 0) : Type 0 where
  pub tag : N

abbrev pub tag : (A : Type 0) ⦃c : C A⦄ → N
tag A ⦃c⦄ = c.tag

";

const UP: &str = "instance abbrev pub up : C N\nup = record { tag = z }\n\n";
const DOWN: &str = "instance abbrev pub down : C N\ndown = record { tag = s z }\n\n";

/// Of fits that convert the same one is taken, wherever the line stands that brings them. The file's own come last. Of one instance at two lines' terms it is the upper line's.
#[test]
fn a_late_line_brings_instances_by_their_whole_names() {
    let two = "abbrev pub keep : N → N → N\nkeep a _ = a\n\naxiom pub ax : N\n\ninstance abbrev pub a : C N\na = record { tag = z }\n\n\
        instance abbrev pub b : C N\nb = record { tag = keep z ax }\n\npub instances S = (b, a)\n";
    let two = format!(
        "{two}\npub mod P (n : N) where\n  instance abbrev pub i : C N\n  i = record {{ tag = n }}\n"
    );
    let (plain, with_ax) = ("Up.P z use i as", "Up.P (keep z ax) use i as");
    let [v, w] = ["v", "w"].map(|name| [format!("{plain} {name}"), format!("{with_ax} {name}")]);
    let own = "mod O where\n  instance abbrev pub o : Up.C N\n  o = record { tag = Up.keep Up.z Up.ax }\n";
    for (header, block, lines) in [
        ("S", "_", ["Up use"; 2]),
        ("z", "_", ["Up use S", "Up use"]),
        ("z", "X", ["Up use S", "Up use"]),
        ("b", "_", ["Up use a", "Up use"]),
        ("a", "_", ["O use o", "Up use"]),
        ("z, keep, ax", "_", [&*v[0], &*w[1]]),
        ("z, keep, ax", "_", [&*w[0], &*v[1]]),
        ("z, keep, ax\nfrom F use i", "_", [&*v[1], "Up use"]),
    ] {
        let [one, other] = lines;
        let top = format!(
            "from Up use N, tag, {header}\n\n{own}\nmod {block} where\n  from {one}\n  from {other}\n  t : N\n  t = tag N\n"
        );
        let (up, facade) = (format!("{CLASS}{two}"), "pub from Up.P Up.z use i\n".into());
        let c = run(&[("Up", up), ("F", facade), ("Top", top.clone())], None);
        let decls = &c.module("Top").expect("reported").decls;
        let t = decls.last().expect("declared");
        assert!(
            t.errors.is_empty() && t.depends_on_axioms.is_empty(),
            "{top}{t:?}"
        );
    }
}

/// Two that fit beneath the binders of a type are shown without those binders' variables, and a variable that no clause binds is told of.
#[test]
fn two_that_fit_are_shown_as_the_text_can_write_them() {
    let text = "set : (A : Type 0) ⦃s : IsSet A⦄ → N\nset A = z\n\nt : (A : Type 0) ⦃a b : IsSet A⦄ → N\nt A = set A\n";
    let c = check(format!("{CLASS}{text}"));
    let said = c.decls.last().expect("t").errors[0].message.to_string();
    assert!(
        said.contains("fit `IsSet A` and are not equal: `b` and `a`"),
        "{said}"
    );
    assert!(said.contains("name there first: `⦃name = …⦄`"), "{said}");
    // (an instance's implicit arguments stay)
    let other = "mod _ (B : Type 0) (w : IsSet B) where\n  instance e : {x y : B} → IsProp (Path B x y)\n  e {x} {y} = w x y\n\n  u : ⦃a : IsSet B⦄ → N\n  u = set B\n";
    let c = check(format!("{CLASS}{text}\n{other}"));
    let said = c.decls.last().expect("u").errors[0].message.to_string();
    assert!(said.contains("`a x y` and `e {x = x} {y = y}`"), "{said}");
}

/// Each row: a text after [`CLASS`], which ends in `t`; the form of the reason; the words between "is left out, and" and the advice.
#[test]
fn each_reason_has_its_words() {
    for (text, form, words) in [
        (
            "t : N\nt = tag N\n",
            "none-fits",
            "no instance in scope fits",
        ),
        (
            "instance p : {A : Type 0} ⦃c : C A⦄ → C (A × A)\np = record { tag = z }\n\nt : N\nt = tag (N × N)\n",
            "none-fits",
            "no instance in scope fits: one of them needs `C N`, and nothing fits that",
        ),
        (
            "record D (A : Type 0) : Type 0 where\n  d : N\n\nrecord E (A : Type 0) : Type 0 where\n  e : N\n\n\
             instance p : {A : Type 0} ⦃d : D A⦄ → C A\np = record { tag = z }\n\ninstance q : {A : Type 0} ⦃e : E A⦄ → D A\nq = record { d = z }\n\nt : N\nt = tag N\n",
            "none-fits",
            "no instance in scope fits: one of them needs `D N`, and nothing fits that",
        ),
        (
            "t : ⦃a : C N⦄ ⦃b : C N⦄ → N\nt = tag N\n",
            "two-fit",
            "two instances fit `C N` and are not equal: `b` and `a`",
        ),
        (
            "t : ⦃a : N → C N⦄ → N\nt = tag N\n",
            "argument-left-open",
            "the instance `a` may fit `C N`, but that type does not show what each of its arguments is",
        ),
        (
            "data D : Type 0 where\n  a b : D\n\nf : ⦃d : D⦄ → N\nf = z\n\nt : ⦃c : D⦄ ⦃e : D⦄ → N\nt ⦃c⦄ = elim c [ a ↦ f | b ↦ z ]\n",
            "is-taken-apart",
            "the instance `c` fits `D`, but in the cases of an `elim` on it with no motive a look-up takes neither it nor an instance that differs from it",
        ),
        (
            "instance p : {A : Type 0} ⦃c : C (A × A)⦄ → C A\np = record { tag = z }\n\nt : N\nt = tag N\n",
            "premise-not-followed",
            "the instance `p` needs `C ((N × N) × (N × N))`, which is not looked up, because `p` would fill a premise of `p` that can lead back to itself through the instances in scope, and need not get smaller on the way",
        ),
        (
            "record P (n : N) : Type 0 where\n  p : N\n\nshut : C N → N\nshut c = z\n\ninstance p : ⦃c : C N⦄ → P (shut c)\np = record { p = z }\n\nf : (n : N) ⦃p : P n⦄ → N\nf n = z\n\nt : C N → N\nt c = f (shut c)\n",
            "goal-names-another",
            "the instance `p` needs `C N`, for which that type names something that is not the instance in scope",
        ),
        (
            "t : ⦃a : (i : 𝕀) → C N⦄ → N\nt = tag N\n",
            "binds-a-dimension",
            "`C N`, or an instance that may fit it, binds a dimension or a cofibration, which the look-up does not enter",
        ),
        (
            "f : ⦃c : N → C N⦄ → N\nf = z\n\nt : ⦃a : (X : Type 0) → X⦄ → N\nt = f\n",
            "ends-in-an-argument",
            "the result type of the instance `a` is one of its arguments or is computed from one, so it may fit the whole function type `N → C N` or only what that returns",
        ),
        (
            "instance p : C N\np = record { tag = z }\n\npub t : Id N (tag N) (tag N)\nt = refl\n",
            "is-private",
            "what fits holds the instance `p`, which is not marked `pub`, while other modules read this text",
        ),
        (
            "instance p : C N\np = record { tag = z }\n\nabbrev pub t : N\nt = tag N\n",
            "is-private",
            "what fits holds the instance `p`",
        ),
        (
            "p : N\np = z\n\ninstance abbrev q : C N\nq = record { tag = p }\n\nabbrev pub t : N\nt = tag N\n",
            "is-private",
            "what fits holds the instance `q`, an `abbrev` whose body leads to `p`, which is private, while other modules read this text",
        ),
        (
            "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nf : {A : Type 0} ⦃c : C A⦄ → At A\nf = at\n\nt : ⦃a : C N⦄ (b : C N) → At N ⦃c = b⦄\nt b = f\n",
            "differs-from-the-types",
            "the instance that fits, `a`, is not the one that the types here speak of",
        ),
    ] {
        let src = format!("{CLASS}{text}");
        let c = check(src.clone());
        let e = &c.decls.last().expect("t").errors[0];
        let (matter, said) = (short(e, &src), e.message.to_string());
        assert_eq!(matter["code"], "instance-is-not-filled", "{said}");
        assert_eq!(matter["why"]["form"], form, "{said}");
        let private = form == "is-private";
        assert_eq!(
            said.contains("mark `p` `pub`, or `abbrev`"),
            private,
            "{said}"
        );
        let forced = form == "differs-from-the-types";
        assert_eq!(said.contains("` or `⦃c = _⦄`"), forced, "{said}");
        assert!(
            said.contains(&format!("is left out, and {words}")),
            "{said}"
        );
    }
}

/// A refusal for a ring names the ring, and a variable that fits.
#[test]
fn beside_a_ring_what_fits_is_offered() {
    let text = "record D (A : Type 0) : Type 0 where\n  d : N\n\ninstance p : {A : Type 0} ⦃d : D A⦄ → C A\np = record { tag = z }\n\n\
                instance q : {A : Type 0} ⦃c : C A⦄ → D A\nq = record { d = z }\n\nt : ⦃h : C N⦄ → N\nt ⦃h⦄ = tag N\n";
    let t = check(format!("{CLASS}{text}")).decls.pop().expect("t");
    let said = t.errors[0].message.to_string();
    for words in ["write one that fits, `⦃c = h⦄`", "(through `p`, `q`)"] {
        assert!(said.contains(words), "{said}");
    }
}

/// Where a premise grows, the refusal names a shortest way back.
#[test]
fn a_way_back_is_named() {
    let text = "record D (A : Type 0) : Type 0 where\n  d : N\n\nrecord E (A : Type 0) : Type 0 where\n  e : N\n\n\
                record F (A : Type 0) : Type 0 where\n  f : N\n\ninstance p : {A : Type 0} ⦃d : D (A × A)⦄ → C A\np = record { tag = z }\n\n\
                instance q : {A : Type 0} ⦃e : E A⦄ → D A\nq = record { d = z }\n\ninstance long : {A : Type 0} ⦃f : F A⦄ → E A\nlong = record { e = z }\n\n\
                instance r : {A : Type 0} ⦃c : C A⦄ → F A\nr = record { f = z }\n\ninstance short : {A : Type 0} ⦃c : C A⦄ → E A\nshort = record { e = z }\n\nt : N\nt = tag N\n";
    let t = check(format!("{CLASS}{text}")).decls.pop().expect("t");
    let said = t.errors[0].message.to_string();
    assert!(said.contains("on the way (through `short`)"), "{said}");
}

/// The way is sought for the premise that is told alone, not for those of candidates that end apart.
#[test]
fn a_way_back_is_sought_once() {
    let each = |k| {
        format!(
            "data W{k} (A : Type 0) : Type 0 where\n\ninstance axiom i{k} : {{A : Type 0}} ⦃p : K (W{k} A)⦄ ⦃q : No⦄ → C A\n\n\
             instance axiom j{k} : {{A : Type 0}} ⦃p : K (W{k} A)⦄ ⦃q : No⦄ → K A\n\n"
        )
    };
    let text = format!(
        "{CLASS}record No : Type 0 where\n  c : N\n\nrecord K (A : Type 0) : Type 0 where\n  k : N\n\n{}instance axiom e : {{A : Type 0}} ⦃p : C A⦄ ⦃q : No⦄ → K A\n\n\
         instance axiom n : C N\n\n\
         t : N → N\nt = tag N\n",
        String::from_iter((0..30).map(each))
    );
    let t = check(text).decls.pop().expect("t");
    assert_eq!(t.status, Status::Rejected);
    assert!(t.steps.elaboration < 19_000, "{}", t.steps.elaboration);
}

/// Two matches on different variables are apart before their cases are written out.
#[test]
fn matches_on_other_variables_cost_little() {
    let all = |n, it: &dyn Fn(u32) -> String| String::from_iter((0..n).map(it));
    let text = format!(
        "{CLASS}data K : Type 0 where\n{}\ndata B : Type 0 where\n  b : B\n\nrecord Q (x : K) (X Y : Type 0) : Type 0 where\n\n\
         abbrev El : K → Type 0 → Type 0\nEl x T = elim x [ k0 ↦ T | _ ↦ Q k0 T T ]\n\n\
         abbrev If : B → Type 0\nIf y = elim y [ b ↦ B ]\n\nrecord D (S T : Type 0) : Type 0 where\n  d : N\n\n\
         instance axiom n : C N\n\n\
         instance axiom c : {{x : K}} {{X Y : Type 0}} ⦃d : D (El x N) (El x B)⦄ ⦃c : C Y⦄ → C (Q x X Y)\n\n\
         instance axiom d : {{x : K}} {{X S T : Type 0}} ⦃c : C S⦄ → D (Q x X S) T\n\n\
         t : (x : K) ⦃h : D (El x N) (El x B)⦄ ({}: B) → N\nt x {}= tag {}N{}\n",
        all(200, &|k| format!("  k{k} : K\n")),
        all(30, &|k| format!("y{k} ")),
        all(30, &|k| format!("y{k} ")),
        all(30, &|k| format!("(Q x (If y{k}) ")),
        ")".repeat(30)
    );
    let t = check(text).decls.pop().expect("t");
    assert_eq!(t.status, Status::Admitted);
    assert!(t.steps.elaboration < 20_000, "{}", t.steps.elaboration);
}

/// Two roads to one goal behind a binder meet: the binder has one variable.
#[test]
fn goals_behind_a_binder_do_not_double() {
    let each = |own, class| {
        format!(
            "record {class} (n w x : N) : Type 0 where\n  c : N\n\ninstance axiom {own}0 : {{w x : N}} → {class} z w x\n\n"
        )
    };
    let step = |own, class| {
        format!(
            "instance axiom {own} : {{n w x : N}} ⦃a : (y : N) → G n x y⦄ ⦃b : (y : N) → H n x y⦄ → {class} (s n) w x\n\n"
        )
    };
    let text = format!(
        "{CLASS}{}{}{}{}abbrev want : (X : Type 0) ⦃c : X⦄ → X\nwant X ⦃c⦄ = c\n\nt : G {}z{} z z\nt = want _\n",
        each("g", "G"),
        each("h", "H"),
        step("g", "G"),
        step("h", "H"),
        "(s ".repeat(14),
        ")".repeat(14)
    );
    let t = check(text).decls.pop().expect("t");
    assert_eq!(t.status, Status::Admitted);
    assert!(t.steps.elaboration < 20_000, "{}", t.steps.elaboration);
}

/// A goal that comes again after much other work in the same look-up is not sought again.
#[test]
fn a_long_look_up_meets_its_goals_again() {
    let number = |n| format!("{}z{}", "(s ".repeat(n), ")".repeat(n));
    let class = |head| format!("record {head} : Type 0 where\n  c : N\n\n");
    let text = format!(
        "{CLASS}data P : Type 0 where\n  o : N → P\n  l : P → P\n  r : P → P\n  node : P → P → P\n\n\
         abbrev f : N → P → P\nf z x = x\nf (s n) x = node (f n (l x)) (f n (r x))\n\n\
         abbrev g : N → P → P\ng z x = x\ng (s z) x = node (l x) (r x)\n\
         g (s (s n)) x = node (node (g n (l (l x))) (g n (r (l x)))) (node (g n (l (r x))) (g n (r (r x))))\n\n{}{}{}\
         instance axiom same : {{a : P}} → Same a a\n\ninstance axiom g0 : {{A : Type 0}} → G z A\n\n\
         instance axiom h : {{n : N}} {{A : Type 0}} ⦃p : Same (f {deep} (o n)) (g {deep} (o n))⦄ ⦃a : G n A⦄ → H (s n) A\n\n\
         instance axiom gs : {{n : N}} {{A : Type 0}} ⦃a : G n A⦄ ⦃b : H (s n) A⦄ → G (s (s n)) A\n\n\
         abbrev want : (X : Type 0) ⦃c : X⦄ → X\nwant X ⦃c⦄ = c\n\nt : G {} N\nt = want _\n",
        class("Same (a b : P)"),
        class("G (n : N) (A : Type 0)"),
        class("H (n : N) (A : Type 0)"),
        number(10),
        deep = number(14)
    );
    let t = check(text).decls.pop().expect("t");
    assert_eq!(t.status, Status::Admitted);
    assert!(t.steps.elaboration < 1_100_000, "{}", t.steps.elaboration);
}

/// An `open` line over a name leaves out no `⦃x⦄`: each use reads the name again, and could find another instance.
#[test]
fn an_open_line_over_a_name_writes_its_instance() {
    let pick = "abbrev pick : ⦃n : N⦄ → C N\npick ⦃n⦄ = record { tag = n }\n\nrecord W : Type 0 where\n  p : ⦃n : N⦄ → C N\n\n";
    for (value, written) in [
        ("pick", false),
        ("w.p", false),
        ("pick ⦃n = d⦄", true),
        ("w.p ⦃n = d⦄", true),
    ] {
        let line = format!("open {value} use tag as x");
        for text in [
            format!("t : ⦃d : N⦄ → W → N\nt ⦃d⦄ w = x\n  where\n    {line}\n"),
            format!("mod _ ⦃d : N⦄ (w : W) where\n  {line}\n\n  t : N\n  t = x\n"),
        ] {
            let src = format!("{CLASS}{pick}{text}");
            let c = check(src.clone());
            let first = c.decls.iter().find_map(|d| d.errors.first());
            let code = first.map(|e| short(e, &src)["code"].clone());
            let wanted = (!written).then(|| "instance-of-an-opened-name".into());
            assert_eq!(code, wanted, "{text}");
        }
    }
    // (what a block passes to its own members is not looked up)
    let own = "mod _ ⦃d : N⦄ where\n  abbrev c : C N\n  c = record { tag = d }\n\n  open c use tag as x\n\n  t : N\n  t = x\n";
    let c = check(format!("{CLASS}{own}"));
    assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
}

/// An instance that fits and does not unfold is told so, and the line that opens it is tried.
#[test]
fn an_instance_that_is_shut_is_told_its_line() {
    let text = "record Op (A : Type 0) : Type 0 where\n  op : A → A\n  one : A\n\ndata At {A : Type 0} (a : A) : Type 0 where\n  at : At a\n\ninstance p : Op N\np = record { op = s; one = z }\n\nf : {A : Type 0} ⦃c : Op A⦄ (n : A) → At (c.op n)\nf n = at\n\nt : (n : N) → At (s n)\n";
    let c = check(format!("{CLASS}{text}t = f\n"));
    let said = c.decls.last().expect("t").errors[0].message.to_string();
    assert!(said.contains("write the line `unfolding p`"), "{said}");
    assert!(said.contains("`p` does not unfold here"), "{said}");
    let c = check(format!("{CLASS}{text}unfolding p\nt = f\n"));
    assert!(c.decls.iter().all(|d| d.errors.is_empty()));
}

/// The instance of a monad transformer: what each refusal advises is admitted, and neither sends the writer back to the other.
#[test]
fn the_advice_at_a_transformers_instance_leads_out() {
    let said = |former: &str, binders: &str, bound: &str| {
        let class = "record M (F : Type 0 → Type 0) : Type 0 where\n  m : N\n";
        let instance = format!(
            "instance t : {binders} ⦃m : M F⦄ → M (T S F)\nt {bound}= record {{ m = z }}\n"
        );
        let c = check(format!("{CLASS}{class}\n{former}\n{instance}"));
        let t = c.decls.last().expect("t");
        t.errors.first().map(|e| e.message.to_string())
    };
    let shut = "T : Type 0 → (Type 0 → Type 0) → Type 0 → Type 0\nT S F A = S → F (A × S)\n";
    let record = "record T (S : Type 0) (F : Type 0 → Type 0) (A : Type 0) : Type 0 where\n  run : S → F (A × S)\n";
    let implicit = "{S : Type 0} {F : Type 0 → Type 0}";
    let open = said(&format!("abbrev {shut}"), implicit, "").expect("refused");
    assert!(open.contains("make that a `record`"), "{open}");
    assert!(open.contains("arguments under it explicit"), "{open}");
    assert_eq!(said(record, implicit, ""), None);
    let explicit = "(S : Type 0) (F : Type 0 → Type 0)";
    assert_eq!(said(shut, explicit, "S F "), None);
    assert_eq!(said(shut, implicit, ""), None);
}

/// `rw`, `simp`, `search` and `cc` look a lemma's `⦃x⦄` up where their match leaves it.
#[test]
fn a_tactic_looks_an_instance_up() {
    let c = check(
        r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

record Monoid (A : Type 0) : Type 0 where
  one : A
  mul : A → A → A

data Nice (A : Type 0) : Type 0 where

data Above (n : ℕ) : Type 0 where

data Boxed (A : Type 0) : Type 0 where
  boxed : ⦃n : Nice A⦄ → A → Boxed A

axiom Lawful : (A : Type 0) → Monoid A → Type 0
axiom Good : {A : Type 0} → A → Type 0
axiom P : {A : Type 0} → A → Type 0
axiom plus : ℕ → ℕ → ℕ
axiom times : ℕ → ℕ → ℕ
axiom f : {A : Type 0} → A → A
axiom h : ℕ → ℕ

instance abbrev sum : Monoid ℕ
sum = record { one = zero; mul = plus }

abbrev product : Monoid ℕ
product = record { one = suc zero; mul = times }

instance axiom sum_lawful : Lawful ℕ sum
instance axiom nat_nice : Nice ℕ
instance axiom list_nice : {A : Type 0} ⦃n : Nice A⦄ → Nice (List A)
instance axiom lists_set : IsSet (List ℕ)
instance axiom above : {n : ℕ} → Above n

axiom f_id : {A : Type 0} ⦃n : Nice A⦄ (x : A) → Path A (f x) x
axiom f_id_last : {A : Type 0} (x : A) ⦃n : Nice A⦄ → Path A (f x) x
axiom good : {A : Type 0} ⦃n : Nice A⦄ (x : A) → Good x
axiom good_in_a_set : {A : Type 0} ⦃s : IsSet A⦄ (x : A) → Good x
axiom mul_one : {A : Type 0} ⦃m : Monoid A⦄ ⦃l : Lawful A m⦄ (x : A) → Path A (m.mul x m.one) x
axiom f_mul : {A : Type 0} ⦃m : Monoid A⦄ (x : A) → Path A (f x) (m.mul x m.one)
axiom h_id : (n : ℕ) ⦃a : Above n⦄ → Path ℕ (h n) n

mod _ (a : ℕ) (xs : List ℕ) where
  a_premise_by_simp : P xs → P (f xs)
  a_premise_by_simp p = simp f_id p

  a_premise_by_search : Good xs
  a_premise_by_search = search good

  the_last_argument_by_rw : P a → P (f a)
  the_last_argument_by_rw p = rw f_id_last p

  a_level : Good xs
  a_level = search good_in_a_set

  -- the instance has unfolded, and the type of the place tells which is wanted
  unfolded_by_rw : P a → P (plus a zero)
  unfolded_by_rw p = rw mul_one p

  unfolded_by_simp : P a → P (plus a zero)
  unfolded_by_simp p = simp mul_one p

  unfolded_by_search : Path ℕ (plus a zero) a
  unfolded_by_search = search mul_one

  -- the other side alone shows it: a listed term goes before the look-up
  the_one_in_scope : P (plus a zero) → P (f a)
  the_one_in_scope p = simp f_mul p

  the_one_listed : P (times a (suc zero)) → P (f a)
  the_one_listed p = simp (f_mul, product) p

-- a later premise names it: what closes that premise goes before the look-up
axiom by_laws : {A : Type 0} ⦃m : Monoid A⦄ (x : A) → Lawful A m → P (m.mul x x) → Good x

another_instance : (a : ℕ) → Lawful ℕ product → P (times a a) → Good a
another_instance a l p = search by_laws

record Laws : Type 1 where
  law : {A : Type 0} (x : A) ⦃n : Nice A⦄ → Path A (f x) x

a_field : (L : Laws) (a : ℕ) → P a → P (f a)
a_field L a p = simp L.law p

where_bound : (a : ℕ) → P a → P (f a)
where_bound a p = simp mine p
  where
    mine : (x : ℕ) ⦃n : Nice ℕ⦄ → Path ℕ (f x) x
    mine x ⦃n⦄ = f_id ⦃n = n⦄ x

-- what the goal shows goes first, further on or under a binder
axiom pair : ℕ → ℕ → ℕ
axiom one_r : {A : Type 0} ⦃m : Monoid A⦄ (x : A) → Path A (m.mul x m.one) x
axiom all : (ℕ → List ℕ) → ℕ
axiom under : {A : Type 0} → Nice A → ℕ → List ℕ
axiom all_under : ⦃n : Nice ℕ⦄ → Path ℕ (all (λ x. under n x)) zero

a_later_match : (q : Monoid ℕ) (a b : ℕ) → P (pair (plus a zero) b) → P (pair (plus a zero) (q.mul b q.one))
a_later_match q a b p = rw one_r p

shown_under_a_binder : (n : Nice ℕ) (g : ℕ → ℕ) → P zero → P (all (λ x. under n x))
shown_under_a_binder n g p = simp all_under p

-- the look-up is no work of the call
within_few_steps : (xs : List ℕ) → Good xs
within_few_steps xs = search good_in_a_set steps 1000

axiom f_is : {A : Type 0} ⦃n : Nice A⦄ {x : A} → Path A (f x) x
axiom two : ℕ → List ℕ → ℕ

at_two_types_by_cc : (a : ℕ) (xs : List ℕ) → Path ℕ (two (f a) (f xs)) (two a xs)
at_two_types_by_cc a xs = cc f_is

a_constructor : (a : ℕ) → Boxed ℕ
a_constructor a = search boxed

with_a_blank : (a : ℕ) → P a → P (f a)
with_a_blank a p = simp (f_id _) p

with_a_blank_before : (a : ℕ) → P a → P (h a)
with_a_blank_before a p = simp (h_id _) p

under_a_binder : Path (ℕ → ℕ) (λ n. h n) (λ n. n)
under_a_binder = simp h_id

from_a_variable : (A : Type 0) ⦃n : Nice A⦄ (xs : List A) → Good xs
from_a_variable A xs = search good

-- a variable of that type which the tactic binds may be a candidate, so nothing is looked up
abbrev entered : (a : ℕ) → ⦃n : Nice ℕ⦄ → Good a
entered = search good

takes_the_variable : (a : ℕ) (n : Nice ℕ) → Path (Good a) (entered a ⦃n = n⦄) (good ⦃n = n⦄ a)
takes_the_variable a n = λ _. good ⦃n = n⦄ a

-- no type of the place tells it, but that of a term in sight
record Ord (A : Type 0) : Type 1 where
  le : A → A → Type 0
  size : A → ℕ

axiom So : ℕ → Type 0
axiom weigh : List ℕ → ℕ

instance abbrev nat_ord : Ord ℕ
nat_ord = record { le = λ a b. So (times a b); size = h }

instance abbrev list_ord : Ord (List ℕ)
list_ord = record { le = λ a b. Above (two zero a); size = weigh }

axiom le_refl : {A : Type 0} ⦃o : Ord A⦄ (x : A) → o.le x x
axiom le_trans : {A : Type 0} ⦃o : Ord A⦄ (x y z : A) → o.le x y → o.le y z → o.le x z
axiom size_zero : {A : Type 0} ⦃o : Ord A⦄ (x : A) → Path ℕ (o.size x) zero
axiom sizes
  : {A B : Type 0} ⦃o : Ord A⦄ ⦃p : Ord B⦄ (x : A) (y : B) → So (plus (o.size x) (p.size y))

mod _ (a b c : ℕ) (xs : List ℕ) where
  in_sight_by_search : So (times a a)
  in_sight_by_search = search le_refl

  at_a_data_type : Above (two zero xs)
  at_a_data_type = search le_refl

  with_premises : So (times a b) → So (times b c) → So (times a c)
  with_premises p q = search le_trans

  of_two_types : So (plus (weigh xs) (h a))
  of_two_types = search sizes

  in_sight_by_simp : P zero → P (weigh xs)
  in_sight_by_simp p = simp size_zero p

  in_sight_by_rw : P zero → P (weigh xs)
  in_sight_by_rw p = rw size_zero p

  in_sight_by_cc : Path ℕ (suc (weigh xs)) (suc zero)
  in_sight_by_cc = cc (size_zero _)

  rewritten_by_search : Path ℕ (h (plus a zero)) (h a)
  rewritten_by_search = search mul_one

-- beside an occurrence in the cases
abbrev add : ℕ → ℕ → ℕ
add n zero = n
add n (suc m) = suc (add n m)

axiom three : ℕ → ℕ → ℕ → ℕ

in_the_cases_too
  : (B : Type 0) (o : Ord B) (y : B) (xs : List ℕ) (m : ℕ)
    → P (three zero zero (suc (add zero m)))
    → P (three (weigh xs) (o.size y) (add (o.size y) (suc m)))
in_the_cases_too B o y xs m q = rw (size_zero ⦃o = _⦄ y, size_zero) q

rw_in_the_cases_too
  : (B : Type 0) (o : Ord B) (y : B) (xs : List ℕ) (m : ℕ)
    → Path ℕ (pair (weigh xs) (add (o.size y) (suc m))) (pair (weigh xs) (suc (add zero m)))
rw_in_the_cases_too B o y xs m = rw (size_zero, size_zero)

-- an entry of `cc` that fits somewhere is looked for at no instance
record Three (A B C : Type 0) : Type 0 where
  rel : A → B → C → ℕ

instance abbrev three_nats : Three ℕ ℕ ℕ
three_nats = record { rel = three }

axiom law : {A B C : Type 0} ⦃c : Three A B C⦄ (x : A) (y : B) (z : C) → Path ℕ (c.rel x y z) zero
axiom comm : (a b : ℕ) → Path ℕ (pair a b) (pair b a)
axiom F : ℕ → Type 0
axiom mix : F 0 → F 1 → F 2 → F 3 → F 4 → F 5 → F 6 → F 7 → F 8 → F 9 → ℕ

the_next_call_is_made
  : (a : F 0) (b : F 1) (c : F 2) (d : F 3) (e : F 4) (g : F 5) (i : F 6) (j : F 7) (k : F 8) (l : F 9)
    (t : Three (F 0) (F 1) (F 2))
    → Path ℕ (pair (mix a b c d e g i j k l) (t.rel a b c)) (pair (t.rel a b c) (mix a b c d e g i j k l))
the_next_call_is_made a b c d e g i j k l t = first_of (cc (law _ _ _), rw comm)

-- what is not filled is a premise like any other
from_a_hypothesis : (A : Type 0) → Nice A → (x : A) → Good x
from_a_hypothesis = search good
"#
        .to_string(),
    );
    for d in &c.decls {
        let said = d.errors.first().map(|e| e.message.to_string());
        let stands = matches!(d.status, Status::Admitted | Status::Axiom);
        assert!(stands, "{}: {said:?}", d.name);
    }
}

/// `IsProp` and `IsSet` are looked up like any type. A refusal there names the tactic that may serve.
#[test]
fn a_refusal_at_an_h_level_names_hlevel() {
    for (wanted, named) in [("(x : N) → IsSet N", true), ("C N", false)] {
        let c = check(format!(
            "{CLASS}f : ⦃p : {wanted}⦄ → N\nf = z\n\nt : N\nt = f\n"
        ));
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        assert!(said.contains("no instance in scope fits"), "{said}");
        assert_eq!(said.contains("(`hlevel` may prove it)"), named, "{said}");
    }
}

/// Where the types speak of another instance than the one that was looked up, the advice is to leave it to them.
#[test]
fn a_disagreement_offers_the_blank() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nf : {A : Type 0} ⦃c : C A⦄ → A → At A → At A\nf a x = x\n\n";
    for (body, admitted) in [("f z x", false), ("f ⦃c = _⦄ z x", true)] {
        let c = check(format!(
            "{CLASS}{UP}{at}t : (b : C N) → At N ⦃c = b⦄ → At N ⦃c = b⦄\nt b x = {body}\n"
        ));
        let t = c.decls.last().expect("t");
        assert_eq!(t.status == Status::Admitted, admitted);
        let said = t.errors.first().map(|e| e.message.to_string());
        assert!(said.is_none_or(|said| said.contains("write `⦃c = _⦄`")));
    }
}

/// The advice is given where the types differ in instances alone, one of which the text in hand left out.
#[test]
fn the_blank_is_offered_only_where_the_instances_differ() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\ndata To (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  to : To A\n\n\
              data Is (n : N) : Type 0 where\n  is : Is n\n\ndata By ⦃e : (n : N) → Is n⦄ : Type 0 where\n  by : By\n\n\
              instance both : {A B : Type 0} ⦃a : C A⦄ ⦃b : C B⦄ → C (A × B)\nboth = record { tag = z }\n\n";
    for (text, advice) in [
        ("t : At N → To N\nt x = x\n", None),
        ("t : At N × N → At N × At N\nt x = x\n", None),
        ("t : At (N × N) → At (N × (N × N))\nt x = x\n", None),
        ("t : (d : C N) → At N ⦃c = d⦄ → At N\nt d x = x\n", None),
        (
            "t : (d : C N) → At N ⦃c = d⦄ × (Type 0 → N) → N\nt d x = let y : At N × (Type 1 → N) = x in z\n",
            None,
        ),
        (
            "t : ⦃e : (n : N) → Is n⦄ → Id (Is z) (e z) (e z) → By → Id (Is (s z)) (e (s z)) (e (s z))\nt x y = x\n",
            None,
        ),
        (
            "instance axiom e : (n : N) → Is n\n\nt : (d : (n : N) → Is n) → By ⦃e = d⦄ → N\nt d x = let y : By = x in z\n",
            Some("`⦃e⦄` of `By` was looked up"),
        ),
        (
            "data Any {ℓ} (A : Type ℓ) ⦃c : C N⦄ : Type ℓ where\n\nt : (d : C N) → Any N ⦃c = d⦄ → N\nt d x = let y : Any N = x in z\n",
            Some("`⦃c⦄` of `Any` was looked up"),
        ),
        (
            "t : (d : C N) → At (N × N) ⦃c = both ⦃a = d⦄⦄ → N\nt d x = let y : At (N × N) = x in z\n",
            Some("`⦃c⦄` of `At` was looked up"),
        ),
    ] {
        let c = check(format!("{CLASS}{UP}{at}{text}"));
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        assert_eq!(said.contains("was looked up"), advice.is_some(), "{said}");
        assert!(advice.is_none_or(|it| said.contains(it)), "{said}");
    }
}

/// A goal leaves out what the look-up finds again, and is read back. It writes an instance for which another candidate fits too, and what is no candidate.
#[test]
fn a_print_leaves_out_what_is_found_again() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nrecord Of (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  it : A\n\n\
              data In (A : Type 0) ⦃p : IsSet A⦄ : Type 0 where\n  in' : In A\n\nf : {A : Type 0} ⦃c : C A⦄ → A → Type 0\nf a = N\n\nabbrev M : Type 0\nM = N\n\n\
              data P (A : Type 0) : Type 0 where\n  bare : ⦃c : C A⦄ → P A\n  ◌+◌ : A → ⦃c : C A⦄ → A → P A\n  loop : ⦃c : C A⦄ (i : 𝕀) → P A [ i = 0 ↦ bare ⦃c = c⦄ | i = 1 ↦ bare ⦃c = c⦄ ]\ninfixl 5 ◌+◌\n\n\
              both : ⦃c : C N⦄ → ⦃c : C N⦄ → Type 0\nboth = N\n\ndata Two : Type 0 where\n  two : ⦃c : C N⦄ → ⦃c : C N⦄ → Two\n\n\
              past : (i : 𝕀) ⦃c : C N⦄ → [ i = 0 ] → ⦃c : C N⦄ → Type 0\npast i = N\n\n\
              on : {A : Type 0} (φ : 𝔽) (d : C A) ⦃c : C A [ φ ↦ d ]⦄ → Type 0\non φ d = N\n\n";
    for (signature, left, goal, pastes) in [
        (
            "(d : C N) → both ⦃c = up⦄ ⦃c = d⦄",
            "t d =",
            "both ⦃c = up⦄ ⦃c = d⦄",
            true,
        ),
        (
            "(d : C N) → past 0 ⦃c = up⦄ ⦃c = d⦄",
            "t d =",
            "past 0 ⦃c = up⦄ ⦃c = d⦄",
            true,
        ),
        (
            "(d : C N) → Id Two (two ⦃c = up⦄ ⦃c = d⦄) (two ⦃c = d⦄)",
            "t d =",
            "Id Two (two ⦃c = up⦄ ⦃c = d⦄) (two ⦃c = d⦄)",
            true,
        ),
        ("(A : Type 0) ⦃c : C A⦄ → At A", "t A =", "At A", true),
        ("(A : Type 0) ⦃c : C A⦄ → Of A", "t A =", "Of A", true),
        ("{A : Type 0} ⦃c : C A⦄ (a : A) → f a", "t a =", "f a", true),
        (
            "(A : Type 0) ⦃c : C A⦄ (a : A) → Id (P A) bare (a + a)",
            "t A a =",
            "Id (P A) bare (a + a)",
            true,
        ),
        (
            "(A : Type 0) ⦃c : C A⦄ (i : 𝕀) → Id (P A) (loop i) bare",
            "t A i =",
            "Id (P A) (loop i) bare",
            true,
        ),
        (
            "(A : Type 0) ⦃c : C A⦄ → N → At A",
            "t A ⦃c⦄ = λ c.",
            "At A",
            true,
        ),
        ("(A : Type 0) ⦃c : C A⦄ → At A", "t A ⦃c⦄ =", "At A", true),
        ("At N", "t =", "At N", true),
        ("(A : Type 0) ⦃c : C A⦄ → At N", "t A =", "At N", true),
        ("⦃c : C N⦄ → At N ⦃c = up⦄", "t =", "At N ⦃c = up⦄", true),
        (
            "(p : P N) → Id N (elim p as (λ _. N) [ bare ↦ tag N ⦃c = up⦄ | a + b ↦ z | loop i ↦ tag N ⦃c = up⦄ ]) z",
            "t p =",
            "Id N (elim p as (λ x. N) [ bare ⦃c = c⦄ ↦ tag N ⦃c = up⦄ | ◌+◌ a ⦃c = c⦄ b ↦ 0 | loop ⦃c = c⦄ i ↦ tag N ⦃c = up⦄ ]) 0",
            true,
        ),
        (
            "(A : Type 0) ⦃a b : C A⦄ → At A ⦃c = a⦄",
            "t A =",
            "At A ⦃c = a⦄",
            false,
        ),
        ("(c : C N) → At N ⦃c = c⦄", "t _ =", "At N ⦃c = c⦄", false),
        ("(A : Type 0) ⦃p : IsSet A⦄ → In A", "t A =", "In A", true),
        ("⦃c : C N⦄ → At N ⦃c = c⦄", "t =", "At N ⦃c = c⦄", false),
        (
            "⦃a : C (M × M)⦄ ⦃b : C (N × N)⦄ → At (N × N) ⦃c = a⦄",
            "t =",
            "At (N × N) ⦃c = a⦄",
            false,
        ),
        (
            "(A B : Type 0) ⦃a : C (A × B)⦄ ⦃b : C (B × A)⦄ → At (B × A)",
            "t A B =",
            "At (B × A)",
            true,
        ),
        (
            "(A : Type 0) (φ : 𝔽) (d : C A) ⦃c : C A [ φ ↦ d ]⦄ → At A × on φ d",
            "t A φ d =",
            "At A × on φ d",
            true,
        ),
        ("(φ : 𝔽) → on φ up", "t φ =", "on φ up", true),
        (
            "(φ : 𝔽) ⦃c : C N [ φ ↦ up ]⦄ → At N ⦃c = c⦄ × At N ⦃c = up⦄",
            "t φ ⦃c⦄ =",
            "At N ⦃c = c⦄ × At N ⦃c = up⦄",
            true,
        ),
    ] {
        let last = |body: &str| {
            let mut c = check(format!("{CLASS}{UP}{at}t : {signature}\n{left} {body}\n"));
            c.decls.pop().expect("t")
        };
        let shown = last("?").goals.first().map(|it| it.goal_text());
        let stated = shown.as_deref().and_then(|it| it.split("(unfolded").next());
        assert_eq!(stated.map(str::trim_end), Some(goal), "{signature}");
        let pasted = last(&format!("let g : {goal} = ? in g"));
        assert_eq!(pasted.errors.is_empty(), pastes, "{goal}");
    }
}

/// A goal leaves out an instance with arguments for which the look-up finds an equal one. It writes one if another instance fits too, or fits alone.
#[test]
fn a_goal_leaves_out_a_parent_that_is_found_again() {
    let classes = "data N : Type 0 where\n  z : N\n\nrecord S {ℓ} (A : Type ℓ) : Type ℓ where\n  op : A → A → A\n\nrecord M {ℓ} (A : Type ℓ) : Type ℓ where\n  s : S A\n  e : A\n\n\
                   record G {ℓ} (A : Type ℓ) : Type ℓ where\n  m : M A\n\nrecord K {ℓ} (A : Type ℓ) : Type ℓ where\n  m : M A\n\n\
                   instance abbrev m_s {ℓ} : {A : Type ℓ} ⦃m : M A⦄ → S A\nm_s ⦃m⦄ = m.s\n\ninstance abbrev g_m {ℓ} : {A : Type ℓ} ⦃g : G A⦄ → M A\ng_m ⦃g⦄ = g.m\n\n\
                   instance abbrev k_m {ℓ} : {A : Type ℓ} ⦃k : K A⦄ → M A\nk_m ⦃k⦄ = k.m\n\ninfixl 6 ◌·◌\n◌·◌ {ℓ} : {A : Type ℓ} ⦃s : S A⦄ → A → A → A\n◌·◌ ⦃s⦄ = s.op\n\n\
                   instance g_l {ℓ} : {A : Type ℓ} ⦃g : G A⦄ → M (A × A)\ng_l ⦃g⦄ = record { s = record { op = λ a b. a }; e = (g.m.e, g.m.e) }\n\n\
                   instance pair {ℓ} : {A : Type ℓ} ⦃s : S A⦄ → S (A × A)\npair = record { op = λ a b. a }\n\n\
                   instance n_g : G N\nn_g = record { m = record { s = record { op = λ a b. a }; e = z } }\n\n\
                   instance abbrev n_s : S N\nn_s = n_g.m.s\n\n#? : N → N\n#? a = a\n\n";
    for (signature, left, goal) in [
        (
            "(A : Type 0) ⦃m : M A⦄ (a : A) → Id A (a · a) a",
            "t A a =",
            "Id A (a · a) a",
        ),
        (
            "(A : Type 0) ⦃g : G A⦄ (a : A) → Id A (a · a) a",
            "t A a =",
            "Id A (a · a) a",
        ),
        ("(a : N) → Id N (a · a) a", "t a =", "Id N (a · a) a"),
        (
            "(A : Type 0) ⦃g : G A⦄ ⦃k : K A⦄ (a : A) → Id A (◌·◌ ⦃s = m_s ⦃m = g_m⦄⦄ a a) a",
            "t A a =",
            "Id A (◌·◌ ⦃s = m_s ⦃m = g_m⦄⦄ a a) a",
        ),
        (
            "(A : Type 0) ⦃g : G A⦄ ⦃s : S (A × A)⦄ (a : A × A) → Id (A × A) (◌·◌ ⦃s = m_s ⦃m = g_l⦄⦄ a a) a",
            "t A a =",
            "Id (A × A) (◌·◌ ⦃s = m_s⦄ a a) a",
        ),
        (
            "(A : Type 0) ⦃m : M A⦄ ⦃s : S A⦄ (a : A) → Id A (◌·◌ ⦃s = m_s⦄ a a) a",
            "t A a =",
            "Id A (◌·◌ ⦃s = m_s⦄ a a) a",
        ),
        (
            "(A : Type 0) ⦃s : S A⦄ (a : A × A) → Id (A × A) (a · a) a",
            "t A a =",
            "Id (A × A) (a · a) a",
        ),
        (
            "(a : N) → Id N (◌·◌ ⦃s = n_s⦄ a a) (#? a)",
            "t a =",
            "Id N (a · a) (#? a)",
        ),
        (
            "(A : Type 0) ⦃s : S A⦄ (d : S N) (a : A) (n : N) → Id A (a · a) a × Id N (◌·◌ ⦃s = d⦄ n n) n",
            "t A d a n =",
            "Id A (a · a) a × Id N (◌·◌ ⦃s = d⦄ n n) n",
        ),
    ] {
        let last = |body: &str| {
            let mut c = check(format!("{classes}t : {signature}\n{left} {body}\n"));
            c.decls.pop().expect("t")
        };
        let shown = last("?").goals.first().map(|it| it.goal_text());
        let stated = shown.as_deref().and_then(|it| it.split("  (").next());
        assert_eq!(stated.map(str::trim_end), Some(goal), "{signature}");
        assert!(last(&format!("let g : {goal} = ? in g")).errors.is_empty());
    }
}

/// So do the two types of a mismatch.
#[test]
fn a_mismatch_leaves_out_what_is_found_again() {
    let text = "instance p : {A : Type 0} ⦃c : C A⦄ → C (A × A)\np = record { tag = z }\n\nt : Id N (tag (N × N)) z → N\nt e = e\n";
    let t = check(format!("{CLASS}{UP}{text}")).decls.pop().expect("t");
    let said = t.errors[0].message.to_string();
    assert!(said.contains("`Id N (tag (N × N)) 0`"), "{said}");
}

/// An instance from a block with parameters is found at those parameters.
#[test]
fn a_blocks_own_instance_is_found_again() {
    let text = "record M (A : Type 0) : Type 0 where\n  e : N\n\nmod _ (x : M N) where\n  instance abbrev d : ⦃m : M N⦄ → C N\n  d = record { tag = x.e }\n\n\
                \x20 t : ⦃m : M N⦄ → Id N (tag N) z\n  t = ?\n";
    let shown = check(format!("{CLASS}{text}"))
        .decls
        .pop()
        .expect("t")
        .goals[0]
        .goal_text();
    assert!(shown.starts_with("Id N (tag N) 0"), "{shown}");
}

/// `by`'s binder hides the `N` that tells `o` from `k`. The look-up computes it, so the goal leaves `o` out and reads back.
#[test]
fn a_goal_leaves_out_what_another_spelling_finds_too() {
    let text = "abbrev up : N → N\nup z = z\nup (s n) = s (up n)\n\ndata To (n : N) : Type 0 where\n  to : To n\n\n\
                record At (n : N) (u : To n) (A : Type 0) : Type 0 where\n  at : N\n\n\
                abbrev By : N → Type 0\nBy z = N\nBy (s n) = To z\n\nby : (n : N) ⦃o : At 1 to (By n)⦄ → N\nby n = z\n\n\
                t : ⦃k : (n : N) → At (up n) to (To z)⦄ ⦃o : At 1 to N⦄ → Id N (by 0 ⦃o = o⦄) z\nt ⦃k⦄ ⦃o⦄ = ?\n";
    let t = check(format!("{CLASS}{text}")).decls.pop().expect("t");
    let shown = t.goals[0].goal_text();
    assert!(shown.starts_with("Id N (by 0) 0"), "{shown}");
    let back = "back : ⦃k : (n : N) → At (up n) to (To z)⦄ ⦃o : At 1 to N⦄ → Id N (by 0 ⦃o = o⦄) z → N\nback ⦃k⦄ ⦃o⦄ e = let x : Id N (by 0) 0 = e in z\n";
    let back = check(format!("{CLASS}{text}\n{back}"))
        .decls
        .pop()
        .expect("back");
    assert_eq!(back.status, Status::Admitted, "{:?}", back.errors);
}

/// [`check`], with no print read back.
fn check_by_the_rule(text: String) -> crate::session::Checked {
    antt_terms::with_large_stack(move |stack| {
        crate::elab::read_again::BY_THE_RULE.set(true);
        crate::session::check_file(&text, stack)
    })
}

/// The rule asks no look-up. It leaves out a candidate whose type is apart from the others' by its heads, and what it shows is read back.
#[test]
fn a_message_leaves_out_what_is_apart_from_the_rest() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nabbrev M : Type 0\nM = N\n\nF : Type 0 → Type 0\nF A = A\n\n";
    let pairs = "instance p : {A : Type 0} ⦃c : C A⦄ → C (A × A)\np = record { tag = z }\n\n";
    let any = "instance q : {A : Type 0} ⦃s : IsSet A⦄ → C A\nq = record { tag = z }\n\n";
    let field = "record D : Type 0 where\n  g : ⦃d : C (N × N)⦄ → N\n\ndata Dr (r : D) : Type 0 where\n  at : Dr r\n\n";
    let level = "record L {ℓ} (A : Type ℓ) : Type 0 where\n  it : N\n\ninstance lv {ℓ} : L (Unit {ℓ})\nlv = record { it = z }\n\n\
                 data Lt ⦃l : L (Unit {0})⦄ : Type 0 where\n  at : Lt\n\n";
    for (more, signature, left, wanted) in [
        ("", "At N", "t", "At N"),
        (
            field,
            "Dr (record { g = λ ⦃d⦄. tag N ⦃c = up⦄ })",
            "t",
            "Dr record {g = λ ⦃d⦄. tag N ⦃c = up⦄}",
        ),
        (level, "Lt", "t", "Lt ⦃l = lv {0}⦄"),
        ("", "(A : Type 0) ⦃c : C A⦄ → At A", "t A ⦃c⦄", "At A"),
        ("", "(A : Type 0) ⦃c : C A⦄ → At N", "t A ⦃c⦄", "At N"),
        (
            "",
            "(A B : Type 0) ⦃a : C A⦄ ⦃b : C B⦄ ⦃s : IsSet A⦄ → At B",
            "t A B ⦃a⦄ ⦃b⦄ ⦃s⦄",
            "At B",
        ),
        ("", "⦃c : C M⦄ → At N ⦃c = up⦄", "t ⦃c⦄", "At N ⦃c = up⦄"),
        ("", "⦃c : C M⦄ → At M ⦃c = c⦄", "t ⦃c⦄", "At M ⦃c = c⦄"),
        ("", "⦃c : C (F N)⦄ → At N", "t ⦃c⦄", "At N ⦃c = up⦄"),
        ("", "(c : C N) → At N ⦃c = c⦄", "t c", "At N ⦃c = c⦄"),
        (
            "",
            "⦃p : (i : 𝕀) → C (N × N)⦄ → At N ⦃c = up⦄",
            "t ⦃p⦄",
            "At N ⦃c = up⦄",
        ),
        (DOWN, "At N ⦃c = up⦄", "t", "At N ⦃c = up⦄"),
        (any, "At N", "t", "At N ⦃c = up⦄"),
        (
            pairs,
            "At (N × N)",
            "t",
            "At (N × N) ⦃c = p {A = N} ⦃c = up⦄⦄",
        ),
    ] {
        let last = |body: &str| {
            let text = format!("{CLASS}{UP}{at}{more}t : {signature}\n{left} = {body}\n");
            check_by_the_rule(text).decls.pop().expect("t")
        };
        let said = last("N").errors[0].message.to_string();
        assert!(said.contains(&format!("type `{wanted}`")), "{said}");
        let pasted = last(&format!("let g : {wanted} = at in g"));
        assert_eq!(pasted.status, Status::Admitted, "{wanted}");
    }
}

/// A variable that no clause binds is written, and told of, where a marked definition has its type too: left out, the text is refused.
#[test]
fn a_message_writes_an_unbound_variable_that_a_definition_rivals() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nrecord I (n : N) : Type 0 where\n  it : N\n\n\
              instance at_z : I z\nat_z = record { it = z }\n\ndata On (n : N) ⦃i : I n⦄ : Type 0 where\n  on : On n\n\n";
    let more = "data L {ℓ} (A : Type 0) : Type ℓ where\n  nil : L A\n\nrecord K {ℓ} (A : Type ℓ) : Type 0 where\n  it : N\n\n\
                instance high : K (L {1} N)\nhigh = record { it = z }\n\ndata In {ℓ} (A : Type ℓ) ⦃c : K A⦄ : Type 0 where\n  in' : In A\n\n\
                record U : Type 0 where\n  it : record {}\n\ninstance u : U\nu = record { it = record {} }\n\ndata Un (n : N) ⦃c : U⦄ : Type 0 where\n  un : Un n\n\n\
                record W (A : Type 0) : Type 0 where\n  it : A\n\ninstance wu : W U\nwu = record { it = u }\n\ninstance wn : W N\nwn = record { it = z }\n\n\
                data Wr (A : Type 0) ⦃c : W A⦄ : Type 0 where\n  wr : Wr A\n\n\
                axiom set : IsSet N\n\ninstance is_set : IsSet N\nis_set = set\n\ndata Se (A : Type 0) ⦃c : IsSet A⦄ : Type 0 where\n  se : Se A\n\n";
    for (binders, ty, shown) in [
        ("⦃c : C N⦄", "At N ⦃c = c⦄", "At N ⦃c = c⦄"),
        ("⦃c : I z⦄", "On z ⦃i = c⦄", "On 0 ⦃i = c⦄"),
        ("⦃c : IsSet N⦄", "Se N ⦃c = c⦄", "Se N ⦃c = c⦄"),
        ("⦃c d : C A⦄", "At A ⦃c = c⦄", "At A ⦃c = c⦄"),
        ("⦃c : C A⦄", "At A", "At A"),
        ("⦃c : I n⦄", "On n", "On n"),
        ("⦃c : IsSet A⦄", "Se A", "Se A"),
        ("⦃c : K (L {0} N)⦄", "In (L {0} N)", "In (L {0} N)"),
        ("⦃c : U⦄", "Un n ⦃c = c⦄", "Un n"),
        ("⦃c : W U⦄", "Wr U ⦃c = c⦄", "Wr U"),
        ("⦃c : W N⦄", "Wr N ⦃c = c⦄", "Wr N ⦃c = c⦄"),
    ] {
        let last = |left: &str, body: &str| {
            let signature = format!("(A : Type 0) (n : N) {binders} → {ty} → N");
            let text = format!("{CLASS}{UP}{at}{more}t : {signature}\nt A n {left}x = {body}\n");
            check(text).decls.pop().expect("t")
        };
        let said = last("", "x").errors[0].message.to_string();
        assert!(said.contains(&format!("has type `{shown}`")), "{said}");
        let written = shown.contains('⦃');
        assert_eq!(said.contains("first: `⦃name = …⦄`"), written, "{said}");
        let left = if written { "⦃c = c⦄ " } else { "" };
        let pasted = last(left, &format!("let g : {shown} = x in z"));
        assert!(pasted.errors.is_empty(), "{shown}: {:?}", pasted.errors);
    }
}

/// Two types that are compared lie in one universe, also while one of them waits for a look-up: the order of the arguments decides nothing.
#[test]
fn a_bundled_instance_has_its_level_from_either_side() {
    let class = "record M {ℓ} : Type (ℓ + 1) where\n  R : Type ℓ\n  e : R\n\nmod _ {ℓ} ⦃m : M {ℓ}⦄ where\n  one : m.R\n  one = m.e\n\n  \
                 op : m.R → m.R → m.R\n  op x y = x\n\n  on : (m.R → N) → N\n  on f = z\n\n  le : m.R → m.R → Type 0\n  le x y = N\n\n\
                 instance abbrev n : M {0}\nn = record { R = N; e = z }\n\n";
    for (ty, body, admitted) in [
        ("Type 0", "le x one", true),
        ("Type 0", "le one x", true),
        ("Type 0", "le (op one one) x", true),
        ("A", "op one one", true),
        ("N", "on (λ (y : A). z)", true),
        ("Type 0", "le one one", false),
    ] {
        for (block, carrier) in [("{ℓ} ⦃m : M {ℓ + 1}⦄", "m.R"), ("(u : N)", "N")] {
            let (ty, body) = (ty.replace('A', carrier), body.replace('A', carrier));
            let text = format!(
                "{CLASS}{class}mod _ {block} where\n  t : {carrier} → {ty}\n  t x = {body}\n"
            );
            let status = check(text).decls.pop().expect("t").status;
            assert_eq!(status == Status::Admitted, admitted, "{block}: {body}");
        }
    }
}

/// The subject of an `elim` counts as it would if another term were taken apart in its place.
#[test]
fn an_instance_that_is_taken_apart_still_counts() {
    let text = "data D (A : Type 0) : Type 0 where\n  a : D A\n  b : D A → D A\n\nf : ⦃p : D N⦄ → N\nf = z\n\n\
                instance abbrev of_d : {A : Type 0} ⦃d : D A⦄ → C (D A)\nof_d = record { tag = z }\n\n";
    for (around, case, admitted) in [
        ("⦃c : D N⦄", "f", false),
        ("⦃c : D N⦄", "let instance k : D N = a in f", false),
        ("⦃c : D N⦄", "tag (D N)", false),
        ("⦃c : D N⦄", "f ⦃p = a⦄", true),
        ("⦃c : D (D N)⦄ ⦃e : D N⦄", "f", true),
        ("⦃c : D (D N)⦄ ⦃e : D N⦄", "tag (D N)", true),
    ] {
        let t = format!("t : {around} → N\nt ⦃c⦄ = elim c [ a ↦ {case} | b d ↦ z ]\n");
        let t = check(format!("{CLASS}{text}{t}")).decls.pop().expect("t");
        assert_eq!(t.errors.is_empty(), admitted, "{around} {case}");
    }
    let same = "t : ⦃c : D N⦄ → N\nt ⦃c⦄ = let instance e = c in elim c [ a ↦ f | b d ↦ z ]\n";
    let t = check(format!("{CLASS}{text}{same}")).decls.pop();
    assert_eq!(t.expect("t").status, Status::Admitted);
}

/// Beside an instance that an `elim` takes apart, another of its type is written.
#[test]
fn a_print_in_a_case_writes_the_other_instance() {
    let text = |body: &str| {
        format!(
            "{CLASS}data D : Type 0 where\n  a b : D\n\nTy : ⦃p : D⦄ → Type 0\nTy = N\n\n\
             t : ⦃c : D⦄ ⦃d : D⦄ → Ty ⦃p = d⦄ → N\nt ⦃c⦄ ⦃d⦄ x = elim c [ a ↦ {body} | b ↦ z ]\n"
        )
    };
    let said = check(text("x")).decls.pop().expect("t").errors[0]
        .message
        .to_string();
    assert!(said.contains("has type `Ty ⦃p = d⦄`"), "{said}");
    let pasted = check(text("let g : Ty ⦃p = d⦄ = x in z")).decls.pop();
    assert_eq!(pasted.expect("t").status, Status::Admitted);
    let text = "data D (A : Type 0) : Type 0 where\n  a b : D A\n\ninstance abbrev g : D N\ng = a\n\nG : ⦃p : D N⦄ → Type 0\nG = N\n\n";
    for (around, goal) in [
        ("⦃c : D N⦄", "G ⦃p = g⦄"),
        ("⦃c : D (p i)⦄", "([ i = 0 ] → G ⦃p = g⦄) → N"),
    ] {
        let t = format!(
            "t : (B : Type 0) (p : Path (Type 0) N B) (i : 𝕀) {around} → ({goal})\nt B p i ⦃c⦄ = elim c [ a ↦ ? | b ↦ ? ]\n"
        );
        let t = check(format!("{CLASS}{text}{t}")).decls.pop().expect("t");
        let shown = t.goals[0].goal.as_ref().expect("a type");
        assert_eq!(shown.glued, goal);
    }
    let more = "H : (n : N) ⦃d : Dec (Id N n z)⦄ → Type 0\nH n = N\n\n\
                t : ⦃x : (n : N) → Dec (Id N n z)⦄ ⦃c : D N⦄ (n : N) → H n\nt ⦃c⦄ n = elim c [ a ↦ ? | b ↦ ? ]\n\n\
                u : ⦃c : D N⦄ → N\nu ⦃c⦄ = let instance e = c in elim c [ a ↦ let y : G = ? in z | b ↦ z ]\n";
    let all = check(format!("{CLASS}{text}{more}").replace("instance abbrev g", "abbrev g")).decls;
    let shown = |k: usize| {
        all[all.len() - k].goals[0]
            .goal
            .as_ref()
            .map(|it| &*it.glued)
    };
    assert_eq!([shown(2), shown(1)], [Some("H n"), Some("G")]);
}

/// The advice names what the types say, if the text can write it.
#[test]
fn the_advice_names_what_can_be_written() {
    let at = "data At (A : Type 0) ⦃c : C A⦄ : Type 0 where\n  at : At A\n\nf : {A : Type 0} ⦃c : C A⦄ → At A\nf = at\n\n\
              t : ⦃a : C N⦄ ⦃b : C N⦄ → At N ⦃c = b⦄\n";
    for (clause, advice) in [
        ("t = f\n", "write `⦃c = _⦄`"),
        ("t ⦃b = b⦄ = f\n", "write `⦃c = b⦄` or `⦃c = _⦄`"),
    ] {
        let c = check(format!("{CLASS}{at}{clause}"));
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        assert!(said.ends_with(advice), "{said}");
    }
}

/// Under a face that the goal binds and that speaks of a variable, another candidate may fit too. So the argument is written there.
#[test]
fn under_a_face_on_a_variable_it_is_written() {
    let of = "(q : Path (Type 0) N (Unit {0})) (j : 𝕀) ⦃x : C (q j)⦄";
    for stated in [
        "[ j = 0 ] → Id N (tag (q j) ⦃c = x⦄) z",
        "Id N (hcom 0 1 (tag (q j)) [ j = 0 ↦ k. tag (q j) ⦃c = x⦄ ]) z",
    ] {
        let last = |ty: &str| {
            let text = format!("t : {of} → ({ty}) → N\nt q j ⦃x⦄ f = ?\n");
            check(format!("{CLASS}{UP}{text}")).decls.pop().expect("t")
        };
        let context = last(stated).goals[0].context_text();
        let (_, shown) = context.split_once("f : ").expect("the line of `f`");
        let (shown, _) = shown.split_once("  (").unwrap_or((shown, ""));
        assert!(shown.contains("⦃c = x⦄"), "{shown}");
        assert!(last(shown).errors.is_empty(), "{shown}");
    }
    // (so too in a boundary's value; but not where no instance's type can name the dimension, nor a variable that no clause names)
    let (before, on_it) = (
        "(A : Type 0) ⦃x : C A⦄ (j : 𝕀)",
        "N [ j = 0 ↦ tag (q j) ⦃c = x⦄ ]",
    );
    for (of, ty, clause, shown) in [
        (of, on_it, "q j ⦃x⦄", "↦ tag N ⦃c = x⦄\n"),
        (of, on_it, "q j", "↦ tag N\n"),
        (
            before,
            "([ j = 0 ] → Id N (tag A) z) → N",
            "A ⦃x⦄ j f",
            "(tag A)",
        ),
        (before, "N [ j = 0 ↦ tag A ]", "A ⦃x⦄ j", "↦ tag A\n"),
    ] {
        let text = format!("{CLASS}{UP}t : {of} → {ty}\nt {clause} = ?\n");
        let t = check(text).decls.pop().expect("t");
        let said = crate::report::goal_text(&t.goals[0]);
        assert!(said.contains(shown), "{said}");
    }
}

/// A goal leaves it out of a recursive call too.
#[test]
fn a_recursive_call_leaves_it_out_too() {
    let last = |ty: &str| {
        let mut c = check(format!(
            "{CLASS}t : (A : Type 0) ⦃c : C A⦄ → N → N\nt A z = z\nt A (s n) = let y : {ty} = ? in t A n\n"
        ));
        c.decls.pop().expect("t")
    };
    let shown = last("Id N (t A n) z").goals[0].goal_text();
    assert_eq!(shown, "Id N (t A n) 0");
    assert!(last(&shown).errors.is_empty());
}

/// A call that stops before its `⦃x⦄` is printed as a λ: bare, it would be read with the instance in scope.
#[test]
fn a_call_short_of_its_instance_is_printed_as_a_function() {
    let text = "g : {X : Type 0} → X → N\ng x = z\n\nsh : (A : Type 0) ⦃c : C A⦄ → N\nsh A = z\n\n\
                abbrev on : ((A : Type 0) → C A → N) → N\non k = g (k N)\n\n";
    let c = check(format!("{CLASS}{UP}{text}t : Id N (on sh) z\nt = ?\n"));
    let goal = &c.decls.last().expect("t").goals[0];
    let unfolded = (goal.goal.as_ref().and_then(|it| it.normal.as_deref())).expect("unfolded");
    assert!(unfolded.contains("(λ x. sh N ⦃c = x⦄)"), "{unfolded}");
    let c = check(format!(
        "{CLASS}{UP}{text}t : Id N (on sh) z → {unfolded}\nt p = p\n"
    ));
    assert_eq!(c.decls.last().expect("t").status, Status::Admitted);
}

/// A private instance that could be written there is taken: an `abbrev`, and any in a block that declares nothing `pub`.
#[test]
fn a_private_instance_is_taken_where_it_may_be_written() {
    let c = check(format!(
        "{CLASS}instance abbrev p : C N\np = record {{ tag = z }}\n\npub t : Id N (tag N) (tag N)\nt = refl\n\n\
         instance q : C (N × N)\nq = record {{ tag = z }}\n\nmod _ (e : Id N (tag (N × N)) z) where\n  u : N\n  u = z\n\n  pub v : N\n  v = z\n\n  w : N\n  w = z\n"
    ));
    let admitted = |name: &str| {
        c.decls
            .iter()
            .any(|d| d.name == name && d.status == Status::Admitted)
    };
    assert_eq!(
        ["t", "u", "v", "w"].map(admitted),
        [true, true, false, true]
    );
}

#[test]
fn an_axiom_may_be_an_instance() {
    let c = check(format!(
        "{CLASS}instance axiom it : C N\n\nt : N\nt = tag N\n"
    ));
    assert_eq!(c.decls.last().expect("t").status, Status::Admitted);
}

/// Where nothing fits and an instance was refused, the use rests on that one. With a hole in its type the argument is owed.
#[test]
fn a_refused_instance_and_a_hole_refuse_no_use() {
    let c = check(format!(
        "{CLASS}instance bad : C N\nbad = z\n\nt : N\nt = tag N\n\nu : N\nu = tag ?\n"
    ));
    let status = |name: &str| c.decls.iter().find(|d| d.name == name).expect("it").status;
    assert_eq!(status("t"), Status::Skipped);
    assert_eq!(status("u"), Status::HasHoles);
}

/// One whose type a hole may decide waits for the hole, so a sketch is admitted with its holes. One that no hole decides is refused.
#[test]
fn an_omitted_instance_waits_for_a_hole() {
    let f = "f : {A : Type 0} ⦃c : C A⦄ → A → N\nf a = z\n\ng : {A : Type 0} ⦃c : C A⦄ → (A → N) → N → N\ng h n = n\n\ni : {A : Type 0} → A → N\ni a = z\n\n\
             on : ⦃c : C (N × N) [ 0 = 0 ↦ record { tag = z } ]⦄ → N\non = z\n\n";
    for (body, waits) in [
        ("f ?", true),
        ("tag ?", true),
        ("s (f (f ?))", true),
        (
            "tag (N × N)\n  where\n    instance m : C (N × N)\n    m = record { tag = i ? }",
            true,
        ),
        (
            "let instance m : C (N × N) = record { tag = i ? } in tag (N × N)",
            true,
        ),
        (
            "tag (N × N)\n  where\n    instance m : C (N × N) [ ]\n    m = ?",
            true,
        ),
        ("let instance m : C (N × N) = ? in on", true),
        ("g (λ _. z) ?", false),
    ] {
        let c = check(format!("{CLASS}{UP}{f}t : N\nt = {body}\n"));
        let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("it");
        let sketch = of("t").status == Status::HasHoles && of("t").obligations.is_empty();
        assert_eq!(sketch, waits, "{body}: {:?}", of("t").errors);
        assert_eq!(of("t").errors.is_empty(), waits, "{body}");
    }
}

/// A goal is answered once, also where the answer is that two fit: two premises at each of 24 levels cost no 2²⁴ look-ups.
#[test]
fn a_diamond_is_gone_through_once() {
    let nest = (0..24).fold("N".to_string(), |t, _| format!("L ({t})"));
    let c = check(format!(
        "{CLASS}{UP}{DOWN}data L (A : Type 0) : Type 0 where\n  nil : L A\n\n\
         instance l : {{A : Type 0}} ⦃a : C A⦄ ⦃b : N → C A⦄ → C (L A)\nl = record {{ tag = z }}\n\nt : N\nt = tag ({nest})\n"
    ));
    let t = c.decls.last().expect("t");
    assert!(
        t.errors[0]
            .message
            .to_string()
            .contains("two instances fit")
    );
    assert!(t.steps.elaboration < 100_000, "{}", t.steps.elaboration);
}

/// So also where the class is a function type, whose premises are looked up under its binders.
#[test]
fn a_diamond_of_h_levels_is_gone_through_once() {
    let nest = (0..24).fold("A".to_string(), |t, _| format!("L ({t})"));
    let c = check(format!(
        "{CLASS}data L (A : Type 0) : Type 0 where\n  nil : L A\n\n\
         instance l : {{A : Type 0}} ⦃a b : IsSet A⦄ → IsSet (L A)\nl = hlevel\n\n\
         set : (A : Type 0) ⦃s : IsSet A⦄ → N\nset A = z\n\nt : (A : Type 0) ⦃s u : IsSet A⦄ → N\nt A = set ({nest})\n"
    ));
    let t = c.decls.last().expect("t");
    let said = t.errors[0].message.to_string();
    assert!(said.contains("two instances fit"), "{said}");
    assert!(t.steps.elaboration < 200_000, "{}", t.steps.elaboration);
}

/// Classes that need one another in a circle are refused in few steps, and a chain of `let instance` is admitted in few steps.
#[test]
fn circles_and_chains_do_not_double() {
    let classes: String = (0..16)
        .map(|k| format!("record K{k} (A : Type 0) : Type 0 where\n  k : N\n\n"))
        .collect();
    let of = |k: usize| {
        let needs = (0..16).filter(|j| *j != k);
        let needs: String = needs.map(|j| format!("⦃a{j} : K{j} A⦄ ")).collect();
        format!("instance i{k} : {{A : Type 0}} {needs}→ K{k} A\ni{k} = record {{ k = z }}\n\n")
    };
    let all: String = (0..16).map(of).collect();
    let wants = "f : ⦃a : K0 N⦄ → N\nf = z\n\nt : N\nt = f\n";
    let c = check(format!("{CLASS}{classes}{all}{wants}"));
    let t = c.decls.last().expect("t");
    assert!(t.errors[0].message.to_string().contains("lead back"));
    assert!(t.steps.elaboration < 50_000, "{}", t.steps.elaboration);
    let line = |k: usize| {
        let (it, last) = (format!("C (K{k} N)"), format!("tag (K{} N)", k - 1));
        format!("  let instance x{k} : {it} = record {{ tag = two ({last}) ({last}) }} in\n")
    };
    let chain: String = (1..16).map(line).collect();
    let first = "two : N → N → N\ntwo a b = a\n\nt : N\nt =\n  let instance x0 : C (K0 N) = record { tag = z } in\n";
    let c = check(format!("{CLASS}{classes}{first}{chain}  z\n"));
    let t = c.decls.last().expect("t");
    assert_eq!(t.status, Status::Admitted);
    assert!(t.steps.elaboration < 50_000, "{}", t.steps.elaboration);
}

/// A fill is not read back at each level above it: the steps go by the size of the term, which is the square of the depth.
#[test]
fn a_nest_costs_the_square_of_its_depth() {
    for (class, body) in [("C", "record { tag = z }"), ("IsSet", "hlevel")] {
        let steps = |n: usize| {
            let nest = format!("{}A{}", "(A × ".repeat(n), ")".repeat(n));
            let c = check(format!(
                "{CLASS}instance pair : {{A B : Type 0}} ⦃a : {class} A⦄ ⦃b : {class} B⦄ → {class} (A × B)\npair = {body}\n\n\
                 want : (A : Type 0) ⦃s : {class} A⦄ → N\nwant A = z\n\nt : (A : Type 0) ⦃s : {class} A⦄ → N\nt A = want {nest}\n"
            ));
            let t = c.decls.last().expect("t");
            assert!(t.errors.is_empty(), "{:?}", t.errors);
            t.steps.elaboration
        };
        let (small, large) = (steps(40), steps(80));
        assert!(
            large < small * 9 / 2,
            "{class}: {small} steps at depth 40 and {large} at 80; expected: less than 4.5 times as many"
        );
    }
}

/// A fill that holds one fill twice at each level is written with names for what it shares, also under a λ and in a cubical subtype.
#[test]
fn a_fill_keeps_what_it_shares() {
    for goal in [
        "C (X20 A)",
        "N → C (X20 A)",
        "C (X20 A) [ ]",
        "N → C (X20 A) [ ]",
    ] {
        let levels: String = (1..=20)
            .map(|k| {
                format!(
                    "abbrev X{k} : Type 0 → Type 0\nX{k} A = X{0} A × X{0} A\n\n",
                    k - 1
                )
            })
            .collect();
        let c = check(format!(
            "{CLASS}abbrev X0 : Type 0 → Type 0\nX0 A = A\n\n{levels}\
             instance pair : {{A B : Type 0}} ⦃a : C A⦄ ⦃b : C B⦄ → C (A × B)\npair = record {{ tag = z }}\n\n\
             want : (A : Type 0) ⦃s : {goal}⦄ → N\nwant A = z\n\nt : (A : Type 0) ⦃s : C A⦄ → N\nt A = want A\n"
        ));
        let t = c.decls.last().expect("t");
        assert!(t.errors.is_empty(), "{:?}", t.errors);
        let steps = t.steps.elaboration + t.steps.kernel;
        assert!(steps < 1_000_000, "{goal}: {steps} steps");
    }
}

/// So also where the instances form a cycle.
#[test]
fn a_diamond_over_a_cycle_is_gone_through_once() {
    let nest = (0..24).fold("N".to_string(), |t, _| format!("L ({t})"));
    let c = check(format!(
        "{CLASS}data L (A : Type 0) : Type 0 where\n  nil : L A\n\nrecord X (A : Type 0) : Type 0 where\n  x : N\n\n\
         instance l : {{A : Type 0}} ⦃a : C A⦄ ⦃b : C A⦄ → C (L A)\nl = record {{ tag = z }}\n\n\
         instance to : {{A : Type 0}} ⦃c : C A⦄ → X A\nto = record {{ x = z }}\n\n\
         instance from : {{A : Type 0}} ⦃x : X A⦄ → C A\nfrom = record {{ tag = z }}\n\nt : N\nt = tag ({nest})\n"
    ));
    let t = c.decls.last().expect("t");
    assert!(
        t.errors[0]
            .message
            .to_string()
            .contains("on the way (through `to`, `from`)")
    );
    assert!(t.steps.elaboration < 100_000, "{}", t.steps.elaboration);
}

/// A premise that is at hand costs no normal form of the goal, and many omitted arguments cost no more than each alone.
#[test]
fn size_and_number_cost_little() {
    let doubled: String = (0..40)
        .map(|k| format!("abbrev T{0} : Type 0\nT{0} = T{k} × T{k}\n\n", k + 1))
        .collect();
    let many = vec!["tag N"; 500].join(", ");
    let types = vec!["N"; 500].join(" × ");
    let c = check(format!(
        "{CLASS}{UP}abbrev T0 : Type 0\nT0 = N\n\n{doubled}record W (A : Type 0) : Type 0 where\n  w : N\n\n\
         instance any : {{A : Type 0}} ⦃c : C N⦄ → W A\nany = record {{ w = z }}\n\nw_of : (A : Type 0) ⦃w : W A⦄ → N\nw_of A = z\n\n\
         large : N\nlarge = w_of T40\n\nmany : {types}\nmany = ({many})\n"
    ));
    for (name, most) in [("large", 1_000), ("many", 60_000)] {
        let d = c.decls.iter().find(|d| d.name == name).expect("it");
        assert_eq!(d.status, Status::Admitted);
        assert!(
            d.steps.elaboration < most,
            "{name}: {}",
            d.steps.elaboration
        );
    }
}

/// An instance whose type is seen to be another one, also through an `abbrev`, is not tried.
#[test]
fn instances_at_other_types_cost_little() {
    let others: String = (0..100)
        .map(|k| {
            format!(
                "data D{k} : Type 0 where\n  d{k} : D{k}\n\ninstance axiom set{k} : IsSet D{k}\n\n\
                 instance axiom dec{k} : Discrete D{k}\n\ninstance axiom c{k} : C D{k}\n\n"
            )
        })
        .collect();
    let c = check(format!(
        "{CLASS}{others}record R : Type 0 where\n  r : N\n\nr_of : ⦃r : R⦄ → N\nr_of = z\n\n\
         set : (A : Type 0) ⦃s : IsSet A⦄ → N\nset A = z\n\ndec : (A : Type 0) ⦃d : Discrete A⦄ → N\ndec A = z\n\n\
         at_r : ⦃r : R⦄ → N\nat_r = r_of\n\nat_set : N\nat_set = set D7\n\nat_dec : N\nat_dec = dec D7\n\nat_c : N\nat_c = tag D7\n"
    ));
    for name in ["at_r", "at_set", "at_dec", "at_c"] {
        let d = c.decls.iter().find(|d| d.name == name).expect("it");
        assert_eq!(d.status, Status::Admitted);
        assert!(
            d.steps.elaboration < 1_000,
            "{name}: {}",
            d.steps.elaboration
        );
    }
}

/// An instance is not tried where a tuple type, a stuck type, an axiom or a name that does not unfold shows that its type is another one.
#[test]
fn instances_at_stuck_types_cost_little() {
    let others: String = (0..100)
        .map(|k| {
            format!(
                "D{k} : Type 0\nD{k} = N\n\ninstance axiom set{k} : IsSet D{k}\n\naxiom E{k} : N → Type 0\n\n\
                 instance axiom c{k} : (n : N) → C (E{k} n)\n\ninstance axiom p{k} : C (D{k} × N)\n\n"
            )
        })
        .collect();
    let c = check(format!(
        "{CLASS}{others}record R : Type 1 where\n  T : Type 0\n\nset : (A : Type 0) ⦃s : IsSet A⦄ → N\nset A = z\n\n\
         shut : N\nshut = set D7\n\nassumed : N\nassumed = tag (E7 z)\n\npair : N\npair = tag (D7 × N)\n\n\
         applied : (M : N → Type 0) ⦃s : (n : N) → IsSet (M n)⦄ → N\napplied M = set (M z)\n\n\
         projected : (r : R) ⦃c : C r.T⦄ → N\nprojected r = tag r.T\n"
    ));
    for name in ["shut", "assumed", "pair", "applied", "projected"] {
        let d = c.decls.iter().find(|d| d.name == name).expect("it");
        assert_eq!(d.status, Status::Admitted, "{name}");
        let steps = d.steps.elaboration;
        assert!(steps < 2_000, "{name}: {steps}");
    }
}

/// Each row: a text after [`CLASS`], which ends in `t`, and whether that is admitted.
#[test]
fn heads_that_may_come_to_one_type_are_not_apart() {
    let shut = "T : Type 0\nT = N\n\ninstance axiom at_t : C T\n\n";
    let one = "record One : Type 0 where\n\nrecord G (x : One) : Type 0 where\n  g : N\n\naxiom p : One\n\naxiom q : One\n\n\
               instance axiom at_p : G p\n\nwant : (x : One) ⦃g : G x⦄ → N\nwant x = z\n\n";
    for (text, admitted) in [
        (format!("{shut}t : N\nt = tag N\n"), false),
        (format!("{shut}t : N\nunfolding T\nt = tag N\n"), true),
        (format!("{UP}{shut}t : N\nt = tag T\n"), true),
        (format!("{UP}{shut}t : N\nunfolding T\nt = tag T\n"), false),
        (format!("{one}t : N\nt = want q\n"), true),
        (
            format!("{one}t : (f : N → One) → N\nt f = want (f z)\n"),
            true,
        ),
    ] {
        let t = check(format!("{CLASS}{text}")).decls.pop().expect("t");
        assert_eq!(t.status == Status::Admitted, admitted, "{text}");
    }
}

/// A goal that comes again under other binders, or in the body after the signature, is not looked up again.
#[test]
fn a_goal_is_answered_once_in_a_declaration() {
    let steps = |uses: usize| {
        let chain: String = (1..=30)
            .map(|k| {
                format!(
                    "record K{k} (A : Type 0) : Type 0 where\n  k : N\n\n\
                     instance axiom k{k} : (A : Type 0) ⦃c : K{} A⦄ → K{k} A\n\n",
                    k - 1
                )
            })
            .collect();
        let c = check(format!(
            "{CLASS}abbrev K0 : Type 0 → Type 0\nK0 = C\n\n{chain}data At (A : Type 0) ⦃c : K30 A⦄ : Type 0 where\n  at : At A\n\n\
             t : (A : Type 0) ⦃c : C A⦄ → {}Type 0\nt A = {}At A\n",
            "At A → ".repeat(uses),
            "λ _. ".repeat(uses)
        ));
        let t = c.decls.last().expect("t");
        assert!(t.errors.is_empty(), "{:?}", t.errors);
        t.steps.elaboration
    };
    let (none, ten) = (steps(0), steps(10));
    assert!(
        ten < 5 * none,
        "{none} steps for one use and {ten} for eleven"
    );
}

/// Each row: a text after [`CLASS`], which ends in `t` and asks one goal at two places; and whether it is admitted.
#[test]
fn a_goal_that_comes_again_goes_by_its_own_place() {
    let shut = "T : Type 0\nT = N\n\ninstance axiom at_t : C T\n\ndata At (n : N) : Type 0 where\n  at : At n\n\n";
    let both = |first: &str, second: &str, body: &str| {
        format!(
            "{UP}record Both : Type 0 where\n  a : {first}\n  b : {second}\n\nt : Both\nt = record {{ {body} }}\n"
        )
    };
    let (plain, own, other) = ("N → N", "⦃c : C N⦄ → N", "⦃c : C (N × N)⦄ → N");
    let pair = "Id N (tag N) (s z)";
    for (text, admitted) in [
        // a candidate comes, or has another type
        (both(plain, own, "a = λ x. tag N; b = λ ⦃c⦄. tag N"), false),
        (
            both(other, own, "a = λ ⦃c⦄. tag N; b = λ ⦃c⦄. tag N"),
            false,
        ),
        (both(plain, other, "a = λ x. tag N; b = λ ⦃c⦄. tag N"), true),
        // it has another value
        (
            format!(
                "{UP}other : C N\nother = up\n\nt : N × N\nt = (let instance x = up in tag N, let instance x = other in tag N)\n"
            ),
            false,
        ),
        // more unfolds
        (format!("{UP}{shut}t : At (tag T) → N\nt x = tag T\n"), true),
        (
            format!("{UP}{shut}t : At (tag T) → N\nunfolding T\nt x = tag T\n"),
            false,
        ),
        // the context is shorter
        (
            format!(
                "{DOWN}t : (N → N → {pair}) × {pair}\nt = (λ x y. let e : {pair} = refl in e, let e : {pair} = refl in e)\n"
            ),
            true,
        ),
    ] {
        let t = check(format!("{CLASS}{text}")).decls.pop().expect("t");
        assert_eq!(
            t.status == Status::Admitted,
            admitted,
            "{text}: {:?}",
            t.errors
        );
    }
}

/// A fit that was found under more binders is written as one that is found anew, and a chain of `let instance` at a universe is not read again at each place.
#[test]
fn a_fit_that_comes_again_is_written_alike_and_costs_little() {
    let text = "data L (A : Type 0) : Type 0 where\n  l : L A\n\nrecord K (A : Type 0) (n : N) : Type 0 where\n  k : N\n\n\
                instance axiom more : {A : Type 0} ⦃p : C N⦄ ⦃a b : (m : N) → K A m⦄ (n : N) → K (L A) n\n\n\
                instance axiom base : ⦃p : C N⦄ (n : N) → K N n\n\n\
                data At (A : Type 0) ⦃t : (x : N) → K A x⦄ : Type 0 where\n  at : At A\n\n\
                t : ((a b : N) → At N) → At (L (L N)) → N\nt x y = y\n";
    let t = (check_by_the_rule(format!("{CLASS}{UP}{text}")).decls.pop()).expect("t");
    let said = t.errors[0].message.to_string();
    assert!(
        said.contains("`At (L (L N)) ⦃t = more {A = L N} "),
        "{said}"
    );
    let steps = |n: usize| {
        let chain: String = (1..=n)
            .map(|k| {
                format!(
                    "let instance A{k} : Type 0 = A{0} × A{0} in let y = tag N in ",
                    k - 1
                )
            })
            .collect();
        let c = check(format!("{CLASS}{UP}t : Type 0 → N\nt A0 = {chain}z\n"));
        let t = c.decls.last().expect("t");
        assert!(t.errors.is_empty(), "{:?}", t.errors);
        t.steps.elaboration
    };
    let (small, large) = (steps(20), steps(40));
    assert!(large < 9 * small, "{small} steps for 20 and {large} for 40");
}

/// A premise about a field of what the goal speaks of is followed without the normal form of the other fields.
#[test]
fn a_premise_at_a_field_costs_no_normal_form() {
    let text = "abbrev big : N → (N → N) → N → N\nbig z f = f\nbig (s n) f = big n λ x. f (f x)\n\n\
                record Logic : Type 0 where\n  c : C N\n  more : N → N\n\nabbrev c_of : N → C N\nc_of m = record { tag = m }\n\n\
                axiom g : N → N → N\n\nabbrev model : N → Logic\nmodel m = record { c = c_of m; more = big 16 (g m) }\n\n\
                record Good (c : C N) (x : N) : Type 0 where\n  good : N\n\nrecord Case (l : Logic) (x : N) : Type 0 where\n  case : N\n\n\
                instance axiom good : (m : N) {n : N} ⦃h : Good (c_of m) n⦄ → Good (c_of m) (s n)\n\n\
                instance axiom case : (m : N) {n : N} ⦃h : Good (model m).c n⦄ → Case (model m) n\n\n\
                want : (l : Logic) (x : N) ⦃h : Case l x⦄ → N\nwant l x = z\n\n\
                t : (m n : N) ⦃h : Good (c_of m) n⦄ → N\nt m n = want (model m) (s n)\n";
    let t = check(format!("{CLASS}{text}")).decls.pop().expect("t");
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    assert!(t.steps.elaboration < 5_000, "{}", t.steps.elaboration);
    // (a field that drops its call does not hold it, or these two would lead to each other without end)
    let text = "record Box : Type 0 where\n  it : Three\n\nabbrev wrap : Three → Box\nwrap x = record { it = x }\n\n\
                abbrev mk : N → Three\nmk x = record { f = z; g = s (s x); h = s z }\n\n\
                record Q (r : Three) : Type 0 where\n  q : N\n\nrecord R (a b : N) : Type 0 where\n  r : N\n\n\
                instance axiom a : (x : N) ⦃h : Q (wrap (mk x)).it⦄ → R (s (mk x).f) x\n\n\
                instance axiom b : (x : N) ⦃h : R (s (mk (s x)).f) (s x)⦄ → Q (mk x)\n\n\
                want : (a b : N) ⦃c : R a b⦄ → N\nwant a b = z\n\nt : N → N\nt x = want (s (mk x).f) x\n";
    let three = "record Three : Type 0 where\n  f : N\n  g : N\n  h : N\n\n";
    let t = check(format!("{CLASS}{three}{text}"))
        .decls
        .pop()
        .expect("t");
    assert_ne!(t.status, Status::Admitted);
    assert!(t.steps.elaboration < 5_000, "{}", t.steps.elaboration);
}

/// Each line's fits have as premises what the lines before have found, in shorter contexts. The cost does not double with each line.
#[test]
fn fits_of_earlier_lines_do_not_double() {
    let both = "record B (A : Type 0) : Type 0 where\n  it : A\n\nrecord D (A : Type 0) : Type 0 where\n  tag : N\n\n\
                instance c : {A : Type 0} ⦃c : C A⦄ ⦃d : D A⦄ → C (B A)\nc = record { tag = z }\n\n\
                instance d : {A : Type 0} ⦃c : C A⦄ ⦃d : D A⦄ → D (B A)\nd = record { tag = z }\n\n\
                up : {A : Type 0} ⦃c : C A⦄ ⦃d : D A⦄ → A → B A\nup x = record { it = x }\n\n\
                t : {A : Type 0} ⦃c : C A⦄ ⦃d : D A⦄ → A → N\nt x = ";
    // (the second premise skips a line)
    let skips = "record F (n : N) (A : Type 0) : Type 0 where\n  tag : N\n\n\
                 instance f : {n : N} {A : Type 0} ⦃a : F (s (s n)) A⦄ ⦃b : F n A⦄ → F (s (s (s n))) A\nf = record { tag = z }\n\n\
                 want : (n : N) (A : Type 0) ⦃f : F n A⦄ → N\nwant n A = z\n\n\
                 t : (A : Type 0) ⦃a : F z A⦄ ⦃b : F (s z) A⦄ ⦃c : F (s (s z)) A⦄ → N\nt A = ";
    // (a premise that a later type names is put in by unification)
    let named = "record B (A : Type 0) : Type 0 where\n  it : A\n\nrecord D (A : Type 0) : Type 0 where\n  tag : N\n\n\
                 record U {A : Type 0} (d : D A) : Type 0 where\n\n\
                 instance c : {A : Type 0} ⦃d : D A⦄ ⦃u : U d⦄ → C (B A)\nc = record { tag = z }\n\n\
                 instance d : {A : Type 0} ⦃a : C A⦄ ⦃b : C A⦄ → D (B A)\nd = record { tag = z }\n\n\
                 up : {A : Type 0} ⦃c : C A⦄ → A → B (B A)\nup x = record { it = record { it = x } }\n\n\
                 t : {A : Type 0} ⦃c : C A⦄ → A → N\nt x = ";
    let number = |k: usize| format!("{}z{}", "(s ".repeat(k), ")".repeat(k));
    let wants = |k: usize| format!("let y : N = want {} A in ", number(k + 3));
    for text in [
        format!("{both}{}z\n", "let x = up x in ".repeat(24)),
        format!("{named}{}z\n", "let x = up x in ".repeat(14)),
        format!("{skips}{}z\n", (0..40).map(wants).collect::<String>()),
    ] {
        let t = check(format!("{CLASS}{text}")).decls.pop().expect("t");
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        assert!(t.steps.elaboration < 1_000_000, "{}", t.steps.elaboration);
    }
}

/// A recursive call at a pattern's constructor descends, whatever fields another constructor of that name has.
#[test]
fn a_call_descends_beside_another_constructor_of_the_name() {
    let c = check(format!(
        "{CLASS}data U : Type 0 where\n  p : ⦃u : C N⦄ → U\n\ndata T : Type 0 where\n  end : T\n  in' : T → T\n  p : ⦃t : C N⦄ → T → T\n\n\
         f : T → N\nf end = z\nf (in' end) = z\nf (in' (in' r)) = f (in' r)\nf (in' (p r)) = f (p r)\nf (p r) = f r\n"
    ));
    assert_eq!(c.decls.last().expect("f").status, Status::Admitted);
}

/// A pattern is quoted without the names that antt gave its fields.
#[test]
fn a_pattern_is_quoted_as_it_is_written() {
    for pattern in ["p n", "p ⦃c = _⦄ n"] {
        let c = check(format!(
            "{CLASS}data P : Type 0 where\n  p : ⦃c : C N⦄ → N → P\n\nt : P → P\nt x = elim x [ {pattern} ↦ x ]\n"
        ));
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        assert!(said.contains(&format!("write `{pattern}`")), "{said}");
    }
}

fn run(files: &[(&str, String)], dir: Option<&std::path::Path>) -> crate::session::LibraryChecked {
    let files: Vec<_> = (files.iter().map(|(m, text)| (m.to_string(), text.clone()))).collect();
    let cache = dir.map(|dir| Cache {
        dir: dir.to_path_buf(),
        threads: 0,
    });
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            cache,
            ..CheckOptions::on(stack)
        };
        let mut modules = MemoryModules(files.into_iter().collect());
        check_modules(&["Top".to_string()], &mut modules, options).expect("opens")
    })
}

/// A line brings the instances that it names, under any name and through any module; a module brought whole brings none. No such leaf is called unused.
#[test]
fn a_use_line_brings_the_instances_that_it_names() {
    let with = |text: &str| format!("from Class use N, z, s, C\n\n{text}");
    let accepted = |header: &str, is: &str| {
        let top = format!(
            "from Class use N, z, s, tag\n{header}\nt : Id N (s ({is})) (s (tag N))\nt = refl\n\nu : N\nu = z\n"
        );
        let files = [
            ("Class", CLASS.to_string()),
            ("Up", with(UP)),
            ("Down", with(DOWN)),
            ("Again", "pub from Up use up\n".to_string()),
            ("Top.Below", with(DOWN)),
            ("Top", top),
        ];
        let c = run(&files, None);
        let top = c.module("Top").expect("reported");
        (c.accepted(), top.unused.len())
    };
    assert_eq!(accepted("from Up use up\n", "z"), (true, 0));
    assert_eq!(accepted("from Down use down as mine\n", "s z"), (true, 0));
    assert_eq!(accepted("from Again use up\n", "z"), (true, 0));
    assert_eq!(
        accepted("from Again use up\nfrom Up use up as it\n", "z"),
        (true, 0)
    );
    assert_eq!(
        accepted("mod Below\nfrom Top.Below use *\n", "s z"),
        (true, 0)
    );
    assert!(!accepted("use Up\n", "z").0);
    assert!(!accepted("from Up use up\nfrom Down use down\n", "z").0);
}

/// A set of instances stands for its members, also over a cache.
#[test]
fn a_set_brings_its_instances() {
    let dir = std::env::temp_dir().join(format!("antt-instances-set-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let accepted = |up: &str, sets: &str| {
        let with = |text: &str| format!("from Class use N, z, s, C\n\n{text}");
        let top = "from Class use N, z, s, tag\nfrom Sets use all\n\nt : Id N (s z) (s (tag N))\nt = refl\n";
        let files = [
            ("Class", CLASS.to_string()),
            ("Up", with(up)),
            ("Down", with(DOWN)),
            (
                "Sets",
                format!("from Up use up\nfrom Down use down\n\n{sets}"),
            ),
            ("Top", top.to_string()),
        ];
        let [cold, warm] = [None, Some(&*dir)].map(|dir| {
            let c = run(&files, dir);
            (
                c.accepted(),
                c.module("Top").map_or(0, |it| it.unused.len()),
            )
        });
        assert_eq!(cold.0, warm.0, "{up}{sets}");
        cold
    };
    let one = "pub instances all = (up)\n";
    assert_eq!(accepted(UP, one), (true, 0));
    assert!(!accepted(UP, "pub ruleset all = (up)\n").0);
    let nested = "pub instances some = (up)\n\npub instances all = (some)\n";
    assert_eq!(accepted(UP, nested), (true, 0));
    assert!(!accepted(UP, "pub instances all = (up, down)\n").0);
    assert!(accepted(UP, one).0);
    assert!(!accepted(UP.trim_start_matches("instance "), one).0);
    assert!(!accepted(&UP.replace("= z }", "= N }"), one).0);
    assert!(!accepted(&UP.replace("= z }", "= N }"), one).0);
    assert!(accepted(UP, one).0);
    let _ = std::fs::remove_dir_all(&dir);
}

/// `instances` is a word by its place, lists instances alone, and is no list of a tactic's.
#[test]
fn instances_is_a_word_by_its_place() {
    let last = |text: &str| {
        let it = check(format!("{CLASS}{UP}{text}"))
            .decls
            .pop()
            .expect("one");
        (it.errors.first()).map_or(String::new(), |it| it.message.to_string())
    };
    assert_eq!(last("instances : N → N\ninstances n = n\n"), "");
    assert_eq!(
        last("instances : N → N\ninstances z = z\ninstances n = n\n"),
        ""
    );
    assert_eq!(
        last("mod _ (A : Type 0) where\n  abbrev instances : A → A\n  instances a = a\n"),
        ""
    );
    assert_eq!(last("instances a = up\n\ninstances b = (a, up)\n"), "");
    for text in [
        "«instances» : N → N\ninfixl 5 ◌+◌\ninstances n = n\n",
        "infix 5 ◌!\n◌! : N → N\nz ! = z\ninstances ! = z\n",
        "f : N\nf = instances z\n  where\n    instances : N → N\n    instances n = n\n",
    ] {
        assert!(!last(text).contains("lists"), "{text}");
    }
    for entry in ["tag", "z", "← up", "tag N"] {
        assert!(last(&format!("instances a = ({entry})\n")).contains("`instances` lists"));
    }
    for text in ["ruleset b = (a)\n", "t : Id N z z\nt = simp a\n"] {
        assert!(last(&format!("instances a = (up)\n\n{text}")).contains("a set of instances"));
    }
}

/// A glob that comes to bring one more instance is seen over a cache.
#[test]
fn the_cache_sees_what_a_glob_gains() {
    let dir = std::env::temp_dir().join(format!("antt-instances-glob-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let accepted = |below: &str| {
        let top =
            "mod Below\nfrom Class use N, tag\nfrom Top.Below use *\n\nlooks : N\nlooks = tag N\n";
        let files = [
            ("Class", CLASS.to_string()),
            ("Top.Below", format!("from Class use N, z, s, C\n\n{below}")),
            ("Top", top.to_string()),
        ];
        run(&files, Some(&dir)).accepted()
    };
    let unmarked = DOWN.replace("instance ", "");
    assert!(accepted(UP));
    assert!(!accepted(&format!("{UP}{DOWN}")));
    assert!(accepted(&format!("{UP}{unmarked}")));
    assert!(!accepted(&format!("{UP}{DOWN}")));
    let _ = std::fs::remove_dir_all(&dir);
}

/// A ring closes through `far`, which is never tried. What the first declaration finds of it serves the second, which reads the same.
#[test]
fn what_is_found_of_an_instance_is_read_by_each_declaration() {
    let dir = std::env::temp_dir().join(format!("antt-instances-far-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let class = |name| format!("pub record {name} (A : Type 0) : Type 0 where\n  pub tag : N\n\n");
    let statuses = |[k, place, at]: [&str; 3]| {
        let base = format!(
            "{CLASS}{}{}{}pub data L (A : Type 0) : Type 0 where\n\nabbrev pub K : Type 0 → Type 0\nK A = {k} A\n\n\
             pub record G (A : Type 0) {place} : Type 0 where\n  pub tag : N\n\n\
             instance axiom pub d : {{A : Type 0}} ⦃c : C A⦄ → D A\n\ninstance axiom pub c : {{A : Type 0}} ⦃e : E A⦄ → C A\n\n\
             instance axiom pub e : E N\n\ninstance axiom pub far : {{A : Type 0}} ⦃k : K (L A)⦄ → E (L A)\n\n\
             instance axiom pub near : {{A : Type 0}} ⦃g : G (L (L A)) {at}⦄ → E (L (L A))\n\n\
             instance axiom pub back : {{A : Type 0}} ⦃d : D A⦄ → G A {at}\n\npub instances all = (d, c, e, far, near, back)\n",
            class("D"),
            class("E"),
            class("F")
        );
        let top = "from Base use N, z, D, all\n\nf : ⦃d : D N⦄ → N\nf = z\n\nfirst : N\nfirst = f\n\nsecond : N\nsecond = f\n";
        let c = run(&[("Base", base), ("Top", top.into())], Some(&dir));
        let decls = &c.module("Top").expect("reported").decls;
        Vec::from_iter(decls[1..].iter().map(|d| d.status))
    };
    let open = ["F", "(n : N)", "z"];
    for closed in [["D", "(n : N)", "z"], ["F", "⦃n : N⦄", "⦃n = z⦄"]] {
        assert_eq!(statuses(open), [Status::Admitted; 2]);
        assert_eq!(statuses(closed), [Status::Rejected; 2], "{closed:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// With a short stack nothing is taken from other declarations, and the look-up takes the same steps to the same end.
#[test]
fn a_look_up_does_not_go_by_the_size_of_the_stack() {
    let class = |head| format!("record {head} : Type 0 where\n  pub c : N\n");
    let family = |name| class(format!("{name} (f : N → Type 0)"));
    let text = format!(
        "data N : Type 0 where\n  z : N\n  s : N → N\nabbrev want : (X : Type 0) ⦃c : X⦄ → X\nwant X ⦃c⦄ = c\n{}{}{}{}{}{}{}\
         axiom F : N → (N → N) → N → Type 0\ng : N → N\ng x = x\nabbrev v : Type 0\nv = Box (F z g)\n\
         instance axiom c3 : {{f : N → Type 0}} {{t : Type 0}} ⦃a : K (F z g)⦄ ⦃b : No⦄ → C f t\n\
         instance axiom i : {{n : N}} {{t : Type 0}} ⦃q : D (F n g)⦄ → C (F (s n) g) t\n\
         instance axiom c2 : {{t : Type 0}} → C J t\n\
         instance axiom d : {{f : N → Type 0}} ⦃q : (x : N) → E (f x)⦄ → D f\n\
         instance axiom e : {{m y : N}} ⦃q : J m⦄ → E (F m g y)\ninstance axiom j0 : J z\n\
         instance axiom j1 : {{n : N}} ⦃q : C (F n g) N⦄ → J (s n)\nt : C (F (s z) (λ a. g a)) v\nt = want _\n",
        class("C (f : N → Type 0) (t : Type 0)".into()),
        class("E (A : Type 0)".into()),
        class("J (n : N)".into()),
        class("No".into()),
        family("D"),
        family("K"),
        family("Box"),
    );
    let on = |mib: usize| {
        let text = text.clone();
        let run = move || {
            let stack = antt_terms::StackBudget::at_thread_entry(mib << 20);
            let c = crate::session::check_file_with(&text, CheckOptions::on(stack));
            let t = c.decls.last().expect("declared");
            (t.status, t.steps.elaboration)
        };
        let thread = std::thread::Builder::new().stack_size(mib << 20).spawn(run);
        thread.expect("a thread").join().expect("no unwinding")
    };
    assert_eq!(on(8), on(64));
}

/// A record of a declaration that looks something up holds while the same instances are in scope; one that looks nothing up does not ask. A mark that comes or goes in another module is seen.
#[test]
fn the_cache_goes_by_the_instances_in_scope() {
    let dir = std::env::temp_dir().join(format!("antt-instances-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let uses = "looks : N\nlooks = tag N\n\nwrites : N\nwrites = tag N ⦃c = up⦄\n";
    let top = |base: &str, between: &str| {
        let top = format!("from Base use N, z, s, C, tag, up\n\n{between}{uses}");
        run(
            &[("Base", format!("{CLASS}{base}")), ("Top", top)],
            Some(&dir),
        )
    };
    let row = |c: &crate::session::LibraryChecked, name: &str| {
        let decls = &c.module("Top").expect("reported").decls;
        let d = decls.iter().find(|d| d.name == name).expect("declared");
        (d.status, d.record.clone())
    };
    assert!(top(UP, "").accepted());
    let second = top(UP, DOWN);
    let (status, record) = row(&second, "looks");
    assert_eq!(status, Status::Rejected);
    assert!(
        matches!(&record, RecordUse::NotInstalled { why: NotUsed::Stale { read, .. }, .. } if *read == ReadKind::Instances),
        "{record:?}"
    );
    assert!(matches!(
        row(&second, "writes").1,
        RecordUse::Installed { .. }
    ));
    assert!(top(UP, "").accepted());
    // (one that is mended is seen, though another fitted)
    let broken = top(UP, "instance down : C N\ndown = z\n\n");
    assert_eq!(row(&broken, "looks").0, Status::Admitted);
    let mended = top(UP, "instance down : C N\ndown = record { tag = z }\n\n");
    assert_eq!(row(&mended, "looks").0, Status::Rejected);
    // (a block's parameters read what stands above the block, and the records inside hold)
    let block = "data At (n : N) : Type 0 where\n  at : At n\n\nmod _ (a : At (tag N)) where\n  instance inside : C (N × N)\n  inside = record { tag = z }\n\n  \
                 data D : Type 0 where\n    d : D\n\n  it : At z\n  it = a\n\n";
    assert!(top(UP, block).accepted());
    let again = top(UP, &format!("one : N\none = z\n\n{block}"));
    for name in ["inside", "D", "it", "looks"] {
        assert!(
            matches!(row(&again, name).1, RecordUse::Installed { .. }),
            "{name}"
        );
    }
    // (a private one in the parameters of a block, and one below that did not scope)
    let private = "record D : Type 0 where\n  d : N\n\ninstance it : D\nit = record { d = z }\n\nabbrev of : ⦃d : D⦄ → N\nof ⦃d⦄ = d.d\n\n\
                   mod _ (e : Id N of z) where\n  a : N\n  a = z\n\n";
    assert!(top(UP, private).accepted());
    let below = top(
        UP,
        "above : N\nabove = tag (N × N)\n\ninstance bad : C (N × N)\nbad = nowhere\n\nafter : N\nafter = tag (N × N)\n\n",
    );
    assert_eq!(row(&below, "above").0, Status::Rejected);
    assert_eq!(row(&below, "after").0, Status::Skipped);
    // (a constructor's field that comes to stand in `⦃ ⦄`)
    let packed = |field: &str| {
        let of = "data At (c : C N) : Type 0 where\n  at : At c\n\n";
        format!(
            "{of}data P : Type 0 where\n  p : {field} → At c → P\n\nun : P → N\nun (p n) = tag N\n\n"
        )
    };
    assert!(top(UP, &packed("{c : C N}")).accepted());
    let two = top(UP, &packed("⦃c : C N⦄"));
    assert_eq!(row(&two, "un").0, Status::Rejected);
    // (a tactic's look-up, and the brackets of the lemma that it lists)
    let listed = |binder: &str, more: &str| {
        format!(
            "axiom Good : N → Type 0\naxiom good : {binder} → (n : N) → Good n\n\n{more}found : Good z\nfound = search good\n\n"
        )
    };
    let found = |binder, more| row(&top(UP, &listed(binder, more)), "found").0;
    assert_eq!(found("⦃c : C N⦄", ""), Status::Admitted);
    assert_eq!(found("⦃c : C N⦄", DOWN), Status::Rejected);
    assert_eq!(found("⦃c : C N⦄", ""), Status::Admitted);
    assert_eq!(found("(c : C N)", ""), Status::Rejected);
    // (one of another class that comes to the goal's: brought by the header, and declared here)
    let other = |class: &str| {
        format!(
            "pub record D (A : Type 0) : Type 0 where\n  pub tag : N\n\ninstance pub it : {class} N\nit = record {{ tag = z }}\n\n"
        )
    };
    for brought in [true, false] {
        for class in ["D", "C", "D"] {
            let c = match brought {
                true => top(&format!("{UP}{}", other(class)), "from Base use it\n\n"),
                false => top(UP, &other(class)),
            };
            assert_eq!(c.accepted(), class == "D", "{brought} {class}");
        }
    }
    let unmarked = UP.replace("instance ", "");
    assert!(!top(&unmarked, "").accepted());
    assert!(top(UP, "").accepted());
    let _ = std::fs::remove_dir_all(&dir);
}
