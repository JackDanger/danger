// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A record that opens a field `m`, a parent: where `c`'s record has no field `x`, `c.x` means `c.m.x`, and so on down
//! ([`crate::elab::Elab::record_sig`] for what is asked where the record is declared).

use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
use antt_text::digest::Hashed as _;

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data At (n : ℕ) : Type 0 where
  at : At n

record P0 : Type 0 where
  start : ℕ
  i : ℕ

record P1 : Type 0 where
  before : P0
  open before use *
  known : At before.start

record P2 : Type 0 where
  before : P1
  open before use *
  last : At before.before.i

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_file_with(&src, options)
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

#[track_caller]
fn admitted(c: &Checked, name: &str) {
    let d = decl(c, name);
    assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
}

/// A name in the list of an `open` line is found as `c.x` finds it.
#[test]
fn the_list_of_an_open_line_looks_through_a_parent() {
    let c = check(
        "mod _ (c : P2) where\n  open c use start as s\n\n  t : At c.before.before.start → At s\n  t a = a\n",
    );
    admitted(&c, "t");
    let c = check(
        "mod _ (c : P2) where\n  open c use start as s\n\n  t : At c.before.before.start\n  t = ?\n",
    );
    let goal = &decl(&c, "t").goals[0];
    assert_eq!(goal.goal.as_ref().expect("a goal").glued, "At s");
    assert_eq!(goal.opened.len(), 1);
    let c = check("t : P2 → ℕ\nt c = ?\n  where\n    open c use start as s, before.i\n");
    assert_eq!(decl(&c, "t").goals[0].opened.len(), 2);
}

/// The words of `name`'s one error.
#[track_caller]
fn refused(c: &Checked, name: &str) -> String {
    let [e] = &decl(c, name).errors[..] else {
        panic!("{name} has not one error: {:?}", decl(c, name).errors)
    };
    e.words().into_owned()
}

/// The kernel's hash of the body of the admitted definition `name`.
#[track_caller]
fn body(c: &Checked, name: &str) -> String {
    admitted(c, name);
    let d = c.globals.lookup(&super::own(name)).expect("a definition");
    format!("{:?}", c.globals.body_hash(d).expect("a body"))
}

/// The kernel gets the long path: the two texts make one term.
#[test]
fn a_field_further_down_is_found_and_the_kernel_sees_the_long_path() {
    let c = check(
        "short : P2 → ℕ
short c = c.start
long : P2 → ℕ
long c = c.before.before.start

short1 : (c : P2) → At c.start
short1 c = c.known
long1 : (c : P2) → At c.before.before.start
long1 c = c.before.known

own : (c : P2) → At c.i
own c = c.last

dotted : P2 → ℕ
dotted c = c.start
",
    );
    assert_eq!(body(&c, "short"), body(&c, "long"));
    assert_eq!(body(&c, "short1"), body(&c, "long1"));
    assert_eq!(body(&c, "dotted"), body(&c, "long"));
    admitted(&c, "own");
}

/// Every record of a chain may call its parent the same: a record's own field is found first, so `c.before.before` stays a path.
#[test]
fn a_path_that_ends_in_a_whole_earlier_record_stays_as_it_is() {
    let c = check(
        "one : P2 → P1
one c = c.before
two : P2 → P0
two c = c.before.before
three : P2 → ℕ
three c = c.before.before.before
",
    );
    admitted(&c, "one");
    admitted(&c, "two");
    assert!(refused(&c, "three").starts_with("record `P0` has no field `before`"));
}

#[test]
fn a_field_that_is_nowhere_is_refused_with_the_fields_of_the_parents_too() {
    let c = check("f : P2 → ℕ\nf c = c.nowhere\ng : P0 → ℕ\ng c = c.nowhere\n");
    assert_eq!(
        refused(&c, "f"),
        "record `P2` has no field `nowhere` — the fields that can be named here are `before`, `last`, `known`, `start`, `i`"
    );
    assert_eq!(
        refused(&c, "g"),
        "record `P0` has no field `nowhere` — the fields that can be named here are `start`, `i`"
    );
}

/// Which record a value is of goes by the head of its type once that is computed, as for a field of the record itself. So the short path is read wherever the
/// long one is, and nowhere else.
#[test]
fn the_record_is_found_by_the_computed_head_of_the_type() {
    let c = check(
        "abbrev A2 : Type 0
A2 = P2
through-an-abbrev : A2 → ℕ
through-an-abbrev c = c.start

D2 : Type 0
D2 = P2
shut : D2 → ℕ
shut c = c.start
shut-long : D2 → ℕ
shut-long c = c.before.before.start
unfolded : D2 → ℕ
unfolding D2
unfolded c = c.start

abbrev F : ℕ → Type 0
F zero = P2
F (suc n) = ℕ
stuck : (n : ℕ) → F n → ℕ
stuck n c = c.start
computed : F zero → ℕ
computed c = c.start

ap' : {A B : Type 0} → (A → B) → A → B
ap' f a = f a
solved-later : P2 → ℕ
solved-later c = ap' (λ r. r.start) c
never-solved : ℕ
never-solved = (λ r. r.start) ?

of-a-subtype : (i : 𝕀) (d : P2) → P2 [ i = 0 ↦ d ] → ℕ
of-a-subtype i d c = c.start
of-a-call : (ℕ → P2) → ℕ
of-a-call f = (f zero).start
",
    );
    for name in [
        "through-an-abbrev",
        "unfolded",
        "computed",
        "solved-later",
        "of-a-subtype",
        "of-a-call",
    ] {
        admitted(&c, name);
    }
    // (the same refusal, word for word but for the field, as the long path gets)
    assert_eq!(
        refused(&c, "shut").replace(".start", ".before"),
        refused(&c, "shut-long")
    );
    assert!(
        refused(&c, "stuck")
            .starts_with("`.start` projects from a record, but this has type `F n`"),
        "{}",
        refused(&c, "stuck")
    );
    assert!(!decl(&c, "never-solved").errors.is_empty());
}

/// A text that is admitted stays admitted, and means the same, when a term is put in for a variable: which fields are put in hangs on the records' declarations alone.
#[test]
fn what_is_put_in_is_stable_under_substitution() {
    let c = check(
        "record Q (n : ℕ) : Type 0 where
  before : P2
  open before use *
  here : At n

open-term : (n : ℕ) → Q n → ℕ
open-term n c = c.start
closed-term : Q zero → ℕ
closed-term c = c.start
closed-long : Q zero → ℕ
closed-long c = c.before.before.before.start

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
instance-of : (c : Q zero) → open-term zero c ≡ closed-term c
unfolding open-term closed-term
instance-of c = λ i. c.start
",
    );
    admitted(&c, "open-term");
    assert_eq!(body(&c, "closed-term"), body(&c, "closed-long"));
    admitted(&c, "instance-of");
}

/// What can be reached from a record is a fact of its declaration, where nothing unfolds but an `abbrev`.
#[test]
fn the_fields_type_is_a_declared_record() {
    let c = check(
        "abbrev A0 : Type 0
A0 = P0
record ThroughAnAbbrev : Type 0 where
  f : A0
  open f use *

record AtAParameter (A : Type 0) : Type 0 where
  f : A
  open f use *

D0 : Type 0
D0 = P0
record AtAShutDefinition : Type 0 where
  f : D0
  open f use *

record AtADataType : Type 0 where
  f : ℕ
  open f use *

record AtARecordWithNoName : Type 0 where
  f : record { x : ℕ }
  open f use *

record AtAProduct : Type 0 where
  f : ℕ × ℕ
  open f use *

record AtAFunction : Type 0 where
  f : ℕ → P0
  open f use *

used : ThroughAnAbbrev → ℕ
used c = c.start
",
    );
    admitted(&c, "ThroughAnAbbrev");
    admitted(&c, "used");
    for (name, ty) in [
        ("AtAParameter", "A"),
        ("AtAShutDefinition", "D0"),
        ("AtADataType", "ℕ"),
        ("AtARecordWithNoName", "record {x : ℕ}"),
        ("AtAProduct", "ℕ × ℕ"),
        ("AtAFunction", "ℕ → P0"),
    ] {
        let said = refused(&c, name);
        let begins = format!(
            "a field can be opened if its type is a declared record, and `{ty}` is not one"
        );
        assert!(said.starts_with(&begins), "{name}: {said}");
    }
}

/// A field named like one further down is refused where its record is declared.
#[test]
fn a_clash_of_names() {
    let c = check(
        "record N1 : Type 0 where
  before : P0
  open before use *
  i : At zero

record N2 : Type 0 where
  before : P1
  open before use *
  start : At zero

record Unmarked : Type 0 where
  back : P1
  open back use *
  before : ℕ
",
    );
    {
        assert_eq!(
            refused(&c, "N1"),
            "the field `i` is named like a field of record `P0`, to which this record's `open` leads: rename one of them"
        );
        assert_eq!(
            refused(&c, "N2"),
            "the field `start` is named like a field of record `P0`, to which this record's `open` leads: rename one of them"
        );
        assert_eq!(
            refused(&c, "Unmarked"),
            "the field `before` is named like a field of record `P1`, to which this record's `open` leads: rename one of them"
        );
    }
}

/// Behind lines whose types are written records, a line's type may go by the arguments and fields on the way.
#[test]
fn a_clash_behind_a_type_that_is_computed() {
    let c = check(
        "abbrev Same : ℕ → Type 0
Same n = P0

record Low (n : ℕ) : Type 0 where
  count : ℕ
  picked : Same count
  open picked use *

record Mid (n : ℕ) : Type 0 where
  size : ℕ
  low : Low size
  open low use *

record High : Type 0 where
  size' : ℕ
  mid : Mid size'
  open mid use *
  bare : At start

record Clash : Type 0 where
  high : High
  open high use *
  i : ℕ
",
    );
    admitted(&c, "High");
    assert_eq!(
        refused(&c, "Clash"),
        "the field `i` is named like a field of record `P0`, to which this record's `open` leads: rename one of them"
    );
}

/// A pattern and a literal name a record's own fields.
#[test]
fn a_pattern_and_a_literal_look_through_nothing() {
    let c = check(
        "pattern : P1 → ℕ
pattern = λ record { before = b ; known = k ; start = s }. s
own-pattern : P1 → ℕ
own-pattern = λ record { before = b ; known = k }. b.start
literal : P0 → P1
literal p = record { start = zero ; i = zero ; known = at }
own-literal : P0 → P1
own-literal p = record { before = p ; known = at }
",
    );
    assert!(!decl(&c, "pattern").errors.is_empty());
    assert!(!decl(&c, "literal").errors.is_empty());
    admitted(&c, "own-pattern");
    admitted(&c, "own-literal");
}

/// A chain of `n` records, each with a field of its own, and the two paths from the last to the first one's field.
fn chain(n: usize) -> String {
    use std::fmt::Write as _;
    let mut text = String::from("record C0 : Type 0 where\n  x0 : ℕ\n\n");
    for k in 1..=n {
        let _ = write!(
            text,
            "record C{k} : Type 0 where\n  before : C{}\n  open before use *\n  x{k} : ℕ\n\n",
            k - 1
        );
    }
    let _ = write!(
        text,
        "short : C{n} → ℕ\nshort c = c.x0\nlong : C{n} → ℕ\nlong c = (c{}).x0\nnowhere : C{n} → ℕ\nnowhere c = c.y\n",
        ".before".repeat(n)
    );
    text
}

/// The longest chain in Rattle's tree has 49 links. The looking is a loop, so a far longer one takes no stack.
#[test]
fn a_long_chain() {
    for n in [49, 1000] {
        let c = check(&chain(n));
        assert_eq!(body(&c, "short"), body(&c, "long"), "{n}");
        assert!(
            refused(&c, "nowhere").starts_with(&format!("record `C{n}` has no field `y`")),
            "{n}"
        );
        // (the short path costs no more than a fixed share over the long one)
        let steps = |name| decl(&c, name).steps.elaboration;
        assert!(
            steps("short") <= steps("long") * 2 + 100,
            "{n}: {} against {}",
            steps("short"),
            steps("long")
        );
    }
}

/// The type of `name`'s one goal, as stated.
#[track_caller]
fn goal(c: &Checked, name: &str) -> String {
    let [goal] = &decl(c, name).goals[..] else {
        panic!("{name} has not one goal: {:?}", decl(c, name).errors)
    };
    goal.goal.as_ref().expect("a type").glued.clone()
}

/// A goal shows the short path where the declared types tell the record, and what it shows is read back as the same type.
#[test]
fn a_goal_shows_the_short_path_and_the_short_path_reads_back() {
    let stated = [
        // (the statement as its author wrote it, long; what the goal shows)
        ("At c.before.before.start", "At c.start"),
        ("At c.before.before.i", "At c.i"),
        // (a path that ends in a whole earlier record stays)
        ("Whole c.before.before", "Whole c.before.before"),
        ("Whole1 c.before", "Whole1 c.before"),
        // (from a call, which stands in parentheses)
        (
            "(f : ℕ → P2) → At (f zero).before.before.start",
            "At (f 0).start",
        ),
    ];
    let mut text = String::from(
        "data Whole (p : P0) : Type 0 where\n  whole : Whole p\ndata Whole1 (p : P1) : Type 0 where\n  whole1 : Whole1 p\n",
    );
    for (k, (long, _)) in stated.iter().enumerate() {
        let binds = if long.starts_with("(f") { " f" } else { "" };
        text += &format!("g{k} : (c : P2) → {long}\ng{k} c{binds} = ?\n");
    }
    let c = check(&text);
    let mut back = text.clone();
    for (k, (long, short)) in stated.iter().enumerate() {
        assert_eq!(goal(&c, &format!("g{k}")), *short, "{long}");
        // (the print, pasted where the statement stood, states the same: the one is handed over for the other)
        let (binder, result) = match long.strip_prefix("(f : ℕ → P2) → ") {
            Some(result) => ("(f : ℕ → P2) ", result),
            None => ("", *long),
        };
        let f = if binder.is_empty() { "" } else { " f" };
        back += &format!("b{k} : (c : P2) {binder}→ {result} → {short}\nb{k} c{f} x = x\n");
    }
    let c = check(&back);
    (0..stated.len()).for_each(|k| admitted(&c, &format!("b{k}")));
}

/// Parents that are named after places reach a whole earlier record from any later one, and it is shown so. A parent named like the one above it is no clash, and the nearest is meant.
#[test]
fn a_parents_own_name_reaches_a_whole_earlier_record() {
    let c = check(
        "data Is (p : P0) : Type 0 where
  is : Is p
record Q1 : Type 0 where
  at-start : P0
  open at-start use *
  a : ℕ
record Q2 : Type 0 where
  at-loop : Q1
  open at-loop use *
  b : ℕ
short : Q2 → P0
short c = c.at-start
long : Q2 → P0
long c = c.at-loop.at-start
shown : (c : Q2) → Is c.at-loop.at-start
shown c = ?
record Q3 : Type 0 where
  at-start : Q2
  open at-start use *
nearest : Q3 → Q2
nearest c = c.at-start
",
    );
    assert_eq!(body(&c, "short"), body(&c, "long"));
    assert_eq!(goal(&c, "shown"), "Is c.at-start");
    admitted(&c, "nearest");
}

/// A plain `open` is seen in its module and below it, `pub open` everywhere. A private field down the chain clashes as a public one does, behind a plain `open` too.
#[test]
fn what_is_private_down_the_chain() {
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data At (n : ℕ) : Type 0 where\n\npub record T : Type 0 where\n  pub x : ℕ\n  y : ℕ\n\n\
               pub record Wide : Type 0 where\n  pub t : T\n  pub open t use *\n\npub record Shut : Type 0 where\n  pub t : T\n  open t use *\n\npub home : Shut → ℕ\nhome c = c.x\n";
    let app = "from lib.Low use ℕ, At, T, Wide, Shut\n\nwide : Wide → ℕ\nwide c = c.x\n\nhidden : Wide → ℕ\nhidden c = c.y\n\nshut : Shut → ℕ\nshut c = c.x\n\n\
               shown : (c : Shut) → At c.t.x\nshown c = ?\n\nrecord R : Type 0 where\n  m : T\n  open m use *\n  y : ℕ\n\nrecord S : Type 0 where\n  m : Shut\n  open m use *\n  x : ℕ\n\n\
               record Z : Type 0 where\n  t : Shut\n  open t use *\n\nlisted : Z → ℕ\nlisted c = ?\n";
    let from = |module: &'static str| {
        antt_terms::with_large_stack(move |stack| {
            let low = [("lib.Low".to_string(), low.to_string())];
            let mut low = crate::session::MemoryModules(low.into_iter().collect());
            let options = CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            crate::session::check_with(app, module, &mut low, options)
        })
    };
    let (outside, below) = (from("lib.App"), from("lib.Low.Below"));
    assert!(refused(&outside, "hidden").contains("the field `y` of record `T` is private"));
    assert!(refused(&outside, "shut").starts_with("record `Shut` has no field `x`"));
    assert_eq!(goal(&outside, "shown"), "At c.t.x");
    assert_eq!(goal(&below, "shown"), "At c.x");
    // (`c.t` means the nearer field, so the one behind it is not listed under that name)
    let listed = crate::report::lines_beside_the_context(&decl(&outside, "listed").goals[0]);
    assert_eq!(listed, ["c.t : Shut"]);
    for name in ["hidden", "shut"] {
        assert_eq!(decl(&below, name).status, Status::Admitted, "{name}");
    }
    for c in [&outside, &below] {
        assert_eq!(decl(c, "wide").status, Status::Admitted);
        assert!(refused(c, "R").starts_with("the field `y` is named like a field of record `T`"));
        assert!(refused(c, "S").starts_with("the field `x` is named like a field of record `T`"));
    }
}

/// A label that is a number is a label like another.
#[test]
fn a_number_is_looked_for_too() {
    let c = check(
        "record N0 : Type 0 where
  0 : ℕ
  1 : ℕ
record N1 : Type 0 where
  before : N0
  open before use *
  2 : ℕ
record Clash : Type 0 where
  before : N0
  open before use *
  0 : ℕ
short : N1 → ℕ
short c = c.1
long : N1 → ℕ
long c = c.before.1
shown : (c : N1) → At c.before.1
shown c = ?
",
    );
    assert_eq!(body(&c, "short"), body(&c, "long"));
    assert!(refused(&c, "Clash").starts_with("the field `0` is named like a field of record `N0`"));
    assert_eq!(goal(&c, "shown"), "At c.1");
}

/// A refusal's two sides show the short path too, and are told apart where they would read alike.
#[test]
fn a_refusal_shows_the_short_path() {
    let c = check("r : (c : P2) → At c.before.before.start → At c.before.before.i\nr c x = x\n");
    let said = refused(&c, "r");
    assert!(
        said.contains("At c.start") && said.contains("At c.i") && !said.contains(".before"),
        "{said}"
    );
}

/// At 49 links, the longest chain of Rattle's tree, and far past it.
#[test]
fn a_goal_at_the_end_of_a_long_chain() {
    for n in [49, 300] {
        let text = format!(
            "{}g : (c : C{n}) → At (c{}).x0\ng c = ?\n",
            chain(n),
            ".before".repeat(n)
        );
        assert_eq!(goal(&check(&text), "g"), "At c.x0", "{n}");
    }
}

/// The lists at a hole go on behind the parent, the nearest record first, and name each field as the text writes it.
#[test]
fn the_lists_at_a_hole_follow_the_parent() {
    let c = check("g : P2 → ℕ\ng c = ?\n");
    let goal = &decl(&c, "g").goals[0];
    assert_eq!(
        crate::report::lines_beside_the_context(goal),
        [
            "c.last : At c.i",
            "c.before : P1",
            "c.known : At c.start",
            "c.i : ℕ",
            "c.start : ℕ"
        ]
    );
    let paths: Vec<String> = (goal.records[0].paths.iter().map(|p| p.join("."))).collect();
    assert_eq!(paths, ["last", "before", "known", "i", "start"]);
    let c = check(&format!("{}g : C300 → ℕ\ng c = ?\n", chain(300)));
    let record = &decl(&c, "g").goals[0].records[0];
    assert_eq!((record.fields.len(), record.left_out), (96, 206));
    assert_eq!((record.paths.len(), record.paths_are_whole), (302, true));
}

/// A tactic goes down a chain of parents past its bounds on records and depth, and into a parent above `Type 0`.
#[test]
fn a_tactic_follows_the_parent() {
    let far = chain(200).replace("x0 : ℕ\n\n", "x0 : ℕ\n  found : At (suc zero)\n\n");
    let large = "record L0 : Type 1 where\n  T : Type 0\n  t : T\n\nrecord L1 : Type 1 where\n  before : L0\n  open before use *\n  n : ℕ\n\n";
    let c = check(&format!(
        "{far}{large}g : C200 → At (suc zero)\ng c = search\nh : (c : L1) → c.T\nh c = search\n"
    ));
    admitted(&c, "g");
    admitted(&c, "h");
}

/// The facts come in the order that one flat record would give: near steps with many inner records do not use up the bound before the oldest steps are entered.
#[test]
fn a_tactic_takes_the_chain_as_one_record() {
    let inner = "record In : Type 0 where\n  y : ℕ\n\nrecord Step : Type 0 where\n  a : In\n  b : In\n  c : In\n\nrecord First : Type 0 where\n  found : At (suc zero)\n\n";
    let steps = (1..=60).fold(chain(60), |text, k| {
        text.replace(&format!("x{k} : ℕ"), &format!("x{k} : Step"))
    });
    let steps = steps.replace("x0 : ℕ\n\n", "x0 : ℕ\n  first : First\n\n");
    let c = check(&format!(
        "{inner}{steps}g : C60 → At (suc zero)\ng c = search\n"
    ));
    admitted(&c, "g");
}

/// Where many old steps use up the bound, a fact deep in the newest step is found all the same.
#[test]
fn a_tactic_comes_deep_into_the_newest_step() {
    let inner = "record In : Type 0 where\n  y : ℕ\n\nrecord Step : Type 0 where\n  a : In\n  b : In\n  c : In\n\n\
                 record Deep : Type 0 where\n  found : At (suc zero)\n\nrecord Last : Type 0 where\n  deep : Deep\n\n";
    let steps = (1..60).fold(chain(60), |text, k| {
        text.replace(&format!("x{k} : ℕ"), &format!("x{k} : Step"))
    });
    let steps = steps.replace("x60 : ℕ", "x60 : Last");
    let c = check(&format!(
        "{inner}{steps}g : C60 → At (suc zero)\ng c = search\n"
    ));
    admitted(&c, "g");
}

/// A record that opens an empty one and adds nothing is not counted, as an empty record is not; and many long chains at one call are cut by the walk's steps.
#[test]
fn the_walk_keeps_its_bounds_along_chains() {
    let many = |ty: &str, n| {
        (0..n)
            .map(|k| format!("  e{k} : {ty}\n"))
            .collect::<String>()
    };
    let first = "record First : Type 0 where\n  found : At (suc zero)\n\n";
    let empty =
        "record E0 : Type 0 where\n\nrecord E1 : Type 0 where\n  p : E0\n  open p use *\n\n";
    let c = check(&format!(
        "{first}{empty}record O : Type 0 where\n{}  first : First\n\ng : O → At (suc zero)\ng c = search\n",
        many("E1", 132)
    ));
    admitted(&c, "g");
    let c = check(&format!(
        "{}record O : Type 0 where\n{}\ng : O → At (suc zero)\ng c = search\n",
        chain(1000),
        many("C1000", 120)
    ));
    assert!(refused(&c, "g").contains("1000000"), "{}", refused(&c, "g"));
}

#[test]
fn the_formatter_keeps_the_line() {
    for text in [
        "pub record R {ℓ} (A : Type ℓ) : Type ℓ where\n  pub p : M.P (A × A)\n  pub open p use *\n  pub x : ℕ\n",
        "record R : Type 0 where\n  p : P\n  open p use *\n\nf : ℕ\n",
    ] {
        let formatted = crate::fmt::format(text, antt_terms::StackBudget::UNLIMITED);
        assert_eq!(formatted.expect("parses"), text);
    }
}

#[test]
fn where_the_line_may_stand() {
    let c = check(
        "record Private : Type 0 where
  p : P0
  pub open p use *
",
    );
    assert!(
        refused(&c, "Private").starts_with("this `open` is marked `pub`, and the field `p` is not")
    );
    for (body, words) in [
        ("open p use *", "directly under the field"),
        (
            "p : P0\n  q : P0\n  open p use *",
            "directly under the field",
        ),
        (
            "p : P0\n  open p use *\n  open p use *",
            "directly under the field",
        ),
        ("p : P0\n  open (p) use *", "a field name"),
        ("p : P0\n  open p", "`use *`"),
        ("open : P0", "«open»"),
    ] {
        let text = format!("record R : Type 0 where\n  {body}\n");
        let Err(refused) = crate::parse_file(&text, antt_terms::StackBudget::UNLIMITED) else {
            panic!("{text}")
        };
        let said = refused.render(&text);
        assert!(said.contains(words), "{said}");
    }
}

/// The advice on where a field is names nothing that antt put in, and is given behind a parent too.
#[test]
fn the_advice_on_a_missing_field_holds_beside_parents() {
    let c = check(
        "record W : Type 0 where
  w : ℕ
record C0 : Type 0 where
  b : W
record C1 : Type 0 where
  before : C0
  open before use *
  y : ℕ
record C2 : Type 0 where
  before : C1
f : C2 → ℕ
f c = c.before.b.y
g : C1 → ℕ
g c = c.w
",
    );
    assert_eq!(
        refused(&c, "f"),
        "record `W` has no field `y` — the fields that can be named here are `w`"
    );
    assert!(refused(&c, "g").ends_with("write `.before.b.w` in place of `.w`"));
}

/// Any field may be opened, and several.
#[test]
fn several_fields_are_opened() {
    let c = check(
        "record Fam (n : ℕ) : Type 0 where
  holds : At n
  pick : {m : ℕ} → At m → ℕ
record Two : Type 0 where
  n : ℕ
  p : P2
  open p use *
  q : Fam p.start
  open q use *
  again : At p.start
short : (c : Two) → At c.p.before.before.start
short c = c.holds
long : (c : Two) → At c.p.before.before.start
long c = c.q.holds
found : (c : Two) → At c.start
found c = search
shown : (c : Two) → At (c.q.pick c.p.last)
shown c = ?
record Numbered : Type 0 where
  0 : P0
  open 0 use *
numbered : Numbered → ℕ
numbered c = c.start
record Diamond : Type 0 where
  p : P1
  open p use *
  q : P0
  open q use *
record Renamed : Type 0 where
  p : P1
  open p use *
  q : P0
  open q use start as again
record Branches : Type 0 where
  p : P1
  open p use *
  q : Q1
  open q use *
".replace("record Branches", "record Z : Type 0 where\n  z : ℕ\nrecord Q1 : Type 0 where\n  before : Z\n  open before use *\nrecord Branches").as_str(),
    );
    assert_eq!(body(&c, "short"), body(&c, "long"));
    for name in ["Two", "found", "numbered", "Renamed"] {
        admitted(&c, name);
    }
    assert_eq!(goal(&c, "shown"), "At (c.pick c.last)");
    assert!(refused(&c, "Diamond").contains("lead to record `P0` twice"));
    assert!(refused(&c, "Diamond").contains("`open f use x as y`"));
    assert!(refused(&c, "Branches").contains("two fields named `before`"));
}

const MONOID: &str = "record Mag (A : Type 0) : Type 0 where
  infixl 7 ◌∙◌
  ◌∙◌ : A → A → A
  unit : A
record Pointed (A : Type 0) : Type 0 where
  mag : Mag A
  open mag use *
  point : A
";

/// Below `use *` a field behind the opened one is named bare, an operator with its fixity, unless something in scope has the name.
#[test]
fn what_a_star_brings_is_named_bare() {
    let c = check(&format!(
        "{MONOID}point : ℕ
point = zero
record Laws : Type 0 where
  p : Pointed ℕ
  open p use *
  assoc : (a b c : ℕ) → At (a ∙ b ∙ c) → At (unit ∙ a)
  outer : At point
long : (l : Laws) (a b c : ℕ) → At (l.◌∙◌ (l.◌∙◌ a b) c) → At (l.◌∙◌ l.unit a)
long l = l.assoc
not_the_field : (l : Laws) → At point
not_the_field l = l.outer
record Dotted : Type 0 where
  p : Pointed ℕ
  open p use *
  x : At mag.unit → At (mag).unit
dotted : (d : Dotted) → At d.p.mag.unit → At d.unit
dotted d = d.x
record Bound : Type 0 where
  p : Pointed ℕ
  open p use *
  x : (∙ : ℕ) → At ∙
record Ops : Type 0 where
  infix 2 if◌then◌ if◌then◌else◌
  if◌then◌ : ℕ → ℕ → ℕ
  if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ
record Shared : Type 0 where
  p : Ops
  open p use *
  x : At (if zero then zero else zero)
record Part : Type 0 where
  p : Ops
  open p use *
  then : ℕ
record Snake : Type 0 where
  max_len : ℕ
record Letters : Type 0 where
  p : Snake
  open p use *
  len : At max_len
record Fixity : Type 0 where
  p : Pointed ℕ
  open p use *
  infixl 3 ◌∙◌
  x : At (unit ∙ unit)
record Plain : Type 0 where
  ◌⊕◌ : ℕ → ℕ → ℕ
record NoFixity : Type 0 where
  p : Plain
  open p use *
  x : At (zero ⊕ zero)
record Nowhere : Type 0 where
  p : P0
  open p use *
  x : At strt
record Untold : Type 0 where
  p : ℕ
  open p use *
  x : At start → At start.i
record Second : Type 0 where
  p : P0
  open p use *
  x : At i
  q : Pointed ℕ
  open q use *
  y : At (start ∙ unit)
"
    ));
    for name in [
        "long",
        "not_the_field",
        "dotted",
        "Bound",
        "Shared",
        "Part",
        "Letters",
        "Second",
    ] {
        admitted(&c, name);
    }
    assert!(refused(&c, "Fixity").starts_with("this fixity names"));
    assert!(refused(&c, "NoFixity").contains("declare one where it is declared"));
    assert!(refused(&c, "Nowhere").starts_with("`strt` is not in scope"));
    assert!(
        refused(&c, "Untold").starts_with("a field can be opened if its type is a declared record")
    );
}

/// What `*` brings yields to the parts of an operator that is bound below the line, and not to what another `*` brings.
#[test]
fn a_star_yields_to_operators_bound_below() {
    let c = check(
        "record Near : Type 0 where
  infix 2 a◌b◌ ◌y
  y : ℕ
  a◌b◌ : ℕ → ℕ → ℕ
  ◌y : ℕ → ℕ → ℕ
record Own : Type 0 where
  infix 2 ◌y◌
  p : Near
  open p use *
  ◌y◌ : ℕ → ℕ → ℕ
  part : At (zero y zero)
  section : At ((◌y zero) zero)
  binder : (a◌b : ℕ → ℕ → ℕ) → At (a zero b zero)
section : (o : Own) → At (o.◌y◌ zero zero)
section o = o.section
binder : (o : Own) (f : ℕ → ℕ → ℕ) → At (f zero zero)
binder o = o.binder
record Listed : Type 0 where
  p : Near
  open p use *
  q : Own
  open q use ◌y◌
  part : At (zero y zero)
record Neg : Type 0 where
  infix 8 -◌
  -◌ : ℕ → ℕ
record Sub : Type 0 where
  infixl 6 ◌-◌
  ◌-◌ : ℕ → ℕ → ℕ
record Both : Type 0 where
  neg : Neg
  open neg use *
  sub : Sub
  open sub use *
  x : At (zero - - zero)
record Op : Type 0 where
  infix 2 ◌start◌
  ◌start◌ : ℕ → ℕ → ℕ
record Either : Type 0 where
  p : P0
  open p use *
  q : Op
  open q use *
  x : At (zero start zero)
",
    );
    for name in ["section", "binder", "Listed", "Both"] {
        admitted(&c, name);
    }
    assert!(refused(&c, "Either").starts_with("`start` is both a name and a part"));
}

/// Before a dot a module comes first, and in parentheses the name is the field.
#[test]
fn a_module_comes_before_what_a_star_brings() {
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data At (n : ℕ) : Type 0 where\n\npub record T : Type 0 where\n  pub x : ℕ\n\n\
               pub record U : Type 0 where\n  pub low : T\n\nabbrev pub x : ℕ\nx = zero\n";
    let app = "from lib.Low use At, U, zero\nuse lib.Low as low\n\nrecord R : Type 0 where\n  u : U\n  open u use *\n  both : At low.x → At (low).x\n\n\
               read : (r : R) → At zero → At r.u.low.x\nread r = r.both\n";
    let c = antt_terms::with_large_stack(move |stack| {
        let low = [("lib.Low".to_string(), low.to_string())];
        let mut low = crate::session::MemoryModules(low.into_iter().collect());
        crate::session::check_with(app, "lib.App", &mut low, CheckOptions::on(stack))
    });
    admitted(&c, "read");
}

/// A list lets its names through, and no other; below the line they hide what is called so outside.
#[test]
fn a_list_narrows_what_comes_through() {
    let c = check(&format!(
        "{MONOID}record Listed : Type 0 where
  p : Pointed ℕ
  open p use ◌∙◌, point
  q : Pointed ℕ
  open q use unit
  law : At (point ∙ unit ∙ point)
long : (l : Listed) → At (l.p.◌∙◌ (l.p.◌∙◌ l.p.point l.q.unit) l.p.point)
long l = l.law
short : (l : Listed) → At (l.◌∙◌ l.point l.unit)
short l = ?
unlisted : Listed → Mag ℕ
unlisted l = l.mag
shown : (l : Listed) → At l.p.mag.unit
shown l = ?
record Above : Type 0 where
  l : Listed
  open l use *
  mag : At unit
record Clash : Type 0 where
  l : Listed
  open l use *
  unit : ℕ
record Twice : Type 0 where
  p : Pointed ℕ
  open p use unit
  q : Pointed ℕ
  open q use unit
record Missing : Type 0 where
  p : Pointed ℕ
  open p use none
record Hides : Type 0 where
  p : P0
  open p use i
  x : At i
"
    ));
    for name in ["Listed", "long", "Above", "Hides"] {
        admitted(&c, name);
    }
    assert_eq!(goal(&c, "short"), "At (l.◌∙◌ l.point l.unit)");
    assert_eq!(goal(&c, "shown"), "At l.p.unit");
    assert!(refused(&c, "unlisted").starts_with("record `Listed` has no field `mag`"));
    assert!(refused(&c, "Clash").starts_with("the field `unit` is named like"));
    assert!(refused(&c, "Missing").starts_with("record `Pointed` has no field `none`"));
    assert!(!decl(&c, "Twice").errors.is_empty());
}

/// A list may give a field another name, and reach into a field of the opened one. The name holds below the line, after a value, and through a record above.
#[test]
fn a_list_renames_and_has_groups() {
    let c = check(&format!(
        "{MONOID}record Pair : Type 0 where
  left : Pointed ℕ
  open left use ◌∙◌ as ◌◃◌, point as unit
  right : record {{ inner : Pointed ℕ }} × ℕ
  law : At (unit ◃ unit ◃ unit)
record Deep : Type 0 where
  p : Pair
  open p use unit as one, right.{{0.{{inner.{{unit as other}}}}}}
  x : At other
record Above : Type 0 where
  d : Deep
  open d use *
  y : At one
short : (a : Above) → At a.one → At a.other
short a h = a.x
long : (a : Above) → At a.d.p.left.point → At a.d.p.right.0.inner.mag.unit
long = short
shown : (a : Above) → At a.one
shown a = ?
old_name : Pair → ℕ
old_name c = c.point
record Onto : Type 0 where
  p : Pointed ℕ
  open p use point as later
  later : ℕ
"
    ));
    for name in ["Pair", "Deep", "Above", "short", "long"] {
        admitted(&c, name);
    }
    assert_eq!(goal(&c, "shown"), "At a.p.left.point");
    assert!(refused(&c, "old_name").starts_with("record `Pair` has no field `point`"));
    assert!(refused(&c, "Onto").starts_with("the field `later` is named like"));
    assert!(refused(&c, "Onto").ends_with("where `as` can give it another name)"));
}

/// A listed name may have a fixity line of its own, which goes with the name to a record above and to a block.
#[test]
fn a_listed_name_takes_its_fixity_along() {
    let c = check(&format!(
        "{MONOID}record Ring : Type 0 where
  add : Mag ℕ
  open add use ◌∙◌ as ◌+◌, unit as naught
  mul : Mag ℕ
  open mul use ◌∙◌ as ◌*◌
  infixl 6 ◌+◌
  infixr 7 ◌*◌
  law : At (naught + naught * naught * naught)
record Above : Type 0 where
  ring : Ring
  open ring use *
  again : At (naught + naught * naught * naught)
same : (a : Above) → At (a.◌+◌ a.naught (a.◌*◌ a.naught (a.◌*◌ a.naught a.naught)))
same a = a.again
record Again : Type 0 where
  above : Above
  open above use ◌*◌, naught
  infixl 7 ◌*◌
record Top : Type 0 where
  again : Again
  open again use *
  left : At (naught * naught * naught)
nearest : (t : Top) → At (t.◌*◌ (t.◌*◌ t.naught t.naught) t.naught)
nearest t = t.left
mod _ (a : Above) where
  open a use ◌+◌, ◌*◌, naught, law
  in_a_block : At (naught + naught * naught * naught)
  in_a_block = law
in_a_clause : (a : Above) → ℕ
in_a_clause a = naught + naught * naught * naught
  where
    open a use ◌+◌, ◌*◌, naught
"
    ));
    for name in ["Above", "same", "nearest", "in_a_block", "in_a_clause"] {
        admitted(&c, name);
    }
}
