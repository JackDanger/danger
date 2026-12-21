// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `report::obligations_text`: what `antt check` prints for the obligations of one declaration (an
//! implicit argument, a level or a `_` that nothing determined), and what a program that hosts antt
//! prints for them too. First on obligations made by hand, then on what real texts leave. With them, the
//! note on a member of a `mutual` block that is withheld for what another member leaves open.

use std::cell::RefCell;

use crate::report::{
    ConstraintKind, ConstraintRef, Edit, Obligation, Origin, OriginKind, Shown, Stuck,
    obligations_text,
};
use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
use crate::span::{LineMap, Span};

/// An obligation `id` at `span`, with one edit or none (its words, its place, the type of what it
/// asks for) and an equation `id ≟ rhs` for each of `tried`.
fn obligation(
    id: &str,
    span: Span,
    (kind, from, describe): (OriginKind, Option<&str>, &str),
    ty: &str,
    edit: Option<(&str, Span, &str)>,
    tried: &[&str],
) -> Obligation {
    Obligation {
        id: id.into(),
        span,
        origin: Origin {
            kind,
            head: None,
            binder: None,
            from: from.map(str::to_string),
            site: span,
            describe: describe.into(),
        },
        ty: Shown::text(ty),
        constraints: (tried.iter())
            .map(|rhs| {
                ConstraintRef::new(
                    ConstraintKind::Value,
                    id.into(),
                    rhs.to_string(),
                    span,
                    Stuck::FlexFlex,
                )
            })
            .collect(),
        decided_by: (edit.iter())
            .map(|(edit, at, slot)| Edit {
                edit: edit.to_string(),
                at: *at,
                slot_type: Shown::text(*slot),
            })
            .collect(),
        note: None,
    }
}

/// A string for each obligation, in order. The place is asked for once for each, with its own span. The
/// declaration's name is written as a term writes it. Two parts of one argument: the edit is said with
/// the first, and the second points at it and keeps its own `tried:` line.
#[test]
fn a_block_for_each_with_its_own_place_and_an_edit_is_said_once() {
    let edit = Some(("f {R = ▢}", Span::new(10, 11), "Rel"));
    let part =
        |field: &str| format!("the `.{field}` component of the implicit argument {{R}} of `f`");
    let (holds, mono) = (part("holds-prop"), part("mono"));
    let open = [
        obligation(
            "?1",
            Span::new(10, 12),
            (OriginKind::Projected, Some("?0"), &holds),
            "IsProp R",
            edit,
            &["a"],
        ),
        obligation(
            "?2",
            Span::new(20, 22),
            (OriginKind::Projected, Some("?0"), &mono),
            "Mono R",
            edit,
            &["b"],
        ),
        obligation(
            "?3",
            Span::new(30, 31),
            (OriginKind::Placeholder, None, "`_`"),
            "ℕ → ℕ",
            Some(("▢", Span::new(30, 31), "ℕ")),
            &[],
        ),
    ];
    let asked: RefCell<Vec<Span>> = RefCell::new(Vec::new());
    let blocks = obligations_text("--g", &open, |span| {
        asked.borrow_mut().push(span);
        format!("F@{}", span.start)
    });
    assert_eq!(
        blocks,
        [
            "F@10: unsolved ?1 in `«--g»`: the `.holds-prop` component of the implicit argument {R} of `f` was not determined\n  \
             to decide it, write: f {R = ▢} with ▢ : Rel\n  \
             ⊢ ?1 : IsProp R\n  \
             tried: `?1` ≟ `a`: both sides are undetermined\n",
            "F@20: unsolved ?2 in `«--g»`: the `.mono` component of the implicit argument {R} of `f` was not determined\n  \
             decided by the same edit as ?1, above\n  \
             tried: `?2` ≟ `b`: both sides are undetermined\n",
            "F@30: unsolved ?3 in `«--g»`: `_` was not determined\n  \
             to decide it, write: a term of type `ℕ` in place of `_`\n  \
             ⊢ ?3 : ℕ → ℕ  (as a function of the variables in scope there)\n",
        ]
    );
    assert_eq!(
        asked.into_inner(),
        [Span::new(10, 12), Span::new(20, 22), Span::new(30, 31)]
    );
    assert!(obligations_text("--g", &[], |_| unreachable!("no obligation, no place")).is_empty());
}

/// A `_` in a clause that covers two cases is one edit, at two types.
#[test]
fn the_same_edit_at_another_type_says_so() {
    let at = Span::new(30, 31);
    let blank = |id, ty| {
        let origin = (OriginKind::Placeholder, None, "`_`");
        obligation(id, at, origin, ty, Some(("▢", at, ty)), &[])
    };
    let open = [blank("?0", "F b"), blank("?1", "F c"), blank("?2", "F ?3")];
    let told = obligations_text("h", &open, |_| "F".to_string());
    assert!(told[2].ends_with("as ?0, above\n"), "{told:?}");
    assert_eq!(
        told[1],
        "F: unsolved ?1 in `h`: `_` was not determined\n  \
         decided by the same edit as ?0, above; what is written must also have the type `F c`\n"
    );
}

/// Of four or more later parts at one place, all but two share a string, with their `tried:` lines.
#[test]
fn many_parts_of_one_argument_share_a_line() {
    let s = Span::new(0, 1);
    let part = |k: usize| {
        let describe = format!("the `.f{k}` component of `_`");
        let origin = (OriginKind::Projected, Some("?0"), describe.as_str());
        // (from the 30th on at another place; the 7th has a `tried:` line)
        let (at, tried) = (Span::new(k / 30, 40), &["a"][..usize::from(k == 7)]);
        obligation(
            &format!("?{k}"),
            at,
            origin,
            "ℕ",
            Some(("▢", s, "R")),
            tried,
        )
    };
    let blocks = |n: usize| {
        let open = Vec::from_iter((1..=n).map(part));
        obligations_text("g", &open, |at| format!("F@{}", at.start))
    };
    let shared = |which: &str| {
        format!("F@0: unsolved {which} in all: decided by the same edit as ?1, above\n")
    };
    assert_eq!(blocks(4).len(), 4);
    assert_eq!(blocks(5)[3..], [shared("?4, ?5 in `g`, 2")]);
    let tried = "  tried: `?7` ≟ `a`: both sides are undetermined\n";
    assert_eq!(blocks(31)[3], shared("?4, …, ?29 in `g`, 26") + tried);
    assert_eq!(blocks(31).len(), 6);
}

/// The same words at ANOTHER place are another edit, and so are the same words under another note.
#[test]
fn the_same_words_elsewhere_or_under_another_note_are_another_edit() {
    let level = |id: &str, at: usize, note: &str| {
        let mut o = obligation(
            id,
            Span::new(at, at + 1),
            (OriginKind::Level, None, "the level argument {ℓ} of `f`"),
            "Level",
            Some(("f { ▢ }", Span::new(at, at + 1), "Level")),
            &[],
        );
        o.note = Some(note.into());
        o
    };
    let open = [
        level("?ℓ0", 5, "n"),
        level("?ℓ1", 9, "n"),
        level("?ℓ2", 5, "m"),
        level("?ℓ3", 5, "n"),
    ];
    let second_lines: Vec<String> = obligations_text("g", &open, |_| "F".into())
        .iter()
        .map(|b| b.lines().nth(1).expect("a second line").to_string())
        .collect();
    assert_eq!(
        second_lines,
        [
            "  to decide it, write: f { ▢ } with ▢ : Level",
            "  to decide it, write: f { ▢ } with ▢ : Level",
            "  to decide it, write: f { ▢ } with ▢ : Level",
            "  decided by the same edit as ?ℓ0, above",
        ]
    );
}

/// Where what another obligation's edit asks for has this one for its type, or for the level of its
/// universe, a line says that the other edit may decide both, above or below. Not where this one
/// stands deeper in that type, and `Type ?ℓ10` is not the universe at `?ℓ1`.
#[test]
fn an_edit_that_asks_for_something_of_this_type_is_pointed_at() {
    let s = Span::new(0, 1);
    let implicit = |id: &str, binder: &str, slot: &str| {
        let describe = format!("the implicit argument {{{binder}}} of `f`");
        let edit = format!("f {{{binder} = ▢}}");
        obligation(
            id,
            s,
            (OriginKind::Implicit, None, &describe),
            slot,
            Some((&edit, s, slot)),
            &[],
        )
    };
    let level = |id: &str| {
        obligation(
            id,
            s,
            (OriginKind::Level, None, "the level argument {ℓ} of `f`"),
            "Level",
            // (each its own edit, so that none is a repeat)
            Some((&format!("f {{ ▢ }} {id}"), s, "Level")),
            &[],
        )
    };
    let open = [
        implicit("?2", "A", "Type ?ℓ10"),
        implicit("?3", "a", "?2"),
        implicit("?5", "k", "ℕ"),
        implicit("?6", "H", "F (dbl ?5)"),
        level("?ℓ1"),
        level("?ℓ10"),
    ];
    let blocks = obligations_text("g", &open, |_| "F".into());
    let hints: Vec<Option<&str>> = (blocks.iter())
        .map(|b| b.lines().find(|l| l.starts_with("  try ")))
        .collect();
    assert_eq!(
        hints,
        [
            Some(
                "  try the edit for ?3, below, first: what it asks for has the type `?2`, so what is written there may decide this too"
            ),
            None,
            None,
            None,
            None,
            Some(
                "  try the edit for ?2, above, first: what it asks for has the type `Type ?ℓ10`, so what is written there may decide this too"
            ),
        ]
    );
    // (it stands before the obligation's own edit)
    let lines: Vec<&str> = blocks[5].lines().collect();
    assert!(
        lines[1].starts_with("  try the edit for ?2, above, first: "),
        "{}",
        blocks[5]
    );
    assert_eq!(
        lines[2], "  to decide it, write: f { ▢ } ?ℓ10 with ▢ : Level",
        "{}",
        blocks[5]
    );
}

/// A description that ends in a clause set off by a comma closes it with one before the verb.
#[test]
fn the_clause_of_a_term_that_waits_is_closed_by_a_comma() {
    let first_line = |describe: &str| {
        let o = obligation(
            "?4",
            Span::new(0, 1),
            (OriginKind::Placeholder, None, describe),
            "ℕ",
            None,
            &[],
        );
        let blocks = obligations_text("t", &[o], |_| "F".into());
        blocks[0].lines().next().expect("a line").to_string()
    };
    assert_eq!(
        crate::report::NOT_CONFIRMED,
        ", whose type antt has not confirmed"
    );
    assert_eq!(
        first_line("the term `x`, whose type antt has not confirmed"),
        "F: unsolved ?4 in `t`: the term `x`, whose type antt has not confirmed, was not determined"
    );
    assert_eq!(
        first_line("a term whose type antt has not confirmed"),
        "F: unsolved ?4 in `t`: a term whose type antt has not confirmed was not determined"
    );
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixr 5 ◌∷◌
data List {ℓ} (A : Type ℓ) : Type ℓ where
  [] : List A
  ◌∷◌ : A → List A → List A

length {ℓ} : {A : Type ℓ} → List A → ℕ
length [] = zero
length (a ∷ l) = suc (length l)

";

fn check(text: &str, allow_holes: bool) -> (String, Checked) {
    let src = format!("{PRE}{text}");
    let checked = {
        let src = src.clone();
        antt_terms::with_large_stack(move |stack| {
            check_file_with(
                &src,
                CheckOptions {
                    allow_holes,
                    ..CheckOptions::on(stack)
                },
            )
        })
    };
    (src, checked)
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter())
        .find(|d| d.name == name)
        .unwrap_or_else(|| panic!("no declaration `{name}`"))
}

/// The blocks of `name`, joined, with places as `antt check` writes them for a file `F`.
fn printed(src: &str, c: &Checked, name: &str) -> String {
    let lines = LineMap::new(src);
    let d = decl(c, name);
    obligations_text(&d.name, &d.obligations, |span| {
        let (l, c) = lines.line_col(src, span.start);
        format!("F:{l}:{c}")
    })
    .concat()
}

/// `length []` leaves the type and its universe's level open. Writing the type decides both, and the
/// level's block says that it may.
#[test]
fn an_omitted_type_and_its_level() {
    let (src, c) = check(
        "spare : ℕ\nspare = length []\n\nnone : ℕ\nnone = length {A = ℕ} []\n",
        false,
    );
    assert_eq!(decl(&c, "spare").status, Status::Unsolved);
    assert_eq!(
        printed(&src, &c, "spare")
            .replace("?ℓ1", "?ℓ")
            .replace("?ℓ2", "?ℓ"),
        "F:15:9: unsolved ?0 in `spare`: the implicit argument {A} of `length` was not determined\n  \
         to decide it, write: length {A = ▢} with ▢ : Type ?ℓ\n  \
         ⊢ ?0 : Type ?ℓ\n\
         F:15:9: unsolved ?ℓ in `spare`: the level argument {ℓ} of `length` was not determined\n  \
         try the edit for ?0, above, first: what it asks for has the type `Type ?ℓ`, so what is written there may decide this too\n  \
         to decide it, write: length { ▢ } with ▢ : Level\n  \
         note: level arguments are written all or none, in braces after `length`, in the order of its level parameters; `ℓ` is the one undetermined here\n  \
         ⊢ ?ℓ : Level\n"
    );
    assert_eq!(decl(&c, "none").status, Status::Admitted);
}

/// The edit that antt offers for a level is read back whatever level is written into its slot, one named `-ℓ` or `!ℓ` too. The slot stands right
/// after the brace, and `{-` opens a comment and `{!` a probe, so a space keeps the two apart. The edit is taken as it is
/// offered, filled in, and put into the text at the place that it names. Then the level is decided and nothing is refused. The control: without
/// the spaces the same text is not read so.
#[test]
fn the_edit_for_a_level_is_read_back_whatever_is_written_into_it() {
    let whole = |src: String| {
        antt_terms::with_large_stack(move |stack| check_file_with(&src, CheckOptions::on(stack)))
    };
    // (the level is decided, and nothing is wrong but that `{A}` is still open)
    let decided = |c: &Checked| {
        (c.decls.iter()).any(|d| {
            let open = |kind: OriginKind| d.obligations.iter().any(|o| o.origin.kind == kind);
            d.name == "spare"
                && d.errors.is_empty()
                && !open(OriginKind::Level)
                && open(OriginKind::Implicit)
        })
    };
    for level in ["ℓ", "-ℓ", "!ℓ", "-", "!"] {
        let (src, c) = check(
            &format!("spare {{ {level} }} : Type {level} → ℕ\nspare X = length []\n"),
            false,
        );
        assert!(!decided(&c), "{level}");
        let edits = decl(&c, "spare").obligations.iter();
        let edit = (edits.filter(|o| o.origin.kind == OriginKind::Level))
            .find_map(|o| o.decided_by.first())
            .unwrap_or_else(|| panic!("{level}: no edit for the level"));
        assert_eq!(edit.edit, "length { ▢ }");
        let put = |words: &str| {
            let (before, after) = (&src[..edit.at.start as usize], &src[edit.at.end as usize..]);
            format!("{before}{words}{after}")
        };
        let filled = edit.edit.replace('▢', level);
        assert!(decided(&whole(put(&filled))), "{level}: {filled}");
        let tight = filled.replace("{ ", "{").replace(" }", "}");
        assert_eq!(
            decided(&whole(put(&tight))),
            level == "ℓ",
            "{level}: {tight}"
        );
    }
}

/// `rfl`'s `{a}` has `{A}` for its type: writing `{a = zero}` decides both, and `{A}`'s block says that it
/// may. Writing `{A = ℕ}` leaves `{a}` open.
#[test]
fn an_omitted_term_and_its_type() {
    let (src, c) = check(
        "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         abbrev rfl : {A : Type 0} {a : A} → Path A a a\nrfl = λ {a} i. a\n\n\
         abbrev const : {A B : Type 0} → A → B → A\nconst a b = a\n\n\
         abbrev l : ℕ\nl = const zero rfl\n\n\
         abbrev l2 : ℕ\nl2 = const zero (rfl {a = zero})\n\n\
         abbrev l3 : ℕ\nl3 = const zero (rfl {A = ℕ})\n",
        false,
    );
    let text = printed(&src, &c, "l");
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(
        lines[..3],
        [
            "F:24:16: unsolved ?0 in `l`: the implicit argument {A} of `rfl` was not determined",
            "  try the edit for ?1, below, first: what it asks for has the type `?0`, so what is written there may decide this too",
            "  to decide it, write: (rfl {A = ▢}) with ▢ : Type 0",
        ],
        "{text}"
    );
    assert_eq!(text.matches("  try the edit for ").count(), 1, "{text}");
    assert!(
        text.contains("\n  to decide it, write: (rfl {a = ▢}) with ▢ : ?0\n"),
        "{text}"
    );
    assert_eq!(decl(&c, "l2").status, Status::Admitted);
    assert_eq!(decl(&c, "l3").status, Status::Unsolved);
}

/// Under binders the metavariable's own type is a function type, and what is to be written is not a
/// function: the line says why the two differ.
#[test]
fn a_blank_under_binders() {
    let (src, c) = check(
        "abbrev app : (ℕ → ℕ) → ℕ → ℕ\napp f n = f n\n\n\
         t : (a : ℕ) → ℕ\nt a = let p : Id {0} ℕ (app (λ x. _) (suc a)) a = refl in zero\n",
        false,
    );
    assert_eq!(
        printed(&src, &c, "t"),
        "F:18:35: unsolved ?0 in `t`: `_` was not determined\n  \
         to decide it, write: a term of type `ℕ` in place of `_`\n  \
         ⊢ ?0 : ℕ → ℕ → ℕ  (as a function of the variables in scope there)\n  \
         tried: `?0 a (suc a)` ≟ `a`: the metavariable is applied to something other than distinct variables\n"
    );
}

/// What fixes a blank on a face alone is told so.
#[test]
fn a_blank_that_is_fixed_on_a_face() {
    let (src, c) = check(
        "t : (j : 𝕀) → (ℕ → Type 0) → ℕ\nt j P = let x : P (hcom 0 1 _ [ j = 1 ↦ k. _ ]) = ?h in zero\n",
        false,
    );
    let text = printed(&src, &c, "t");
    assert!(text.contains(": it holds only on a face (a "), "{text}");
}

/// An edit whose type shows a metavariable applied keeps the line that explains it.
#[test]
fn a_blank_whose_type_is_a_blank() {
    let text = "t : ℕ → ℕ\nt x = let y : Type 0 = _ in let z : y = _ in x\n";
    let (src, c) = check(text, false);
    let said = printed(&src, &c, "t");
    assert!(said.contains("⊢ ?0 : ℕ → Type 0  (as a"), "{said}");
}

/// What is unfolded at the blank is no binder of its type: no text writes `[ Υ two ] →`.
#[test]
fn a_blanks_type_leaves_out_what_is_unfolded() {
    let (src, c) = check(
        "two : ℕ\ntwo = suc (suc zero)\n\nmod _ (k : ℕ) where\n  V : ℕ → Type 0\n  V n = Id {0} ℕ k n\n\n  \
         line : (a : ℕ) → V a → ℕ\n  unfolding two\n  line a v = let y : V a = _ in a\n\n\
         form : ℕ → ℕ\nunfolding V\nform a = (λ (f : ℕ → ℕ). a) (λ b. let y : ℕ = _ in b)\n",
        false,
    );
    for (name, ty) in [
        ("line", "(k : ℕ) → (a : ℕ) → V a → V a"),
        ("form", "ℕ → ℕ → ℕ"),
    ] {
        assert_eq!(decl(&c, name).obligations[0].ty.glued, ty);
    }
    // (nothing was tried, so the text leaves that type out)
    let said = printed(&src, &c, "line");
    assert!(
        said.ends_with("a term of type `V a` in place of `_`\n"),
        "{said}"
    );
}

/// In a `mutual` block of data declarations the first member carries all that is said of the block. The
/// others share its status, and a note at the name of each points at it.
#[test]
fn a_sort_withheld_or_refused_with_its_block_is_told_where_to_look() {
    let (_, c) = check(
        "mutual\n  data A : Type 0 where\n    a0 : A\n    a1 : List _ → A\n  data B : Type 0 where\n    b0 : A → B\n\n\
         mutual\n  data C : Type 0 where\n    c0 : C\n    c1 : ? → C\n  data E : Type 0 where\n    e0 : C → E\n\n\
         mutual\n  data H : Type 0 where\n    h0 : zero → H\n  data I : Type 0 where\n    i0 : H → I\n",
        false,
    );
    let told = |name: &str| {
        let d = decl(&c, name);
        assert!(
            d.goals.is_empty() && d.obligations.is_empty() && d.errors.is_empty(),
            "{name}"
        );
        let notes: Vec<(Span, &str)> = d.notes.iter().map(|(at, n)| (*at, n.as_str())).collect();
        (d.status, notes)
    };
    let at = |name: &str| decl(&c, name).span;
    assert_eq!(decl(&c, "A").status, Status::Unsolved);
    assert_eq!(
        told("B"),
        (
            Status::Unsolved,
            vec![(at("B"), "not admitted, with its `mutual` block: see `A`")]
        )
    );
    assert_eq!(decl(&c, "C").status, Status::HasHoles);
    assert_eq!(
        told("E"),
        (
            Status::HasHoles,
            vec![(at("E"), "not admitted, with its `mutual` block: see `C`")]
        )
    );
    assert_eq!(decl(&c, "H").status, Status::Rejected);
    assert_eq!(
        told("I"),
        (
            Status::Rejected,
            vec![(at("I"), "refused with its `mutual` block: see `H`")]
        )
    );
}

const SORTS: &str = "\
mutual
  data T : Type 0 where
    leaf : T
    node : F → T
  data F : Type 0 where
    nil : F
    cons : T → G → F
  data G : Type 0 where
    stop : G
    more : F → G

";

/// A `mutual` block of three functions, `xT`, `xF` and `xG`, with the given bodies for `leaf` and `nil`.
fn block(x: &str, leaf: &str, nil: &str) -> String {
    format!(
        "mutual\n  {x}T : T → ℕ\n  {x}T leaf = {leaf}\n  {x}T (node f) = {x}F f\n  \
         {x}F : F → ℕ\n  {x}F nil = {nil}\n  {x}F (cons t g) = {x}G g\n  \
         {x}G : G → ℕ\n  {x}G stop = zero\n  {x}G (more f) = {x}F f\n\n"
    )
}

/// A goal or a note is listed with the member in whose text it stands, whatever becomes of the block.
#[test]
fn a_goal_or_a_note_is_its_own_members() {
    let noted = "let n : ℕ = zero in let m : ℕ = assumption in m";
    let text = format!(
        "{SORTS}{}{}{}{}",
        block("r", "?", "leaf"),
        block("n", noted, "leaf"),
        block("h", "?", noted),
        block("a", "zero", noted)
    );
    let (_, c) = check(&text, true);
    let with = |has: &dyn Fn(&DeclReport) -> bool| -> Vec<&str> {
        (c.decls.iter().filter(|d| has(d)).map(|d| &*d.name)).collect()
    };
    assert_eq!(with(&|d| !d.errors.is_empty()), ["rF", "nF"]);
    assert_eq!(with(&|d| !d.goals.is_empty()), ["rT", "hT"]);
    let inside = |d: &DeclReport| d.notes.iter().any(|(at, _)| *at != d.span);
    assert_eq!(with(&inside), ["nT", "hF", "aF"]);
    // (what a tactic says inside a probe)
    let probe = "let p : Path ℕ zero zero = {! search idle !} in zero";
    let idle = "idle : Path ℕ zero zero\nidle = λ i. zero\n\n";
    let (_, c) = check(&format!("{SORTS}{idle}{}", block("p", "zero", probe)), true);
    assert!(inside(decl(&c, "pF")), "{:?}", decl(&c, "pF").notes);
}

/// A member of a `mutual` block with nothing open of its own shares the block's status, and a note at
/// its name says which member holds what is open: a hole, something undetermined, or both.
#[test]
fn a_member_withheld_with_its_block_is_told_where_to_look() {
    let text = format!(
        "{SORTS}{}{}{}",
        block("u", "length []", "zero"),
        block("h", "?", "zero"),
        block("b", "?", "length []")
    );
    for allow_holes in [false, true] {
        let (_, c) = check(&text, allow_holes);
        let told = |name: &str| {
            let d = decl(&c, name);
            assert!(
                d.goals.is_empty() && d.obligations.is_empty() && d.errors.is_empty(),
                "{name}"
            );
            let notes: Vec<&str> = (d.notes.iter())
                .map(|(at, n)| {
                    assert_eq!(*at, d.span, "{name}");
                    n.as_str()
                })
                .collect();
            (d.status, notes)
        };
        for name in ["uF", "uG"] {
            assert_eq!(
                told(name),
                (
                    Status::Unsolved,
                    vec![
                        "not admitted, with its `mutual` block: what was not determined is in `uT`"
                    ]
                )
            );
        }
        let by_signature = if allow_holes {
            "admitted by its signature with its `mutual` block: the hole is in `hT`"
        } else {
            "not admitted, with its `mutual` block: the hole is in `hT`"
        };
        for name in ["hF", "hG"] {
            assert_eq!(told(name), (Status::HasHoles, vec![by_signature]));
        }
        assert_eq!(
            told("bG"),
            (
                Status::HasHoles,
                vec![
                    "not admitted, with its `mutual` block: the hole is in `bT`, and what was not determined is in `bF`"
                ]
            )
        );
    }
}

/// An edit of a name that is an argument stands in brackets, or its braces would go to the function before it.
#[test]
fn an_edit_of_an_argument_stands_in_brackets() {
    let pre = "data N : Type 0 where\n  z : N\n\nk : {A : Type 0} → (A → A) → N\nk f = z\n\nap : {B : Type 0} → (B → N) → N\nap f = z\n\n";
    for (body, edit) in [("ap k", "(k {A = ▢})"), ("ap (k)", "k {A = ▢}")] {
        let text = format!("{pre}t : N\nt = {body}\n");
        let c = antt_terms::with_large_stack(move |stack| {
            check_file_with(&text, CheckOptions::on(stack))
        });
        let open = c.decls.iter().flat_map(|d| &d.obligations);
        let edits = Vec::from_iter(open.flat_map(|o| &o.decided_by).map(|it| &*it.edit));
        assert!(edits.contains(&edit), "{body}: {edits:?}");
    }
}
