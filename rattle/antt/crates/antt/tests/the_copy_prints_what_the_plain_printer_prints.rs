// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A term is shown in two steps: `antt_text::copy::Copier` copies it out of the arena, and
//! `antt_text::show::layout` spells the copy. Here both print the type and the body of
//! every definition that the core fixtures hold, and the text is held to the plain printer's, whole
//! and cut at several caps. `layout_noting_names` is held to the same text, and each place that it gives to
//! the name that stands there. `Copier::term_under_with_referents` is held to the same copy, and each referent
//! to the name that its node has.
//!
//! One difference is meant: the copy holds a closed term of a type shaped like the natural numbers as a
//! numeral, and the plain printer writes its constructors out. So the copy is held to that printer's text
//! with its numerals written out again, and the numerals have tests of their own at the end.

use antt_elab::session::kernel::core_session;
use antt_terms::syntax::TmId;
use antt_text::copy::{Copier, NOTHING_WRITTEN, Referent};
use antt_text::names::{text_label, text_name};
use antt_text::print::{Names, Printer};
use antt_text::show::{self, NameWriter, layout, layout_noting_names};
use antt_text::{Item, Session};
use std::path::{Path, PathBuf};

/// Every form of `antt_text::show::Node`, read from its source so that a new one is not left out.
fn forms_of_a_node() -> Vec<&'static str> {
    let source = include_str!("../../antt-text/src/show.rs");
    let (_, after) = source.split_once("pub enum Node {\n").expect("the enum");
    let (body, _) = after.split_once("\n}\n").expect("its end");
    (body.lines())
        .filter_map(|l| l.strip_prefix("    "))
        .filter(|l| l.starts_with(|c: char| c.is_ascii_uppercase()))
        .map(|l| l.split(['(', ',']).next().expect("a name"))
        .collect()
}

/// Those that only a term built by hand has.
const BY_HAND: [&str; 4] = ["ExtBody", "ExtLayer", "Meta", "Unbound"];

fn core_texts(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = (std::fs::read_dir(dir).expect("a directory"))
        .map(|e| e.expect("an entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            core_texts(&path, out);
        } else if path.to_string_lossy().ends_with(".core.antt") {
            out.push(path);
        }
    }
}

/// In how many copies [`differs`] has seen a call read.
static CALLS_READ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// The first difference between the two prints of `t`, if any: under each cap, with names as they are and
/// as core text writes them.
fn differs(
    s: &Session,
    levels: &[std::sync::Arc<str>],
    t: TmId,
    forms: &mut std::collections::BTreeSet<String>,
) -> Option<String> {
    let g = s.globals();
    let writers: [Option<(NameWriter, NameWriter)>; 2] = [None, Some((text_name, text_label))];
    for (cap, write) in [
        None,
        Some(0),
        Some(1),
        Some(5),
        Some(17),
        Some(80),
        Some(400),
    ]
    .into_iter()
    .flat_map(|cap| writers.map(|w| (cap, w)))
    {
        let mut printer =
            Printer::of(g, antt_terms::StackBudget::UNLIMITED).with_level_names(levels.to_vec());
        let mut copier =
            Copier::of(g, antt_terms::StackBudget::UNLIMITED).with_level_names(levels.to_vec());
        if let Some((names, labels)) = write {
            printer = printer.writing_names(names).writing_labels(labels);
            copier = copier.writing_names(names);
        }
        if let Some(bytes) = cap {
            printer = printer.with_output_cap(bytes);
            copier = copier.with_output_cap(bytes);
        }
        let mut taken = Names::default();
        for n in levels {
            taken.push(n.clone());
        }
        printer.collect_fixed_names(t, &mut taken);
        let floor = taken.len();
        let kernels = printer.term_under(&mut taken, floor, t);
        let copy = copier.term_under(&mut taken, floor, &[], NOTHING_WRITTEN, t);
        forms.extend(copy.nodes().map(|n| {
            let shown = format!("{n:?}");
            shown
                .split(['(', ' '])
                .next()
                .unwrap_or_default()
                .to_string()
        }));
        let written_out = copy.with_numerals_written_out();
        let ours = layout(&written_out, write.map(|w| w.0), write.map(|w| w.1));
        if ours != kernels {
            return Some(format!(
                "cap {cap:?}, written {}:\n  kernel: {kernels}\n  copy:   {ours}",
                write.is_some()
            ));
        }
        for (copy, text) in [
            (&written_out, ours),
            (&copy, layout(&copy, write.map(|w| w.0), write.map(|w| w.1))),
        ] {
            if let Some(how) = names_misplaced(copy, write, cap.is_none(), &text) {
                return Some(format!("cap {cap:?}, written {}: {how}", write.is_some()));
            }
        }
        // A copier that shows calls keeps the plain copy beside what it shows (`Copier::showing_calls`, `show::Term::plain`). Here one reads
        // EVERY application of an eliminator as a call, of whatever definition comes first: what it shows is nonsense, and the copy beside
        // it must be, node for node, the copy of the copier that is asked nothing.
        let mut asked = Copier::of(g, antt_terms::StackBudget::UNLIMITED)
            .with_level_names(levels.to_vec())
            .showing_calls(Box::new(|t, _| {
                let (ts, mut head, mut args) = (g.terms(), t, Vec::new());
                while let antt_terms::syntax::Tm::App(f, u) = ts.get(head) {
                    args.push(Some(antt_text::copy::ShownArg::new(u, 0, Vec::new())));
                    head = f;
                }
                args.reverse();
                let first = antt_terms::syntax::DefId(0);
                Some(antt_text::copy::ShownCall::new(first, Vec::new(), args, 0))
            }));
        if let Some((names, _)) = write {
            asked = asked.writing_names(names);
        }
        if let Some(bytes) = cap {
            asked = asked.with_output_cap(bytes);
        }
        let shown = asked.term_under(&mut taken, floor, &[], NOTHING_WRITTEN, t);
        if *shown.plain() != copy {
            return Some(format!(
                "cap {cap:?}: the plain copy beside a term that shows calls is not the copy that shows none"
            ));
        }
        if shown.shows_a_call_that_was_read() {
            CALLS_READ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if shown == copy {
                return Some(format!(
                    "cap {cap:?}: a call was read, and nothing is shown of it"
                ));
            }
        }
        let (again, referents) =
            copier.term_under_with_referents(&mut taken, floor, &[], NOTHING_WRITTEN, t);
        if again != copy {
            return Some(format!(
                "cap {cap:?}: another copy when referents are asked for"
            ));
        }
        let named = copy.nodes().filter(|n| name_of(n).is_some()).count();
        if referents.len() != named {
            return Some(format!(
                "cap {cap:?}: {} referents, {named} names",
                referents.len()
            ));
        }
        for (id, referent) in referents {
            let its_name = match referent {
                // (these terms are closed, so each variable is one that the term binds: all that is held of it is
                // that its position is past the caller's names)
                Referent::Variable(position) => (position >= floor)
                    .then(|| name_of(copy.node(id)))
                    .flatten(),
                Referent::Def(d) => g.def(d).map(|d| &*d.name),
                Referent::Sort(s) => (g.data(s.data)).map(|d| &*d.sorts[s.sort as usize].name),
                Referent::Record(r) => g.record(r).map(|r| &*r.name),
                Referent::Con(c) => g.data(c.data).map(|d| &*d.cons[c.con as usize].name),
                // (no node refers to one)
                Referent::Field(..) | Referent::ConOfParameters(_) => None,
            };
            if its_name.is_none() || its_name != name_of(copy.node(id)) {
                return Some(format!("cap {cap:?}: {referent:?} at {:?}", copy.node(id)));
            }
        }
    }
    None
}

/// The name by which a node refers to something (a constructor's own, however it is written); `None` for a node that
/// refers to nothing, and for an item that the tables do not hold.
fn name_of(node: &show::Node) -> Option<&str> {
    use show::{Item, Node};
    Some(match node {
        Node::Var(_, r) | Node::DataTy(r, _) | Node::RecordTy(r, _) => &r.name,
        Node::Elim(sort, _) => &sort.name,
        Node::Def(item, _) | Node::PathCon(item, _) | Node::Con(item, _) => match item {
            Item::Known(r) => &r.name,
            Item::BySort(_, c) => c,
            Item::Lost(_) => return None,
        },
        _ => return None,
    })
}

/// How a node that refers to something by name spells that name; `None` for any other node.
fn spelled(node: &show::Node, write: Option<NameWriter>) -> Option<String> {
    use show::{Item, Node};
    let name = |n: &str| write.unwrap_or(antt_text::print::as_it_is)(n).into_owned();
    let reference = |r: &show::Ref| match r.past {
        0 => name(&r.name),
        k => format!("{}@{k}", name(&r.name)),
    };
    Some(match node {
        Node::Var(_, r) | Node::DataTy(r, _) | Node::RecordTy(r, _) => reference(r),
        Node::Elim(sort, _) => name(&sort.name),
        Node::Def(item, _) | Node::PathCon(item, _) | Node::Con(item, _) => match item {
            Item::Known(r) => reference(r),
            Item::BySort(sort, c) => format!("{}.{}", reference(sort), name(c)),
            Item::Lost(text) => text.to_string(),
        },
        _ => return None,
    })
}

/// What is wrong with `layout_noting_names` on `copy`, if anything. Its text is `text`; its places come in the
/// text's order without overlap, and at each stands its node's name; and where the text is `whole`, every
/// node that has such a name has a place.
fn names_misplaced(
    copy: &show::Term,
    write: Option<(NameWriter, NameWriter)>,
    whole: bool,
    text: &str,
) -> Option<String> {
    let (noting, noted) = layout_noting_names(
        antt_text::show::Syntax::Core,
        copy,
        write.map(|w| w.0),
        write.map(|w| w.1),
    );
    if noting != text {
        return Some(format!("another text when names are noted: {noting}"));
    }
    let mut end = 0;
    for (id, at) in &noted {
        let expected = spelled(copy.node(*id), write.map(|w| w.0));
        if at.start < end || text.get(at.clone()) != expected.as_deref() {
            return Some(format!("at {at:?} of {text}: expected {expected:?}"));
        }
        end = at.end;
    }
    let named = copy.nodes().filter(|n| spelled(n, None).is_some()).count();
    (whole && noted.len() != named).then(|| format!("{} of {named} names in {text}", noted.len()))
}

#[test]
fn every_definition_of_the_core_fixtures_prints_alike() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");
    let mut texts = Vec::new();
    for dir in ["accept", "reject", "native"] {
        core_texts(&root.join(dir), &mut texts);
    }
    assert!(texts.len() > 1_000, "{} core texts", texts.len());
    let (mut terms, mut wrong) = (0, Vec::new());
    let mut forms = std::collections::BTreeSet::new();
    for path in &texts {
        let src = std::fs::read_to_string(path).expect("a text");
        let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
        // (a rejected text's items before the one refused are in the session)
        let _ = s.load(&src);
        for item in s.items() {
            let Item::Def(d) = *item else { continue };
            let def = s.globals().def(d).expect("admitted");
            for t in [Some(def.ty), def.body.term()].into_iter().flatten() {
                terms += 1;
                if let Some(how) = differs(&s, &def.level_names, t, &mut forms) {
                    wrong.push(format!("{}: {}: {how}", path.display(), def.name));
                }
            }
        }
    }
    assert!(terms > 5_000, "{terms} terms");
    let read = CALLS_READ.load(std::sync::atomic::Ordering::Relaxed);
    assert!(read > 1_000, "a call was read in {read} copies only");
    // (the forms that no text can state are in the test below; a native literal is met by neither, nor is the mark for one that is too long to be written:
    // cli_native_flag's a_numeral_too_long_for_its_display_is_shown_as_a_mark; a sibling only by
    // a copier that is told of a `mod _` block: a_copy_at_home_holds_whole_names_and_its_layout_writes_the_modules_own_short,
    // an implicit argument only by one that is told the telescopes: a_copier_that_knows_the_implicit_positions_marks_them,
    // an implicit binder only by a copy that is told that it is a signature's: a_copy_of_a_signature_marks_its_implicit_binders,
    // a text only by a copier that is told a node's text: a_copier_that_is_told_a_nodes_text_shows_the_text,
    // a record type with binders apart from its labels only by a copier at home: antt-elab's a_goal_shows_a_record_type_with_no_name_as_it_is_written,
    // and what was not copied only by a capped copier that is told the telescopes: a_copier_that_knows_the_implicit_positions_marks_them)
    let all = forms_of_a_node();
    assert!(all.len() > 50, "{all:?}");
    let unmet: Vec<&str> = (all.into_iter())
        .filter(|f| !forms.contains(*f) && !BY_HAND.contains(f))
        .collect();
    assert_eq!(
        unmet,
        [
            "Written",
            "Parted",
            "ImplicitPi",
            "Implicit",
            "Sibling",
            "Lit",
            "TooLong",
            "Uncopied"
        ]
    );
    assert!(
        wrong.is_empty(),
        "{} of {terms} terms differ, the first:\n{}",
        wrong.len(),
        wrong[0]
    );
}

#[test]
fn the_forms_that_no_text_can_state_print_alike() {
    use antt_terms::syntax::{Ix, MetaId, Tm};
    let s = core_session(antt_terms::StackBudget::UNLIMITED);
    let ts = s.globals().terms();
    let i = ts.add(Tm::IType);
    let no_faces = ts.add(Tm::Sys(ts.args(&[])));
    let built = [
        ts.add(Tm::Var(Ix(5))),
        ts.add(Tm::Meta(MetaId(3))),
        // (an extension type's layers end in no body)
        ts.add(Tm::Ext(ts.name("i"), i)),
        ts.add(Tm::ExtBody(i, no_faces)),
    ];
    let mut forms = std::collections::BTreeSet::new();
    for t in built {
        // (under an application too, for the parentheses)
        for t in [t, ts.add(Tm::App(t, t))] {
            assert_eq!(differs(&s, &[], t, &mut forms), None);
        }
    }
    for form in BY_HAND {
        assert!(forms.contains(form), "{form}: {forms:?}");
    }
}

/// A bare use of an item whose name is the empty string writes nothing where names are written as they
/// are, so the copy may not count it toward the cap.
#[test]
fn a_name_that_is_empty_does_not_cut_the_copy_short() {
    use antt_terms::syntax::Tm;
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("\"\" : Type 1\n\"\" = Type 0\ny : Type 1\ny = Type 0\n")
        .expect("two definitions");
    let [Item::Def(empty), Item::Def(y)] = *s.items() else {
        panic!("two definitions")
    };
    let ts = s.globals().terms();
    let none = ts.level_args(&[]);
    let (d, y) = (ts.add(Tm::Def(empty, none)), ts.add(Tm::Def(y, none)));
    let mut t = d;
    for arg in [d, d, d, y] {
        t = ts.add(Tm::App(t, arg));
    }
    assert_eq!(differs(&s, &[], t, &mut Default::default()), None);
}

/// A session that holds `N`, a type shaped like the natural numbers with its successor declared first, and
/// its two constructors.
fn numbers() -> (
    Session,
    antt_terms::syntax::ConRef,
    antt_terms::syntax::ConRef,
) {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("data N : Type 0 where\n  s : N → N\n  z : N\n")
        .expect("a data type");
    let [Item::Data(data)] = *s.items() else {
        panic!("one data type")
    };
    let con = |con| antt_terms::syntax::ConRef { data, con };
    (s, con(1), con(0))
}

/// `count` successors on `under`.
fn successors(s: &Session, suc: antt_terms::syntax::ConRef, count: u32, under: TmId) -> TmId {
    let ts = s.globals().terms();
    (0..count).fold(under, |t, _| {
        ts.add(antt_terms::syntax::Tm::Con(suc, ts.args(&[t])))
    })
}

fn shown(s: &Session, t: TmId, cap: Option<usize>) -> String {
    let mut copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED);
    if let Some(bytes) = cap {
        copier = copier.with_output_cap(bytes);
    }
    layout(
        &copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, t),
        None,
        None,
    )
}

#[test]
fn a_closed_number_is_shown_in_digits_and_copied_as_one_node() {
    use antt_terms::syntax::Tm;
    let (s, zero, suc) = numbers();
    let ts = s.globals().terms();
    let z = ts.add(Tm::Con(zero, ts.args(&[])));
    for value in [0u32, 1, 2, 9, 10, 2730, 2731, 100_000] {
        let t = successors(&s, suc, value, z);
        assert_eq!(shown(&s, t, None), value.to_string());
        let copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED);
        let copy = copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, t);
        assert_eq!(copy.nodes().count(), 1, "{value}");
        // (the plain printer recurses as deep as the number is large, so only the small ones are held to it)
        if value <= 10 {
            assert_eq!(differs(&s, &[], t, &mut Default::default()), None);
        }
    }
    // as an argument it takes no parentheses, and two numbers that differ by one are told apart
    let pair = |a, b| {
        let f = ts.add(Tm::Var(antt_terms::syntax::Ix(0)));
        ts.add(Tm::App(ts.add(Tm::App(f, a)), b))
    };
    let t = pair(successors(&s, suc, 2730, z), successors(&s, suc, 2731, z));
    assert!(
        shown(&s, t, None).ends_with(" 2730 2731"),
        "{}",
        shown(&s, t, None)
    );
}

#[test]
fn successors_on_something_else_are_written_out_however_many() {
    use antt_terms::syntax::{Ix, Tm};
    let (s, _, suc) = numbers();
    let ts = s.globals().terms();
    let x = ts.add(Tm::Var(Ix(0)));
    assert_eq!(
        differs(&s, &[], successors(&s, suc, 3, x), &mut Default::default()),
        None
    );
    let text = shown(&s, successors(&s, suc, 3, x), None);
    assert_eq!(text.matches("s (").count(), 2, "{text}");
    // (by a loop: a recursion this deep would end the thread)
    let deep = successors(&s, suc, 1_000_000, x);
    let copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED);
    let (copy, referents) =
        copier.term_under_with_referents(&mut Names::default(), 0, &[], NOTHING_WRITTEN, deep);
    assert_eq!(copy.nodes().count(), 1_000_001);
    assert_eq!(referents.len(), 1_000_000);
}

/// Two constants, a type with a parameter and a type with a third constructor have no numerals.
#[test]
fn a_type_of_another_shape_has_no_numerals() {
    for (text, written) in [
        (
            "data B : Type 0 where\n  f : B\n  t : B\nx : B\nx = f\n",
            "f",
        ),
        (
            "data B : Type 0 where\n  f : B\ndata L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : L A → L A\n\
             x : L B\nx = cons (cons nil)\n",
            "cons (cons nil)",
        ),
        (
            "data M : Type 0 where\n  z : M\n  s : M → M\n  o : M\nx : M\nx = s (s z)\n",
            "s (s z)",
        ),
    ] {
        let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
        s.load(text).expect("a definition of a closed term");
        let Some(Item::Def(x)) = s.items().last().copied() else {
            panic!("a definition")
        };
        let body = (s.globals().def(x).expect("admitted").body.term()).expect("a body");
        assert_eq!(shown(&s, body, None), written);
    }
}

/// The first digits of a number read as another number, so a display that is cut shows a number whole or not at all.
#[test]
fn a_number_is_not_cut_inside_its_digits() {
    use antt_terms::syntax::{Ix, Tm};
    let (s, zero, suc) = numbers();
    let ts = s.globals().terms();
    let z = ts.add(Tm::Con(zero, ts.args(&[])));
    let number = successors(&s, suc, 2731, z);
    let f = ts.add(Tm::Var(Ix(0)));
    let t = ts.add(Tm::App(f, number));
    let whole = shown(&s, t, None);
    let before = whole.strip_suffix(" 2731").expect("the number comes last");
    for cap in 0..whole.len() {
        let text = shown(&s, t, Some(cap));
        let kept = (text.strip_suffix(antt_text::print::CUT_MARKER)).expect("a cut text");
        assert!(before.starts_with(kept.trim_end()), "cap {cap}: {text}");
    }
    assert_eq!(shown(&s, t, Some(whole.len())), whole);
}

/// Written out, a zero whose name is the empty string writes nothing, so the copy may not count it toward the cap.
#[test]
fn a_zero_whose_name_is_empty_does_not_cut_the_copy_short() {
    use antt_terms::syntax::{ConRef, Tm};
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("data N : Type 0 where\n  \"\" : N\n  s : N → N\ng : Type 1\ng = Type 0\n")
        .expect("a data type and a definition");
    let [Item::Data(data), Item::Def(g)] = *s.items() else {
        panic!("two items")
    };
    let ts = s.globals().terms();
    let z = ts.add(Tm::Con(ConRef { data, con: 0 }, ts.args(&[])));
    let g = ts.add(Tm::Def(g, ts.level_args(&[])));
    let t = ts.add(Tm::App(ts.add(Tm::App(ts.add(Tm::App(g, z)), z)), g));
    assert_eq!(differs(&s, &[], t, &mut Default::default()), None);
}

/// An operator one of whose places takes a face's proof has fewer written arguments than places, since a proof is not written,
/// and stays prefix. So it does under every cap: a capped copy may hold a cut where the proof stood, and then
/// the argument counts as written both for the operator form and for the layout. (It once counted for the one alone, and the
/// layout ran out of arguments.)
#[test]
fn an_operator_with_a_proof_at_a_place_is_laid_out_under_every_cap() {
    use antt_terms::syntax::Tm;
    use antt_text::show::{Home, Syntax, layout_as};
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    // (the copier asks no type: all that counts is the name, and what it is applied to)
    s.load("◌▸◌ : Type 1\n◌▸◌ = Type 0\n")
        .expect("a definition");
    let [Item::Def(op)] = *s.items() else {
        panic!("one definition")
    };
    let ts = s.globals().terms();
    let head = ts.add(Tm::Def(op, ts.level_args(&[])));
    let t = ts.add(Tm::App(
        ts.add(Tm::App(head, ts.add(Tm::I0))),
        ts.add(Tm::Prf),
    ));
    let copier = || {
        Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED)
            .at_home(Home {
                operators: ["◌▸◌".into()].into(),
                ..Home::default()
            })
            .knowing_implicits(Box::new(|_| None))
    };
    let whole = layout_as(Syntax::Surface, &copier().term(&[], t), None, None);
    assert_eq!(whole, "◌▸◌ 0");
    for bytes in 0..=whole.len() + 4 {
        let cut = copier().with_output_cap(bytes).term(&[], t);
        let text = layout_as(Syntax::Surface, &cut, None, None);
        assert!(
            text == whole || text.ends_with(antt_text::print::CUT_MARKER),
            "{bytes}: {text}"
        );
    }
}

/// A copier that is told the text of a node (`Copier::showing_as_written`) copies that node as the text and does not enter it. The node
/// is told by its handle: another node of the same form is copied as what it is. Both syntaxes write the text as it is, in parentheses where it is
/// nested and is more than one word. A binder of the term keeps off each word of the text, which it would otherwise capture.
#[test]
fn a_copier_that_is_told_a_nodes_text_shows_the_text() {
    use antt_terms::syntax::{Ix, Tm};
    use antt_text::show::{Node, Syntax, layout_as};
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("f : Type 1\nf = Type 0\n").expect("a definition");
    let [Item::Def(f)] = *s.items() else {
        panic!("a definition")
    };
    let ts = s.globals().terms();
    let stack = antt_terms::StackBudget::UNLIMITED;
    let f = ts.add(Tm::Def(f, ts.level_args(&[])));
    // (two nodes of one form: the first two are marks, the third is not)
    let (words, word, plain) = (ts.add(Tm::I0), ts.add(Tm::I0), ts.add(Tm::I0));
    let texts: antt_text::copy::Texts = [(words, "g x y".into()), (word, "h".into())].into();
    let told = || Copier::of(s.globals(), stack).showing_as_written(texts.clone());
    let both = |t: TmId| {
        let term = told().term(&[], t);
        let surface = layout_as(Syntax::Surface, &term, None, None);
        assert_eq!(surface, layout(&term, None, None), "the two syntaxes");
        surface
    };
    // alone, and as arguments
    assert_eq!(both(words), "g x y");
    let applied = [words, word, plain]
        .into_iter()
        .fold(f, |t, x| ts.add(Tm::App(t, x)));
    assert_eq!(both(applied), "f (g x y) h 0");
    let term = told().term(&[], applied);
    let written = |n: &&Node| matches!(n, Node::Written(_));
    assert_eq!(term.nodes().filter(written).count(), 2);
    // without the texts the marks are what they are
    let untold = Copier::of(s.globals(), stack).term(&[], applied);
    assert_eq!(layout(&untold, None, None), "f 0 0 0");
    // a binder whose hint is a word of the text keeps off it
    let under = ts.add(Tm::Lam(
        ts.name("x"),
        ts.add(Tm::App(ts.add(Tm::App(f, words)), ts.add(Tm::Var(Ix(0))))),
    ));
    assert_eq!(both(under), "λ x'. f (g x y) x'");
    // so does one whose hint is an escaped name of the text, or a segment of a dotted one; and one whose hint is an item of the term, as ever
    let escaped = ts.add(Tm::I0);
    let texts: antt_text::copy::Texts = [(escaped, "«in» z.w".into())].into();
    let lam = |hint: &str| {
        let body = ts.add(Tm::App(ts.add(Tm::App(f, escaped)), ts.add(Tm::Var(Ix(0)))));
        let t = ts.add(Tm::Lam(ts.name(hint), body));
        let term = (Copier::of(s.globals(), stack).showing_as_written(texts.clone())).term(&[], t);
        layout(&term, None, None)
    };
    assert_eq!(lam("in"), "λ in'. f («in» z.w) in'");
    assert_eq!(lam("w"), "λ w'. f («in» z.w) w'");
    assert_eq!(lam("f"), "λ f'. f («in» z.w) f'");
    assert_eq!(lam("i"), "λ i. f («in» z.w) i");
    // a label that is a word of the text gives up its binder
    let fields = [
        (ts.name("z"), f),
        (ts.name("y"), ts.add(Tm::App(f, escaped))),
    ];
    let home = antt_text::show::Home {
        prefix: "lib.M.".into(),
        ..Default::default()
    };
    let copier = Copier::of(s.globals(), stack).showing_as_written(texts);
    let term = (copier.at_home(home)).term(&[], ts.add(Tm::RecTy(ts.fields(&fields))));
    assert_eq!(
        layout_as(Syntax::Surface, &term, None, None),
        "record {z as z' : f; y : f («in» z.w)}"
    );
}

/// A copy that is told that it is a signature's, and which positions of the telescope are implicit (`Copier::term_of_a_signature`),
/// marks the Π at each of those, and no other: not one in a binder's own type, and not one past the telescope. For a reader of the surface such
/// a binder stands in braces. The core text format prints the copy as the plain printer prints the term, with one difference: an implicit binder is
/// always named, since an argument is given to it by its name, and the plain printer names a binder only if the codomain mentions it.
#[test]
fn a_copy_of_a_signature_marks_its_implicit_binders() {
    use antt_text::copy::Position;
    use antt_text::show::{Syntax, layout_as};
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("f : (A : Type 0) → (x : A) → (B : Type 0) → ((C : Type 0) → C → B) → B → (D : Type 0) → D → A\nf = λ A x B g b D d. x\n")
        .expect("a definition");
    let [Item::Def(f)] = *s.items() else {
        panic!("a definition")
    };
    let ty = s.globals().def(f).expect("admitted").ty;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let implicit = |name: &str| Position::Implicit {
        name: name.into(),
        told_by: Default::default(),
    };
    let telescope: std::sync::Arc<[Position]> = [
        implicit("A"),
        Position::Explicit,
        implicit("B"),
        Position::Explicit,
        Position::Explicit,
    ]
    .into();
    let term = Copier::of(s.globals(), stack).term_of_a_signature(telescope, ty);
    assert_eq!(
        layout_as(Syntax::Surface, &term, None, None),
        "{A : Type 0} → A → {B : Type 0} → ((C : Type 0) → C → B) → B → (D : Type 0) → D → A"
    );
    assert_eq!(
        layout(&term, None, None),
        Printer::of(s.globals(), stack).term(&[], ty),
        "the core format"
    );
    // an implicit binder that nothing mentions
    s.load("g : (A : Type 0) → (B : Type 0) → A → A\ng = λ A B x. x\n")
        .expect("a second definition");
    let [_, Item::Def(g)] = *s.items() else {
        panic!("two definitions")
    };
    let unused = s.globals().def(g).expect("admitted").ty;
    let telescope = [implicit("A"), implicit("B"), Position::Explicit].into();
    let named = Copier::of(s.globals(), stack).term_of_a_signature(telescope, unused);
    assert_eq!(
        layout_as(Syntax::Surface, &named, None, None),
        "{A : Type 0} → {B : Type 0} → A → A"
    );
    assert_eq!(
        layout(&named, None, None),
        "(A : Type 0) → (B : Type 0) → A → A"
    );
    assert_eq!(
        Printer::of(s.globals(), stack).term(&[], unused),
        "(A : Type 0) → Type 0 → A → A"
    );
    // (told nothing, the copy has no such binder)
    let plain = Copier::of(s.globals(), stack).term(&[], ty);
    assert_eq!(
        layout_as(Syntax::Surface, &plain, None, None),
        "(A : Type 0) → A → (B : Type 0) → ((C : Type 0) → C → B) → B → (D : Type 0) → D → A"
    );
}

/// A copier that is told which positions of an item are implicit, and which explicit position determines each exactly
/// (`Copier::knowing_implicits`), marks the arguments there. The core text format prints the copy as the plain
/// printer prints the term. For a reader of the surface an argument is left out if the argument at a position that determines it
/// is one whose type is synthesized.
#[test]
fn a_copier_that_knows_the_implicit_positions_marks_them() {
    use antt_terms::syntax::{Ix, Tm};
    use antt_text::copy::{Position, Told};
    use antt_text::show::{Syntax, layout_as};
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("f : (A : Type 0) → (B : Type 0) → A → A → (A → B) → Type 0\nf = λ A B x y g. A\nh : (A : Type 0) → (z : A) → A → Type 0\nh = λ A z x. A\n")
        .expect("two definitions");
    let [Item::Def(f), Item::Def(h)] = *s.items() else {
        panic!("two definitions")
    };
    let ts = s.globals().terms();
    let stack = antt_terms::StackBudget::UNLIMITED;
    let implicit = |name: &str, later: &[usize]| Position::Implicit {
        name: name.into(),
        told_by: (later.iter()).fold(Told::BY_NONE, |told, later| told.and_by(*later)),
    };
    let copier = |a_told_by: &[usize], b_told_by: &[usize]| {
        let telescope: std::sync::Arc<[Position]> = [
            implicit("A", a_told_by),
            implicit("B", b_told_by),
            Position::Explicit,
            Position::Explicit,
            Position::Explicit,
        ]
        .into();
        Copier::of(s.globals(), stack).knowing_implicits(Box::new(move |item| match item {
            Referent::Def(d) if d == f => Some(telescope.clone()),
            _ => None,
        }))
    };
    // over the scope T U x y g
    let scope = ["T", "U", "x", "y", "g"].map(|n| ts.name(n));
    let var = |k: u32| ts.add(Tm::Var(Ix(4 - k)));
    let call = |args: [antt_terms::syntax::TmId; 5]| {
        let head = ts.add(Tm::Def(f, ts.level_args(&[])));
        (args.into_iter()).fold(head, |t, a| ts.add(Tm::App(t, a)))
    };
    let id = ts.add(Tm::Lam(ts.name("z"), ts.add(Tm::Var(Ix(0)))));
    let shown = |copier: &Copier<'_>, t| {
        let term = copier.term_of_a_context(&scope, &[true; 5], &[], t);
        assert_eq!(
            layout(&term, None, None),
            Printer::of(s.globals(), stack).term(&scope, t),
            "the core format"
        );
        [&term, &term.with_every_implicit_written()]
            .map(|term| layout_as(Syntax::Surface, term, None, None))
    };
    let as_checked = copier(&[2], &[3]);
    // variables everywhere: both are told
    let all = call([var(0), var(1), var(2), var(3), var(4)]);
    assert_eq!(
        shown(&as_checked, all),
        ["f x y g", "f {A = T} {B = U} x y g"]
    );
    // nothing is recorded for `B`
    assert_eq!(shown(&copier(&[2], &[]), all)[0], "f {B = U} x y g");
    // a λ at the position that determines `B` tells nothing of it
    let checked_last = call([var(0), var(0), var(2), var(3), id]);
    assert_eq!(
        shown(&as_checked, checked_last)[0],
        "f {B = T} x y (λ z. z)"
    );
    // a λ at the position that determines `A`: the variable after it is asked only if its position is recorded too
    let checked_first = call([var(0), var(1), id, var(3), var(4)]);
    assert_eq!(
        shown(&as_checked, checked_first)[0],
        "f {A = T} (λ z. z) y g"
    );
    assert_eq!(
        shown(&copier(&[2, 3], &[3]), checked_first)[0],
        "f (λ z. z) y g"
    );
    // a record that names no explicit position after the implicit one is not believed
    for later in [0, 1, 9, 40] {
        assert_eq!(shown(&copier(&[later], &[3]), all)[0], "f {A = T} x y g");
    }
    // an application that stops before the argument that could tell
    let short = [var(0), var(1)]
        .into_iter()
        .fold(ts.add(Tm::Def(f, ts.level_args(&[]))), |t, a| {
            ts.add(Tm::App(t, a))
        });
    assert_eq!(shown(&as_checked, short)[0], "f {A = T} {B = U}");
    let telescope = |z_told_by| -> std::sync::Arc<[Position]> {
        [
            implicit("A", &[2]),
            implicit("z", z_told_by),
            Position::Explicit,
        ]
        .into()
    };
    let of_h = |z_told_by| {
        let telescope = telescope(z_told_by);
        Copier::of(s.globals(), stack).knowing_implicits(Box::new(move |item| match item {
            Referent::Def(d) if d == h => Some(telescope.clone()),
            _ => None,
        }))
    };
    let call_h = [var(0), var(2), var(3)]
        .into_iter()
        .fold(ts.add(Tm::Def(h, ts.level_args(&[]))), |t, a| {
            ts.add(Tm::App(t, a))
        });
    let surface = |copier: &Copier<'_>, t| {
        let term = copier.term_of_a_context(&scope, &[true; 5], &[], t);
        layout_as(Syntax::Surface, &term, None, None)
    };
    assert_eq!(surface(&of_h(&[]), call_h), "h {z = x} y");
    assert_eq!(surface(&of_h(&[1]), call_h), "h y");
    // An argument that is left out takes none of a capped copy's room, however large it is. One that is larger than the cap is not copied: whoever
    // has the term written in full finds the text cut there.
    let arrows = (0..40).fold(var(0), |t, _| ts.add(Tm::Pi(ts.name("_"), var(0), t)));
    let long = call([arrows, var(1), var(2), var(3), var(4)]);
    assert_eq!(shown(&as_checked, long)[0], "f x y g");
    let capped = copier(&[2], &[3]).with_output_cap(24);
    let whole = capped.term_of_a_context(&scope, &[true; 5], &[], long);
    assert_eq!(layout_as(Syntax::Surface, &whole, None, None), "f x y g");
    assert!(
        whole
            .nodes()
            .any(|node| matches!(node, show::Node::Uncopied))
    );
    let in_full = layout_as(
        Syntax::Surface,
        &whole.with_every_implicit_written(),
        None,
        None,
    );
    assert!(
        in_full.starts_with("f {A = ") && in_full.ends_with(antt_text::print::CUT_MARKER),
        "{in_full}"
    );
    // (one that has room among what is left out is copied)
    let roomy = copier(&[2], &[3]).with_output_cap(200);
    let copied = roomy.term_of_a_context(&scope, &[true; 5], &[], long);
    assert_eq!(layout_as(Syntax::Surface, &copied, None, None), "f x y g");
    assert!(
        !copied
            .nodes()
            .any(|node| matches!(node, show::Node::Uncopied))
    );
    // (A name is weighed as one node, and what it is unfolded to may have any number: the copy's own nodes are counted, and it stops where they use the room up.)
    let name = ts.add(Tm::Def(h, ts.level_args(&[])));
    let holds_it = ts.add(Tm::Pi(ts.name("_"), var(0), name));
    let named = call([holds_it, var(1), var(2), var(3), var(4)]);
    let unfolding = (copier(&[2], &[3]).with_output_cap(24))
        .unfolding_what_cannot_be_named(Box::new(move |t| (t == name).then_some(arrows)));
    let stopped = unfolding.term_of_a_context(&scope, &[true; 5], &[], named);
    assert_eq!(layout_as(Syntax::Surface, &stopped, None, None), "f x y g");
    let (mut arrows_copied, mut uncopied, mut cut) = (0, 0, 0);
    for node in stopped.nodes() {
        match node {
            show::Node::Pi(..) => arrows_copied += 1,
            show::Node::Uncopied => uncopied += 1,
            show::Node::Cut => cut += 1,
            _ => {}
        }
    }
    // (whole, it has 41 arrows)
    assert!(
        (2..30).contains(&arrows_copied) && uncopied > 0 && cut == 0,
        "{arrows_copied} {uncopied} {cut}"
    );
    // the cut takes away `g`, which tells `B`: nothing is left out of a text that is cut
    let far = call([var(0), var(1), var(2), arrows, var(4)]);
    assert!(shown(&as_checked, far)[0].starts_with("f x ("));
    let cut = capped.term_of_a_context(&scope, &[true; 5], &[], far);
    let text = layout_as(Syntax::Surface, &cut, None, None);
    assert!(
        text.starts_with("f {A = T} {B = U} x ") && text.ends_with(antt_text::print::CUT_MARKER),
        "{text}"
    );
    // Of the scope's variables only one that is printed by the very name that the reader writes it by tells: any other name is the
    // display's own, and another text may give it to something else. Whoever does not know gets everything written.
    let mut names = antt_text::print::Names::default();
    for n in ["T", "U", "x", "y", "g"] {
        names.push(n.into());
    }
    let under = |names: &mut antt_text::print::Names, written: antt_text::copy::Written<'_>| {
        let term = as_checked.term_under(names, 0, &[], written, all);
        layout_as(Syntax::Surface, &term, None, None)
    };
    let as_spelled = |level: usize, name: &str| ["T", "U", "x", "y", "g"][level] == name;
    assert_eq!(under(&mut names, &as_spelled), "f x y g");
    let but_x = |level: usize, _: &str| level != 2;
    assert_eq!(under(&mut names, &but_x), "f {A = T} x y g");
    assert_eq!(
        under(&mut names, NOTHING_WRITTEN),
        "f {A = T} {B = U} x y g"
    );
    let plain = |t| layout_as(Syntax::Surface, &as_checked.term(&scope, t), None, None);
    assert_eq!(plain(all), "f {A = T} {B = U} x y g");
    // (a variable that can be written, and is primed in this print)
    names.rename(2, "x'".into());
    assert_eq!(under(&mut names, &as_spelled), "f {A = T} x' y g");
    // Of the binders that the text itself shows, one whose type it shows tells, and a λ's does not.
    let at = |ix: u32| ts.add(Tm::Var(Ix(ix)));
    let body = call([at(5), at(4), at(0), at(2), at(1)]);
    assert_eq!(
        plain(ts.add(Tm::Pi(ts.name("w"), var(0), body))),
        "(w : T) → f {B = U} w y g"
    );
    assert_eq!(
        plain(ts.add(Tm::Lam(ts.name("w"), body))),
        "λ w. f {A = T} {B = U} w y g"
    );
}

/// A copy made for a reader of a module (`Copier::at_home`) holds every name whole. Its layout
/// writes the module's own items without the module's prefix, and a binder of the term keeps off that short spelling.
/// Where a variable of the term's context that was given that spelling, or a label, hides the item, the item is
/// written whole. An item of a module beneath, or of any other module, is written whole unless the module's header brings it.
#[test]
fn a_copy_at_home_holds_whole_names_and_its_layout_writes_the_modules_own_short() {
    use antt_terms::syntax::{Ix, Tm};
    use antt_text::show::Home;
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load(
        "\"lib.M.f\" : Type 1\n\"lib.M.f\" = Type 0\n\"lib.M.S.g\" : Type 1\n\"lib.M.S.g\" = Type 0\n\
         \"lib.N.f\" : Type 1\n\"lib.N.f\" = Type 0\n",
    )
    .expect("three definitions");
    let [Item::Def(own), Item::Def(beneath), Item::Def(other)] = *s.items() else {
        panic!("three definitions")
    };
    let ts = s.globals().terms();
    let none = ts.level_args(&[]);
    let def = |d| ts.add(Tm::Def(d, none));
    let args = [def(beneath), def(other), ts.add(Tm::Var(Ix(0)))];
    let body = (args.into_iter()).fold(def(own), |t, a| ts.add(Tm::App(t, a)));
    let t = ts.add(Tm::Lam(ts.name("f"), body));
    let at = |home: &Home| {
        let stack = antt_terms::StackBudget::UNLIMITED;
        let term = (Copier::of(s.globals(), stack).at_home(home.clone())).term(&[], t);
        (layout(&term, None, None), term)
    };
    assert_eq!(at(&Home::default()).0, "λ f. lib.M.f lib.M.S.g lib.N.f f");
    let home = Home {
        prefix: "lib.M.".into(),
        beneath: vec!["lib.M.S.".into()],
        ..Default::default()
    };
    let (text, term) = at(&home);
    assert_eq!(text, "λ f'. f lib.M.S.g lib.N.f f'");
    assert!(term.nodes().any(|n| name_of(n) == Some("lib.M.f")));
    assert_eq!(term.home(), &home);
    // (with no module beneath it, what lies under `lib.M.S.` is the module's own too)
    let alone = Home {
        prefix: "lib.M.".into(),
        beneath: Vec::new(),
        ..Default::default()
    };
    assert_eq!(at(&alone).0, "λ f'. f S.g lib.N.f f'");
    // (An item of another module that the module's header brings is written by its own name too, and the
    // copy still holds it whole. Under a variable that was let keep the spelling, or a `where`-bound function, it is whole.)
    let brings = Home {
        ways: antt_text::show::Ways::new(vec![antt_text::show::Start {
            node: "lib.M.S.g".into(),
            text: "g".into(),
            module: false,
        }]),
        ..home.clone()
    };
    let (text, term) = at(&brings);
    assert_eq!(text, "λ f'. f g lib.N.f f'");
    assert!(term.nodes().any(|n| name_of(n) == Some("lib.M.S.g")));
    assert_eq!(
        (brings.written("lib.M.S.g"), brings.short("lib.M.S.g")),
        ("g", "lib.M.S.g")
    );
    let at_home =
        || Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED).at_home(brings.clone());
    let g_of_a_variable = ts.add(Tm::App(def(beneath), ts.add(Tm::Var(Ix(0)))));
    let scope = [ts.name("g")];
    assert_eq!(
        layout(&at_home().term(&scope, g_of_a_variable), None, None),
        "lib.M.S.g g"
    );
    let bound = ts.add(Tm::Lam(ts.name("g"), g_of_a_variable));
    assert_eq!(
        layout(&at_home().term(&[], bound), None, None),
        "λ g'. g g'"
    );
    let hidden = at_home().hidden_by([std::sync::Arc::from("g")].into());
    assert_eq!(
        layout(&hidden.term(&[], def(beneath)), None, None),
        "lib.M.S.g"
    );
    // (a variable of the context that its namer let keep the spelling `f`)
    let mut taken = Names::default();
    taken.push("f".into());
    let open = ts.add(Tm::App(def(own), ts.add(Tm::Var(Ix(0)))));
    let copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED).at_home(home.clone());
    assert_eq!(
        layout(
            &copier.term_under(&mut taken, 0, &[], NOTHING_WRITTEN, open),
            None,
            None
        ),
        "lib.M.f f"
    );
    // (a variable that is in scope where the term is shown and not where it stands)
    let closed = copier.term_under(
        &mut Names::default(),
        0,
        &["f".into()],
        NOTHING_WRITTEN,
        def(own),
    );
    assert_eq!(layout(&closed, None, None), "lib.M.f");
    // (a scope that is given by its hints: each variable keeps such a hint; a binder of the term still keeps off it)
    let scope = [ts.name("f")];
    assert_eq!(layout(&copier.term(&scope, open), None, None), "lib.M.f f");
    let under = ts.add(Tm::Lam(ts.name("f"), open));
    assert_eq!(
        layout(&copier.term(&scope, under), None, None),
        "λ f'. lib.M.f f'"
    );
    // (what is no variable and no item: a `where`-bound function)
    let hidden = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED)
        .at_home(home.clone())
        .hidden_by([std::sync::Arc::from("f")].into());
    assert_eq!(layout(&hidden.term(&[], def(own)), None, None), "lib.M.f");
    // At a place inside a `mod _` block with one variable, under which `f` was declared: its name alone means `f` at
    // that variable, the first of the scope. At anything else the item is not what the name means there.
    let inside = |home: &Home| {
        let silent = move |item| (0, u32::from(item == Referent::Def(own)));
        Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED)
            .at_home(home.clone())
            .inside_blocks(Box::new(silent))
    };
    let var = |i| ts.add(Tm::Var(Ix(i)));
    let at = |x| ts.add(Tm::App(def(own), x));
    let [n, m] = ["n", "m"].map(|x| ts.name(x));
    let shown = |copier: &Copier<'_>, scope: &[_], t| layout(&copier.term(scope, t), None, None);
    assert_eq!(shown(&inside(&home), &[n], at(var(0))), "f");
    assert_eq!(shown(&inside(&home), &[n, m], at(var(1))), "f");
    let applied = ts.add(Tm::App(at(var(1)), var(0)));
    assert_eq!(shown(&inside(&home), &[n, m], applied), "f m");
    assert_eq!(shown(&inside(&home), &[n, m], at(var(0))), "lib.M.f m");
    assert_eq!(shown(&inside(&home), &[n], def(own)), "lib.M.f");
    assert_eq!(
        shown(&inside(&home), &[n], at(def(other))),
        "lib.M.f lib.N.f"
    );
    // (a variable of the item's spelling hides the name, so the application stays whole)
    assert_eq!(
        shown(&inside(&home), &[ts.name("f")], at(var(0))),
        "lib.M.f f"
    );
    // (a binder of the term itself is no variable of the block, though it stands where one would)
    let opened = ts.add(Tm::Lam(n, at(var(0))));
    assert_eq!(shown(&inside(&home), &[], opened), "λ n. lib.M.f n");
    // (a metavariable's telescope: of its entries only the leading ones are known to be the context's first)
    let over = |scope: &[_], context, leading, t| {
        let term = inside(&home).term_over_a_telescope(
            scope,
            Default::default(),
            &[],
            context,
            leading,
            t,
        );
        layout(&term, None, None)
    };
    assert_eq!(over(&[n], 0, 1, at(var(0))), "f");
    assert_eq!(over(&[n], 0, 0, at(var(0))), "lib.M.f n");
    let pi = |x, a, b| ts.add(Tm::Pi(x, a, b));
    let closed = pi(n, def(other), at(var(0)));
    assert_eq!(over(&[], 1, 1, closed), "(n : lib.N.f) → f");
    assert_eq!(over(&[], 1, 0, closed), "(n : lib.N.f) → lib.M.f n");
    assert_eq!(over(&[], 0, 1, closed), "(n : lib.N.f) → lib.M.f n");
    // (a Π in the type of a binder of the telescope is none of the telescope's)
    let within = pi(m, closed, def(other));
    assert_eq!(
        over(&[], 1, 1, within),
        "((n : lib.N.f) → lib.M.f n) → lib.N.f"
    );
    // (with no module there is no other name to write: the mark of a hidden name)
    assert_eq!(
        shown(&inside(&Home::default()), &[n], at(var(0))),
        "lib.M.f"
    );
    assert_eq!(
        shown(&inside(&Home::default()), &[n, m], at(var(0))),
        "lib.M.f@1 m"
    );
    // (the copy holds the whole application too)
    let copy = inside(&home).term(&[n], at(var(0)));
    let show::Node::Sibling(written, whole) = copy.node(copy.root()) else {
        panic!("a sibling")
    };
    assert!(matches!(copy.node(*written), show::Node::Def(..)));
    assert!(matches!(copy.node(*whole), show::Node::App(..)));
    // Where nothing hides it the item is bare; a label of its spelling hides it in the fields after.
    let labeled = [(ts.name("f"), def(other)), (ts.name("g"), def(own))];
    let record = ts.add(Tm::RecTy(ts.fields(&labeled)));
    let shown = |home: &Home| {
        let stack = antt_terms::StackBudget::UNLIMITED;
        let copier = Copier::of(s.globals(), stack).at_home(home.clone());
        layout(&copier.term(&[], record), None, None)
    };
    assert!(
        !shown(&Home::default()).contains('@'),
        "{}",
        shown(&Home::default())
    );
    assert!(
        shown(&home).contains("g : lib.M.f") && !shown(&home).contains('@'),
        "{}",
        shown(&home)
    );
    let bare = (Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED).at_home(home.clone()))
        .term(&[], def(own));
    assert_eq!(layout(&bare, None, None), "f");
}

/// A label `_` that a later field means: in core text the copy is laid out as the plain printer prints it, `_`. The surface language reads a bare
/// `_` as something to be found out, and has no spelling for such a field: there it is still `_@0`, which is refused.
#[test]
fn a_label_underscore_that_is_meant_is_laid_out_by_the_syntax() {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load("t : Type 1\nt = {_ : Type 0; z : _}\n")
        .expect("read");
    let g = s.globals();
    let t = g.lookup("t").expect("t");
    let body = (g.def(t).expect("admitted").body.term()).expect("a body");
    let copier = Copier::of(g, antt_terms::StackBudget::UNLIMITED);
    let copy = copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, body);
    assert_eq!(layout(&copy, None, None), "{_ : Type 0; z : _}");
    let surface = antt_text::show::layout_as(antt_text::show::Syntax::Surface, &copy, None, None);
    assert_eq!(surface, "record {_ : Type 0; z : _@0}");
}

/// A record type that is no product (named labels, one field, none) is laid out in surface syntax as the surface language writes it, `record {x : A; y : B x}`, an atom.
/// Each print goes round: core text is read, laid out in surface syntax, that print is pasted into a finished surface text, which is
/// accepted, and what it was elaborated to is laid out as the core text that was read. Core text is laid out as before.
#[test]
fn a_record_type_that_is_no_product_is_laid_out_as_the_surface_language_writes_it() {
    let laid_out = |g: &antt_terms::Globals, name: &str| {
        let t = g.lookup(name).expect("t");
        let body = (g.def(t).expect("admitted").body.term()).expect("a body");
        let copier = Copier::of(g, antt_terms::StackBudget::UNLIMITED);
        let copy = copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, body);
        let surface =
            antt_text::show::layout_as(antt_text::show::Syntax::Surface, &copy, None, None);
        (layout(&copy, None, None), surface)
    };
    for (level, core, surface) in [
        (1, "{x : Type 0} → Type 0", "record {x : Type 0} → Type 0"),
        (
            1,
            "{x : Type 0; y : Type 0} → Type 0",
            "record {x : Type 0; y : Type 0} → Type 0",
        ),
        (1, "{0 : Type 0} → Type 0", "record {0 : Type 0} → Type 0"),
        (1, "{} → Type 0", "record {} → Type 0"),
        (
            1,
            "Type 0 → {x : Type 0} → Type 0",
            "Type 0 → record {x : Type 0} → Type 0",
        ),
        (
            2,
            "(f : Type 1 → Type 1) → f {x : Type 0}",
            "(f : Type 1 → Type 1) → f record {x : Type 0}",
        ),
        (
            1,
            "(x : Type 0) → {x : Type 0} → x → x",
            "(x : Type 0) → record {x : Type 0} → x → x",
        ),
        (1, "Type 0 → {x : Type 0}", "Type 0 → record {x : Type 0}"),
        (1, "{x : Type 0}", "record {x : Type 0}"),
        (0, "{}", "record {}"),
        (
            1,
            "(r : {x : Type 0}) → r.x",
            "(r : record {x : Type 0}) → r.x",
        ),
        // a later field means an earlier one
        (1, "{A : Type 0; a : A}", "record {A : Type 0; a : A}"),
        // the labels \`0\`, \`1\` in another order, and mixed with a name
        (
            1,
            "{1 : Type 0; 0 : Type 0}",
            "record {1 : Type 0; 0 : Type 0}",
        ),
        (
            1,
            "{0 : Type 0; x : Type 0}",
            "record {0 : Type 0; x : Type 0}",
        ),
        // in order, two or more: a product
        (1, "Type 0 × Type 0", "Type 0 × Type 0"),
    ] {
        let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
        s.load(&format!("t : Type {level}\nt = {core}\n"))
            .unwrap_or_else(|e| panic!("{core}: {}", e.message));
        assert_eq!(
            laid_out(s.globals(), "t"),
            (core.to_string(), surface.to_string())
        );
        let text = format!("abbrev t : Type {level}\nt = {surface}\n");
        let read_back = antt_terms::with_large_stack(move |stack| {
            let c = antt_elab::session::check_file(&text, stack);
            assert!(c.accepted(), "{text}");
            let whole = (c.globals.defs().iter().flatten())
                .map(|d| d.name.to_string())
                .find(|name| name == "t" || name.ends_with(".t"))
                .expect("t");
            laid_out(&c.globals, &whole)
        });
        assert_eq!(read_back, (core.to_string(), surface.to_string()));
    }
}

/// A bare `1` is a numeral in the surface language, so the mention of a field whose label is a number is laid out in marks, `«1»`, and reads back.
#[test]
fn a_field_whose_label_is_a_number_is_not_laid_out_as_a_numeral() {
    use antt_terms::syntax::{Ix, Tm};
    let s = core_session(antt_terms::StackBudget::UNLIMITED);
    let g = s.globals();
    let ts = g.terms();
    let universe = ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(0))));
    let first = ts.add(Tm::Var(Ix(0)));
    let fields = ts.fields(&[(ts.name("1"), universe), (ts.name("0"), first)]);
    let body = ts.add(Tm::RecTy(fields));
    let copier = Copier::of(g, antt_terms::StackBudget::UNLIMITED);
    let copy = copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, body);
    assert_eq!(layout(&copy, None, None), "{1 : Type 0; 0 : \"1\"}");
    let surface = antt_elab::message::antt_syntax::term(&copy);
    assert_eq!(surface, "record {1 : Type 0; 0 : «1»}");
    let text = format!("t : Type 1\nt = {surface}\n");
    let accepted = antt_terms::with_large_stack(move |stack| {
        antt_elab::session::check_file(&text, stack).accepted()
    });
    assert!(accepted);
}
