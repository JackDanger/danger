// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sealed constants and proposition symbols (`docs/kernel/sealed.md`): what is argued there, asked of every
//! accept fixture of the area `sealed`. (Subject reduction is asked of them, as of every accept fixture, by
//! `normal_forms_recheck.rs`: a definition's normal form, taken under the hypotheses that its own λs assume and
//! under no other, is admitted again at its declared type.)

use antt_elab::session::kernel::core_session;
use antt_terms::globals::{DefBody, Globals};
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_text::lexer::{Tok, lex};
use antt_text::{Item, Session};
use std::collections::BTreeSet;
use std::path::Path;

/// Every accept fixture of the area: its file name and its text.
fn fixtures() -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept/sealed");
    let mut all: Vec<(String, String)> = std::fs::read_dir(dir)
        .expect("the area's folder")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "antt"))
        .map(|p| {
            let name = p
                .file_name()
                .expect("a file")
                .to_string_lossy()
                .into_owned();
            (name, std::fs::read_to_string(&p).expect("a text"))
        })
        .collect();
    all.sort();
    assert!(all.len() >= 10, "only {} fixtures", all.len());
    all
}

fn loaded(name: &str, text: &str) -> Session {
    let mut session = core_session(antt_terms::StackBudget::UNLIMITED);
    if let Err(e) = session.load(text) {
        panic!("{name}: {e}\n{text}");
    }
    session
}

/// How many sealed constants the session holds.
fn seals_in(g: &Globals) -> usize {
    let defs = g.defs().iter().flatten();
    defs.filter(|d| d.body == DefBody::Sealed).count()
}

/// `text` with `⊤` for every `Υ c`.
fn symbols_read_as_true(text: &str) -> String {
    let tokens = lex(text, 0, text.len()).expect("printed text is lexed");
    let (mut out, mut from) = (String::new(), 0);
    for pair in tokens.windows(2) {
        if pair[0].0 == Tok::KwSym {
            out += &text[from..pair[0].1.start];
            out.push('⊤');
            from = pair[1].1.end;
        }
    }
    out + &text[from..]
}

/// `text` with every `sealed f {ᾱ} : Sub A [ψ ↦ u]` turned into `f {ᾱ} : A` and `f = u`. No other text is touched: a
/// reference to `f` has the type `A` before and after.
fn seals_read_as_definitions(text: &str) -> String {
    let tokens = lex(text, 0, text.len()).expect("printed text is lexed");
    let starts_a_line = |at: usize| at == 0 || text.as_bytes()[at - 1] == b'\n';
    let (mut out, mut from) = (String::new(), 0);
    for (k, (tok, span)) in tokens.iter().enumerate() {
        if *tok != Tok::KwSealed {
            continue;
        }
        let rest = &tokens[k + 1..];
        let len = (rest.iter().position(|(_, s)| starts_a_line(s.start))).unwrap_or(rest.len());
        let decl = &rest[..len];
        assert_eq!(
            decl.last().map(|(t, _)| t),
            Some(&Tok::RBrack),
            "a Sub as written"
        );
        // the bracket that the last one closes, and the first ↦ in it: ψ holds neither
        let mut depth = 0;
        let open = (decl.iter())
            .rposition(|(t, _)| {
                depth += i32::from(*t == Tok::RBrack) - i32::from(*t == Tok::LBrack);
                depth == 0
            })
            .expect("the bracket is opened");
        let arrow =
            (decl[open..].iter().position(|(t, _)| *t == Tok::MapsTo)).expect("a face") + open;
        // (the first `Sub` is the declared type's own: level parameters hold none)
        let sub = (decl.iter().position(|(t, _)| *t == Tok::KwSub)).expect("a Sub as written");
        assert_eq!(decl[sub - 1].0, Tok::Colon, "a Sub as written");
        let (name, end) = (decl[0].1, decl[len - 1].1);
        out += &text[from..span.start];
        out += &text[name.start..decl[sub].1.start];
        out += text[decl[sub].1.end..decl[open].1.start].trim();
        let u = text[decl[arrow].1.end..end.start].trim();
        out += &format!("\n{} = {u}", &text[name.start..name.end]);
        from = end.end;
    }
    out + &text[from..]
}

/// Unsealing (`sealed.md`, "Nothing is assumed"): with the symbols' declarations left out, `⊤` for every symbol and the
/// definition `f : A = u` for every sealed constant, what was admitted is admitted, and by ordinary definitions alone.
#[test]
fn every_fixture_is_admitted_unsealed() {
    let mut seals = 0;
    for (name, text) in fixtures() {
        let sealed = loaded(&name, &text);
        let report = sealed.globals().trust_report();
        assert!(
            antt_elab::session::kernel::is_clean(&report),
            "{name}: {report:?}"
        );
        seals += seals_in(sealed.globals());
        let printed = sealed.print_all(antt_terms::StackBudget::UNLIMITED);
        let printed = printed.expect("printed");
        // (a declaration of a symbol is printed on a line of its own)
        let (declared, kept): (Vec<&str>, Vec<&str>) =
            printed.lines().partition(|l| l.starts_with("symbol "));
        let unsealed = seals_read_as_definitions(&symbols_read_as_true(&kept.join("\n")));
        assert!(
            !unsealed.contains('Υ') && !unsealed.contains("sealed"),
            "{name}:\n{unsealed}"
        );
        let open = loaded(&name, &unsealed);
        assert_eq!(
            open.items().len() + declared.len(),
            sealed.items().len(),
            "{name}"
        );
        let report = open.globals().trust_report();
        assert!(
            antt_elab::session::kernel::is_clean(&report),
            "{name}: {report:?}"
        );
        assert_eq!(seals_in(open.globals()), 0, "{name}");
    }
    assert!(seals >= 10, "only {seals} sealed constants were unsealed");
}

/// The symbols in `t`, and those in the face of each sealed constant that it mentions. With `assumed_only`, the
/// latter are left out.
fn symbols(g: &Globals, t: TmId, assumed_only: bool, out: &mut BTreeSet<DefId>) {
    let ts = g.terms();
    match ts.get(t) {
        Tm::CofSym(d) => drop(out.insert(d)),
        Tm::Def(c, _) if !assumed_only => {
            let def = g.def(c).expect("admitted");
            if let (DefBody::Sealed, Tm::SubTy(_, psi, _)) = (def.body, ts.get(def.ty)) {
                symbols(g, psi, false, out);
            }
        }
        _ => (ts.children(t).into_iter()).for_each(|c| symbols(g, c, assumed_only, out)),
    }
}

/// No body is read across a seal. Say that `d` stands behind a seal if some sealed constant's term is `d` or `d *`.
/// The check of an item that assumes no symbol at all reads the body of no such `d`, though it mentions the sealed
/// constants. So an edit to that body does not move the item's verdict. (In these fixtures such an item does not name
/// `d` at all. An item that named it outright could unfold it: it is an ordinary definition.)
#[test]
fn an_item_that_assumes_no_symbol_reads_no_body_behind_a_seal() {
    let (mut across, mut shut) = (0, 0);
    for (name, text) in fixtures() {
        let session = loaded(&name, &text);
        let g = session.globals();
        // (each with the symbols of that constant's face)
        let mut behind_a_seal: Vec<(DefId, BTreeSet<DefId>)> = Vec::new();
        let defs = g.defs().iter().flatten();
        for d in defs.filter(|d| d.body == DefBody::Sealed) {
            let Tm::SubTy(_, psi, u) = g.terms().get(d.ty) else {
                unreachable!("the shape rule")
            };
            let held = match g.terms().get(u) {
                Tm::App(f, _) => f,
                _ => u,
            };
            if let Tm::Def(held, _) = g.terms().get(held) {
                let mut face = BTreeSet::new();
                symbols(g, psi, false, &mut face);
                behind_a_seal.push((held, face));
            }
        }
        for timing in session.timings() {
            let Item::Def(id) = timing.item else { continue };
            let def = g.def(id).expect("an admitted item");
            let (mut assumed, mut mentioned) = (BTreeSet::new(), BTreeSet::new());
            for t in [Some(def.ty), def.body.term()].into_iter().flatten() {
                symbols(g, t, true, &mut assumed);
                symbols(g, t, false, &mut mentioned);
            }
            for (d, face) in &behind_a_seal {
                let read = timing
                    .bodies
                    .iter()
                    .any(|b| **b == *g.def(*d).expect("admitted").name);
                assert!(
                    !read || !assumed.is_empty(),
                    "{name}: {} reads {:?}",
                    timing.name,
                    timing.bodies
                );
                across += usize::from(read);
                shut += usize::from(!face.is_disjoint(&mentioned) && assumed.is_empty());
            }
        }
    }
    assert!(
        across > 0,
        "no item ever read a body behind a seal: the test saw nothing"
    );
    assert!(
        shut > 0,
        "no item mentioned a sealed constant and assumed nothing"
    );
}

/// `n` mentions of one function, nested: of an opaque `f`, or of the definition that holds its body.
fn mentions(opaque: bool, n: usize) -> String {
    let f = if opaque { "f" } else { "δf" };
    let chain = (0..n).fold(String::from("zero"), |inner, _| format!("{f} ({inner})"));
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nsymbol υf\n\nδf : ℕ → ℕ\nδf = λ n. suc n\n\n\
         sealed f : Sub (ℕ → ℕ) [Υ υf ↦ δf]\n\nnested : ℕ\nnested = {chain}\n\n\
         same : Path ℕ ({chain}) ({chain})\nsame = ⟨_⟩ {chain}\n"
    )
}

/// What a mention of an opaque definition costs the kernel: what a mention of a transparent one costs, to the step,
/// where nothing looks through either. The term carries nothing, and nothing is checked at a mention but the level
/// arguments (`sealed.md`, "A reference to a sealed constant"; compare the
/// form that wrote the `out_s` out: five times as much).
#[test]
fn a_mention_of_an_opaque_definition_costs_what_a_mention_of_a_transparent_one_costs() {
    antt_terms::with_large_stack(|stack| {
        let steps = |opaque: bool| {
            let mut session = core_session(stack);
            session
                .load(&mentions(opaque, 300))
                .expect("both are admitted");
            let of = |name: &str| {
                let row = session.timings().iter().find(|t| t.name == name);
                row.expect("an item of the text").steps
            };
            (of("nested"), of("same"))
        };
        let ((open, open_same), (shut, shut_same)) = (steps(false), steps(true));
        assert_eq!(open, shut, "typed");
        assert_eq!(open_same, shut_same, "typed and compared");
    });
}
