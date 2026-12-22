// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sessions that no core fixture makes: an assumed definition, items on trust, a native literal.

mod common;

use antt_elab::session::kernel::{core_session, judged};
use antt_export::stream;
use antt_terms::level::Level;
use antt_terms::syntax::{Lit, Tm};
use antt_text::hash::Sha256;

const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

two : ℕ
two = suc (suc zero)
";

/// How many items every session begins with: the kernel's prelude.
fn prelude() -> usize {
    antt_export::lister::list(&antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED)).len()
}

/// A definition admitted by its type alone: the session is not clean, the item's admission is 2, and
/// its body's message is the fixed string, which hashes to `antt_text::digest`'s digest.
///
/// This fails if the session's byte or the admission's is a constant, if 2 and 3 are exchanged, or
/// if the assumed body's message is not the kernel's.
#[test]
fn an_assumed_definition_is_said_to_be_one() {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load(TEXT).expect("admitted");
    let mut g = s.into_globals();
    let ty = g.terms().add(Tm::Type(g.terms().level(Level::constant(0))));
    g.add_assumed_definition("axiom", &[], ty).expect("a type");
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    assert!(!read.clean);
    let mut expected = vec![1; prelude() + 2];
    expected.push(2);
    assert_eq!(read.admissions, expected);
    assert_eq!(read.names.last().map(String::as_str), Some("axiom"));
}

/// Items taken on trust: the session is not clean and each one's admission is 3; the prelude's stay 1.
#[test]
fn items_on_trust_are_said_to_be() {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    s.load_trusted(TEXT, grant).expect("in scope");
    let g = s.into_globals();
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    assert!(!read.clean);
    let mut expected = vec![1; prelude()];
    expected.extend([3, 3]);
    assert_eq!(read.admissions, expected);
}

#[derive(Debug)]
struct AnExtension;
impl antt_terms::native::NativeExtension for AnExtension {
    fn name(&self) -> &'static str {
        "an-extension"
    }
    fn summary(&self) -> &'static str {
        "for these tests"
    }
}
static EXTENSIONS: &[antt_terms::native::ExtensionRef] = &[&AnExtension];

/// A session with a native extension enabled is not clean, whatever it holds.
#[test]
fn a_session_with_an_extension_enabled_is_not_clean() {
    let registry = antt_terms::native::NativeRegistry::new(EXTENSIONS);
    let set = registry.select("an-extension").expect("registered");
    let g = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED).with_natives(set);
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    assert!(!read.clean);
    assert_eq!(read.admissions, vec![1; prelude()]);
}

/// A native literal's record, which no fixture of the core format holds: the stream of a literal, and
/// of a term that holds two, hashes as the kernel's public hash of a term does.
///
/// This fails if the literal's tag, or the order or framing of its two fields, is not the kernel's.
#[test]
fn a_native_literal_is_written_as_the_kernel_hashes_it() {
    /// Names for a term that refers to nothing but an extension.
    struct OnlyExtensions;
    impl antt_text::digest::RefNames for OnlyExtensions {
        fn def_name(&self, _: antt_terms::syntax::DefId) -> std::sync::Arc<str> {
            unreachable!()
        }
        fn sort_name(&self, _: antt_terms::syntax::SortRef) -> std::sync::Arc<str> {
            unreachable!()
        }
        fn con_key(
            &self,
            _: antt_terms::syntax::ConRef,
        ) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
            unreachable!()
        }
        fn record_name(&self, _: antt_terms::syntax::RecordId) -> std::sync::Arc<str> {
            unreachable!()
        }
        fn ext_name(&self, _: antt_terms::native::ExtIx) -> &'static str {
            "an extension"
        }
    }
    let g = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
    let ts = g.terms();
    let registry = antt_terms::native::NativeRegistry::new(EXTENSIONS);
    let (ext, _) = registry.get("an-extension").expect("registered");
    let lit = |bytes: &[u8]| {
        let (id, _) = ts.lit(Lit {
            ext,
            bytes: bytes.into(),
        });
        ts.add(Tm::Lit(id))
    };
    let (a, b) = (lit(b"\x01\x02\x03"), lit(b""));
    for t in [a, b, ts.add(Tm::App(a, b))] {
        let mut m = Vec::new();
        stream::root(ts, &OnlyExtensions, t, &mut m);
        let mut h = Sha256::new();
        h.update(&m);
        assert_eq!(
            h.finish(),
            antt_text::digest::hash_term(ts, &OnlyExtensions, t)
        );
    }
}

/// A whole file of a session in which an ADMITTED item holds a literal: `u = g 3`, with `3` a literal of
/// the sort `M`, which `u`'s streams do not name. The reader takes the file; the session is not
/// clean; every item is checked; and `u` mentions `M`'s declaration all the same.
///
/// This fails if the literal's record in an item's message is not the kernel's, or if the hidden
/// mention that the document speaks of is no longer there.
#[test]
fn an_admitted_item_with_a_literal_mentions_the_literals_sort() {
    use antt_terms::globals::DataName;
    const M: &str = antt_native::nat::SORT;
    let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
    let set = registry.select("nat").expect("registered");
    let (nat, _) = registry.get("nat").expect("registered");
    let globals = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED).with_natives(set);
    let mut s = antt_text::Session::with_globals(judged(globals));
    s.load(&format!(
        "data \"{M}\" : Type 0 where\n  zero : \"{M}\"\n  suc : \"{M}\" → \"{M}\"\n\n\
         data U : Type 0 where\n  tt : U\n\ng : \"{M}\" → U\ng = λ _. tt\n"
    ))
    .expect("admitted");
    let mut g = s.into_globals();
    let sort = |g: &antt_terms::Globals, name: &str| match g.lookup_data(name) {
        Some(DataName::Sort(s)) => s,
        _ => panic!("{name} is a sort"),
    };
    let (m, u) = (sort(&g, M), sort(&g, "U"));
    g.bind_native_literals(nat, m).expect("bound");
    let function = g.lookup("g").expect("admitted");
    let (ty, body) = {
        let ts = g.terms();
        let none = ts.level_args(&[]);
        let (three, _) = ts.lit(Lit {
            ext: nat,
            bytes: vec![3].into(),
        });
        let (f, a) = (ts.add(Tm::Def(function, none)), ts.add(Tm::Lit(three)));
        (ts.add(Tm::DataTy(u, none)), ts.add(Tm::App(f, a)))
    };
    let item = g.add_definition("u", &[], ty, body).expect("checked");
    let read = common::reader::read(&common::written(&g), "a build", "a test");
    assert!(!read.clean && read.admissions.iter().all(|&a| a == 1));
    assert_eq!(read.names.last().map(String::as_str), Some("u"));
    let of_m = read.names.iter().position(|n| n == M).expect("listed") as u32;
    assert!(
        read.mentions.last().expect("u").contains(&of_m),
        "the file's mentions lack M"
    );
    let mentions = &g.def(item).expect("admitted").mentions;
    assert!(
        mentions.contains(&antt_terms::globals::ItemRef::Data(m.data)),
        "{mentions:?}"
    );
    // (a part names the sort too, and its header the extension)
    let (whole, mut part) = ([antt_terms::globals::ItemRef::Def(item)], Vec::new());
    (antt_export::part::Part::of(&g, &whole, &|_| false).expect("it has its body"))
        .write(&common::HEADER, &|_| Vec::new(), &mut part)
        .expect("written");
    let operations =
        (antt_native::nat::OPS.iter()).map(|it| format!("\nnative nat operation {it}"));
    let operations = String::from_iter(operations);
    let said = &format!("a test\nnative nat\nnative nat type {M}{operations}");
    let part = common::reader::read_a_part(&part, "a build", said);
    assert_eq!(part.names, [M, "U", "g", "u"]);
}
