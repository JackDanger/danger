// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt-core as a program, on core texts and on checked files that are written here from core text. These tests use no elaborator; tests/with_elab holds the program to it.

#[path = "../../src/built_in.rs"]
#[expect(dead_code)]
mod built_in;
#[path = "../common/mod.rs"]
mod common;
mod forged;
mod honest;
mod literals;
mod mixed;
mod shown;

use antt_terms::globals::ItemRef;
use antt_terms::native::NativeRegistry;
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Globals, StackBudget};
use antt_text::binary::{NodeLists, Source, encode_with};
use antt_text::door::client::Client;
use antt_text::{Item, Pool, Session};
use common::*;

/// What a body holds after its items. The program reads none of it, and the digest leaves out what the module shows.
const DIRECTORY: &[u8] = b"dd";
const SHOWS: &[u8] = b"sss";
const READS: &[u8] = b"rrrr";

#[derive(Clone, Copy, PartialEq)]
enum Written {
    Alone,
    OverTheBuiltIn,
    /// as in a part
    WithNoBodies,
}

fn session(how: Written, stack: StackBudget) -> Globals {
    let natives = NativeRegistry::new(antt_native::ALL).select("nat,char,string");
    let g = Globals::on(stack).with_natives(natives.expect("they are there"));
    let judge = Client::of(Box::new(antt_core::Far(antt_judge::Kernel::open())));
    let g = g.before(TrustedAdmission::granted_by_the_user(), judge);
    let mut g = Session::with_globals(g).into_globals();
    if how == Written::OverTheBuiltIn {
        built_in::load(&mut g, &Pool::new(0)).expect("it is checked");
    }
    g
}

/// A checked file for each module: its name, a core text over those before it, whose items are taken on trust, and more lines for its head.
fn written(modules: &[[&str; 3]], how: Written) -> Vec<Vec<u8>> {
    let modules = Vec::from_iter(modules.iter().map(|it| it.map(String::from)));
    antt_terms::with_large_stack(move |stack| {
        let mut g = session(how, stack);
        Vec::from_iter(modules.iter().map(|[module, text, lines]| {
            let mut s = Session::on_globals(&mut g);
            let grant = TrustedAdmission::granted_by_the_user();
            s.load_trusted(text, grant).expect("it is read");
            let items = Vec::from_iter(s.items().iter().map(|it| match *it {
                Item::Def(d) => ItemRef::Def(d),
                Item::Data(d) => ItemRef::Data(d),
                Item::Record(r) => ItemRef::Record(r),
            }));
            let left_out = items.iter().filter_map(|it| match *it {
                ItemRef::Def(d) if how == Written::WithNoBodies => Some((d, Vec::new())),
                _ => None,
            });
            let lists = NodeLists::leaving_out(std::sync::Arc::new(left_out.collect()));
            let from = Source::of(s.globals());
            let body = encode_with(&lists, from, &items, &|x| s.data_sig(x).cloned());
            sealed(module, items.len(), &body.expect("it is written"), lines)
        }))
    })
}

/// The file of `module` with these items. `lines` may say `holes`, `part` or `reads incomplete`.
fn sealed(module: &str, count: usize, items: &[u8], lines: &str) -> Vec<u8> {
    let unless = |word, line: &'static str| if lines.contains(word) { "" } else { line };
    let (holes, directory) = (
        unless("holes", "--@ holes []\n"),
        unless("part", "--@ directory 2\n"),
    );
    let reads = unless("reads", "--@ reads complete 1 4\n");
    let if_stated = |line: &str, bytes| if line.is_empty() { &[][..] } else { bytes };
    let sections = [
        if_stated(directory, DIRECTORY),
        SHOWS,
        if_stated(reads, READS),
    ];
    let body = [items, &sections.concat()].concat();
    let head = format!(
        "--@ antt-checked {}\n--@ module {module}\n{lines}{holes}--@ shows 3\n{reads}--@ items {count}\n{directory}--@ digest -\n--@ body {}\n",
        built_in::FORMAT,
        body.len()
    );
    resealed(&[head.as_bytes(), &body].concat())
}

fn place(of: &str, bytes: &[u8]) -> Option<usize> {
    bytes.windows(of.len()).rposition(|it| it == of.as_bytes())
}

/// A file of [`sealed`] with its digest made anew.
fn resealed(bytes: &[u8]) -> Vec<u8> {
    let (head, rest) = bytes.split_at(place("--@ digest ", bytes).expect("it has one"));
    let rest = &rest[place("\n--@ body ", rest).expect("it has one") + 1..];
    let reads = place("--@ reads complete", head).map_or(0, |_| READS.len());
    let (before, reads) = rest.split_at(rest.len() - reads);
    let mut sum = antt_text::checksum::Xxh64::new();
    for it in [head, &before[..before.len() - SHOWS.len()], reads] {
        sum.update(it);
    }
    let digest = format!("--@ digest xxh64:{:016x}\n", sum.finish());
    [head, digest.as_bytes(), rest].concat()
}

impl Scratch {
    /// The folder `into`, with a file `M.oantt` for each module `M` ([`written`]).
    fn checked(&self, into: &str, modules: &[[&str; 3]]) -> String {
        for (it, bytes) in modules
            .iter()
            .zip(written(modules, Written::OverTheBuiltIn))
        {
            self.put(&format!("{into}/{}.oantt", it[0]), bytes);
        }
        self.at(into)
    }
}

/// An `ar` archive of these members.
fn archive(members: &[(&str, &[u8])]) -> Vec<u8> {
    let mut all = b"!<arch>\n".to_vec();
    for (name, bytes) in members {
        all.extend(format!("{name:<48}{:<10}`\n", bytes.len()).bytes());
        all.extend(*bytes);
        all.extend(b"\n".iter().take(bytes.len() % 2));
    }
    all
}
