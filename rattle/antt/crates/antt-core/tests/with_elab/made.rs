// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The maker of `built-in/`, and what holds `src/built_in.rs` to the elaborator.

use super::*;
use antt_elab::session::kernel::judged;
use antt_terms::globals::DataName;
use antt_text::names::text_name;
use antt_text::session::{print_items, with_what_they_mention};

const HEAD: &str = "-- Made by tests/with_elab/made.rs from the elaborator's terms. Do not edit.\n\n\
    -- First, what native code is bound to, and what that mentions. That native code computes as these items do is trusted.\n\n";
const REST: &str = "-- The rest. Native code is bound to none of it.\n\n";

/// A check of a project that names each module of each extension.
fn elaborated(folder: &str, stack: StackBudget) -> LibraryChecked {
    let modules = (antt_native::ALL.iter())
        .flat_map(|it| it.module().into_iter().chain(it.children().iter().copied()))
        // (a module's core text is no module)
        .filter(|it| !it.name.ends_with(".core"));
    let lines =
        (modules.clone().enumerate()).map(|(k, it)| format!("pub use {} as m{k}\n", it.name));
    let dir = Scratch::new(folder);
    dir.put("antt-project.json", "{\"name\": \"b\"}");
    dir.put("src/Lib.antt", String::from_iter(lines));
    let checked = check(&dir.0, None, stack);
    assert!(antt_elab::session::Verdict::of_file(&[], None, &checked.modules).builds());
    for module in modules.map(|it| it.name).chain(["Prim.Axiom"]) {
        let (g, under) = (&checked.globals, format!("{module}."));
        let mut names = g.item_refs().filter_map(|it| item_name(g, it));
        assert!(
            names.any(|it| it.starts_with(&under)),
            "{module} has no item"
        );
    }
    checked
}

/// `line`, broken at spaces to fit 120 columns where it can. What a bracket holds stays on one line if it fits, and is indented by its depth if not.
fn laid_out(line: &str) -> String {
    let first = line.len() - line.trim_start().len();
    // (each word, with the depth of brackets before it and after it; `\nat 5` and `λ x y.` are one word each)
    let (mut words, mut from, mut depth, mut quoted) = (Vec::new(), first, (0, 0), false);
    let is_whole = |it: &str| match it.trim_start_matches('(').chars().next() {
        Some('\\') => it.contains(' '),
        Some('λ') => it.ends_with('.'),
        _ => true,
    };
    for (at, c) in line.char_indices().skip(first).chain([(line.len(), ' ')]) {
        match c {
            '"' => quoted = !quoted,
            '(' | '[' | '{' if !quoted => depth.1 += 1,
            ')' | ']' | '}' if !quoted => depth.1 -= 1,
            ' ' if !quoted && is_whole(&line[from..at]) => {
                words.push((&line[from..at], depth));
                (from, depth.0) = (at + 1, depth.1);
            }
            _ => {}
        }
    }
    let width = |it: &[(&str, _)]| it.iter().map(|it| it.0.chars().count() + 1).sum::<usize>();
    let (mut out, mut column, mut at) = (" ".repeat(first), first, 0);
    while at < words.len() {
        let depth = words[at].1.0;
        let closed = words[at..].iter().position(|it| it.1.1 <= depth);
        let group = &words[at..=at + closed.expect("brackets are closed")];
        let after_in = at > 0 && words[at - 1].0 == "in" && width(&words) > 120;
        if at > 0 && (after_in || column + width(group) > 120) {
            column = first + 2 + 2 * depth;
            out += &format!("\n{}", " ".repeat(column));
        } else if at > 0 {
            out.push(' ');
        }
        let fits = column + width(group) <= 120;
        let taken = &group[..if fits { group.len() } else { 1 }];
        out += &Vec::from_iter(taken.iter().map(|it| it.0)).join(" ");
        (column, at) = (column + width(taken), at + taken.len());
    }
    out + "\n"
}

/// The text of each file of `built-in/`.
fn texts(g: &Globals, stack: StackBudget) -> Vec<(&'static str, String)> {
    let is_the_kernels = |it: &ItemRef| matches!(*it, ItemRef::Def(d) if g.is_prelude(d));
    let all = Vec::from_iter(g.item_refs().filter(|it| !is_the_kernels(it)));
    let all = with_what_they_mention(g, &all, &|_| true, &|_| None);
    let mut bound = Vec::new();
    for scalar in antt_native::ALL.iter().filter_map(|it| it.scalar()) {
        let Some(DataName::Sort(sort)) = g.lookup_data(scalar.sort()) else {
            panic!("no data type {}", scalar.sort());
        };
        bound.push(ItemRef::Data(sort.data));
        bound.extend((scalar.ops().iter()).map(|it| ItemRef::Def(g.lookup(it).expect("held"))));
    }
    let bound = with_what_they_mention(g, &bound, &|_| true, &|_| None);
    let modules = (antt_native::ALL.iter()).filter_map(|it| Some((it.name(), it.module()?.name)));
    let files = Vec::from_iter([("prim", "Prim")].into_iter().chain(modules));
    let is_under = |it: &ItemRef, module: &str| {
        let name = item_name(g, *it).expect("held");
        (name.strip_prefix(module)).is_some_and(|it| it.starts_with('.'))
    };
    let file_of = |it: &ItemRef| files.iter().rposition(|file| is_under(it, file.1));
    // (antt-native's core text of the item's module)
    let shipped = |it: &ItemRef| {
        let mut children = antt_native::ALL.iter().flat_map(|it| it.children());
        children.find(|c| (c.name.strip_suffix(".core")).is_some_and(|of| is_under(it, of)))
    };
    let text = |k| {
        let items = all.iter().copied().filter(|it| file_of(it) == Some(k));
        let (last, items): (Vec<_>, Vec<_>) = items.partition(|it| shipped(it).is_some());
        let name = |it: &ItemRef| text_name(item_name(g, *it).expect("held"));
        let is_derived = |it: &ItemRef| !shipped(it).expect("it is").source.contains(&*name(it));
        let last = Vec::from_iter(last.into_iter().filter(is_derived));
        let (first, rest): (Vec<_>, Vec<_>) = items.into_iter().partition(|it| bound.contains(it));
        let [first, rest, last] =
            [first, rest, last].map(|it| print_items(g, &it, stack).expect("printed"));
        let line = if last.is_empty() {
            ""
        } else {
            built_in::SHIPPED
        };
        let text = format!("{HEAD}{first}{REST}{rest}{line}\n{last}");
        let text = text.trim_end();
        String::from_iter(text.lines().map(|it| match it.starts_with("--") {
            true => format!("{it}\n"),
            false => laid_out(it),
        }))
    };
    Vec::from_iter(files.iter().enumerate().map(|(k, it)| (it.0, text(k))))
}

#[test]
fn the_built_in_items_are_the_elaborators() {
    antt_terms::with_large_stack(|stack| {
        let made = elaborated("built-in", stack).globals;
        for (file, text) in texts(&made, stack) {
            let at = format!("{}/built-in/{file}.core.antt", env!("CARGO_MANIFEST_DIR"));
            let held = std::fs::read_to_string(&at).expect("it is there");
            // (the lines on the file's license stay as they are)
            let (license, below) = held.split_at(held.find(HEAD).expect("it has its head"));
            assert!(
                license
                    .lines()
                    .all(|it| it.is_empty() || it.starts_with("-- "))
            );
            if std::env::var_os("ANTT_WRITE_BUILT_IN").is_some() {
                std::fs::write(at, format!("{license}{text}")).expect("it is written");
                continue;
            }
            assert!(
                text == below,
                "{at} is not what the elaborator makes of its source. To write it anew: ANTT_WRITE_BUILT_IN=1 cargo test -p antt-core built_in"
            );
        }
        if std::env::var_os("ANTT_WRITE_BUILT_IN").is_some() {
            return;
        }
        let mut read = judged(Globals::on(stack).with_natives(made.natives()));
        built_in::load(&mut read, &antt_text::Pool::new(0)).expect("it is checked");
        assert_eq!(hashes(&read), hashes(&made));
    });
}

fn under_each_kernel(stack: StackBudget) -> [Globals; 2] {
    let proved = Box::new(antt_core::Far(antt_proved::Kernel::open()));
    let proved = antt_text::door::client::Client::of(proved).whole();
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let fresh = || Globals::on(stack);
    [judged(fresh()), fresh().before(grant, proved)]
}

/// Each kernel has its own text of them, and goes by that.
#[test]
fn the_kernels_have_the_built_in_definitions_as_the_session_writes_them() {
    use antt_terms::level::{Level, LevelParam};
    use antt_terms::{globals::Statement, syntax::Tm};
    antt_terms::with_large_stack(|stack| {
        for g in under_each_kernel(stack) {
            for name in antt_terms::prelude::NAMES {
                let (d, ts) = (g.lookup(name).expect("built in"), g.terms());
                let own = ts.level_args(&[ts.level(Level::param(LevelParam(0), 0))]);
                let (a, def) = (ts.add(Tm::Def(d, own)), g.def(d).expect("built in"));
                let (ty, b) = (def.ty, def.body.term().expect("a body"));
                let said = g.judge(&["α"], Statement::Equal { ty, a, b });
                assert!(said.expect(name).is_some(), "{name}");
            }
        }
    });
}

/// A session takes them unchecked.
#[test]
fn the_kernels_type_all_built_in_definitions() {
    use antt_terms::{globals::Statement, prelude::BUILT_IN, syntax::DefId};
    antt_terms::with_large_stack(|stack| {
        for g in under_each_kernel(stack) {
            for def in (0..BUILT_IN).map(|d| g.def(DefId(d)).expect("built in")) {
                let (ty, tm) = (def.ty, def.body.term().expect("a body"));
                let levels = Vec::from_iter(def.level_names.iter().map(|it| &**it));
                let said = g.judge(&levels, Statement::Holds { ty, tm });
                assert!(said.expect(&def.name).is_some(), "{}", def.name);
            }
        }
    });
}

#[test]
fn the_format_is_the_elaborators() {
    let keys = antt_elab::artifact::LINE_KEYS.map(|it| it.0);
    let of_a_file = |it: &&str| !["antt-source-only", "why"].contains(it);
    let keys = Vec::from_iter(keys.into_iter().filter(of_a_file)).join(" ");
    assert_eq!(
        (built_in::FORMAT, built_in::LINE_KEYS),
        (antt_elab::artifact::FORMAT, &*keys),
        "the format of checked files has moved: hold `head` in src/files.rs against the new one, then renew these two constants in src/built_in.rs"
    );
}
