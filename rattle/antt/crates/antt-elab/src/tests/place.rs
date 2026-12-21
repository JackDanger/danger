// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A place that an error's words name is a part of them ([`Part::Place`]), with its range in the text.

use super::nm;
use crate::build::{Lhs, Node};
use crate::fmt::FmtScope;
use crate::message::{Message, Part, Place};
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::session::entry::{Declared, DeclaredKind, GuestScope};
use crate::session::{
    Cache, CheckOptions, DeclReport, LibraryChecked, MemoryModules, Status, check_modules,
};
use crate::span::{LineMap, Span};
use antt_terms::StackBudget;
use std::sync::Arc;

/// The places among the parts of `message`.
fn places(message: &Message) -> Vec<Place> {
    (message.found().iter())
        .chain(message.advice().unwrap_or_default())
        .filter_map(|part| match part {
            Part::Place(place) => Some(*place),
            _ => None,
        })
        .collect()
}

/// What stands in `text` at each place of `message`. Asserts that each place is a range of `text`, and
/// that antt prints it as the line and column where that range starts.
#[track_caller]
fn read_in<'t>(message: &Message, text: &'t str) -> Vec<&'t str> {
    let lines = LineMap::new(text);
    (places(message).into_iter())
        .map(|place| {
            let at = place.at();
            assert!(at.holds_in(text), "{at:?} is no range of the text");
            let (line, column) = lines.line_col(text, at.start);
            assert_eq!(
                Part::Place(place).print().into_text(),
                format!("{line}:{column}")
            );
            at.text(text)
        })
        .collect()
}

/// Whether `words` write out a line and a column, as `3:5`.
fn write_out_a_place(words: &str) -> bool {
    (words.as_bytes().windows(3))
        .any(|w| w[0].is_ascii_digit() && w[1] == b':' && w[2].is_ascii_digit())
}

fn syntax_error(src: &str) -> crate::error::SyntaxError {
    match crate::parse_file(src, StackBudget::UNLIMITED) {
        Ok(_) => panic!("it parses: {src}"),
        Err(e) => e,
    }
}

#[test]
fn the_lexer_the_layout_pass_and_the_parser_name_a_place_by_a_part() {
    for (src, says, at) in [
        (
            "f = (a b",
            "the `(` at 1:5 is never closed (reached end of file)",
            "(",
        ),
        (
            "f (s as) = as",
            "expected `)` to close the `(` at 1:3, found ",
            "(",
        ),
        (
            "f = record { x = do a ; b ; y = c }",
            " (note: the `;` at 1:23 is the record's: ",
            ";",
        ),
        (
            "f = g (h [ z ↦ k\n) ]",
            ", but the `[` opened at 1:10 is still open; indent it past column 1 ",
            "[",
        ),
        (
            "mod _ (B : T) where\n  mod _ (A : T)\n    k : A\n",
            " under the header at 2:3 as a member would be, ",
            "mod",
        ),
        (
            "from M use syntax ⟦◌⟧\nfrom N use syntax ⟦◌⟧\n",
            "`⟦` already opens the syntax imported at 1:19; import this one ",
            "⟦◌⟧",
        ),
        ("f = λ_. t", " (note: at 1:5, `λ_` is one name; ", "λ_"),
    ] {
        let e = syntax_error(src);
        let words = e.message.to_string();
        assert!(words.contains(says), "{src}: {words}");
        assert_eq!(read_in(&e.message, src), [at], "{src}: {words}");
        let written_out = (e.message.found().iter())
            .filter(|part| !matches!(part, Part::Place(_)))
            .find(|part| write_out_a_place(&part.print()));
        assert_eq!(written_out, None, "{src}");
    }
}

fn options(stack: StackBudget, cache: Option<std::path::PathBuf>) -> CheckOptions {
    CheckOptions {
        cache: cache.map(|dir| Cache { dir, threads: 0 }),
        ..CheckOptions::on(stack)
    }
}

/// An importer's report quotes the error that stopped the import. The place in the quotation lies in
/// the import's text, so the quotation spells it out in words and holds no `Place` part.
#[test]
fn a_place_is_a_range_of_the_text_of_the_module_whose_report_holds_the_error() {
    let bad = "\n\npub x : Type 1\nx = (Type 0\n";
    let files = [("Bad", bad), ("Top", "from Bad use x\n")]
        .iter()
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .collect();
    let c = antt_terms::with_large_stack(move |stack| {
        let roots = ["Top".to_string()];
        check_modules(&roots, &mut MemoryModules(files), options(stack, None)).expect("opens")
    });
    let stopped = |name: &str| {
        let m = c.module(name).expect("reported");
        (m.stopped.as_ref().expect("stopped"), &*m.src)
    };
    let (e, text) = stopped("Bad");
    assert_eq!((read_in(&e.message, text), text), (vec!["("], bad));
    let (e, _) = stopped("Top");
    let words = e.words();
    assert!(
        words.contains("`Bad`") && words.contains("the `(` at 4:5 is never closed"),
        "{words}"
    );
    assert_eq!(places(&e.message), []);
}

/// A plug-in with one module, `Toy.M`, which it fills from a text of its own. A line
/// `name : { type } = { term }` of the text declares a name, and antt reads the type and the term where
/// they stand. Any other line is skipped. A type that antt refuses stops the module. The module
/// exports the syntax `⟦◌⟧`, whose body is an antt term.
struct Lines {
    text: String,
    /// what [`Filling::term`] refused
    refused: crate::tests::cells::RefCell<Vec<Refusal>>,
}

impl Plugin for Lines {
    fn root(&self) -> &str {
        "Toy"
    }
    fn describe(&self) -> String {
        "a toy that reads lines".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(["Toy.M"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        if name != "Toy.M" {
            return Err(format!("the toy has no module `{name}`"));
        }
        Ok(PluginModule {
            built: Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    self.text.clone(),
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: Vec::new(),
                ..BuiltModule::default()
            }),
            syntax: vec!["⟦◌⟧".into()],
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let body = at.body.text(at.written).trim();
        match body.strip_prefix("local ") {
            Some("before") => cx.local(&nm("x"), Span::new(0, 3)).map(|_| unreachable!()),
            Some(name) => (cx.local(&nm(name), at.body)?)
                .ok_or_else(|| Refusal::new(at.whole, "no such variable")),
            None => cx.term(at.body),
        }
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "the toy formats nothing"))
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let scope = GuestScope::default();
        let mut line_at = 0;
        for line in m.written(0).split_inclusive('\n') {
            let name_at = line_at;
            line_at += line.len();
            let Some((name, rest)) = line.split_once(" : { ") else {
                continue;
            };
            let (ty, rest) = rest.split_once(" } = { ").expect("a type, then a term");
            let term = rest
                .trim_end()
                .strip_suffix(" }")
                .expect("a term in braces");
            let ty_at = name_at + name.len() + " : { ".len();
            let term_at = ty_at + ty.len() + " } = { ".len();
            let mut g = m.builder().group(&[], &[]);
            let f = names.name(&nm(name), Span::new(name_at, name_at + name.len()))?;
            let ty = m.term(
                &mut names,
                &mut g,
                Span::new(ty_at, ty_at + ty.len()),
                &scope,
            )?;
            let term_at = Span::new(term_at, term_at + term.len());
            match m.term(&mut names, &mut g, term_at, &scope) {
                Ok(term) => {
                    g.clause(Lhs::Alias, term, Vec::new(), names.span(f));
                    m.submit(&names, &g.function(f, ty).expect("closes"));
                }
                Err(refusal) => {
                    self.refused.borrow_mut().push(refusal.clone());
                    let declared = Declared {
                        name: f,
                        kind: DeclaredKind::Def,
                        private: false,
                        fixity: None,
                    };
                    m.submit_refused(&names, &[declared], refusal.into());
                }
            }
        }
        Ok(())
    }
}

const GOOD_AND_BAD: &str = "good : { Type 1 } = { Type 0 }\nbad : { Type 1 } = { (Type 0 }\n";

const LIB: &str = "from Toy.M use good\n\nabbrev pub x : Type 1\nx = good\n";

/// The module `Lib`, whose text is `lib`, checked with `Toy.M` filled from `text`, over the cache
/// directory `cache` if one is given; and what [`Filling::term`] refused.
fn filled(
    text: &str,
    lib: &str,
    cache: Option<&std::path::Path>,
) -> (LibraryChecked, Vec<Refusal>) {
    let (text, lib) = (text.to_string(), lib.to_string());
    let cache = cache.map(std::path::Path::to_path_buf);
    antt_terms::with_large_stack(move |stack| {
        let toy = Arc::new(Lines {
            text,
            refused: Default::default(),
        });
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one");
        let files = [("Lib".to_string(), lib)].into_iter().collect();
        let mut resolve = WithPlugins::new(Box::new(MemoryModules(files)), plugins)
            .expect("each root is a library");
        let c = check_modules(&["Lib".to_string()], &mut resolve, options(stack, cache))
            .expect("opens");
        (c, toy.refused.take())
    })
}

/// The report of `name` in `module`, and the module's text.
fn declared<'c>(c: &'c LibraryChecked, module: &str, name: &str) -> (&'c DeclReport, &'c str) {
    let m = c.module(module).expect("reported");
    let d = m.decls.iter().find(|d| d.name == name).expect("declared");
    (d, &m.src)
}

/// antt's refusal of a term goes to the plug-in, which hands it back for the module's report.
#[test]
fn a_place_goes_through_a_plugin_as_a_range_of_the_text_that_it_fills_from() {
    let text = format!("a line of the front end's own\n{GOOD_AND_BAD}");
    let (c, refused) = filled(&text, LIB, None);
    let [refusal] = &refused[..] else {
        panic!("{refused:?}")
    };
    assert_eq!(read_in(&refusal.message, &text), ["("]);
    let (bad, src) = declared(&c, "Toy.M", "bad");
    assert_eq!((bad.status, src), (Status::Rejected, text.as_str()));
    assert_eq!(read_in(&bad.errors[0].message, src), ["("]);
    let words = bad.errors[0].words();
    assert!(
        words.starts_with("the `(` at 3:22 is never closed"),
        "{words}"
    );
}

/// A refusal that the plug-in returns from [`Plugin::fill`] stops the module.
#[test]
fn a_place_goes_through_a_plugin_that_stops_its_module() {
    let text = "\nworse : { (Type 1 } = { Type 0 }\n";
    let (c, _) = filled(text, LIB, None);
    let m = c.module("Toy.M").expect("reported");
    let stopped = m.stopped.as_ref().expect("stopped");
    assert_eq!(read_in(&stopped.message, &m.src), ["("]);
}

/// A term in a use of the plug-in's syntax, which the plug-in has antt read ([`Scope::term`]), stands in
/// the text of the module that uses the syntax.
#[test]
fn a_place_in_a_use_of_syntax_is_a_range_of_the_text_that_the_use_stands_in() {
    let lib = "from Toy.M use syntax ⟦◌⟧\n\nabbrev pub y : Type 1\ny = ⟦ (Type 0 ⟧\n";
    let (c, _) = filled(GOOD_AND_BAD, lib, None);
    let (y, src) = declared(&c, "Lib", "y");
    assert_eq!((y.status, src), (Status::Rejected, lib));
    assert_eq!(read_in(&y.errors[0].message, src), ["("]);
}

/// A plug-in takes a variable of the text by its name: the nearest, also one that the text must escape; and nothing else that the name may mean.
#[test]
fn a_plugin_takes_a_variable_by_its_name() {
    let lib = |name: &str| {
        format!(
            "from Toy.M use good, syntax ⟦◌⟧\n\nabbrev pub f : good → Type 2 → Type 1 → Type 2\nf x a_b = λ x. ⟦ local {name} ⟧\n"
        )
    };
    let status = |name| {
        let (c, _) = filled(GOOD_AND_BAD, &lib(name), None);
        let (f, _) = declared(&c, "Lib", "f");
        (f.status, f.errors.first().map(|e| e.words().into_owned()))
    };
    assert_eq!(status("a_b"), (Status::Admitted, None));
    let (_, nearest) = status("x");
    assert!(nearest.is_some_and(|said| said.contains("Type 1")));
    let (_, elsewhere) = status("before");
    assert!(elsewhere.is_some_and(|said| said.contains("outside")));
    let (_, no_variable) = status("good");
    assert!(no_variable.is_some_and(|said| said.contains("no such variable")));
}

/// No record in the cache holds an error, so an error's words are made anew in each run. Here lines
/// are put in above two groups: one is installed from its record, and the other has the error.
#[test]
fn after_a_group_has_moved_its_errors_places_are_ranges_of_the_new_text() {
    let dir = std::env::temp_dir().join(format!("antt-place-moved-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let above = "two lines\nput in above\n";
    let run = |text: &str| {
        let (c, _) = filled(text, LIB, Some(&dir));
        let (bad, src) = declared(&c, "Toy.M", "bad");
        assert_eq!(src, text);
        assert_eq!(read_in(&bad.errors[0].message, src), ["("]);
        let place = places(&bad.errors[0].message)[0];
        let reused = declared(&c, "Toy.M", "good").0.reused;
        (
            place.at().start as usize,
            Part::Place(place).print().into_text(),
            reused,
        )
    };
    let (at, spelled, reused) = run(GOOD_AND_BAD);
    assert_eq!((spelled.as_str(), reused), ("2:22", false));
    assert_eq!(
        run(&format!("{above}{GOOD_AND_BAD}")),
        (at + above.len(), "4:22".to_string(), true)
    );
    let _ = std::fs::remove_dir_all(&dir);
}
