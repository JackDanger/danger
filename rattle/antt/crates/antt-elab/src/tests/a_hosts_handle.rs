// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a host gives antt only to have it back. Its own name for a refusal of its own comes back on the report's error ([`Refusal::with`]). And the modules
//! that its import lines name are listed among those that the reading of names led to ([`crate::session::ModuleReport::walked`]). Beside these: what it is told of the modules that a
//! header's `use` paths begin with, and the makers of what it hands over.

use super::nm;
use crate::build::{Level, Lhs, Node};
use crate::elab::error::ElabError;
use crate::fmt::FmtScope;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, BuiltUse, Filling, LexScope, Opening, Plugin, PluginModule,
    Plugins, Refusal, Scope, StatedAt, Stretch, WithPlugins,
};
use crate::scope::{Led, ScopeErrorKind, Walked};
use crate::session::entry::{
    Declared, DeclaredKind, Entry, GuestScope, GuestUse, ImportLine, UseLine,
};
use crate::session::{
    CheckOptions, Child, DeclReport, LibraryChecked, MemoryModules, Status, check_modules,
};
use crate::span::{Handle, Span};
use std::sync::Arc;

const STOPS: Handle = Handle(70);
const REFUSES: Handle = Handle(71);
const BEGUN: Handle = Handle(72);
const PASSES_ON: Handle = Handle(73);
const NOT_CHECKED: Handle = Handle(74);
const BUILDS: Handle = Handle(80);
const OUTSIDE: Handle = Handle(81);
const ENDS: Handle = Handle(90);
const BEFORE: Handle = Handle(91);
/// a place outside every text of these tests
const FAR: Span = Span {
    start: 100_000,
    end: 100_001,
};

/// A host with one module that it fills, `Host.M`, from a text of its own, line by line. `x` is a name, which the line declares.
/// - `good x`: `x : Type 1`, `x = Type 0`.
/// - `refuse x`, `refuse-begun x`: the host refuses the group itself. `passes-on x TERM`: it has antt read the term, and hands antt's refusal on. `not-checked x`: a refusal of
///   the kind of which antt makes a note. `plain x`: the host refuses the group and gives no handle. `refuse-far x`: it refuses the group at a place outside its text.
/// - `reads TERM`: it has antt read the term, under a `use` leaf for `Host.Dep` that stands at the word `reads`, and drops the node.
/// - `ahead x TERM`: an abstract `x : Type 1`, `x = TERM`, submitted ahead. The one before it is lent to the term as `u`.
/// - `stop`: `fill` returns a refusal. `stop-far`: one at a place outside its text.
///
/// The module exports the syntax `⟦◌⟧`. A body `no` is refused where it stands, a body `outside` at the text's first byte, and any other is an antt term. The host does not
/// say where a use ends whose body begins with `!`, and refuses that of one which begins with `<` at the text's first byte.
struct Host {
    text: String,
    /// it states `Host.Dep` as an import, at these bytes of its text
    states: Option<std::ops::Range<u32>>,
}

impl Host {
    fn of(text: &str) -> Host {
        Host {
            text: text.to_string(),
            states: None,
        }
    }
}

impl Plugin for Host {
    fn root(&self) -> &str {
        "Host"
    }
    fn describe(&self) -> String {
        "a host that names its refusals".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among(["Host.M", "Host.Dep"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let states = |bytes: &std::ops::Range<u32>| {
            let (stretch, bytes) = (0, bytes.clone());
            BuiltImport::new("Host.Dep", StatedAt::Written { stretch, bytes })
        };
        match name {
            "Host.M" => Ok(PluginModule::new(
                Some(BuiltModule {
                    stretches: vec![Stretch::at_the_margin(self.text.clone(), Handle(0))],
                    imports: self.states.iter().map(states).collect(),
                    uses: Vec::new(),
                    ..BuiltModule::default()
                }),
                vec!["⟦◌⟧".into()],
                "",
            )),
            // (a text, which the resolver behind the plug-in has)
            "Host.Dep" => Ok(PluginModule::new(None, Vec::new(), "")),
            _ => Err(format!("the host has no module `{name}`")),
        }
    }
    fn extent(&self, at: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusal> {
        let first = Span::new(at.from, at.from + 1);
        match first.text(cx.text()) {
            "!" => Err(Refusal::new(first, "the host cannot say where this ends").with(ENDS)),
            "<" => Err(Refusal::new(Span::new(0, 1), "the host looks back").with(BEFORE)),
            _ => cx.pair(),
        }
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        match at.text() {
            "no" => Err(Refusal::new(at.body, "the host refuses `no`").with(BUILDS)),
            "outside" => Err(Refusal::new(Span::new(0, 1), "the host looks about").with(OUTSIDE)),
            _ => cx.term(at.body),
        }
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let (mut next, mut last) = (0, None);
        for line in m.written(0).split_inclusive('\n') {
            let from = next;
            next += line.len();
            let (word, rest) = line
                .trim_end()
                .split_once(' ')
                .unwrap_or((line.trim_end(), ""));
            let word_at = Span::new(from, from + word.len());
            match word {
                "stop" => return Err(Refusal::new(word_at, "the host stops here").with(STOPS)),
                "stop-far" => return Err(Refusal::new(FAR, "the host stops far off").with(STOPS)),
                "reads" => {
                    let scope = GuestScope {
                        uses: vec![GuestUse {
                            places: vec![word_at; 2],
                            ..super::leaves(&["Host.Dep"]).remove(0)
                        }],
                        ..GuestScope::default()
                    };
                    let term = Span::new(from + "reads ".len(), from + line.trim_end().len());
                    let mut g = m.builder().group(&[], &[]);
                    let _dropped = m.term(&mut names, &mut g, term, &scope)?;
                    continue;
                }
                _ => {}
            }
            let (name, term) = rest.split_once(' ').unwrap_or((rest, ""));
            let name_at = Span::new(from + word.len() + 1, from + word.len() + 1 + name.len());
            let f = names.name(&nm(name), name_at)?;
            let mut g = m.builder().group(&[], &[]);
            let refusal = match word {
                "good" => {
                    let ty = g.universe(Level::num(1), name_at);
                    let body = g.universe(Level::num(0), name_at);
                    g.clause(Lhs::Alias, body, Vec::new(), name_at);
                    m.submit(&names, &g.function(f, ty).expect("closes"));
                    continue;
                }
                "ahead" => {
                    let lend = |it| crate::scope::Import::lent(&nm("u"), it, None);
                    let scope = GuestScope {
                        globals: Vec::from_iter(last.map(lend)),
                        ..GuestScope::default()
                    };
                    let begins = name_at.end as usize + 1;
                    let at = Span::new(begins, begins + term.len());
                    let ty = g.universe(Level::num(1), name_at);
                    let body = m.term(&mut names, &mut g, at, &scope)?;
                    g.clause(Lhs::Alias, body, Vec::new(), name_at);
                    g.set_abstract();
                    let built = g.function(f, ty).expect("closes");
                    last = Some(m.submit_ahead(&names, &built).minted[0].1);
                    continue;
                }
                "refuse" => Refusal::new(name_at, "the host refuses this").with(REFUSES),
                "refuse-begun" => Refusal::new(name_at, "the host refuses this").with(BEGUN),
                "plain" => Refusal::new(name_at, "the host refuses this"),
                "refuse-far" => Refusal::new(FAR, "the host refuses this").with(REFUSES),
                "not-checked" => Refusal {
                    kind: ScopeErrorKind::NotChecked,
                    ..Refusal::new(name_at, "the host has not looked at this")
                }
                .with(NOT_CHECKED),
                "passes-on" => {
                    let at = Span::new(
                        name_at.end as usize + 1,
                        name_at.end as usize + 1 + term.len(),
                    );
                    let refused = m.term(&mut names, &mut g, at, &GuestScope::default());
                    refused
                        .expect_err("the test's term is refused")
                        .with(PASSES_ON)
                }
                _ => panic!("the host does not know the word `{word}`"),
            };
            let declared = [Declared {
                name: f,
                kind: DeclaredKind::Def,
                private: false,
                fixity: None,
            }];
            match word {
                "refuse-begun" => m.submit_refused_group(&names, &g, &declared, refusal.into()),
                _ => m.submit_refused(&names, &declared, refusal.into()),
            };
        }
        Ok(())
    }
}

const DEP: &str = "pub d : Type 1\nd = Type 0\n";

fn resolver(host: Host, lib: &str) -> WithPlugins<'static> {
    let plugins = Plugins::new(vec![Arc::new(host) as Arc<dyn Plugin>]).expect("one");
    let files = [("Lib", lib), ("Host.Dep", DEP)].map(|(n, s)| (n.to_string(), s.to_string()));
    WithPlugins::new(
        Box::new(MemoryModules(files.into_iter().collect())),
        plugins,
    )
    .expect("each root is a library")
}

/// `Host.M`, filled from `text`, and `Lib`, whose text is `lib`, checked with no cache.
fn checked(text: &str, lib: &str) -> LibraryChecked {
    let (text, lib) = (text.to_string(), lib.to_string());
    antt_terms::with_large_stack(move |stack| {
        let roots = ["Host.M", "Lib"].map(str::to_string);
        let mut resolve = resolver(Host::of(&text), &lib);
        check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens")
    })
}

#[test]
fn a_promised_item_is_shown_by_the_name_under_which_it_is_lent() {
    use crate::session::ahead::{HELPERS, TAKEN};
    for helpers in [None, Some(0)] {
        let (said, taken) = antt_terms::with_large_stack(move |stack| {
            HELPERS.set(helpers);
            let text = "ahead p Type 0\nahead a let y : u = Type 0 in Type 0\n";
            let mut resolve = resolver(Host::of(text), "");
            let roots = ["Host.M".to_string()];
            let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
            let said = declared(&c, "Host.M", "a").errors[0].words();
            (said.into_owned(), TAKEN.get())
        });
        assert!(said.starts_with("expected type `u`"), "{said}");
        assert_eq!(taken[0], if helpers.is_some() { 2 } else { 0 });
    }
}

fn declared<'c>(c: &'c LibraryChecked, module: &str, name: &str) -> &'c DeclReport {
    let m = c.module(module).expect("reported");
    m.decls.iter().find(|d| d.name == name).expect("declared")
}

/// The one error of the declaration `name` of `module`.
fn refusal_of<'c>(c: &'c LibraryChecked, module: &str, name: &str) -> &'c ElabError {
    let d = declared(c, module, name);
    let [e] = &d.errors[..] else {
        panic!("{name}: {:?}", d.errors)
    };
    assert_eq!(d.status, Status::Rejected, "{name}");
    e
}

fn stopped<'c>(c: &'c LibraryChecked, module: &str) -> &'c ElabError {
    let m = c.module(module).expect("reported");
    m.stopped.as_ref().expect("it stopped")
}

// ------------------------------------------------------------------------------- a refusal's handle

/// The refusal that [`Plugin::fill`] returns stops the module, and what stopped it has the handle.
#[test]
fn what_stops_a_fill_comes_back_with_the_hosts_handle() {
    let c = checked("good a\nstop\ngood b\n", "");
    let e = stopped(&c, "Host.M");
    assert_eq!(
        (e.hosts(), &*e.words()),
        (Some(STOPS), "the host stops here")
    );
    assert_eq!(e.span.text("good a\nstop\n"), "stop");
}

/// A group that the host refuses itself is reported with the host's refusal, by either call. So is one for which it hands on a refusal of antt's own, under a handle of its own. A
/// refusal that was given no handle has none.
#[test]
fn a_group_that_the_host_refuses_is_reported_with_the_hosts_handle() {
    let text = "refuse a\nrefuse-begun b\npasses-on c (Type 0\nplain d\ngood e\n";
    let c = checked(text, "");
    let told = |name: &str| {
        let e = refusal_of(&c, "Host.M", name);
        (e.hosts(), e.words().into_owned())
    };
    let hosts = "the host refuses this".to_string();
    assert_eq!(told("a"), (Some(REFUSES), hosts.clone()));
    assert_eq!(told("b"), (Some(BEGUN), hosts.clone()));
    assert_eq!(told("d"), (None, hosts));
    let (handle, words) = told("c");
    assert_eq!(handle, Some(PASSES_ON));
    assert!(
        words.starts_with("the `(` at 3:13 is never closed"),
        "{words}"
    );
    assert_eq!(declared(&c, "Host.M", "e").status, Status::Admitted);
    // and but for the handle the two are one refusal: antt does not go by it
    let (with, without) = (refusal_of(&c, "Host.M", "a"), refusal_of(&c, "Host.M", "d"));
    assert_eq!(with.message, without.message);
}

/// A refusal at a place outside the text is moved to the text's start. The place is then antt's, and the refusal is still the host's.
#[test]
fn a_refusal_whose_place_is_moved_keeps_its_handle() {
    let c = checked("refuse-far a\ngood b\n", "");
    let e = refusal_of(&c, "Host.M", "a");
    assert_eq!((e.hosts(), e.span.start), (Some(REFUSES), 0));
    let c = checked("good a\nstop-far\n", "");
    let e = stopped(&c, "Host.M");
    assert_eq!(
        (e.hosts(), &*e.words(), e.span.start),
        (Some(STOPS), "the host stops far off", 0)
    );
}

/// Whoever imports a module that its host stopped is refused by antt, which quotes the host's words. That refusal is antt's own, and has no handle.
#[test]
fn the_refusal_of_an_importer_is_not_the_hosts() {
    let c = checked(
        "good a\nstop\n",
        "from Host.M use a\n\nabbrev y : Type 1\ny = a\n",
    );
    assert_eq!(stopped(&c, "Host.M").hosts(), Some(STOPS));
    let e = stopped(&c, "Lib");
    let words = e.words();
    assert!(words.contains("the host stops here"), "{words}");
    assert_eq!(e.hosts(), None);
    // (It holds where the stop began as data, and there the host's own refusal has its handle.)
    let [crate::message::Part::ImportRefused(refused)] = e.message.found() else {
        panic!("one part: {:?}", e.message)
    };
    let crate::message::WhyNot::Stopped { bottom, .. } = &refused.why else {
        panic!("a stopped import: {refused:?}")
    };
    assert_eq!(
        (bottom.module(), bottom.error().hosts()),
        ("Host.M", Some(STOPS))
    );
}

/// The refusal that [`Plugin::build`] returns for a use of its syntax in a file's text.
#[test]
fn a_use_of_syntax_that_the_host_refuses_is_reported_with_the_hosts_handle() {
    let lib = "from Host.M use syntax ⟦◌⟧\n\nabbrev y : Type 1\ny = ⟦no⟧\n\nabbrev z : Type 1\nz = ⟦Type 0⟧\n";
    let c = checked("", lib);
    let e = refusal_of(&c, "Lib", "y");
    assert_eq!(
        (e.hosts(), &*e.words()),
        (Some(BUILDS), "the host refuses `no`")
    );
    assert_eq!(e.span.text(lib), "no");
    assert_eq!(declared(&c, "Lib", "z").status, Status::Admitted);
}

/// A word in the body of a bracket is one that the text spells, so no `use` line is supposed for it: the line could change how the body is read.
#[test]
fn no_use_line_is_supposed_for_a_word_in_a_bracket() {
    for (bound, shown) in [("e", "`d`"), ("d", "`Host.Dep.d`")] {
        let lib = format!(
            "from Host.M use syntax ⟦◌⟧\n\ny : Id (Type 1) Host.Dep.d (Type 0)\ny = refl\n\nz : Type 1\nz = ⟦({bound} : Type 0) → Type 0⟧\n"
        );
        let c = checked("", &lib);
        let words = refusal_of(&c, "Lib", "y").words();
        assert!(words.contains(shown), "{words}");
    }
}

/// The refusal that [`Plugin::extent`] returns, which the lexer makes an error of the text.
#[test]
fn a_use_whose_end_the_host_does_not_say_is_reported_with_the_hosts_handle() {
    let lib = "from Host.M use syntax ⟦◌⟧\n\nabbrev y : Type 1\ny = ⟦!⟧\n";
    let c = checked("", lib);
    let e = stopped(&c, "Lib");
    assert_eq!(
        (e.hosts(), &*e.words(), e.span.text(lib)),
        (Some(ENDS), "the host cannot say where this ends", "!")
    );
}

/// Where antt says something else in the place of the host's message, there is no handle: the words are antt's, and the host's name for its own refusal is no name for them.
/// antt blames the plug-in for a refusal at a place that it was not shown, and quotes its words; it tells of the `<-` of a `do` statement; and it makes a note.
#[test]
fn what_antt_says_in_the_hosts_place_has_no_handle() {
    let header = "from Host.M use syntax ⟦◌⟧\n\nabbrev y : Type 1\n";
    let c = checked("", &format!("{header}y = ⟦outside⟧\n"));
    let e = refusal_of(&c, "Lib", "y");
    let words = e.words();
    assert!(
        words.contains("which lie outside this use of its syntax, saying \"the host looks about\"")
            && words.contains("a host that names its refusals"),
        "{words}"
    );
    assert_eq!(e.hosts(), None);
    let c = checked("", &format!("{header}y = ⟦<⟧\n"));
    let e = stopped(&c, "Lib");
    let words = e.words();
    assert!(
        words.contains("saying \"the host looks back\"") && words.contains("a bug in the plug-in"),
        "{words}"
    );
    assert_eq!(e.hosts(), None);
    // in a `do` statement that writes `<-`, antt tells of the `<-`, whatever was refused before it
    let then = "◌>>◌ : Type 1 → Type 1 → Type 1\n◌>>◌ m n = n\n\n";
    let header = format!("from Host.M use syntax ⟦◌⟧\n\n{then}abbrev y : Type 1\n");
    let lib = format!("{header}y = do\n  ⟦no⟧ <- Type 0\n  Type 0\n");
    let c = checked("", &lib);
    let e = refusal_of(&c, "Lib", "y");
    let words = e.words();
    assert!(words.starts_with("`<-` is not in scope"), "{words}");
    assert_eq!((e.span.text(&lib), e.hosts()), ("<-", None));
    // (the control: without the `<-` the statement is refused as the host refuses it)
    let lib = format!("{header}y = do\n  ⟦no⟧\n  Type 0\n");
    let c = checked("", &lib);
    let e = refusal_of(&c, "Lib", "y");
    assert_eq!((e.span.text(&lib), e.hosts()), ("no", Some(BUILDS)));
    // of a refusal that says only that a group was not looked at, antt makes a note, which is a string
    let c = checked("not-checked a\n", "");
    let d = declared(&c, "Host.M", "a");
    let notes: Vec<&str> = d.notes.iter().map(|(_, note)| note.as_str()).collect();
    assert_eq!(
        (d.status, &d.errors[..], &notes[..]),
        (
            Status::Rejected,
            &[][..],
            &["the host has not looked at this"][..]
        )
    );
}

// ------------------------------------------------------------------------------- where a host's import lines show

/// An import that is stated for a module which a plug-in fills is listed among the modules that names led to, at the stated line's place, whether or not anything of it is
/// named. A leaf that is given with a term names the same module, which is listed already: the first place stays.
#[test]
fn a_stated_import_of_a_filled_module_is_listed_among_what_names_led_to() {
    let walked = |text: &'static str| {
        antt_terms::with_large_stack(move |stack| {
            let host = Host {
                states: Some(0..4),
                ..Host::of(text)
            };
            let roots = ["Host.M".to_string()];
            let c = check_modules(&roots, &mut resolver(host, ""), CheckOptions::on(stack));
            let c = c.expect("it opens");
            let m = c.module("Host.M").expect("reported");
            assert_eq!(m.stopped, None);
            m.walked.clone()
        })
    };
    let listed = vec![Walked {
        module: "Host.Dep".into(),
        at: Span::new(0, 4),
        by: Led::ByName,
    }];
    assert_eq!(walked("good a\n"), listed);
    assert_eq!(walked("good a\nreads Type 0\n"), listed);
    assert_eq!(walked("good a\nreads Host.Dep.d\n"), listed);
}

/// Of a module that a front end opens itself, a `use` leaf that is given with a term is listed, at its own place, whether or not the term names anything of the module. The
/// lines that the entry was opened with are not listed for their own sake.
#[test]
fn a_leaf_given_with_a_term_is_listed_among_what_names_led_to() {
    let walked = |lent: bool| {
        antt_terms::with_large_stack(move |stack| {
            let src = "import here : Type 0";
            let place = |what: &str| {
                let at = src.find(what).expect("in the text");
                Span::new(at, at + what.len())
            };
            let files = [("L".to_string(), DEP.to_string())].into_iter().collect();
            let lines = [ImportLine::new("L", Span::default())];
            let opts = CheckOptions::on(stack);
            let mut entry =
                Entry::open("Mine", &lines, &mut MemoryModules(files), opts).expect("it opens");
            let mut names = crate::names::NameTable::unbranded(src);
            let leaf = GuestUse {
                places: vec![place("here")],
                ..super::leaves(&["L"]).remove(0)
            };
            let scope = GuestScope {
                uses: lent.then_some(leaf).into_iter().collect(),
                ..GuestScope::default()
            };
            let mut g = entry.builder().group(&[], &[]);
            let read = entry.term(&mut names, &mut g, place("Type 0"), &scope);
            let _dropped = read.expect("it is read");
            entry.finish(&names).report.walked
        })
    };
    let listed = Walked {
        module: "L".into(),
        at: Span::new(7, 11),
        by: Led::ByName,
    };
    assert_eq!(walked(true), [listed]);
    assert_eq!(walked(false), []);
}

/// A host may ask which module each `use` path of a header begins with, by the loader's own rule ([`crate::session::named_by_the_use_lines`]). It is told the module's whole name. Where a
/// path begins with no module that the file may name, the reason is there as data, and the words are that reason's.
#[test]
fn why_a_use_line_names_no_module_is_told_as_data() {
    use crate::message::WhyNot;
    use crate::project::{Library, Project, Source};
    /// The library `Shelf`: its modules `A`, `B` and `C`, and `C.Hid`, which is private to `Shelf.C`.
    struct Shelf;
    impl Plugin for Shelf {
        fn root(&self) -> &str {
            "Shelf"
        }
        fn describe(&self) -> String {
            "a plug-in that states a tree".into()
        }
        fn children(&self, name: &str) -> Option<Vec<Child>> {
            let child = |name: &str, public| Child {
                name: name.to_string(),
                public,
            };
            Some(match name {
                "Shelf" => ["A", "B", "C"].map(|name| child(name, true)).to_vec(),
                "Shelf.C" => vec![child("Hid", false)],
                _ => Vec::new(),
            })
        }
        fn module(&self, _: &str) -> Result<PluginModule, String> {
            unreachable!("a walk makes no module whose children are stated")
        }
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            unreachable!("it exports no syntax")
        }
        fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
            unreachable!("it exports no syntax")
        }
    }
    let project = Project {
        file: "/nowhere/antt-project.json".into(),
        libraries: vec![Library {
            name: "Shelf".to_string(),
            source: Source::Plugin,
            deps: Vec::new(),
        }],
        native_extensions: Vec::new(),
        axioms: Vec::new(),
        mounts: Vec::new(),
        unread: Vec::new(),
    };
    let plugins = Plugins::new(vec![Arc::new(Shelf) as Arc<dyn Plugin>]).expect("one");
    let inner = Box::new(crate::session::ProjectModules::new(project, 0));
    let mut resolve = WithPlugins::new(inner, plugins).expect("the root is a library");
    // (the text of `Shelf.B`)
    let src = "from Shelf.A use x\nfrom A use w\nfrom Elsewhere use z\nfrom Shelf.C.Hid use y\nfrom Shelf.A use v\n";
    let stack = antt_terms::StackBudget::UNLIMITED;
    let (toks, cst) = crate::parse_file(src, stack).expect("it parses");
    let lines =
        crate::session::named_by_the_use_lines(src, &toks, &cst, "Shelf.B", &mut resolve, stack);
    let told: Vec<_> = (lines.iter())
        .map(|line| {
            (
                line.written.as_str(),
                line.module.as_deref().ok(),
                line.why.clone(),
            )
        })
        .collect();
    let s = str::to_string;
    assert_eq!(
        told,
        [
            ("Shelf.A", Some("Shelf.A"), None),
            // (a module at the top of the library is not in scope below the root)
            (
                "A",
                None,
                Some(WhyNot::at_the_top(
                    "A",
                    "Shelf",
                    crate::message::PathCame::Plain
                ))
            ),
            (
                "Elsewhere",
                None,
                Some(WhyNot::NoSuchBeginning {
                    first: s("Elsewhere"),
                    library: s("Shelf"),
                    children_given: true,
                    behind_package: false,
                })
            ),
            (
                "Shelf.C.Hid",
                None,
                Some(WhyNot::Private {
                    parent: s("Shelf.C"),
                    child: s("Hid"),
                    named_from: Some(s("Shelf.B")),
                    children_given: true,
                })
            ),
        ]
    );
    for line in &lines {
        let words = line.why.as_ref().map(WhyNot::words);
        assert_eq!(
            line.module.as_ref().err(),
            words.as_ref(),
            "{}",
            line.written
        );
    }
}

// ------------------------------------------------------------------------------- makers

/// Each maker gives what the literal of the same fields gives.
#[test]
fn a_maker_gives_what_the_literal_gives() {
    let (at, handle) = (Span::new(3, 5), Handle(4));
    assert_eq!(
        ImportLine::new("lib.A", at),
        ImportLine {
            module: "lib.A".to_string(),
            at,
        }
    );
    assert_eq!(
        UseLine::new("lib.A.x", Some(nm("y")), true, false, at),
        UseLine {
            applied: Default::default(),
            path: "lib.A.x".to_string(),
            rename: Some(nm("y")),
            public: true,
            unfoldable: false,
            at,
            form: None,
        }
    );
    assert_eq!(
        BuiltImport::new("lib.A", handle),
        BuiltImport {
            module: "lib.A".to_string(),
            at: StatedAt::Host(handle),
        }
    );
    let written = StatedAt::Written {
        stretch: 1,
        bytes: 3..5,
    };
    assert_eq!(
        BuiltUse::new("lib.A.x", None, false, true, written.clone()),
        BuiltUse {
            applied: Default::default(),
            path: "lib.A.x".to_string(),
            rename: None,
            public: false,
            unfoldable: true,
            at: written,
            form: None,
        }
    );
    // (this one has no equality)
    let built = || {
        Some(BuiltModule {
            imports: vec![BuiltImport::new("lib.A", handle)],
            ..BuiltModule::default()
        })
    };
    let literal = PluginModule {
        built: built(),
        syntax: vec!["⟦◌⟧".to_string()],
        identity: "v1".to_string(),
        keeps_its_imports: false,
    };
    let made = PluginModule::new(built(), vec!["⟦◌⟧".to_string()], "v1");
    assert_eq!(format!("{made:?}"), format!("{literal:?}"));
}

// ------------------------------------------------------------------------------- what a handle is no part of

/// A message is the same message with a handle, with another, and with none, and so is whatever holds one. All else that a message holds counts as before.
#[test]
fn a_handle_is_no_part_of_what_a_message_says() {
    use crate::message::{Message, Part, RunLimit};
    let said = || Message::from("a tuple needs a type here");
    let known_as = |handle: u32, mut message: Message| {
        message.of_the_hosts(Handle(handle));
        message
    };
    assert_eq!(
        (
            said().hosts(),
            known_as(1, said()).hosts(),
            known_as(2, known_as(1, said())).hosts()
        ),
        (None, Some(Handle(1)), Some(Handle(2)))
    );
    assert_eq!(known_as(1, said()), known_as(2, said()));
    assert_eq!(known_as(1, said()), said());
    // (it is not kept for a later run)
    assert!(crate::wire::bytes_of(&said()).is_some());
    assert!(crate::wire::bytes_of(&known_as(1, said())).is_none());
    assert_eq!(said(), known_as(1, said()));
    assert_eq!(known_as(1, said()).to_string(), said().to_string());
    assert_eq!(known_as(1, said()).plain().hosts(), Some(Handle(1)));
    // each other thing that a message holds tells two messages apart, with handles and without
    type Change = fn(&mut Message);
    let changes: [(&str, Change); 6] = [
        ("what was found", |m| m.append(", or so")),
        ("the advice", |m| m.advise("use a typed `let`")),
        ("other advice", |m| m.advise("annotate it")),
        ("advice that may not bear", |m| {
            m.advise_perhaps("use a typed `let`")
        }),
        ("a limit", |m| m.speaks_of_raising(RunLimit::Steps)),
        ("a plain reading", |m| {
            m.reads_plainly("a".into(), "b".into())
        }),
    ];
    let changed = |k: usize| {
        let mut message = said();
        changes[k].1(&mut message);
        message
    };
    for (k, (what, _)) in changes.iter().enumerate() {
        assert_ne!(changed(k), said(), "{what}");
        assert_ne!(known_as(1, changed(k)), known_as(1, said()), "{what}");
        assert_eq!(known_as(1, changed(k)), changed(k), "{what}");
        for (other, (from, _)) in changes.iter().enumerate().filter(|(other, _)| *other != k) {
            assert_ne!(changed(k), changed(other), "{what}, {from}");
        }
    }
    // A message that holds nothing beside what was found is the same with an empty box and with none. (The plain reading of a message leaves such a box.)
    let clause = || Message::from(Part::AsPrinted("as printed: ".into()));
    let mut shown = clause();
    shown.reads_plainly("as printed: ".into(), "as printed: ".into());
    assert_ne!(shown, clause());
    assert_eq!(shown.plain(), clause());
    assert_eq!(clause(), shown.plain());
}

/// A surface tree may hold a refusal: the contents of a probe that the scope checker refused, say. Where two trees are compared the handle does not count, and the words do.
#[test]
fn a_handle_is_no_part_of_a_tree_that_holds_a_refusal() {
    use crate::ast::Tm;
    let at = Span::new(0, 1);
    let refusal = |words: &str, handle: Option<Handle>| {
        let refusal = Refusal::new(at, words);
        handle.map_or(refusal.clone(), |handle| refusal.with(handle))
    };
    assert_eq!(refusal("no", Some(BUILDS)).payload(), Some(BUILDS));
    assert_eq!(refusal("no", Some(BUILDS)), refusal("no", None));
    let tree = |words: &str, handle| Tm::Refused(Box::new(refusal(words, handle).into()));
    assert_eq!(tree("no", Some(BUILDS)), tree("no", Some(OUTSIDE)));
    assert_eq!(tree("no", Some(BUILDS)), tree("no", None));
    assert_ne!(tree("no", None), tree("never", None));
    let error = |handle| ElabError::from(crate::scope::ScopeError::from(refusal("no", handle)));
    assert_eq!(
        (error(Some(BUILDS)).hosts(), error(None).hosts()),
        (Some(BUILDS), None)
    );
    assert_eq!(error(Some(BUILDS)), error(None));
}

/// The session reads an error's `Debug` form for the metavariables that it shows (`report::metavariables_shown_within`). A handle's number is none of them.
#[test]
fn a_handle_is_not_read_as_a_metavariable() {
    let shown = |e: &ElabError| {
        let mut shown = crate::hash::Set::default();
        crate::report::metavariables_shown_within(e, &mut shown);
        ([3, 4, 7].map(|n| shown.contains(&n)), shown.len())
    };
    let kind = crate::elab::error::ElabErrorKind::CannotInfer;
    let mut e = ElabError::new(kind, Span::default(), "`?3` and `?7` are open");
    assert_eq!(shown(&e), ([true, false, true], 2));
    e.message.of_the_hosts(Handle(4));
    assert_eq!(shown(&e), ([true, false, true], 2));
    assert!(
        !format!("{:?}", e.message)
            .replace("`?3` and `?7`", "")
            .contains('?')
    );
}
