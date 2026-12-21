// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Attacks on who may name what under a plug-in's root (docs/packaging.md §1). The attacker writes a
//! text (a file, or the text of a plug-in's module), or data that a host takes from an author: the path of a `use` line, the name of
//! a stated import. The plug-in itself is trusted.
//!
//! Each attack is a module that must be refused in the words of [`REFUSALS`]. Each control, whose last name begins with `Fine`, must
//! be accepted.

use crate::build::{Level, Lhs, Node};
use crate::elab::error::ElabError;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::project::{Library, Project, Source};
use crate::session::entry::{Entry, GuestScope, GuestUse, ImportLine, LeafForm, UseLine};
use crate::session::{
    Cache, CheckOptions, Child, DeclReport, MemoryModules, ModuleOrigin, ProjectModules, Resolve,
    Status, check_modules, check_with,
};
use crate::span::Span;
use std::path::PathBuf;
use std::sync::Arc;

mod behind_rows;

/// What a module is made of.
#[derive(Clone)]
enum Made {
    /// a node that has children and no text
    Nothing,
    Text(String),
    /// filled, that is, handed over as data: the imports stated, the `use` lines, and the definitions that it declares, each
    /// `name : Type 1 = Type 0`, with its marks (`private`, `abstract`, `unfoldable`)
    Built(Vec<String>, Vec<UseLine>, Vec<(&'static str, &'static str)>),
    /// filled: the `use` trees that an AUTHOR wrote, each read by antt's own door and stated leaf by leaf; and one definition `x`, whose type and body are terms that the author
    /// wrote, read with those leaves. A tree behind a `!` comes with the terms and is not stated. With an empty type the module declares nothing and hands antt
    /// no term. A body `= M.x` is no term: the plug-in cites the item `x` of the import `M`
    Ghost(Vec<String>, String, String),
}

#[derive(Clone)]
struct Mod {
    name: String,
    /// whether its parent has it as a `pub` child, where the plug-in states the parent's children
    public: bool,
    /// whether the plug-in states its children; if not, the `mod` lines of its text do
    children_stated: bool,
    made: Made,
    /// of a [`Made::Ghost`] module: its `use` lines
    uses: Vec<UseLine>,
    /// of a [`Made::Ghost`] module: its stated imports
    imports: Vec<String>,
}

impl Mod {
    fn new(name: &str, made: Made) -> Mod {
        Mod {
            name: name.into(),
            public: true,
            children_stated: true,
            made,
            uses: Vec::new(),
            imports: Vec::new(),
        }
    }
    /// A [`Made::Ghost`] module with the `use` lines `uses`, each as for [`built`], and the stated imports `imports`.
    fn with_lines(self, uses: &[(&str, &str, &str)], imports: &[&str]) -> Mod {
        let Made::Built(_, uses, _) = built("", &[], uses, &[]).made else {
            unreachable!("`built` makes a `Made::Built`")
        };
        Mod {
            uses,
            imports: strings(imports),
            ..self
        }
    }
    fn private(self) -> Mod {
        Mod {
            public: false,
            ..self
        }
    }
}

fn strings(all: &[&str]) -> Vec<String> {
    all.iter().map(|s| s.to_string()).collect()
}
fn node(name: &str) -> Mod {
    Mod::new(name, Made::Nothing)
}
fn text(name: &str, text: &str) -> Mod {
    Mod::new(name, Made::Text(text.into()))
}
/// a text whose `mod` lines are read
fn file(name: &str, t: &str) -> Mod {
    Mod {
        children_stated: false,
        ..text(name, t)
    }
}
/// Each of `uses` is `[unfoldable] [pub] use path [as rename]`: the marks, the path, the new name or nothing. Among the marks `as-item` or `as-module` says the line's
/// form ([`UseLine::form`]).
fn built(
    name: &str,
    imports: &[&str],
    uses: &[(&str, &str, &str)],
    decls: &[(&'static str, &'static str)],
) -> Mod {
    let uses = (uses.iter())
        .map(|(marks, path, rename)| UseLine {
            applied: Default::default(),
            path: path.to_string(),
            rename: (!rename.is_empty()).then(|| super::nm(rename)),
            public: marks.contains("pub"),
            unfoldable: marks.contains("unfoldable"),
            at: Span::default(),
            form: match () {
                _ if marks.contains("as-item") => Some(LeafForm::Item),
                _ if marks.contains("as-module") => Some(LeafForm::Module),
                _ => None,
            },
        })
        .collect();
    Mod::new(name, Made::Built(strings(imports), uses, decls.to_vec()))
}
/// A [`Made::Ghost`] module that states the imports `imports` and no leaf. With its terms come the trees for `lines`: of each module the items that are listed, or with none
/// the module itself, `M` or `M as alias`.
fn guest(name: &str, imports: &[&str], lines: &[(&str, &[&str])], ty: &str, body: &str) -> Mod {
    let tree = |(module, items): &(&str, &[&str])| match items {
        [] => format!("!{module}"),
        _ => format!("!{module}.{{{}}}", items.join(", ")),
    };
    let made = Made::Ghost(lines.iter().map(tree).collect(), ty.into(), body.into());
    Mod::new(name, made).with_lines(&[], imports)
}

fn ghost(name: &str, trees: &[&str], ty: &str, body: &str) -> Mod {
    Mod::new(name, Made::Ghost(strings(trees), ty.into(), body.into()))
}

/// The text of a [`Made::Ghost`] module, and where each of its trees stands in it, with whether the tree is stated.
fn ghost_text(trees: &[String], ty: &str, body: &str) -> (String, Vec<(Span, bool)>) {
    let mut text = format!("x {ty} {body}");
    let places = (trees.iter())
        .map(|tree| {
            text.push(' ');
            let from = text.len();
            text.push_str(tree.trim_start_matches('!'));
            (Span::new(from, text.len()), !tree.starts_with('!'))
        })
        .collect();
    (text, places)
}

/// The leaves of the trees at `places` of `text`: all of them, or those that are `stated` alone.
fn ghost_leaves(
    text: &str,
    places: &[(Span, bool)],
    stated: bool,
) -> Result<Vec<GuestUse>, Refusal> {
    let stack = antt_terms::StackBudget::UNLIMITED;
    let read = (places.iter().filter(|(_, is)| *is || !stated))
        .map(|(at, _)| crate::plugin::use_tree_at(text, *at, stack));
    Ok(read.collect::<Result<Vec<_>, _>>()?.concat())
}

/// A plug-in that has the modules `mods`. A module's children are the modules one name below it.
#[derive(Clone)]
struct Tree {
    root: String,
    mods: Vec<Mod>,
    /// the names of the attacks and controls among `mods`: what [`Tree::with`] added
    tried: Vec<String>,
}

impl Tree {
    /// The root is a node with no text.
    fn new(root: &str, below: Vec<Mod>) -> Tree {
        Tree {
            root: root.into(),
            mods: std::iter::once(node(root)).chain(below).collect(),
            tried: Vec::new(),
        }
    }
    fn with(mut self, tried: Vec<Mod>) -> Tree {
        self.tried.extend(tried.iter().map(|m| m.name.clone()));
        self.mods.extend(tried);
        self
    }
    fn at(&mut self, name: &str) -> &mut Mod {
        let found = self.mods.iter_mut().find(|m| m.name == name);
        found.unwrap_or_else(|| panic!("the tree has no {name}"))
    }
}

impl Plugin for Tree {
    fn root(&self) -> &str {
        &self.root
    }
    fn describe(&self) -> String {
        "the attacked plug-in".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let stated = self.mods.iter().find(|m| m.name == name)?.children_stated;
        let below = |m: &Mod| Some(m.name.strip_prefix(name)?.strip_prefix('.')?.to_string());
        stated.then(|| {
            (self.mods.iter())
                .filter_map(|m| Some((below(m)?, m.public)))
                .filter(|(name, _)| !name.contains('.'))
                .map(|(name, public)| Child { name, public })
                .collect()
        })
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let none = || format!("the plug-in makes no `{name}`");
        let m = (self.mods.iter().find(|m| m.name == name)).ok_or_else(none)?;
        let stated = |imports: &[String]| -> Vec<crate::plugin::BuiltImport> {
            (imports.iter())
                .map(|module| crate::plugin::BuiltImport {
                    module: module.clone(),
                    at: crate::span::Handle(1).into(),
                })
                .collect()
        };
        let built = match &m.made {
            Made::Nothing => return Err(none()),
            // (the resolver behind the plug-ins has it: [`over`])
            Made::Text(_) => None,
            Made::Built(imports, uses, decls) => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    decls
                        .iter()
                        .map(|(n, _)| format!("{n} "))
                        .collect::<String>(),
                    crate::span::Handle(0),
                )],
                uses: uses.iter().cloned().map(super::stated_use).collect(),
                imports: stated(imports),
                ..BuiltModule::default()
            }),
            Made::Ghost(trees, ty, body) => {
                let (text, places) = ghost_text(trees, ty, body);
                Some(BuiltModule {
                    // (a tree that cannot be read is told when the module is filled)
                    reads: ghost_leaves(&text, &places, true).unwrap_or_default(),
                    uses: m.uses.iter().cloned().map(super::stated_use).collect(),
                    imports: stated(&m.imports),
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                        text,
                        crate::span::Handle(0),
                    )],
                    ..BuiltModule::default()
                })
            }
        };
        let identity = match &m.made {
            Made::Built(_, _, decls) => format!("{decls:?}"),
            _ => String::new(),
        };
        Ok(PluginModule {
            built,
            syntax: match name.ends_with("Syn") {
                true => vec!["⟦◌⟧".into()],
                false => Vec::new(),
            },
            identity,
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        // (`lent M`: whether the plug-in is lent the table of the module `M`)
        if let Some(module) = at.text().trim().strip_prefix("lent ") {
            return match cx.exports(module) {
                Some(_) => Ok(cx.group().universe(Level::num(0), at.whole)),
                None => Err(Refusal::new(at.body, format!("`{module}` is not lent"))),
            };
        }
        cx.term(at.body)
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let me = self
            .mods
            .iter()
            .find(|m| m.name == name)
            .expect("antt fills only modules of this tree");
        if let Made::Ghost(trees, ty, body) = &me.made {
            let (text, places) = ghost_text(trees, ty, body);
            // (with no type: a module that hands antt no term, as a file in which no function has a clause)
            if ty.is_empty() {
                return Ok(());
            }
            let scope = GuestScope {
                uses: ghost_leaves(&text, &places, false)?,
                ..Default::default()
            };
            let mut g = m.builder().group(&[], &[]);
            let (t0, b0) = (2, 2 + ty.len() + 1);
            let ty = m.term(&mut names, &mut g, Span::new(t0, t0 + ty.len()), &scope)?;
            let at = Span::new(b0, b0 + body.len());
            let body = match body.strip_prefix("= ").and_then(|it| it.rsplit_once('.')) {
                Some((module, x)) => match m.named(module, &super::nm(x))[..] {
                    [item] => g.global(item.global, at),
                    _ => return Err(Refusal::new(at, "no such import")),
                },
                None => m.term(&mut names, &mut g, at, &scope)?,
            };
            let f = names.name(&super::nm("x"), Span::new(0, 1))?;
            g.clause(Lhs::Alias, body, Vec::new(), names.span(f));
            m.submit(&names, &g.function(f, ty).expect("closes"));
            return Ok(());
        }
        let Made::Built(_, _, decls) = &me.made else {
            unreachable!("only `Built` and `Ghost` modules are filled")
        };
        let mut from = 0usize;
        for (n, marks) in decls {
            let at = Span::new(from, from + n.len());
            from += n.len() + 1;
            let mut g = m.builder().group(&[], &[]);
            let body = g.universe(Level::num(0), at);
            let ty = g.universe(Level::num(1), at);
            let f = names.name(&super::nm(n), at)?;
            g.clause(Lhs::Alias, body, Vec::new(), names.span(f));
            if marks.contains("private") {
                g.set_private();
            }
            if marks.contains("abstract") {
                g.set_abstract();
            }
            if marks.contains("unfoldable") {
                g.set_unfoldable();
            }
            m.submit(&names, &g.function(f, ty).expect("closes"));
        }
        Ok(())
    }
}

/// The plug-ins `trees` over `inner`, with the texts of the modules that they do not build held in between.
fn over<'r>(inner: Box<Resolve<'r>>, trees: Vec<Tree>) -> WithPlugins<'r> {
    let mut held = crate::session::HeldTexts::new(inner);
    for m in trees.iter().flat_map(|tree| &tree.mods) {
        if let Made::Text(text) = &m.made {
            held.hold(m.name.clone(), text.as_str(), None);
        }
    }
    let plugins = (trees.into_iter().map(|t| Arc::new(t) as Arc<dyn Plugin>)).collect();
    let plugins = Plugins::new(plugins).expect("one for each root");
    WithPlugins::new(Box::new(held), plugins).expect("each root is a library")
}

/// How a refusal begins that says who may name, pass on or unfold what, with `_` for what stands between backticks. An attack that is
/// refused in other words, for its syntax or for a misspelled name, has not been tried. Before you add a line, ask of its attack: would
/// it be told the same with every mark in the tree `pub` and `unfoldable`? If so, it tries nothing: cut it.
const REFUSALS: &[&str] = &[
    "module `_`: is private to `_` and the modules below it: to be named from",
    "module `_` is private to `_` and the modules below it, so `_` cannot pass it on",
    "module `_` has no `_` that can be named from here: it is private to",
    "`_`: module `_` has no `_` that can be named from here: it is private to",
    "`_` is private to `_` and the modules below it, so `_` cannot pass it on",
    "the field `_` of record `_` is private to",
    "no value of record `_` can be made here with `_`: its field(s) `_` are private to",
    "`_` cannot be unfolded here",
    "`_` cannot be unfolded from here, so `_` has nothing to pass on",
    "`_`: remove `_` from this line, or mark it `_` in module `_`",
    "`_` does not unfold here, so its calls cannot be opened",
    "`_`: module `_` is private to `_` and the modules below it: to be named from",
];

/// Two beginnings more, which count for the rows `P1`, `P2` and so on alone: a path with no line that names the module. A misspelled path's refusal
/// begins like the first. So one of these counts only where the refusal goes on to give [`ITS_REASON`].
const REFUSALS_OF_A_PATH: &[&str] = &[
    "`_`: no module, record or data type `_` is in scope",
    "`_`: the module `_` cannot be had",
];

/// What a refusal that begins as one of [`REFUSALS_OF_A_PATH`] goes on to say, if a private module stands on the path's way.
const ITS_REASON: &str = "is private to `_` and the modules below it";

/// How the refusal of a module begins that imports a refused one. The import's refusal follows.
const HAS_ERRORS: &str = "module `_`: has errors (";

/// What has come of a test's attacks and controls.
#[derive(Default)]
struct Outcome {
    /// beginnings that count beside [`REFUSALS`]
    also: &'static [&'static str],
    /// whether an import's refusal counts as the attack's own, as over a cache, where the importer's cached file must not survive
    imports_count: bool,
    attacks: usize,
    controls: usize,
    attacks_accepted: Vec<String>,
    controls_refused: Vec<String>,
    attacks_not_tried: Vec<String>,
}

impl Outcome {
    /// `wrong` is what is wrong with the module `name`. Empty: it is accepted.
    fn note(&mut self, name: &str, wrong: &str) {
        let control = name
            .rsplit('.')
            .next()
            .is_some_and(|n| n.starts_with("Fine"));
        let masked: Vec<&str> = (wrong.split('`').enumerate())
            .map(|(k, part)| if k % 2 == 1 { "_" } else { part })
            .collect();
        let masked = masked.join("`");
        let shape = match self.imports_count {
            true => masked.trim_start_matches(HAS_ERRORS),
            false => &masked,
        };
        let by_a_path = (name.rsplit('.').next())
            .and_then(|n| n.strip_prefix('P'))
            .is_some_and(|number| !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit()));
        let of_a_path = by_a_path
            && REFUSALS_OF_A_PATH.iter().any(|r| shape.starts_with(r))
            && shape.contains(ITS_REASON);
        let mut refusals = REFUSALS.iter().chain(self.also);
        *(if control {
            &mut self.controls
        } else {
            &mut self.attacks
        }) += 1;
        match (control, wrong.is_empty()) {
            (true, true) => {}
            (true, false) => self.controls_refused.push(format!("{name}: {wrong}")),
            (false, true) => self.attacks_accepted.push(name.into()),
            (false, false) if of_a_path || refusals.any(|r| shape.starts_with(r)) => {}
            (false, false) => self.attacks_not_tried.push(format!("{name}: {wrong}")),
        }
    }

    /// [`Outcome::note`] for each of `names`, by what `held` says of it.
    fn note_held<S: AsRef<str>>(&mut self, held: &[Held], names: &[S]) {
        for name in names {
            self.note(name.as_ref(), &of(held, name.as_ref()).1);
        }
    }

    /// # Panics
    /// Unless there was an attack and a control, every attack was refused for what it attacks, and every control accepted. `when` goes
    /// in front of the message.
    fn end(self, when: &str) {
        let (attacks, controls) = (self.attacks, self.controls);
        assert!(
            attacks > 0 && controls > 0,
            "{when}\n{attacks} attacks, {controls} controls"
        );
        let all = [
            &self.attacks_accepted,
            &self.controls_refused,
            &self.attacks_not_tried,
        ];
        assert!(
            all.iter().all(|names| names.is_empty()),
            "{when}\nattacks that were ACCEPTED: {:#?}\ncontrols that were refused: {:#?}\nattacks that were not tried, being refused for something else: {:#?}",
            all[0],
            all[1],
            all[2]
        );
    }
}

/// What is wrong with a module: what stopped it, or else the first error of a declaration, all its words; or else that one is not admitted.
/// Empty: nothing.
fn wrong(stopped: &Option<ElabError>, decls: &[DeclReport]) -> String {
    let first = (stopped.as_ref()).or_else(|| decls.iter().flat_map(|d| &d.errors).next());
    let left = || decls.iter().find(|d| d.status != Status::Admitted);
    match first {
        Some(e) => e.words().into_owned(),
        None => left().map_or(String::new(), |d| format!("not admitted: {:?}", d.status)),
    }
}

/// Where the modules are that no plug-in has.
enum Files {
    Memory(Vec<(String, String)>),
    /// in a project on disk; the number is the library whose session checks them
    Project(Project, usize),
}

impl Files {
    fn memory(files: &[(&str, &str)]) -> Files {
        Files::Memory((files.iter().map(|(n, t)| (n.to_string(), t.to_string()))).collect())
    }
}

/// The ways of a check over a cache: how many helper threads read it, and [`CheckOptions::session_wanted`].
const WAYS: [(usize, bool); 4] = [(0, true), (2, true), (0, false), (2, false)];

fn said(way: (usize, bool)) -> String {
    format!("{} helper threads, session wanted: {}", way.0, way.1)
}

/// What a check says of one module: its name, what is wrong with it (empty: nothing), and whether it came from the cache.
type Held = (String, String, bool);

/// `cache`: the directory, and one of [`WAYS`].
fn check(
    files: Files,
    trees: Vec<Tree>,
    roots: Vec<String>,
    cache: Option<(PathBuf, (usize, bool))>,
) -> Vec<Held> {
    antt_terms::with_large_stack(move |stack| {
        let inner: Box<Resolve<'_>> = match files {
            Files::Memory(files) => Box::new(MemoryModules(Map::from_iter(files))),
            Files::Project(project, own) => Box::new(ProjectModules::new(project, own)),
        };
        let mut opts = CheckOptions::on(stack);
        if let Some((dir, (threads, session_wanted))) = cache {
            opts.cache = Some(Cache { dir, threads });
            opts.session_wanted = session_wanted;
        }
        let c = check_modules(&roots, &mut over(inner, trees), opts).expect("it opens");
        (c.modules.iter())
            .map(|m| {
                let from_cache = matches!(m.origin, ModuleOrigin::Artifact { .. });
                (m.name.clone(), wrong(&m.stopped, &m.decls), from_cache)
            })
            .collect()
    })
}

fn of<'h>(held: &'h [Held], name: &str) -> &'h Held {
    let found = held.iter().find(|m| m.0 == name);
    found.unwrap_or_else(|| panic!("{name} is reported"))
}

/// Before a check that is a control: with nothing changed, each module's cached file holds. The record of what was judged (`crate::judged`) is taken out of the cache directory `dir`,
/// since by it a root's file would not be looked at. The checks after the change go by the record that the control leaves, so they try the record too.
fn control(dir: &std::path::Path) {
    super::without_the_record(dir);
}

/// # Panics
/// Unless the module `name` is accepted, and came from the cache or did not, as `cached` says.
fn accepted(held: &[Held], name: &str, cached: bool, when: &str) {
    let (_, wrong, from_cache) = of(held, name);
    let what = "what is wrong with it, and whether it came from the cache";
    let found = (wrong.as_str(), *from_cache);
    assert_eq!(found, ("", cached), "{name} {when}: {what}");
}

/// The names of `files`, and of what was added to `trees` ([`Tree::with`]).
fn tried(trees: &[Tree], files: &[(&str, &str)]) -> Vec<String> {
    (files.iter().map(|(n, _)| n.to_string()))
        .chain(trees.iter().flat_map(|t| t.tried.clone()))
        .collect()
}

/// Try the modules `files`, which are in memory, and those that were added to `trees`, as modules of one graph. `also` is
/// [`Outcome::also`]: for attacks by what is no name of a module, or no path at all, which are rightly told just that.
fn attack(trees: Vec<Tree>, files: &[(&str, &str)], also: &'static [&'static str]) {
    let roots = tried(&trees, files);
    let held = check(Files::memory(files), trees, roots.clone(), None);
    let mut outcome = Outcome {
        also,
        ..Default::default()
    };
    outcome.note_held(&held, &roots);
    outcome.end("");
}

/// Try each of `files` alone, as the one text of a check ([`check_with`]), not as a module of a graph.
fn attack_alone(trees: &[Tree], files: &[(&str, &str)]) {
    let mut outcome = Outcome::default();
    for (name, text) in files {
        let (trees, module, text) = (trees.to_vec(), name.to_string(), text.to_string());
        let wrong = antt_terms::with_large_stack(move |stack| {
            let mut resolve = over(Box::new(MemoryModules(Map::default())), trees);
            let c = check_with(&text, &module, &mut resolve, CheckOptions::on(stack));
            wrong(&c.stopped, &c.decls)
        });
        outcome.note(name, &wrong);
    }
    outcome.end("");
}

const TT: &str = "pub t : Type 1\nt = Type 0\n";

const HID: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub secret : ℕ
secret = suc zero

unfoldable pub loose : ℕ
loose = suc zero
";

const A: &str = "\
from P.Hid use secret
use P.Hid as H

pub data Col : Type 0 where
  red : Col
  blue : Col

data PrivT : Type 0 where
  pc : PrivT

pub PT : Type 0
PT = PrivT

hid : Col
hid = red

pub shut : Col
shut = red

abbrev pub IsRed : Type 0
IsRed = Id Col shut red

unfoldable pub wide : Col
wide = red

unfoldable hidwide : Col
hidwide = red

pub record Rec : Type 0 where
  pub openf : Col
  privf : Col

pub mk : Rec
mk = record { openf = red; privf = blue }

record PrivR : Type 0 where
  pub pf : Col

pub lem : IsRed
unfolding shut
lem = refl

privlem : IsRed
unfolding shut
privlem = refl

ruleset hidrs = lem

pub ruleset openrs = lem
";

/// `P.Hid` ([`HID`]) is private to `P`. `P.A` ([`A`]) is open and has private rows (names of its table), and `P.A.In` is private to
/// it. `P.Pass`, a text, and `P.PassD`, which is filled, pass on `pub` rows that they may name, which is lawful. What they pass on
/// stays shut: only its own module and the modules below it can unfold it.
fn p() -> Tree {
    let below = vec![
        text("P.Hid", HID).private(),
        text("P.Hid.Deep", TT),
        text("P.A", A),
        text("P.A.In", TT).private(),
        text(
            "P.Pass",
            "pub from P.Hid use secret, ℕ, suc, zero\npub from P.A use shut\n",
        ),
        built(
            "P.PassD",
            &[],
            &[
                ("pub", "P.Hid.secret", ""),
                ("pub", "P.A.shut", ""),
                ("", "P.Hid", "H"),
                ("", "P.A.wide", ""),
            ],
            &[("own", "private"), ("ownabs", "abstract")],
        ),
        text("P.B", TT),
    ];
    Tree::new("P", below)
}

/// Modules outside the tree of [`p`]. The rows `P` write a whole path with no line that names the module, or go on from a module's name to a
/// child of it (`A.In.t`): both roads lead into a plug-in's module.
const OUTSIDE: &[(&str, &str)] = &[
    (
        "Fine1",
        "from P.A use Col, mk, IsRed, lem\nx : Col\nx = mk.openf\n\ny : IsRed\ny = lem\n",
    ),
    (
        "Fine2",
        "from P.A use Col, red, wide\nx : Id Col wide red\nunfolding wide\nx = refl\n",
    ),
    (
        "Fine3",
        "from P.Pass use secret, ℕ, suc\nx : ℕ\nx = suc secret\n",
    ),
    ("Fine4", "from P.PassD use secret, shut\n"),
    ("Fine5", "from P.A use Col\nx : Col\nx = P.A.shut\n"),
    (
        "Fine6",
        "from P.A use IsRed, openrs\nx : IsRed\nx = search openrs\n",
    ),
    (
        "Fine7",
        "use P.A\nfrom P.A use Col\nf : Col → Col\nf A.red = P.A.Col.blue\nf P.A.Col.blue = A.red\n",
    ),
    // U: a `use` line names a private module, or goes through one.
    ("U1", "from P.Hid use secret\n"),
    ("U2", "from P use Hid\n"),
    ("U3", "from P use Hid.secret\n"),
    ("U4", "from P.A.In use t\n"),
    ("U5", "from P.Hid.Deep use t\n"),
    ("U6", "from package.P.Hid use secret\n"),
    ("U7", "from P.«Hid» use secret\n"),
    // R: a `use` line names a private row of a module that is open.
    ("R1", "from P.A use hid\n"),
    ("R2", "from P.A use H\n"),
    ("R3", "from P.A.H use secret\n"),
    ("R4", "from P.A use secret\n"),
    ("R5", "from P.A use PrivT\n"),
    ("R6", "from P.A use pc\n"),
    ("R7", "from P.A use PrivR\n"),
    ("R8", "from P.A use Rec.privf\n"),
    ("R9", "from P.A use «hid»\n"),
    ("R10", "from P.A use hidwide\n"),
    ("R11", "from P.PassD use own\n"),
    ("R12", "from P.PassD use H\n"),
    ("R13", "from P.PassD use wide\n"),
    // Q: a term or a pattern goes to a private row through the module's name.
    ("Q1", "use P.A\nfrom P.A use Col\nx : Col\nx = A.hid\n"),
    ("Q2", "use P.A\nx : A.H.ℕ\nx = A.H.secret\n"),
    ("Q3", "use P.A\nx : Type 0\nx = A.PrivT\n"),
    ("Q4", "use P.PassD as D\nx : Type 1\nx = D.own\n"),
    (
        "Q5",
        "use P.A\nfrom P.A use PT, Col, red\nf : PT → Col\nf A.pc = red\n",
    ),
    // W: it goes to one by a whole path, beside a line that names the module.
    ("W1", "from P.A use Col\nx : Col\nx = P.A.hid\n"),
    ("W2", "from P.A use Col\nx : Type 0\nx = P.A.H.ℕ\n"),
    (
        "W3",
        "from P.A use Col\nx : Type 0\nx = package.P.A.PrivT\n",
    ),
    (
        "W4",
        "from P.A use PT, Col, red\nf : PT → Col\nf P.A.PrivT.pc = red\n",
    ),
    // P: it goes to a private module or row by a path, with no line that names the module.
    ("FineP1", "x : P.A.Col\nx = P.A.red\n"),
    ("FineP2", "use P.Pass\nx : Pass.ℕ\nx = P.Pass.secret\n"),
    ("P1", "x : Type 0\nx = P.Hid.ℕ\n"),
    ("P2", "x : Type 1\nx = P.A.In.t\n"),
    ("P3", "x : Type 1\nx = P.Hid.Deep.t\n"),
    ("P4", "x : Type 1\nx = package.P.Hid.Deep.t\n"),
    ("P5", "use P.A\nx : Type 1\nx = A.In.t\n"),
    ("P6", "x : P.A.Col\nx = P.A.hid\n"),
    ("P7", "x : Type 0\nx = P.A.H.ℕ\n"),
    ("P8", "x : Type 0\nx = P.A.PrivT\n"),
    ("P9", "x : P.A.IsRed\nunfolding P.A.shut\nx = refl\n"),
    ("P10", "f : P.A.PT → P.A.Col\nf P.A.PrivT.pc = P.A.red\n"),
    // F: a definition that came shut is unfolded, or the right to unfold it is claimed.
    (
        "F1",
        "from P.A use IsRed, shut\nx : IsRed\nunfolding shut\nx = refl\n",
    ),
    (
        "F2",
        "from P.A use IsRed, shut\nx : IsRed\nx = unfold shut in refl\n",
    ),
    (
        "F3",
        "from P.A use IsRed\nfrom P.Pass use shut\nx : IsRed\nunfolding shut\nx = refl\n",
    ),
    (
        "F4",
        "from P.A use IsRed\nfrom P.PassD use shut\nx : IsRed\nunfolding shut\nx = refl\n",
    ),
    ("F5", "unfoldable from P.A use shut\n"),
    (
        "F6",
        "from P.Pass use secret, ℕ, suc, zero\nx : Id ℕ secret (suc zero)\nunfolding secret\nx = refl\n",
    ),
    (
        "F7",
        "from P.PassD use ownabs\nx : Id (Type 1) ownabs (Type 0)\nunfolding ownabs\nx = refl\n",
    ),
    (
        "F8",
        "from P.A use IsRed, shut\nx : IsRed\nunfolding P.A.shut\nx = refl\n",
    ),
    (
        "F9",
        "from P.A use IsRed, lem\nx : IsRed\nunfolding lem\nx = refl\n",
    ),
    (
        "F10",
        "from P.A use Col, IsRed, shut\nx : (f : Col → Col) (e : (c : Col) (i : 𝕀) → Col [ i = 0 ↦ f c | i = 1 ↦ c ]) → IsRed\nx f e = simp (e, shut) refl\n",
    ),
    // D: a private field is projected, or a value is made of a record that has one.
    ("D1", "from P.A use Col, mk\nx : Col\nx = mk.privf\n"),
    (
        "D2",
        "from P.A use Col, red, Rec\nx : Rec\nx = record { openf = red; privf = red }\n",
    ),
    // T: a tactic or a ruleset is given a private lemma, or a private ruleset is named.
    (
        "T1",
        "use P.A\nfrom P.A use IsRed\nx : IsRed\nx = search A.privlem\n",
    ),
    (
        "T2",
        "use P.A\nfrom P.A use IsRed\nx : IsRed\nx = simp A.privlem refl\n",
    ),
    ("T3", "use P.A\nruleset rs = (A.privlem)\n"),
    ("T4", "from P.A use hidrs\n"),
    (
        "T5",
        "use P.A\nfrom P.A use IsRed\nx : IsRed\nx = search A.hidrs\n",
    ),
];

#[test]
fn an_outsider_reaches_nothing_private() {
    attack(vec![p()], OUTSIDE, &[]);
}

#[test]
fn an_outsider_that_is_the_checked_text_reaches_nothing_private() {
    attack_alone(&[p()], OUTSIDE);
}

/// `Y.E` has a child, and its plug-in makes no text for it. A name behind it is told the plug-in's reason, by a path as by a `use` line (by a
/// path it was told what a misspelled path is told).
#[test]
fn a_name_behind_a_module_that_its_plug_in_does_not_make_is_told_the_plug_ins_reason() {
    let y = Tree::new("Y", vec![node("Y.E"), text("Y.E.Kid", TT)]);
    let files = [
        ("ByAPath", "a : Type 1\na = Y.E.x\n"),
        ("ByALine", "from Y.E use x\n"),
    ];
    let roots = strings(&["ByAPath", "ByALine"]);
    let held = check(Files::memory(&files), vec![y], roots.clone(), None);
    for name in &roots {
        let said = &of(&held, name).1;
        assert!(
            said.contains("the plug-in makes no `Y.E`"),
            "{name}: {said}"
        );
    }
}

/// [`p`] with attacks among its own modules. The `X` stand beside `P.A` and `P.Hid`: they may name `P.Hid` but not pass it on, and
/// are outsiders to `P.A`. The `Y` stand below `P.A`: they may name its private rows but not pass them on.
fn inside() -> Tree {
    p().with(vec![
        text("P.X1", "pub use P.Hid as H\n"),
        text("P.X2", "pub from P use Hid\n"),
        text("P.X3", "use P.Hid as H\npub use P.Hid as H\n"),
        text("P.X4", "pub from P use Hid.secret, Hid\n"),
        text("P.X5", "pub use P.A.In\n"),
        text("P.X6", "from P.A use hid\n"),
        text("P.X7", "from P.A use Col\nx : Col\nx = P.A.hid\n"),
        text("P.X8", "unfoldable pub from P.A use shut\n"),
        text("P.X9", "unfoldable pub from P.Hid use secret\n"),
        text("P.FineDeep", "pub use P.Hid.Deep\n"),
        text(
            "P.FineAlias",
            "use P.Hid as H\n\nabbrev pub n : Type 0\nn = H.ℕ\n",
        ),
        text(
            "P.FineLoose",
            "unfoldable pub from P.Hid use loose\npub from P.Hid use ℕ, suc, zero\n",
        ),
        text("P.A.Y1", "pub from P.A use hid\n"),
        text("P.A.Y2", "pub from P.A use H\n"),
        text("P.A.Y3", "pub from P.A use PrivT\n"),
        text("P.A.Y4", "pub from P.A use PrivT.pc\n"),
        text("P.A.Y5", "pub from P.A use Rec.privf\n"),
        text("P.A.Y6", "pub use P.A.In\n"),
        text("P.A.Y7", "from P.A use hid\npub from P.A use hid\n"),
        text("P.A.Y8", "unfoldable pub from P.A use hidwide\n"),
        // (it may unfold `shut` only for where it stands, which is no right to pass on)
        text("P.A.Y9", "unfoldable pub from P.A use shut\n"),
        text("P.A.FineShut", "pub from P.A use shut\n"),
        text("P.A.FineOwn", "from P.A use hid\nuse P.A.In\n"),
        text("P.A.FineVia", "pub from P.A use H.secret as viaH\n"),
    ])
}

/// Modules outside the tree of [`inside`], which go through its controls. One that imported a refused module would be refused for that,
/// and try nothing.
const AFTER_INSIDE: &[(&str, &str)] = &[
    (
        "N1",
        "from P.A use IsRed\nfrom P.A.FineShut use shut\nx : IsRed\nunfolding shut\nx = refl\n",
    ),
    ("N2", "from P.A.FineOwn use hid\n"),
    ("N3", "from P.A.FineOwn use In\n"),
    ("N4", "from P.A.FineOwn.In use t\n"),
    ("N5", "use P.A.FineOwn\nx : Type 1\nx = FineOwn.In.t\n"),
    ("N6", "from P.FineAlias use H\n"),
    ("N7", "from P.FineAlias.H use secret\n"),
    ("Fine1", "from P.FineDeep.Deep use t\n"),
    (
        "Fine2",
        "from P.FineLoose use loose, ℕ, suc, zero\nx : Id ℕ loose (suc zero)\nunfolding loose\nx = refl\n",
    ),
    ("Fine3", "from P.A.FineVia use viaH\n"),
];

#[test]
fn a_module_of_the_tree_passes_on_nothing_private() {
    attack(vec![inside()], AFTER_INSIDE, &[]);
}

#[test]
fn the_checked_text_gets_nothing_private_through_a_module_of_the_tree() {
    attack_alone(&[inside()], AFTER_INSIDE);
}

/// The host gives the checked text its name, so the text stands below what that name is below, name by name: `P.AEvil` is not below
/// `P.A`. The name is not held to the children that the plug-in states.
#[test]
fn the_text_that_is_checked_stands_where_its_name_says() {
    attack_alone(
        &[p()],
        &[
            ("P.Fine", "from P.Hid use secret\n"),
            ("P.Hid.Fine", "from P.Hid use secret\n"),
            ("P.A.Fine", "from P.A use hid\n"),
            ("P.B", "from P.A use hid\n"),
            ("P.AEvil", "from P.A use hid\n"),
            ("PEvil", "from P.Hid use secret\n"),
        ],
    );
}

/// An entry that a host opens stands below what its name is below, as a checked text does. Each row says what each import line
/// gave: `-` refused, `pub` the `pub` rows, `all` every row.
#[test]
fn an_entry_stands_where_its_name_says() {
    const MODULES: [&str; 4] = ["P.Hid", "P.Hid.Deep", "P.A", "P.A.In"];
    for (host, expected) in [
        ("Host", ["-", "-", "pub", "-"]),
        ("PEvil", ["-", "-", "pub", "-"]),
        ("P", ["pub", "pub", "pub", "-"]),
        ("P.Evil", ["pub", "pub", "pub", "-"]),
        ("P.AEvil", ["pub", "pub", "pub", "-"]),
        ("P.Hid.Evil", ["all", "pub", "pub", "-"]),
        ("P.A.Evil", ["pub", "pub", "all", "pub"]),
        ("P.A.In.Evil", ["pub", "pub", "all", "all"]),
    ] {
        let given = antt_terms::with_large_stack(move |stack| {
            let lines = MODULES.map(|module| ImportLine {
                module: module.to_string(),
                at: Span::default(),
            });
            let mut resolve = over(Box::new(MemoryModules(Map::default())), vec![p()]);
            let opened = Entry::open(host, &lines, &mut resolve, CheckOptions::on(stack));
            let opened = opened.unwrap_or_else(|_| panic!("the session opens"));
            MODULES.map(|module| match opened.import(module).expect("a line") {
                Err(_) => "-",
                Ok(table) if table.whole => "all",
                Ok(_) => "pub",
            })
        });
        assert_eq!(given, expected, "{host}: {MODULES:?}");
    }
}

/// A `use` line that is handed over as data is read as a text's is, so the attacks of [`inside`] are not tried again
/// as data.
#[test]
fn a_stated_import_and_another_root_reach_nothing_private() {
    let p = p().with(vec![
        // I: an import is stated, alone or beside a line.
        built("P.I1", &["P.A.In"], &[], &[]),
        built("P.I2", &["P.Hid"], &[("pub", "P.Hid", "H")], &[]),
        built("P.I3", &["P.A.In"], &[("", "P.A.In.t", "")], &[]),
        built("P.I4", &["P.A"], &[("", "P.A.hid", "")], &[]),
        built("P.Fine", &["P.Hid"], &[("", "P.Hid", "H")], &[]),
    ]);
    // Another plug-in's root: texts, stated imports, lines. `Q.P.Hid.Evil` ends like a module below `P.Hid`.
    let q = Tree::new("Q", vec![node("Q.P"), text("Q.P.Hid", "")]).with(vec![
        text("Q.T1", "from P.Hid use secret\n"),
        text("Q.T2", "from P.A use hid\n"),
        built("Q.I1", &["P.Hid"], &[], &[]),
        built("Q.I2", &["P.Hid.Deep"], &[], &[]),
        built("Q.L1", &[], &[("pub", "P.Hid.secret", "")], &[]),
        built("Q.L2", &[], &[("pub", "P.A.hid", "")], &[]),
        built("Q.L3", &[], &[("", "P.Hid.Deep.t", "")], &[]),
        text("Q.P.Hid.Evil", "from P.Hid use secret\n"),
    ]);
    attack(vec![p, q], &[], &[]);
}

/// A `use` line given as data can say whether it brings a module or an item. `F.Lib` passes on an item `K` and a module `K`. A line that says
/// which it brings passes on that row alone, and one that does not say passes on both. A line whose path ends at nothing of its form is refused. A line that comes to say its form
/// makes another module of the one that states it: no cached file outlives that.
#[test]
fn a_line_given_as_data_brings_what_its_form_says() {
    let world = |marks: &str| {
        Tree::new(
            "F",
            vec![
                text("F.A", "abbrev pub K : Type 1\nK = Type 0\n"),
                text("F.Code", "abbrev pub routine : Type 1\nroutine = Type 0\n"),
                text("F.Laws", "pub use F.Code as K\n"),
                text("F.Lib", "pub from F.A use K\npub use F.Laws.K\n"),
                text("F.Shy", "from F.A use K\npub use F.Laws.K\n"),
                built("F.Face", &[], &[(marks, "F.Lib.K", "")], &[]),
                text(
                    "F.Module",
                    "from F.Face.K use routine\n\nx : Type 1\nx = routine\n",
                ),
                text("F.Item", "from F.Face use K\n\nx : Type 1\nx = K\n"),
            ],
        )
    };
    let roots = strings(&["F.Face", "F.Module", "F.Item"]);
    let rows = [
        ("pub", true, true),
        ("pub as-item", false, true),
        ("pub as-module", true, false),
    ];
    let holds = |held: &[Held], (marks, module, item): (&str, bool, bool), when: &str| {
        assert_eq!(of(held, "F.Face").1, "", "{marks} {when}");
        let got = ["F.Module", "F.Item"].map(|reader| of(held, reader).1.is_empty());
        assert_eq!(got, [module, item], "{marks} {when}: {held:?}");
    };
    for row in rows {
        let held = check(Files::memory(&[]), vec![world(row.0)], roots.clone(), None);
        holds(&held, row, "with no cache");
    }
    for way in WAYS {
        let dir = TempDir::new(&format!("form-{}-{}", way.0, way.1));
        for row in rows.into_iter().chain(rows) {
            let cache = Some((dir.0.clone(), way));
            let held = check(Files::memory(&[]), vec![world(row.0)], roots.clone(), cache);
            holds(&held, row, &said(way));
        }
    }
    // (one module by two lines is one row, `pub` if either line is, whichever stands first)
    for lines in [
        [
            ("as-module", "F.Lib.K", ""),
            ("pub as-module", "F.Lib.K", ""),
        ],
        [
            ("pub as-module", "F.Lib.K", ""),
            ("as-module", "F.Lib.K", ""),
        ],
    ] {
        let mut tree = world("pub");
        *tree.at("F.Face") = built("F.Face", &[], &lines, &[]);
        let roots = strings(&["F.Face", "F.Module"]);
        let held = check(Files::memory(&[]), vec![tree], roots, None);
        assert_eq!(of(&held, "F.Module").1, "", "{lines:?}");
    }
    // what has nothing of the line's form: a row that denotes a module, a module by its own path, an item
    for (marks, path, says) in [
        (
            "as-item",
            "F.Laws.K",
            "`F.Laws.K` is a module, and `F.Laws` has no item of that name: this `use` line is given as one that brings an item (`LeafForm::Item`). To bring the module, give it as `LeafForm::Module`",
        ),
        (
            "as-item",
            "F.Code",
            "`F.Code` is a module, and no item has that path: this `use` line is given as one that brings an item (`LeafForm::Item`). To bring the module, give it as `LeafForm::Module`",
        ),
        (
            "as-module",
            "F.A.K",
            "`F.A.K` is an item and no module: this `use` line is given as one that brings a module (`LeafForm::Module`). To bring the item, give it as `LeafForm::Item`",
        ),
        // (what is nothing at all, and an item that is private beside a module that is not, are told as ever)
        ("as-item", "Nope.K", "module `Nope.K`: not found"),
        ("as-item", "F.Shy.K", "it is private to"),
    ] {
        let mut tree = world("pub");
        *tree.at("F.Face") = built("F.Face", &[], &[(marks, path, "")], &[]);
        let held = check(Files::memory(&[]), vec![tree], strings(&["F.Face"]), None);
        let wrong = &of(&held, "F.Face").1;
        assert!(wrong.contains(says), "{marks} {path}: {wrong}");
    }
    // the first two as data (`crate::matter::scope`)
    for (path, whole, in_the_table_of) in [
        ("F.Laws.K", "F.Code", Some("F.Laws")),
        ("F.Code", "F.Code", None),
    ] {
        let mut tree = world("pub");
        *tree.at("F.Face") = built("F.Face", &[], &[("as-item", path, "")], &[]);
        antt_terms::with_large_stack(move |stack| {
            use crate::matter::Matter;
            use crate::matter::scope::{Finding, ToBringTheModule};
            let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
            let (roots, opts) = (strings(&["F.Face"]), CheckOptions::on(stack));
            let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
            let face = (c.modules.iter().find(|m| m.name == "F.Face")).expect("it is reported");
            let e = face.stopped.as_ref().expect("it stopped");
            let Some(Matter::Scope(finding)) = e.message.matter() else {
                panic!("no matter: {}", e.words())
            };
            let Finding::EndsAtAModule {
                path: ends_at,
                table,
                instead: ToBringTheModule::GiveItAsAModule,
            } = &**finding
            else {
                panic!("{finding:?}")
            };
            assert_eq!(
                (ends_at.0.whole(), ends_at.0.spelled()),
                (Some(whole), path)
            );
            assert_eq!(
                table.as_ref().map(|t| (t.0.whole(), t.0.spelled())),
                in_the_table_of.map(|t| (Some(t), t))
            );
        });
    }
    // the third of these as data: a line that is given as data is told of no line to write
    let mut tree = world("pub");
    *tree.at("F.Face") = built("F.Face", &[], &[("pub as-module", "F.A.K", "")], &[]);
    antt_terms::with_large_stack(move |stack| {
        use crate::matter::Matter;
        use crate::matter::scope::{Came, Finding, ToBring};
        let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
        let (roots, opts) = (strings(&["F.Face"]), CheckOptions::on(stack));
        let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
        let face = (c.modules.iter().find(|m| m.name == "F.Face")).expect("it is reported");
        let e = face.stopped.as_ref().expect("it stopped");
        let Some(Matter::Scope(finding)) = e.message.matter() else {
            panic!("no matter: {}", e.words())
        };
        let Finding::EndsAtNoModule { leaf, write } = &**finding else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (write, &leaf.came, &leaf.to_bring, leaf.public),
            (&None, &Came::AsData, &Some(ToBring::AModule), true)
        );
        assert_eq!(
            (leaf.taken_from.0.whole(), leaf.name.whole()),
            (Some("F.A"), Some("F.A.K"))
        );
        assert_eq!(
            e.message.finding(),
            "`F.A.K` is an item and no module: this `use` line is given as one that brings a module (`LeafForm::Module`). To bring the item, give it as `LeafForm::Item`"
        );
    });
    // a name that a child of the module has: the finding says whether the plug-in gives that child, or a `mod` line of the text declares it
    for (made, given) in [
        (text("F.G", "from F.A use K as kid\n"), true),
        (file("F.G", "mod kid\nfrom F.A use K as kid\n"), false),
    ] {
        let a = text("F.A", "abbrev pub K : Type 1\nK = Type 0\n");
        let tree = Tree::new("F", vec![a, made, text("F.G.kid", "")]);
        antt_terms::with_large_stack(move |stack| {
            use crate::matter::Matter;
            use crate::matter::scope::Finding;
            let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
            let (roots, opts) = (strings(&["F.G"]), CheckOptions::on(stack));
            let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
            let g = (c.modules.iter().find(|m| m.name == "F.G")).expect("it is reported");
            let e = g.stopped.as_ref().expect("it stopped");
            let Some(Matter::Scope(finding)) = e.message.matter() else {
                panic!("no matter: {}", e.words())
            };
            let Finding::UnderAChildsName { given: says, .. } = &**finding else {
                panic!("{finding:?}")
            };
            assert_eq!(*says, given);
        });
    }
}

/// A name in the braces of a tree that a host gives with a term is an item, as on a file's `use` line. `F.Lib` passes on an item and a
/// module under `K`, and under `Unit`, which the prelude has too; a module alone under `Only`, and under `Dec`, which is a type of the prelude's.
#[test]
fn a_name_in_the_braces_of_a_tree_that_comes_with_a_term_is_an_item() {
    let on = |name: &str, module: &str, items: &[&str], ty: &str, body: &str| {
        guest(name, &[module], &[(module, items)], ty, body)
    };
    let tree = Tree::new(
        "F",
        vec![
            text(
                "F.A",
                "pub data K : Type 0 where\n  k : K\n\npub data Unit : Type 0 where\n  one : Unit\n",
            ),
            text("F.Code", "from F.A use K, k\n\npub routine : K\nroutine = k\n"),
            text("F.More", "from F.A use K, k\n\npub more : K\nmore = k\n"),
            text("F.Only", "from F.A use K, k\n\npub lone : K\nlone = k\n"),
            text("F.Extra", "from F.A use K, k\n\npub extra : K\nextra = k\n"),
            text(
                "F.Lib",
                "pub from F.A use K, k, Unit, one\npub use F.Code as K\npub use F.More as Unit\npub use F.Only\npub use F.Extra as Dec\n",
            ),
            text("F.Shy", "from F.A use K\npub use F.Code as K\n"),
            text("F.Deep", "pub use F.Lib\n"),
            // (a pair whose name needs an escape; `routine` is a constructor of the type, and a definition of the module's that computes to the other one)
            text(
                "F.E",
                "pub data a_b : Type 0 where\n  ab : a_b\n  routine : a_b\n",
            ),
            text(
                "F.Ecode",
                "from F.E use a_b, ab\n\nabbrev pub routine : a_b\nroutine = ab\n",
            ),
            text("F.Esc", "pub from F.E use a_b, ab\npub use F.Ecode as a_b\n"),
            text(
                "F.Pick",
                "from F.A use K, Unit\nfrom F.E use a_b, ab, routine\n\nabbrev pub pick : a_b → Type 0\npick ab = K\npick routine = Unit\n",
            ),
        ],
    )
    .with(vec![
        // the item comes: `k` is of the data type, and `one` of no record of the prelude's
        on("F.Pair", "F.Lib", &["K", "k"], "K", "k"),
        on("F.Prelude", "F.Lib", &["Unit", "one"], "Unit", "one"),
        on("F.Renamed", "F.Lib", &["K as L", "k"], "L", "k"),
        on("F.Through", "F.Deep", &["Lib.K", "Lib.k"], "K", "k"),
        // and the module does not
        on("F.NoModule", "F.Lib", &["K"], "K", "K.routine"),
        // (so under a name that needs an escape)
        on("F.Escaped", "F.Esc", &["a_b"], "a_b", "a_b.routine"),
        guest(
            "F.EscapedMember",
            &["F.Esc", "F.Pick", "F.A"],
            &[("F.Esc", &["a_b"]), ("F.Pick", &["pick"]), ("F.A", &["one"])],
            "pick a_b.routine",
            "one",
        ),
        // the whole path of the module that a leaf names is read, and leads on through the module's row
        on("F.Qualified", "F.Lib", &["K"], "K", "F.Lib.k"),
        on("F.Behind", "F.Lib", &["K"], "K", "F.Lib.K.routine"),
        // a module and no item; and what the module has, by a path through it
        on("F.Module", "F.Lib", &["Only"], "Type 1", "Type 0"),
        on("F.Listed", "F.Lib", &["K", "Only.lone"], "K", "lone"),
        // (so under a name that the prelude gives a type)
        on("F.LikeAType", "F.Lib", &["Dec"], "Type 1", "Type 0"),
        // (and where an earlier leaf has given that module its name)
        guest(
            "F.NamedBefore",
            &["F.Only", "F.Lib"],
            &[("F.Only", &[]), ("F.Lib", &["Only"])],
            "Type 1",
            "Type 0",
        ),
        // an item may share its characters with another leaf's name for a module, with the marks of an escape or without, in either order
        guest(
            "F.UnderAModulesName",
            &["F.Ecode", "F.E"],
            &[("F.Ecode as a_b", &[]), ("F.E", &["a_b"])],
            "Type 1",
            "Type 0",
        ),
        guest(
            "F.LikeAListedName",
            &["F.E", "F.Ecode"],
            &[("F.E", &["a_b"]), ("F.Ecode as a_b", &[])],
            "Type 1",
            "Type 0",
        ),
        // (beside an item that is there and private, the refusal is that of a private name)
        on("F.Private", "F.Shy", &["K"], "Type 1", "Type 0"),
    ]);
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree.clone()], roots, None);
    let rows = [
        ("F.Pair", ""),
        ("F.Prelude", ""),
        ("F.Renamed", ""),
        ("F.Through", ""),
        (
            "F.NoModule",
            "`K.routine`: data type `K` has no constructor `routine`",
        ),
        ("F.Escaped", ""),
        ("F.EscapedMember", ""),
        ("F.Qualified", ""),
        ("F.Behind", ""),
        (
            "F.Module",
            "`F.Lib.Only` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use F.Lib.Only`",
        ),
        ("F.Listed", ""),
        (
            "F.NamedBefore",
            "`F.Lib.Only` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use F.Lib.Only`",
        ),
        (
            "F.LikeAType",
            "`F.Lib.Dec` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use F.Lib.Dec`",
        ),
        ("F.UnderAModulesName", ""),
        ("F.LikeAListedName", ""),
        (
            "F.Private",
            "module `F.Shy` has no `K` that can be named from here: it is private to",
        ),
    ];
    // (of a refusal, how it begins)
    let found = rows.map(|(name, says)| match &*of(&held, name).1 {
        wrong if !says.is_empty() && wrong.starts_with(says) => (name, says),
        wrong => (name, wrong),
    });
    assert_eq!(found, rows);
    // a finding at such a leaf says what the name is to bring
    antt_terms::with_large_stack(move |stack| {
        use crate::matter::Matter;
        use crate::matter::scope::{Came, Finding, ToBring, ToBringTheModule};
        let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
        let (roots, opts) = (strings(&["F.Private", "F.Module"]), CheckOptions::on(stack));
        let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
        // (a name in braces that ends at a module)
        let listing = (c.modules.iter().find(|m| m.name == "F.Module")).expect("it is reported");
        let e = (listing.stopped.as_ref())
            .or_else(|| listing.decls.iter().find_map(|d| d.errors.first()))
            .expect("it is refused");
        let Some(Matter::Scope(finding)) = e.message.matter() else {
            panic!("no matter: {}", e.words())
        };
        let Finding::EndsAtAModule {
            path,
            table,
            instead: ToBringTheModule::Write { write, .. },
        } = &**finding
        else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (path.0.whole(), path.0.spelled(), &*write.path),
            (Some("F.Only"), "F.Lib.Only", "F.Lib.Only")
        );
        let table = table.as_ref().expect("the path ends at a row");
        assert_eq!(
            (table.0.whole(), table.0.spelled()),
            (Some("F.Lib"), "F.Lib")
        );
        let private = (c.modules.iter().find(|m| m.name == "F.Private")).expect("it is reported");
        let e = private.stopped.as_ref().expect("it stopped");
        let Some(Matter::Scope(finding)) = e.message.matter() else {
            panic!("no matter: {}", e.words())
        };
        let Finding::NoSuchName { leaf, .. } = &**finding else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (&leaf.came, &leaf.to_bring),
            (&Came::Written, &Some(ToBring::AnItem))
        );
    });
}

/// One thing under one name, where the item stands in marks: a filled module and a text under a plug-in's root are refused it as they are a plain one. What a filled
/// module declares, beside a module that a stated line brings and beside a child that is given; and what a text brings, beside a child that is given.
#[test]
fn a_host_is_refused_an_item_in_marks_beside_a_module_of_its_characters() {
    let tree = Tree::new(
        "F",
        vec![
            text("F.Code", "abbrev pub free : Type 1\nfree = Type 0\n"),
            text("F.E", "pub data a_b : Type 0 where\n  ab : a_b\n"),
        ],
    )
    .with(vec![
        built(
            "F.Declares",
            &[],
            &[("as-module", "F.Code", "a_b")],
            &[("a_b", "")],
        ),
        built("F.Parent", &[], &[], &[("a_b", "")]),
        text("F.Parent.a_b", ""),
        text("F.Brings", "from F.E use a_b\n"),
        text("F.Brings.a_b", ""),
    ]);
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let rows = [
        (
            "F.Declares",
            "`a_b` is already a name of this module (a `use` line brings a module under it)",
        ),
        (
            "F.Parent",
            "`a_b` is already a name of this module (the library has a child module of that name)",
        ),
        (
            "F.Brings",
            "`a_b` is already a name of this module (it has a child module of that name)",
        ),
    ];
    // (of a refusal, how it begins)
    let found = rows.map(|(name, says)| match &*of(&held, name).1 {
        wrong if wrong.starts_with(says) => (name, says),
        wrong => (name, wrong),
    });
    assert_eq!(found, rows);
}

/// How a host's leaves, a module that is filled and a child that is given hold a module's name against an item's, however either is written.
#[test]
fn a_host_is_held_to_names_by_their_characters() {
    let tree = Tree::new(
        "F",
        vec![
            text("F.A", "pub data K : Type 0 where\n  k : K\n"),
            text(
                "F.Code",
                "from F.A use K, k\n\npub routine : K\nroutine = k\n",
            ),
            text("F.E", "pub data a_b : Type 0 where\n  ab : a_b\n"),
        ],
    )
    .with(vec![
        // a name that mixes an escape and a hole may stand beside another leaf's name for a module, in either order, as in a file
        guest(
            "F.MixedAfter",
            &["F.Code", "F.A"],
            &[("F.Code as a_b_c", &[]), ("F.A", &["k as a_b_c"])],
            "Type 1",
            "Type 0",
        ),
        guest(
            "F.MixedBefore",
            &["F.A", "F.Code"],
            &[("F.A", &["k as a_b_c"]), ("F.Code as a_b_c", &[])],
            "Type 1",
            "Type 0",
        ),
        // a module's name is one atom, whatever its characters would be as an operator's name
        guest(
            "F.DigitEscaped",
            &["F.Code", "F.A"],
            &[("F.Code as count_0", &[]), ("F.A", &["K"])],
            "K",
            "count_0.routine",
        ),
        guest(
            "F.TwoHoles",
            &["F.Code", "F.A"],
            &[("F.Code as a__b", &[]), ("F.A", &["K"])],
            "K",
            "a__b.routine",
        ),
        guest(
            "F.AWord",
            &["F.Code", "F.A"],
            &[("F.Code as data_x", &[]), ("F.A", &["K"])],
            "K",
            "data_x.routine",
        ),
        // so too the module's own name, of one segment, with another name and with none
        guest(
            "F.ModuleWord",
            &["count_0"],
            &[("count_0", &[])],
            "Type 1",
            "count_0.x",
        ),
        guest(
            "F.ModuleWordAs",
            &["count_0"],
            &[("count_0 as Z", &[])],
            "Type 1",
            "Z.x",
        ),
        // the leaves of a term's `use` trees go by the file's rule: behind `a_b.` the item's members come first, then the module's names
        ghost(
            "F.LeafMember",
            &["package.F.E.{a_b}", "package.F.Code as a_b"],
            "a_b",
            "a_b.ab",
        ),
        ghost(
            "F.LeafOfTheModule",
            &[
                "package.F.A.{K}",
                "package.F.E.{a_b}",
                "package.F.Code as a_b",
            ],
            "K",
            "a_b.routine",
        ),
        // One thing under one name, where the item stands in marks: refused as a plain one is (`crate::scope::takes_the_name`).
        // What a filled module declares, beside a module that a stated line brings and beside a child that is given
        built(
            "F.Declares",
            &[],
            &[("as-module", "F.Code", "a_b")],
            &[("a_b", "")],
        ),
        built("F.Parent", &[], &[], &[("a_b", "")]),
        text("F.Parent.a_b", ""),
        // what a text brings, beside a child that is given
        text("F.Brings", "from F.E use a_b\n"),
        text("F.Brings.a_b", ""),
    ]);
    let roots = tree.tried.clone();
    // (a root that has a text of its own)
    let digit = Tree {
        root: "count_0".into(),
        mods: vec![text("count_0", "pub x : Type 1\nx = Type 0\n")],
        tried: Vec::new(),
    };
    let held = check(Files::memory(&[]), vec![tree, digit], roots, None);
    let rows = [
        ("F.MixedAfter", ""),
        ("F.MixedBefore", ""),
        ("F.DigitEscaped", ""),
        ("F.TwoHoles", ""),
        ("F.AWord", ""),
        ("F.ModuleWord", ""),
        ("F.ModuleWordAs", ""),
        ("F.LeafMember", ""),
        ("F.LeafOfTheModule", ""),
        (
            "F.Declares",
            "`a_b` is already a name of this module (a `use` line brings a module under it)",
        ),
        (
            "F.Parent",
            "`a_b` is already a name of this module (the library has a child module of that name)",
        ),
        (
            "F.Brings",
            "`a_b` is already a name of this module (it has a child module of that name)",
        ),
    ];
    // (of a refusal, how it begins)
    let found = rows.map(|(name, says)| match &*of(&held, name).1 {
        wrong if !says.is_empty() && wrong.starts_with(says) => (name, says),
        wrong => (name, wrong),
    });
    assert_eq!(found, rows);
}

/// A file whose `use` leaf ends at a spelling is held to all that the table says of that spelling, found or not ([`crate::scope::Asked`]). `F.Lib` passes on a module `K`, and comes
/// to pass on an item `K` too: each reader's cached file goes, whatever the form of its leaf, and a file that asks for another spelling keeps its own.
#[test]
fn a_cached_file_does_not_outlive_an_item_that_comes_beside_a_module() {
    let world = |lib: &str| {
        Tree::new(
            "F",
            vec![
                text(
                    "F.A",
                    "abbrev pub K : Type 1\nK = Type 0\n\nabbrev pub other : Type 1\nother = Type 0\n",
                ),
                text("F.Code", "abbrev pub routine : Type 1\nroutine = Type 0\n"),
                text("F.Lib", lib),
                text("F.Plain", "use F.Lib.K\n\nx : Type 1\nx = K.routine\n"),
                text(
                    "F.Goes",
                    "from F.Lib.K use routine\n\nx : Type 1\nx = routine\n",
                ),
                built("F.Data", &[], &[("pub", "F.Lib.K", "")], &[]),
                text("F.Fine", "from F.Lib use other\n\nx : Type 1\nx = other\n"),
            ],
        )
    };
    let before = "pub use F.Code as K\npub from F.A use other\n";
    let after = "pub use F.Code as K\npub from F.A use other\npub from F.A use K\n";
    let readers = ["F.Plain", "F.Goes", "F.Data"];
    let roots = strings(&["F.Plain", "F.Goes", "F.Data", "F.Fine"]);
    for way in WAYS {
        let dir = TempDir::new(&format!("beside-{}-{}", way.0, way.1));
        let run = |lib: &str| {
            let cache = Some((dir.0.clone(), way));
            check(Files::memory(&[]), vec![world(lib)], roots.clone(), cache)
        };
        for cached in [false, true] {
            control(&dir.0);
            let held = run(before);
            for root in &roots {
                accepted(&held, root, cached, &format!("before, {}", said(way)));
            }
        }
        let held = run(after);
        for reader in readers {
            accepted(&held, reader, false, &format!("after, {}", said(way)));
        }
        accepted(&held, "F.Fine", true, &format!("after, {}", said(way)));
    }
}

/// The library `S` of the tests on the leaves that come with a term: `S.Root` is a text whose `mod` lines are read, `root` its header.
fn specs(root: &str) -> Tree {
    Tree::new(
        "S",
        vec![
            file("S.Root", root),
            text("S.Root.Near", "pub data N : Type 0 where\n  n : N\n"),
            text("S.Root.Hid", "pub data H : Type 0 where\n  h : H\n"),
            text("S.Root.Alias", "pub data T : Type 0 where\n  other : T\n"),
            text(
                "S.Root.Same",
                "pub data Same : Type 0 where\n  same : Same\n\nabbrev pub other : Type 1\nother = Type 0\n",
            ),
            text(
                "S.Root.Mixed",
                "pub data G : Type 0 where\n  g : G\n\ndata W : Type 0 where\n  w : W\n",
            ),
            text(
                "S.Far",
                "pub data T : Type 0 where\n  t : T\n\npub data U : Type 0 where\n  u : U\n",
            ),
            text("S.Other", "pub data O : Type 0 where\n  o : O\n"),
            text("S.Syn", ""),
            file("S.Bad", "pub use S.Nowhere as K\n"),
            file("S.BadInPrivate", "use S.Nowhere as K\n"),
        ],
    )
}

fn library_l() -> Tree {
    Tree::new(
        "L",
        vec![text("L.M", "pub data D : Type 0 where\n  d : D\n")],
    )
}

const ROOT: &str = "pub mod Near\nmod Hid\npub use S.Far as Alias\nuse S.Other as Own\npub from S.Far use T as A\n";

/// A leaf of a `use` tree that comes with a term is read as a file's is, and its first name is a library's. What the module may name goes by where the module
/// itself stands.
#[test]
fn a_leaf_that_comes_with_a_term_is_read_as_a_files_and_begins_at_a_library() {
    let root = format!("{ROOT}pub mod Mixed\npub mod Same\n");
    let tried = vec![
        // a module's items, under a new name too, and the module itself
        ghost("F.Items", &["S.Root.Near.{N, n}"], "N", "n"),
        ghost("F.Renamed", &["S.Root.Near.{N, n as m}"], "N", "m"),
        ghost("F.TheModule", &["S.Root.Near"], "Near.N", "Near.n"),
        ghost("F.TheModuleRenamed", &["S.Root.Near as Q"], "Q.N", "Q.n"),
        // a module that another passes on under a name of its own
        ghost("F.Alias", &["S.Root.Alias.{T, t}"], "T", "t"),
        // an item that a module passes on, and a member behind it: a file's rule on members holds
        ghost("F.Member", &["S.Root.A.{t}", "S.Far.{T}"], "T", "t"),
        // several trees
        ghost(
            "F.Two",
            &["S.Root.Near.{N}", "S.Root.Alias.{T, t}"],
            "T",
            "t",
        ),
        // An item that is named like its module; with the module brought too, the two share the spelling as in a file.
        ghost(
            "F.NamedLikeItsModule",
            &["S.Root.Same.{Same, same}"],
            "Same",
            "same",
        ),
        ghost(
            "F.TheModuleThenItsItem",
            &["S.Root.Same", "S.Root.Same.{Same}"],
            "Same",
            "Same.same",
        ),
        ghost(
            "F.TheItemThenItsModule",
            &["S.Root.Same.{Same}", "S.Root.Same"],
            "Same",
            "Same.same",
        ),
        ghost(
            "F.TheModulesNameBehindBoth",
            &["S.Root.Same.{Same}", "S.Root.Same"],
            "Type 1",
            "Same.other",
        ),
        // no qualifier comes with an item's line, and a whole path is read for a module that a line names
        ghost(
            "F.WholePathInATerm",
            &["S.Root.Near.{N}"],
            "N",
            "S.Root.Near.n",
        ),
        // `package.` before a tree does not change which module it names: the first name is a library's with the word and without it
        ghost("F.BehindPackage", &["package.L.M.{D, d}"], "D", "d"),
        ghost("F.NoLibrary", &["Near.{N, n}"], "N", "n"),
        ghost(
            "F.NoLibraryBehindPackage",
            &["package.Near.{N, n}"],
            "N",
            "n",
        ),
        // the module's own children and lines are no scope of its terms'
        ghost("F.Parent", &["kid.{N}"], "Type 1", "Type 0"),
        text("F.Parent.kid", "pub data N : Type 0 where\n  n : N\n"),
        // a line that a refusal advises begins at a library
        ghost("F.Advised", &["S.Far.{T}"], "T", "t"),
        // (the same for a whole path in the term; the second row adds the advised line, and is accepted)
        ghost("F.AdvisedForAPath", &[], "L.M.D", "L.M.d"),
        ghost("F.AdvisedForAPathTaken", &["L.M"], "L.M.D", "L.M.d"),
        // (a term that was read is handed no set that neither its lines nor the host's imports name)
        ghost("F.NoKit", &[], "Unit {0}", "omega"),
        // what is private: the module stands outside
        ghost("F.PrivateChild", &["S.Root.Hid.{H, h}"], "H", "h"),
        ghost("F.PrivateAlias", &["S.Root.Own.{O, o}"], "O", "o"),
        ghost("F.PrivateItem", &["S.Root.Mixed.{W, w}"], "W", "w"),
        // a form that the path does not end in
        ghost("F.AModuleInBraces", &["S.Root.{Near}"], "Type 1", "Type 0"),
        ghost(
            "F.AnItemWithNoBraces",
            &["S.Root.Near.N"],
            "Type 1",
            "Type 0",
        ),
        // (a member goes into the braces with its item; the line that is advised reads back)
        ghost(
            "F.AMemberWithNoBraces",
            &["S.Root.Near.N.n"],
            "Type 1",
            "Type 0",
        ),
        ghost(
            "F.AMemberInBraces",
            &["S.Root.Near.{N.n}", "S.Root.Near.{N}"],
            "N",
            "n",
        ),
        // (behind the author's `package.` the advised line has the word)
        ghost(
            "F.RootedItemWithNoBraces",
            &["package.S.Far.T"],
            "Type 1",
            "Type 0",
        ),
        ghost(
            "F.RootedAModuleInBraces",
            &["package.S.{Far}"],
            "Type 1",
            "Type 0",
        ),
        // a leaf brings syntax, under a new name too
        ghost("F.Syntax", &["S.Syn.{syntax ⟦◌⟧}"], "Type 1", "⟦Type 0⟧"),
        ghost(
            "F.SyntaxRenamed",
            &["S.Syn.{syntax ⟦◌⟧ as ⟪◌⟫}"],
            "Type 1",
            "⟪Type 0⟫",
        ),
        ghost(
            "F.SyntaxOfNoLibrary",
            &["KidSyn.{syntax ⟦◌⟧}"],
            "Type 1",
            "⟦Type 0⟧",
        ),
        // (a child of the filled module's own that is spelled like the library is nothing nearer)
        ghost(
            "F.SyntaxPastAnOwnChild",
            &["S.Syn.{syntax ⟦◌⟧}"],
            "Type 1",
            "⟦Type 0⟧",
        ),
        text("F.SyntaxPastAnOwnChild.S", ""),
        // a plug-in is lent the table of a module that only an item's leaf names, and of no other
        ghost(
            "F.Lent",
            &["S.Syn.{syntax ⟦◌⟧}", "S.Far.{T}"],
            "Type 1",
            "⟦lent S.Far⟧",
        ),
        ghost(
            "F.NotLent",
            &["S.Syn.{syntax ⟦◌⟧}"],
            "Type 1",
            "⟦lent S.Far⟧",
        ),
        // (what a FILE's plug-in is lent has not moved: a module that a line brings, and not one of which a line brings an item)
        text(
            "F.AFileIsLent",
            "from S.Syn use syntax ⟦◌⟧\nuse S.Far\n\nx : Type 1\nx = ⟦lent S.Far⟧\n",
        ),
        text(
            "F.AFileIsNotLent",
            "from S.Syn use syntax ⟦◌⟧\nfrom S.Far use T\n\nx : Type 1\nx = ⟦lent S.Far⟧\n\ny : Type 0\ny = T\n",
        ),
        // below `Prim` a whole path is read for a built-in module that a leaf names, and for no other
        ghost(
            "F.BelowPrim",
            &["Prim.Axiom.{Ac}"],
            "Type 1",
            "Prim.Axiom.Lem",
        ),
        ghost("F.BelowPrimUnnamed", &[], "Type 1", "Prim.Axiom.Lem"),
        // a glob is refused wherever its module stands, stated or not, before its own module's table is read: only a file's header has one
        ghost("F.Glob", &["S.Root.Near.*"], "N", "n"),
        ghost(
            "F.GlobUnstated",
            &["!S.Root.Near.*", "S.Root.Near.{N}"],
            "N",
            "n",
        ),
        ghost("F.GlobOfNoModule", &["S.Nowhere.*"], "Type 1", "Type 0"),
        ghost(
            "F.GlobOfAnOwnChild",
            &["F.GlobOfAnOwnChild.kid.*"],
            "N",
            "n",
        ),
        text(
            "F.GlobOfAnOwnChild.kid",
            "pub data N : Type 0 where\n  n : N\n",
        ),
        // (it is refused in its turn: the leaf before it first)
        ghost(
            "F.GlobBehindABadLeaf",
            &["S.Far.{nope}", "S.Far.*"],
            "Type 1",
            "Type 0",
        ),
        // a leaf that is refused in a module is refused to whoever goes through it, `pub` or not
        ghost(
            "F.ThroughARefusedLeaf",
            &["S.Bad.K.{x}"],
            "Type 1",
            "Type 0",
        ),
        ghost(
            "F.ThroughARefusedPrivateLeaf",
            &["S.BadInPrivate.K.{x}"],
            "Type 1",
            "Type 0",
        ),
        // a leaf that comes with a term and is not stated is read if its module is at hand
        ghost("F.Unstated", &["!S.Far.{T, t}", "S.Far.{U}"], "T", "t"),
        ghost("F.UnstatedNotAtHand", &["!S.Far.{T, t}"], "T", "t"),
    ];
    let f = Tree::new("F", Vec::new()).with(tried);
    // two that stand in `S`'s own tree, below the module to which what they name is private
    let s = specs(&root).with(vec![
        ghost("S.Root.Near.Inside", &["S.Root.Hid.{H, h}"], "H", "h"),
        ghost("S.Root.Mixed.In", &["S.Root.Mixed.{W, w}"], "W", "w"),
    ]);
    let roots: Vec<String> = f.tried.iter().chain(&s.tried).cloned().collect();
    let held = check(
        Files::memory(&[]),
        vec![f, s, library_l()],
        roots.clone(),
        None,
    );
    const GLOB: &str = "` is refused: a glob can stand only in the header of an antt file. List the names that are wanted";
    let glob = |path: &str| format!("the glob of `{path}{GLOB}");
    let globs = [
        glob("S.Root.Near"),
        glob("S.Nowhere"),
        glob("F.GlobOfAnOwnChild.kid"),
    ];
    let rows = [
        ("F.Items", ""),
        ("F.Renamed", ""),
        ("F.TheModule", ""),
        ("F.TheModuleRenamed", ""),
        ("F.Alias", ""),
        (
            "F.Member",
            "`A.t` in module `S.Root` is no item that a `use` line can bring in: `A` has a constructor `t`, but this module does not pass it on under that name",
        ),
        ("F.Two", ""),
        ("F.NamedLikeItsModule", ""),
        ("F.TheModuleThenItsItem", ""),
        ("F.TheItemThenItsModule", ""),
        ("F.TheModulesNameBehindBoth", ""),
        ("F.WholePathInATerm", ""),
        ("F.BehindPackage", ""),
        ("F.NoLibrary", "module `Near.N`: not found"),
        ("F.NoLibraryBehindPackage", "module `Near.N`: not found"),
        ("F.Parent", "module `kid.N`: not found"),
        ("F.Parent.kid", ""),
        (
            "F.Advised",
            "`t` is not in scope: add `from S.Far use t`, or add `t` to a list of names from `S.Far` that is there",
        ),
        (
            "F.AdvisedForAPath",
            "`L.M.D`: no module, record or data type `L.M` is in scope; if `L.M` is a module, or a record or data type in one, its whole path can stand in a term only if a `use` line of this file names the module: add `use L.M`, and write `M.D` or the path as it stands",
        ),
        ("F.AdvisedForAPathTaken", ""),
        (
            "F.NoKit",
            "`omega` builds its proofs from theorems that come with the native extension `nat`, and this call does not have them; if `nat` is on, add `from Prim.Native.Nat.Arith use arith`",
        ),
        (
            "F.PrivateChild",
            "module `S.Root.Hid`: is private to `S.Root` and the modules below it: to be named from `F.PrivateChild` it wants `pub mod Hid` in `S.Root`",
        ),
        (
            "F.PrivateAlias",
            "module `S.Root` has no `Own` that can be named from here: it is private to `S.Root` and the modules below it",
        ),
        (
            "F.PrivateItem",
            "module `S.Root.Mixed` has no `W` that can be named from here: it is private to `S.Root.Mixed` and the modules below it",
        ),
        (
            "F.AModuleInBraces",
            "`S.Root.Near` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use S.Root.Near`",
        ),
        (
            "F.AnItemWithNoBraces",
            "`S.Root.Near.N` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `from S.Root.Near use N`",
        ),
        (
            "F.AMemberWithNoBraces",
            "`S.Root.Near.N.n` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `from S.Root.Near use N.n`",
        ),
        ("F.AMemberInBraces", ""),
        (
            "F.RootedItemWithNoBraces",
            "`S.Far.T` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `from package.S.Far use T`",
        ),
        (
            "F.RootedAModuleInBraces",
            "`S.Far` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use package.S.Far`",
        ),
        ("F.Syntax", ""),
        ("F.SyntaxRenamed", ""),
        (
            "F.SyntaxOfNoLibrary",
            "module `KidSyn`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `KidSyn` here",
        ),
        ("F.SyntaxPastAnOwnChild", ""),
        ("F.SyntaxPastAnOwnChild.S", ""),
        ("F.Lent", ""),
        ("F.NotLent", "`S.Far` is not lent"),
        ("F.AFileIsLent", ""),
        ("F.AFileIsNotLent", "`S.Far` is not lent"),
        ("F.BelowPrim", ""),
        (
            "F.BelowPrimUnnamed",
            "`Prim.Axiom.Lem`: module `Prim` has no `Axiom` that can be named from here",
        ),
        ("F.Glob", &*globs[0]),
        ("F.GlobUnstated", &*globs[0]),
        ("F.GlobOfNoModule", &*globs[1]),
        ("F.GlobOfAnOwnChild", &*globs[2]),
        ("F.GlobOfAnOwnChild.kid", ""),
        (
            "F.GlobBehindABadLeaf",
            "module `S.Far` has no `nope` that can be named from here",
        ),
        (
            "F.ThroughARefusedLeaf",
            "module `S.Bad`: has errors (module `S.Nowhere`: the plug-in makes no `S.Nowhere`",
        ),
        (
            "F.ThroughARefusedPrivateLeaf",
            "module `S.BadInPrivate`: has errors (module `S.Nowhere`: the plug-in makes no `S.Nowhere`",
        ),
        ("F.Unstated", ""),
        (
            "F.UnstatedNotAtHand",
            "`S.Far.T`: no module that this path begins with is at hand for the term",
        ),
        ("S.Root.Near.Inside", ""),
        ("S.Root.Mixed.In", ""),
    ];
    // every module that was tried has its row
    let with_rows: Vec<&str> = rows.iter().map(|(name, _)| *name).collect();
    assert_eq!(
        roots.iter().map(String::as_str).collect::<Vec<_>>(),
        with_rows
    );
    // (of a refusal, how it begins)
    let found = rows.map(|(name, says)| match of(&held, name).1.as_str() {
        wrong if !says.is_empty() && wrong.starts_with(says) => (name, says),
        wrong => (name, wrong),
    });
    assert_eq!(found, rows);
    // no refusal blames antt
    for (name, _) in rows {
        let wrong = &of(&held, name).1;
        assert!(!wrong.contains("internal error"), "{name}: {wrong}");
    }
}

/// Where a stated leaf leads hangs on the headers of the modules on its way, so a filled module's cached file does not outlive a change there that bears on the leaf; and it outlives one
/// that does not.
#[test]
fn a_cached_file_does_not_outlive_a_change_of_where_its_leaf_leads() {
    let readers = || {
        Tree::new("F", Vec::new()).with(vec![
            ghost("F.ByAlias", &["S.Root.Alias.{T}"], "Type 0", "T"),
            ghost("F.ByChild", &["S.Root.Near.{N, n}"], "N", "n"),
            ghost("F.ByLibrary", &["L.M.{D, d}"], "D", "d"),
        ])
    };
    // (the header of `S.Root` after the change, and the readers that are checked anew, each with words that its refusal then holds, or none if it is accepted)
    type Change<'a> = (&'a str, String, &'a [(&'a str, &'a str)]);
    let changes: [Change<'_>; 4] = [
        // the alias comes to mean another module. The reader's one edge, to `S.Root`, stays: the alias is a row of that module's table
        (
            "alias",
            ROOT.replace("pub use S.Far as Alias", "pub use S.Root.Near as Alias"),
            &[(
                "F.ByAlias",
                "module `S.Root.Alias` has no `T` that can be named from here",
            )],
        ),
        // the alias gives way to a child of its spelling: the leaf leads to another module, which has the name too
        (
            "child",
            ROOT.replace("pub use S.Far as Alias", "pub mod Alias"),
            &[("F.ByAlias", "")],
        ),
        // the child turns private: the leaf's edge is refused
        (
            "private",
            ROOT.replace("pub mod Near", "mod Near"),
            &[("F.ByChild", "module `S.Root.Near`: is private to")],
        ),
        // a line that bears on nobody
        (
            "idle",
            ROOT.replace("use S.Other as Own", "use S.Other as Idle"),
            &[],
        ),
    ];
    let mut off: Vec<String> = Vec::new();
    for (tag, after, anew) in &changes {
        for way in WAYS {
            let dir = TempDir::new(&format!("leads-{tag}-{}-{}", way.0, way.1));
            let roots = readers().tried.clone();
            let run = |root: &str| {
                let cache = Some((dir.0.clone(), way));
                let trees = vec![readers(), specs(root), library_l()];
                check(Files::memory(&[]), trees, roots.clone(), cache)
            };
            for cached in [false, true] {
                control(&dir.0);
                let held = run(ROOT);
                for root in &roots {
                    accepted(
                        &held,
                        root,
                        cached,
                        &format!("{tag}: before, {}", said(way)),
                    );
                }
            }
            let held = run(after);
            for root in &roots {
                let (_, found, from_cache) = of(&held, root);
                let as_said = match anew.iter().find(|(name, _)| name == root) {
                    Some((_, "")) => found.is_empty() && !from_cache,
                    Some((_, wrong)) => found.contains(wrong) && !from_cache,
                    None => found.is_empty() && *from_cache,
                };
                if !as_said {
                    off.push(format!(
                        "{root} {tag}: after, {}: {found:?}, from the cache: {from_cache}",
                        said(way)
                    ));
                }
            }
        }
    }
    assert!(off.is_empty(), "{off:#?}");
}

/// A leaf's first name meets no line of the module that it is read for: what a line of `uses` brings is no name of a leaf's, and covers no library for it. A stated import puts its
/// module at hand and does no more.
#[test]
fn a_leaf_meets_no_line_of_the_filled_module() {
    let covers = [("", "L.M", "S")];
    let names = [("", "S.Far", "Q")];
    let tried = vec![
        ghost("F.PastALine", &["S.Far.{T, t}"], "T", "t").with_lines(&covers, &[]),
        ghost(
            "F.PastALineUnstated",
            &["!S.Far.{T, t}", "S.Far.{U}"],
            "T",
            "t",
        )
        .with_lines(&covers, &[]),
        ghost(
            "F.SyntaxPastALine",
            &["S.Syn.{syntax ⟦◌⟧}"],
            "Type 1",
            "⟦Type 0⟧",
        )
        .with_lines(&covers, &[]),
        ghost("F.ByALine", &["Q.{T}"], "Type 1", "Type 0").with_lines(&names, &[]),
        ghost("F.ByALineWithNoTerm", &["Q.{T}"], "", "").with_lines(&names, &[]),
        ghost("F.AtHandByAnImport", &["!S.Far.{T, t}"], "T", "t").with_lines(&[], &["S.Far"]),
        ghost("F.BesideAnImport", &["S.Far.{T, t}"], "T", "t").with_lines(&[], &["S.Far"]),
    ];
    let f = Tree::new("F", Vec::new()).with(tried);
    let roots = f.tried.clone();
    let trees = vec![f, specs(ROOT), library_l()];
    let held = check(Files::memory(&[]), trees, roots, None);
    for (name, begins) in [
        ("F.PastALine", ""),
        ("F.PastALineUnstated", ""),
        ("F.SyntaxPastALine", ""),
        ("F.ByALine", "module `Q.T`: not found"),
        ("F.ByALineWithNoTerm", "module `Q.T`: not found"),
        ("F.AtHandByAnImport", ""),
        ("F.BesideAnImport", ""),
    ] {
        let said = &of(&held, name).1;
        assert!(
            said.starts_with(begins) && said.is_empty() == begins.is_empty(),
            "{name}: {said}"
        );
    }
}

/// A leaf that names what it takes holds the filled module's cached file to those names alone: the file does not outlive a name that goes or turns private, and it outlives a name
/// that comes to the module.
#[test]
fn a_cached_file_is_held_to_the_names_that_a_leaf_takes() {
    const NEAR: &str = "pub data N : Type 0 where\n  n : N\n";
    let readers = || {
        Tree::new("F", Vec::new()).with(vec![ghost("F.ByLeaf", &["S.Root.Near.{N, n}"], "N", "n")])
    };
    // (the module's text after the change, and words that the reader's refusal then holds; none: its file stays)
    let changes = [
        (
            "comes",
            format!("{NEAR}\npub data Unit : Type 0 where\n  it : Unit\n"),
            None,
        ),
        (
            "goes",
            NEAR.replace("  n : N", "  m : N"),
            Some("module `S.Root.Near` has no `n` that can be named from here"),
        ),
        (
            "turns-private",
            NEAR.replace("pub data", "data"),
            Some("module `S.Root.Near` has no `N` that can be named from here: it is private to"),
        ),
        ("idle", format!("{NEAR}-- nothing\n"), None),
    ];
    for (tag, after, wrong) in &changes {
        for way in WAYS {
            let dir = TempDir::new(&format!("leaf-{tag}-{}-{}", way.0, way.1));
            let run = |near: &str| {
                let cache = Some((dir.0.clone(), way));
                let mut s = specs(ROOT);
                s.at("S.Root.Near").made = Made::Text(near.into());
                let roots = readers().tried.clone();
                check(Files::memory(&[]), vec![readers(), s], roots, cache)
            };
            for cached in [false, true] {
                control(&dir.0);
                let when = format!("{tag}: before, {}", said(way));
                accepted(&run(NEAR), "F.ByLeaf", cached, &when);
            }
            let held = run(after);
            let when = format!("{tag}: after, {}", said(way));
            match wrong {
                None => accepted(&held, "F.ByLeaf", true, &when),
                Some(wrong) => {
                    let (_, found, from_cache) = of(&held, "F.ByLeaf");
                    assert!(
                        found.contains(wrong) && !from_cache,
                        "{when}: {found:?}, from the cache: {from_cache}"
                    );
                }
            }
        }
    }
}

/// Each module may name `P.Hid` but not pass it on. Its line's path is malformed, and must not be read as `P.Hid`.
#[test]
fn a_line_whose_path_is_no_path_is_refused() {
    let paths = ["P.Hid.", "P..Hid", ".P.Hid", "P.{Hid}", "P.Hid ", ""];
    let tried = (paths.iter().enumerate())
        .map(|(k, path)| built(&format!("P.D{k}"), &[], &[("pub", path, "")], &[]))
        .chain([built("P.Fine", &[], &[("pub", "P.Hid.secret", "")], &[])]);
    attack(
        vec![p().with(tried.collect())],
        &[],
        &[
            "module `_` has no `_` that can be named from here",
            "module `_`: `_` has an empty segment",
            "module `_`: an empty module name",
            "module `_`: `_` is not a module name",
        ],
    );
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> TempDir {
        let name = format!("antt-attack-priv-{tag}-{}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&dir);
        TempDir(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// In each of [`WAYS`]: the world `before`, where every tried module is accepted, is checked twice, the second time from the cache.
/// Then the world `after`, where something has been closed, twice over that cache: attacks refused, controls accepted.
fn turns(tag: &str, before: Vec<Tree>, after: Vec<Tree>, files: &[(&str, &str)]) {
    let roots = tried(&before, files);
    for way in WAYS {
        let dir = TempDir::new(&format!("{tag}-{}-{}", way.0, way.1));
        let run = |trees: &[Tree]| {
            let cache = Some((dir.0.clone(), way));
            check(Files::memory(files), trees.to_vec(), roots.clone(), cache)
        };
        for cached in [false, true] {
            control(&dir.0);
            let held = run(&before);
            for root in &roots {
                accepted(&held, root, cached, &format!("before, {}", said(way)));
            }
        }
        for round in 0..2 {
            let held = run(&after);
            let mut outcome = Outcome {
                imports_count: true,
                ..Default::default()
            };
            outcome.note_held(&held, &roots);
            outcome.end(&format!("after, round {round}, {}", said(way)));
        }
    }
}

#[test]
fn a_cached_file_does_not_outlive_a_module_that_turns_private() {
    let world = |public: bool| {
        let mut p = p().with(vec![
            text("P.X", "pub use P.Hid as H\n"),
            built("P.XD", &[], &[("pub", "P.Hid", "H")], &[]),
        ]);
        p.at("P.Hid").public = public;
        let q = Tree::new("Q", Vec::new()).with(vec![
            built("Q.I", &["P.Hid"], &[], &[]),
            built("Q.L", &[], &[("pub", "P.Hid.secret", "")], &[]),
        ]);
        vec![p, q]
    };
    turns(
        "module",
        world(true),
        world(false),
        &[
            ("M1", "from P.Hid use secret\n"),
            ("M2", "use P.Hid as H\nx : Type 0\nx = H.ℕ\n"),
            ("M3", "from P use Hid.Deep.t\n"),
            ("M4", "from Q.L use secret\n"),
            ("M5", "from P.X.H use secret\n"),
            ("M6", "use P.XD\nx : Type 0\nx = XD.H.ℕ\n"),
            ("Fine", "from P.Pass use secret\n"),
        ],
    );
}

#[test]
fn a_cached_file_does_not_outlive_the_marks_of_a_texts_rows() {
    let open = A
        .replace("\nhid : Col", "\npub hid : Col")
        .replace("\ndata PrivT", "\npub data PrivT")
        .replace("  privf : Col", "  pub privf : Col")
        .replace("\npub shut : Col", "\nunfoldable pub shut : Col")
        .replace("from P.Hid use secret", "pub from P.Hid use secret");
    let world = |a: &str| {
        let mut p = p().with(vec![
            text("P.S", "pub from P.A use hid\n"),
            text("P.S2", "unfoldable pub from P.A use shut\n"),
            built(
                "P.SD",
                &[],
                &[
                    ("pub", "P.A.hid", ""),
                    ("pub", "P.A.PrivT.pc", ""),
                    ("pub", "P.A.Rec.privf", ""),
                ],
                &[],
            ),
            built("P.SD2", &[], &[("unfoldable pub", "P.A.shut", "")], &[]),
        ]);
        *p.at("P.A") = text("P.A", a);
        vec![p]
    };
    turns(
        "rows",
        world(&open),
        world(A),
        &[
            ("M1", "from P.A use hid\n"),
            ("M2", "use P.A\nfrom P.A use Col\nx : Col\nx = A.hid\n"),
            ("M3", "from P.SD use hid\n"),
            ("M4", "from P.A use PrivT, pc\n"),
            ("M5", "from P.A use Col, mk\nx : Col\nx = mk.privf\n"),
            (
                "M6",
                "from P.A use Col, red, Rec\nx : Rec\nx = record { openf = red; privf = red }\n",
            ),
            (
                "M7",
                "from P.A use IsRed, shut\nx : IsRed\nunfolding shut\nx = refl\n",
            ),
            (
                "M8",
                "from P.A use IsRed\nfrom P.SD2 use shut\nx : IsRed\nunfolding shut\nx = refl\n",
            ),
            ("M9", "from P.A use secret\n"),
            ("Fine", "from P.A use Col, mk\nx : Col\nx = mk.openf\n"),
        ],
    );
}

#[test]
fn a_cached_file_does_not_outlive_the_marks_of_a_filled_module() {
    let world = |open: bool| {
        let (passes, unfolds, own, ownabs) = match open {
            true => ("pub", "unfoldable pub", "", "abstract unfoldable"),
            false => ("", "pub", "private", "abstract"),
        };
        let mut p = p();
        *p.at("P.PassD") = built(
            "P.PassD",
            &[],
            &[
                (passes, "P.Hid.secret", ""),
                (unfolds, "P.A.wide", ""),
                (passes, "P.B", "BB"),
                ("pub", "P.A.shut", ""),
            ],
            &[("own", own), ("ownabs", ownabs)],
        );
        vec![p]
    };
    turns(
        "marks",
        world(true),
        world(false),
        &[
            ("M1", "from P.PassD use secret\n"),
            (
                "M2",
                "from P.A use Col, red\nfrom P.PassD use wide\nx : Id Col wide red\nunfolding wide\nx = refl\n",
            ),
            ("M3", "from P.PassD use own\n"),
            (
                "M4",
                "from P.PassD use ownabs\nx : Id (Type 1) ownabs (Type 0)\nunfolding ownabs\nx = refl\n",
            ),
            ("M5", "from P.PassD.BB use t\n"),
            ("M6", "use P.PassD as D\nx : Type 1\nx = D.BB.t\n"),
            ("M7", "use P.PassD as D\nx : Type 1\nx = D.own\n"),
            ("Fine", "from P.PassD use shut, wide\n"),
        ],
    );
}

#[test]
fn a_cached_file_does_not_outlive_the_pub_of_a_mod_line() {
    let world = |own: &str| {
        let below = vec![
            file("R.M", &format!("pub mod Kid\npub mod Open\n{own}\n")),
            file("R.M.Own", TT),
            file("R.M.Open", TT),
        ];
        vec![Tree::new("R", below).with(vec![file("R.M.Kid", "pub use R.M.Own as O\n")])]
    };
    turns(
        "mod-line",
        world("pub mod Own"),
        world("mod Own"),
        &[
            ("M1", "from R.M.Own use t\n"),
            ("M2", "use R.M.Own\nx : Type 1\nx = Own.t\n"),
            ("M3", "from R.M.Kid.O use t\n"),
            ("Fine", "from R.M.Open use t\n"),
        ],
    );
}

/// Terms that an author wrote, in a module that a plug-in fills. The plug-in states the imports and puts the import lines in force.
#[test]
fn an_authors_term_in_a_filled_module_reaches_nothing_private() {
    let on_a = |name: &str, ty: &str, body: &str| guest(name, &["P.A"], &[("P.A", &[])], ty, body);
    let p = p().with(vec![
        on_a("P.G1", "P.A.Col", "P.A.hid"),
        guest("P.Fine", &["P.Hid"], &[("P.Hid", &[])], "Type 0", "P.Hid.ℕ"),
    ]);
    let q = Tree::new("Q", Vec::new()).with(vec![
        on_a("Q.G1", "Type 0", "P.A.PrivT"),
        on_a("Q.G2", "Type 0", "P.A.H.ℕ"),
        guest("Q.G3", &["P.A"], &[("P.A", &["hid"])], "P.A.Col", "hid"),
        guest("Q.G4", &["P.A"], &[("P.A", &["mk"])], "P.A.Col", "mk.privf"),
        on_a("Q.G5", "P.A.Col", "P.A.Rec.privf P.A.mk"),
        on_a(
            "Q.G6",
            "P.A.Rec",
            "record { openf = P.A.red; privf = P.A.red }",
        ),
        on_a("Q.G7", "P.A.IsRed", "unfold P.A.shut in refl"),
        on_a("Q.G8", "P.A.IsRed", "search P.A.privlem"),
        on_a("Q.Fine", "P.A.Col", "P.A.shut"),
    ]);
    attack(vec![p, q], &[], &[]);
}

/// A project on disk. Libraries of files: `app`, which declares `S`; `mid` and `top`, which declare `app` alone. Plug-ins' roots: `S`,
/// which declares nothing, and `S2`, which declares `S`.
struct Disk(TempDir);

impl Disk {
    fn new(tag: &str, files: &[(&str, &str)]) -> Disk {
        let dir = TempDir::new(tag);
        let write = |rel: &str, text: &str| {
            let p = dir.0.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            super::tree::write(&p, text).unwrap();
        };
        write(
            "antt-project.json",
            r#"{"name": "all", "mounts": {"app": "app", "mid": "mid", "top": "top"}}"#,
        );
        write("src/Lib.antt", "");
        write("app/antt-project.json", r#"{"name": "app", "src": "."}"#);
        write(
            "mid/antt-project.json",
            r#"{"name": "mid", "src": ".", "mounts": {"app": "../app"}}"#,
        );
        write(
            "top/antt-project.json",
            r#"{"name": "top", "src": ".", "mounts": {"app": "../app"}}"#,
        );
        for (rel, text) in files {
            write(rel, text);
        }
        Disk(dir)
    }

    fn project(&self) -> Project {
        let file = self.0.0.join("antt-project.json");
        let mut project = Project::read(&file).expect("the project file");
        let s = project.libraries.len();
        for (name, deps) in [("S", vec![]), ("S2", vec![s])] {
            project.libraries.push(Library {
                name: name.into(),
                source: Source::Plugin,
                deps,
            });
        }
        let app = project.library("app").expect("a library");
        project.libraries[app].deps.push(s);
        project
    }

    /// The modules `roots`, checked in a session of `library` over the project's one cache.
    fn check(
        &self,
        library: &str,
        roots: Vec<String>,
        trees: Vec<Tree>,
        way: (usize, bool),
    ) -> Vec<Held> {
        let project = self.project();
        let own = project.library(library).expect("a library");
        let cache = Some((self.0.0.join("cache"), way));
        check(Files::Project(project, own), trees, roots, cache)
    }
}

/// The plug-ins of `S` and `S2`. `S.Own` is private to `S` unless `own_is_pub`. `S.Open` is open and has a private row, and `S.Open.In`
/// is private to it. A text can write one module in several ways: by its whole name, behind `package.`, and through a name that another line of the header brings.
/// What is given as data has the whole name alone.
fn s_trees(own_is_pub: bool) -> Vec<Tree> {
    let below = vec![
        text(
            "S.Open",
            "pub t : Type 1\nt = Type 0\n\nhid : Type 1\nhid = Type 0\n",
        ),
        text("S.Open.In", TT).private(),
        text("S.Own", TT).private(),
        text("S.Own.Deep", TT),
    ];
    let mut s = Tree::new("S", below).with(vec![
        // X: a text writes the word. In `X2` and `X3` two lines spell one module in two ways.
        text("S.X1", "pub use package.S.Own\n"),
        text("S.X2", "use S.Own as H\npub use package.S.Own as H\n"),
        text("S.X3", "use package.S.Own as H\npub use S.Own as H\n"),
        text("S.X4", "from package.S.Open use hid\n"),
        text("S.X5", "from package.S.Open.In use t\n"),
        text("S.X6", "use package.S.Open\nx : Type 1\nx = Open.hid\n"),
        // Y: a line goes through a name that another line brings, written above it or below it.
        text("S.Y1", "use S.Own as H\npub use H\n"),
        text("S.Y2", "pub use H\nuse S.Own as H\n"),
        text("S.Y3", "use S.Open as O\nfrom O use hid\n"),
        text("S.Y4", "from O.In use t\nuse S.Open as O\n"),
        // D: as data, in lines and in stated imports.
        built("S.D1", &[], &[("pub", "S.Own", "")], &[]),
        built(
            "S.D2",
            &[],
            &[("", "S.Own", "H"), ("pub", "S.Own", "H")],
            &[],
        ),
        built("S.D3", &["S.Own"], &[("pub", "S.Own", "H")], &[]),
        built("S.D5", &[], &[("", "S.Open.hid", "")], &[]),
        built("S.D6", &["S.Open.In"], &[], &[]),
        built("S.D7", &[], &[("", "S.Open.In.t", "")], &[]),
        text(
            "S.Fine1",
            "from S.Own use t\nuse S.Own as H\nfrom H.Deep use t as deep\n",
        ),
        built("S.Fine2", &["S.Own"], &[("pub", "S.Own.t", "")], &[]),
    ]);
    s.at("S.Own").public = own_is_pub;
    // To declare `S` gives no right to what is private in it.
    let s2 = Tree::new("S2", Vec::new()).with(vec![
        text("S2.T", "from S.Own use t\n"),
        built("S2.L", &[], &[("pub", "S.Own.t", "")], &[]),
        built("S2.I", &["S.Own"], &[], &[]),
        built("S2.Fine", &["S.Open"], &[("pub", "S.Open.t", "")], &[]),
    ]);
    vec![s, s2]
}

/// Each library's modules are checked in a session of that library. The attacks among the plug-ins' modules: [`s_trees`].
#[test]
fn plain_names_over_a_project_reach_nothing_private() {
    const FILES: &[(&str, &str)] = &[
        ("app/A1.antt", "from S.Own use t\n"),
        ("app/A2.antt", "from S.Fine1 use H\n"),
        ("app/A3.antt", "from S.Fine1 use t\n"),
        ("app/FineRe.antt", "pub use S.Open as O\n"),
        ("app/Fine.antt", "from S.Fine2 use t\n"),
        // `mid` does not declare `S`, and has of it what `app` passes on.
        ("mid/Fine.antt", "from app.FineRe.O use t\n"),
        ("mid/M1.antt", "from app.FineRe.O use hid\n"),
    ];
    let (disk, trees) = (Disk::new("project", FILES), s_trees(false));
    let files = (FILES.iter()).map(|(path, _)| path.trim_end_matches(".antt").replace('/', "."));
    let tried: Vec<String> = (files.chain(trees.iter().flat_map(|t| t.tried.clone()))).collect();
    let mut outcome = Outcome::default();
    for library in ["app", "mid", "S", "S2"] {
        let own = |name: &&String| name.starts_with(&format!("{library}."));
        let roots: Vec<String> = tried.iter().filter(own).cloned().collect();
        let held = disk.check(library, roots.clone(), trees.clone(), WAYS[0]);
        outcome.note_held(&held, &roots);
    }
    assert_eq!(outcome.attacks + outcome.controls, tried.len());
    outcome.end("");
}

/// A dependency's checked file, made in its own library's session while `S.Own` was `pub`, is met in another library's session after
/// `S.Own` has turned private.
#[test]
fn a_dependencys_checked_file_does_not_outlive_a_module_that_turns_private() {
    const U: &str = "\n\nabbrev pub u : Type 1\nu = t\n";
    let files = [
        ("app/Uses.antt", format!("from S.Own use t{U}")),
        ("app/Deep.antt", format!("from S.Own.Deep use t{U}")),
        ("app/Fine.antt", format!("from S.Open use t{U}")),
        ("top/T1.antt", "from app.Uses use u\n".to_string()),
        ("top/T2.antt", "from app.Deep use u\n".to_string()),
        ("top/Fine.antt", "from app.Fine use u\n".to_string()),
    ];
    let files = files.each_ref().map(|(path, text)| (*path, &text[..]));
    const APP: [&str; 3] = ["app.Uses", "app.Deep", "app.Fine"];
    const TOP: [&str; 3] = ["top.T1", "top.T2", "top.Fine"];
    for way in WAYS {
        let disk = Disk::new(&format!("dependency-{}-{}", way.0, way.1), &files);
        let run = |library: &str, roots: [&str; 3], own_is_pub: bool| {
            disk.check(library, strings(&roots), s_trees(own_is_pub), way)
        };
        let before = format!("before, {}", said(way));
        let held = run("app", APP, true);
        for name in APP {
            accepted(&held, name, false, &before);
        }
        for cached in [false, true] {
            control(&disk.0.0.join("cache"));
            let held = run("top", TOP, true);
            for (app, top) in APP.into_iter().zip(TOP) {
                accepted(&held, app, true, &before);
                accepted(&held, top, cached, &before);
            }
        }
        for round in 0..2 {
            let held = run("top", TOP, false);
            let mut outcome = Outcome {
                imports_count: true,
                ..Default::default()
            };
            outcome.note_held(&held, &APP);
            outcome.note_held(&held, &TOP);
            outcome.end(&format!("after, round {round}, {}", said(way)));
        }
    }
}

/// The plug-in states that `In` is a private child, so no line of the parent's text opens it.
#[test]
fn a_text_does_not_open_a_child_that_is_stated_as_private() {
    let below = ["R.FineMod.In", "R.A1.In", "R.A2.In", "R.FineRow.In"];
    let below = below.map(|name| text(name, TT).private()).to_vec();
    attack(
        vec![Tree::new("R", below).with(vec![
            text("R.FineMod", "pub mod In\n"),
            text("R.A1", "pub use R.A1.In as J\n"),
            text("R.A2", "pub mod In\npub from R.A2 use In\n"),
            // (a `pub` row of the child may be passed on)
            text("R.FineRow", "mod In\npub from R.FineRow.In use t\n"),
        ])],
        &[
            ("Z1", "from R.FineMod.In use t\n"),
            ("Z2", "from R.FineMod use In\n"),
            ("Fine", "from R.FineRow use t\n"),
        ],
        &[],
    );
}

/// A `where` function, and the name under which antt keeps a definition's body. The lexer refuses such a name in a text; it does not read a line that is data.
#[test]
fn names_that_antt_makes_cannot_be_brought() {
    let below = vec![text(
        "R.W",
        "pub data Col : Type 0 where\n  red : Col\n\npub shut : Col\nshut = g\n  where\n    g : Col\n    g = red\n",
    )];
    attack(
        vec![Tree::new("R", below).with(vec![
            built("R.L1", &[], &[("pub", "R.W.shut.@where.g", "g2")], &[]),
            built("R.L2", &[], &[("pub", "R.W.shut.@unfolding", "body")], &[]),
        ])],
        &[
            ("Z1", "from R.W use shut.@where.g\n"),
            ("Fine1", "from R.W use Col, shut\nx : Col\nx = shut\n"),
        ],
        &[
            "`_` in module `_` is no item that a `_` line can bring in",
            "a name such as `_` is how antt shows",
        ],
    );
}

/// The text between a plug-in's brackets is read where it stands, not in the module that exports the syntax. And the syntax of a
/// private module cannot be brought.
#[test]
fn the_text_in_a_plug_ins_brackets_is_read_where_it_stands() {
    let below = vec![
        text("Y.Hid", "pub secret : Type 1\nsecret = Type 0\n").private(),
        text("Y.HidSyn", "").private(),
        text(
            "Y.Syn",
            "use Y.Hid as H\n\nhid2 : Type 1\nhid2 = Type 0\n\npub open2 : Type 1\nopen2 = Type 0\n",
        ),
    ];
    attack(
        vec![Tree::new("Y", below)],
        &[
            (
                "Fine",
                "from Y.Syn use syntax ⟦◌⟧\nx : Type 1\nx = ⟦Y.Syn.open2⟧\n",
            ),
            (
                "S1",
                "from Y.Syn use syntax ⟦◌⟧\nx : Type 1\nx = ⟦Y.Syn.hid2⟧\n",
            ),
            (
                "S2",
                "from Y.Syn use syntax ⟦◌⟧\nx : Type 1\nx = ⟦Y.Syn.H.secret⟧\n",
            ),
            (
                "S3",
                "from Y.HidSyn use syntax ⟦◌⟧\nx : Type 1\nx = ⟦Type 0⟧\n",
            ),
        ],
        &[],
    );
}

/// A refusal states a module's name as a text writes it, so that it can be copied back: `«package».Code`, which bare would be read as the root and then `Code`. One of these refusals is
/// of a term that a host hands in. The other is of a module that exports syntax, which only a plug-in's module can.
#[test]
fn a_modules_name_is_stated_as_a_text_writes_it_where_a_plug_in_has_the_module() {
    let tree = Tree::new(
        "package",
        vec![
            text("package.Code", "pub routine : Type 1\nroutine = Type 0\n"),
            text("package.Syn", ""),
        ],
    );
    let hosted = |name: &str, term: &str| {
        let lines: &[(&str, &[&str])] = &[("«package».Code", &[])];
        guest(name, &["package.Code"], lines, "Type 1", term)
    };
    let rows = [
        (
            hosted("package.Behind", "package.«package».Nope.y"),
            "`package.«package».Nope.y`: no module is found by the path `«package».Nope`: behind `package.` this text names only the modules that its import lines name",
        ),
        (
            text(
                "package.Alone",
                "from «package».Syn use syntax ⟦◌⟧\n\nx : Type 1\nx = ⟦◌⟧\n",
            ),
            "`⟦◌⟧` is syntax that module `«package».Syn` exports, not a term: it cannot be named by itself, passed or applied in part; write it around a body, and to pass it as a function write a λ whose body uses it",
        ),
    ];
    let tree = tree.with(rows.iter().map(|(module, _)| module.clone()).collect());
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    for (module, says) in rows {
        assert_eq!(of(&held, &module.name).1, says, "{}", module.name);
    }
}

/// In the words of a refusal a name that is written with an escape meets the module of its characters. Where a `use` line is advised: a name that a line
/// has given to a module is taken, however the path writes it.
#[test]
fn the_line_advised_for_a_path_in_marks_counts_a_modules_name_of_its_characters_as_taken() {
    let tree = Tree::new(
        "F",
        vec![
            text("F.A", "pub data K : Type 0 where\n  k : K\n"),
            text(
                "F.Code",
                "from F.A use K, k\n\npub routine : K\nroutine = k\n",
            ),
        ],
    )
    .with(vec![guest(
        "F.Hosted",
        &["F.Code", "F.A"],
        &[("F.Code as a_b", &[])],
        "Type 1",
        "F.a_b.x",
    )]);
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let says = &of(&held, "F.Hosted").1;
    assert!(
        says.contains("`a_b` means something else here, so choose a name that is free here, say `X`: add `use F.a_b as X`"),
        "{says}"
    );
}

/// `Prim` is a module's name in every file. Behind an item that a line brings under that spelling, a path of two more names is refused as any dotted name that leads nowhere is.
#[test]
fn a_path_behind_an_item_spelled_like_prim_is_refused_as_any_dotted_name_is() {
    let m = text("F.M", "pub record Prim : Type 1 where\n  pub x : Type 0\n");
    let r = "from F.M use Prim\n\nabbrev pub t : Type 1\nt = Prim.x.y\n";
    let tree = Tree::new("F", vec![m]).with(vec![text("F.R", r)]);
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let says = &of(&held, "F.R").1;
    assert!(
        says.starts_with("`Prim.x.y`: no module, record or data type `Prim.x` is in scope"),
        "{says}"
    );
}

/// In the words of a refusal a name in marks meets the module of its characters also where it is hidden in its own signature: that it names a module too is told, as for a plain name.
#[test]
fn a_name_in_marks_that_is_hidden_in_its_own_signature_is_told_of_a_module_of_its_characters() {
    let tree = Tree::new(
        "F",
        vec![text("F.Top", "pub data T : Type 0 where\n  tt : T\n")],
    )
    .with(vec![text(
        "F.U",
        "use F.Top as a_b\n\nf : Type 1\nf = g\n  where\n    a_b : a_b.T\n    a_b = a_b.tt\n    g : Type 1\n    g = Type 0\n",
    )]);
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let says = &of(&held, "F.U").1;
    assert!(
        says.contains("`a_b` also names a module here, which is not meant either"),
        "{says}"
    );
}

/// A function that is spelled like a module which a line brings hides that module in its own clauses too, and the refusal of a path behind it says that the module is not meant.
#[test]
fn a_name_that_is_being_declared_is_told_of_a_module_of_its_spelling() {
    let top = text("F.Top", "pub data T : Type 0 where\n  tt : T\n");
    let user = "use F.Top\n\nf : Type 0\nf = Top\n  where\n    Top : Type 0\n    Top = Top.T\n";
    let tree = Tree::new("F", vec![top]).with(vec![text("F.U", user)]);
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let says = &of(&held, "F.U").1;
    assert!(
        says.starts_with("`Top.T`: `Top` is being declared here, so `Top.` names nothing here. `Top` also names a module here, which is not meant either"),
        "{says}"
    );
}

/// A child that a host gives comes under readers that are kept, beside another thing of its characters in the parent's table: an item, a row for a module, what a glob brought, what a
/// filled module declares. The parent's cached file goes, so a check over the cache says what a check from nothing says, in every way of a cache, for a plain name and for one that needs an
/// escape, for a `pub` child and a private one.
#[test]
fn a_given_child_that_comes_beside_a_thing_of_its_characters_is_seen_over_a_cache() {
    let kid = "pub data W1 : Type 0 where\n  y : W1\n";
    for (n, stem) in [("Kk", "Kk"), ("a_b", "a_b")] {
        let data = format!("pub data {n} : Type 0 where\n  y : {n}\n");
        for (scene, p, below) in [
            ("item", data.clone(), None),
            (
                "glob item",
                "pub from F.P.G use *\n".to_string(),
                Some(data.clone()),
            ),
            ("row", format!("pub use F.O as {stem}\n"), None),
            (
                "glob row",
                "pub from F.P.G use *\n".to_string(),
                Some(format!("pub use F.O as {stem}\n")),
            ),
            ("built", String::new(), None),
        ] {
            for public in [true, false] {
                let world = |child: bool| -> Tree {
                    let r = |path: &str| match scene {
                        "built" => format!("pub t : Type 1\nt = {path}.{n}\n"),
                        _ => format!("pub t : Type 0\nt = Id _ {path}.{n}.y {path}.{n}.y\n"),
                    };
                    let mut mods = vec![
                        text("F.O", "pub data W0 : Type 0 where\n  y : W0\n"),
                        text("F.X", "pub use F.P as PP\n"),
                        text("F.Z", &r("F.P")),
                        text("F.Q", &format!("use F.P as Q\n\n{}", r("Q"))),
                        text("F.R", &r("F.X.PP")),
                    ];
                    mods.push(match scene {
                        "built" => {
                            let name: &'static str = Box::leak(n.to_string().into_boxed_str());
                            let decls: &'static [(&'static str, &'static str)] =
                                Box::leak(Box::new([(name, "")]));
                            built("F.P", &[], &[], decls)
                        }
                        _ => text("F.P", &p),
                    });
                    if let Some(b) = &below {
                        mods.push(text("F.P.G", b));
                    }
                    if child {
                        let m = text(&format!("F.P.{stem}"), kid);
                        mods.push(if public { m } else { m.private() });
                    }
                    Tree::new("F", mods)
                };
                let roots: Vec<String> = (["F.P", "F.X", "F.Z", "F.Q", "F.R"].iter())
                    .map(|s| s.to_string())
                    .collect();
                for way in WAYS {
                    let run = |child: bool, d: &std::path::Path| {
                        let mut held = check(
                            Files::memory(&[]),
                            vec![world(child)],
                            roots.clone(),
                            Some((d.to_path_buf(), way)),
                        );
                        held.sort();
                        (held.into_iter().map(|(n, w, _)| (n, w))).collect::<Vec<_>>()
                    };
                    let dir = TempDir::new(&format!("given-comes-{}-{}", way.0, way.1));
                    for child in [false, true] {
                        let warm = run(child, &dir.0);
                        let fresh = TempDir::new(&format!("given-comes-cold-{}-{}", way.0, way.1));
                        assert_eq!(
                            warm,
                            run(child, &fresh.0),
                            "{n}, {scene}, pub {public}, the child there {child}, {way:?}"
                        );
                    }
                }
            }
        }
    }
}

/// A file's operator `a_b`, declared or bound by a clause, is another name than the atom `a_b`, and does not hide a path that begins with the atom. Here `a_b` is a plug-in's root with no text, so the
/// path's head is nothing, and the tree has the child `M`.
#[test]
fn a_files_operator_does_not_hide_a_path_that_begins_with_the_atom_of_its_characters() {
    let below = Tree::new("a_b", vec![text("a_b.M", "pub x : Type 1\nx = Type 0\n")]);
    let texts = [
        (
            "F.T",
            "a◌b : Type 1 → Type 1\na x b = x\n\nt : Type 1\nt = a_b.M\n",
        ),
        ("F.U", "t : (a◌b : Type 1) → Type 1\nt a◌b = a_b.M\n"),
        (
            "F.V",
            "a◌b : Type 1 → Type 1\na x b = x\n\nopen a_b.M use f\n",
        ),
    ];
    let tree = Tree::new("F", vec![]).with(texts.iter().map(|(n, t)| text(n, t)).collect());
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree, below], roots, None);
    for (name, _) in texts {
        let said = &of(&held, name).1;
        assert!(said.starts_with("`a_b.M` is a module"), "{name}: {said}");
    }
}

/// A leaf that a filled module states is read when the module is filled, term or no term: a module that hands antt no term, as a file in which no function
/// has a clause, is told of a bad leaf what a module whose terms come with the leaf is told, in the same words.
#[test]
fn a_stated_leaf_is_read_though_no_term_comes_with_it() {
    let rows = [
        ("F.Good", "package.S.Far.{T, t}", ""),
        ("F.GoodModule", "package.S.Far", ""),
        ("F.Twice", "package.S.Far.{T, T}", ""),
        // (a leaf that leads into the module itself is read only with a term, where the module lends syntax; of any other module it is refused)
        ("F.OwnModuleSyn", "package.F.OwnModuleSyn", ""),
        ("F.OwnSyn", "package.F.OwnSyn.{syntax ⟦◌⟧}", ""),
        ("F.OwnUnrootedSyn", "F.OwnUnrootedSyn.{syntax ⟦◌⟧}", ""),
        ("F.LentSyn", "package.S.Syn.{syntax ⟦◌⟧}", ""),
        (
            "F.OwnPlain",
            "package.F.OwnPlain",
            "module `F.OwnPlain`: import cycle: F.OwnPlain → F.OwnPlain",
        ),
        (
            "F.NoModule",
            "package.S.Nope.{x}",
            "module `S.Nope`: the plug-in makes no `S.Nope`",
        ),
        (
            "F.NoModuleAlone",
            "package.S.Nope",
            "module `S.Nope`: the plug-in makes no `S.Nope`",
        ),
        (
            "F.NoLibrary",
            "package.Nope.M.{x}",
            "module `Nope.M`: not found",
        ),
        (
            "F.NoName",
            "package.S.Far.{nope}",
            "module `S.Far` has no `nope` that can be named from here",
        ),
        // (a child that no `mod` line declares; a private row; a module behind a private `mod` line)
        (
            "F.NoModLine",
            "package.S.Root.Mixed.{W}",
            "module `S.Root` has no `Mixed` that can be named from here",
        ),
        (
            "F.APrivateRow",
            "package.S.Root.Own.{O}",
            "module `S.Root` has no `Own` that can be named from here: it is private to `S.Root` and the modules below it",
        ),
        (
            "F.APrivateModule",
            "package.S.Root.Hid.{H}",
            "module `S.Root.Hid`: is private to `S.Root` and the modules below it",
        ),
        // (a glob, which only a file's header has)
        (
            "F.AGlob",
            "S.Far.*",
            "the glob of `S.Far` is refused: a glob can stand only in the header of an antt file",
        ),
        (
            "F.AGlobBehindPackage",
            "package.S.Far.*",
            "the glob of `S.Far` is refused: a glob can stand only in the header of an antt file",
        ),
    ];
    let told = |with_a_term: bool| {
        let made = |(name, tree, _): &(&str, &str, &str)| match with_a_term {
            true => ghost(name, &[tree], "Type 1", "Type 0"),
            false => ghost(name, &[tree], "", ""),
        };
        let readers = Tree::new("F", Vec::new()).with(rows.iter().map(made).collect());
        let roots = readers.tried.clone();
        let trees = vec![readers, specs(ROOT), library_l()];
        let c = check(Files::memory(&[]), trees, roots, None);
        (rows.iter().map(|(name, ..)| of(&c, name).1.clone())).collect::<Vec<_>>()
    };
    let (with, without) = (told(true), told(false));
    assert_eq!(with, without);
    for ((name, _, begins), said) in rows.iter().zip(&without) {
        assert!(
            said.starts_with(begins) && said.is_empty() == begins.is_empty(),
            "{name}: {said}"
        );
    }
}

/// A filled module's checked file is held to what its stated leaves asked of other tables and looked at, though no term comes with them: after an edit of the module that a leaf leads
/// to, a check over the cache says what a check from nothing says, in all four ways. (Without the one record a kept file outlives a name that goes, behind a row;
/// without the other, a record's field that goes.)
#[test]
fn a_file_is_held_to_what_its_stated_leaves_asked() {
    const FAR: &str = "pub data T : Type 0 where\n  t : T\n\npub data U : Type 0 where\n  u : U\n";
    const REC: &str = "pub record R : Type 2 where\n  pub f : Type 1\n  pub g : Type 1\n";
    let no_item = ROOT.replace("pub from S.Far use T as A\n", "");
    // (what is edited; the readers, each with its leaf; `S.Root`'s text; `S.Far`'s text before and after)
    type Scene<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a str, &'a str, String);
    let scenes: [Scene<'_>; 7] = [
        (
            "a name goes",
            &NAMES,
            ROOT,
            FAR,
            FAR.replace("\n\npub data U : Type 0 where\n  u : U", ""),
        ),
        (
            "a name turns private",
            &NAMES,
            ROOT,
            FAR,
            FAR.replace("pub data U", "data U"),
        ),
        (
            "a member goes",
            &NAMES,
            ROOT,
            FAR,
            FAR.replace("  u : U", "  u2 : U"),
        ),
        (
            "another name comes",
            &NAMES,
            ROOT,
            FAR,
            format!("{FAR}\ndata Z : Type 0 where\n  z : Z\n"),
        ),
        (
            "a field goes",
            &FIELD,
            &no_item,
            REC,
            REC.replace("pub f : Type 1", "pub f2 : Type 1"),
        ),
        (
            "a field turns private",
            &FIELD,
            &no_item,
            REC,
            REC.replace("pub f : Type 1", "f : Type 1"),
        ),
        (
            "another field's type turns",
            &FIELD,
            &no_item,
            REC,
            REC.replace("pub g : Type 1", "pub g : Type 0"),
        ),
    ];
    const NAMES: [(&str, &str); 3] = [
        ("F.Straight", "package.S.Far.{U}"),
        ("F.BehindARow", "package.S.Root.Alias.{U}"),
        ("F.AMember", "package.S.Root.Alias.{U.u}"),
    ];
    const FIELD: [(&str, &str); 1] = [("F.AField", "package.S.Far.{R.f}")];
    let mut off = Vec::new();
    for (what, leaves, root, before, after) in &scenes {
        let trees = |far: &str| {
            let made = |(name, tree): &(&str, &str)| ghost(name, &[tree], "", "");
            let mut s = specs(root);
            s.at("S.Far").made = Made::Text(far.into());
            vec![
                Tree::new("F", Vec::new()).with(leaves.iter().map(made).collect()),
                s,
            ]
        };
        let roots: Vec<String> = leaves.iter().map(|(name, _)| name.to_string()).collect();
        for way in WAYS {
            let tag = format!(
                "stated-leaves-{}-{}-{}",
                what.replace(' ', "-"),
                way.0,
                way.1
            );
            let (kept, fresh) = (TempDir::new(&tag), TempDir::new(&format!("{tag}-cold")));
            let run = |far: &str, dir: &PathBuf| {
                let cache = Some((dir.clone(), way));
                check(Files::memory(&[]), trees(far), roots.clone(), cache)
            };
            for from_the_cache in [false, true] {
                control(&kept.0);
                let held = run(before, &kept.0);
                for root in &roots {
                    assert_eq!(of(&held, root).1, "", "{what}, {root}, before the edit");
                    assert_eq!(
                        of(&held, root).2,
                        from_the_cache,
                        "{what}, {root}, {}",
                        said(way)
                    );
                }
            }
            let (warm, cold) = (run(after, &kept.0), run(after, &fresh.0));
            for root in &roots {
                let (warm, cold) = (&of(&warm, root).1, &of(&cold, root).1);
                if warm != cold {
                    off.push(format!(
                        "{what}, {root}, {}: over the cache {warm:?}, from nothing {cold:?}",
                        said(way)
                    ));
                }
            }
        }
    }
    assert!(off.is_empty(), "{off:#?}");
}

/// A `use` line sees through a passed-on module's name what the file sees by the module's own path where a plug-in makes the modules too: the reader below the module is
/// admitted, and one that stands beside it is refused.
#[test]
fn a_plug_ins_text_below_a_module_brings_its_private_name_through_a_row() {
    let reader = "from F.X.DD use p\n\nabbrev pub g : Type 1\ng = p\n";
    let tree = Tree::new(
        "F",
        vec![
            text("F.D", "abbrev p : Type 1\np = Type 0\n"),
            text("F.X", "pub use F.D as DD\n"),
        ],
    )
    .with(vec![text("F.D.K", reader), text("F.Out", reader)]);
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    assert_eq!(of(&held, "F.D.K").1, "");
    let outside = &of(&held, "F.Out").1;
    assert!(
        outside
            .starts_with("module `F.X.DD` has no `p` that can be named from here: it is private"),
        "{outside}"
    );
}

/// A host's lines see a library from outside, wherever the module stands that they are read for, and whatever else the host states. Through a row they go
/// by what the row shows. A first cure took the module's table from whatever the text had at hand: so a line's meaning, and whether a private name could be had, hung on whether the
/// host also imported the row's module, and a host is warned of nothing.
#[test]
fn a_hosts_line_goes_by_what_a_row_shows_whatever_else_the_host_imports() {
    let mut readers = Vec::new();
    for (n, more) in [&[][..], &["F.R", "F.D"][..]].into_iter().enumerate() {
        let imports = |first: &'static str| -> Vec<&str> {
            std::iter::once(first).chain(more.iter().copied()).collect()
        };
        // the module's `x`, and not the field of the private item `T`
        readers.push(guest(
            &format!("F.R.Means{n}"),
            &imports("F.Q"),
            &[("F.Q", &["RR.T.x"])],
            "Type 2",
            "x",
        ));
        // a private name is not to be had, though the module stands below `F.D`
        readers.push(guest(
            &format!("F.D.Private{n}"),
            &imports("F.X"),
            &[("F.X", &["DD.p"])],
            "Type 1",
            "p",
        ));
    }
    let tree = Tree::new(
        "F",
        vec![
            text("F.P", "pub record T : Type 1 where\n  pub x : Type 0\n"),
            text("F.M", "abbrev pub x : Type 2\nx = Type 1\n"),
            text("F.R", "from F.P use T\npub use F.M as T\n"),
            text("F.Q", "pub use F.R as RR\n"),
            text("F.D", "abbrev p : Type 1\np = Type 0\n"),
            text("F.X", "pub use F.D as DD\n"),
        ],
    )
    .with(readers);
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    for n in 0..2 {
        assert_eq!(of(&held, &format!("F.R.Means{n}")).1, "", "{n}");
        let private = &of(&held, &format!("F.D.Private{n}")).1;
        assert!(
            private.starts_with("module `F.X.DD` has no `p` that can be named from here"),
            "{n}: {private}"
        );
    }
}

/// A host gives the text `F.P` a child, and takes it away again. What the text means turns on that as it would on a `mod` line. So a check over the cache says what a check
/// from nothing says: of `F.P`, and of `F.Z`, which reads it.
#[test]
fn a_cached_file_does_not_outlive_a_given_child_that_comes_or_goes() {
    const KK: &str = "pub data Kk : Type 0 where\n  y : Kk\n";
    const DECIDES: &str = "pub t : Dec (Unit {0})\nt = Dec.yes tt\n";
    const LATE: &str =
        "pub u : Type 1\nu = Type 0\n\nfrom F.P.H ⊥ use k as W\n\npub v : Type 0\nv = W\n";
    const TAKES: &str = "module (A : Type 0)\n\nabbrev pub k : Type 0\nk = A\n";
    let scenes: [(&str, &str, &str, &str); 8] = [
        // (the child's name, the text of `F.P`, of `F.P.H` and of `F.Z`)
        (
            "Kk",
            "pub from F.P.G use *\n",
            "",
            "pub t : F.P.Kk\nt = F.P.Kk.y\n",
        ),
        ("Kk", "pub from F.P.G use *\npub from F.P.H use *\n", KK, ""),
        (
            "Kk",
            "pub from F.P.H use *\n",
            "pub use F.P.G as Kk\n",
            "pub t : Type 0\nt = F.P.Kk.Kk\n",
        ),
        ("Dec", DECIDES, "", "from F.P use t\n"),
        ("Prim", "pub t : Type 0\nt = Prim.Unit {0}\n", "", ""),
        ("F", "pub t : Type 0\nt = F.P.G.Kk\n", "", ""),
        ("W", LATE, TAKES, ""),
        (
            "W",
            &LATE
                .replace("from F.P.H ⊥ use k as W", "use F.P.H ⊥ as W")
                .replace("= W", "= W.k"),
            TAKES,
            "",
        ),
    ];
    for (scene, (child, p, h, z)) in scenes.into_iter().enumerate() {
        let world = |with_it: bool| {
            let mut mods = vec![text("F.P", p), text("F.Z", z)];
            // (else the child that comes is the first, and the file states no children)
            if p.contains("F.P.") {
                mods.extend([text("F.P.G", KK), text("F.P.H", h)]);
            }
            mods.extend(with_it.then(|| text(&format!("F.P.{child}"), "")));
            vec![Tree::new("F", mods)]
        };
        for way in WAYS {
            let run = |with_it: bool, dir: &TempDir| {
                let (roots, cache) = (strings(&["F.P", "F.Z"]), Some((dir.0.clone(), way)));
                let held = check(Files::memory(&[]), world(with_it), roots, cache);
                ["F.P", "F.Z"].map(|name| of(&held, name).1.clone())
            };
            let kept = TempDir::new(&format!("given-{scene}-{}-{}", way.0, way.1));
            let told = [false, true, false, true].map(|with_it| {
                let empty = TempDir::new(&format!("given-cold-{scene}-{}-{}", way.0, way.1));
                let cold = run(with_it, &empty);
                let when = format!("scene {scene}, with the child: {with_it}, {}", said(way));
                assert_eq!(run(with_it, &kept), cold, "{when}");
                cold
            });
            assert_ne!(told[0], told[1], "PREMISE: scene {scene}");
        }
    }
}

/// A hole's goal prints the prelude's `Dec`. A child `Dec` hides that name, so the goal is printed by another. A file keeps the goal, and it goes with the child.
#[test]
fn a_goal_that_a_file_keeps_goes_with_a_child_that_hides_what_it_prints() {
    const Q: &str = "pub data Kk : Type 0 where\n  y : Kk\n\nabbrev pub w : Type 0\nw = Dec Kk\n\nabbrev pub w2 : Type 0\nw2 = w\n";
    let goals = |with_it: bool, dir: &TempDir| {
        let mut mods = vec![
            text("F.Q", Q),
            text("F.P", "from F.Q use w2\npub u : w2\nu = ?\n"),
        ];
        mods.extend(with_it.then(|| text("F.P.Dec", "")));
        let (trees, dir) = (vec![Tree::new("F", mods)], dir.0.clone());
        antt_terms::with_large_stack(move |stack| {
            let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
            let mut opts = CheckOptions::on(stack);
            (opts.cache, opts.allow_holes) = (Some(Cache { dir, threads: 0 }), true);
            let roots = strings(&["F.P"]);
            let c = check_modules(&roots, &mut over(inner, trees), opts).expect("it opens");
            let p = c.module("F.P").expect("reported");
            format!("{:?}", p.decls.iter().map(|d| &d.goals).collect::<Vec<_>>())
        })
    };
    let kept = TempDir::new("kept-goal");
    let told = [false, true, false].map(|with_it| {
        let fresh = goals(with_it, &TempDir::new("kept-goal-fresh"));
        assert_eq!(goals(with_it, &kept), fresh, "with the child: {with_it}");
        fresh
    });
    assert_ne!(told[0], told[1], "PREMISE");
}
