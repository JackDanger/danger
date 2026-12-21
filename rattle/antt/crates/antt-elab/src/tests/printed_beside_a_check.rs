// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a run leaves in a cache directory that other processes check into at the same time: a print of built modules
//! ([`print_modules`]), and a check that can write no file for a module.

use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::session::{
    Below, Cache, CheckOptions, CheckedFile, MemoryModules, ModuleOrigin, check_modules,
    print_modules,
};
use crate::span::Span;
use std::sync::Arc;

/// The text of `Gen.T`, which stands above the built module.
const ABOVE: &str = "from Gen.M use small\n\nabbrev pub t : Type 1\nt = small\n";

/// A plug-in with a module that it fills, `Gen.M`, which declares `small : Type 1`, `small = Type 0`, and a module of text, `Gen.T`.
#[derive(Default)]
struct Gen {
    /// run at the beginning of each fill: by then the session has read what lay in its cache directory
    meanwhile: Option<Box<dyn Fn() + Send + Sync>>,
    /// another state of the built module: `small : Type 2`, `small = Type 1`, under which `Gen.T` is ill-typed
    larger: bool,
    /// the identity leaves `larger` out, so a fill can differ from the module's file
    untold: bool,
    /// the built module imports the text `Low`, and may stand over a file below
    over_low: bool,
}

impl Plugin for Gen {
    fn root(&self) -> &str {
        "Gen"
    }
    fn describe(&self) -> String {
        "a plug-in with a built module under a text".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(["Gen.M", "Gen.T"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = match name {
            "Gen.M" => Some(BuiltModule {
                imports: (self
                    .over_low
                    .then(|| BuiltImport::new("Low", crate::span::Handle(0))))
                .into_iter()
                .collect(),
                ..Default::default()
            }),
            "Gen.T" => None,
            _ => return Err(format!("there is no module `{name}`")),
        };
        Ok(PluginModule {
            built,
            syntax: Vec::new(),
            // (what the built module is made of; the texts are the same under both states)
            identity: match name {
                "Gen.M" => (self.larger && !self.untold).to_string(),
                _ => String::new(),
            },
            keeps_its_imports: false,
        })
    }
    fn stands_below(&self) -> bool {
        self.over_low
    }
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        if let Some(meanwhile) = &self.meanwhile {
            meanwhile();
        }
        let at = Span::at(0);
        let mut g = m.builder().group(&[], &[]);
        let level = u32::from(self.larger);
        let (ty, body) = (
            g.universe(Level::num(level + 1), at),
            g.universe(Level::num(level), at),
        );
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let name = names.given(&super::nm("small"), "this test", at)?;
        let out = m.submit(&names, &g.function(name, ty)?);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        Ok(())
    }
}

/// A fresh directory under the system's temporary one, removed when it is dropped.
struct Dir(std::path::PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Dir {
    fn new(tag: &str) -> Dir {
        let dir = std::env::temp_dir().join(format!("antt-printed-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        Dir(dir)
    }
    fn cache(&self) -> Cache {
        Cache {
            dir: self.0.clone(),
            threads: 0,
        }
    }
    /// What lies at the module's place: nothing, a marker, a checked file in part, or a whole checked file.
    fn holds(&self, module: &str) -> &'static str {
        match std::fs::read(self.cache().path_of(module)) {
            Err(_) => "nothing",
            Ok(bytes) => match crate::artifact::Header::parse(&bytes) {
                Ok(header) if header.source_only => "a marker",
                Ok(header) if header.in_part() => "a file in part",
                Ok(_) => "a whole file",
                Err(_) => "what is no checked file",
            },
        }
    }
}

fn resolver(plugin: Gen) -> WithPlugins<'static> {
    let plugins = Plugins::new(vec![Arc::new(plugin) as Arc<dyn Plugin>]).expect("one");
    let low = ("Low", "pub data L : Type 0 where\n");
    let texts = [("Gen.T", ABOVE), low, ("Up", "from Gen.T use t\n")];
    let texts = Map::from_iter(texts.map(|(name, text)| (name.to_string(), text.to_string())));
    WithPlugins::new(Box::new(MemoryModules(texts)), plugins).expect("each root is a library")
}

fn both() -> [String; 2] {
    ["Gen.M".to_string(), "Gen.T".to_string()]
}

/// A print goes by the record of what was judged for what lies beneath the modules that it names. Those are filled, though they have lines. A check's record is left as it is.
#[test]
fn a_print_leaves_unread_what_stands_beneath() {
    antt_terms::with_large_stack(move |stack| {
        let (checked, prints) = (Dir::new("beneath-checked"), Dir::new("beneath-prints"));
        let over_low = || {
            resolver(Gen {
                over_low: true,
                ..Default::default()
            })
        };
        let options = |dir: &Dir, below: Option<&Dir>| CheckOptions {
            cache: Some(dir.cache()),
            cache_below: Vec::from_iter(below.map(|it| super::below::all_of(it.0.clone()))),
            session_wanted: false,
            ..CheckOptions::on(stack)
        };
        let check = || check_modules(&both(), &mut over_low(), options(&checked, None));
        assert!(check().expect("opens").accepted());
        std::fs::create_dir_all(&prints.0).expect("made");
        let print = |names: &[String], opts| {
            let made = print_modules(names, &mut over_low(), opts).expect("opens");
            assert!(made.checked.accepted() && made.checked.first_attempt.is_none());
            (made.checked.unread, made.prints.len())
        };
        let below = || options(&prints, Some(&checked));
        assert_eq!(print(&both()[1..], below()), (0, 0));
        assert_eq!(print(&both()[1..], below()), (2, 0));
        assert_eq!(print(&both(), below()), (1, 1));
        let mut more_steps = options(&checked, None);
        more_steps.limits.max_steps += 1;
        print(&both(), more_steps);
        assert_eq!(check().expect("opens").stood, both());
    });
}

/// A module that is printed is filled anew, so the lines above it are not believed. Here its file is gone, and the print does not start over for that.
#[test]
fn a_print_does_not_start_over_for_a_module_whose_file_is_gone() {
    antt_terms::with_large_stack(move |stack| {
        let (checked, prints) = (Dir::new("gone-checked"), Dir::new("gone-prints"));
        let over_low = || {
            resolver(Gen {
                over_low: true,
                ..Default::default()
            })
        };
        let options = |dir: &Dir, below: Option<&Dir>| CheckOptions {
            cache: Some(dir.cache()),
            cache_below: Vec::from_iter(below.map(|it| super::below::all_of(it.0.clone()))),
            session_wanted: false,
            ..CheckOptions::on(stack)
        };
        let up = ["Gen.M".to_string(), "Up".to_string()];
        let check = check_modules(&up, &mut over_low(), options(&checked, None));
        assert!(check.expect("opens").accepted());
        std::fs::create_dir_all(&prints.0).expect("made");
        let print = |names: &[String]| {
            let made = print_modules(names, &mut over_low(), options(&prints, Some(&checked)));
            let made = made.expect("opens").checked;
            made.accepted() && made.first_attempt.is_none()
        };
        assert!(print(&up[1..]));
        std::fs::remove_file(checked.cache().path_of("Gen.M")).expect("it goes");
        assert!(print(&up));
    });
}

/// A printed module has no checked file of this run's making, so no file can be written for the text above it. That says nothing
/// against the text, so no marker is left at its place: not in an empty directory, and not over the whole file that another
/// process's check has put there since this session read the directory.
#[test]
fn a_print_leaves_no_marker_above_what_it_prints() {
    antt_terms::with_large_stack(move |stack| {
        let options = |dir: &Dir| CheckOptions {
            cache: Some(dir.cache()),
            ..CheckOptions::on(stack)
        };
        // over an empty directory
        let alone = Dir::new("alone");
        let made = print_modules(&both(), &mut resolver(Gen::default()), options(&alone));
        assert!(made.expect("opens").checked.accepted());
        assert_eq!(
            (alone.holds("Gen.M"), alone.holds("Gen.T")),
            ("nothing", "nothing")
        );
        // a check fills a directory
        let checked = Dir::new("checked");
        let c = check_modules(&both(), &mut resolver(Gen::default()), options(&checked));
        assert!(c.expect("opens").accepted());
        let whole = ("a whole file", "a whole file");
        assert_eq!((checked.holds("Gen.M"), checked.holds("Gen.T")), whole);
        // another process's check ends while this one prints: its files come into the directory after this session has read it
        let shared = Dir::new("shared");
        let (from, to) = (checked.cache(), shared.cache());
        let meanwhile = move || {
            for module in both() {
                let (from, to) = (from.path_of(&module), to.path_of(&module));
                std::fs::create_dir_all(to.parent().expect("in the directory")).expect("made");
                std::fs::copy(from, to).expect("copied");
            }
        };
        let plugin = Gen {
            meanwhile: Some(Box::new(meanwhile)),
            ..Default::default()
        };
        let made = print_modules(&both(), &mut resolver(plugin), options(&shared));
        assert!(made.expect("opens").checked.accepted());
        assert_eq!((shared.holds("Gen.M"), shared.holds("Gen.T")), whole);
    });
}

/// A check that can write no checked file for a text which it refuses records that by a marker. The marker gives way to a whole file of
/// the same text that another process has written since the check read the directory: that process checked the text over another
/// state of what it imports. The file misleads nobody: a later check over the first state finds it unusable, refuses the text
/// again, and then puts its marker over the file, which it has judged. (A fault is planted in the refusing checks. Without it a refused declaration leaves a checked file in part and no marker,
/// as the next test shows.)
#[test]
fn a_marker_gives_way_to_a_whole_file_that_was_written_since() {
    antt_terms::with_large_stack(move |stack| {
        let options = |dir: &Dir| CheckOptions {
            cache: Some(dir.cache()),
            ..CheckOptions::on(stack)
        };
        let larger = |meanwhile| Gen {
            meanwhile,
            larger: true,
            ..Default::default()
        };
        let refuses = |plugin: Gen, dir: &Dir| {
            let fault = crate::session::Fault {
                declaration: "t".to_string(),
                at: crate::session::FaultAt::Body,
            };
            let check = || check_modules(&both(), &mut resolver(plugin), options(dir));
            let c = crate::session::with_planted_fault(fault, check);
            assert!(!c.expect("opens").accepted());
        };
        // alone, the check that refuses the text leaves a marker
        let alone = Dir::new("refused-alone");
        refuses(larger(None), &alone);
        assert_eq!(
            (alone.holds("Gen.M"), alone.holds("Gen.T")),
            ("a whole file", "a marker")
        );
        // the other process's check, over the state under which the text is well typed
        let checked = Dir::new("accepted");
        let c = check_modules(&both(), &mut resolver(Gen::default()), options(&checked));
        assert!(c.expect("opens").accepted());
        // its file for the text comes into the directory after the refusing check has read it
        let shared = Dir::new("refused-beside");
        let (from, to) = (
            checked.cache().path_of("Gen.T"),
            shared.cache().path_of("Gen.T"),
        );
        let meanwhile = move || {
            std::fs::create_dir_all(to.parent().expect("in the directory")).expect("made");
            std::fs::copy(&from, &to).expect("copied");
        };
        refuses(
            larger(Some(Box::new(meanwhile) as Box<dyn Fn() + Send + Sync>)),
            &shared,
        );
        assert_eq!(shared.holds("Gen.T"), "a whole file");
        // the next check over that state reads the file, finds it unusable, and refuses the text as before
        refuses(larger(None), &shared);
        assert_eq!(shared.holds("Gen.T"), "a marker");
    });
}

/// A check leaves a CHECKED FILE IN PART for a text which it refuses. That file gives way like the marker: to a whole file of the same text that
/// another process has written since the check read the directory. The check then writes nothing at the place, and says so: in that run the module has no file. A later check over the first
/// state finds the whole file unusable, refuses the text again, and then puts its file in part over the file, which it has judged.
#[test]
fn a_file_in_part_gives_way_to_a_whole_file_that_was_written_since() {
    antt_terms::with_large_stack(move |stack| {
        let options = |dir: &Dir| CheckOptions {
            cache: Some(dir.cache()),
            ..CheckOptions::on(stack)
        };
        let larger = |meanwhile| Gen {
            meanwhile,
            larger: true,
            ..Default::default()
        };
        let alone = Dir::new("in-part-alone");
        let c = check_modules(&both(), &mut resolver(larger(None)), options(&alone));
        assert!(!c.expect("opens").accepted());
        assert_eq!(
            (alone.holds("Gen.M"), alone.holds("Gen.T")),
            ("a whole file", "a file in part")
        );
        let checked = Dir::new("in-part-accepted");
        let c = check_modules(&both(), &mut resolver(Gen::default()), options(&checked));
        assert!(c.expect("opens").accepted());
        let shared = Dir::new("in-part-beside");
        let (from, to) = (
            checked.cache().path_of("Gen.T"),
            shared.cache().path_of("Gen.T"),
        );
        let meanwhile = move || {
            std::fs::create_dir_all(to.parent().expect("in the directory")).expect("made");
            std::fs::copy(&from, &to).expect("copied");
        };
        let plugin = larger(Some(Box::new(meanwhile) as Box<dyn Fn() + Send + Sync>));
        let c = check_modules(&both(), &mut resolver(plugin), options(&shared)).expect("opens");
        assert!(!c.accepted());
        assert_eq!(shared.holds("Gen.T"), "a whole file");
        let t = c.module("Gen.T").expect("reported");
        assert!(
            matches!(&t.origin, ModuleOrigin::SourceOnly(why) if why.starts_with("Unadmitted"))
                && !t.file_written,
            "{:?}",
            t.origin
        );
        // the next check over that state reads the file, finds it unusable, and refuses the text as before
        let c = check_modules(&both(), &mut resolver(larger(None)), options(&shared));
        assert!(!c.expect("opens").accepted());
        assert_eq!(shared.holds("Gen.T"), "a file in part");
    });
}

/// The text above a printed module is taken from its file only if the fill came to what the module's file shows.
#[test]
fn a_print_takes_nothing_on_trust_over_a_fill_that_came_out_otherwise() {
    antt_terms::with_large_stack(move |stack| {
        let dir = Dir::new("otherwise");
        let options = || CheckOptions {
            cache: Some(dir.cache()),
            keeps_records: |_, _| false,
            session_wanted: false,
            ..CheckOptions::on(stack)
        };
        let c = check_modules(&both(), &mut resolver(Gen::default()), options());
        assert!(c.expect("opens").accepted());
        for larger in [false, true] {
            let plugin = Gen {
                larger,
                untold: true,
                ..Default::default()
            };
            let made = print_modules(&both(), &mut resolver(plugin), options()).expect("opens");
            let above = made.checked.module("Gen.T").expect("reported");
            let from_its_file = above.origin.taken_from_its_file().is_some();
            assert_eq!((above.accepted(), from_its_file), (!larger, !larger));
        }
    });
}

/// A print writes nothing into a directory that it is given to read only ([`CheckOptions::cache_below`]).
/// The directory holds the checked file of the module that is printed (the print finds that it holds, and fills the module all the
/// same), the checked file of the text above it, which is loaded, and a folder named as the folder of carried parts is, with a
/// stand-in file in it. The control: given the same directory as its cache's own, the same print removes that folder, as every
/// session does.
#[test]
fn a_print_writes_nothing_below() {
    use super::below::holds;
    antt_terms::with_large_stack(move |stack| {
        let filled = |tag: &str| {
            let dir = Dir::new(tag);
            let options = CheckOptions {
                cache: Some(dir.cache()),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&both(), &mut resolver(Gen::default()), options);
            assert!(c.expect("opens").accepted());
            let carried = dir.0.join("carried");
            std::fs::create_dir_all(&carried).expect("made");
            std::fs::write(carried.join("Gen.M.oantt"), "a stand-in").expect("written");
            dir
        };
        let (below, own) = (filled("print-below"), Dir::new("print-over"));
        let before = holds(&below.0);
        let options = CheckOptions {
            cache: Some(own.cache()),
            cache_below: vec![Below {
                dir: below.0.clone(),
                modules: Default::default(),
                under: vec![String::new()],
                archive: None,
            }],
            ..CheckOptions::on(stack)
        };
        let made = print_modules(&both(), &mut resolver(Gen::default()), options).expect("opens");
        assert!(made.checked.accepted());
        // (the built module was filled and printed, with its file below in sight)
        let printed: Vec<&str> = made.prints.iter().map(|(name, _)| &**name).collect();
        assert_eq!(printed, ["Gen.M"]);
        let built = made.checked.module("Gen.M").expect("reported");
        let read_at = built.checked_file_at.as_ref();
        assert!(read_at.is_some_and(|at| at.starts_with(&below.0)));
        let judged = CheckedFile::PassedOver("it holds; the module is filled to be printed".into());
        assert_eq!(built.checked_file, judged);
        assert_eq!(holds(&below.0), before);
        // the control
        let alone = filled("print-alone");
        let before = holds(&alone.0);
        let options = CheckOptions {
            cache: Some(alone.cache()),
            ..CheckOptions::on(stack)
        };
        let made = print_modules(&both(), &mut resolver(Gen::default()), options).expect("opens");
        assert!(made.checked.accepted());
        assert_ne!(holds(&alone.0), before);
        assert!(!alone.0.join("carried").exists());
    });
}
