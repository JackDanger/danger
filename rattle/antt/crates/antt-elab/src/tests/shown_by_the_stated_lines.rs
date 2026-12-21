// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt shows of a module that a host builds, a goal, its context, a refusal's terms, is written as a text with the module's stated `use` lines would have it written.

use super::nm;
use crate::ast::BinderKind;
use crate::build::{Argument, Bind, Group, LamBind, Lhs, Node, Var};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::session::entry::UseLine;
use crate::session::{
    BuiltAsTexts, Cache, CheckOptions, Child, LibraryChecked, MemoryModules, ModuleOrigin,
    check_modules, print_modules,
};
use crate::span::Span;
use std::sync::Arc;

const AT: Span = Span { start: 0, end: 0 };
const BY: &str = "this test";

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const LTS: &str = "pub data Start : Type 0 where\n  start : Start\n";

/// The plug-in of the root `S`. `S.Nat` and `S.Lts` are texts. `S.Built` is filled, and states `use S.Nat.ℕ` and `use S.Lts as lts`.
#[derive(Clone, Copy, Default)]
struct Shows {
    /// it leaves out the declaration that antt refuses, so that the module can have a checked file
    sound: bool,
    /// it submits `open lts.bx use open-it as lts`, and `below`, which is `plain` again
    opens: bool,
    /// it submits `open-need : ℕ`, `open-need = search starts`, which finds nothing; `starts` is a set of `S.Lts`
    lists_a_set: bool,
}

impl Plugin for Shows {
    fn root(&self) -> &str {
        "S"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        match name {
            "S" => Some(Child::among(["S.Nat", "S.Lts", "S.Built"], name)),
            "S.Built" => Some(Vec::new()),
            _ => None,
        }
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let line = |path: &str, rename: Option<&str>| {
            super::stated_use(UseLine {
                applied: Default::default(),
                path: path.to_string(),
                rename: rename.map(nm),
                public: false,
                unfoldable: false,
                at: AT,
                form: None,
            })
        };
        Ok(PluginModule {
            built: match name {
                "S.Built" => Some(BuiltModule {
                    stretches: Vec::new(),
                    uses: vec![line("S.Nat.ℕ", None), line("S.Lts", Some("lts"))],
                    imports: ["S.Nat", "S.Lts"]
                        .map(|module| BuiltImport {
                            module: module.to_string(),
                            at: crate::span::Handle(1).into(),
                        })
                        .to_vec(),
                    ..BuiltModule::default()
                }),
                "S.Nat" | "S.Lts" => None,
                _ => return Err(format!("no module `{name}`")),
            },
            syntax: Vec::new(),
            identity: format!("{} {} {}", self.sound, self.opens, self.lists_a_set),
            keeps_its_imports: false,
        })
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
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let mut b = m.builder();
        let one = |m: &mut Filling<'_, 't>, module: &str, name: &str| {
            m.named(module, &nm(name))[0].global
        };
        let (nat, state) = (one(&mut m, "S.Nat", "ℕ"), one(&mut m, "S.Lts", "Start"));
        // (of two constructors of that name `Start`'s, which is declared first)
        let start = one(&mut m, "S.Lts", "start");
        let search = m.prelude().named("search")[0].global;
        let (unit, id) = (
            m.prelude().named("Unit")[0].global,
            m.prelude().named("Id")[0].global,
        );
        type Parts<'p, 't> =
            &'p dyn Fn(&mut NameTable<'_, 't>, &mut Group<'t>) -> Result<(Node, Node), Refusal>;
        let mut define = |m: &mut Filling<'_, 't>,
                          names: &mut NameTable<'_, 't>,
                          name: &str,
                          parts: Parts<'_, 't>|
         -> Result<(), Refusal> {
            let mut g = b.group(&[], &[]);
            let (ty, body) = parts(names, &mut g)?;
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let name = names.given(&nm(name), BY, AT)?;
            let out = m.submit(names, &g.function(name, ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            Ok(())
        };
        // `under x : (x : Start) → Id Start start x`, `under x = λ x. ?`
        let under = |spelled: &'static str| {
            move |names: &mut NameTable<'_, 't>, g: &mut Group<'t>| {
                let x = Var::given(names, &nm(spelled), BY, AT)?;
                let y = Var::given(names, &nm(spelled), BY, AT)?;
                let mut cod = g.global(id, AT);
                for arg in [
                    g.global(state, AT),
                    g.constructor_ref(vec![start], AT),
                    g.local(x, AT),
                ] {
                    cod = g.app(cod, Argument::Explicit(arg), AT);
                }
                let dom = Bind::Named {
                    name: x,
                    kind: BinderKind::Explicit,
                    ty: g.global(state, AT),
                };
                let hole = g.hole(None, None, AT);
                Ok((
                    g.pi(vec![dom], cod, AT),
                    g.lam(vec![LamBind::Name(y)], hole, AT),
                ))
            }
        };
        define(&mut m, &mut names, "plain", &under("s"))?;
        // (a given variable `lts` hides the qualifier)
        define(&mut m, &mut names, "hidden", &under("lts"))?;
        define(&mut m, &mut names, "of-the-prelude", &|_, g| {
            let unit = g.global(unit, AT);
            let levels = Argument::Levels(vec![crate::build::Level::num(0)]);
            Ok((g.app(unit, levels, AT), g.hole(None, None, AT)))
        })?;
        // (admitted, with a note that shows the proof that was found)
        define(&mut m, &mut names, "found", &|_, g| {
            let listed = g.constructor_ref(vec![start], AT);
            Ok((
                g.global(state, AT),
                g.tactic(search, 0, AT, vec![listed], AT),
            ))
        })?;
        if self.opens {
            let (record, value) = (one(&mut m, "S.Lts", "Box"), one(&mut m, "S.Lts", "bx"));
            let mut g = m.builder().group(&[], &[]);
            let openee = g.global(value, AT);
            let opened = crate::build::Opened {
                field: names.given(&nm("open-it"), BY, AT)?,
                name: names.given(&nm("lts"), BY, AT)?,
            };
            let line = g.open_record(record, openee, &[opened]).expect("closes");
            assert!(m.submit(&names, &line).refused.is_none());
            define(&mut m, &mut names, "below", &under("s"))?;
        }
        if self.lists_a_set {
            let starts = one(&mut m, "S.Lts", "starts");
            define(&mut m, &mut names, "open-need", &|_, g| {
                let listed = g.global(starts, AT);
                Ok((g.global(nat, AT), g.tactic(search, 0, AT, vec![listed], AT)))
            })?;
        }
        if !self.sound {
            define(&mut m, &mut names, "bad", &|_, g| {
                Ok((g.global(nat, AT), g.constructor_ref(vec![start], AT)))
            })?;
        }
        Ok(())
    }
}

impl Shows {
    /// `lts`: the text of `S.Lts`.
    fn resolver(self, lts: &str) -> WithPlugins<'static> {
        // (`lts.X` is a module of no plug-in's, whose name begins as the qualifier is spelled)
        let texts = [
            ("S.Nat", NAT),
            ("S.Lts", lts),
            ("lts.X", "abbrev pub x : Type 1\nx = Type 0\n"),
        ];
        let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
        let plugins = Plugins::new(vec![Arc::new(self)]).expect("one");
        let inner = Box::new(MemoryModules(Map::from_iter(texts)));
        WithPlugins::new(inner, plugins).expect("each root is a library")
    }
}

const BUILT: [&str; 1] = ["S.Built"];

/// What a check shows of `S.Built`: for each declaration its name and status, each goal as the text report writes it, each error's words and each note.
fn shown(checked: &LibraryChecked) -> Vec<String> {
    let m = checked.module("S.Built").expect("reported");
    assert!(m.stopped.is_none(), "{:?}", m.stopped);
    shown_of(&m.decls)
}

fn shown_of(decls: &[crate::session::DeclReport]) -> Vec<String> {
    (decls.iter())
        .map(|d| {
            let goals: Vec<_> = d.goals.iter().map(crate::report::goal_text).collect();
            let errors: Vec<_> = d.errors.iter().map(|e| e.message.finding()).collect();
            let notes: Vec<_> = d.notes.iter().map(|(_, note)| note.as_str()).collect();
            let said = [goals.join("\n"), errors.join("\n"), notes.join("\n")];
            format!("{} {:?}\n{}", d.name, d.status, said.join("\n"))
        })
        .collect()
}

/// The notes on `S.Built`'s declarations, whether the module was elaborated or loaded from its checked file, which keeps them as they were printed.
fn notes(checked: &LibraryChecked) -> Vec<String> {
    let m = checked.module("S.Built").expect("reported");
    match &m.origin {
        ModuleOrigin::Artifact { notes, .. } => (notes.iter())
            .flat_map(|d| d.notes.iter().map(|(_, note)| note.clone()))
            .collect(),
        _ => (m.decls.iter())
            .flat_map(|d| d.notes.iter().map(|(_, note)| note.clone()))
            .collect(),
    }
}

/// An item that a stated line brings is written by that line's name, and one behind a stated qualifier behind the qualifier: in a goal, its context, a refusal and a note. Under a
/// given variable that is spelled like the qualifier the whole path is written. What the prelude brings is written bare, as it is in what antt shows of a text.
#[test]
fn what_is_shown_is_written_by_the_stated_lines() {
    antt_terms::with_large_stack(|stack| {
        let roots = BUILT.map(str::to_string);
        let mut resolve = Shows::default().resolver(LTS);
        let checked =
            check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        let [plain, hidden, prelude, found, bad] = &shown(&checked)[..] else {
            panic!("five declarations: {:?}", shown(&checked));
        };
        assert!(
            plain.contains("    s : lts.Start\n  ⊢ Id lts.Start lts.start s\n"),
            "{plain}"
        );
        assert!(
            hidden.contains("    lts : S.Lts.Start\n  ⊢ Id S.Lts.Start S.Lts.start lts\n"),
            "{hidden}"
        );
        assert!(prelude.contains("  ⊢ Unit {0}\n"), "{prelude}");
        assert!(found.contains("what others read: `lts.start`"), "{found}");
        assert!(bad.contains("it is a constructor of `lts.Start`"), "{bad}");
    });
}

/// A refusal at a set's name in a call's list is about a member, and ends with a remark on what the set stands for. A host places what it builds as it likes: here the call, its list and
/// the set's name have one place, as in the proofs that Rattle makes. So the place of `search`'s "no proof was found", which is the call's, is the name's too; the remark was added,
/// and called the set by whatever text stood at that place. A text has no remark there, and now a built call has none.
#[test]
fn a_refusal_at_a_built_call_is_not_taken_for_one_at_the_set_that_it_lists() {
    antt_terms::with_large_stack(|stack| {
        let roots = BUILT.map(str::to_string);
        let shows = Shows {
            sound: true,
            lists_a_set: true,
            ..Shows::default()
        };
        let mut resolve = shows.resolver(&format!("{LTS}\npub ruleset starts = (start)\n"));
        let checked =
            check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        let shown = shown(&checked);
        let open = (shown.iter().find(|d| d.starts_with("open-need "))).expect("it is reported");
        assert!(open.contains("no proof of `ℕ` was found"), "{open}");
        assert!(!open.contains("is a set"), "{open}");
    });
}

/// The promise is "as a text with that header": so the module and the text of its print, checked in its place, show the same to the letter. (But where a message quotes what is
/// WRITTEN at a place: a built node is written nowhere, and antt says the item's own name there. So `bad` is left out here. And where the module shows a whole path, the text,
/// which can take a `use` line, supposes one.)
#[test]
fn the_module_and_the_text_of_its_print_show_the_same() {
    antt_terms::with_large_stack(|stack| {
        let roots = BUILT.map(str::to_string);
        let host = Shows {
            sound: true,
            opens: false,
            ..Shows::default()
        };
        let printed = print_modules(&roots, &mut host.resolver(LTS), CheckOptions::on(stack))
            .expect("it opens");
        let (whole, supposed) = (
            "    lts : S.Lts.Start\n  ⊢ Id S.Lts.Start S.Lts.start lts\n",
            "    lts : Start\n  ⊢ Id Start start lts\n    (to paste this, add: from S.Lts use Start, start)\n",
        );
        let built: Vec<String> = (shown(&printed.checked).iter())
            .map(|d| d.replace(whole, supposed))
            .collect();
        let prints: Vec<(String, String)> = (printed.prints.into_iter())
            .map(|(name, print)| (name, print.text))
            .collect();
        let mut as_texts = BuiltAsTexts::new(Box::new(host.resolver(LTS)), prints.clone());
        let read = check_modules(&roots, &mut as_texts, CheckOptions::on(stack)).expect("it opens");
        assert_eq!(as_texts.served().collect::<Vec<_>>(), BUILT);
        assert_eq!(shown(&read), built, "{prints:#?}");
    });
}

/// What a checked file keeps of what was shown is never stale. It keeps the notes, as they were printed. After each edit of the module behind the qualifier, a check over the cache
/// has the notes that a check from scratch has. An edit that moves nothing of them keeps the file. One that does has the module made again: with a second constructor `start` in
/// `S.Lts`, `lts.start` no longer means one thing. And once the module reaches a module `lts.X`, `lts.start` could be a whole name, so the qualifier is passed over: nothing but
/// the display asks about that.
#[test]
fn a_saved_note_is_never_stale() {
    antt_terms::with_large_stack(|stack| {
        let dir = std::env::temp_dir().join(format!("antt-shown-by-lines-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (roots, host) = (
            BUILT.map(str::to_string),
            Shows {
                sound: true,
                opens: false,
                ..Shows::default()
            },
        );
        let opts = |cached: bool| CheckOptions {
            allow_holes: true,
            cache: cached.then(|| Cache {
                dir: dir.clone(),
                threads: 0,
            }),
            ..CheckOptions::on(stack)
        };
        let run = |lts: &str, cached: bool| {
            check_modules(&roots, &mut host.resolver(lts), opts(cached)).expect("it opens")
        };
        let loaded = |checked: &LibraryChecked| {
            let m = checked.module("S.Built").expect("reported");
            matches!(m.origin, ModuleOrigin::Artifact { .. })
        };
        let first = notes(&run(LTS, true));
        assert!(
            first.iter().any(|note| note.contains("`lts.start`")),
            "{first:?}"
        );
        let again = run(LTS, true);
        assert!(loaded(&again));
        assert_eq!(notes(&again), first);
        // a name more, which nothing that was shown has to do with
        let more = format!("{LTS}\nabbrev pub other : Start\nother = start\n");
        let warm = run(&more, true);
        assert!(loaded(&warm), "the file is kept");
        assert_eq!(notes(&warm), notes(&run(&more, false)));
        assert_eq!(notes(&warm), first);
        // a second constructor of that name
        let shared = format!("{LTS}\npub data Other : Type 0 where\n  start : Other\n");
        let cold = notes(&run(&shared, false));
        assert_ne!(cold, first, "the edit moves the note");
        let warm = run(&shared, true);
        assert!(!loaded(&warm), "the module is made again");
        assert_eq!(notes(&warm), cold);
        // and back
        assert_eq!(notes(&run(LTS, true)), first);
        // a module in reach whose name begins as the qualifier is spelled
        let reaches = format!("from lts.X use x\n\n{LTS}");
        let cold = notes(&run(&reaches, false));
        assert!(
            cold.iter().any(|note| note.contains("`S.Lts.start`")),
            "{cold:?}"
        );
        let warm = run(&reaches, true);
        assert!(!loaded(&warm), "the module is made again");
        assert_eq!(notes(&warm), cold);
        let _ = std::fs::remove_dir_all(&dir);
    });
}

const LTS_WIDE: &str = "pub data Start : Type 0 where\n  start : Start\n  other : Start\n\nabbrev pub pick : Start → Start\npick x = x\n\n\
                        pub record Box : Type 0 where\n  pub open-it : Start\n  pub shut : Start\n";
const FN: &str = "from S.Lts use Start\n\npub record Fn : Type 0 where\n  pub go : Start → Start\n";

/// What the text `src` shows of its declarations `names`, checked as the module `M`; and what it shows of them driven through an entry, as a host would build it. The text is made
/// to spell `Start` and `start`, so that it supposes no `use` line for them: what a host builds supposes none.
fn as_a_text_and_as_built(
    src: &str,
    names: &[&str],
    twin: bool,
    stack: antt_terms::StackBudget,
) -> [Vec<String>; 2] {
    let src = &format!("{src}{}", super::supposed_lines::spelling("Start start"));
    let resolver = || {
        let texts = [("S.Lts", LTS_WIDE), ("S.Fn", FN)];
        MemoryModules(Map::from_iter(
            texts.map(|(n, t)| (n.to_string(), t.to_string())),
        ))
    };
    let opts = || CheckOptions {
        allow_holes: true,
        ..CheckOptions::on(stack)
    };
    let of = |decls: &[crate::session::DeclReport]| -> Vec<String> {
        let named: Vec<_> = (decls
            .iter()
            .filter(|d| names.contains(&d.name.as_str()))
            .cloned())
        .collect();
        assert_eq!(named.len(), names.len());
        shown_of(&named)
    };
    let text = crate::session::check_with(src, "M", &mut resolver(), opts());
    let built = super::entry::reports_of_the_driven("M", src, &mut resolver(), opts(), twin);
    [of(&text.decls), of(&built.expect("it can be driven"))]
}

/// A way that the header gives is none where a reader would find something else under its first name. Each text is checked, and driven through an entry as a host would build it:
/// the two show the same of the declarations that are named.
#[test]
fn a_stated_way_that_is_hidden_is_not_written() {
    let cases: [(&str, &[&str], &str); 6] = [
        // an `open` line above brings a name that a stated line brings too: else one spelling would stand for two items in one goal, which `refl` would then seem to prove
        (
            "from S.Lts use Start, pick\nfrom S.Fn use Fn\n\nabbrev r : Fn\nr = record { go = λ y. S.Lts.start }\n\nopen r use go as pick\n\n\
             f : (x : Start) → Prim.Id Start (S.Lts.pick x) (pick x)\nf x = ?\n",
            &["f"],
            "⊢ Id Start (S.Lts.pick x) (pick x)",
        ),
        // such a line in a block, for the group in the block and for the one after it
        (
            "from S.Lts use Start, pick, Box\n\nmod _ (r : Box) where\n  open r use open-it as pick\n\n  \
             f : (x : Start) → Prim.Id Start (S.Lts.pick x) pick\n  f x = ?\n\ng : (x : Start) → Prim.Id Start (pick x) x\ng x = ?\n",
            &["f", "g"],
            "⊢ Id Start (S.Lts.pick x) pick",
        ),
        // such a line takes a qualifier's name
        (
            "use S.Lts as lts\n\nabbrev r : S.Lts.Box\nr = record { open-it = S.Lts.start ; shut = S.Lts.start }\n\nopen r use open-it as lts\n\n\
             f : (x : S.Lts.Start) → Prim.Id S.Lts.Start x lts\nf x = ?\n",
            &["f"],
            "⊢ Id S.Lts.Start x lts",
        ),
        // a binder INSIDE the type of a block's parameter is no parameter, and hides nothing in the block
        (
            "use S.Lts as lts\n\nmod _ (f : (lts : S.Lts.Start) → S.Lts.Start) where\n  \
             g : (x : lts.Start) → Prim.Id lts.Start (lts.pick x) (f x)\n  g x = ?\n",
            &["g"],
            "⊢ Id lts.Start (lts.pick x) (f x)",
        ),
        // a variable of ONE clause: while the group is admitted the header counts as not bringing the name, in the other clause's goal too
        (
            "use S.Lts as lts\n\ndata B : Type 0 where\n  t : B\n  u : B\n\nf : B → lts.Start → lts.Start\nf t lts = lts\nf u x = ?\n",
            &["f"],
            "x : S.Lts.Start",
        ),
        // the same of a name that an `open` line in force brings
        (
            "from S.Lts use Start, Box\n\ndata B : Type 0 where\n  t : B\n  u : B\n\nmod _ (r : Box) where\n  open r use open-it as oo\n\n  \
             f : B → Start → Prim.Id Start oo oo\n  f t oo = ?\n  f u x = ?\n",
            &["f"],
            "⊢ Id Start",
        ),
    ];
    antt_terms::with_large_stack(move |stack| {
        for (src, names, holds) in cases {
            let [text, built] = as_a_text_and_as_built(src, names, false, stack);
            assert_eq!(built, text, "{src}");
            assert!(built[0].contains(holds), "{}", built[0]);
        }
    });
}

/// A generated binder has no spelling for a reader, so it hides no stated way, whatever its hint is.
#[test]
fn a_generated_binder_hides_no_stated_way() {
    antt_terms::with_large_stack(|stack| {
        let src = "use S.Lts as lts\n\nf : lts.Start → lts.Start\nf lts = ?\n";
        let [text, given] = as_a_text_and_as_built(src, &["f"], false, stack);
        assert_eq!(given, text);
        assert!(given[0].contains("lts : S.Lts.Start"), "{}", given[0]);
        let [_, generated] = as_a_text_and_as_built(src, &["f"], true, stack);
        assert!(
            generated[0].contains(": lts.Start") && !generated[0].contains("S.Lts"),
            "{}",
            generated[0]
        );
    });
}

/// A declaration's record is not kept where an item's OWN way comes while a way behind a qualifier stays. With a second constructor `start` in `S.Lts`, `lts.start` is
/// no way of the item's own, and `search`'s note keeps the listed term's words; without it, the note writes the term as it reads back. The read of how the header lets the item be
/// written tells the two states apart (`incr`, `brought_hash`). This text guards against a stale note when the second constructor is taken out. (The other way
/// round the record was made again before, too: that direction is held here, and proves nothing of the mend.)
#[test]
fn a_record_goes_with_the_items_own_way() {
    antt_terms::with_large_stack(|stack| {
        let one = "pub data Start : Type 0 where\n  start : Start\n\ninfixl 6 ◌⊕◌\nabbrev pub ◌⊕◌ : Start → Start → Start\na ⊕ b = a\n";
        let two = format!("{one}\npub data Other : Type 0 where\n  start : Other\n");
        let main = "use S.Lts as lts\nfrom S.Lts use ◌⊕◌\n\nabbrev op : lts.Start\nop = search (lts.Start.start ⊕ lts.Start.start)\n";
        let dir = std::env::temp_dir().join(format!("antt-own-way-{}", std::process::id()));
        let run = |lts: &str, cached: bool| -> Vec<String> {
            let texts = [("S.Lts", lts), ("M", main)];
            let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
            let opts = CheckOptions {
                cache: cached.then(|| Cache {
                    dir: dir.clone(),
                    threads: 0,
                }),
                ..CheckOptions::on(stack)
            };
            let roots = ["M".to_string()];
            let checked = check_modules(&roots, &mut MemoryModules(Map::from_iter(texts)), opts);
            let checked = checked.expect("it opens");
            let m = checked.module("M").expect("reported");
            (m.decls.iter())
                .flat_map(|d| d.notes.iter().map(|(_, note)| note.clone()))
                .collect()
        };
        for (first, then) in [(two.as_str(), one), (one, two.as_str())] {
            let _ = std::fs::remove_dir_all(&dir);
            let before = run(first, true);
            let (warm, cold) = (run(then, true), run(then, false));
            assert_eq!(warm, cold);
            assert_ne!(warm, before);
        }
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// A host's own `open` line. A group that a host hands over as data does not carry the names that `open` lines in force bring, so it is the line itself that takes the name: above it
/// the stated way is written, below it the whole path.
#[test]
fn a_hosts_open_line_takes_a_stated_way() {
    antt_terms::with_large_stack(|stack| {
        let host = Shows {
            sound: true,
            opens: true,
            ..Shows::default()
        };
        let lts = format!(
            "{LTS_WIDE}\nabbrev pub bx : Box\nbx = record {{ open-it = start ; shut = start }}\n"
        );
        let roots = BUILT.map(str::to_string);
        let checked = check_modules(&roots, &mut host.resolver(&lts), CheckOptions::on(stack));
        let shown = shown(&checked.expect("it opens"));
        let of = |name: &str| {
            let found = shown.iter().find(|d| d.starts_with(&format!("{name} ")));
            found.unwrap_or_else(|| panic!("{name} is reported: {shown:?}"))
        };
        assert!(
            of("plain").contains("    s : lts.Start\n  ⊢ Id lts.Start lts.start s\n"),
            "{}",
            of("plain")
        );
        assert!(
            of("below").contains("    s : S.Lts.Start\n  ⊢ Id S.Lts.Start S.Lts.start s\n"),
            "{}",
            of("below")
        );
    });
}
