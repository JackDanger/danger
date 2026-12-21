// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a session that prints ([`print_modules`]) loads of the modules beneath those that it prints.

use super::cells::RefCell;
use super::nm;
use crate::build::{Argument, Group, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::session::entry::UseLine;
use crate::session::{
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, check_modules, print_modules,
};
use crate::span::Span;
use std::collections::BTreeMap;
use std::sync::Arc;

const AT: Span = Span { start: 0, end: 0 };
const BY: &str = "this test";

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev pub add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n";
const TIE: &str = "from S.Nat use ℕ, zero\n\nabbrev pub one : ℕ\none = zero\n";
/// A root of the check that the printed module does not reach.
const FAR: &str = "from S.Nat use ℕ, zero\n\nabbrev pub far : ℕ\nfar = zero\n";
/// Only a printed module imports it. It names an item by a path that begins at `S.F`.
const EXTRA: &str = "from S.Nat use ℕ\n\nabbrev pub extra : ℕ\nextra = S.F.two\n";

/// The plug-in of the root `S`. `S.Nat`, `S.Far`, `S.Extra` and `S.F.Tie` are texts. `S.F` is filled, and declares `two`; its child `S.F.Proof` is filled too.
#[derive(Clone, Default)]
struct Offers {
    /// further children of `S.F`
    late: Arc<RefCell<Vec<&'static str>>>,
}

impl Plugin for Offers {
    fn root(&self) -> &str {
        "S"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let child = |name: &str| Child {
            name: name.to_string(),
            public: false,
        };
        Some(match name {
            // (a text's children are its `mod` lines)
            "S.Nat" | "S.Far" | "S.Extra" | "S.F.Tie" => return None,
            "S" => ["Nat", "Far", "Extra", "F"].map(child).to_vec(),
            "S.F" => (["Tie", "Proof"].into_iter())
                .chain(self.late.borrow().iter().copied())
                .map(child)
                .collect(),
            _ => Vec::new(),
        })
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = |imports: &[&str], uses: &[(&str, Option<&str>)]| BuiltModule {
            stretches: Vec::new(),
            uses: (uses.iter())
                .map(|(path, rename)| {
                    super::stated_use(UseLine {
                        applied: Default::default(),
                        path: path.to_string(),
                        rename: rename.map(nm),
                        public: false,
                        unfoldable: false,
                        at: AT,
                        form: None,
                    })
                })
                .collect(),
            imports: (imports.iter())
                .map(|module| BuiltImport {
                    module: module.to_string(),
                    at: crate::span::Handle(1).into(),
                })
                .collect(),
            ..BuiltModule::default()
        };
        let late = |child: &str| self.late.borrow().contains(&child);
        Ok(PluginModule {
            built: match name {
                "S.F" => Some(built(&["S.Nat"], &[])),
                "S.F.Proof" => Some(built(&["S.Nat", "S.F.Tie"], &[])),
                "S.F.Offered" if late("Offered") => Some(built(
                    &["S.Nat", "S.F.Tie", "S.Extra"],
                    &[
                        ("S.Nat.ℕ", None),
                        ("S.F.Tie", Some("tie")),
                        ("S.Extra.extra", None),
                    ],
                )),
                "S.Nat" | "S.Far" | "S.Extra" | "S.F.Tie" => None,
                _ => return Err(format!("no module `{name}`")),
            },
            syntax: Vec::new(),
            identity: String::new(),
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
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let mut b = m.builder();
        let one = |m: &mut Filling<'_, 't>, module: &str, name: &str| {
            m.named(module, &nm(name))[0].global
        };
        // `name : ℕ`, `name = body`
        let mut define = |m: &mut Filling<'_, 't>,
                          names: &mut NameTable<'_, 't>,
                          name: &str,
                          parts: &dyn Fn(&mut Filling<'_, 't>, &mut Group<'t>) -> (Node, Node)|
         -> Result<(), Refusal> {
            let mut g = b.group(&[], &[]);
            let (ty, body) = parts(m, &mut g);
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let name = names.given(&nm(name), BY, AT)?;
            let out = m.submit(names, &g.function(name, ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            Ok(())
        };
        let nat = |m: &mut Filling<'_, 't>, g: &mut Group<'t>| g.global(one(m, "S.Nat", "ℕ"), AT);
        match name {
            "S.F" => define(&mut m, &mut names, "two", &|m, g| {
                let (suc, zero) = (one(m, "S.Nat", "suc"), one(m, "S.Nat", "zero"));
                let (f, a) = (
                    g.constructor_ref(vec![suc], AT),
                    g.constructor_ref(vec![zero], AT),
                );
                (nat(m, g), g.app(f, Argument::Explicit(a), AT))
            }),
            "S.F.Proof" => define(&mut m, &mut names, "p", &|m, g| {
                (nat(m, g), g.global(one(m, "S.F.Tie", "one"), AT))
            }),
            "S.F.Offered" => {
                define(&mut m, &mut names, "returns", &|m, g| {
                    (nat(m, g), g.hole(None, None, AT))
                })?;
                let returns = m.exports().named("returns")[0].global;
                define(&mut m, &mut names, "spec", &|m, g| {
                    (nat(m, g), g.global(returns, AT))
                })?;
                define(&mut m, &mut names, "more", &|m, g| {
                    (nat(m, g), g.global(one(m, "S.Extra", "extra"), AT))
                })
            }
            _ => Ok(()),
        }
    }
}

impl Offers {
    fn resolver(&self) -> WithPlugins<'static> {
        let texts = [
            ("S.Nat", NAT),
            ("S.Far", FAR),
            ("S.Extra", EXTRA),
            ("S.F.Tie", TIE),
        ];
        let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
        let plugins = Plugins::new(vec![Arc::new(self.clone())]).expect("one");
        let inner = Box::new(MemoryModules(Map::from_iter(texts)));
        WithPlugins::new(inner, plugins).expect("each root is a library")
    }

    /// A plain check of `roots`, without the record of what was judged (`crate::judged`).
    fn checked(&self, roots: &[&str], opts: CheckOptions) -> LibraryChecked {
        if let Some(cache) = &opts.cache {
            super::without_the_record(&cache.dir);
        }
        let roots: Vec<String> = roots.iter().map(|root| root.to_string()).collect();
        check_modules(&roots, &mut self.resolver(), opts).expect("it opens")
    }
}

const WIDER: [&str; 4] = ["S.F", "S.F.Proof", "S.Far", "S.Extra"];

/// A cache directory of this test's own, empty.
fn fresh(name: &str) -> std::path::PathBuf {
    let dir =
        std::env::temp_dir().join(format!("antt-prints-by-need-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

fn over(dir: &std::path::Path, stack: antt_terms::StackBudget) -> CheckOptions {
    CheckOptions {
        cache: Some(Cache {
            dir: dir.to_path_buf(),
            threads: 0,
        }),
        session_wanted: false,
        ..CheckOptions::on(stack)
    }
}

/// Every file under `dir`, by its path from there, with its bytes. All but the records of what was judged (`crate::judged`; [`super::records_in`]).
fn files(dir: &std::path::Path) -> BTreeMap<String, Vec<u8>> {
    let (mut found, mut todo) = (BTreeMap::new(), vec![dir.to_path_buf()]);
    while let Some(folder) = todo.pop() {
        for entry in std::fs::read_dir(&folder).into_iter().flatten().flatten() {
            let path = entry.path();
            match path.is_dir() {
                true => todo.push(path),
                false if super::records_in(dir).contains(&path) => {}
                false => {
                    let name = path
                        .strip_prefix(dir)
                        .expect("under it")
                        .display()
                        .to_string();
                    found.insert(name, std::fs::read(&path).expect("readable"));
                }
            }
        }
    }
    found
}

/// What a check says, as far as two checks can be held together: of each module its name, where it came from, whether it stopped, and each declaration's status and errors.
fn said(checked: &LibraryChecked) -> Vec<String> {
    (checked.modules.iter().chain(&checked.opened_for_nothing))
        .map(|m| {
            let decls: Vec<_> = (m.decls.iter())
                .map(|d| {
                    let errors: Vec<_> = d.errors.iter().map(|e| e.message.finding()).collect();
                    (d.name.clone(), d.status, errors)
                })
                .collect();
            let stopped = m.stopped.as_ref().map(|e| e.message.finding());
            format!(
                "{} {:?} {stopped:?} {decls:?}",
                m.name,
                std::mem::discriminant(&m.origin)
            )
        })
        .collect()
}

const OFFERED: &str = "from S.Nat use ℕ\nuse S.F.Tie as tie\nfrom S.Extra use extra\n\nabbrev pub returns : ℕ\nreturns = ?\n\nabbrev pub spec : ℕ\nspec = returns\n\nabbrev pub more : ℕ\nmore = extra\n";

#[test]
fn a_given_child_that_is_no_module_has_no_line_in_the_print() {
    antt_terms::with_large_stack(|stack| {
        let host = Offers::default();
        host.late.borrow_mut().push("Nothing");
        let names = ["S.F".to_string()];
        let done = print_modules(&names, &mut host.resolver(), CheckOptions::on(stack));
        let text = &done.expect("it opens").prints[0].1.text;
        assert!(text.starts_with("mod Proof\nmod Tie\n"), "{text}");
    });
}

/// The definitions that the kernel holds, by name.
fn definitions(checked: &LibraryChecked) -> Vec<String> {
    (checked.globals.defs().iter().flatten())
        .map(|d| d.name.to_string())
        .collect()
}

/// [`over`], for a caller that wants the session: every module is loaded whole.
fn whole_over(dir: &std::path::Path, stack: antt_terms::StackBudget) -> CheckOptions {
    CheckOptions {
        session_wanted: true,
        ..over(dir, stack)
    }
}

/// [`print_modules`] loads, of what it opens, what is asked for, with types or without: here for a module whose checked file holds, and which is filled all the same.
#[test]
fn a_session_that_only_prints_loads_what_is_asked_for() {
    [false, true].into_iter().for_each(prints_what_is_asked_for);
}

fn prints_what_is_asked_for(record_info: bool) {
    antt_terms::with_large_stack(move |stack| {
        let host = Offers::default();
        let [lean, full] = ["print-lean", "print-full"].map(fresh);
        for dir in [&lean, &full] {
            assert!(host.checked(&WIDER, over(dir, stack)).accepted());
        }
        let names = ["S.F.Proof".to_string()];
        let printed = |opts| {
            let opts = CheckOptions {
                record_info,
                ..opts
            };
            print_modules(&names, &mut host.resolver(), opts).expect("it opens")
        };
        let (by_need, whole) = (
            printed(over(&lean, stack)),
            printed(whole_over(&full, stack)),
        );
        assert!(by_need.checked.first_attempt.is_none());
        assert_eq!(by_need.prints.len(), 1);
        assert_eq!(by_need.prints, whole.prints);
        assert_eq!(said(&by_need.checked), said(&whole.checked));
        assert!(files(&lean) == files(&full), "the two leave other files");
        let (held, all) = (definitions(&by_need.checked), definitions(&whole.checked));
        for (name, there) in [("S.F.Tie.one", true), ("S.Nat.dbl", false)] {
            assert_eq!(held.iter().any(|d| d == name), there, "{name}: {held:?}");
            assert!(all.iter().any(|d| d == name), "{name}: {all:?}");
        }
        for dir in [lean, full] {
            let _ = std::fs::remove_dir_all(dir);
        }
    });
}

/// And under `allow_holes`, where a host prints a module with holes in a session of its own: no cached file here states a hole, so none is loaded whole.
#[test]
fn a_session_that_prints_under_allow_holes_loads_what_is_asked_for() {
    antt_terms::with_large_stack(|stack| {
        let host = Offers::default();
        let [lean, full] = ["holes-lean", "holes-full"].map(fresh);
        for dir in [&lean, &full] {
            assert!(host.checked(&WIDER, over(dir, stack)).accepted());
        }
        *host.late.borrow_mut() = vec!["Offered"];
        let names = ["S.F.Offered".to_string()];
        let printed = |opts: CheckOptions| {
            let opts = CheckOptions {
                allow_holes: true,
                ..opts
            };
            print_modules(&names, &mut host.resolver(), opts).expect("it opens")
        };
        let (by_need, whole) = (
            printed(over(&lean, stack)),
            printed(whole_over(&full, stack)),
        );
        assert!(by_need.checked.first_attempt.is_none());
        assert_eq!(by_need.prints[0].1.text, OFFERED);
        assert_eq!(by_need.prints, whole.prints);
        assert_eq!(said(&by_need.checked), said(&whole.checked));
        let assumed = by_need.checked.globals.trust_report().assumed;
        let built_in = crate::session::BUILT_IN_AXIOMS.len();
        assert_eq!(assumed[built_in..], ["S.F.Offered.returns".into()]);
        assert_eq!(assumed, whole.checked.globals.trust_report().assumed);
        assert!(files(&lean) == files(&full), "the two leave other files");
        let (held, all) = (definitions(&by_need.checked), definitions(&whole.checked));
        for (name, there) in [
            ("S.Extra.extra", true),
            ("S.Nat.dbl", false),
            ("S.F.Tie.one", false),
        ] {
            assert_eq!(held.iter().any(|d| d == name), there, "{name}: {held:?}");
            assert!(all.iter().any(|d| d == name), "{name}: {all:?}");
        }
        for dir in [lean, full] {
            let _ = std::fs::remove_dir_all(dir);
        }
    });
}

/// Where a session that keeps the texts alone starts over, the text that comes back is the one that a whole load prints.
#[test]
fn after_a_start_over_the_last_text_counts() {
    antt_terms::with_large_stack(|stack| {
        let (host, dir) = (Offers::default(), fresh("texts-again"));
        assert!(host.checked(&WIDER, over(&dir, stack)).accepted());
        let names = ["S.F.Proof".to_string()];
        let whole = print_modules(&names, &mut host.resolver(), whole_over(&dir, stack));
        crate::by_need::NOTHING_ENTERS_AHEAD.set(true);
        let done = crate::session::print_texts(&names, &mut host.resolver(), over(&dir, stack));
        crate::by_need::NOTHING_ENTERS_AHEAD.set(false);
        let done = done.expect("it opens");
        assert!(done.checked.first_attempt.is_some());
        assert_eq!(done.prints.len(), 1);
        assert_eq!(
            done.prints[0].1.text,
            whole.expect("it opens").prints[0].1.text
        );
        let _ = std::fs::remove_dir_all(dir);
    });
}
