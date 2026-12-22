// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that the print of what was built ([`crate::print`]) reads back: a text is driven through an entry group by group, as a host's
//! would be, and what the entry printed is driven again.

use super::nm;
use crate::ast::{BinderKind, Derived, Fixity, GlobalId};
use crate::build::{
    ArgPat, Argument, Bind, Builder, Group, LamBind, Let, LetBind, Level, Lhs, Misuse, Node,
    OpHead, Pat, PatHead, TuplePattern, Var,
};
use crate::cst::Assoc;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::{NameRef, NameTable};
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::print::{Place, PlaceId, Printed, Shown, Stands};
use crate::scope::{FileId, ResKind, Resolution};
use crate::session::entry::{Built, Entry, GuestScope, ImportLine, UseLine};
use crate::session::{
    Cache, CheckOptions, Child, MemoryModules, NoModules, Status, check_modules, print_modules,
};
use crate::span::Span;
use std::sync::Arc;

pub(super) use crate::print::comparable;

/// Every `.antt` file under `dirs`, which are given from antt's root.
pub(super) fn files(dirs: &[&str]) -> Vec<std::path::PathBuf> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let (mut files, mut dirs): (Vec<_>, Vec<_>) =
        (Vec::new(), dirs.iter().map(|d| root.join(d)).collect());
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
            let p = e.expect("entry").path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == "antt") {
                files.push(p);
            }
        }
    }
    files.sort();
    files
}

/// The first line in which two texts differ, as each has it.
fn first_difference(a: &str, b: &str) -> String {
    let differ = a
        .lines()
        .zip(b.lines())
        .enumerate()
        .find(|(_, (a, b))| a != b);
    match differ {
        Some((k, (a, b))) => format!("line {}:\n  {a}\n  {b}", k + 1),
        None => format!(
            "one has {} lines, the other {}",
            a.lines().count(),
            b.lines().count()
        ),
    }
}

/// Checks the places of `print` against the resolution table that antt's scope checker made of its text: each says of the same uses that they
/// name what is bound or declared at the same place of the text. Left out on both sides: what is declared in another text.
fn places_agree(print: &Printed, resolved: &[Resolution]) -> Result<(), String> {
    type Pairs = std::collections::BTreeSet<((u32, u32), (u32, u32))>;
    let at = |p: &Place| (p.at.start, p.at.end);
    let declared = |item: &std::sync::Arc<str>| {
        (print.places.iter())
            .find(|p| matches!(&p.stands, Stands::Declared(Some(name)) if name == item))
            .map(at)
    };
    let mut said = Pairs::new();
    for p in &print.places {
        match &p.stands {
            Stands::Local(q) => _ = said.insert((at(p), at(&print.places[q.0 as usize]))),
            Stands::Global(g) => said.extend(declared(g).map(|site| (at(p), site))),
            Stands::OneOf(all) => {
                said.extend(all.iter().filter_map(|g| Some((at(p), declared(g)?))))
            }
            Stands::Declared(_)
            | Stands::Bound
            | Stands::Module(_)
            | Stands::Label
            | Stands::Written => {}
        }
    }
    let read: Pairs = (resolved.iter())
        .filter(|r| r.site.file == FileId(0) && r.occurrence != r.site.span)
        .filter(|r| !matches!(r.kind, ResKind::Hole | ResKind::Module))
        // (a name of a `where` block's `open` line leads to the line's list, where the print has a label)
        .filter(|r| {
            let there = (r.site.span.start, r.site.span.end);
            !(print.places.iter()).any(|p| at(p) == there && p.stands == Stands::Label)
        })
        .map(|r| {
            (
                (r.occurrence.start, r.occurrence.end),
                (r.site.span.start, r.site.span.end),
            )
        })
        .collect();
    // (the scope checker has no row for the name on a fixity line)
    let on_a_fixity_line = |from: u32| {
        let before = &print.text[..from as usize];
        let line = &before[before.rfind('\n').map_or(0, |n| n + 1)..];
        matches!(
            line.split_whitespace().next(),
            Some("infix" | "infixl" | "infixr")
        )
    };
    said.retain(|((from, _), _)| !on_a_fixity_line(*from));
    let text =
        |(from, to): (u32, u32)| format!("`{}` at {from}", &print.text[from as usize..to as usize]);
    let shown =
        |(use_, site): &((u32, u32), (u32, u32))| format!("{} for {}", text(*use_), text(*site));
    let only_said: Vec<_> = said.difference(&read).take(3).map(shown).collect();
    let only_read: Vec<_> = read.difference(&said).take(3).map(shown).collect();
    match only_said.is_empty() && only_read.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "only the places say {only_said:?}; only the scope checker says {only_read:?}"
        )),
    }
}

/// What is wrong with a print: in a word, and at length.
type Wrong = (String, String);

/// Checks that the print in `first`, which came of driving the text at `path`, reads back. `same_trees`: also to the trees that were printed.
fn reads_back(
    path: &std::path::Path,
    first: &super::entry::Driven,
    same_trees: bool,
    stack: antt_terms::StackBudget,
    cache: Option<&std::path::Path>,
) -> Result<(), (&'static str, String)> {
    let (print, trees) = (&first.print, &first.trees);
    let Some(second) = super::entry::printed(path, &print.text, stack, cache, false) else {
        let why = match crate::parse_file(&print.text, stack) {
            Err(e) => e.render(&print.text),
            Ok(_) => "it parses".to_string(),
        };
        return Err(("the print cannot be driven", why));
    };
    let names =
        |trees: &[super::entry::Tree]| trees.iter().map(|t| t.name.clone()).collect::<Vec<_>>();
    if names(trees) != names(&second.trees) {
        let (was, is) = (names(trees), names(&second.trees));
        let gone: Vec<_> = was.iter().filter(|n| !is.contains(n)).collect();
        let new: Vec<_> = is.iter().filter(|n| !was.contains(n)).collect();
        return Err((
            "other groups",
            format!("gone: {gone:?}; new: {new:?}\n{}", print.text),
        ));
    }
    // (A group that holds a nested action is held to its likeness. The maker of the action's variable is given with the action's words as they were written, and a
    // print drops a bracket that is not needed. And where the block must be written as a chain of `◌>>=◌`, the print writes the variable's binder.)
    // (So is one with an `open` line in a `where` block or a record's body: the print writes the projections, whose tokens hold a dot.)
    let same = |a: &super::entry::Tree, b: &super::entry::Tree| {
        a.tree == b.tree || (a.by_likeness && a.likeness.is_some() && a.likeness == b.likeness)
    };
    let other = (trees.iter().zip(&second.trees)).find(|(a, b)| !same(a, b));
    if let (true, Some((a, _))) = (same_trees, other) {
        return Err(("another tree", format!("`{}` in\n{}", a.name, print.text)));
    }
    if first.statuses != second.statuses {
        return Err(("other verdicts", print.text.clone()));
    }
    // (Less the comment above the print's own `use` lines. Read as a text, those lines are stated ones, so the second print has them with no comment, and only the rest is compared.)
    let stated = print.text.replace(OWN, "");
    if second.print.text != stated {
        return Err((
            "the print's print is another",
            first_difference(&stated, &second.print.text),
        ));
    }
    if let Err(said) = places_agree(print, &second.resolved) {
        return Err(("the places are not the scope checker's", said));
    }
    // (the print reads back: so the net has nothing to say of it)
    if !print.read_otherwise.is_empty() {
        let said = format!("{:?}\n{}", print.read_otherwise, print.text);
        return Err(("the net gives a false alarm", said));
    }
    let brought = crate::session::operators::of_file(path, &print.text, Default::default(), stack);
    let brought = brought.map_err(|why| ("`antt fmt` refuses it", why))?;
    let (plugins, width) = (Default::default(), Some(crate::fmt::WIDTH));
    let laid_out = crate::parse_file(&print.text, stack).and_then(|(toks, cst)| {
        let text = (&*print.text, &toks, &cst);
        crate::fmt::with_its_lines_broken(text, stack, &plugins, &brought, width)
    });
    match laid_out {
        Ok(formatted) if formatted.trim_end() == print.text.trim_end() => Ok(()),
        Ok(formatted) => Err((
            "`antt fmt` lays it out otherwise",
            first_difference(&print.text, &formatted),
        )),
        Err(e) => Err(("`antt fmt` refuses it", format!("{e:?}"))),
    }
}

fn lines_broken_anew(print: &str) -> String {
    let stack = antt_terms::StackBudget::UNLIMITED;
    let (toks, cst) = crate::parse_file(print, stack).expect("it parses");
    let (text, plugins) = ((print, &toks, &cst), Default::default());
    crate::fmt::with_its_lines_broken(text, stack, &plugins, &[], None).expect("it is laid out")
}

/// Checks what each recorded type of a text that was driven says that it is about ([`crate::elab::About`]): a node or a name of a numbered
/// arena. A node as a whole, and a name's token, is recorded at the same place each time. There is one exception: a probe is run
/// once more with its contents in its stead ([`crate::ast::Ast::take_probes`]), and in that run its node stands at the contents' place.
/// Only a formula has no more than its place.
fn records_say_what_they_are_about(recorded: &[crate::elab::Info]) -> Result<(), String> {
    use crate::elab::About;
    let mut whole: crate::hash::Map<About, Span> = Default::default();
    for i in recorded {
        match i.about {
            About::Node(0, _) | About::Head(0, _) => {
                return Err(format!("in an arena with no number: {i:?}"));
            }
            About::Node(..) | About::Name(_) => {
                let at = *whole.entry(i.about).or_insert(i.span);
                if !(at.covers(i.span) || i.span.covers(at)) {
                    return Err(format!("recorded at {at:?} before: {i:?}"));
                }
            }
            // (an operator's parts stand at several places)
            About::Head(..) => {}
            About::Place if i.ty == "𝔽" => {}
            About::Place => return Err(format!("about nothing: {i:?}")),
        }
    }
    Ok(())
}

/// Checks the types that were laid over `print` by what each record is about against what the records say by their spans, which is how an
/// editor lays them over a text. `src` is the text that was driven. There a name's place in the tree is its own, so wherever one thing
/// alone was recorded at a span the two must agree: so each record names the right node. `all_is_elaborated`: every declaration was
/// admitted or is an axiom, and no note says that text in a dead position was passed over. Only such a text is held to having a type at each binder:
/// a declaration that is refused stops part-way. Returns how many places were compared.
fn types_agree(
    src: &str,
    print: &Printed,
    recorded: &[crate::elab::Info],
    all_is_elaborated: bool,
) -> Result<usize, String> {
    use crate::elab::{About, InfoKind, Run};
    // (a name that is a node by itself is one thing)
    let thing = |about: About| match about {
        About::Head(tree, node) => About::Node(tree, node),
        other => other,
    };
    let mut at: crate::hash::Map<Span, Option<About>> = Default::default();
    let mut nodes: crate::hash::Map<Span, Vec<(Option<Run>, &str)>> = Default::default();
    let mut names: crate::hash::Map<Span, Vec<&str>> = Default::default();
    let mut at_their_use: crate::hash::Map<Span, Vec<&str>> = Default::default();
    for i in recorded {
        // (A tactic's account of its call is recorded as a node's type is, at the tactic's name. Where the call is that name alone, `cc`, it is a second thing at the call's span.)
        let about = match (i.kind, i.about) {
            (InfoKind::Checked | InfoKind::Synthesized, About::Head(..)) => i.about,
            _ => thing(i.about),
        };
        let one = at.entry(i.span).or_insert(Some(about));
        if *one != Some(about) {
            *one = None;
        }
        match i.kind {
            InfoKind::Checked | InfoKind::Synthesized => {
                i.add_reading(nodes.entry(i.span).or_default(), &i.ty);
            }
            InfoKind::Name | InfoKind::HeadAtItsUse => {
                let readings = match i.kind {
                    InfoKind::Name => &mut names,
                    _ => &mut at_their_use,
                };
                let readings = readings.entry(i.span).or_default();
                if !readings.contains(&i.ty.as_str()) {
                    readings.push(&i.ty);
                }
            }
            _ => {}
        }
    }
    let as_written = crate::ide::binders_shown_as_written(src);
    let trees_recorded: std::collections::BTreeSet<u32> = (recorded.iter())
        .filter_map(|i| match i.about {
            About::Node(tree, _) | About::Head(tree, _) => Some(tree),
            _ => None,
        })
        .collect();
    let (mut compared, mut untyped) = (0, Vec::new());
    for (k, p) in print.places.iter().enumerate() {
        // (the printer names an item as the session's tables do when it is over: else the item is not found, and has no color)
        if let (Stands::Global(name) | Stands::Declared(Some(name)), None) = (&p.stands, p.kind) {
            return Err(format!("`{name}` is no item's whole name"));
        }
        // (every name has a color, wherever what it stands for is declared; the bytes of a refused node have none)
        if p.kind.is_none() && p.stands != Stands::Written {
            let name = &print.text[p.at.start as usize..p.at.end as usize];
            return Err(format!("`{name}` ({:?}) has no color", p.stands));
        }
        let laid = print.types.iter().find(|t| t.place == PlaceId(k as u32));
        // (A binder that an editor shows by what the text writes at it has its type recorded in a tree that is printed: unless nothing
        // at all was recorded of its tree, as of a declaration that was not elaborated, or was elaborated again without recording.
        // Its tree is taken to be that of the next name that has one: a binder stands before its scope.)
        let tree_of = |q: &Place| match q.about {
            Some(About::Node(tree, _) | About::Head(tree, _)) => Some(tree),
            _ => None,
        };
        let its_tree = print.places[k..].iter().find_map(tree_of);
        if p.stands == Stands::Bound
            && as_written.contains(&p.from)
            && laid.and_then(|t| t.here).is_none()
            && its_tree.is_none_or(|tree| trees_recorded.contains(&tree))
        {
            let name = &print.text[p.at.start as usize..p.at.end as usize];
            let line_from = print.text[..p.at.start as usize]
                .rfind('\n')
                .map_or(0, |at| at + 1);
            let line = print.text[line_from..].lines().next().unwrap_or("");
            untyped.push(format!("`{name}` in the line: {line}"));
        }
        // (A label's type is another node's. A level's name, or a dimension's in a formula, has the span of the node around it, whose type
        // is not the name's. A formula that is one variable is recorded by its place alone.)
        let name = &print.text[p.at.start as usize..p.at.end as usize];
        if p.stands == Stands::Label
            || p.from.text(src) != name
            || !matches!(at.get(&p.from), Some(Some(one)) if *one != About::Place)
        {
            continue;
        }
        // (what says that a text is cut is kept beside it)
        let uncut = |ty: &str| {
            ty.trim_end_matches(antt_text::print::CUT_MARKER)
                .to_string()
        };
        let of_the_node = nodes.get(&p.from).map(|all| {
            let first = |(k, (_, ty)): &(usize, &(_, &str))| all[..*k].iter().all(|it| it.1 != *ty);
            Vec::from_iter(all.iter().enumerate().filter(first).map(|(_, it)| it.1))
        });
        let of_the_name = || at_their_use.get(&p.from).or_else(|| names.get(&p.from));
        let by_span = (of_the_node.as_ref().or_else(of_the_name)).map(|all| match all[..] {
            [one] => uncut(one),
            _ => all.join(" ∣ "),
        });
        let by_what_it_is = laid
            .and_then(|t| t.here)
            .map(|no| print.shown[no as usize].text.clone());
        if by_span != by_what_it_is {
            return Err(format!(
                "at `{name}` ({:?}, {:?}): {by_span:?} by its span, {by_what_it_is:?} by what it is",
                p.at, p.about
            ));
        }
        compared += 1;
    }
    if !untyped.is_empty() && all_is_elaborated {
        return Err(format!("binders with no type: {}", untyped.join(" ;; ")));
    }
    Ok(compared)
}

/// Checks that the print of the text at `path` reads back, and then the print of the same groups built with generated binders in
/// the place of written ones, whose names may come out primed. `Ok(None)`: the text cannot be driven. Else: at how many of the
/// print's places the types were compared ([`types_agree`]), and how many it has.
pub(super) fn held(
    path: &std::path::Path,
    stack: antt_terms::StackBudget,
    cache: Option<&std::path::Path>,
) -> Result<Option<[usize; 2]>, Wrong> {
    let src = std::fs::read_to_string(path).expect("readable");
    let Some(first) = super::entry::printed(path, &src, stack, cache, false) else {
        return Ok(None);
    };
    // (a check admits the ports whole, so what is refused of them here is the driver's doing)
    let refused = |it: &(String, Status)| !matches!(it.1, Status::Admitted | Status::Axiom);
    let ports = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../port");
    if path.starts_with(ports) && first.statuses.iter().any(refused) {
        let said = format!("{:?}", first.errors);
        return Err(("the text is refused as it is driven".to_string(), said));
    }
    reads_back(path, &first, true, stack, cache)
        .map_err(|(what, said)| (what.to_string(), said))?;
    records_say_what_they_are_about(&first.recorded).map_err(|said| {
        (
            "a recorded type does not say what it is about".to_string(),
            said,
        )
    })?;
    let all_is_elaborated = !first.passes_over
        && (first.statuses.iter())
            .all(|(_, status)| matches!(status, Status::Admitted | Status::Axiom));
    let compared =
        types_agree(&src, &first.print, &first.recorded, all_is_elaborated).map_err(|said| {
            (
                "a type is laid at another place than its span says".to_string(),
                said,
            )
        })?;
    // (the driver numbers the name that an `open` generates as the scope checker does, which a twin's own names would upset)
    if !first.trees.iter().any(|t| t.opens_a_term) {
        let twin = super::entry::printed(path, &src, stack, cache, true).expect("it was driven");
        // (The print must get the twin's own verdicts: a tactic reaches a generated binder as it reaches the name that the print gives it.)
        // (Of a form that a built body shows, the net cannot tell whether it is a strict field.)
        let mut said = twin.print.read_otherwise.iter();
        if !said.any(|it| it.1.contains("an `unfold … in` opens")) {
            reads_back(path, &twin, false, stack, cache)
                .map_err(|(what, said)| (format!("with generated binders: {what}"), said))?;
        }
    }
    Ok(Some([compared, first.print.places.len()]))
}

/// Checks that the print of each of `all` reads back: at most 16 at a time, or with a cache one after another, so that each finds its
/// imports checked by those before it. Returns how many were driven. At half the places of them all or more, the types that were laid
/// over the print have been held to what the records' spans say. (The others have no type of their own: what is declared, a label, a
/// level's name, a module's.)
fn all_read_back(all: &[std::path::PathBuf], cache: Option<&std::path::Path>) -> usize {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let found = std::sync::Mutex::new((0usize, Vec::new()));
    let places = std::sync::Mutex::new([0usize; 2]);
    let workers = match cache {
        Some(_) => 1,
        None => std::thread::available_parallelism().map_or(4, |n| n.get().min(16)),
    };
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                while let Some(path) =
                    all.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    let (p, dir) = (path.clone(), cache.map(std::path::Path::to_path_buf));
                    let held =
                        antt_terms::with_large_stack(move |stack| held(&p, stack, dir.as_deref()));
                    let mut found = found.lock().unwrap();
                    match held {
                        Ok(driven) => {
                            found.0 += usize::from(driven.is_some());
                            let mut places = places.lock().unwrap();
                            let [compared, all] = driven.unwrap_or_default();
                            *places = [places[0] + compared, places[1] + all];
                        }
                        Err((what, said)) => found.1.push((what, path.display().to_string(), said)),
                    }
                }
            });
        }
    });
    let (driven, mut wrong) = found.into_inner().unwrap();
    wrong.sort();
    // (how many of each kind, which texts, and the beginning of what is said of each)
    let mut said = String::new();
    for kind in wrong.chunk_by(|a, b| a.0 == b.0) {
        let paths: Vec<&str> = (kind.iter())
            .map(|(_, path, _)| path.rsplit("/../../").next().unwrap_or(path))
            .collect();
        said += &format!("\n== {}: {}\n{paths:#?}\n", kind[0].0, kind.len());
        for (_, _, at_length) in kind {
            let short: String = at_length.chars().take(240).collect();
            said += &format!("-- {}\n", short.replace('\n', " / "));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} prints are wrong, {driven} are right:{said}",
        wrong.len()
    );
    let [compared, places] = places.into_inner().unwrap();
    assert!(
        compared * 2 >= places,
        "the types were compared at {compared} of {places} places"
    );
    driven
}

/// The accepted fixtures and antt's own library read back from their prints.
#[test]
fn the_prints_of_the_accepted_fixtures_and_the_library_read_back() {
    let all = files(&["fixtures/surface/accept", "lib/src"]);
    let driven = all_read_back(&all, None);
    assert_eq!(driven, all.len(), "every one of them can be driven");
}

/// The same over the three ported libraries, which import one another deeply: so the runs share a cache directory.
#[test]
#[ignore = "long: run by name when print.rs or the scoped tree changes"]
fn the_prints_of_the_ported_libraries_read_back() {
    let mut all = files(&[
        "port/cubical/src",
        "port/collections/src",
        "port/seplogic/src",
    ]);
    // (A text of `mod` and `use` lines alone declares nothing, so it has no group to print. The driver cannot open such a text where a
    // line names a module that two of its globs bring.)
    all.retain(|path| {
        let text = std::fs::read_to_string(path).expect("readable");
        text.lines().any(|line| {
            let first = (line.split_whitespace()).find(|w| !matches!(*w, "pub" | "unfoldable"));
            first.is_some_and(|w| {
                (!matches!(w, "mod" | "use" | "from") || line.starts_with("mod _"))
                    && !w.starts_with("--")
            })
        })
    });
    let dir = std::env::temp_dir().join(format!("antt-prints-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let driven = all_read_back(&all, Some(&dir));
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(driven, all.len(), "every module of the ports can be driven");
}

/// For whoever works on the printer: the print of the text at the path in `ANTT_PRINT_OF`, given from antt's root, what is wrong with
/// it, and its places from the byte in `ANTT_PRINT_FROM` on. Under `ANTT_PRINT_TWIN`: of the same groups built with generated binders.
#[test]
#[ignore = "a tool: it shows the print of one text"]
fn show_a_print() {
    let Ok(path) = std::env::var("ANTT_PRINT_OF") else {
        return;
    };
    let from: u32 =
        std::env::var("ANTT_PRINT_FROM").map_or(u32::MAX, |n| n.parse().expect("a number"));
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path);
    antt_terms::with_large_stack(move |stack| {
        let src = std::fs::read_to_string(&path).expect("readable");
        let twin = std::env::var("ANTT_PRINT_TWIN").is_ok();
        let Some(first) = super::entry::printed(&path, &src, stack, None, twin) else {
            return println!("it cannot be driven");
        };
        println!("{}", first.print.text);
        println!("ERRORS {:#?}", first.errors);
        for p in first
            .print
            .places
            .iter()
            .filter(|p| p.at.start >= from)
            .take(40)
        {
            println!(
                "{:?} {:?} {:?}",
                p.at,
                &first.print.text[p.at.start as usize..p.at.end as usize],
                p.stands
            );
        }
        println!(
            "{:?}",
            held(&path, stack, None).map_err(|(what, said)| format!("{what}: {said:.600}"))
        );
    });
}

/// A test's host over a text, which may be empty. What it builds itself it places at [`AT`].
struct Host {
    entry: Entry<'static>,
    names: NameTable<'static, 'static>,
    b: Builder<'static>,
}

const BY: &str = "this test";
const AT: Span = Span { start: 0, end: 0 };

impl Host {
    fn over(text: &'static str) -> Host {
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let mut entry = Entry::open("Main", &[], &mut NoModules, opts).expect("opens");
        entry.prints();
        Host {
            b: entry.builder(),
            names: NameTable::unbranded(text),
            entry,
        }
    }

    /// `name : ty`, `name = body`; under a generated name if `generated`. Returns its id.
    fn define(
        &mut self,
        name: (&str, bool),
        parts: impl FnOnce(&mut Host, &mut Group<'static>) -> (Node, Node),
    ) -> GlobalId {
        self.define_under(&[], name, parts)
    }

    /// [`Host::define`] in these `mod _` blocks, outermost first.
    fn define_under(
        &mut self,
        blocks: &[&crate::build::Module<'static>],
        (name, generated): (&str, bool),
        parts: impl FnOnce(&mut Host, &mut Group<'static>) -> (Node, Node),
    ) -> GlobalId {
        let mut g = self.b.group(&[], blocks);
        let (ty, body) = parts(self, &mut g);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let built = match generated {
            true => g.function(self.names.generated(&nm(name), BY, AT).expect("a hint"), ty),
            false => g.function(self.names.given(&nm(name), BY, AT).expect("a name"), ty),
        };
        let out = self.entry.submit(&self.names, &built.expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let statuses: Vec<_> = out
            .reports
            .iter()
            .map(|d| (&d.name, d.status, &d.errors))
            .collect();
        assert!(
            out.reports.iter().all(|d| d.status == Status::Admitted),
            "{statuses:?}"
        );
        (out.minted.first().map(|(_, g)| *g)).unwrap_or_else(|| out.generated[0].1)
    }

    /// The print, which has been read back as a text and found to have as many declarations, all admitted.
    fn printed(mut self) -> Printed {
        let print = self.entry.printed();
        let fin = self.entry.finish(&self.names);
        let stack = antt_terms::StackBudget::UNLIMITED;
        let read = super::entry::printed(
            std::path::Path::new("Main.antt"),
            &print.text,
            stack,
            None,
            false,
        );
        let read = read.unwrap_or_else(|| panic!("it does not read back:\n{}", print.text));
        assert_eq!(
            read.statuses.len(),
            fin.report.decls.len(),
            "{}",
            print.text
        );
        let admitted = read.statuses.iter().all(|(_, s)| *s == Status::Admitted);
        assert!(
            admitted,
            "{:?}\n{:?}\n{}",
            read.statuses, read.errors, print.text
        );
        assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
        print
    }
}

fn arrow(g: &mut Group<'static>, dom: Node, cod: Node) -> Node {
    let dom = Bind::Domain {
        kind: BinderKind::Explicit,
        ty: dom,
        marker: AT,
    };
    g.pi(vec![dom], cod, AT)
}

/// Each arena of an entry has a number of its own, and none has 0, however many builders the entry hands out: what is recorded of a node is
/// found again by its arena's number and its own ([`crate::elab::About`]), and so is what one reading of a clause carries to the next.
#[test]
fn the_arenas_of_an_entry_are_numbered_apart() {
    let mut h = Host::over("");
    let mut seen = std::collections::BTreeSet::new();
    for _ in 0..300 {
        let mut b = h.entry.builder();
        for _ in 0..2 {
            let mut g = b.group(&[], &[]);
            let (ty, body) = (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let name = h.names.generated(&nm("x"), BY, AT).expect("a hint");
            let tree = g.function(name, ty).expect("closes").scoped().ast.tree();
            assert!(
                tree != 0 && seen.insert(tree),
                "{tree} is 0, or is given twice"
            );
        }
    }
}

/// What a host can build and no text can write as it stands is respelled, so that the print reads back: a use that a nearer binder
/// of its spelling hides, a generated binder whose hint is in view, and a declaration under a generated name.
#[test]
fn what_no_text_could_write_is_respelled() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let binary = |g: &mut Group<'static>| {
        let (a, b, c) = (g.global(t, AT), g.global(t, AT), g.global(t, AT));
        let cod = arrow(g, b, c);
        arrow(g, a, cod)
    };
    // two given binders of one spelling, and a use of the outer one under the inner
    h.define(("first", false), |h, g| {
        let outer = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let inner = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let body = g.local(outer, AT);
        let body = g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], body, AT);
        (binary(g), body)
    });
    // two generated binders of one hint
    h.define(("second", false), |h, g| {
        let outer = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let inner = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let body = g.local(inner, AT);
        let body = g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], body, AT);
        (binary(g), body)
    });
    // a declaration under a generated name whose hint the module has, and a use of it
    let helper = h.define(("first", true), |_, g| {
        (g.universe(Level::num(1), AT), g.global(t, AT))
    });
    h.define(("uses", false), |_, g| {
        (g.universe(Level::num(1), AT), g.global(helper, AT))
    });
    let print = h.printed();
    for line in [
        "first = λ x x'. x\n",
        "second = λ x x'. x'\n",
        "first' = T\n",
        "uses = first'\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
    // the use of the helper leads to where the print declares it
    let text = |p: &Place| &print.text[p.at.start as usize..p.at.end as usize];
    let helper: std::sync::Arc<str> = "Main.first.@generated".into();
    let uses: Vec<_> = (print.places.iter())
        .filter(|p| p.stands == Stands::Global(helper.clone()))
        .collect();
    let declares =
        (print.places.iter()).filter(|p| p.stands == Stands::Declared(Some(helper.clone())));
    assert_eq!(uses.iter().map(|p| text(p)).collect::<Vec<_>>(), ["first'"]);
    assert_eq!(declares.map(text).collect::<Vec<_>>(), ["first'"]);
}

/// An item of a block that a host means as other modules see it ([`Group::global_from_outside`]) is written by its module's whole path, with the block's
/// parameters for arguments. A file's text reads that path so, and the print of a built module is such a text.
#[test]
fn an_item_that_is_meant_from_outside_its_block_is_written_by_the_whole_path() {
    let mut h = Host::over("zero");
    // `T : Type 1`, `T = Type 0`
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    // `mod _ (B : Type 1) where`
    let mut header = h.b.module_group(&[]);
    let b = Var::given(&mut h.names, &nm("B"), BY, AT).expect("a name");
    let param = Bind::Named {
        name: b,
        kind: BinderKind::Explicit,
        ty: header.universe(Level::num(1), AT),
    };
    let block = header.module_header(vec![param], AT).expect("closes");
    // `keep : Type 1`, `keep = B`; and, at another parameter than the block's, `other : Type 1`, `other = Main.keep T`
    let keep = h.define_under(&[&block], ("keep", false), |_, g| {
        (g.universe(Level::num(1), AT), g.local(b, AT))
    });
    h.define_under(&[&block], ("other", false), |_, g| {
        let (f, a) = (g.global_from_outside(keep, AT), g.global(t, AT));
        let body = g.app(f, Argument::Explicit(a), AT);
        (g.universe(Level::num(1), AT), body)
    });
    // `data N : Type 0 where zero : N`; and a definition derived for it, at another parameter than the block's ([`Group::derived_from_outside`])
    let mut g = h.b.group(&[], &[&block]);
    let [n, zero] = ["N", "zero"].map(|name| h.names.given(&nm(name), BY, AT).expect("a name"));
    let own = g.sibling(n, AT);
    g.constructor_decl(&[zero], own);
    let ty = g.universe(Level::num(0), AT);
    let data = g.data(n, Vec::new(), ty).expect("closes");
    let [n, zero] = [0, 1].map({
        let minted = h.entry.submit(&h.names, &data).minted;
        move |k| minted[k].1
    });
    // `there : Main.N T`, `there = Main.zero`
    h.define_under(&[&block], ("there", false), |_, g| {
        let (f, a) = (g.global_from_outside(n, AT), g.global(t, AT));
        (
            g.app(f, Argument::Explicit(a), AT),
            g.constructor_ref(vec![zero], AT),
        )
    });
    // (the name that an author writes has the block's parameter, as in a text)
    h.define_under(&[&block], ("here", false), |h, g| {
        let scope = crate::session::entry::GuestScope {
            globals: vec![crate::scope::Import::lent(&nm("zero"), zero, None)],
            ..Default::default()
        };
        let value = (h.entry).term(&mut h.names, g, Span::new(0, 4), &scope);
        let parts = Let {
            pat: LetBind::Name(Var::given(&mut h.names, &nm("c"), BY, AT).expect("a name")),
            ty: None,
            value: value.expect("it reads"),
            body: g.global(t, AT),
        };
        (g.universe(Level::num(1), AT), g.let_(parts, AT))
    });
    h.define_under(&[&block], ("derived", false), |h, g| {
        let f = g.derived_from_outside(n, Derived::NoConfusion, AT);
        let f = g.app(f, Argument::Levels(vec![Level::num(0)]), AT);
        let a = g.global(t, AT);
        let parts = Let {
            pat: LetBind::Name(Var::given(&mut h.names, &nm("c"), BY, AT).expect("a name")),
            ty: None,
            value: g.app(f, Argument::Explicit(a), AT),
            body: g.global(t, AT),
        };
        (g.universe(Level::num(1), AT), g.let_(parts, AT))
    });
    // `data M : Type 0 where zero : M`, and its constructor alone
    let mut g = h.b.group(&[], &[&block]);
    let [m, its] = ["M", "zero"].map(|name| h.names.given(&nm(name), BY, AT).expect("a name"));
    let own = g.sibling(m, AT);
    g.constructor_decl(&[its], own);
    let ty = g.universe(Level::num(0), AT);
    let data = g.data(m, Vec::new(), ty).expect("closes");
    let minted = h.entry.submit(&h.names, &data).minted;
    h.define_under(&[&block], ("shares", false), |_, g| {
        (
            g.global(minted[0].1, AT),
            g.constructor_ref(vec![minted[1].1], AT),
        )
    });
    let text = h.entry.printed().text;
    assert!(text.contains("shares = Main.M.zero\n"), "{text}");
    assert!(text.contains("other = Main.keep T\n"), "{text}");
    assert!(text.contains("there = Main.zero\n"), "{text}");
    assert!(text.contains("here = let c = zero in T\n"), "{text}");
    assert!(
        text.contains("derived = let c = Main.N.NoConfusion {0} T in T\n"),
        "{text}"
    );
    let read = text.clone();
    let refused = antt_terms::with_large_stack(move |stack| {
        let mut none = MemoryModules(Map::default());
        let c = crate::session::check_with(&read, "Main", &mut none, CheckOptions::on(stack));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        (c.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .collect::<Vec<String>>()
    });
    assert!(refused.is_empty(), "{text}\n{refused:?}");
}

/// A section has no whole path. So where a host builds one of a constructor inside its block, the print says that it may not read back.
#[test]
fn a_built_section_of_a_blocks_constructor_has_a_line() {
    let mut h = Host::over("");
    let (mut header, kind) = (h.b.module_group(&[]), BinderKind::Explicit);
    let [a, x, y, z] =
        ["A", "x", "y", "z"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
    let ty = header.universe(Level::num(0), AT);
    let block = header.module_header(vec![Bind::Named { name: a, kind, ty }], AT);
    let block = block.expect("closes");
    let mut g = h.b.group(&[], &[&block]);
    let [d, c, op] = ["D", "c", "◌∷◌"].map(|n| h.names.given(&nm(n), BY, AT).expect("a name"));
    let (assoc, level) = (crate::cst::Assoc::Right, 5);
    g.fixity(op, crate::ast::Fixity { assoc, level });
    let end = g.sibling(d, AT);
    g.constructor_decl(&[c], end);
    let fields = [x, y].map(|name| Bind::Named {
        name,
        kind,
        ty: g.sibling(d, AT),
    });
    let end = g.sibling(d, AT);
    let ty = g.pi(fields.into(), end, AT);
    g.constructor_decl(&[op], ty);
    let ty = g.universe(Level::num(0), AT);
    let data = g.data(d, Vec::new(), ty).expect("closes");
    let minted = h.entry.submit(&h.names, &data).minted;
    let [d, c, op] = [0, 1, 2].map(|k| minted[k].1);
    h.define_under(&[&block], ("t", false), |_, g| {
        let (ty, cod) = (g.global(d, AT), g.global(d, AT));
        let ty = g.pi(vec![Bind::Named { name: z, kind, ty }], cod, AT);
        let first = g.constructor_ref(vec![c], AT);
        (
            ty,
            g.op_app(OpHead::Con(vec![op]), vec![AT], vec![Some(first), None], AT),
        )
    });
    let print = h.entry.printed();
    let said =
        "  -- `◌∷◌` was built apart from its `mod _` block, and stands here by its bare name";
    assert!(
        print.incomplete && print.text.contains(said),
        "{}",
        print.text
    );
}

/// In a tree that is printed while its types are recorded, each kind of binder that has a written type is recorded: a block's
/// parameter, a component of a product, a λ's binder and a `let`'s.
#[test]
fn binders_with_a_written_type_are_recorded_in_a_tree_that_is_printed() {
    use crate::elab::About;
    let mut h = Host::over("");
    h.entry.records();
    let given =
        |h: &mut Host, name: &str| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
    let named = |name, ty| Bind::Named {
        name,
        kind: BinderKind::Explicit,
        ty,
    };
    // `mod _ (B : Type 0) where`
    let mut header = h.b.module_group(&[]);
    let (b, ty) = (given(&mut h, "B"), header.universe(Level::num(0), AT));
    let block = header
        .module_header(vec![named(b, ty)], AT)
        .expect("closes");
    type Parts<'p> = &'p dyn Fn(&mut Host, &mut Group<'static>) -> (Node, Node);
    let submit = |h: &mut Host, name: &str, parts: Parts<'_>| {
        let mut g = h.b.group(&[], &[&block]);
        let (ty, body) = parts(h, &mut g);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = h.names.given(&nm(name), BY, AT).expect("a name");
        let out = h
            .entry
            .submit(&h.names, &g.function(name, ty).expect("closes"));
        let admitted = out.reports.iter().all(|d| d.status == Status::Admitted);
        assert!(out.refused.is_none() && admitted, "{:?}", out.refused);
    };
    // `pair : Type 2`, `pair = (s : Type 1) × B`
    submit(&mut h, "pair", &|h, g| {
        let (s, of_s, last) = (given(h, "s"), g.universe(Level::num(1), AT), g.local(b, AT));
        let last = Bind::Domain {
            kind: BinderKind::Explicit,
            ty: last,
            marker: AT,
        };
        let pair = g.times(vec![named(s, of_s), last], AT);
        (g.universe(Level::num(2), AT), pair)
    });
    // `same : Type 2 → Type 2`, `same = λ (x : Type 2). let y : Type 2 = x in y`
    submit(&mut h, "same", &|h, g| {
        let (dom, cod) = (g.universe(Level::num(2), AT), g.universe(Level::num(2), AT));
        let ty = arrow(g, dom, cod);
        let (x, y) = (given(h, "x"), given(h, "y"));
        let parts = Let {
            pat: LetBind::Name(y),
            ty: Some(g.universe(Level::num(2), AT)),
            value: g.local(x, AT),
            body: g.local(y, AT),
        };
        let body = g.let_(parts, AT);
        let of_x = g.universe(Level::num(2), AT);
        let binder = LamBind::Typed { name: x, ty: of_x };
        (ty, g.lam(vec![binder], body, AT))
    });
    let recorded = h.entry.recorded();
    let binders: std::collections::BTreeMap<_, _> = (recorded.iter())
        .filter_map(|i| match i.about {
            About::Name(tok) => Some((tok.0, i.ty.as_str())),
            _ => None,
        })
        .collect();
    let mut shown: Vec<&str> = binders.values().copied().collect();
    shown.sort_unstable();
    assert_eq!(
        shown,
        ["Type 0", "Type 1", "Type 2", "Type 2"],
        "{recorded:#?}"
    );
}

/// A host builds every node and name of a declaration at one place. Each recorded type still says which of them it is about, and a
/// binder that has a written type is recorded too, which an editor would show from the text.
#[test]
fn what_is_built_at_one_place_is_recorded_apart() {
    use crate::elab::{About, InfoKind};
    let mut h = Host::over("");
    h.entry.records();
    // `pick : (A : Type 0) → A → A → A`, `pick = λ A x y. y`
    h.define(("pick", false), |h, g| {
        let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
        let (dom, dom2, cod) = (g.local(a, AT), g.local(a, AT), g.local(a, AT));
        let cod = arrow(g, dom2, cod);
        let cod = arrow(g, dom, cod);
        let ty = g.universe(Level::num(0), AT);
        let named = Bind::Named {
            name: a,
            kind: BinderKind::Explicit,
            ty,
        };
        let ty = g.pi(vec![named], cod, AT);
        let [b, x, y] =
            ["A", "x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let body = g.local(y, AT);
        let binds = vec![LamBind::Name(b), LamBind::Name(x), LamBind::Name(y)];
        (ty, g.lam(binds, body, AT))
    });
    let recorded = h.entry.recorded();
    assert!(recorded.iter().all(|i| i.span == AT), "{recorded:#?}");
    records_say_what_they_are_about(&recorded).unwrap();
    // the three uses of `A` in the signature and the use of `y` in the body: four names, each at a node of its own
    let uses: std::collections::BTreeSet<_> = (recorded.iter())
        .filter(|i| i.kind == InfoKind::Name)
        .filter_map(|i| match i.about {
            About::Head(tree, node) => Some((tree, node.0, i.ty.as_str())),
            _ => None,
        })
        .collect();
    let types = |ty: &str| uses.iter().filter(|(_, _, t)| *t == ty).count();
    assert_eq!(
        (uses.len(), types("Type 0"), types("A")),
        (4, 3, 1),
        "{uses:?}"
    );
    // the Π's binder and the λ's three, each by its own token
    let binders: std::collections::BTreeMap<_, _> = (recorded.iter())
        .filter_map(|i| match i.about {
            About::Name(tok) => Some((tok.0, i.ty.as_str())),
            _ => None,
        })
        .collect();
    let mut shown: Vec<&str> = binders.values().copied().collect();
    shown.sort_unstable();
    assert_eq!(shown, ["A", "A", "Type 0", "Type 0"], "{recorded:#?}");
}

/// That a host wants no unfolding help is nothing that a text says, and costs the group no print.
#[test]
fn a_group_that_wants_no_help_is_printed() {
    let mut h = Host::over("");
    h.define(("t", false), |_, g| {
        g.no_unfolding_help();
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    assert!(h.printed().text.contains("t = Type 0"));
}

/// The same declaration's print has each name's types at its own place, and its color.
#[test]
fn what_is_built_at_one_place_has_its_types_in_the_print() {
    use antt_ide::TokenKind;
    let mut h = Host::over("");
    h.entry.records();
    h.define(("pick", false), |h, g| {
        let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
        let (dom, dom2, cod) = (g.local(a, AT), g.local(a, AT), g.local(a, AT));
        let cod = arrow(g, dom2, cod);
        let cod = arrow(g, dom, cod);
        let ty = g.universe(Level::num(0), AT);
        let named = Bind::Named {
            name: a,
            kind: BinderKind::Explicit,
            ty,
        };
        let ty = g.pi(vec![named], cod, AT);
        let [b, x, y] =
            ["A", "x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let body = g.local(y, AT);
        let binds = vec![LamBind::Name(b), LamBind::Name(x), LamBind::Name(y)];
        (ty, g.lam(binds, body, AT))
    });
    let print = h.entry.printed();
    let shown = |no: Option<u32>| no.map(|no| print.shown[no as usize].text.as_str());
    let said: Vec<_> = (print.places.iter().enumerate())
        .map(|(k, p)| {
            let types = print.types.iter().find(|t| t.place == PlaceId(k as u32));
            (
                &print.text[p.at.start as usize..p.at.end as usize],
                p.kind.expect("each is a name"),
                types.and_then(|t| shown(t.declared)),
                types.and_then(|t| shown(t.here)),
            )
        })
        .collect();
    let declared = Some("(Main) pick : (A : Type 0) → A → A → A");
    let (binder, variable) = (TokenKind::Binder, TokenKind::Variable);
    assert_eq!(
        said,
        [
            ("pick", TokenKind::Definition, declared, None),
            ("A", binder, None, Some("Type 0")),
            ("A", variable, Some("Type 0"), Some("Type 0")),
            ("A", variable, Some("Type 0"), Some("Type 0")),
            ("A", variable, Some("Type 0"), Some("Type 0")),
            ("pick", TokenKind::Definition, declared, None),
            ("A", binder, None, Some("Type 0")),
            ("x", binder, None, Some("A")),
            ("y", binder, None, Some("A")),
            ("y", variable, Some("A"), Some("A")),
        ],
        "{}",
        print.text
    );
}

/// A projection and a record term's label say which field they name, and a use of an item or of a field where that is declared, if a text declares it.
#[test]
fn a_label_says_which_field_it_names() {
    let src = "from Prim.Axiom use Lem\n\nrecord R : Type 0 where\n  it : Unit {0}\n\nrecord S : Type 0 where\n  it : R\n\nf : S → R\nf s = record { it = s.it.it }\n\n\
               L : Type 1\nL = Lem {0}\n\nE : Type 0\nE = Equiv R S\n\n\
               record P : Type 0 where\n  0 : R\n\ng : P → R\ng p = p.0\n\nh : R × R → R\nh q = q.1\n";
    antt_terms::with_large_stack(|stack| {
        let path = std::path::Path::new("Main.antt");
        let first = super::entry::printed(path, src, stack, None, false).expect("it is driven");
        let labels = (first.print.places.iter()).filter(|p| p.stands == Stands::Label);
        let said: Vec<_> = labels
            .map(|p| {
                (
                    p.field.as_deref(),
                    p.declared_at.as_ref().map(|it| it.at.start),
                )
            })
            .collect();
        let [of_r, of_s] = [src.find("it :"), src.rfind("it :")].map(|at| at.map(|at| at as u32));
        let (r, s) = ((Some("Main.R.it"), of_r), (Some("Main.S.it"), of_s));
        let p = (Some("Main.P.0"), src.find("0 : R").map(|at| at as u32));
        assert_eq!(said, [r, s, r, p, (None, None)], "{}", first.print.text);
        let module_of = |item: &str| {
            let used =
                (first.print.places.iter()).find(|p| p.stands == Stands::Global(item.into()));
            (used.expect(item).declared_at.as_ref()).map(|it| &*it.module)
        };
        assert_eq!(
            ["Prim.Unit", "Prim.Axiom.Lem", "Prim.Equiv"].map(module_of),
            [Some("Prim"), Some("Prim.Axiom"), None]
        );
    });
}

/// What a print says of each of its names: the bytes, what is declared, and the type there.
fn said(print: &Printed) -> Vec<(&str, Option<&Shown>, Option<&Shown>)> {
    let shown = |no: Option<u32>| no.map(|no| &print.shown[no as usize]);
    (print.places.iter().enumerate())
        .map(|(k, p)| {
            let types = print.types.iter().find(|t| t.place == PlaceId(k as u32));
            (
                &print.text[p.at.start as usize..p.at.end as usize],
                types.and_then(|t| shown(t.declared)),
                types.and_then(|t| shown(t.here)),
            )
        })
        .collect()
}

/// Two types that read alike may name other things: `A` the module's item, and `A` a variable. Each place has the names of its own.
#[test]
fn types_that_read_alike_keep_their_own_names() {
    let mut h = Host::over("");
    h.entry.records();
    let item = h.define(("A", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    // of-the-item : A → A, λ v. v
    h.define(("of-the-item", false), |h, g| {
        let (dom, cod) = (g.global(item, AT), g.global(item, AT));
        let v = Var::given(&mut h.names, &nm("v"), BY, AT).expect("a name");
        let body = g.local(v, AT);
        (arrow(g, dom, cod), g.lam(vec![LamBind::Name(v)], body, AT))
    });
    // of-a-variable : (A : Type 0) → A → A, λ A w. w
    h.define(("of-a-variable", false), |h, g| {
        let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
        let (dom, cod) = (g.local(a, AT), g.local(a, AT));
        let cod = arrow(g, dom, cod);
        let named = Bind::Named {
            name: a,
            kind: BinderKind::Explicit,
            ty: g.universe(Level::num(0), AT),
        };
        let ty = g.pi(vec![named], cod, AT);
        let [b, w] = ["A", "w"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let body = g.local(w, AT);
        (
            ty,
            g.lam(vec![LamBind::Name(b), LamBind::Name(w)], body, AT),
        )
    });
    let print = h.entry.printed();
    let said = said(&print);
    let names_at = |binder: &str| {
        let (_, _, here) = said
            .iter()
            .find(|(name, ..)| *name == binder)
            .expect("bound");
        let here = here.expect("a binder has its type");
        assert_eq!(here.text, "A");
        here.names
            .iter()
            .map(|(_, to)| to.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(names_at("v"), [Stands::Global("Main.A".into())]);
    assert_eq!(names_at("w"), []);
}

/// The type at a `let`'s own name does not name that `let`, though it holds its value.
#[test]
fn the_type_of_a_let_does_not_name_the_let() {
    let src = "data N : Type 0 where\n  z : N\n\nk : N → N\nk a = a\n\nabbrev Q : N → Type 0\nQ _ = N\n\n\
               data P (n : N) : Type 0 where\n  p : P n\n\nmk : {n : N} → P n\nmk = p\n\n\
               f : N → N\nf a = let x : Q (k a) = k a in let y : P x = mk in a\n";
    antt_terms::with_large_stack(|stack| {
        let path = std::path::Path::new("Main.antt");
        let first = super::entry::printed(path, src, stack, None, false).expect("it is driven");
        let said = said(&first.print);
        let at = |binder: &str| Some(said.iter().find(|it| it.0 == binder)?.2?.text.as_str());
        assert_eq!([at("x"), at("y")], [Some("Q (k a)"), Some("P x")]);
    });
}

/// A variable's type comes with its computed form, at the binder and at each use.
#[test]
fn the_types_at_names_come_computed() {
    let src = "data N : Type 0 where\n  z : N\n\nabbrev Q : N → Type 0\nQ _ = N\n\nf : Q z → N → N\nf a b = a\n";
    antt_terms::with_large_stack(|stack| {
        let path = std::path::Path::new("Main.antt");
        let print = super::entry::printed(path, src, stack, None, false).expect("it is driven");
        let print = print.print;
        let text = |no: Option<u32>| Some(print.shown[no? as usize].text.as_str());
        let last = print
            .types
            .iter()
            .rev()
            .take(3)
            .map(|t| [t.declared, t.declared_computed, t.here, t.here_computed].map(text));
        let (stated, computed) = (Some("Q z"), Some("N"));
        assert_eq!(
            Vec::from_iter(last),
            [
                [stated, computed, computed, None],
                [None, None, computed, None],
                [None, None, stated, computed],
            ]
        );
    });
}

/// A declaration that is refused may share its name with one that was admitted. A use of the name means the admitted one, and is shown so.
#[test]
fn a_refused_declaration_does_not_hide_the_admitted_one_of_its_name() {
    let mut h = Host::over("");
    h.entry.records();
    let a = h.define(("a", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    // a : Type 0, a = Type 0, which is ill-typed: the session takes the group, and the elaborator rejects it, which leaves a row
    let mut g = h.b.group(&[], &[]);
    let (ty, body) = (g.universe(Level::num(0), AT), g.universe(Level::num(0), AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let again = h.names.given(&nm("a"), BY, AT).expect("a name");
    let out = h
        .entry
        .submit(&h.names, &g.function(again, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let statuses: Vec<_> = out.reports.iter().map(|d| d.status).collect();
    assert_eq!(statuses, [Status::Rejected]);
    h.define(("b", false), |_, g| {
        (g.universe(Level::num(1), AT), g.global(a, AT))
    });
    let print = h.entry.printed();
    let said = said(&print);
    let (name, declared, _) = said.last().expect("the use");
    assert_eq!(
        (*name, declared.map(|s| s.text.as_str())),
        ("a", Some("(Main) a : Type 1")),
        "{}",
        print.text
    );
}

/// A tactic that the host does not lend is no name in the term. Its path leads to it, and so does a leaf; the other tactics stay; and the print reads back.
#[test]
fn a_tactic_that_is_not_lent_is_reached_by_its_path_or_a_leaf() {
    use crate::session::entry::{GuestBrings, GuestUse};
    const TEXT: &str =
        "(A : Type 0) (x : A) → Path A x x\nλ B x. search\nλ C x. Prim.search\nλ D x. cc\n";
    let line = |n: usize| {
        let line = TEXT.lines().nth(n).expect("a line");
        let from = TEXT.find(line).expect("its place");
        Span::new(from, from + line.len())
    };
    let scope = |leaf: bool| {
        let (path, rename) = (vec![nm("Prim"), nm("search")], None);
        let brings = GuestBrings::Item { rename };
        GuestScope {
            uses: Vec::from_iter(leaf.then(|| GuestUse::new(path, false, brings))),
            tactics_not_lent: vec![nm("search"), nm("grind")],
            ..GuestScope::default()
        }
    };
    let mut h = Host::over(TEXT);
    let mut g = h.b.group(&[], &[]);
    let bare = h.entry.term(&mut h.names, &mut g, line(1), &scope(false));
    let refused = bare.expect_err("not in scope").message.finding();
    assert!(refused.contains("`search` is not in scope"), "{refused}");
    for (name, n, leaf) in [("leaf", 1, true), ("path", 2, false), ("other", 3, false)] {
        h.define((name, false), |h, g| {
            let mut read = |n| h.entry.term(&mut h.names, g, line(n), &scope(leaf));
            (read(0).expect("a type"), read(n).expect(name))
        });
    }
    let print = h.printed().text;
    assert!(print.ends_with("other = λ D x. cc\n"), "{print}");
}

#[test]
fn a_tactic_that_is_refused_is_reached_by_no_name() {
    use crate::session::entry::{GuestBrings, GuestUse};
    for (text, said) in [
        ("search", "`search` is not in scope"),
        ("Prim.search", "may not be called"),
        ("other", "may not be called"),
        ("lent", "may not be called"),
        ("first_of (cc, other)", "may not be called"),
        ("let search = Type 0 in search", ""),
        ("cc", ""),
    ] {
        let mut h = Host::over(text);
        let search = h.entry.prelude().named("search")[0].global;
        let (path, rename) = (vec![nm("Prim"), nm("search")], Some(nm("other")));
        let scope = GuestScope {
            uses: vec![GuestUse::new(path, false, GuestBrings::Item { rename })],
            globals: vec![crate::scope::Import::lent(&nm("lent"), search, None)],
            tactics_refused: vec![nm("search")],
            ..GuestScope::default()
        };
        let mut g = h.b.group(&[], &[]);
        let read = (h.entry).term(&mut h.names, &mut g, Span::new(0, text.len()), &scope);
        let refused = read.err().map_or(String::new(), |it| it.message.finding());
        assert!(refused.contains(said), "{text}: {refused}");
        assert_eq!(refused.is_empty(), said.is_empty(), "{text}: {refused}");
    }
}

/// A term that antt read from the host's text is written from its tree, as all else is, and its author's words stand above the group, to the letter, as comment lines. The
/// names in it have their places, each with the bytes of the host's text that it was read from.
#[test]
fn an_authors_term_is_written_from_its_tree_under_its_authors_words() {
    const TEXT: &str = "-- the author's file\nλ  a.   keep a  -- so\n";
    let at = |word: &str| {
        let from = TEXT.find(word).expect("the text has it");
        Span::new(from, from + word.len())
    };
    let stretch = at("λ  a.   keep a");
    let mut h = Host::over(TEXT);
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let endo = |g: &mut Group<'static>| {
        let (a, b) = (g.global(t, AT), g.global(t, AT));
        arrow(g, a, b)
    };
    let keep = h.define(("keep", false), |h, g| {
        let x = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let body = g.local(x, AT);
        (endo(g), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    h.define(("f", false), |h, g| {
        let scope = GuestScope {
            globals: vec![crate::scope::Import::lent(&nm("keep"), keep, None)],
            ..GuestScope::default()
        };
        let read = h.entry.term(&mut h.names, g, stretch, &scope);
        (endo(g), read.unwrap_or_else(|e| panic!("{e:?}")))
    });
    let print = h.printed();
    let group =
        "-- in `f` its author wrote:\n--   λ  a.   keep a\nabbrev pub f : T → T\nf = λ a. keep a\n";
    assert!(
        print.text.ends_with(group) && !print.incomplete,
        "{}",
        print.text
    );
    let text = |p: &Place| &print.text[p.at.start as usize..p.at.end as usize];
    assert!(print.places.iter().all(|p| p.stands != Stands::Written));
    // the names in it, each with the bytes of the host's text that it was read from
    let first = print.places.len() - 3;
    let within: Vec<_> = (print.places[first..].iter())
        .map(|p| (text(p), p.from.text(TEXT), p.stands.clone()))
        .collect();
    let bound = PlaceId(first as u32);
    assert_eq!(
        within,
        [
            ("a", "a", Stands::Bound),
            ("keep", "keep", Stands::Global("Main.keep".into())),
            ("a", "a", Stands::Local(bound)),
        ]
    );
}

/// An operator's application is written in operator form where a text could write it so: where the bare name and a fixity are in
/// force. Elsewhere it is written prefix; a section cannot be, and costs its group its print.
#[test]
fn an_operator_with_no_fixity_in_force_is_written_prefix() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let arrows = |g: &mut Group<'static>, n: usize| {
        let mut ty = g.global(t, AT);
        for _ in 0..n {
            let dom = g.global(t, AT);
            ty = arrow(g, dom, ty);
        }
        ty
    };
    let first = |h: &mut Host, g: &mut Group<'static>| {
        let x = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let y = Var::generated(&mut h.names, &nm("y"), BY, AT).expect("a hint");
        let body = g.local(x, AT);
        g.lam(vec![LamBind::Name(x), LamBind::Name(y)], body, AT)
    };
    let bare = h.define(("◌⊕◌", false), |h, g| (arrows(g, 2), first(h, g)));
    // (the same with a fixity, which its own group declares)
    let mut g = h.b.group(&[], &[]);
    let (ty, body) = (arrows(&mut g, 2), first(&mut h, &mut g));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("◌⊗◌"), BY, AT).expect("a name");
    g.fixity(
        name,
        Fixity {
            assoc: Assoc::Left,
            level: 6,
        },
    );
    let out = h
        .entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    let fixed = out.minted[0].1;
    for (name, op) in [("plain", bare), ("fixed", fixed)] {
        h.define((name, false), |h, g| {
            let a = Var::given(&mut h.names, &nm("a"), BY, AT).expect("a name");
            let (l, m, r) = (g.local(a, AT), g.local(a, AT), g.local(a, AT));
            let inner = g.op_app(OpHead::Global(op), vec![AT], vec![Some(l), Some(m)], AT);
            let whole = g.op_app(OpHead::Global(op), vec![AT], vec![Some(inner), Some(r)], AT);
            (arrows(g, 1), g.lam(vec![LamBind::Name(a)], whole, AT))
        });
        h.define((&format!("{name}-section"), false), |h, g| {
            let a = Var::given(&mut h.names, &nm("a"), BY, AT).expect("a name");
            let r = g.local(a, AT);
            let section = g.op_app(OpHead::Global(op), vec![AT], vec![None, Some(r)], AT);
            (arrows(g, 2), g.lam(vec![LamBind::Name(a)], section, AT))
        });
        h.define((&format!("{name}-open-at-the-end"), false), |h, g| {
            let a = Var::given(&mut h.names, &nm("a"), BY, AT).expect("a name");
            let l = g.local(a, AT);
            let section = g.op_app(OpHead::Global(op), vec![AT], vec![Some(l), None], AT);
            (arrows(g, 2), g.lam(vec![LamBind::Name(a)], section, AT))
        });
    }
    let print = h.entry.printed();
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
    for line in [
        "plain = λ a. ◌⊕◌ (◌⊕◌ a a) a\n",
        "-- `plain-section` is left out of this print (no verdict changes): it holds an operator with a place left open, a section, which this print cannot write here",
        "-- `plain-open-at-the-end` is left out of this print (no verdict changes): it holds an operator with a place left open, a section, which this print cannot write here",
        "infixl 6 ◌⊗◌\nabbrev pub ◌⊗◌ : T → T → T\n",
        "fixed = λ a. a ⊗ a ⊗ a\n",
        "fixed-section = λ a. ◌⊗ a\n",
        "fixed-open-at-the-end = λ a. a ⊗◌\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
}

/// Where an implicit binder hides another of its name, the surface language has no way yet to say what was built: the group is left out, and a line says why.
#[test]
fn a_label_that_a_label_hides_costs_the_group_its_print() {
    let mut h = Host::over("");
    let mut g = h.b.group(&[], &[]);
    let outer = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
    let inner = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
    let implicit = |g: &mut Group<'static>, name| Bind::Named {
        name,
        kind: BinderKind::Implicit,
        ty: g.universe(Level::num(0), AT),
    };
    let (dom, cod) = (g.local(outer, AT), g.local(outer, AT));
    let cod = arrow(&mut g, dom, cod);
    let binders = vec![implicit(&mut g, outer), implicit(&mut g, inner)];
    let ty = g.pi(binders, cod, AT);
    let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
    let body = g.local(x, AT);
    let body = g.lam(vec![LamBind::Name(x)], body, AT);
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    h.entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    let print = h.entry.printed();
    assert!(
        print.text.ends_with(&hidden("A")) && print.incomplete,
        "{}",
        print.text
    );
}

/// A host bounds a level parameter, and the print says so. A bound that names no earlier parameter is refused.
#[test]
fn a_host_bounds_a_level_parameter() {
    for (named, admitted) in [(0, true), (1, false)] {
        let mut h = Host::over("");
        let levels = ["a", "b"].map(|it| h.names.given(&nm(it), BY, AT).expect("a name"));
        let mut g = h.b.group(&levels, &[]);
        let least = g.level_plus(Level::param(named), 1, AT);
        g.level_at_least(1, least, AT);
        let (ty, body) = (
            g.universe(Level::param(1), AT),
            g.universe(Level::param(0), AT),
        );
        let (dom, x) = (
            g.universe(Level::param(1), AT),
            Var::given(&mut h.names, &nm("x"), BY, AT),
        );
        let x = x.expect("a name");
        let ty = arrow(&mut g, dom, ty);
        let own = g.local(x, AT);
        let both = [own, body].map(|ty| Bind::Domain {
            kind: BinderKind::Explicit,
            ty,
            marker: AT,
        });
        let body = g.times(both.into(), AT);
        let body = g.lam(vec![LamBind::Name(x)], body, AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = h.names.given(&nm("f"), BY, AT).expect("a name");
        let out = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
        assert_eq!(out.refused.is_none(), admitted);
        let print = h.entry.printed();
        assert_eq!(
            print.text.contains("f {a (b ≥ a + 1)} : Type b → Type b"),
            admitted
        );
        assert!(print.read_otherwise.is_empty(), "{}", print.text);
    }
}

/// A field's label is a pun: where it hides what a later field means, or what cannot give way hides it, the print parts its binder from it. Each record reads back as the item that was built.
#[test]
fn a_fields_binder_gives_way_behind_its_label() {
    type Fields = fn(&mut Group<'static>, &mut dyn FnMut(&str) -> Var<'static>, Var<'static>);
    fn types(g: &mut Group<'static>) -> Node {
        g.universe(Level::num(0), AT)
    }
    fn implicit(g: &mut Group<'static>, name: Var<'static>) -> Bind<'static> {
        let (kind, ty) = (BinderKind::Implicit, types(g));
        Bind::Named { name, kind, ty }
    }
    let shapes: [(Fields, &str); 4] = [
        // a label hides a field, and a label further out
        (
            |g, var, _| {
                let [w, met, w1, d, w2, e, f] = ["W", "met", "W", "D", "W", "E", "F"].map(var);
                let ty = types(g);
                g.field_decl(w, ty, None);
                let inner = vec![(w2, types(g)), (e, g.local(w1, AT)), (f, g.local(w, AT))];
                let fields = vec![(w1, types(g)), (d, g.record_type(inner, AT))];
                let ty = g.record_type(fields, AT);
                g.field_decl(met, ty, None);
            },
            "pub met : record { W as W' : Type 0; D : record { W as W'' : Type 0; E : W'; F : W }",
        ),
        // an implicit binder hides a field
        (
            |g, var, _| {
                let [u, ens, inner] = ["u", "ens", "u"].map(var);
                let ty = types(g);
                g.field_decl(u, ty, None);
                let (dom, cod) = (g.local(inner, AT), g.local(u, AT));
                let (binder, cod) = (implicit(g, inner), arrow(g, dom, cod));
                let ty = g.pi(vec![binder], cod, AT);
                g.field_decl(ens, ty, None);
            },
            "pub u as u' : Type 0 pub ens : {u : Type 0} → u → u'",
        ),
        // a label hides a field that takes an implicit argument
        (
            |g, var, _| {
                let [f, a, met, inner, e, x] = ["f", "A", "met", "f", "e", "x"].map(var);
                let (dom, cod) = (g.local(a, AT), types(g));
                let (binder, cod) = (implicit(g, a), arrow(g, dom, cod));
                let ty = g.pi(vec![binder], cod, AT);
                g.field_decl(f, ty, None);
                let (head, arg, ty) = (g.local(f, AT), g.local(x, AT), g.local(inner, AT));
                let (kind, cod) = (
                    BinderKind::Explicit,
                    g.app(head, Argument::Explicit(arg), AT),
                );
                let over = g.pi(vec![Bind::Named { name: x, kind, ty }], cod, AT);
                let fields = vec![(inner, types(g)), (e, over)];
                let ty = g.record_type(fields, AT);
                g.field_decl(met, ty, None);
            },
            "pub met : record { f as f' : Type 0; e : (x : f') → f x }",
        ),
        // a label hides a parameter
        (
            |g, var, p| {
                let [met, inner, e] = ["met", "P", "e"].map(var);
                let fields = vec![(inner, types(g)), (e, g.local(p, AT))];
                let ty = g.record_type(fields, AT);
                g.field_decl(met, ty, None);
            },
            "pub met : record { P as P' : Type 0; e : P }",
        ),
    ];
    // (the parameter `P` is the record's own, or a block's)
    for ((fields, wanted), own) in shapes.iter().flat_map(|it| [(it, true), (it, false)]) {
        let mut c = Citing::of(&[("lib.Low", LOW)]);
        let two = c.item("lib.Low", "two");
        let p = Var::given(&mut c.h.names, &nm("P"), BY, AT).expect("a name");
        let block = (!own).then(|| c.block(p, two));
        let mut g = c.h.b.group(&[], &Vec::from_iter(&block));
        let names = &mut c.h.names;
        let mut var = |name: &str| Var::given(names, &nm(name), BY, AT).expect("a name");
        fields(&mut g, &mut var, p);
        let params = Vec::from_iter(own.then(|| Bind::Named {
            name: p,
            kind: BinderKind::Explicit,
            ty: g.global(two, AT),
        }));
        let ty = g.universe(Level::num(1), AT);
        let name = c.h.names.given(&nm("Over"), BY, AT).expect("a name");
        let record = g.record(name, params, ty).expect("closes");
        let out = c.h.entry.submit(&c.h.names, &record);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let text = c.printed();
        let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(flat.contains(wanted), "{text}");
    }
}

/// Parted from its label, a binder would bring the field that the label hides into the reach of a tactic's call: such a group is left out.
#[test]
fn a_fields_binder_does_not_give_way_over_a_tactics_call() {
    let mut c = Citing::of(&[]);
    let (n, _) = c.data_with_nil("N");
    let search = c.h.entry.prelude().named("search")[0].global;
    // record R where P : N → Type 0; o : N; m : record { o : N ; a : P <the outer o> ; b : P search }
    let mut g = c.h.b.group(&[], &[]);
    let var = |name| Var::given(&mut c.h.names, &nm(name), BY, AT).expect("a name");
    let [p, o, m, inner, a, b] = ["P", "o", "m", "o", "a", "b"].map(var);
    let (dom, cod) = (g.global(n, AT), g.universe(Level::num(0), AT));
    let ty = arrow(&mut g, dom, cod);
    g.field_decl(p, ty, None);
    let ty = g.global(n, AT);
    g.field_decl(o, ty, None);
    let args = [g.local(o, AT), g.tactic(search, 1, AT, Vec::new(), AT)];
    let [at_it, found] = args.map(|arg| {
        let head = g.local(p, AT);
        g.app(head, Argument::Explicit(arg), AT)
    });
    let fields = vec![(inner, g.global(n, AT)), (a, at_it), (b, found)];
    let ty = g.record_type(fields, AT);
    g.field_decl(m, ty, None);
    let ty = g.universe(Level::num(1), AT);
    let name = c.h.names.given(&nm("R"), BY, AT).expect("a name");
    let record = g.record(name, Vec::new(), ty).expect("closes");
    c.h.entry.submit(&c.h.names, &record);
    let print = c.h.entry.printed();
    assert!(print.text.contains("`R` is left out"), "{}", print.text);
}

/// A later field's mention of a numbered field is printed in marks, in a declared record and in a record type with no name, and a label of the same number gives way to it.
#[test]
fn a_numbered_field_that_a_later_one_mentions_reads_back() {
    let mut h = Host::over("");
    let mut g = h.b.group(&[], &[]);
    let [first, inner, second] = [0, 0, 1].map(|k| {
        let label = h.names.numbered(k, BY, AT).expect("a label");
        Var::of(&h.names, label)
    });
    let mut var = |name| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
    let [ok, nest, far] = ["ok", "nest", "far"].map(&mut var);
    let ty = g.universe(Level::num(0), AT);
    g.field_decl(first, ty, None);
    let ty = g.local(first, AT);
    g.field_decl(ok, ty, None);
    let fields = vec![
        (inner, g.universe(Level::num(0), AT)),
        (second, g.local(inner, AT)),
        (far, g.local(first, AT)),
    ];
    let ty = g.record_type(fields, AT);
    g.field_decl(nest, ty, None);
    let ty = g.universe(Level::num(1), AT);
    let name = h.names.given(&nm("Percent"), BY, AT).expect("a name");
    let out = (h.entry).submit(&h.names, &g.record(name, Vec::new(), ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = h.printed();
    let flat = print.text.split_whitespace().collect::<Vec<_>>().join(" ");
    let fields =
        "pub 0 : Type 0 pub ok : «0» pub nest : record { 0 as 0' : Type 0; 1 : 0'; far : «0» }";
    assert!(flat.contains(fields) && !print.incomplete, "{}", print.text);
}

/// A binder that was built apart from its label is printed so, and gives way to a label.
#[test]
fn a_binder_apart_from_its_label_reads_back() {
    let mut h = Host::over("");
    let mut g = h.b.group(&[], &[]);
    let last = Var::given(&mut h.names, &nm("last"), BY, AT).expect("a name");
    let made = Var::generated(&mut h.names, &nm("last"), BY, AT).expect("a hint");
    let other = h.names.given(&nm("other"), BY, AT).expect("a name");
    let ty = g.universe(Level::num(0), AT);
    g.field_decl_as(other, made, ty, None);
    let ty = g.local(made, AT);
    g.field_decl(last, ty, None);
    let ty = g.universe(Level::num(1), AT);
    let name = h.names.given(&nm("R"), BY, AT).expect("a name");
    let out = (h.entry).submit(&h.names, &g.record(name, Vec::new(), ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = h.printed();
    let flat = print.text.split_whitespace().collect::<Vec<_>>().join(" ");
    let fields = "pub other as last' : Type 0 pub last : last'";
    assert!(flat.contains(fields) && !print.incomplete, "{}", print.text);
}

/// A record type with no field is printed bare where a type is read. Elsewhere nothing tells it from its own value, and a typed `let` names it.
#[test]
fn a_built_record_type_with_no_field_is_printed_in_a_function_type() {
    let mut h = Host::over("");
    h.define(("T", false), |_, g| {
        let (dom, cod) = (g.record_type(Vec::new(), AT), g.record_type(Vec::new(), AT));
        (g.universe(Level::num(0), AT), arrow(g, dom, cod))
    });
    let print = h.printed();
    assert!(
        print.text.contains("T = record {} → record {}"),
        "{}",
        print.text
    );
    let mut h = Host::over("");
    h.define(("U", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let (pat, ty) = (LetBind::Name(x), None);
        let (value, body) = (g.record_type(Vec::new(), AT), g.local(x, AT));
        let bound = Let {
            pat,
            ty,
            value,
            body,
        };
        (g.universe(Level::num(0), AT), g.let_(bound, AT))
    });
    h.define(("u", false), |_, g| {
        (g.record_type(Vec::new(), AT), g.record_lit(Vec::new(), AT))
    });
    let print = h.printed();
    for line in [
        "U = let x = (let T : Type 0 = record {} in T) in x\n",
        "u : record {}\nu = record {}\n",
    ] {
        assert!(print.text.contains(line), "{}", print.text);
    }
}

/// A `let` of a variable that a host built over a record type is written, and its name hides nothing from a tactic's call.
#[test]
fn a_built_let_over_a_record_type_reads_back_as_it_was_built() {
    for by_search in [false, true] {
        let mut c = Citing::of(&[]);
        let ((n, _), (m, _)) = (c.data_with_nil("N"), c.data_with_nil("M"));
        let search = c.h.entry.prelude().named("search")[0].global;
        // λ P z o q. (let x = q in record { a : P search }) × let x = z in P x, where `x` is generated under the hint `o`
        c.h.define(("pick", false), |h, g| {
            let mut var = |name| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
            let [p, z, o, q, a] = ["P", "z", "o", "q", "a"].map(&mut var);
            let x = Var::generated(&mut h.names, &nm("o"), BY, AT).expect("a hint");
            let named = |g: &mut Group<'static>, y, arg: Node, in_a_record| {
                let (head, value) = (g.local(p, AT), g.local(y, AT));
                let mut body = g.app(head, Argument::Explicit(arg), AT);
                if in_a_record {
                    body = g.record_type(vec![(a, body)], AT);
                }
                let (pat, ty) = (LetBind::Name(x), None);
                Bind::Domain {
                    kind: BinderKind::Explicit,
                    ty: g.let_(
                        Let {
                            pat,
                            ty,
                            value,
                            body,
                        },
                        AT,
                    ),
                    marker: AT,
                }
            };
            let arg = match by_search {
                true => g.tactic(search, 1, AT, Vec::new(), AT),
                false => g.local(o, AT),
            };
            let first = named(g, q, arg, true);
            let arg = g.local(x, AT);
            let second = named(g, z, arg, false);
            let body = g.times(vec![first, second], AT);
            let body = g.lam([p, z, o, q].map(LamBind::Name).into(), body, AT);
            let mut ty = g.universe(Level::num(0), AT);
            for of in [m, n, n] {
                let dom = g.global(of, AT);
                ty = arrow(g, dom, ty);
            }
            let (dom, cod) = (g.global(n, AT), g.universe(Level::num(0), AT));
            let dom = arrow(g, dom, cod);
            (arrow(g, dom, ty), body)
        });
        c.printed();
    }
}

/// What the print says of `f` where `name` in it is hidden by one that cannot be respelled.
fn hidden(name: &str) -> String {
    format!(
        "-- `f` is left out of this print (no verdict changes): `{name}` is hidden in it by a nearer `{name}` that cannot be respelled, and the surface language has no way yet to say which is meant\n"
    )
}

/// `T : Type 1`, and an `f` in which a label hides it. `f : {T : Type 0} → T → T`, `f {T} x = T`, where the last `T` of the signature is the item; or `f : {T : Type 0} → T → Type 1`, where the clause's is.
fn an_item_that_a_label_hides(in_the_signature: bool) -> Host {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let mut g = h.b.group(&[], &[]);
    let implicit = Var::given(&mut h.names, &nm("T"), BY, AT).expect("a name");
    let hides = Bind::Named {
        name: implicit,
        kind: BinderKind::Implicit,
        ty: g.universe(Level::num(0), AT),
    };
    let label = h.names.given(&nm("T"), BY, AT).expect("a name");
    let bound = Var::of(&h.names, label);
    let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
    let (cod, body) = match in_the_signature {
        true => (g.global(t, AT), g.local(bound, AT)),
        false => (g.universe(Level::num(1), AT), g.global(t, AT)),
    };
    let dom = g.local(implicit, AT);
    let cod = arrow(&mut g, dom, cod);
    let ty = g.pi(vec![hides], cod, AT);
    let lhs = Lhs::Patterns {
        pats: vec![
            ArgPat::named(label, Pat::var(bound)),
            ArgPat::explicit(Pat::var(x)),
        ],
        head_parts: vec![AT],
    };
    g.clause(lhs, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    h.entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    h
}

/// So does an item that a label hides and that has no other way to be written: here the module's own `T`, in the signature, under the implicit binder `{T : Type 0}`. The rest of the module is
/// printed, and parses.
#[test]
fn an_item_that_a_label_hides_costs_the_group_its_print() {
    let print = an_item_that_a_label_hides(true).entry.printed();
    let rest = "abbrev pub T : Type 1\nT = Type 0\n\n";
    assert_eq!(print.text, format!("{rest}{}", hidden("T")));
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// Where the label that hides the item is a clause's pun, the pun is written out, and its variable alone is respelled.
#[test]
fn a_pun_that_hides_an_item_is_written_out() {
    let print = an_item_that_a_label_hides(false).printed();
    let f = "abbrev pub f : {T : Type 0} → T → Type 1\nf {T = T'} x = T\n";
    assert!(print.text.ends_with(f), "{}", print.text);
}

/// Shapes that the builder takes and no text of antt's gives are written as a text that means the same.
#[test]
fn shapes_that_no_text_gives_read_back() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let named = |h: &mut Host, g: &mut Group<'static>, name: &str| Bind::Named {
        name: Var::given(&mut h.names, &nm(name), BY, AT).expect("a name"),
        kind: BinderKind::Explicit,
        ty: g.global(t, AT),
    };
    // a product whose last component shares its type, and so its binder's brackets, with the one before it
    h.define(("product", false), |h, g| {
        let again = Bind::Again {
            name: Var::given(&mut h.names, &nm("b"), BY, AT).expect("a name"),
        };
        let components = vec![named(h, g, "a"), again];
        (g.universe(Level::num(1), AT), g.times(components, AT))
    });
    // a product whose first component has a generated name, which the second one's type mentions
    h.define(("dependent", false), |h, g| {
        let x = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let first = Bind::Named {
            name: x,
            kind: BinderKind::Explicit,
            ty: g.universe(Level::num(0), AT),
        };
        let second = Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.local(x, AT),
            marker: AT,
        };
        let product = g.times(vec![first, second], AT);
        (g.universe(Level::num(1), AT), product)
    });
    // one Π over a named binder and an unnamed domain
    h.define(("mixed", false), |h, g| {
        let domain = Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.global(t, AT),
            marker: AT,
        };
        let (binders, cod) = (vec![named(h, g, "x"), domain], g.global(t, AT));
        (g.universe(Level::num(1), AT), g.pi(binders, cod, AT))
    });
    // a private block whose members say nothing of themselves
    let members = [("Even", "even"), ("Odd", "odd")].map(|(sort, con)| {
        let mut g = h.b.group(&[], &[]);
        let [sort, con] = [sort, con].map(|name| h.names.given(&nm(name), BY, AT).expect("a name"));
        let own = g.sibling(sort, AT);
        g.constructor_decl(&[con], own);
        let ty = g.universe(Level::num(0), AT);
        g.data(sort, Vec::new(), ty).expect("closes")
    });
    let block = crate::build::mutual(&[], members.into(), true).expect("closes");
    assert!(h.entry.submit(&h.names, &block).refused.is_none());
    // a binder whose hint is a level parameter's name
    let level = h.names.given(&nm("ℓ"), BY, AT).expect("a name");
    let mut g = h.b.group(&[level], &[]);
    let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
    let (dom, cod) = (g.local(a, AT), g.local(a, AT));
    let cod = arrow(&mut g, dom, cod);
    let of_a = Bind::Named {
        name: a,
        kind: BinderKind::Explicit,
        ty: g.universe(Level::param(0), AT),
    };
    let ty = g.pi(vec![of_a], cod, AT);
    let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
    let x = Var::generated(&mut h.names, &nm("ℓ"), BY, AT).expect("a hint");
    let body = g.local(x, AT);
    let body = g.lam(vec![LamBind::Name(a), LamBind::Name(x)], body, AT);
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("id"), BY, AT).expect("a name");
    assert!(
        h.entry
            .submit(&h.names, &g.function(name, ty).expect("closes"))
            .refused
            .is_none()
    );
    let print = h.printed();
    for line in [
        "product = (a : T) × T\n",
        "dependent = (x : Type 0) × x\n",
        "mixed = (x : T) → T → T\n",
        "mutual\n  data Even : Type 0 where\n    even : Even\n\n  data Odd : Type 0 where\n",
        "id = λ A ℓ'. ℓ'\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
}

/// What the functions of a `mutual` block share is admitted under the first one's name, wherever a host put their names: at one place, or the second before the first. So the
/// print reads back to the same kernel items. (Formerly the name went by place.)
#[test]
fn a_mutual_block_reads_back_to_the_same_items_wherever_its_names_stand() {
    let at = |at: usize| Span::at(at);
    for places in [[AT, AT], [at(0), at(1)], [at(1), at(0)]] {
        let mut h = Host::over("ab");
        let given =
            |h: &mut Host, name: &str, at| h.names.given(&nm(name), BY, at).expect("a name");
        // mutual data Even where zero : Even; even : Odd → Even; data Odd where odd : Even → Odd
        let [e, o, zero, even, odd] =
            ["Even", "Odd", "zero", "even", "odd"].map(|name| given(&mut h, name, AT));
        let sorts = [(e, o, even), (o, e, odd)].map(|(sort, other, con)| {
            let mut g = h.b.group(&[], &[]);
            if sort == e {
                let own = g.sibling(sort, AT);
                g.constructor_decl(&[zero], own);
            }
            let (dom, cod) = (g.sibling(other, AT), g.sibling(sort, AT));
            let ty = arrow(&mut g, dom, cod);
            g.constructor_decl(&[con], ty);
            let ty = g.universe(Level::num(0), AT);
            g.data(sort, Vec::new(), ty).expect("closes")
        });
        let block = crate::build::mutual(&[], sorts.into(), false).expect("closes");
        let out = h.entry.submit(&h.names, &block);
        let id = |name| {
            out.minted
                .iter()
                .find(|(n, _)| *n == name)
                .expect("declared")
                .1
        };
        let [e, o, zero, even, odd] = [e, o, zero, even, odd].map(id);
        // mutual f : Even → Even; f zero = zero; f (even x) = g x; g : Odd → Even; g (odd x) = f x
        let (f, g_) = (given(&mut h, "f", places[0]), given(&mut h, "g", places[1]));
        let members = [(f, e, even, g_), (g_, o, odd, f)].map(|(name, dom, con, calls)| {
            let mut g = h.b.group(&[], &[]);
            let (dom, cod) = (g.global(dom, AT), g.global(e, AT));
            let ty = arrow(&mut g, dom, cod);
            let lhs = |pat| Lhs::Patterns {
                pats: vec![ArgPat::explicit(pat)],
                head_parts: vec![AT],
            };
            if name == f {
                let pat = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), AT);
                let body = g.constructor_ref(vec![zero], AT);
                g.clause(lhs(pat), body, Vec::new(), AT);
            }
            let x = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
            let inner = vec![ArgPat::explicit(Pat::var(x))];
            let pat = g.pat_con(PatHead::Con(vec![con]), inner, AT);
            let (head, arg) = (g.sibling(calls, AT), g.local(x, AT));
            let body = g.app(head, Argument::Explicit(arg), AT);
            g.clause(lhs(pat), body, Vec::new(), AT);
            g.function(name, ty).expect("closes")
        });
        let block = crate::build::mutual(&[], members.into(), false).expect("closes");
        let out = h.entry.submit(&h.names, &block);
        assert!(
            out.refused.is_none() && out.reports.iter().all(|d| d.status == Status::Admitted),
            "{:?}",
            out.reports
        );
        let print = h.entry.printed();
        let built = super::entry::kernel_items(&h.entry.finish(&h.names));
        assert!(
            built.iter().any(|(name, ..)| name == "Main.f.@0"),
            "{places:?}: {built:?}"
        );
        let path = std::path::Path::new("/no/such/folder/Main.antt");
        let stack = antt_terms::StackBudget::UNLIMITED;
        let read = super::entry::at_tickets(path, &print.text, stack, None, &[]).expect("driven");
        assert_eq!(built, read.kernel, "{places:?}\n{}", print.text);
    }
}

/// Each of the three coercions is written by its own word.
#[test]
fn a_coercion_is_written_by_its_own_word() {
    let text = "\
data Box (A : Type 0) : A → Type 0 where
  box : (a : A) → Box A a

along : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)
along A B P a x = coe 0 1 (i. Box (P i) (coe 0 i (j. P j) a)) x

formal : (A : Type 0) (a b : A) (p : Prim.Path A a b) → Box A a → Box A b
formal A a b p x = fcoe 0 1 (i. Box A (p i)) x

total : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)
total A B P a x = tcoe 0 1 (i. Box (P i)) x
";
    let stack = antt_terms::StackBudget::UNLIMITED;
    let path = std::path::Path::new("Main.antt");
    let first = super::entry::printed(path, text, stack, None, false).expect("it is driven");
    assert!(
        first.statuses.iter().all(|(_, s)| *s == Status::Admitted),
        "{:?}",
        first.errors
    );
    for line in [
        "along A B P a x = coe 0 1 (i. Box (P i) (coe 0 i (j. P j) a)) x\n",
        "formal A a b p x = fcoe 0 1 (i. Box A (p i)) x\n",
        "total A B P a x = tcoe 0 1 (i. Box (P i)) x\n",
    ] {
        assert!(
            first.print.text.contains(line),
            "no {line:?} in\n{}",
            first.print.text
        );
    }
    reads_back(path, &first, true, stack, None)
        .unwrap_or_else(|(what, said)| panic!("{what}: {said}"));
}

/// In a pattern a text's `{_}` and `{?ℓ3}` are read as the pun `{x}`. They match no implicit argument, so the declaration is refused. Its print has them as they were
/// written, and reads back to the same refusal.
#[test]
fn a_brace_pattern_that_holds_no_name_is_printed_as_it_was_written() {
    let text = "\
data N : Type 0 where
  zero : N

data W : N → Type 0 where
  w : W zero

data C : Type 0 where
  mk : {y : N} → W y → C

f : {x : N} → W x → N
f {_} y = zero

g : C → N
g (mk {?ℓ3} y) = zero

h : C → N
h c = elim c [ mk {_} y ↦ zero ]
";
    let stack = antt_terms::StackBudget::UNLIMITED;
    let path = std::path::Path::new("Main.antt");
    let first = super::entry::printed(path, text, stack, None, false).expect("it is driven");
    assert!(!first.print.incomplete, "{}", first.print.text);
    for line in [
        "f {_} y = zero\n",
        "g (mk {?ℓ3} y) = zero\n",
        "h c = elim c [ mk {_} y ↦ zero ]\n",
    ] {
        assert!(
            first.print.text.contains(line),
            "no {line:?} in\n{}",
            first.print.text
        );
    }
    reads_back(path, &first, true, stack, None)
        .unwrap_or_else(|(what, said)| panic!("{what}: {said}"));
}

/// A host that makes a pattern of a written `_`'s variable gets the `_` pattern, in a clause and in a λ's tuple: the print has `_` and reads back.
#[test]
fn a_pattern_made_of_a_written_underscores_variable_prints_as_an_underscore() {
    use crate::build::{Blank, TuplePattern};
    let mut c = Citing::over("_ _", &[], &[]);
    let [one, two] =
        [0, 2].map(|at| Blank::at(&mut c.h.names, Span::new(at, at + 1)).expect("a blank"));
    // `t : Type 1 → Type 1`, `t _ = Type 0`
    let mut g = c.h.b.group(&[], &[]);
    let (dom, cod) = (g.universe(Level::num(1), AT), g.universe(Level::num(1), AT));
    let ty = arrow(&mut g, dom, cod);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(Pat::var(one.var()))],
        head_parts: vec![AT],
    };
    let body = g.universe(Level::num(0), AT);
    g.clause(lhs, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("t"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    // `u : Type 1 × Type 1 → Type 1`, `u = λ (_, y). y`
    c.h.define(("u", false), |h, g| {
        let y = Var::given(&mut h.names, &nm("y"), BY, AT).expect("a name");
        let parts = [(); 2].map(|()| Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.universe(Level::num(1), AT),
            marker: AT,
        });
        let (dom, cod) = (g.times(parts.into(), AT), g.universe(Level::num(1), AT));
        let pair = vec![TuplePattern::name(two.var()), TuplePattern::name(y)];
        let body = g.local(y, AT);
        (
            arrow(g, dom, cod),
            g.lam(vec![LamBind::Tuple(pair)], body, AT),
        )
    });
    // `w : Type 1 × Type 1 → Type 1`, `w = λ ((x, y) : Type 1 × Type 1). y`
    c.h.define(("w", false), |h, g| {
        let [x, y] = ["x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let [dom, ty] = [(); 2].map(|()| {
            let parts = [(); 2].map(|()| Bind::Domain {
                kind: BinderKind::Explicit,
                ty: g.universe(Level::num(1), AT),
                marker: AT,
            });
            g.times(parts.into(), AT)
        });
        let cod = g.universe(Level::num(1), AT);
        let parts = vec![TuplePattern::name(x), TuplePattern::name(y)];
        let body = g.local(y, AT);
        (
            arrow(g, dom, cod),
            g.lam(vec![LamBind::AnnotatedTuple(parts, ty)], body, AT),
        )
    });
    let print = c.printed();
    assert!(print.contains("t _ = Type 0\n"), "{print}");
    assert!(print.contains("u = λ (_, y). y\n"), "{print}");
    assert!(
        print.contains("w = λ ((x, y) : Type 1 × Type 1). y\n"),
        "{print}"
    );
}

/// A variable of a pattern is not spelled like a constructor that is in scope, which a text would read there.
#[test]
fn a_patterns_variable_is_not_spelled_like_a_constructor() {
    let mut h = Host::over("");
    let mut g = h.b.group(&[], &[]);
    let [n, zero] = ["N", "zero"].map(|name| h.names.given(&nm(name), BY, AT).expect("a name"));
    let own = g.sibling(n, AT);
    g.constructor_decl(&[zero], own);
    let ty = g.universe(Level::num(0), AT);
    let out = h
        .entry
        .submit(&h.names, &g.data(n, Vec::new(), ty).expect("closes"));
    let n = out.minted[0].1;
    let mut g = h.b.group(&[], &[]);
    let (dom, cod) = (g.global(n, AT), g.global(n, AT));
    let ty = arrow(&mut g, dom, cod);
    let x = Var::generated(&mut h.names, &nm("zero"), BY, AT).expect("a hint");
    let body = g.local(x, AT);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(Pat::var(x))],
        head_parts: vec![AT],
    };
    g.clause(lhs, body, Vec::new(), AT);
    let name = h.names.given(&nm("same"), BY, AT).expect("a name");
    assert!(
        h.entry
            .submit(&h.names, &g.function(name, ty).expect("closes"))
            .refused
            .is_none()
    );
    let print = h.printed();
    assert!(
        print.text.contains("same zero' = zero'\n"),
        "{}",
        print.text
    );
}

/// What an author's words cite is respelled like anything else where names clash.
#[test]
fn what_an_authors_words_cite_is_respelled_like_anything_else() {
    const TEXT: &str = "x keep";
    let (x_at, keep_at) = (Span::new(0, 1), Span::new(2, 6));
    let mut h = Host::over(TEXT);
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let arrows = |g: &mut Group<'static>, n: usize| {
        let mut ty = g.global(t, AT);
        for _ in 0..n {
            let dom = g.global(t, AT);
            ty = arrow(g, dom, ty);
        }
        ty
    };
    let keep = h.define(("keep", false), |h, g| {
        let x = Var::generated(&mut h.names, &nm("y"), BY, AT).expect("a hint");
        let body = g.local(x, AT);
        (arrows(g, 1), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    // of two binders of one spelling the bytes cite the inner (the outer is used before them), then the outer
    for (name, cites_inner) in [("inner", true), ("outer", false)] {
        h.define((name, false), |h, g| {
            let outer = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
            let inner = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
            let scope = GuestScope {
                locals: vec![(nm("x"), if cites_inner { inner } else { outer })],
                ..GuestScope::default()
            };
            let first = g.local(outer, AT);
            let f = g.global(keep, AT);
            let used = g.app(f, Argument::Explicit(first), AT);
            let read = h
                .entry
                .term(&mut h.names, g, x_at, &scope)
                .unwrap_or_else(|e| panic!("{e:?}"));
            let pair = g.let_(
                Let {
                    pat: LetBind::Name(
                        Var::generated(&mut h.names, &nm("u"), BY, AT).expect("a hint"),
                    ),
                    ty: None,
                    value: used,
                    body: read,
                },
                AT,
            );
            (
                arrows(g, 2),
                g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], pair, AT),
            )
        });
    }
    // a generated binder whose hint the bytes use for an item
    h.define(("item", false), |h, g| {
        let hinted = Var::generated(&mut h.names, &nm("keep"), BY, AT).expect("a hint");
        let scope = GuestScope {
            globals: vec![crate::scope::Import::lent(&nm("keep"), keep, None)],
            ..GuestScope::default()
        };
        let read = h
            .entry
            .term(&mut h.names, g, keep_at, &scope)
            .unwrap_or_else(|e| panic!("{e:?}"));
        (arrows(g, 2), g.lam(vec![LamBind::Name(hinted)], read, AT))
    });
    let print = h.printed();
    for line in [
        "inner = λ x x'. let u = keep x in x'\n",
        "outer = λ x x'. let u = keep x in x\n",
        "item = λ keep'. keep\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
}

/// A check of antt's own that fails while a group is printed costs that group's print and nothing else: a line stands for it, the
/// failure is listed among what was caught, and the verdicts and the rest of the print are as they would be.
#[test]
fn a_fault_in_the_printer_costs_one_groups_print() {
    use crate::report::CaughtDuring;
    use crate::session::{Fault, FaultAt, with_planted_fault};
    let fault = Fault {
        declaration: "second".to_string(),
        at: FaultAt::Printing,
    };
    let (print, fin) = with_planted_fault(fault, || {
        let mut h = Host::over("");
        for name in ["first", "second", "third"] {
            h.define((name, false), |_, g| {
                (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
            });
        }
        (h.entry.printed(), h.entry.finish(&h.names))
    });
    assert!(
        fin.report
            .decls
            .iter()
            .all(|d| d.status == Status::Admitted)
    );
    let caught: Vec<_> = (fin.report.caught.iter())
        .map(|c| (c.declaration.as_str(), c.during))
        .collect();
    assert_eq!(caught, [("second", CaughtDuring::PrintingWhatWasBuilt)]);
    assert_eq!(
        print.text,
        "abbrev pub first : Type 1\nfirst = Type 0\n\n\
         -- `second` is left out of this print (no verdict changes): antt's printer stopped; the report lists that among what was caught\n\n\
         abbrev pub third : Type 1\nthird = Type 0\n"
    );
}

/// A group that the session does not take leaves a line in the print, since later groups may cite its names.
#[test]
fn a_group_that_is_refused_leaves_a_line() {
    let mut h = Host::over("");
    // (a use of a variable that nothing binds)
    let mut g = h.b.group(&[], &[]);
    let loose = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
    let (ty, body) = (g.universe(Level::num(1), AT), g.local(loose, AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    let out = h
        .entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_some());
    let print = h.entry.printed();
    assert_eq!(
        print.text,
        "-- `f` is left out of this print (no verdict changes): it is malformed\n"
    );
}

/// `name : Type 1`, `name = Type 0`, under these blocks.
fn a_small_one(h: &mut Host, under: &[&crate::build::Module<'static>], name: &str) {
    h.define_under(under, (name, false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
}

/// A host's comment stands above the group that is submitted after it: a `--` line for each of its lines, those of a second call after those of the first, at the margin of the
/// group's own block. It sets nothing: the print is whole, reads back, and is as `antt fmt` lays it out.
#[test]
fn a_hosts_comment_stands_above_the_next_group() {
    let mut c = Citing::of(&[]);
    let (_, block) = c.block_over("A", BinderKind::Explicit);
    a_small_one(&mut c.h, &[], "a");
    let said = c.h.entry.comment("src/lib.rt:8:4\n\nof two calls");
    said.and(c.h.entry.comment("the second"))
        .expect("a reader sees all of it");
    a_small_one(&mut c.h, &[], "b");
    c.h.entry
        .comment("in a block")
        .expect("a reader sees all of it");
    a_small_one(&mut c.h, &[&block], "c");
    let print = c.printed();
    assert_eq!(
        print,
        "abbrev pub a : Type 1\na = Type 0\n\n\
         -- src/lib.rt:8:4\n--\n-- of two calls\n-- the second\nabbrev pub b : Type 1\nb = Type 0\n\n\
         mod _ (A : Type 1) where\n  -- in a block\n  abbrev pub c : Type 1\n  c = Type 0\n"
    );
    assert_eq!(lines_broken_anew(&print), print);
}

/// No blank line stands between a `use` line and an `open` line, or between two `open` lines. So none stands above a comment on such a line: `antt fmt` would take it out.
#[test]
fn a_comment_on_an_open_line_has_no_blank_line_above_it() {
    let mut c = Citing::of(&[("lib.Nat", NAT), ("lib.Ask", ASK)]);
    let one = UseLine {
        rename: Some(nm("one")),
        ..stated("lib.Ask.first")
    };
    c.headed(&[], &[stated("lib.Ask.Named"), one]);
    let (record, first) = (c.item("lib.Ask", "Named"), c.item("lib.Ask", "first"));
    for x in ["x", "y"] {
        let said = c.h.entry.comment(&format!("brings {x}"));
        said.expect("a reader sees all of it");
        let mut g = c.h.b.group(&[], &[]);
        let openee = g.global(first, AT);
        let opened = crate::build::Opened {
            field: c.h.names.given(&nm("ask"), BY, AT).expect("a name"),
            name: c.h.names.given(&nm(x), BY, AT).expect("a name"),
        };
        let line = g.open_record(record, openee, &[opened]).expect("closes");
        assert!(c.h.entry.submit(&c.h.names, &line).refused.is_none());
    }
    let print = c.printed();
    assert_eq!(
        print,
        "from lib.Ask use Named\nfrom lib.Ask use first as one\n-- brings x\nopen one use ask as x\n-- brings y\nopen one use ask as y\n"
    );
    assert_eq!(lines_broken_anew(&print), print);
}

/// The same holds of antt's own line above such a group, whether or not the host says anything. Here antt refuses the `open` line as it was built: what it opens is no `Named`.
#[test]
fn antts_own_line_on_an_open_line_has_no_blank_line_above_it() {
    let mut c = Citing::of(&[("lib.Nat", NAT), ("lib.Low", LOW), ("lib.Ask", ASK)]);
    c.headed(&[], &["lib.Ask.Named", "lib.Low.two"].map(stated));
    let (record, two) = (c.item("lib.Ask", "Named"), c.item("lib.Low", "two"));
    let mut g = c.h.b.group(&[], &[]);
    let openee = g.global(two, AT);
    let opened = crate::build::Opened {
        field: c.h.names.given(&nm("ask"), BY, AT).expect("a name"),
        name: c.h.names.given(&nm("x"), BY, AT).expect("a name"),
    };
    let line = g.open_record(record, openee, &[opened]).expect("closes");
    assert!(c.h.entry.submit(&c.h.names, &line).refused.is_none());
    let print = c.h.entry.printed().text;
    assert!(
        print.starts_with("from lib.Ask use Named\nfrom lib.Low use two\n-- antt refused"),
        "{print}"
    );
    assert!(print.ends_with("\nopen two use ask as x\n"), "{print}");
    assert_eq!(lines_broken_anew(&print), print);
}

/// Where the print has a line for a group and not the group, the host's comment stands above that line: for a group that the session does not take, and for one that the printer
/// leaves out. A comment that no group follows stands at the print's end, in no block.
#[test]
fn a_hosts_comment_is_not_lost_with_its_group() {
    let mut c = Citing::of(&[]);
    let (_, block) = c.block_over("A", BinderKind::Explicit);
    a_small_one(&mut c.h, &[&block], "a");
    let h = &mut c.h;
    // (a use of a variable that nothing binds)
    h.entry
        .comment("of what is not taken")
        .expect("a reader sees all of it");
    let mut g = h.b.group(&[], &[]);
    let loose = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
    let (ty, body) = (g.universe(Level::num(1), AT), g.local(loose, AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("loose"), BY, AT).expect("a name");
    let out = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_some());
    // (a label that a label hides)
    h.entry
        .comment("of what is left out")
        .expect("a reader sees all of it");
    let mut g = h.b.group(&[], &[]);
    let [outer, inner] =
        [(); 2].map(|()| Var::given(&mut h.names, &nm("B"), BY, AT).expect("a name"));
    let implicit = |g: &mut Group<'static>, name| Bind::Named {
        name,
        kind: BinderKind::Implicit,
        ty: g.universe(Level::num(0), AT),
    };
    let (dom, cod) = (g.local(outer, AT), g.local(outer, AT));
    let cod = arrow(&mut g, dom, cod);
    let binders = vec![implicit(&mut g, outer), implicit(&mut g, inner)];
    let ty = g.pi(binders, cod, AT);
    let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
    let body = g.local(x, AT);
    let body = g.lam(vec![LamBind::Name(x)], body, AT);
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
    h.entry
        .comment("after all")
        .expect("a reader sees all of it");
    let print = h.entry.printed();
    assert_eq!(
        print.text,
        format!(
            "mod _ (A : Type 1) where\n  abbrev pub a : Type 1\n  a = Type 0\n\n\
             -- of what is not taken\n-- `loose` is left out of this print (no verdict changes): it is malformed\n\n\
             -- of what is left out\n{}\n-- after all\n",
            hidden("B")
        )
    );
}

/// A comment with a character that no text of antt's may hold, in a comment either, would cost the whole print its reading. It is refused at the call, in an entry that prints and
/// in one that does not, and nothing of it is kept.
#[test]
fn a_comment_that_no_text_may_hold_is_refused() {
    for prints in [true, false] {
        let mut h = Host::over("");
        if !prints {
            let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
            h.entry = Entry::open("Main", &[], &mut NoModules, opts).expect("opens");
            h.b = h.entry.builder();
        }
        let refused = h.entry.comment("seen\n\tand not").expect_err("a tab");
        assert_eq!(
            refused.message.finding(),
            "no print could be read with this comment in it: tab character (U+0009): write spaces"
        );
        a_small_one(&mut h, &[], "a");
        if prints {
            assert_eq!(h.printed().text, "abbrev pub a : Type 1\na = Type 0\n");
        }
    }
}

/// What no grammar of antt's writes the builder refuses, as it refuses a λ with no binder: so whatever is built can be printed.
#[test]
fn what_no_grammar_writes_is_a_misuse() {
    type Shape = fn(&mut Host, &mut Group<'static>) -> Node;
    fn zero(g: &mut Group<'static>) -> Node {
        g.universe(Level::num(0), AT)
    }
    fn x(h: &mut Host) -> Var<'static> {
        Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name")
    }
    let shapes: [(&str, Shape); 10] = [
        ("level arguments with no level", |_, g| {
            let f = zero(g);
            g.app(f, Argument::Levels(Vec::new()), AT)
        }),
        ("`unfold … in` with nothing to unfold", |_, g| {
            let body = zero(g);
            g.unfold_in(Vec::new(), body, AT)
        }),
        (
            "an `elim` with a motive and nothing that it eliminates",
            |_, g| {
                let motive = zero(g);
                g.elim(None, vec![motive], Vec::new(), AT)
            },
        ),
        ("a hole with both a name and contents", |h, g| {
            let (name, contents) = (h.names.given(&nm("h"), BY, AT).expect("a name"), zero(g));
            g.hole(Some(name), Some(contents), AT)
        }),
        ("fewer than two components", |_, g| g.tuple(Vec::new(), AT)),
        ("fewer than two components", |_, g| {
            let one = zero(g);
            g.tuple(vec![one], AT)
        }),
        ("fewer than two components", |h, g| {
            let (one, body) = (TuplePattern::name(x(h)), zero(g));
            g.lam(vec![LamBind::Tuple(vec![one])], body, AT)
        }),
        ("fewer than two components", |h, g| {
            let (one, ty, body) = (TuplePattern::name(x(h)), zero(g), zero(g));
            g.lam(vec![LamBind::AnnotatedTuple(vec![one], ty)], body, AT)
        }),
        ("fewer than two components", |h, g| {
            let parts = Let {
                pat: LetBind::Tuple(vec![TuplePattern::name(x(h))]),
                ty: None,
                value: zero(g),
                body: zero(g),
            };
            g.let_(parts, AT)
        }),
        ("fewer than two components", |h, g| {
            let inner = g.tuple_tuple(vec![TuplePattern::name(x(h))], AT);
            let (outer, body) = (vec![inner, TuplePattern::name(x(h))], zero(g));
            g.lam(vec![LamBind::Tuple(outer)], body, AT)
        }),
    ];
    let mut h = Host::over("");
    let said = |built: Result<Built<'static>, Misuse>| built.expect_err("a misuse").to_string();
    for (words, shape) in shapes {
        let mut g = h.b.group(&[], &[]);
        let (ty, body) = (g.universe(Level::num(1), AT), shape(&mut h, &mut g));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = h.names.given(&nm("f"), BY, AT).expect("a name");
        let said = said(g.function(name, ty));
        assert!(said.contains(words), "{words}: {said}");
    }
    // a pattern of a clause
    let mut g = h.b.group(&[], &[]);
    let one = g.pat_tuple(vec![Pat::var(x(&mut h))], AT);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(one)],
        head_parts: vec![AT],
    };
    let (ty, body) = (zero(&mut g), zero(&mut g));
    g.clause(lhs, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    assert!(said(g.function(name, ty)).contains("fewer than two components"));
}

/// A front end may open a value in which a hole stands; antt's parser refuses a hole's token there, and the whole text with it. So the line is left out of the print, and what stands around it
/// is printed and reads back.
#[test]
fn an_open_line_with_a_hole_in_its_value_is_left_out() {
    const REC: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub record R : Type 0 where\n  pub f : ℕ\n\nabbrev pub mk : ℕ → R\nmk n = record { f = n }\n";
    let mut c = Citing::of(&[("lib.R", REC)]);
    let [nat, rec, mk] = ["ℕ", "R", "mk"].map(|name| c.item("lib.R", name));
    c.h.define(("before", false), |_, g| {
        (g.universe(Level::num(0), AT), g.global(nat, AT))
    });
    let mut g = c.h.b.group(&[], &[]);
    let (head, hole) = (g.global(mk, AT), g.hole(None, None, AT));
    let value = g.app(head, Argument::Explicit(hole), AT);
    let field = c.h.names.given(&nm("f"), BY, AT).expect("a name");
    let built = g.open_record(rec, value, &[field.into()]).expect("closes");
    assert!((c.h.entry).submit(&c.h.names, &built).refused.is_none());
    c.h.define(("after", false), |_, g| {
        (g.universe(Level::num(0), AT), g.global(nat, AT))
    });
    let print = c.h.entry.printed();
    let line = "-- `f` is left out of this print (no verdict changes): a hole stands in the value that it opens, which a front end can build and no text can write\n";
    assert!(
        print.text.contains(line) && print.incomplete,
        "{}",
        print.text
    );
    assert!(
        print.text.contains("before = R.ℕ\n") && print.text.ends_with("after = R.ℕ\n"),
        "{}",
        print.text
    );
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// A level that is raised by more than a numeral of a text can say: the lexer refuses such a numeral, and the whole text with it. The group, which the kernel's bound on levels has refused, is left
/// out, and what stands around it is printed.
#[test]
fn a_level_past_the_grammar_costs_its_group_alone() {
    let mut c = Citing::of(&[]);
    c.h.define(("before", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let mut g = c.h.b.group(&[], &[]);
    let far = g.level_plus(Level::num(0), 1 << 33, AT);
    let (ty, body) = (g.universe(far, AT), g.universe(Level::num(0), AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("far"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert!(
        out.refused.is_none() && out.reports[0].status == Status::Rejected,
        "{:?}",
        out.reports
    );
    let print = c.h.entry.printed();
    let line = "-- `far` is left out of this print (no verdict changes): a level in it is raised by more than a numeral of a text can say\n";
    assert!(
        print.text.ends_with(line) && print.text.contains("before = Type 0\n"),
        "{}",
        print.text
    );
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// Two things that a host may say in more ways than a text are said in the text's way: a clause with an empty list of patterns is `f = e`, and a definition that is named twice for one
/// `unfolding` line, or after one `unfold`, stands there once. Both print, and read back to the same kernel items. And a `mutual` block of none is kept out of the print.
#[test]
fn what_a_text_says_in_one_way_is_built_in_that_way() {
    let mut c = Citing::of(&[]);
    let define = |c: &mut Citing, name: &str, unfolds: Option<GlobalId>| {
        let mut g = c.h.b.group(&[], &[]);
        let ty = g.universe(Level::num(1), AT);
        let body = match unfolds {
            Some(a) => {
                let body = g.global(a, AT);
                g.unfold_in(vec![(AT, a), (AT, a)], body, AT)
            }
            None => g.universe(Level::num(0), AT),
        };
        let lhs = Lhs::Patterns {
            pats: Vec::new(),
            head_parts: vec![AT],
        };
        g.clause(lhs, body, Vec::new(), AT);
        g.set_abstract();
        for a in unfolds.iter().chain(&unfolds) {
            g.unfold(*a, AT);
        }
        let name = c.h.names.given(&nm(name), BY, AT).expect("a name");
        let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
        assert_eq!(
            out.reports[0].status,
            Status::Admitted,
            "{:?}",
            out.reports[0].errors
        );
        out.minted[0].1
    };
    let a = define(&mut c, "a", None);
    define(&mut c, "b", Some(a));
    // (a `mutual` block of none declares nothing, and `mutual` with nothing under it is no text: the print has nothing for it)
    let none = crate::build::mutual(&[], Vec::new(), false).expect("a block");
    assert!((c.h.entry).submit(&c.h.names, &none).refused.is_none());
    let print = c.printed();
    assert!(
        print.contains("\na = Type 0\n") && print.contains("unfolding a\nb = unfold a in a\n"),
        "{print}"
    );
}

/// What the walk takes for granted of a group, and the builder lets through, the session refuses as malformed.
#[test]
fn what_the_walk_takes_for_granted_is_checked_at_submit() {
    fn given(h: &mut Host, name: &str) -> NameRef<'static> {
        h.names.given(&nm(name), BY, AT).expect("a name")
    }
    fn said(h: &mut Host, built: Result<Built<'static>, Misuse>) -> String {
        match built {
            Err(misuse) => misuse.to_string(),
            Ok(built) => {
                let refused = h.entry.submit(&h.names, &built).refused;
                refused.map_or("taken".to_string(), |e| e.message.finding())
            }
        }
    }
    let mut h = Host::over("");
    // record R : Type 1 where f : Type 0
    let mut g = h.b.group(&[], &[]);
    let (r, f) = (given(&mut h, "R"), given(&mut h, "f"));
    let ty = g.universe(Level::num(0), AT);
    g.field_decl(Var::of(&h.names, f), ty, None);
    let ty = g.universe(Level::num(1), AT);
    let built = g.record(r, Vec::new(), ty).expect("closes");
    let record = h.entry.submit(&h.names, &built).minted[0].1;
    // a field mentioned as a declaration of the group
    let mut g = h.b.group(&[], &[]);
    let [s, a, b] = ["S", "a", "b"].map(|name| given(&mut h, name));
    let ty = g.universe(Level::num(0), AT);
    g.field_decl(Var::of(&h.names, a), ty, None);
    let ty = g.sibling(a, AT);
    g.field_decl(Var::of(&h.names, b), ty, None);
    let ty = g.universe(Level::num(1), AT);
    let told = said(&mut h, g.record(s, Vec::new(), ty));
    assert!(told.contains("is a field of the record"), "{told}");
    // a `where`-function mentioned in the signature, and as a declaration of the group outside its own clauses
    for (in_signature, refusal) in [
        (true, "is not in scope in the signature"),
        (false, "outside its own clauses"),
    ] {
        let w = given(&mut h, "w");
        let mut helper = h.b.group(&[], &[]);
        let body = helper.universe(Level::num(0), AT);
        helper.clause(Lhs::Alias, body, Vec::new(), AT);
        let ty = helper.universe(Level::num(1), AT);
        let helper = helper.where_function(w, ty).expect("closes");
        let mut g = h.b.group(&[], &[]);
        let (ty, body) = match in_signature {
            true => (g.where_ref(w, AT), g.universe(Level::num(0), AT)),
            false => (g.universe(Level::num(1), AT), g.sibling(w, AT)),
        };
        g.clause(Lhs::Alias, body, vec![helper], AT);
        let name = given(&mut h, "uses");
        let told = said(&mut h, g.function(name, ty));
        assert!(told.contains(refusal), "{told}");
    }
    // a `ruleset` and an `open` with a level parameter of their own
    for open in [false, true] {
        let (level, name) = (
            given(&mut h, "ℓ"),
            given(&mut h, if open { "f" } else { "rules" }),
        );
        let mut g = h.b.group(&[level], &[]);
        let of = g.global(record, AT);
        let built = match open {
            true => g.open_record(record, of, &[name.into()]),
            false => g.ruleset(name, of),
        };
        let told = said(&mut h, built);
        assert!(told.contains("level parameters of its own"), "{told}");
    }
}

/// A reader takes a bare name for a part of an operator as soon as any name in scope is shaped like an operator's and has that
/// part, with a fixity or without: the group's own name too, while its clauses are read. So no binder is spelled so, and an item
/// that is spelled so stands in parentheses where it heads a term.
#[test]
fn parts_of_operators_are_counted_as_a_reader_counts_them() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let endo = |g: &mut Group<'static>| {
        let (a, b) = (g.global(t, AT), g.global(t, AT));
        arrow(g, a, b)
    };
    let list = h.define(("list", false), |_, g| {
        (g.universe(Level::num(1), AT), g.global(t, AT))
    });
    // its own name has the part `list`, which its binder is spelled like
    h.define(("map◌list", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("list"), BY, AT).expect("a name");
        let body = g.local(x, AT);
        (endo(g), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    // from here on the item `list` is written in parentheses where it heads a term
    h.define(("uses", false), |_, g| {
        (g.universe(Level::num(1), AT), g.global(list, AT))
    });
    // a binder that is shaped like an operator's name, and a binder under it that is spelled like its part
    h.define(("under", false), |h, g| {
        let outer = Var::given(&mut h.names, &nm("◌x"), BY, AT).expect("a name");
        let inner = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let body = g.local(inner, AT);
        let (a, cod) = (g.global(t, AT), endo(g));
        (
            arrow(g, a, cod),
            g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], body, AT),
        )
    });
    let print = h.printed();
    for line in [
        "map◌list = λ list'. list'\n",
        "uses = (list)\n",
        "under = λ ◌x x'. x'\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
}

/// Where a name only binds, a text refuses or reads otherwise one that the group declares, and one list binds no name twice.
#[test]
fn binders_that_a_text_would_refuse_are_respelled() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    // a variable of a clause's pattern that is spelled like the function
    let mut g = h.b.group(&[], &[]);
    let (dom, cod) = (g.global(t, AT), g.global(t, AT));
    let ty = arrow(&mut g, dom, cod);
    let x = Var::given(&mut h.names, &nm("same"), BY, AT).expect("a name");
    let body = g.local(x, AT);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(Pat::var(x))],
        head_parts: vec![AT],
    };
    g.clause(lhs, body, Vec::new(), AT);
    let name = h.names.given(&nm("same"), BY, AT).expect("a name");
    assert!(
        h.entry
            .submit(&h.names, &g.function(name, ty).expect("closes"))
            .refused
            .is_none()
    );
    // one hint twice in the tuple pattern of a `let`
    h.define(("second", false), |h, g| {
        let [a, b] =
            [(); 2].map(|()| Var::generated(&mut h.names, &nm("t"), BY, AT).expect("a hint"));
        let p = Var::given(&mut h.names, &nm("p"), BY, AT).expect("a name");
        let (value, body) = (g.local(p, AT), g.local(b, AT));
        let pat = LetBind::Tuple(vec![TuplePattern::name(a), TuplePattern::name(b)]);
        let parts = Let {
            pat,
            ty: None,
            value,
            body,
        };
        let body = g.let_(parts, AT);
        let component = |g: &mut Group<'static>| Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.global(t, AT),
            marker: AT,
        };
        let components = vec![component(g), component(g)];
        let (dom, cod) = (g.times(components, AT), g.global(t, AT));
        (arrow(g, dom, cod), g.lam(vec![LamBind::Name(p)], body, AT))
    });
    let print = h.printed();
    for line in [
        "same same' = same'\n",
        "second = λ p. let (t, t') = p in t'\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
}

/// `data Bit : Type 0 where o i : Bit`: the type and its two constructors.
fn bits(h: &mut Host) -> [GlobalId; 3] {
    let mut g = h.b.group(&[], &[]);
    let [bit, o, i] =
        ["Bit", "o", "i"].map(|name| h.names.given(&nm(name), BY, AT).expect("a name"));
    let own = g.sibling(bit, AT);
    g.constructor_decl(&[o, i], own);
    let ty = g.universe(Level::num(0), AT);
    let data = g.data(bit, Vec::new(), ty).expect("closes");
    let minted = h.entry.submit(&h.names, &data).minted;
    [0, 1, 2].map(|k| minted[k].1)
}

/// `name : Bit → Bit` with the one clause `name pattern = body`.
fn on_a_bit(
    h: &mut Host,
    (name, bit): (&str, GlobalId),
    clause: impl FnOnce(&mut Host, &mut Group<'static>) -> (Pat<'static>, Node),
) -> crate::session::entry::Submitted<'static> {
    let mut g = h.b.group(&[], &[]);
    let (dom, cod) = (g.global(bit, AT), g.global(bit, AT));
    let ty = arrow(&mut g, dom, cod);
    let (pattern, body) = clause(h, &mut g);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(pattern)],
        head_parts: vec![AT],
    };
    g.clause(lhs, body, Vec::new(), AT);
    let name = h.names.given(&nm(name), BY, AT).expect("a name");
    (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"))
}

/// In a pattern a text reads a name that is marked `pattern` as it reads a constructor's.
#[test]
fn a_variable_that_is_spelled_like_a_marked_name_of_the_module_is_respelled() {
    let mut h = Host::over("");
    let [bit, o, _] = bits(&mut h);
    h.define(("Off", false), |_, g| {
        g.set_pattern();
        (g.global(bit, AT), g.constructor_ref(vec![o], AT))
    });
    on_a_bit(&mut h, ("same", bit), |h, g| {
        let x = Var::given(&mut h.names, &nm("Off"), BY, AT).expect("a name");
        (Pat::var(x), g.local(x, AT))
    });
    let print = h.printed();
    assert!(print.text.contains("same Off' = Off'\n"), "{}", print.text);
}

/// What matches on a definition that was refused rests on it, whoever refused it. Where the group is handed over its mark stays, so a term that antt reads matches on the name and does not bind it.
#[test]
fn what_matches_on_a_definition_that_was_refused_is_skipped() {
    const TEXT: &str = "elim [ i ↦ i | Off ↦ i ]";
    for by in ["the front end", "the front end, with the group", "antt"] {
        let mut h = Host::over(TEXT);
        let [bit, o, i] = bits(&mut h);
        let mut g = h.b.group(&[], &[]);
        g.set_pattern();
        let name = h.names.given(&nm("Off"), BY, AT).expect("a name");
        let declared = [crate::session::entry::Declared {
            name,
            kind: crate::session::entry::DeclaredKind::Def,
            fixity: None,
            private: false,
        }];
        let err = crate::scope::ScopeError {
            span: AT,
            message: "the front end's own refusal".to_string().into(),
            kind: crate::scope::ScopeErrorKind::Scope,
        };
        let out = match by {
            "the front end" => h.entry.submit_refused(&h.names, &declared, err),
            "antt" => {
                // (it cites a row that the session does not have)
                let (ty, body) = (g.global(bit, AT), g.global(GlobalId(u32::MAX), AT));
                g.clause(Lhs::Alias, body, Vec::new(), AT);
                (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"))
            }
            _ => (h.entry).submit_refused_group(&h.names, &g, &declared, err),
        };
        let off = out.minted[0].1;
        let built = on_a_bit(&mut h, ("built", bit), |_, g| {
            let pattern = g.pat_con(PatHead::Def(off), Vec::new(), AT);
            (pattern, g.constructor_ref(vec![o], AT))
        });
        assert!(built.refused.is_none(), "{by}: {:?}", built.refused);
        assert_eq!(built.reports[0].status, Status::Skipped, "{by}");
        if by == "the front end" {
            continue;
        }
        let mut g = h.b.group(&[], &[]);
        let (dom, cod) = (g.global(bit, AT), g.global(bit, AT));
        let ty = arrow(&mut g, dom, cod);
        let scope = GuestScope {
            globals: [("i", i), ("Off", off)]
                .map(|(name, row)| crate::scope::Import::lent(&nm(name), row, None))
                .into(),
            ..GuestScope::default()
        };
        let words = Span::new(0, TEXT.len());
        let body = (h.entry.term(&mut h.names, &mut g, words, &scope)).expect("it scopes");
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = h.names.given(&nm("written"), BY, AT).expect("a name");
        let written = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
        assert_eq!(written.reports[0].status, Status::Skipped, "{by}");
    }
}

/// No text gives an inner `mod _` block or a data type a parameter that is spelled like a parameter of a block around it, whether or not anything mentions the outer
/// one: they join in one telescope (`Scoper::check_not_module_param`). The later one is respelled.
#[test]
fn a_parameter_that_is_spelled_like_one_of_a_block_around_it_is_respelled() {
    let mut c = Citing::of(&[]);
    let (_, outer) = c.block_over("r", BinderKind::Explicit);
    let (r, inner) = c.block_over("r", BinderKind::Explicit);
    // (nothing under the inner block mentions the outer one's `r`)
    c.h.define_under(&[&outer, &inner], ("keep", false), |_, g| {
        (g.universe(Level::num(1), AT), g.local(r, AT))
    });
    // `data D (r : Type 1) : Type 1`, under the outer block alone
    let mut g = c.h.b.group(&[], &[&outer]);
    let param = Bind::Named {
        name: Var::given(&mut c.h.names, &nm("r"), BY, AT).expect("a name"),
        kind: BinderKind::Explicit,
        ty: g.universe(Level::num(1), AT),
    };
    let ty = g.universe(Level::num(1), AT);
    let name = c.h.names.given(&nm("D"), BY, AT).expect("a name");
    let built = g.data(name, vec![param], ty).expect("closes");
    let out = c.h.entry.submit(&c.h.names, &built);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.printed();
    for line in [
        "mod _ (r : Type 1) where\n  mod _ (r' : Type 1) where\n",
        "    keep = r'\n",
        "  pub data D (r' : Type 1) : Type 1 where\n",
    ] {
        assert!(print.contains(line), "no {line:?} in\n{print}");
    }
}

/// Where the later of the two is implicit, so that text finds it by its spelling and it cannot be respelled, the outer block's is, by a further walk over the module.
#[test]
fn a_blocks_parameter_gives_way_to_a_label_that_would_join_it_in_one_telescope() {
    let mut c = Citing::of(&[]);
    let (outer_r, outer) = c.block_over("r", BinderKind::Explicit);
    c.h.define_under(&[&outer], ("first", false), |_, g| {
        (g.universe(Level::num(1), AT), g.local(outer_r, AT))
    });
    let (r, inner) = c.block_over("r", BinderKind::Implicit);
    c.keep_over(&[&outer, &inner], &[r]);
    let print = c.printed();
    for line in [
        "mod _ (r' : Type 1) where\n",
        "  first = r'\n",
        "  mod _ {r : Type 1} where\n",
        "    abbrev pub keep : r → r\n",
    ] {
        assert!(print.contains(line), "no {line:?} in\n{print}");
    }
}

/// The walk that finds such a clash goes on, for what it notes: the further walk keeps clear of a spelling that stands deeper in the module, and the print's own `use` lines
/// are chosen for what stands under the inner block too.
#[test]
fn the_walk_goes_on_under_a_header_whose_clash_a_further_walk_mends() {
    let mut c = Citing::of(&[]);
    let (a, first) = c.block_over("r", BinderKind::Explicit);
    let (b, second) = c.block_over("r", BinderKind::Implicit);
    let (d, third) = c.block_over("r'", BinderKind::Implicit);
    c.keep_over(&[&first, &second, &third], &[a, b, d]);
    let print = c.printed();
    let headers =
        "mod _ (r'' : Type 1) where\n  mod _ {r : Type 1} where\n    mod _ {r' : Type 1} where\n";
    assert!(print.contains(headers), "{print}");
    // `keep : r → A`, `keep = λ x. nil`, where the type decides between two constructors `nil`
    let mut c = Citing::of(&[("lib.A", LA), ("lib.B", LB)]);
    let (ty, nils) = (
        c.item("lib.A", "A"),
        ["lib.A", "lib.B"].map(|m| c.item(m, "nil")),
    );
    let (_, outer) = c.block_over("r", BinderKind::Explicit);
    let (r, inner) = c.block_over("r", BinderKind::Implicit);
    c.h.define_under(&[&outer, &inner], ("keep", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let (dom, cod) = (g.local(r, AT), g.global(ty, AT));
        let body = g.constructor_ref(nils.to_vec(), AT);
        (arrow(g, dom, cod), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    let print = c.printed();
    assert!(print.contains("    keep = λ x. nil\n"), "{print}");
}

/// Neither can be respelled: both are implicit. The inner block's header is left out, and what stands under it, under a line that says what to do.
#[test]
fn two_labels_that_would_join_in_one_telescope_cost_the_group_its_print() {
    let mut c = Citing::of(&[]);
    let (outer_r, outer) = c.block_over("r", BinderKind::Implicit);
    let (r, inner) = c.block_over("r", BinderKind::Implicit);
    c.keep_over(&[&outer, &inner], &[outer_r, r]);
    let print = c.h.entry.printed();
    assert!(print.incomplete, "{}", print.text);
    let why = "both it and a `mod _` block around it have an implicit parameter `r`: rename one where it is built";
    assert!(print.text.contains(why), "{}", print.text);
    assert!(!print.text.contains("keep ="), "{}", print.text);
}

/// No text declares a name that a parameter of a block around it has, whether or not anything mentions the parameter: the parameter gives way.
#[test]
fn a_blocks_parameter_gives_way_to_a_declaration_of_its_spelling() {
    let mut c = Citing::of(&[]);
    let (_, outer) = c.block_over("r", BinderKind::Explicit);
    // `data D : Type 0 where r : D`
    let mut g = c.h.b.group(&[], &[&outer]);
    let [d, r] = ["D", "r"].map(|n| c.h.names.given(&nm(n), BY, AT).expect("a name"));
    let of = g.sibling(d, AT);
    g.constructor_decl(&[r], of);
    let ty = g.universe(Level::num(0), AT);
    let out = (c.h.entry).submit(&c.h.names, &g.data(d, Vec::new(), ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.printed();
    assert!(print.contains("mod _ (r' : Type 1) where\n"), "{print}");
    assert!(print.contains("    r : D\n"), "{print}");
}

/// The kernel's item for a record holds its parameters' names, with those of the blocks around it. So a record under a block whose parameter the print respells reads back as
/// another item, which no reader of the text sees: a line above it says so, and the print is marked as lacking something.
#[test]
fn a_record_whose_parameter_is_respelled_is_said_to_read_back_as_another() {
    let mut c = Citing::of(&[]);
    let (_, outer) = c.block_over("r", BinderKind::Explicit);
    let (r, inner) = c.block_over("r", BinderKind::Implicit);
    c.keep_over(&[&outer, &inner], &[r]);
    // `record R : Type 1 where f : Type 0`, under the outer block alone
    let mut g = c.h.b.group(&[], &[&outer]);
    let f = Var::given(&mut c.h.names, &nm("f"), BY, AT).expect("a name");
    let ty = g.universe(Level::num(0), AT);
    g.field_decl(f, ty, None);
    let ty = g.universe(Level::num(1), AT);
    let name = c.h.names.given(&nm("R"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.record(name, Vec::new(), ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.h.entry.printed();
    let said = "  -- `R` reads back as another kernel item than was built (no verdict changes): this print writes `r` as `r'`, and a record's item holds its parameters' names, those of the `mod _` blocks around it too. To keep the item, rename them where they are built.\n  pub record R : Type 1 where\n";
    assert!(print.text.contains(said), "{}", print.text);
    assert!(print.incomplete, "{}", print.text);
    // so too for a parameter of the record's own: `record S {ℓ} (ℓ : Type 0) : Type 0`, whose parameter no text may spell like the level
    let mut c = Citing::of(&[]);
    let level = c.h.names.given(&nm("ℓ"), BY, AT).expect("a name");
    let mut g = c.h.b.group(&[level], &[]);
    let param = Bind::Named {
        name: Var::given(&mut c.h.names, &nm("ℓ"), BY, AT).expect("a name"),
        kind: BinderKind::Explicit,
        ty: g.universe(Level::num(0), AT),
    };
    let ty = g.universe(Level::num(0), AT);
    let name = c.h.names.given(&nm("S"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(
        &c.h.names,
        &g.record(name, vec![param], ty).expect("closes"),
    );
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.h.entry.printed();
    let said = "-- `S` reads back as another kernel item than was built (no verdict changes): this print writes `ℓ` as `ℓ'`,";
    assert!(print.text.contains(said), "{}", print.text);
    assert!(print.incomplete, "{}", print.text);
}

/// Where each parameter keeps its name, a record's own and a block's, nothing is said, and the record reads back to the same kernel item.
#[test]
fn a_record_whose_parameters_keep_their_names_reads_back_to_the_same_item() {
    let mut c = Citing::of(&[]);
    let (_, outer) = c.block_over("r", BinderKind::Explicit);
    // `record R (x : Type 0) : Type 0 where f : x`
    let mut g = c.h.b.group(&[], &[&outer]);
    let [x, f] = ["x", "f"].map(|n| Var::given(&mut c.h.names, &nm(n), BY, AT).expect("a name"));
    let param = Bind::Named {
        name: x,
        kind: BinderKind::Explicit,
        ty: g.universe(Level::num(0), AT),
    };
    let ty = g.local(x, AT);
    g.field_decl(f, ty, None);
    let ty = g.universe(Level::num(0), AT);
    let name = c.h.names.given(&nm("R"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(
        &c.h.names,
        &g.record(name, vec![param], ty).expect("closes"),
    );
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.printed();
    assert!(
        print.contains("  pub record R (x : Type 0) : Type 0 where\n"),
        "{print}"
    );
    assert!(!print.contains("reads back as another"), "{print}");
}

impl Citing {
    /// `mod _ (name : Type 1) where`, or `{name : Type 1}`: the variable, and the block.
    fn block_over(
        &mut self,
        name: &str,
        kind: BinderKind,
    ) -> (Var<'static>, crate::build::Module<'static>) {
        let mut header = self.h.b.module_group(&[]);
        let name = Var::given(&mut self.h.names, &nm(name), BY, AT).expect("a name");
        let ty = header.universe(Level::num(1), AT);
        let param = Bind::Named { name, kind, ty };
        let block = header.module_header(vec![param], AT).expect("a header");
        (name, block)
    }

    /// `keep : v₀ → … → vₙ → vₙ`, `keep = λ x₀ … xₙ. xₙ`, under these blocks: a signature that determines each of the variables `vars`, as an implicit one must be.
    fn keep_over(&mut self, under: &[&crate::build::Module<'static>], vars: &[Var<'static>]) {
        self.h.define_under(under, ("keep", false), |h, g| {
            let xs: Vec<_> = (0..vars.len())
                .map(|k| Var::given(&mut h.names, &nm(&format!("x{k}")), BY, AT).expect("a name"))
                .collect();
            let last = *vars.last().expect("one at least");
            let mut ty = g.local(last, AT);
            for v in vars.iter().rev() {
                let dom = g.local(*v, AT);
                ty = arrow(g, dom, ty);
            }
            let body = g.local(*xs.last().expect("one at least"), AT);
            let binders = xs.into_iter().map(LamBind::Name).collect();
            (ty, g.lam(binders, body, AT))
        });
    }
}

/// A `mod _` block is filled once. A host that enters a block again, after a group outside it or under other blocks than before, builds
/// what no text writes: a second header is another block. The session refuses each of them, as malformed, in words that
/// say what to do. A block inside the block may be left and the outer one gone on with; a `mutual` block of no member, which a text's fixity lines alone make, leaves no block; and a second block of
/// the same shape, with the first part's names applied to its variable, is a text's way to say it, and its print reads back.
#[test]
fn a_block_is_filled_once() {
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    let over = |c: &mut Citing, name: &str| {
        let mut header = c.h.b.module_group(&[]);
        let name = Var::given(&mut c.h.names, &nm(name), BY, AT).expect("a name");
        let (kind, ty) = (BinderKind::Explicit, header.global(nat, AT));
        let block = header.module_header(vec![Bind::Named { name, kind, ty }], AT);
        (name, block.expect("a header"))
    };
    let ((a, outer), (_, inner), (b, second)) =
        (over(&mut c, "a"), over(&mut c, "i"), over(&mut c, "b"));
    let ((_, third), (_, fourth)) = (over(&mut c, "d"), over(&mut c, "e"));
    let first = (c.h).define_under(&[&outer], ("first", false), |_, g| {
        (g.global(nat, AT), g.local(a, AT))
    });
    // (a block inside it is entered and left: the outer one still stands open)
    (c.h).define_under(&[&outer, &inner], ("within", false), |_, g| {
        (g.global(nat, AT), g.global(first, AT))
    });
    (c.h).define_under(&[&outer], ("on", false), |_, g| {
        (g.global(nat, AT), g.global(first, AT))
    });
    // (a `mutual` block of no member says nowhere which blocks it stands in)
    let empty = crate::build::mutual(&[], Vec::new(), false).expect("closes");
    assert!(c.h.entry.submit(&c.h.names, &empty).refused.is_none());
    (c.h).define_under(&[&outer], ("further", false), |_, g| {
        (g.global(nat, AT), g.global(first, AT))
    });
    c.h.define(("mid", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let refused = |c: &mut Citing, name: &str, under: &[&crate::build::Module<'static>]| {
        let mut g = c.h.b.group(&[], under);
        let (ty, body) = (g.global(nat, AT), g.constructor_ref(vec![zero], AT));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let declared = c.h.names.given(&nm(name), BY, AT).expect("a name");
        let out = (c.h.entry).submit(&c.h.names, &g.function(declared, ty).expect("closes"));
        let refusal = out.refused.expect("refused").message.to_string();
        let words = format!(
            "`{name}` enters a `mod _` block again, after a group outside that block or under other blocks than before; in a text the groups of a block stand together under its header: submit the groups of one block one after another, or make a second block with `module_group` and `module_header` and apply the first part's names to the second block's variables"
        );
        assert!(refusal.contains(&words), "{refusal}");
        assert_eq!(out.reports[0].status, Status::Rejected);
    };
    refused(&mut c, "again", &[&outer]);
    refused(&mut c, "inside-again", &[&outer, &inner]);
    // (The text's way. Its header was made before any group was submitted: a block counts as entered from the first group that is given it, not from `module_header`.)
    (c.h).define_under(&[&second], ("anew", false), |_, g| {
        let (head, at) = (g.global(first, AT), g.local(b, AT));
        (g.global(nat, AT), g.app(head, Argument::Explicit(at), AT))
    });
    // (left and entered in one step: under another block than before, and without the block that it stood in)
    refused(&mut c, "under-another", &[&third, &second]);
    (c.h).define_under(&[&third, &fourth], ("deep", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    refused(&mut c, "without-its-outer", &[&fourth]);
    let print = c.h.entry.printed();
    for line in [
        "-- `again` is left out of this print (no verdict changes): it enters a `mod _` block again\n",
        "-- `inside-again` is left out of this print (no verdict changes): it enters a `mod _` block again\n",
        "-- `under-another` is left out of this print (no verdict changes): it enters a `mod _` block again\n",
        "-- `without-its-outer` is left out of this print (no verdict changes): it enters a `mod _` block again\n",
        "mod _ (b : Nat.ℕ) where\n  abbrev pub anew : Nat.ℕ\n  anew = first b\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// Two arms of the rule that a `mod _` block is filled once. Each module of an entry has a text of its own, so after `Entry::next_module` a block
/// that the module before has left may be listed again. And `RecordingSession`, which elaborates nothing and which a front end's own tests run against, refuses what the real session refuses.
#[test]
fn the_next_module_begins_anew_and_the_recording_session_fills_a_block_once_too() {
    use crate::session::entry::{Session, testing::RecordingSession};
    type Block = crate::build::Module<'static>;
    fn built(
        b: &mut Builder<'static>,
        names: &mut NameTable<'static, 'static>,
        name: &str,
        under: &[&Block],
    ) -> Built<'static> {
        let mut g = b.group(&[], under);
        let (ty, body) = (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        g.function(names.given(&nm(name), BY, AT).expect("a name"), ty)
            .expect("closes")
    }
    let again = "enters a `mod _` block again";
    // the real session
    let mut c = Citing::of(&[]);
    let block =
        c.h.b
            .module_group(&[])
            .module_header(Vec::new(), AT)
            .expect("a header");
    for (name, under, refused) in [
        ("f", vec![&block], false),
        ("o", vec![], false),
        ("g", vec![&block], true),
    ] {
        let group = built(&mut c.h.b, &mut c.h.names, name, &under);
        let out = c.h.entry.submit(&c.h.names, &group);
        assert_eq!(
            out.refused
                .is_some_and(|r| r.message.to_string().contains(again)),
            refused,
            "{name}"
        );
    }
    c.h.entry.next_module("Next").expect("it begins");
    let group = built(&mut c.h.b, &mut c.h.names, "h", &[&block]);
    let out = c.h.entry.submit(&c.h.names, &group);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert_eq!(
        out.reports[0].status,
        Status::Admitted,
        "{:?}",
        out.reports[0].errors
    );
    // the recording one
    let mut fake = RecordingSession::on_stack(antt_terms::StackBudget::UNLIMITED);
    let (mut b, mut names) = (fake.builder(), NameTable::unbranded(""));
    let block = b
        .module_group(&[])
        .module_header(Vec::new(), AT)
        .expect("a header");
    for (name, under, refused) in [
        ("f", vec![&block], false),
        ("o", vec![], false),
        ("g", vec![&block], true),
    ] {
        let group = built(&mut b, &mut names, name, &under);
        let out = Session::submit(&mut fake, &names, &group);
        assert_eq!(
            out.refused
                .is_some_and(|r| r.message.to_string().contains(again)),
            refused,
            "{name}"
        );
    }
}

/// Two data types of one module share a constructor's name. One of the two that is cited alone is written behind its type: bare, a reader would find both. Above
/// the second type's declaration a reader finds the first one's alone, and the name stays bare.
#[test]
fn one_of_the_modules_own_constructors_that_share_a_name_is_written_behind_its_type() {
    let mut c = Citing::of(&[]);
    let (l, l_nil) = c.data_with_nil("L");
    c.h.define(("early", false), |_, g| {
        (g.global(l, AT), g.constructor_ref(vec![l_nil], AT))
    });
    let (f, nil) = c.data_with_nil("F");
    c.h.define(("late", false), |_, g| {
        (g.global(l, AT), g.constructor_ref(vec![l_nil], AT))
    });
    c.h.define(("one", false), |_, g| {
        (g.global(f, AT), g.constructor_ref(vec![nil], AT))
    });
    // in a case of an `elim`
    c.h.define(("case", false), |_, g| {
        let case = crate::build::Case {
            con: PatHead::Con(vec![nil]),
            at: AT,
            pats: Vec::new(),
            body: g.constructor_ref(vec![nil], AT),
        };
        let of = g.constructor_ref(vec![nil], AT);
        (
            g.global(f, AT),
            g.elim(Some(of), Vec::new(), vec![case], AT),
        )
    });
    // in a clause's pattern: `same : F → F`, `same F.nil = F.nil`
    let mut g = c.h.b.group(&[], &[]);
    let (dom, cod) = (g.global(f, AT), g.global(f, AT));
    let ty = arrow(&mut g, dom, cod);
    let at_nil = g.pat_con(PatHead::Con(vec![nil]), Vec::new(), AT);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(at_nil)],
        head_parts: vec![AT],
    };
    let body = g.constructor_ref(vec![nil], AT);
    g.clause(lhs, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("same"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.printed();
    for line in [
        "early = nil\n",
        "late = L.nil\n",
        "one = F.nil\n",
        "case = elim F.nil [ F.nil ↦ F.nil ]\n",
        "same F.nil = F.nil\n",
    ] {
        assert!(print.contains(line), "no {line:?} in\n{print}");
    }
}

/// So is one that is spelled like a definition derived for its type, and that definition is written with its prime.
#[test]
fn a_derived_definition_that_gave_way_is_written_with_its_prime() {
    const TEXT: &str = "data L : Type 0 where\n  Below : L\n\ndata F : Type 0 where\n  Below : F\n\none : F\none = F.Below\n\n\
                        memo : F → Type 0\nmemo = F.Below' λ _. L\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, TEXT, stack, None, false).expect("it is driven");
    assert_eq!(first.print.text, TEXT);
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
}

/// So is one whose name is hidden by a name that cannot be respelled: a constructor of the type that is being declared, or a block's implicit parameter.
#[test]
fn an_own_constructor_that_is_hidden_for_good_is_written_behind_its_type() {
    const TEXT: &str = "data A : Type 0 where\n  nil : A\n  one : A\n\ndata P : A → Type 0 where\n  p : (x : A) → P x\n\n\
                        data C : Type 0 where\n  nil : C\n  k : P A.nil → C\n\nmod _ {one : Type 0} where\n  y : one → A\n  y v = A.one\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, TEXT, stack, None, false).expect("it is driven");
    assert_eq!(first.print.text, TEXT);
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
}

/// Only the module's own constructors are written behind their type. One of a module beneath, which a child passes on while it keeps the type to itself, is written by the
/// child's name, though the module has a constructor of that name too: no path leads to its type.
#[test]
fn a_constructor_of_a_module_beneath_is_not_written_behind_its_type() {
    const DEEP: &str = "pub data F : Type 0 where\n  nil : F\n";
    const SUB: &str = "mod Deep\nfrom Main.Sub.Deep use F\npub from Main.Sub.Deep use nil\n\npub data U : Type 0 where\n  u : U\n\npub k : F → U\nk x = u\n";
    let mut c = Citing::over("", &[("Main.Sub", SUB)], &[("Main.Sub.Deep", DEEP)]);
    c.headed(&["Sub"], &[]);
    let [u, k, nil] = ["U", "k", "nil"].map(|name| c.item("Main.Sub", name));
    c.data_with_nil("L");
    c.h.define(("one", false), |_, g| {
        let (head, arg) = (g.global(k, AT), g.constructor_ref(vec![nil], AT));
        (g.global(u, AT), g.app(head, Argument::Explicit(arg), AT))
    });
    let print = c.printed();
    assert!(print.contains("one = Sub'.k Sub'.nil\n"), "{print}");
}

impl Citing {
    /// `data ty : Type 0 where nil : ty`: the type, and the constructor.
    fn data_with_nil(&mut self, ty: &str) -> (GlobalId, GlobalId) {
        let mut g = self.h.b.group(&[], &[]);
        let [d, nil] = [ty, "nil"].map(|n| self.h.names.given(&nm(n), BY, AT).expect("a name"));
        let of = g.sibling(d, AT);
        g.constructor_decl(&[nil], of);
        let u = g.universe(Level::num(0), AT);
        let built = g.data(d, Vec::new(), u).expect("closes");
        let out = self.h.entry.submit(&self.h.names, &built);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        (out.minted[0].1, out.minted[1].1)
    }
}

/// A rule set that a host builds shares its name with no other declaration of the module, in either order: the kernel, which sees to that for all else, holds no set.
#[test]
fn a_built_ruleset_has_a_name_of_its_own() {
    let mut h = Host::over("");
    let define = |h: &mut Host, name| {
        h.define((name, false), |_, g| {
            (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
        })
    };
    let t = define(&mut h, "T");
    let set = |h: &mut Host, name: &str| {
        let mut g = h.b.group(&[], &[]);
        let list = g.global(t, AT);
        let name = h.names.given(&nm(name), BY, AT).expect("a name");
        let built = g.ruleset(name, list).expect("closes");
        h.entry.submit(&h.names, &built).reports[0].errors.len()
    };
    assert_eq!(
        ["a", "a", "T", "b"].map(|name| set(&mut h, name)),
        [0, 1, 1, 0]
    );
    let mut g = h.b.group(&[], &[]);
    let [of, is] = [1, 0].map(|l| g.universe(Level::num(l), AT));
    g.clause(Lhs::Alias, is, Vec::new(), AT);
    let name = h.names.given(&nm("b"), BY, AT).expect("a name");
    let out = (h.entry).submit(&h.names, &g.function(name, of).expect("closes"));
    assert!(
        out.reports[0].errors[0]
            .words()
            .contains("already declared")
    );
}

/// Two levels of one name, a second or misplaced fixity, a header's stray level and a private header are refused.
#[test]
fn levels_fixities_and_marks_that_no_text_can_have_are_refused() {
    let mut h = Host::over("");
    let given = |h: &mut Host, name| h.names.given(&nm(name), BY, AT).expect("a name");
    let fixity = crate::ast::Fixity {
        assoc: crate::cst::Assoc::Left,
        level: 6,
    };
    let mut header = h.b.module_group(&[]);
    let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
    let param = Bind::Named {
        name: a,
        kind: BinderKind::Explicit,
        ty: header.universe(Level::param(0), AT),
    };
    let block = header.module_header(vec![param], AT).expect("closes");
    for (wrong, said) in [
        ("nothing", None),
        ("levels", Some("two level parameters")),
        ("another name", Some("the fixity of")),
        ("twice", Some("the fixity of")),
        ("header", Some("the header of")),
    ] {
        let [l, m, f, other] = ["l", "m", "◌+◌", "◌+◌"].map(|name| given(&mut h, name));
        let again = given(&mut h, "l");
        let mut g = match wrong {
            "levels" => h.b.group(&[l, again], &[]),
            "header" => h.b.group(&[l], &[&block]),
            _ => h.b.group(&[l, m], &[]),
        };
        g.fixity(if wrong == "another name" { other } else { f }, fixity);
        if wrong == "twice" {
            g.fixity(f, fixity);
        }
        let [of, is] = [1, 0].map(|l| g.universe(Level::num(l), AT));
        g.clause(Lhs::Alias, is, Vec::new(), AT);
        let out = (h.entry).submit(&h.names, &g.function(f, of).expect("closes"));
        let refused = out.refused.map(|r| r.message.finding());
        assert_eq!(refused.is_some(), said.is_some(), "{wrong}");
        assert!(
            refused.zip(said).is_none_or(|(r, s)| r.contains(s)),
            "{wrong}"
        );
    }
    let mut header = h.b.module_group(&[]);
    header.set_private();
    assert!(header.module_header(Vec::new(), AT).is_err());
}

/// A host builds a bundle and unfolds by it. It may not put it into a term, nor leave it empty.
#[test]
fn a_built_bundle_is_printed_as_its_line() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        g.set_abstract();
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let bundle = |h: &mut Host, name: &str, listed: Option<GlobalId>| {
        let mut g = h.b.group(&[], &[]);
        listed.into_iter().for_each(|it| g.unfold(it, AT));
        let name = h.names.given(&nm(name), BY, AT).expect("a name");
        (h.entry).submit(&h.names, &g.bundle(name, AT).expect("closes"))
    };
    let k = bundle(&mut h, "K", Some(t)).minted[0].1;
    h.define(("x", false), |h, g| {
        let unit = g.global(h.entry.prelude().named("⊥")[0].global, AT);
        g.set_abstract();
        g.unfold(k, AT);
        (g.global(t, AT), unit)
    });
    let mut g = h.b.group(&[], &[]);
    let (ty, body) = (g.universe(Level::num(0), AT), g.global(k, AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("y"), BY, AT).expect("a name");
    let in_a_term = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
    let said = in_a_term.refused.expect("refused").message.to_string();
    assert!(
        said.starts_with("`K` names definitions to unfold"),
        "{said}"
    );
    assert!(bundle(&mut h, "none", None).refused.is_some());
    let print = h.entry.printed().text;
    assert!(print.contains("\npub unfolding K = (T)\n"), "{print}");
}

/// A `ruleset`'s list is one item of the grammar, so a lone entry under the mark `←` stands in parentheses.
#[test]
fn a_rulesets_lone_entry_under_the_mark_stands_in_parentheses() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let mut g = h.b.group(&[], &[]);
    let entry = g.global(t, AT);
    let list = g.back(entry, AT);
    let name = h.names.given(&nm("rules"), BY, AT).expect("a name");
    h.entry
        .submit(&h.names, &g.ruleset(name, list).expect("closes"));
    let print = h.entry.printed();
    assert!(
        print.text.contains("pub ruleset rules = (← T)\n"),
        "{}",
        print.text
    );
    let stack = antt_terms::StackBudget::UNLIMITED;
    assert!(
        crate::parse_file(&print.text, stack).is_ok(),
        "{}",
        print.text
    );
}

/// A `where`-function sees itself and the ones before it, so a variable of its patterns may be spelled like a later one, and keeps its name.
#[test]
fn a_pattern_may_bind_the_name_of_a_later_where_function() {
    const TEXT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → ℕ\nf n = first n\n  where\n    \
                        first : ℕ → ℕ\n    first d = d\n\n    d : ℕ\n    d = zero\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, TEXT, stack, None, false).expect("it is driven");
    assert_eq!(first.print.text, TEXT);
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
}

/// An axiom is printed as it is written, alone and in a block, and the print reads back; so too where the group was built again through the
/// builder, with generated binders.
#[test]
fn an_axiom_is_printed_as_it_is_written() {
    const TEXT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\naxiom pub a {ℓ} : (A : Type ℓ) → A → ℕ\n\naxiom b : ℕ\n\n\
                        mod _ (n : ℕ) where\n  axiom c : ℕ → ℕ\n\nuses : ℕ\nuses = a ℕ b\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, TEXT, stack, None, false).expect("it is driven");
    assert_eq!(first.print.text, TEXT);
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
    let axioms = (first.statuses.iter()).filter(|(_, status)| *status == Status::Axiom);
    assert_eq!(axioms.count(), 3, "{:?}", first.statuses);
    let twin = super::entry::printed(path, TEXT, stack, None, true).expect("it is driven");
    assert_eq!(twin.statuses, first.statuses);
    assert_eq!(reads_back(path, &twin, false, stack, None), Ok(()));
}

// ------------------------------------------------------------------------------- the bytes of a print

/// What is declared under a generated name is in no module's table, and the print does not call it `pub`.
#[test]
fn a_generated_declaration_is_not_marked_pub() {
    let mut h = Host::over("");
    for generated in [false, true] {
        h.define(("h", generated), |_, g| {
            (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
        });
    }
    assert_eq!(
        h.printed().text,
        "abbrev pub h : Type 1\nh = Type 0\n\nabbrev h' : Type 1\nh' = Type 0\n"
    );
}

/// `f = λ x. x (x (… x))`, so many calls deep, submitted to an entry on a thread with so much stack. It is made by a builder that no stack
/// bounds: the entry's own allows one level for each 4 KiB of its stack. Returns whether the session took the group, and the print.
fn a_nest(calls: usize, stack_bytes: usize) -> (bool, Printed) {
    let nest = move || {
        let stack = antt_terms::StackBudget::at_thread_entry(stack_bytes);
        let opts = CheckOptions::on(stack);
        let mut entry = Entry::open("Main", &[], &mut NoModules, opts).expect("opens");
        entry.prints();
        let mut names = NameTable::unbranded("");
        let unbounded = antt_terms::StackBudget::UNLIMITED;
        let mut b = Builder::nth(unbounded, 0, entry.identity().clone());
        let mut g = b.group(&[], &[]);
        // (a signature that is refused, so that nothing goes down the body but the session's check and the print)
        let (f, a) = (g.universe(Level::num(0), AT), g.universe(Level::num(0), AT));
        let ty = g.app(f, Argument::Explicit(a), AT);
        let x = Var::given(&mut names, &nm("x"), BY, AT).expect("a name");
        let mut body = g.local(x, AT);
        for _ in 0..calls {
            let f = g.local(x, AT);
            body = g.app(f, Argument::Explicit(body), AT);
        }
        let body = g.lam(vec![LamBind::Name(x)], body, AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = names.given(&nm("f"), BY, AT).expect("a name");
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        (out.refused.is_none(), entry.printed())
    };
    let thread = std::thread::Builder::new().stack_size(stack_bytes);
    thread.spawn(nest).expect("spawns").join().expect("ends")
}

/// Whether a group nests too deeply to print hangs on the group and not on the stack: it is counted.
#[test]
fn how_deep_a_print_goes_hangs_on_the_group_alone() {
    const LEFT_OUT: &str =
        "-- `f` is left out of this print (no verdict changes): it nests too deeply to print\n";
    for (calls, whole) in [(99_000, true), (101_000, false)] {
        let (small, large) = (a_nest(calls, 256 << 20), a_nest(calls, 1 << 30));
        assert!(small == large, "{calls} calls deep");
        let (taken, print) = small;
        assert!(taken, "{calls} calls deep");
        assert_eq!(print.incomplete, !whole, "{calls} calls deep");
        assert_eq!(print.text == LEFT_OUT, !whole, "{calls} calls deep");
    }
}

/// Where the stack runs out before a bound of the print's own is met, the print says that, and not that the group is at fault: in the
/// walk, and in the session's check, which takes less of the stack a level. (No depth is pinned, since frames change with the toolchain:
/// nests are tried that are each half as deep again as the last.)
#[test]
fn a_print_that_the_stack_cuts_short_says_so() {
    const LEFT_OUT: &str = "-- `f` is left out of this print (no verdict changes): the stack ran out on this run, which is no \
                            fault of the group; a run with more stack may print it\n";
    let (mut calls, mut in_the_walk, mut in_the_check) = (1_000, false, false);
    while calls < 1_000_000 {
        let (taken, print) = a_nest(calls, 4 << 20);
        assert_eq!(
            print.incomplete,
            print.text == LEFT_OUT,
            "{calls} calls deep"
        );
        assert!(taken || print.incomplete, "{calls} calls deep");
        in_the_walk |= taken && print.incomplete;
        in_the_check |= !taken;
        calls += calls / 2;
    }
    assert!(in_the_walk && in_the_check, "{in_the_walk} {in_the_check}");
}

/// A group that a builder of another entry made leaves a line too.
#[test]
fn a_group_of_another_entry_leaves_a_line() {
    let (mut h, mut other) = (Host::over(""), Host::over(""));
    let mut g = other.b.group(&[], &[]);
    let (ty, body) = (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    let out = h
        .entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_some());
    let print = h.entry.printed();
    assert_eq!(
        print.text,
        "-- a group is left out of this print (no verdict changes): a builder of another entry made it\n"
    );
    assert!(print.incomplete);
}

/// The plug-in of the root `S`, for the tests of [`print_modules`]'s bytes. `S.Nat`, `S.La` and `S.Lb` are texts; the last two each have a
/// data type with the constructors `nil` and `◌∙◌`, and `S.Lb` a definition named `*`. `S.Built` is filled: it has two children,
/// `use` lines that bring an operator, both `nil`s under the name `empty`, both `◌∙◌` and the `*` (each of which a text writes in a list, as any item),
/// and below them an operator's application, a
/// record, and a declaration under a generated name that uses what is shared. `S.Second` is filled too, and cites `S.Built`.
#[derive(Clone, Copy, Default)]
struct Shelf {
    /// it gives every module's children in the other order
    turned: bool,
    /// it stops the fill of `S.Built` after the first group
    stops: bool,
}

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n";
const LA: &str = "infixr 5 ◌∙◌\npub data A : Type 0 where\n  nil : A\n  ◌∙◌ : A → A → A\n";
const LB: &str =
    "infixr 5 ◌∙◌\npub data B : Type 0 where\n  nil : B\n  ◌∙◌ : B → B → B\n\npub * : B\n* = nil\n";

impl Plugin for Shelf {
    fn root(&self) -> &str {
        "S"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let child = |name: &str, public| Child {
            name: name.to_string(),
            public,
        };
        let mut children = match name {
            "S" => ["Nat", "La", "Lb", "Built", "Second"]
                .map(|c| child(c, true))
                .to_vec(),
            "S.Built" => vec![child("Alpha", false), child("Zed", true)],
            _ => Vec::new(),
        };
        if self.turned {
            children.reverse();
        }
        Some(children)
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let line = |path: &str, rename: Option<&str>| UseLine {
            applied: Default::default(),
            path: path.to_string(),
            rename: rename.map(nm),
            public: false,
            unfoldable: false,
            at: AT,
            form: None,
        };
        let built = |imports: &[&str], uses: Vec<UseLine>| BuiltModule {
            stretches: Vec::new(),
            uses: uses.into_iter().map(super::stated_use).collect(),
            imports: (imports.iter())
                .map(|module| crate::plugin::BuiltImport {
                    module: module.to_string(),
                    at: crate::span::Handle(1).into(),
                })
                .collect(),
            ..BuiltModule::default()
        };
        Ok(PluginModule {
            built: match name {
                "S.Built" => Some(built(
                    &["S.Nat", "S.La", "S.Lb"],
                    vec![
                        line("S.Nat.ℕ", None),
                        line("S.Nat.zero", None),
                        line("S.Nat.suc", None),
                        line("S.Nat.◌+◌", None),
                        line("S.La.A", None),
                        line("S.La.nil", Some("empty")),
                        line("S.Lb.nil", Some("empty")),
                        line("S.La.◌∙◌", None),
                        line("S.Lb.◌∙◌", None),
                        line("S.Lb.*", None),
                    ],
                )),
                "S.Second" => Some(built(&["S.Built", "S.Nat"], Vec::new())),
                // (texts: [`Shelf::resolver`])
                "S.Nat" | "S.La" | "S.Lb" | "S.Built.Alpha" | "S.Built.Zed" => None,
                _ => return Err(format!("no module `{name}`")),
            },
            syntax: Vec::new(),
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        cx.term(at.body)
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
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
        let nat = one(&mut m, "S.Nat", "ℕ");
        if name == "S.Second" {
            // again : ℕ, again = two
            let mut g = b.group(&[], &[]);
            let (ty, body) = (
                g.global(nat, AT),
                g.global(one(&mut m, "S.Built", "two"), AT),
            );
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let again = names.given(&nm("again"), BY, AT)?;
            m.submit(&names, &g.function(again, ty).expect("closes"));
            return Ok(());
        }
        // two : ℕ, two = suc zero + suc zero
        let [zero, suc, plus] = ["zero", "suc", "◌+◌"].map(|name| one(&mut m, "S.Nat", name));
        let mut g = b.group(&[], &[]);
        let [l, r] = [(); 2].map(|()| {
            let (f, a) = (
                g.constructor_ref(vec![suc], AT),
                g.constructor_ref(vec![zero], AT),
            );
            g.app(f, Argument::Explicit(a), AT)
        });
        let body = g.op_app(OpHead::Global(plus), vec![AT], vec![Some(l), Some(r)], AT);
        let ty = g.global(nat, AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let two = names.given(&nm("two"), BY, AT)?;
        m.submit(&names, &g.function(two, ty).expect("closes"));
        if self.stops {
            return Err(Refusal::new(AT, "the host has had enough"));
        }
        // record Pair : Type 0 where fst : ℕ, snd : ℕ
        let mut g = b.group(&[], &[]);
        for field in ["fst", "snd"] {
            let (field, ty) = (names.given(&nm(field), BY, AT)?, g.global(nat, AT));
            g.field_decl(Var::of(&names, field), ty, None);
        }
        let (pair, ty) = (
            names.given(&nm("Pair"), BY, AT)?,
            g.universe(Level::num(0), AT),
        );
        m.submit(&names, &g.record(pair, Vec::new(), ty).expect("closes"));
        // aux : A, aux = (empty ∙ empty) ∙ empty, under a generated name: the candidates as the module's own table has them
        let own = m.exports();
        let [empty, dot] = ["empty", "◌∙◌"].map(|name| -> Vec<GlobalId> {
            let shared = own.names.iter().filter(|row| row.spelling == name);
            shared.map(|row| row.global).collect()
        });
        assert_eq!((empty.len(), dot.len()), (2, 2));
        let mut g = b.group(&[], &[]);
        let [x, y, z] = [(); 3].map(|()| Some(g.constructor_ref(empty.clone(), AT)));
        let left = g.op_app(OpHead::Con(dot.clone()), vec![AT], vec![x, y], AT);
        let body = g.op_app(OpHead::Con(dot), vec![AT], vec![Some(left), z], AT);
        let ty = g.global(one(&mut m, "S.La", "A"), AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let aux = names.generated(&nm("aux"), BY, AT)?;
        let aux = m
            .submit(&names, &g.function(aux, ty).expect("closes"))
            .generated[0]
            .1;
        // e : A, e = aux
        let mut g = b.group(&[], &[]);
        let (ty, body) = (g.global(one(&mut m, "S.La", "A"), AT), g.global(aux, AT));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let e = names.given(&nm("e"), BY, AT)?;
        m.submit(&names, &g.function(e, ty).expect("closes"));
        Ok(())
    }
}

impl Shelf {
    fn resolver(self) -> WithPlugins<'static> {
        let texts = [
            ("S.Nat", NAT),
            ("S.La", LA),
            ("S.Lb", LB),
            ("S.Built.Alpha", ""),
            ("S.Built.Zed", ""),
        ];
        let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
        let plugins = Plugins::new(vec![Arc::new(self)]).expect("one");
        let inner = Box::new(MemoryModules(Map::from_iter(texts)));
        WithPlugins::new(inner, plugins).expect("each root is a library")
    }

    /// The prints of `names`, all of whose declarations are admitted, and none of which stopped unless the plug-in stops.
    fn prints(self, names: &[&str], opts: CheckOptions) -> Vec<(String, Printed)> {
        let names: Vec<String> = names.iter().map(|name| name.to_string()).collect();
        let printed = print_modules(&names, &mut self.resolver(), opts).expect("it opens");
        for name in &names {
            let m = printed.checked.module(name).expect("reported");
            let wrong = (m.decls.iter()).find(|d| d.status != Status::Admitted);
            assert!(wrong.is_none(), "{name}: {:?}", wrong.map(|d| &d.errors));
            let stopped = m.stopped.as_ref().map(|e| e.message.finding());
            let stops = self.stops && name == "S.Built";
            assert_eq!(stopped.is_some(), stops, "{name}: {stopped:?}");
        }
        // (by the road that a host takes, the net has nothing to say of these either)
        for (name, print) in printed.prints.iter().filter(|_| !self.stops) {
            assert_eq!(print.read_otherwise, Vec::new(), "{name}:\n{}", print.text);
        }
        printed.prints
    }
}

const BUILT: &str = "mod Alpha\npub mod Zed\nfrom S.Nat use ℕ, zero, suc, ◌+◌\nfrom S.La use A\nfrom S.La use nil as empty\nfrom S.Lb use nil as empty\nfrom S.La use ◌∙◌\nfrom S.Lb use ◌∙◌, «*»\n\n\
                     abbrev pub two : ℕ\ntwo = suc zero + suc zero\n";

/// One built module has one print, to the byte and to the place: with no cache, over an empty one, over a full one, after a check;
/// in whatever order the modules are named, and so loaded; in whatever order the host gives a module's children; and however many
/// threads read the cache.
#[test]
fn one_built_module_has_one_print() {
    antt_terms::with_large_stack(|stack| {
        let dir = std::env::temp_dir().join(format!("antt-one-print-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let cached = |threads| CheckOptions {
            cache: Some(Cache {
                dir: dir.clone(),
                threads,
            }),
            ..CheckOptions::on(stack)
        };
        let (shelf, forth) = (Shelf::default(), ["S.Built", "S.Second"]);
        let first = shelf.prints(&forth, CheckOptions::on(stack));
        let [(built, print), (second, _)] = &first[..] else {
            panic!("two are filled: {first:?}");
        };
        assert_eq!((built.as_str(), second.as_str()), ("S.Built", "S.Second"));
        assert!(!print.incomplete);
        assert_eq!(
            print.text,
            format!(
                "{BUILT}\npub record Pair : Type 0 where\n  pub fst : ℕ\n  pub snd : ℕ\n\n\
                 abbrev aux : A\naux = (empty ∙ empty) ∙ empty\n\nabbrev pub e : A\ne = aux\n"
            )
        );
        let both: Box<[std::sync::Arc<str>]> = ["S.La.A.nil".into(), "S.Lb.B.nil".into()].into();
        let shared = (print.places.iter()).filter(|p| p.stands == Stands::OneOf(both.clone()));
        // (on the two lines that bring them, at the path and at the name, and at the three uses)
        assert_eq!(shared.count(), 7, "{:?}", print.places);
        // the texts alone
        let (names, opts) = (forth.map(str::to_string), CheckOptions::on(stack));
        let alone = crate::session::print_texts(&names, &mut shelf.resolver(), opts);
        let whole = first.iter().map(|(name, it)| {
            let text = it.text.clone();
            let print = crate::print::Printed {
                text,
                ..Default::default()
            };
            (name.clone(), print)
        });
        assert!(alone.expect("it opens").prints == whole.collect::<Vec<_>>());
        // over an empty cache; over what that left, the imports' files; and after a check, which leaves the two modules' own
        assert!(shelf.prints(&forth, cached(0)) == first);
        assert!(shelf.prints(&forth, cached(0)) == first);
        let roots = forth.map(str::to_string);
        let checked = check_modules(&roots, &mut shelf.resolver(), cached(0)).expect("it opens");
        assert!(
            checked
                .module("S.Built")
                .is_some_and(|m| m.stopped.is_none())
        );
        let file = cached(0).cache.map(|cache| cache.path_of("S.Built"));
        assert!(file.is_some_and(|file| file.exists()));
        assert!(shelf.prints(&forth, cached(0)) == first);
        // with `S.Lb` loaded before `S.La`, the modules named the other way round, and the children given so
        let turned = Shelf {
            turned: true,
            ..shelf
        };
        let back = ["S.Lb", "S.Second", "S.Built"];
        assert!(turned.prints(&back, CheckOptions::on(stack)) == first);
        assert!(turned.prints(&back, cached(4)) == first);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(turned.prints(&back, cached(4)) == first);
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// The print of a module whose plug-in stopped has what was submitted until then, and says that it is not the whole.
#[test]
fn a_print_that_ends_early_says_so() {
    antt_terms::with_large_stack(|stack| {
        let stops = Shelf {
            stops: true,
            ..Shelf::default()
        };
        let prints = stops.prints(&["S.Built"], CheckOptions::on(stack));
        let [(_, print)] = &prints[..] else {
            panic!("one is filled: {prints:?}");
        };
        assert_eq!(
            print.text,
            format!(
                "{BUILT}\n-- the module stopped here, and this print with it: the module's report says why\n"
            )
        );
        assert!(print.incomplete);
    });
}

// ------------------------------------------------------------------------------- the print's own lines

/// A host whose module `Main` states each of `files` as an import. With it: the files, for the reading back.
struct Citing {
    h: Host,
    files: Vec<(String, String)>,
}

const OWN: &str = "-- the `use` lines below are this print's own: the module states none of them\n";

impl Citing {
    fn of(files: &[(&str, &str)]) -> Citing {
        Citing::over("", files, &[])
    }

    /// The same over `text`, stretches of which the host has antt read. `others`: files that are there, and that the module does not state.
    fn over(text: &'static str, files: &[(&str, &str)], others: &[(&str, &str)]) -> Citing {
        let lines: Vec<_> = (files.iter())
            .map(|(module, _)| ImportLine {
                module: module.to_string(),
                at: AT,
            })
            .collect();
        let files: Vec<_> = (files.iter().chain(others))
            .map(|(name, text)| (name.to_string(), text.to_string()))
            .collect();
        let mut resolve = MemoryModules(files.iter().cloned().collect());
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let mut entry = Entry::open("Main", &lines, &mut resolve, opts).expect("opens");
        entry.prints();
        let h = Host {
            b: entry.builder(),
            names: NameTable::unbranded(text),
            entry,
        };
        Citing { h, files }
    }

    /// The module has these children, each `pub`, and states these `use` lines.
    fn headed(&mut self, children: &[&str], uses: &[UseLine]) {
        let available: crate::scope::Available = (self.h.entry.imports().iter())
            .map(|(line, found)| (line.module.clone(), found.clone()))
            .collect();
        let children = children.iter().map(|name| Child {
            name: name.to_string(),
            public: true,
        });
        let loaded = std::sync::Arc::new(crate::scope::with_reasons_in_words(&available));
        let read = (self.h.entry).headed(children.collect(), uses, &loaded);
        read.unwrap_or_else(|refused| panic!("{}", refused.message));
    }

    /// The item that the row `name` of the stated import `module` denotes.
    fn item(&self, module: &str, name: &str) -> GlobalId {
        let rows = self.h.entry.named(module, &nm(name));
        rows.first()
            .unwrap_or_else(|| panic!("{module} has {name}"))
            .global
    }

    /// `name : Type 1`, `name = item`.
    fn cites(&mut self, name: &str, item: GlobalId) {
        self.h.define((name, false), |_, g| {
            (g.universe(Level::num(1), AT), g.global(item, AT))
        });
    }

    /// The print's text, which has been checked as the module `Main` over the same files, and found to have as many declarations, all admitted,
    /// for each of which the kernel holds what it holds for the built one.
    fn printed(mut self) -> String {
        let print = self.h.entry.printed();
        let built = self.h.entry.held_so_far();
        let fin = self.h.entry.finish(&self.h.names);
        let main = ("Main".to_string(), print.text.clone());
        let mut resolve = MemoryModules(self.files.into_iter().chain([main]).collect());
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let checked = check_modules(&["Main".to_string()], &mut resolve, opts).expect("it opens");
        let views = crate::report::library_kernel_views(&checked);
        let read = checked.module("Main").expect("reported");
        let views = (checked.modules.iter().zip(views)).find(|(m, _)| m.name == "Main");
        let names = read.decls.iter().map(|d| d.name.clone());
        let held: Vec<_> = names.zip(views.expect("reported").1).collect();
        let wrong: Vec<_> = (read.stopped.iter())
            .chain(read.decls.iter().flat_map(|d| &d.errors))
            .map(|e| e.message.finding())
            .collect();
        assert_eq!(wrong, Vec::<String>::new(), "{}", print.text);
        assert_eq!(read.decls.len(), fin.report.decls.len(), "{}", print.text);
        assert!(!print.incomplete, "{}", print.text);
        let other = built.iter().zip(&held).find(|(built, read)| built != read);
        assert_eq!(
            other, None,
            "it reads back to something else:\n{}",
            print.text
        );
        // (so the net has nothing to say of it)
        assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
        print.text
    }
}

const LOW: &str = "abbrev pub two : Type 1\ntwo = Type 0\n";

/// An item of another module that no line of the header brings is written behind its module's name, which a line of the print's own brings.
/// The line stands under the stated ones, and a comment tells the two apart.
#[test]
fn what_no_line_brings_gets_a_line_of_the_prints_own() {
    let mut c = Citing::of(&[("lib.Low", LOW)]);
    let two = c.item("lib.Low", "two");
    c.cites("c", two);
    c.cites("d", two);
    assert_eq!(
        c.printed(),
        format!(
            "{OWN}use lib.Low\n\nabbrev pub c : Type 1\nc = Low.two\n\nabbrev pub d : Type 1\nd = Low.two\n"
        )
    );
}

/// The name that a line of the print's own gives a module is one that nothing of the module's own is spelled like, wherever in the module
/// that stands: a declaration after the first citation, a binder, a part of a binder's name that is shaped like an operator's. And two
/// modules whose paths end alike get two names.
#[test]
fn a_modules_name_in_the_print_gives_way_to_the_modules_own_names() {
    // a declaration, below the citation
    let mut c = Citing::of(&[("lib.Low", LOW)]);
    let two = c.item("lib.Low", "two");
    c.cites("c", two);
    c.cites("Low", two);
    let text = c.printed();
    assert!(
        text.starts_with(&format!("{OWN}use lib.Low as Low'\n")),
        "{text}"
    );
    assert!(
        text.contains("c = Low'.two") && text.contains("Low = Low'.two"),
        "{text}"
    );
    // a binder, in another group than the citation; and one of whose name it would be a part
    for binder in ["Low", "Low◌z"] {
        let mut c = Citing::of(&[("lib.Low", LOW)]);
        let two = c.item("lib.Low", "two");
        c.cites("c", two);
        c.h.define(("id", false), |h, g| {
            let x = Var::given(&mut h.names, &nm(binder), BY, AT).expect("a name");
            let (a, b) = (g.universe(Level::num(0), AT), g.universe(Level::num(0), AT));
            let body = g.local(x, AT);
            (arrow(g, a, b), g.lam(vec![LamBind::Name(x)], body, AT))
        });
        let text = c.printed();
        assert!(text.contains("use lib.Low as Low'\n"), "{binder}: {text}");
    }
    // a child of the module
    let mut c = Citing::over("", &[("lib.Low", LOW)], &[("Main.Low", "")]);
    c.headed(&["Low"], &[]);
    let two = c.item("lib.Low", "two");
    c.cites("c", two);
    let text = c.printed();
    assert!(
        text.starts_with(&format!("pub mod Low\n{OWN}use lib.Low as Low'\n")),
        "{text}"
    );
    // a module that a stated line brings
    let mut c = Citing::of(&[("a.Low", LOW), ("b.Low", LOW)]);
    let stated = UseLine {
        applied: Default::default(),
        path: "b.Low".to_string(),
        rename: None,
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    };
    c.headed(&[], &[stated]);
    let (one, other) = (c.item("a.Low", "two"), c.item("b.Low", "two"));
    c.cites("c", other);
    c.cites("d", one);
    let text = c.printed();
    assert!(
        text.starts_with(&format!("use b.Low\n{OWN}use a.Low as Low'\n")),
        "{text}"
    );
    assert!(
        text.contains("c = Low.two") && text.contains("d = Low'.two"),
        "{text}"
    );
    // a spelling that differs in its case is another
    let mut c = Citing::of(&[("lib.Low", LOW)]);
    let two = c.item("lib.Low", "two");
    c.cites("low", two);
    assert!(c.printed().contains("use lib.Low\n"));
    // two modules
    let mut c = Citing::of(&[("a.Low", LOW), ("b.Low", LOW)]);
    let (one, other) = (c.item("a.Low", "two"), c.item("b.Low", "two"));
    c.cites("c", other);
    c.cites("d", one);
    let text = c.printed();
    assert!(
        text.starts_with(&format!("{OWN}use a.Low\nuse b.Low as Low'\n")),
        "{text}"
    );
    assert!(
        text.contains("c = Low'.two") && text.contains("d = Low.two"),
        "{text}"
    );
}

/// An operator of another module that the tree applies is brought bare, with its fixity, and stands in operator form. Not where a part of its
/// name is a name of the module's own: there it is written prefix, behind its module's name.
#[test]
fn an_operator_that_is_applied_is_brought_bare() {
    let sum = |c: &mut Citing, name: &str| {
        let item = |c: &Citing, name: &str| c.item("lib.Nat", name);
        let (nat, zero, plus) = (item(c, "ℕ"), item(c, "zero"), item(c, "◌+◌"));
        c.h.define((name, false), |_, g| {
            let mut z = || Some(g.constructor_ref(vec![zero], AT));
            let (l, m, r) = (z(), z(), z());
            let left = g.op_app(OpHead::Global(plus), vec![AT], vec![l, m], AT);
            let body = g.op_app(OpHead::Global(plus), vec![AT], vec![Some(left), r], AT);
            (g.global(nat, AT), body)
        });
    };
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    sum(&mut c, "three");
    assert_eq!(
        c.printed(),
        format!(
            "{OWN}use lib.Nat\nfrom lib.Nat use ◌+◌\n\nabbrev pub three : Nat.ℕ\nthree = Nat.zero + Nat.zero + Nat.zero\n"
        )
    );
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    sum(&mut c, "+");
    let text = c.printed();
    assert!(!text.contains("from lib.Nat use ◌+◌"), "{text}");
    assert!(
        text.contains("Nat.◌+◌ (Nat.◌+◌ Nat.zero Nat.zero) Nat.zero"),
        "{text}"
    );
}

/// An item that reaches the module through a stated import which passes it on is written through that import, and not by the module that
/// declares it, which the module does not state. A constructor whose type alone is passed on stands behind the type.
#[test]
fn what_a_stated_import_passes_on_is_written_through_it() {
    let front = "pub from lib.Nat use ℕ, ◌+◌\n";
    let mut c = Citing::over("", &[("lib.Front", front)], &[("lib.Nat", NAT)]);
    let nat = c.item("lib.Front", "ℕ");
    // (no row of the stated import denotes the constructor)
    let rows = Vec::from_iter(
        c.h.entry
            .scope_table()
            .all()
            .map(|(g, row)| (row.clone(), g.0)),
    )
    .into_iter();
    let zero = rows
        .filter(|(row, _)| row.name == "zero")
        .map(|(_, k)| GlobalId(k));
    let zero = Vec::from_iter(zero).pop().expect("a constructor");
    c.h.define(("z", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    assert_eq!(
        c.printed(),
        format!("{OWN}use lib.Front\n\nabbrev pub z : Front.ℕ\nz = Front.ℕ.zero\n")
    );
}

/// Stated lines may bring an item and a module under one name. Behind it the item's members are read first. So what a member covers stands by its
/// whole path, and the rest of the module behind the name.
#[test]
fn what_a_member_covers_is_not_written_behind_a_name_that_stated_lines_share() {
    let r = "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub f : U\n\n\
             abbrev pub f : Type 1\nf = Type 0\n\nabbrev pub g : Type 1\ng = Type 0\n";
    let mut c = Citing::of(&[("c.R", r)]);
    let stated = |path: &str| UseLine {
        applied: Default::default(),
        path: path.to_string(),
        rename: None,
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    };
    c.headed(&[], &[stated("c.R"), stated("c.R.R")]);
    let (f, g) = (c.item("c.R", "f"), c.item("c.R", "g"));
    c.cites("covered", f);
    c.cites("free", g);
    // (that it reads back to what was built is asked by `printed`)
    let text = c.printed();
    assert!(
        text.contains("covered = c.R.f") && text.contains("free = R.g"),
        "{text}"
    );
}

/// A whole path reads back where nobody has read the `mod` lines of the modules that it passes, as of an import that is stated by its whole name.
#[test]
fn a_whole_path_reads_back_where_no_line_above_its_module_was_read() {
    let r = "pub record R : Type 1 where\n  pub f : Type 0\n\nabbrev pub f : Type 1\nf = Type 0\n";
    let mut c = Citing::of(&[("a.b.R", r)]);
    let line = |path: &str| UseLine::new(path, None, false, false, AT);
    c.headed(&[], &[line("a.b.R"), line("a.b.R.R")]);
    let f = c.item("a.b.R", "f");
    c.cites("covered", f);
    let text = c.printed();
    assert!(text.ends_with("covered = a.b.R.f\n"), "{text}");
}

/// The member itself is written `Q.nil`, though the module has another type's constructor under that name.
#[test]
fn a_member_that_covers_a_name_is_written_behind_the_shared_name() {
    let m = "pub data A : Type 0 where\n  nil : A\n\npub data B : Type 0 where\n  nil : B\n";
    let mut c = Citing::of(&[("c.M", m)]);
    let as_q = |path: &str| UseLine::new(path, Some(nm("Q")), false, false, AT);
    c.headed(&[], &[as_q("c.M"), as_q("c.M.A")]);
    let (a, nil) = (c.item("c.M", "A"), c.item("c.M", "nil"));
    c.h.define(("t", false), |_, g| {
        (g.global(a, AT), g.constructor_ref(vec![nil], AT))
    });
    let text = c.printed();
    assert!(text.contains("t = Q.nil"), "{text}");
}

/// The pair may come through a module that passes both on from a private child. No whole path leads to the module's items then, and the shared name does.
#[test]
fn a_module_that_is_passed_on_beside_an_item_of_its_name_is_written_behind_that_name() {
    let face = "mod Defs\npub use lib.F.Defs.E\npub from lib.F.Defs use E\n";
    let defs = "pub mod E\n\nabbrev pub E : Type 1\nE = Type 0\n";
    let e = "abbrev pub x : Type 1\nx = Type 0\n";
    let below = [("lib.F.Defs", defs), ("lib.F.Defs.E", e)];
    let mut c = Citing::over("", &[("lib.F", face)], &below);
    c.headed(&[], &[UseLine::new("lib.F.E", None, false, false, AT)]);
    let mut rows = Vec::from_iter(
        c.h.entry
            .scope_table()
            .all()
            .map(|(g, row)| (row.clone(), g.0)),
    )
    .into_iter();
    let x = rows.find(|(row, _)| row.name == "x").expect("a row").1;
    c.cites("y", GlobalId(x));
    assert_eq!(
        c.printed(),
        "use lib.F.E\nfrom lib.F use E\n\nabbrev pub y : Type 1\ny = E.x\n"
    );
}

/// No path goes down from a stated module through a private `mod` line. What is declared there is written by a row that passes it on: of the stated module, or where a member
/// covers that text, by the module's whole path.
#[test]
fn what_a_private_child_declares_is_written_by_a_row_that_passes_it_on() {
    let face = "mod Defs\npub from lib.F.Defs use x\n";
    let defs = "abbrev pub x : Type 1\nx = Type 0\n";
    let t = "pub data F : Type 0 where\n  x : F\n";
    for (lines, written) in [(&["lib.F"][..], "F.x"), (&["lib.F", "lib.T.F"], "lib.F.x")] {
        let stated = [("lib.F", face), ("lib.T", t)];
        let mut c = Citing::over("", &stated, &[("lib.F.Defs", defs)]);
        let line = |path: &&str| UseLine::new(*path, None, false, false, AT);
        c.headed(&[], &lines.iter().map(line).collect::<Vec<_>>());
        let x = c.item("lib.F", "x");
        c.cites("y", x);
        let text = c.printed();
        assert!(text.ends_with(&format!("y = {written}\n")), "{text}");
    }
}

/// A stated line may bring a module through a row that a type shares. What that module passes on is written behind its name, an operator is brought through it, and no path goes down
/// into the module that declares them, which no line has loaded.
#[test]
fn what_a_module_behind_a_shared_row_passes_on_is_written_through_it() {
    let face = "pub mod Core\npub mod Q0\npub use lib.F.Q0 as Q\npub from lib.F.Core use Q\n";
    let q = "pub from lib.F.Core use x, ◌∙◌\n";
    let core = "pub data Q : Type 0 where\n  q : Q\n\npub x : Q\nx = q\n\ninfixl 6 ◌∙◌\npub ◌∙◌ : Q → Q → Q\na ∙ b = a\n";
    let below = [("lib.F.Q0", q), ("lib.F.Core", core)];
    let mut c = Citing::over("", &[("lib.F", face)], &below);
    let line = |path: &str| UseLine::new(path, None, false, false, AT);
    c.headed(&[], &[line("lib.F"), line("lib.F.Q")]);
    let item = |name: &str| {
        let mut rows = Vec::from_iter(
            c.h.entry
                .scope_table()
                .all()
                .map(|(g, row)| (row.clone(), g.0)),
        )
        .into_iter();
        GlobalId(rows.find(|(row, _)| row.name == name).expect("a row").1)
    };
    let (ty, x, op) = (item("Q"), item("x"), item("◌∙◌"));
    c.h.define(("y", false), |_, g| {
        let both = vec![Some(g.global(x, AT)), Some(g.global(x, AT))];
        (
            g.global(ty, AT),
            g.op_app(OpHead::Global(op), vec![AT], both, AT),
        )
    });
    let text = c.printed();
    let (brought, used) = ("from lib.F.Q use ◌∙◌\n", "y = Q.x ∙ Q.x\n");
    assert!(text.contains(brought) && text.ends_with(used), "{text}");
}

/// Constructors that share a name in a private module are written by the row of the module that passes them on.
#[test]
fn constructors_that_a_private_module_shares_are_written_by_the_row_that_passes_them_on() {
    let core = "pub data A : Type 0 where\n  nil : A\n\npub data C : Type 0 where\n  nil : C\n";
    let face = "mod Core\npub from lib.F.Core use A, nil as empty\n";
    let mut c = Citing::over("", &[("lib.F", face)], &[("lib.F.Core", core)]);
    let both = c.h.entry.named("lib.F", &nm("empty"));
    let both: Vec<_> = both.iter().map(|row| row.global).collect();
    let a = c.item("lib.F", "A");
    c.h.define(("y", false), |_, g| {
        (g.global(a, AT), g.constructor_ref(both, AT))
    });
    let text = c.printed();
    assert!(
        text.contains("use lib.F\n") && text.ends_with("y = F.empty\n"),
        "{text}"
    );
}

/// A name that constructors share goes by the rule for every name: where a member covers the best text for them, or a name hides it that cannot give way, the next is written,
/// and last a whole path, behind `package.` where its first name is hidden too.
#[test]
fn a_shared_name_that_is_covered_or_hidden_is_written_another_way() {
    let core = "pub data A : Type 0 where\n  nil : A\n\npub data C : Type 0 where\n  nil : C\n";
    let face = "mod Core\npub from lib.F.Core use A, C, nil\n";
    let covers = "pub data F : Type 0 where\n  nil : F\n";
    let as_o = UseLine::new("lib.T.F", Some(nm("O")), false, false, AT);
    let as_lib = UseLine::new("lib.T.F", Some(nm("lib")), false, false, AT);
    // the module that has the name; the stated lines; an implicit parameter of a block around the use; what is written
    for (module, lines, hider, written) in [
        (
            "lib.F",
            vec![stated("lib.T.F"), stated("lib.F")],
            "x",
            "lib.F.nil",
        ),
        (
            "lib.F",
            vec![stated("lib.T.F"), stated("lib.F")],
            "lib",
            "package.lib.F.nil",
        ),
        ("lib.F", vec![stated("lib.F")], "F", "lib.F.nil"),
        ("lib.F", vec![stated("lib.F.nil")], "nil", "F.nil"),
        ("lib.O", vec![as_o, stated("lib.O")], "x", "lib.O.nil"),
        ("lib.O", vec![as_lib], "x", "package.lib.O.nil"),
        ("lib.O", vec![stated("lib.O")], "O", "lib.O.nil"),
        ("lib.O", vec![stated("lib.O.nil")], "nil", "lib.O.nil"),
        ("lib.O", vec![stated("lib.O.A.nil")], "x", "lib.O.nil"),
        ("lib.O", vec![], "lib", "package.lib.O.nil"),
    ] {
        let files = [("lib.F", face), ("lib.O", core), ("lib.T", covers)];
        let mut c = Citing::over("", &files, &[("lib.F.Core", core)]);
        c.headed(&[], &lines);
        let both = c.h.entry.named(module, &nm("nil"));
        let both: Vec<_> = both.iter().map(|row| row.global).collect();
        let a = c.item(module, "A");
        let (x, block) = c.block_over(hider, BinderKind::Implicit);
        c.h.define_under(&[&block], ("y", false), |h, g| {
            let v = Var::given(&mut h.names, &nm("v"), BY, AT).expect("a name");
            let (dom, cod) = (g.local(x, AT), g.global(a, AT));
            let body = g.constructor_ref(both, AT);
            (arrow(g, dom, cod), g.lam(vec![LamBind::Name(v)], body, AT))
        });
        let text = c.printed();
        assert!(text.ends_with(&format!("y = λ v. {written}\n")), "{text}");
    }
    // the module's own
    const OWN_TWO: &str = "data A : Type 0 where\n  nil : A\n\ndata C : Type 0 where\n  nil : C\n\nmod _ {nil : Type 0} where\n  y : nil → A\n  y v = Main.nil\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, OWN_TWO, stack, None, false).expect("it is driven");
    assert_eq!(first.print.text, OWN_TWO);
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
}

/// An item that a stated module passes on is written behind that module's name, and by its whole path where a name that cannot give way hides the module's.
#[test]
fn an_item_behind_a_modules_name_that_is_hidden_for_good_is_written_whole() {
    let face = "mod Core\npub from lib.F.Core use two\n";
    for (hider, written) in [("x", "F.two"), ("F", "lib.F.two")] {
        let mut c = Citing::over("", &[("lib.F", face)], &[("lib.F.Core", LOW)]);
        c.headed(&[], &[stated("lib.F")]);
        let two = c.item("lib.F", "two");
        let (x, block) = c.block_over(hider, BinderKind::Implicit);
        c.h.define_under(&[&block], ("y", false), |h, g| {
            let v = Var::given(&mut h.names, &nm("v"), BY, AT).expect("a name");
            let (dom, cod) = (g.local(x, AT), g.universe(Level::num(1), AT));
            let body = g.global(two, AT);
            (arrow(g, dom, cod), g.lam(vec![LamBind::Name(v)], body, AT))
        });
        let text = c.printed();
        assert!(text.ends_with(&format!("y = λ v. {written}\n")), "{text}");
    }
}

/// A call that is the tactic's name alone has the call's type laid at that name, or the tactic's account if it gives one.
#[test]
fn a_bare_call_of_a_tactic_has_a_type_in_the_print() {
    const TEXT: &str = "f : (A : Type 0) → A → A\nf A a = assumption\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, TEXT, stack, None, false).expect("it is driven");
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
    let compared = types_agree(TEXT, &first.print, &first.recorded, true);
    assert!(compared.is_ok(), "{compared:?}");
}

/// A module may have a constructor under the name of ANOTHER constructor of its type, and stated lines may bring that module and the type under one name. Behind
/// that name the type's own constructors are read, so neither constructor is written by the module's row for it.
#[test]
fn a_constructor_is_not_written_by_a_row_that_gives_it_the_name_of_another() {
    let d = "pub data T : Type 0 where\n  a b : T\n";
    let m = "pub from c.D use T.a as b, T.b as a\n";
    let mut c = Citing::of(&[("c.D", d), ("c.M", m)]);
    let stated = |path: &str, rename: Option<&str>| UseLine {
        applied: Default::default(),
        path: path.to_string(),
        rename: rename.map(nm),
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    };
    c.headed(&[], &[stated("c.M", None), stated("c.D.T", Some("M"))]);
    let (t, a, b) = (c.item("c.D", "T"), c.item("c.D", "a"), c.item("c.D", "b"));
    for (name, con) in [("first", a), ("second", b)] {
        c.h.define((name, false), |_, g| {
            (g.global(t, AT), g.constructor_ref(vec![con], AT))
        });
    }
    // (that each reads back to the constructor that was built is asked by `printed`)
    let text = c.printed();
    assert!(
        text.contains("first = D.a") && text.contains("second = D.b"),
        "{text}"
    );
}

/// A header names a module once. So what a module passes on is written behind the name that a stated line gives that module, with no line more.
#[test]
fn a_stated_name_for_a_module_serves_what_the_module_passes_on() {
    let front = "pub from lib.Nat use ℕ\n";
    let mut c = Citing::over("", &[("lib.Front", front)], &[("lib.Nat", NAT)]);
    let stated = UseLine {
        applied: Default::default(),
        path: "lib.Front".to_string(),
        rename: Some(nm("F")),
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    };
    c.headed(&[], &[stated]);
    let nat = c.item("lib.Front", "ℕ");
    c.h.define(("T", false), |_, g| {
        (g.universe(Level::num(0), AT), g.global(nat, AT))
    });
    assert_eq!(
        c.printed(),
        "use lib.Front as F\n\nabbrev pub T : Type 0\nT = F.ℕ\n"
    );
}

/// Two constructors of one module that share a spelling have one whole name. Each is written behind its own type.
#[test]
fn constructors_that_share_a_spelling_are_told_apart_by_their_types() {
    let two = "pub data A : Type 0 where\n  nil : A\n\npub data B : Type 0 where\n  nil : B\n";
    let mut c = Citing::of(&[("lib.Two", two)]);
    let (a, b) = (c.item("lib.Two", "A"), c.item("lib.Two", "B"));
    let nils: Vec<GlobalId> = (c.h.entry.named("lib.Two", &nm("nil")).iter())
        .map(|row| row.global)
        .collect();
    assert_eq!(nils.len(), 2);
    for (name, ty, nil) in [("x", a, nils[0]), ("y", b, nils[1])] {
        c.h.define((name, false), |_, g| {
            (g.global(ty, AT), g.constructor_ref(vec![nil], AT))
        });
    }
    let text = c.printed();
    assert!(
        text.contains("x = Two.A.nil") && text.contains("y = Two.B.nil"),
        "{text}"
    );
}

/// A name that an `open` line brings is a name of the module's own; so is the one name of a module's path, where the module declares it; and a
/// module whose last name needs an escape gets a line like any other.
#[test]
fn a_modules_name_in_the_print_meets_odd_names() {
    // the path is one name, and the module declares that name: the line begins behind `package.`, out of the declaration's reach
    let mut c = Citing::of(&[("Low", LOW)]);
    let two = c.item("Low", "two");
    c.cites("c", two);
    c.cites("Low", two);
    let text = c.printed();
    assert!(
        text.contains("use package.Low as Low'\n") && text.contains("c = Low'.two"),
        "{text}"
    );
    // the path is one name, and nothing else is spelled so
    let mut c = Citing::of(&[("Low", LOW)]);
    let two = c.item("Low", "two");
    c.cites("c", two);
    let text = c.printed();
    assert!(
        text.contains("use Low\n") && text.contains("c = Low.two"),
        "{text}"
    );
    // a last name that a text writes with an escape, primed or not (Rattle's `pub fn __x() {}`)
    for module in ["lib.a__b", "lib.__x"] {
        let mut c = Citing::of(&[(module, LOW)]);
        let two = c.item(module, "two");
        c.cites("c", two);
        let text = c.printed();
        assert!(text.contains(&format!("use {module}\n")), "{text}");
    }
    // two modules of one last name, which has a reserved word before its `_`: the primed name is no operator's, and the print reads back
    let mut c = Citing::of(&[("lib.data_types", LOW), ("more.data_types", LOW)]);
    let (first, second) = (
        c.item("lib.data_types", "two"),
        c.item("more.data_types", "two"),
    );
    c.cites("c", first);
    c.cites("d", second);
    let text = c.printed();
    assert!(text.contains("data_types'"), "{text}");
}

#[test]
fn seventy_modules_of_one_last_name_get_a_line_each() {
    let names: Vec<String> = (0..70).map(|n| format!("lib{n}.Low")).collect();
    let modules: Vec<(&str, &str)> = names.iter().map(|name| (&**name, LOW)).collect();
    let mut c = Citing::of(&modules);
    for (n, name) in names.iter().enumerate() {
        let two = c.item(name, "two");
        c.cites(&format!("c{n}"), two);
    }
    let text = c.printed();
    assert!(text.contains(" as Low'69\n"), "{text}");
}

/// Two modules of one last name that holds a `_` and is shaped like an operator's. The alias stands in marks on the print's own line, since it is one atom. Before a
/// dot it stands bare: a reader looks the first name of a path up among the modules with its marks dropped.
#[test]
fn a_primed_alias_that_holds_an_underscore_stands_in_marks_on_its_line_alone() {
    let mut c = Citing::of(&[("lib.count_down", LOW), ("more.count_down", LOW)]);
    let (first, second) = (
        c.item("lib.count_down", "two"),
        c.item("more.count_down", "two"),
    );
    c.cites("c", first);
    c.cites("d", second);
    let text = c.printed();
    assert!(
        text.contains("use more.count_down as count_down'\n")
            && text.contains("c = count_down.two")
            && text.contains("d = count_down'.two"),
        "{text}"
    );
}

/// `Type 0 → Type 1`, `λ binder. item`.
fn under_a_binder(
    h: &mut Host,
    g: &mut Group<'static>,
    binder: &str,
    item: GlobalId,
) -> (Node, Node) {
    let x = Var::given(&mut h.names, &nm(binder), BY, AT).expect("a name");
    let (a, b) = (g.universe(Level::num(0), AT), g.universe(Level::num(1), AT));
    let body = g.global(item, AT);
    (arrow(g, a, b), g.lam(vec![LamBind::Name(x)], body, AT))
}

/// A variable that is spelled like the first name of a path hides the module, and gives way. An operator's name with those parts hides nothing, and stays.
#[test]
fn a_variable_that_hides_a_modules_name_gives_way() {
    for (module, binder, written) in [
        ("data_types", "data_types", "λ data_types'. data_types.two"),
        ("count_down", "count◌down", "λ count◌down. count_down.two"),
    ] {
        // (the module states the line, so its name for the module cannot give way)
        let path = format!("lib.{module}");
        let mut c = Citing::of(&[(&path, LOW)]);
        c.headed(&[], &[stated(&path)]);
        let two = c.item(&path, "two");
        c.h.define(("f", false), |h, g| under_a_binder(h, g, binder, two));
        let text = c.printed();
        assert!(text.contains(written), "{binder}: {text}");
    }
}

/// Where the print itself chooses the module's name, it chooses one that is free of every name in the module, variables too: there the module's name gives way.
#[test]
fn a_modules_name_that_the_print_chose_gives_way_to_a_variable() {
    let mut c = Citing::of(&[("lib.data_types", LOW)]);
    let two = c.item("lib.data_types", "two");
    c.h.define(("f", false), |h, g| under_a_binder(h, g, "data_types", two));
    let text = c.printed();
    assert!(
        text.contains("use lib.data_types as data_types'\n")
            && text.contains("λ data_types. data_types'.two"),
        "{text}"
    );
}

/// An atom that holds a `_` is one part of an operator's name, `a_b` of `◌a_b◌`. No text may bind a part of an operator in scope, so a variable of that name gives way.
#[test]
fn a_part_of_an_operator_may_hold_an_underscore() {
    let mut h = Host::over("");
    h.define(("◌a_b◌", false), |h, g| {
        let [x, y] = ["x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let [a, b, c] = [(); 3].map(|()| g.universe(Level::num(0), AT));
        let to = arrow(g, b, c);
        let body = g.local(x, AT);
        (
            arrow(g, a, to),
            g.lam(vec![LamBind::Name(x), LamBind::Name(y)], body, AT),
        )
    });
    h.define(("f", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("a_b"), BY, AT).expect("a name");
        let (a, b) = (g.universe(Level::num(0), AT), g.universe(Level::num(0), AT));
        let body = g.local(x, AT);
        (arrow(g, a, b), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    let text = h.printed().text;
    assert!(text.contains("λ a_b'. a_b'"), "{text}");
}

/// What is chosen does not hang on the order in which the items are handed over.
#[test]
fn the_prints_own_lines_do_not_hang_on_the_order_of_what_is_wanted() {
    use crate::print::{Header, Wanted, lines};
    let wanted = |turned: bool| {
        let mut all: Vec<Wanted> = [("a.M", "x"), ("b.M", "y"), ("b.M", "◌+◌"), ("a.M", "◌+◌")]
            .into_iter()
            .zip(0..)
            .map(|((module, rest), k)| Wanted {
                item: GlobalId(k),
                whole: format!("{module}.{rest}").into(),
                place: format!("{module}.{rest}").into(),
                kind: crate::scope::GlobalKind::Def,
                module: module.into(),
                rest: rest.to_string(),
                behind_its_type: false,
                fixity: Some(Fixity {
                    assoc: Assoc::Left,
                    level: 6,
                }),
                applied: rest == "◌+◌",
                in_a_section: false,
                alone_in_a_section: false,
                named: true,
                shared: None,
                looked_up: false,
                instance: false,
            })
            .collect();
        if turned {
            all.reverse();
        }
        all
    };
    let said = |turned: bool| {
        let header = Header {
            stated: &[],
            path: &str::to_string,
            taken: &|name| name == "taken",
            heads_a_whole_name: &|_| false,
            shared: &[],
            means: &|_, _| false,
        };
        let (lines, (mut texts, _)) = lines(wanted(turned), &[], &header);
        let lines: Vec<_> = (lines.iter())
            .map(|l| (l.leaf.path.clone(), l.leaf.rename.clone()))
            .collect();
        texts.sort();
        (lines, texts)
    };
    assert_eq!(said(false), said(true));
    let path = |p: &str, rename: Option<&str>| (p.to_string(), rename.map(nm));
    assert_eq!(
        said(false).0,
        [
            path("a.M", None),
            path("a.M.◌+◌", None),
            path("b.M", Some("M'"))
        ]
    );
}

/// Makes `leaf`, which brings an item, bring it under the name `rename`.
fn rename_item(leaf: &mut crate::session::entry::GuestUse, rename: &str) {
    leaf.brings = crate::session::entry::GuestBrings::Item {
        rename: Some(nm(rename)),
    };
}

/// What a host lends with a stretch of text: the names `using` of `module`, or, if `using` is empty, `module [as alias]`.
fn lent(module: &str, alias: Option<&str>, using: &[&str]) -> GuestScope<'static> {
    let tree = match (alias, using) {
        (None, []) => module.to_string(),
        (Some(alias), []) => format!("{module} as {alias}"),
        (None, names) => format!("{module}.{{{}}}", names.join(", ")),
        (Some(_), _) => unreachable!("a leaf brings the module or a name of it"),
    };
    GuestScope {
        uses: super::leaves(&[&tree]),
        ..GuestScope::default()
    }
}

/// What an author's words take from the scope that their host lent with them is written as the print writes it anywhere: an operator that is applied is brought bare under
/// its own name, whatever the host lent it as, and the rest stands behind its module's name.
#[test]
fn the_names_in_an_authors_words_are_written_as_the_print_writes_them() {
    for (text, lent_as, written) in [
        ("suc  zero + zero", "◌+◌", "Nat.suc Nat.zero + Nat.zero"),
        (
            "suc  zero plus zero",
            "◌plus◌",
            "Nat.suc Nat.zero + Nat.zero",
        ),
    ] {
        let mut c = Citing::over(text, &[("lib.Nat", NAT)], &[]);
        let nat = c.item("lib.Nat", "ℕ");
        let mut scope = lent("lib.Nat", None, &["zero", "suc", "◌+◌"]);
        rename_item(&mut scope.uses[2], lent_as);
        c.h.define(("one", false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
        assert_eq!(
            c.printed(),
            format!(
                "{OWN}use lib.Nat\nfrom lib.Nat use ◌+◌\n\n-- in `one` its author wrote:\n--   {text}\nabbrev pub one : Nat.ℕ\none = {written}\n"
            )
        );
    }
}

/// The plug-in of the root `K`, whose one module `K.Main` exports the syntax `⟦◌⟧` and is filled over a text. It declares `⟦k⟧`, and then
/// `c`, whose body antt reads from the text; for each use of the syntax there it builds the name `⟦k⟧`, which it knows only while it fills.
#[derive(Default)]
struct Brackets {
    built: crate::tests::cells::Cell<Option<GlobalId>>,
    /// the module is filled over [`JOINED`], and declares `◌&◌` too, which it lends as `_and_`; `c` is of the type `Type 1`
    joined: bool,
}

const CLAUSE: &str = "λ _. -- the uses stand below\n  (⟦ k() ⟧,\n   ⟦ k() ⟧)";
const JOINED: &str = "⟦ k() ⟧ and  ◌and◌ ⟦ k() ⟧ ⟦ k() ⟧";

impl Plugin for Brackets {
    fn root(&self) -> &str {
        "K"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let main = Child {
            name: "Main".to_string(),
            public: true,
        };
        Some(if name == "K" { vec![main] } else { Vec::new() })
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "K.Main" => Ok(PluginModule {
                built: Some(BuiltModule {
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                        if self.joined { JOINED } else { CLAUSE },
                        crate::span::Handle(0),
                    )],
                    ..BuiltModule::default()
                }),
                syntax: vec!["⟦◌⟧".to_string()],
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("no module `{name}`")),
        }
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        match self.built.get() {
            Some(k) => Ok(cx.group().global(k, at.body)),
            None => Err(Refusal::new(at.body, "no module is being filled")),
        }
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let mut b = m.builder();
        // ⟦k⟧ : Type 1, ⟦k⟧ = Type 0
        let mut g = b.group(&[], &[]);
        let (ty, body) = (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let k = names.given(&nm("⟦k⟧"), BY, AT)?;
        let k = m.submit(&names, &g.function(k, ty).expect("closes")).minted[0].1;
        // c : Type 0 → Type 1 × Type 1, c = the clause
        let mut scope = GuestScope {
            uses: super::leaves(&["K.Main.{syntax ⟦◌⟧}"]),
            ..GuestScope::default()
        };
        let of = |g: &mut Group<'t>, level| Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.universe(Level::num(level), AT),
            marker: AT,
        };
        if self.joined {
            // _&_ : Type 1 → Type 1 → Type 1, _&_ = λ a b. a; c : Type 1, c = the two uses joined
            let mut g = b.group(&[], &[]);
            let a = Var::generated(&mut names, &nm("a"), BY, AT).expect("a hint");
            let other = Var::generated(&mut names, &nm("b"), BY, AT).expect("a hint");
            let body = g.local(a, AT);
            let body = g.lam(vec![LamBind::Name(a), LamBind::Name(other)], body, AT);
            let (doms, cod) = (
                vec![of(&mut g, 1), of(&mut g, 1)],
                g.universe(Level::num(1), AT),
            );
            let ty = g.pi(doms, cod, AT);
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let and = names.given(&nm("◌&◌"), BY, AT)?;
            let and = m
                .submit(&names, &g.function(and, ty).expect("closes"))
                .minted[0]
                .1;
            let fixity = Fixity {
                assoc: Assoc::Left,
                level: 5,
            };
            (scope.globals).push(crate::scope::Import::lent(&nm("◌and◌"), and, Some(fixity)));
            let mut g = b.group(&[], &[]);
            self.built.set(Some(k));
            let body = m.term(&mut names, &mut g, Span::new(0, JOINED.len()), &scope);
            self.built.set(None);
            let ty = g.universe(Level::num(1), AT);
            g.clause(Lhs::Alias, body?, Vec::new(), AT);
            let c = names.given(&nm("c"), BY, AT)?;
            m.submit(&names, &g.function(c, ty).expect("closes"));
            return Ok(());
        }
        let mut g = b.group(&[], &[]);
        self.built.set(Some(k));
        let body = m.term(&mut names, &mut g, Span::new(0, CLAUSE.len()), &scope);
        self.built.set(None);
        let (dom, both) = (of(&mut g, 0), vec![of(&mut g, 1), of(&mut g, 1)]);
        let cod = g.times(both, AT);
        let ty = g.pi(vec![dom], cod, AT);
        g.clause(Lhs::Alias, body?, Vec::new(), AT);
        let c = names.given(&nm("c"), BY, AT)?;
        m.submit(&names, &g.function(c, ty).expect("closes"));
        Ok(())
    }
}

/// A use of a plug-in's syntax in an author's words is written as what the plug-in built for it, as the tree has it: its bytes would have the plug-in
/// build again, at another place of another text: here with no module being filled, which this plug-in refuses. So the print needs
/// no syntax, and is read back with no plug-in at all.
#[test]
fn what_a_plug_in_built_stands_in_the_place_of_the_use() {
    antt_terms::with_large_stack(|stack| {
        let plugins = Plugins::new(vec![Arc::new(Brackets::default())]).expect("one");
        let inner = Box::new(MemoryModules(Map::default()));
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let names = ["K.Main".to_string()];
        let printed = print_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("opens");
        let [(_, print)] = &printed.prints[..] else {
            panic!("one is filled: {:?}", printed.prints);
        };
        assert_eq!(
            print.text,
            "abbrev pub ⟦k⟧ : Type 1\n⟦k⟧ = Type 0\n\n-- in `c` its author wrote:\n--   λ _. -- the uses stand below\n--     (⟦ k() ⟧,\n--      ⟦ k() ⟧)\nabbrev pub c : Type 0 → Type 1 × Type 1\nc = λ _. (⟦k⟧, ⟦k⟧)\n"
        );
        let main = [("Main".to_string(), print.text.clone())];
        let mut resolve = MemoryModules(main.into_iter().collect());
        let read = check_modules(&["Main".to_string()], &mut resolve, CheckOptions::on(stack));
        let read = read.expect("it opens");
        let read = read.module("Main").expect("reported");
        assert!(read.stopped.is_none() && read.decls.iter().all(|d| d.status == Status::Admitted));
    });
}

/// So too where the use is an operand: of the module's own `◌&◌`, which the host lent the author as `_and_`.
#[test]
fn what_a_plug_in_built_stands_in_the_place_of_a_use_that_is_an_operand() {
    antt_terms::with_large_stack(|stack| {
        let joined = Brackets {
            joined: true,
            ..Brackets::default()
        };
        let plugins = Plugins::new(vec![Arc::new(joined)]).expect("one");
        let inner = Box::new(MemoryModules(Map::default()));
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let names = ["K.Main".to_string()];
        let printed = print_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("opens");
        let [(_, print)] = &printed.prints[..] else {
            panic!("one is filled: {:?}", printed.prints);
        };
        // (the other uses stand deeper in their operand, an ordinary application, which ends with one)
        let words: Vec<&str> = print
            .text
            .rsplit_once("c = ")
            .expect("c")
            .1
            .split_whitespace()
            .collect();
        assert_eq!(words.join(" "), "◌&◌ ⟦k⟧ (◌&◌ ⟦k⟧ ⟦k⟧)", "{}", print.text);
        let main = [("Main".to_string(), print.text.clone())];
        let mut resolve = MemoryModules(main.into_iter().collect());
        let read = check_modules(&["Main".to_string()], &mut resolve, CheckOptions::on(stack));
        let read = read.expect("it opens");
        let read = read.module("Main").expect("reported");
        assert!(
            read.stopped.is_none() && read.decls.iter().all(|d| d.status == Status::Admitted),
            "{}",
            print.text
        );
    });
}

const DO: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 1 ◌>>=◌\nabbrev pub ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\nm >>= f = f m\n\ninfixl 1 ◌>>◌\nabbrev pub ◌>>◌ : ℕ → ℕ → ℕ\nm >> n = n\n";

/// A `do` block of an author's stands for `◌>>=◌` and `◌>>◌`, which it does not write, and is gone from the tree. The print writes it as a block again,
/// however its author laid it out; lines of the print's own bring the two names, which the block looks up bare.
#[test]
fn what_was_a_do_block_is_written_as_one() {
    for text in [
        // (Rattle's `ensures { do w ← ⟦s⟧; returns … }`)
        "do x ← zero; zero; suc x",
        "      do x ← zero\n         zero\n         suc x",
        "            do\n  x ← zero\n  zero\n  suc x",
    ] {
        let mut c = Citing::over(text, &[("lib.Do", DO)], &[]);
        let nat = c.item("lib.Do", "ℕ");
        let scope = lent("lib.Do", None, &["zero", "suc", "◌>>=◌", "◌>>◌"]);
        let from = text.find("do").expect("it has one");
        c.h.define(("one", false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(from, text.len()), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
        let print = c.printed();
        let lines = format!("{OWN}use lib.Do\nfrom lib.Do use ◌>>=◌, ◌>>◌\n");
        let written = "one = do x ← Do.zero; Do.zero; Do.suc x\n";
        assert!(
            print.starts_with(&lines) && print.ends_with(written),
            "{print}"
        );
    }
}

/// A section in a stretch writes an operator by one token, which holds the places that it leaves open.
#[test]
fn a_section_in_a_stretch_brings_its_operator() {
    let mut c = Citing::over("(zero +◌) zero", &[("lib.Nat", NAT)], &[]);
    let nat = c.item("lib.Nat", "ℕ");
    let scope = lent("lib.Nat", None, &["zero", "◌+◌"]);
    c.h.define(("none", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 16), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.contains("from lib.Nat use ◌+◌\n"), "{print}");
}

/// A name that an author wrote and that no text of the module could make mean its item: a spelling of which the module declares a part; an item of the module's own that the
/// host lent under another name; a spelling that two authors' texts use for two things. The tree has the items, and each is written as the print writes it.
#[test]
fn a_name_that_only_its_hosts_scope_could_give_is_written_as_the_print_writes_it() {
    // `max_sig` would make `sig` a part of an operator's name, and the module declares `sig`
    let mut c = Citing::over("suc  max_sig", &[("lib.Nat", NAT)], &[]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    c.h.define(("sig", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let mut scope = lent("lib.Nat", None, &["suc", "zero"]);
    rename_item(&mut scope.uses[1], "max_sig");
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 12), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.ends_with("one = Nat.suc Nat.zero\n"), "{print}");
    let said = "-- in `one` its author wrote:\n\
                --   suc  max_sig\nabbrev pub one";
    assert!(print.contains(said), "{print}");
    // the module's own `none`, lent as `y`
    let mut c = Citing::over("suc y", &[("lib.Nat", NAT)], &[]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    let none = c.h.define(("none", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let mut scope = lent("lib.Nat", None, &["suc"]);
    (scope.globals).push(crate::scope::Import::lent(&nm("y"), none, None));
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 5), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.ends_with("one = Nat.suc none\n"), "{print}");
    // several such names in one text
    let mut c = Citing::over("y plus (z plus y)", &[("lib.Nat", NAT)], &[]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    let [none, naught] = ["none", "naught"].map(|name| {
        c.h.define((name, false), |_, g| {
            (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
        })
    });
    let mut scope = lent("lib.Nat", None, &["◌+◌"]);
    rename_item(&mut scope.uses[0], "◌plus◌");
    (scope.globals).push(crate::scope::Import::lent(&nm("y"), none, None));
    (scope.globals).push(crate::scope::Import::lent(&nm("z"), naught, None));
    c.h.define(("sum", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 17), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.ends_with("sum = none + (naught + none)\n"), "{print}");
    // `y` is `zero` in one stretch, and `one` of another module in the next
    let other = "from lib.Nat use ℕ, zero, suc\n\nabbrev pub one : ℕ\none = suc zero\n";
    let mut c = Citing::over("suc y", &[("lib.Nat", NAT), ("lib.Other", other)], &[]);
    let nat = c.item("lib.Nat", "ℕ");
    for (name, module, item) in [("a", "lib.Nat", "zero"), ("b", "lib.Other", "one")] {
        let mut scope = lent("lib.Nat", None, &["suc"]);
        scope.uses.extend(lent(module, None, &[item]).uses);
        rename_item(&mut scope.uses[1], "y");
        c.h.define((name, false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, 5), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
    }
    let print = c.printed();
    assert!(!print.contains(" as y\n"), "{print}");
    assert!(
        print.contains("a = Nat.suc Nat.zero\n") && print.contains("b = Nat.suc Other.one\n"),
        "{print}"
    );
}

/// What a `do` block of an author's looked up, and an operator that the host lent under a plain name, are written by what they are called at home.
#[test]
fn what_a_host_lent_under_other_names_is_written_by_its_own() {
    let home = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub bind : ℕ → (ℕ → ℕ) → ℕ\nbind m f = f m\n\nabbrev pub then : ℕ → ℕ → ℕ\nthen m n = n\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nm + n = n\n";
    let text = "do x ← zero; zero; plus x x";
    let mut c = Citing::over(text, &[("lib.Home", home)], &[]);
    let nat = c.item("lib.Home", "ℕ");
    let mut scope = lent("lib.Home", None, &["zero", "bind", "then", "◌+◌"]);
    for (k, rename) in [(1, "◌>>=◌"), (2, "◌>>◌"), (3, "plus")] {
        rename_item(&mut scope.uses[k], rename);
    }
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    let written = "one = Home.bind Home.zero λ x. Home.then Home.zero (Home.◌+◌ x x)\n";
    assert!(print.ends_with(written), "{print}");
}

/// A `do` block of an author's that is itself applied, whose `◌>>◌` the scope checker places at its first statement.
#[test]
fn what_was_a_do_block_that_is_applied_reads_back() {
    let then = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 1 ◌>>◌\nabbrev pub ◌>>◌ : ℕ → (ℕ → ℕ) → ℕ → ℕ\nm >> f = f\n";
    let text = "(do zero; suc) zero";
    let mut c = Citing::over(text, &[("lib.Then", then)], &[]);
    let nat = c.item("lib.Then", "ℕ");
    let scope = lent("lib.Then", None, &["zero", "suc", "◌>>◌"]);
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(
        print.ends_with("one = Then.◌>>◌ Then.zero Then.suc Then.zero\n"),
        "{print}"
    );
}

/// A binder around an author's words is respelled for the sake of what the words cite. In the host's scope `zero` meant the item, since the host did not lend the binder; in
/// the print the binder has a name, which must not be that one. So too where other words of an author's cite the binder by that name.
#[test]
fn a_binder_around_an_authors_words_is_respelled_for_an_item_that_they_cite() {
    // (the header states the name)
    let mut c = Citing::over("suc zero", &[("lib.Nat", NAT)], &[]);
    let stated = |path: &str| UseLine {
        applied: Default::default(),
        path: path.to_string(),
        rename: None,
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    };
    c.headed(&[], &[stated("lib.Nat.zero"), stated("lib.Nat.suc")]);
    let nat = c.item("lib.Nat", "ℕ");
    let scope = lent("lib.Nat", None, &["zero", "suc"]);
    c.h.define(("f", false), |h, g| {
        let hinted = Var::generated(&mut h.names, &nm("zero"), BY, AT).expect("a hint");
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 8), &scope);
        let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
        let body = body.expect("it reads");
        (
            arrow(g, dom, cod),
            g.lam(vec![LamBind::Name(hinted)], body, AT),
        )
    });
    let print = c.printed();
    assert!(print.ends_with("f = λ zero'. suc zero\n"), "{print}");
    // behind a name for its module, which a binder is spelled like
    let mut c = Citing::over("N.suc N.zero", &[("lib.Nat", NAT)], &[]);
    c.headed(
        &[],
        &[UseLine {
            rename: Some(nm("N")),
            ..stated("lib.Nat")
        }],
    );
    let nat = c.item("lib.Nat", "ℕ");
    let scope = lent("lib.Nat", Some("N"), &[]);
    c.h.define(("f", false), |h, g| {
        let hinted = Var::generated(&mut h.names, &nm("N"), BY, AT).expect("a hint");
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 12), &scope);
        let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
        let body = body.expect("it reads");
        (
            arrow(g, dom, cod),
            g.lam(vec![LamBind::Name(hinted)], body, AT),
        )
    });
    let print = c.printed();
    assert!(print.ends_with("f = λ N'. N.suc N.zero\n"), "{print}");
    // one stretch cites the binder as `zero`, another means the item by `zero`: in either order
    for binder_first in [true, false] {
        let mut c = Citing::over("zero", &[("lib.Nat", NAT)], &[]);
        c.headed(&[], &[stated("lib.Nat.zero")]);
        let (nat, plus) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "◌+◌"));
        c.h.define(("f", false), |h, g| {
            let x = Var::given(&mut h.names, &nm("zero"), BY, AT).expect("a name");
            let the_binder = GuestScope {
                locals: vec![(nm("zero"), x)],
                ..GuestScope::default()
            };
            let first = (h.entry).term(&mut h.names, g, Span::new(0, 4), &the_binder);
            let the_item = lent("lib.Nat", None, &["zero"]);
            let second = (h.entry).term(&mut h.names, g, Span::new(0, 4), &the_item);
            let (first, second) = (first.expect("it reads"), second.expect("it reads"));
            let (first, second) = match binder_first {
                true => (first, second),
                false => (second, first),
            };
            let sum = g.global(plus, AT);
            let sum = g.app(sum, Argument::Explicit(first), AT);
            let sum = g.app(sum, Argument::Explicit(second), AT);
            let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
            (arrow(g, dom, cod), g.lam(vec![LamBind::Name(x)], sum, AT))
        });
        let print = c.printed();
        let said = "-- in `f` its author wrote:\n--   zero\n";
        assert!(print.contains(said), "{binder_first}: {print}");
    }
}

/// An operator that an author applies in operator form, under a spelling that only the host's scope could give, is written under its own name: wherever the application
/// stands, whatever stands in it (a comment, which runs to its line's end or may hold a parenthesis), and also where the operator's own name cannot be
/// brought bare.
#[test]
fn an_operator_that_only_its_hosts_scope_could_spell_so_is_written_by_its_own_name() {
    // the module declares `plus`, so no line may bring `_plus_`; `taken`: what else the module declares
    let printed = |text: &'static str, taken: &[&str]| {
        let mut c = Citing::over(text, &[("lib.Nat", NAT)], &[]);
        let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
        for name in ["plus"].iter().chain(taken) {
            c.h.define((name, false), |_, g| {
                (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
            });
        }
        let mut scope = lent("lib.Nat", None, &["zero", "suc", "◌+◌"]);
        rename_item(&mut scope.uses[2], "◌plus◌");
        c.h.define(("n", false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
        let print = c.printed();
        let said = "-- in `n` its author wrote:\n";
        assert!(print.contains(said), "{print}");
        let body = print.rsplit_once("n = ").expect("the last declaration").1;
        body.to_string()
    };
    for (text, written) in [
        (
            "suc  zero plus (zero plus  zero)",
            "Nat.suc Nat.zero + (Nat.zero + Nat.zero)\n",
        ),
        ("(suc zero) plus zero", "Nat.suc Nat.zero + Nat.zero\n"),
        ("suc (zero plus zero)", "Nat.suc (Nat.zero + Nat.zero)\n"),
        (
            "suc zero plus zero plus zero",
            "Nat.suc Nat.zero + Nat.zero + Nat.zero\n",
        ),
        (
            "suc zero -- one\n  plus zero",
            "Nat.suc Nat.zero + Nat.zero\n",
        ),
        (
            "suc zero {- one -} plus zero",
            "Nat.suc Nat.zero + Nat.zero\n",
        ),
    ] {
        assert_eq!(printed(text, &[]), written, "{text}");
    }
    assert_eq!(
        printed("suc  zero plus (suc zero)", &["◌+◌"]),
        "Nat.◌+◌ (Nat.suc Nat.zero) (Nat.suc Nat.zero)\n"
    );
}

/// A bare name under which the tree has several constructors, for the type to decide (here an author wrote it): each of them is brought under it.
#[test]
fn a_bare_name_that_constructors_share_is_brought_for_each() {
    let a = "pub data A : Type 0 where\n  nil : A\n";
    let b = "pub data B : Type 0 where\n  nil : B\n";
    let mut c = Citing::over("nil", &[("lib.A", a), ("lib.B", b)], &[]);
    let (ta, tb) = (c.item("lib.A", "A"), c.item("lib.B", "B"));
    let mut scope = lent("lib.A", None, &["nil"]);
    scope.uses.extend(lent("lib.B", None, &["nil"]).uses);
    for (name, ty) in [("x", ta), ("y", tb)] {
        c.h.define((name, false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, 3), &scope);
            (g.global(ty, AT), body.expect("it reads"))
        });
    }
    let print = c.printed();
    assert!(
        print.contains("x = nil\n") && print.contains("y = nil\n"),
        "{print}"
    );
    // where the header states a line for one of them, the print has a line for the other
    let mut c = Citing::over("nil", &[("lib.A", a), ("lib.B", b)], &[]);
    c.headed(
        &[],
        &[UseLine {
            applied: Default::default(),
            path: "lib.A.nil".to_string(),
            rename: None,
            public: false,
            unfoldable: false,
            at: AT,
            form: None,
        }],
    );
    let (ta, tb) = (c.item("lib.A", "A"), c.item("lib.B", "B"));
    for (name, ty) in [("x", ta), ("y", tb)] {
        c.h.define((name, false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, 3), &scope);
            (g.global(ty, AT), body.expect("it reads"))
        });
    }
    let print = c.printed();
    assert!(print.contains("from lib.B use nil\n"), "{print}");
    assert!(
        print.contains("x = nil\n") && print.contains("y = nil\n"),
        "{print}"
    );
}

const ASK: &str = "from lib.Nat use ℕ, zero, suc\n\npub record Named : Type 0 where\n  pub ask : ℕ\n\nabbrev pub first : Named\nfirst = record { ask = suc zero }\n";

fn stated(path: &str) -> UseLine {
    UseLine {
        applied: Default::default(),
        path: path.to_string(),
        rename: None,
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    }
}

/// The print of a stated line that goes through a row reads back, also in a module that stands below the row's module. The stated line went by what the row shows. The print is read
/// back as a file, so by the walk, which there would ask for the file's own view of the row's module: but no loader stands behind that reading
/// ([`crate::scope::Scoper::with_no_loader`]). A first form of this wrote an internal error into the host's print.
#[test]
fn the_print_of_a_stated_line_through_a_row_reads_back_from_below_the_rows_module() {
    let files = [
        ("lib.D", "abbrev pub y : Type 1\ny = Type 0\n"),
        ("lib.X", "pub use lib.D as DD\n"),
    ];
    for (path, text) in [
        ("lib.X.DD.y", "from lib.X.DD use y\n"),
        ("lib.X.DD", "use lib.X.DD\n"),
    ] {
        let lines = [ImportLine {
            module: "lib.X".to_string(),
            at: AT,
        }];
        let files = files.map(|(name, text)| (name.to_string(), text.to_string()));
        let mut resolve = MemoryModules(files.into_iter().collect());
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let mut entry = Entry::open("lib.D.K", &lines, &mut resolve, opts).expect("opens");
        entry.prints();
        let available: crate::scope::Available = (entry.imports().iter())
            .map(|(line, found)| (line.module.clone(), found.clone()))
            .collect();
        let loaded = std::sync::Arc::new(crate::scope::with_reasons_in_words(&available));
        let read = entry.headed(Vec::new(), &[stated(path)], &loaded);
        read.unwrap_or_else(|refused| panic!("{}", refused.message));
        let print = entry.printed();
        assert_eq!(print.text, text);
        assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
        assert!(!print.incomplete, "{}", print.text);
    }
}

/// A line that does not say its form, and brought a module and an item, is printed as the two lines that a text needs. The module's line bears no
/// `unfoldable`: a module has no body to pass on.
#[test]
fn a_line_that_brought_a_module_and_an_item_is_printed_as_two() {
    let files = [
        ("lib.A", "unfoldable pub K : Type 1\nK = Type 0\n"),
        (
            "lib.Code",
            "abbrev pub routine : Type 1\nroutine = Type 0\n",
        ),
        (
            "lib.Lib",
            "unfoldable pub from lib.A use K\npub use lib.Code as K\n",
        ),
    ];
    for (unfoldable, lines) in [
        (false, "use lib.Lib.K\nfrom lib.Lib use K\n"),
        (true, "use lib.Lib.K\nunfoldable from lib.Lib use K\n"),
    ] {
        let mut c = Citing::of(&files);
        c.headed(
            &[],
            &[UseLine {
                unfoldable,
                ..stated("lib.Lib.K")
            }],
        );
        let print = c.printed();
        assert!(print.contains(lines), "{print}");
    }
}

/// Leaves of a header that follow one another, bear the same marks and bring names from behind one path share a line, in their order. A leaf with an `as` name has a line of its
/// own. An item stands in a list there too, and where it stands alone. In a list a name is a word by itself, so a reserved word stands in marks there. A long
/// list is filled.
#[test]
fn leaves_from_behind_one_path_share_a_line() {
    let long: Vec<String> = (0..6)
        .map(|k| format!("a-name-of-some-length-{k}"))
        .collect();
    let names = ["a", "b", "c", "«in»"]
        .into_iter()
        .chain(long.iter().map(String::as_str));
    let many: String = names
        .map(|n| format!("abbrev pub {n} : Type 1\n{n} = Type 0\n\n"))
        .collect();
    let mut c = Citing::of(&[("lib.Nat", NAT), ("lib.Low", LOW), ("lib.Many", &many)]);
    let mut lines = vec![
        stated("lib.Nat.ℕ"),
        stated("lib.Nat.zero"),
        stated("lib.Low.two"),
        stated("lib.Nat.suc"),
        UseLine {
            rename: Some(nm("◌⊕◌")),
            ..stated("lib.Nat.◌+◌")
        },
        UseLine {
            public: true,
            ..stated("lib.Many.a")
        },
        UseLine {
            public: true,
            ..stated("lib.Many.b")
        },
        stated("lib.Many.c"),
        stated("lib.Many.in"),
    ];
    lines.extend(long.iter().map(|n| stated(&format!("lib.Many.{n}"))));
    c.headed(&[], &lines);
    let two = c.item("lib.Low", "two");
    c.cites("d", two);
    let (three, rest) = (long[..3].join(", "), long[3..].join(", "));
    let print = c.printed();
    assert_eq!(
        print,
        format!(
            "from lib.Nat use ℕ, zero\nfrom lib.Low use two\nfrom lib.Nat use suc\nfrom lib.Nat use ◌+◌ as ◌⊕◌\npub from lib.Many use a, b\n\
             from lib.Many use\n    c, «in», {three},\n    {rest}\n\nabbrev pub d : Type 1\nd = two\n"
        )
    );
    assert_eq!(lines_broken_anew(&print), print);
    // in a list each name has its place, and the path before it has none
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    c.headed(&[], &["lib.Nat.ℕ", "lib.Nat.zero"].map(stated));
    let print = c.h.entry.printed();
    let placed = |p: &Place| &print.text[p.at.start as usize..p.at.end as usize];
    let placed: Vec<&str> = print.places.iter().map(placed).collect();
    assert_eq!(
        (print.text.as_str(), placed),
        ("from lib.Nat use ℕ, zero\n", vec!["ℕ", "zero"])
    );
}

/// An item stands in a list however the host spells its path: with the marks of an escape or without, and a name that holds a `_` as one word. The print is checked as a text.
#[test]
fn an_item_stands_in_a_list_however_its_path_is_spelled() {
    let many = "abbrev pub «in» : Type 1\n«in» = Type 0\n\nabbrev pub copy_in : Type 1\ncopy_in = Type 0\n";
    for (path, name) in [
        ("lib.Many.in", "«in»"),
        ("lib.Many.«in»", "«in»"),
        ("lib.Many.copy_in", "copy_in"),
        ("lib.Many.copy_in", "copy_in"),
    ] {
        let mut c = Citing::of(&[("lib.Many", many)]);
        c.headed(&[], &[stated(path)]);
        let item = c.item("lib.Many", name);
        c.cites("d", item);
        let print = c.printed();
        assert!(print.starts_with("from lib.Many use "), "{path}: {print}");
    }
}

/// A leaf that brought nothing has a line of its own. Here the host states what is no name: in a group it would cost the whole header its reading.
#[test]
fn a_leaf_that_brought_nothing_shares_no_line() {
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    let lines = ["lib.Nat.ℕ", "lib.Nat.zero", "lib.Nat.0", "lib.Nat.suc"].map(stated);
    let available: crate::scope::Available = (c.h.entry.imports().iter())
        .map(|(line, found)| (line.module.clone(), found.clone()))
        .collect();
    let loaded = std::sync::Arc::new(crate::scope::with_reasons_in_words(&available));
    assert!(c.h.entry.headed(Vec::new(), &lines, &loaded).is_err());
    let print = c.h.entry.printed().text;
    assert!(
        print.starts_with("from lib.Nat use ℕ, zero\nuse lib.Nat.0\nuse lib.Nat.suc\n"),
        "{print}"
    );
}

impl Citing {
    /// `nameN : record`, `nameN = value`, and `open nameN use field as x`, in these blocks. Returns the scope in which `x` means that field.
    fn opens(
        &mut self,
        blocks: &[&crate::build::Module<'static>],
        (record, value): (GlobalId, GlobalId),
        field: &str,
        x: &str,
    ) -> GuestScope<'static> {
        use crate::session::entry::GuestOpen;
        let named = format!("name{}", self.h.entry.held_so_far().len());
        let value = self.h.define_under(blocks, (&named, false), |_, g| {
            (g.global(record, AT), g.global(value, AT))
        });
        let mut g = self.h.b.group(&[], blocks);
        let openee = g.global(value, AT);
        let opened = crate::build::Opened {
            field: self.h.names.given(&nm(field), BY, AT).expect("a name"),
            name: self.h.names.given(&nm(x), BY, AT).expect("a name"),
        };
        let line = g.open_record(record, openee, &[opened]).expect("closes");
        let out = self.h.entry.submit(&self.h.names, &line);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        GuestScope {
            opened: vec![GuestOpen {
                record,
                value,
                using: vec![super::guest_item(field, Some(x))],
                at: AT,
            }],
            ..GuestScope::default()
        }
    }

    /// `mod _ (x : ty) where`
    fn block(&mut self, x: Var<'static>, ty: GlobalId) -> crate::build::Module<'static> {
        let mut header = self.h.b.module_group(&[]);
        let param = Bind::Named {
            name: x,
            kind: BinderKind::Explicit,
            ty: header.global(ty, AT),
        };
        header.module_header(vec![param], AT).expect("a header")
    }
}

/// A variable that the host lends a stretch under a spelling other than the variable's own, which means an item in the print: the print's name for
/// the variable is written. (Formerly the author's bytes stood in the print, and were read as the item.)
#[test]
fn a_variable_that_is_lent_under_another_spelling_is_written_by_its_own() {
    let mut c = Citing::over("zero", &[("lib.Nat", NAT)], &[]);
    c.headed(&[], &[stated("lib.Nat.zero")]);
    let nat = c.item("lib.Nat", "ℕ");
    c.h.define(("f", false), |h, g| {
        let v = Var::generated(&mut h.names, &nm("h"), BY, AT).expect("a hint");
        let scope = GuestScope {
            locals: vec![(nm("zero"), v)],
            ..GuestScope::default()
        };
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 4), &scope);
        let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
        let body = body.expect("it reads");
        (arrow(g, dom, cod), g.lam(vec![LamBind::Name(v)], body, AT))
    });
    let print = c.printed();
    assert!(print.ends_with("f = λ h. h\n"), "{print}");
}

/// Two variables of one spelling, one within the other's reach, each of which an author's words cite by that spelling: one of the two is respelled.
#[test]
fn two_variables_of_one_spelling_that_stretches_cite_are_told_apart() {
    for one_list in [false, true] {
        let mut c = Citing::over("x", &[("lib.Nat", NAT)], &[]);
        let (nat, plus) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "◌+◌"));
        c.h.define(("f", false), |h, g| {
            let outer = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
            let inner = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
            let lends = |v| GuestScope {
                locals: vec![(nm("x"), v)],
                ..GuestScope::default()
            };
            let first = (h.entry).term(&mut h.names, g, Span::new(0, 1), &lends(inner));
            let second = (h.entry).term(&mut h.names, g, Span::new(0, 1), &lends(outer));
            let sum = g.global(plus, AT);
            let sum = g.app(sum, Argument::Explicit(first.expect("it reads")), AT);
            let sum = g.app(sum, Argument::Explicit(second.expect("it reads")), AT);
            let (a, b, cod) = (g.global(nat, AT), g.global(nat, AT), g.global(nat, AT));
            let ty = arrow(g, b, cod);
            let f = match one_list {
                true => g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], sum, AT),
                false => {
                    let within = g.lam(vec![LamBind::Name(inner)], sum, AT);
                    g.lam(vec![LamBind::Name(outer)], within, AT)
                }
            };
            (arrow(g, a, ty), f)
        });
        let print = c.printed();
        let wanted = match one_list {
            true => "f = λ x x'. Nat.◌+◌ x' x\n",
            false => "f = λ x. λ x'. Nat.◌+◌ x' x\n",
        };
        assert!(print.ends_with(wanted), "{print}");
        assert!(
            print.contains("-- in `f` its author wrote:\n--   x\n"),
            "{print}"
        );
    }
}

/// A name that an `open` line brings is a name in view for all that the print writes after the line, in a stretch or in what the host built. (The shapes
/// are those of a contract's module as Rattle's driver builds one, where each parameter `x` of a function comes in by a line `open … use ask as x`.)
#[test]
fn a_name_that_an_open_line_brings_is_in_view() {
    let files = [("lib.Nat", NAT), ("lib.Ask", ASK)];
    // a binder of a block round the stretch is spelled like it: a reader finds the binder first. (The line's name gives way, and not the binder's: a kernel item
    // holds its binders' names.)
    let mut c = Citing::over("A", &files, &[]);
    let of = (c.item("lib.Ask", "Named"), c.item("lib.Ask", "first"));
    let scope = c.opens(&[], of, "ask", "A");
    let nat = c.item("lib.Nat", "ℕ");
    let a = Var::given(&mut c.h.names, &nm("A"), BY, AT).expect("a name");
    let block = c.block(a, nat);
    c.h.define_under(&[&block], ("requires", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 1), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    for line in [
        "open name0 use ask as A'\n",
        "mod _ (A : Nat.ℕ) where\n",
        "  requires = A'\n",
    ] {
        assert!(print.contains(line), "{line}{print}");
    }
    // a declaration of the block is spelled like it, before the line or after it: no text opens a field under such a name
    for before in [true, false] {
        let mut c = Citing::over("signature", &files, &[]);
        let of = (c.item("lib.Ask", "Named"), c.item("lib.Ask", "first"));
        let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
        let declares = |c: &mut Citing| {
            c.h.define(("signature", false), |_, g| {
                (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
            })
        };
        if before {
            declares(&mut c);
        }
        let scope = c.opens(&[], of, "ask", "signature");
        c.h.define(("requires", false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, 9), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
        if !before {
            declares(&mut c);
        }
        let print = c.printed();
        for line in ["use ask as signature'\n", "requires = signature'\n"] {
            assert!(print.contains(line), "{line}{print}");
        }
    }
}

/// Two `open` lines bring one name, in one block or the second in a block within the first's: no text can say that. The later line's name is respelled, where
/// it is cited too.
#[test]
fn two_open_lines_that_bring_one_name_are_told_apart() {
    let second = "abbrev pub second : Named\nsecond = record { ask = zero }\n";
    let files = [("lib.Nat", NAT), ("lib.Ask", &*format!("{ASK}\n{second}"))];
    for within in [false, true] {
        let mut c = Citing::over("claim", &files, &[]);
        let (record, nat) = (c.item("lib.Ask", "Named"), c.item("lib.Nat", "ℕ"));
        let (first, second) = (c.item("lib.Ask", "first"), c.item("lib.Ask", "second"));
        let n = Var::given(&mut c.h.names, &nm("n"), BY, AT).expect("a name");
        let block = c.block(n, nat);
        let inner: &[&crate::build::Module<'static>] = if within { &[&block] } else { &[] };
        for (name, value, blocks) in [("a", first, &[][..]), ("b", second, inner)] {
            let scope = c.opens(blocks, (record, value), "ask", "claim");
            c.h.define_under(blocks, (name, false), |h, g| {
                let body = (h.entry).term(&mut h.names, g, Span::new(0, 5), &scope);
                (g.global(nat, AT), body.expect("it reads"))
            });
        }
        let print = c.printed();
        for line in [
            "name0 use ask as claim\n",
            "name2 use ask as claim'\n",
            "a = claim\n",
            "b = claim'\n",
        ] {
            assert!(print.contains(line), "{line}{print}");
        }
    }
}

const DEEP: &str = "from lib.Nat use ℕ, zero, suc\n\npub record Inner : Type 0 where\n  pub zero : ℕ\n\npub record Outer : Type 0 where\n  pub ask : Inner\n\nabbrev pub first : Outer\nfirst = record { ask = record { zero = suc zero } }\n";

/// A name that an `open` line brings hides the first name of a path that the print itself chooses. Here the field is a record with a field of the name behind the
/// dot, at the item's type: the path would be read as a projection, and admitted.
#[test]
fn a_name_that_an_open_line_brings_hides_the_head_of_a_path() {
    let files = [("lib.Nat", NAT), ("lib.Deep", DEEP)];
    let mut c = Citing::of(&files);
    c.headed(&[], &[stated("lib.Nat"), stated("lib.Nat.ℕ")]);
    let of = (c.item("lib.Deep", "Outer"), c.item("lib.Deep", "first"));
    c.opens(&[], of, "ask", "Nat");
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    c.h.define(("x", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let print = c.printed();
    assert!(print.ends_with("x = lib.Nat.zero\n"), "{print}");
}

const SPEC: &str = "pub record R : Type 0 where\n  pub tt : Unit {0}\n\nabbrev pub rec : R\nrec = record { tt = Prim.tt }\n";

/// So does a bare name that a `use` line brings: here the header states a line that brings an item as `Prim`. The item is a record with a field `tt`: behind it the
/// prelude's `Prim.tt` would be read as a projection, and admitted. The module declares a `tt` of its own, so that the bare name does not
/// mean the prelude's either.
#[test]
fn a_name_that_a_use_line_brings_hides_the_head_of_a_path() {
    let mut c = Citing::of(&[("lib.Spec", SPEC)]);
    c.headed(
        &[],
        &[UseLine {
            applied: Default::default(),
            path: "lib.Spec.rec".to_string(),
            rename: Some(nm("Prim")),
            public: false,
            unfoldable: false,
            at: AT,
            form: None,
        }],
    );
    let (r, rec) = (c.item("lib.Spec", "R"), c.item("lib.Spec", "rec"));
    let tt = c.h.entry.prelude().named("tt")[0].global;
    c.h.define(("a", false), |_, g| (g.global(r, AT), g.global(rec, AT)));
    c.h.define(("tt", false), |_, g| (g.global(r, AT), g.global(rec, AT)));
    c.h.define(("b", false), |h, g| {
        let field = h.names.given(&nm("tt"), BY, AT).expect("a name");
        let value = g.global(tt, AT);
        (g.global(r, AT), g.record_lit(vec![(field, value)], AT))
    });
    let print = c.printed();
    assert!(print.contains("a = Prim\n"), "{print}");
    assert!(
        print.ends_with("b = record { tt = package.Prim.tt }\n"),
        "{print}"
    );
}

/// What the prelude brings under a name that the module then declares is no longer meant by that name. (A name that a `use` line brings cannot be declared.)
#[test]
fn a_name_that_the_module_declares_hides_the_preludes() {
    let mut c = Citing::over("Unit", &[], &[]);
    c.h.define(("Unit", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    c.h.define(("x", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 4), &GuestScope::default());
        (g.universe(Level::num(1), AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.ends_with("x = Prim.Unit\n"), "{print}");
}

/// What the prelude brings is written as a text writes it: bare, an item and a tactic alike, with no `use` line for it.
#[test]
fn what_the_prelude_brings_is_written_bare() {
    let mut c = Citing::of(&[("lib.Spec", SPEC_U)]);
    c.headed(&[], &[stated("lib.Spec.U")]);
    let u = c.item("lib.Spec", "U");
    let prelude = |c: &Citing, name: &str| c.h.entry.prelude().named(name)[0].global;
    let (tt, search) = (prelude(&c, "tt"), prelude(&c, "search"));
    c.h.define(("a", false), |_, g| (g.global(u, AT), g.global(tt, AT)));
    c.h.define(("b", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let [dom, cod] = [(); 2].map(|()| g.global(u, AT));
        let call = g.tactic(search, 1, AT, Vec::new(), AT);
        (arrow(g, dom, cod), g.lam(vec![LamBind::Name(x)], call, AT))
    });
    assert_eq!(
        c.printed(),
        "from lib.Spec use U\n\nabbrev pub a : U\na = tt\n\nabbrev pub b : U → U\nb = λ x. search\n"
    );
}

/// A variable whose name was given keeps it where it hides a name of the prelude's: that is then written behind `Prim`. A variable with a generated name gives way.
#[test]
fn a_given_variable_keeps_its_name_before_the_preludes() {
    for (generated, written) in [(false, "f = λ tt. Prim.tt\n"), (true, "f = λ tt'. tt\n")] {
        let mut c = Citing::of(&[("lib.Spec", SPEC_U)]);
        let u = c.item("lib.Spec", "U");
        let tt = c.h.entry.prelude().named("tt")[0].global;
        c.h.define(("f", false), |h, g| {
            let x = match generated {
                true => Var::generated(&mut h.names, &nm("tt"), BY, AT).expect("a hint"),
                false => Var::given(&mut h.names, &nm("tt"), BY, AT).expect("a name"),
            };
            let [dom, cod] = [(); 2].map(|()| g.global(u, AT));
            let body = g.global(tt, AT);
            (arrow(g, dom, cod), g.lam(vec![LamBind::Name(x)], body, AT))
        });
        let print = c.printed();
        assert!(print.ends_with(written), "{print}");
    }
}

/// Where the bare name means the prelude's item and still will not do, or another name is the better one. Each text is driven through a printing entry; its print holds the
/// line that is named, and reads back.
#[test]
fn a_name_of_the_preludes_stands_behind_prim_where_the_bare_one_will_not_do() {
    let unit = "Unit {0}";
    let cases = [
        // a tactic's name that is a part of an operator in scope: in parentheses it takes no list and no option
        (
            format!(
                "infixl 6 ◌search◌\nabbrev ◌search◌ : {unit} → {unit} → {unit}\nx search y = x\n\nabbrev b : {unit} → {unit}\nb x = Prim.search depth 1\n"
            ),
            "b x = Prim.search depth 1\n",
        ),
        (
            format!(
                "abbrev f : (◌search◌ : {unit} → {unit} → {unit}) → {unit}\nf ◌search◌ = Prim.search depth 1\n"
            ),
            "f ◌search◌ = Prim.search depth 1\n",
        ),
        // a name to unfold: a reader unfolds by a bare name only what the header or the module gives the right to
        (
            format!("abbrev a : {unit}\na = unfold Prim.tt in tt\n"),
            "a = unfold Prim.tt in tt\n",
        ),
        (
            format!(
                "double : {unit}\ndouble = tt\n\nabbrev lem : {unit}\nunfolding double Prim.tt\nlem = double\n"
            ),
            "unfolding double Prim.tt\n",
        ),
        (
            format!("from Prim use tt\n\nabbrev a : {unit}\na = unfold tt in tt\n"),
            "a = unfold tt in tt\n",
        ),
        // both ways are hidden: a written name stays, since `package.Prim.tt` is always free
        (
            format!("abbrev f : {unit} → {unit} → {unit}\nf = λ Prim tt. package.Prim.tt\n"),
            "f = λ Prim tt. package.Prim.tt\n",
        ),
        (
            format!("abbrev a : {unit} → {unit}\na Prim = unfold package.Prim.tt in tt\n"),
            "a Prim = unfold package.Prim.tt in tt\n",
        ),
        (
            format!(
                "abbrev Prim : {unit}\nPrim = tt\n\nabbrev c : (tt : {unit}) → {unit}\nc tt = package.Prim.tt\n"
            ),
            "c tt = package.Prim.tt\n",
        ),
        // a line brings the constructor's type under the constructor's name
        (
            format!("from Prim use Dec as yes\n\nabbrev a : yes ({unit})\na = Prim.yes tt\n"),
            "a = Prim.yes tt\n",
        ),
        // an `open` line further down brings the name
        (
            format!(
                "record R : Type 0 where\n  tt : {unit}\n\nabbrev r : R\nr = record {{ tt = Prim.tt }}\n\nopen r use tt\n\nabbrev a : {unit}\na = tt\n"
            ),
            "r = record { tt = Prim.tt }\n",
        ),
        (
            format!(
                "record R : Type 0 where\n  tt : {unit}\n\nabbrev mk : {unit} → R\nmk u = record {{ tt = u }}\n\nabbrev a : {unit}\na = tt\n  where\n    b : {unit}\n    b = Prim.tt\n    open mk b use tt\n"
            ),
            "b = Prim.tt\n",
        ),
        // an item that a stated line brings goes by that line's name, though the prelude's is shorter
        (
            format!(
                "from Prim use rw as rewrite\n\nabbrev c : (x : {unit}) → Id ({unit}) x x → Id ({unit}) x x\nc x p = rewrite p p\n"
            ),
            "c x p = rewrite p p\n",
        ),
    ];
    antt_terms::with_large_stack(move |stack| {
        let path = std::path::Path::new("Main.antt");
        for (text, line) in cases {
            let first =
                super::entry::printed(path, &text, stack, None, false).expect("it is driven");
            assert!(first.print.text.contains(line), "{}", first.print.text);
            assert!(!first.print.incomplete, "{}", first.print.text);
            reads_back(path, &first, true, stack, None)
                .unwrap_or_else(|(what, said)| panic!("{what}: {said}"));
        }
    });
}

/// An argument that is spelled as the word of another shape of its tactic is escaped.
#[test]
fn an_argument_that_is_spelled_as_a_tactics_word_is_escaped() {
    let text = "abbrev a : (only : Unit {0}) → Unit {0}\na only = search (only)\n\nabbrev b : Unit {0} → Unit {0}\nb = search only\n";
    antt_terms::with_large_stack(move |stack| {
        let path = std::path::Path::new("Main.antt");
        let first = super::entry::printed(path, text, stack, None, false).expect("it is driven");
        for line in ["a only = search «only»\n", "b = search only\n"] {
            assert!(first.print.text.contains(line), "{}", first.print.text);
        }
        reads_back(path, &first, true, stack, None)
            .unwrap_or_else(|(what, said)| panic!("{what}: {said}"));
    });
}

/// An opened name that hides another is respelled where the print may write that other above the line, since a reader refuses it there.
#[test]
fn an_opened_name_gives_way_to_what_is_written_above_it() {
    let head = "record R : Type 0 where\n  y : Unit {0}\n\nabbrev mk : Unit {0} → R\nmk u = record { y = u }\n\n";
    let uses = "from Prim use tt as x\n\n";
    let a = "abbrev a : Unit {0}\na = x\n";
    let cases = [
        (
            format!("{uses}{head}abbrev r : R\nr = mk tt\n\nopen r use y as x\n\n{a}"),
            "open r use y as x'",
        ),
        (
            format!("{uses}{head}open mk tt use y as x\n\n{a}"),
            "use y as x\n",
        ),
        (
            format!(
                "{head}abbrev x : Unit {{0}}\nx = tt\n\n{a}  where\n    open mk x use y as x\n"
            ),
            "open mk x use y as x'",
        ),
    ];
    // (the hidden definition of a value is named after the line's first name, so its name moves too)
    let of_a_term =
        format!("{uses}{head}abbrev b : Unit {{0}}\nb = tt\n\nopen mk b use y as x\n\n{a}");
    antt_terms::with_large_stack(move |stack| {
        let path = std::path::Path::new("Main.antt");
        for (text, line) in cases {
            let first =
                super::entry::printed(path, &text, stack, None, false).expect("it is driven");
            assert!(first.print.text.contains(line), "{}", first.print.text);
            reads_back(path, &first, false, stack, None)
                .unwrap_or_else(|(what, said)| panic!("{what}: {said}"));
        }
        let first = super::entry::printed(path, &of_a_term, stack, None, false).expect("driven");
        let print = &first.print;
        assert!(print.text.contains("use y as x'"), "{}", print.text);
        assert!(
            print.read_otherwise.is_empty() && !print.incomplete,
            "{print:?}"
        );
    });
}

/// `Prim` leads to what the prelude brings, and to no module below it: an item of `Prim.Axiom` that no line brings gets a line of the print's own, like another module's.
#[test]
fn no_path_leads_through_prim_to_a_module_below_it() {
    let mut c = Citing::of(&[("Prim.Axiom", "")]);
    let lem = c.item("Prim.Axiom", "Lem");
    c.cites("a", lem);
    assert_eq!(
        c.printed(),
        format!("{OWN}use Prim.Axiom\n\nabbrev pub a : Type 1\na = Axiom.Lem\n")
    );
}

/// A binder of a `mod _` block's header that is respelled there, and that an author's words in a later group cite: they are written by its new name.
#[test]
fn a_blocks_binder_that_was_respelled_is_cited_by_its_new_name() {
    let mut c = Citing::over("x", &[("lib.Nat", NAT)], &[]);
    let nat = c.item("lib.Nat", "ℕ");
    let first = Var::given(&mut c.h.names, &nm("x"), BY, AT).expect("a name");
    let second = Var::given(&mut c.h.names, &nm("x"), BY, AT).expect("a name");
    let mut header = c.h.b.module_group(&[]);
    let params = [first, second].map(|name| Bind::Named {
        name,
        kind: BinderKind::Explicit,
        ty: header.global(nat, AT),
    });
    let block = header.module_header(params.into(), AT).expect("a header");
    for (name, cited) in [("a", first), ("b", second)] {
        let scope = GuestScope {
            locals: vec![(nm("x"), cited)],
            ..GuestScope::default()
        };
        c.h.define_under(&[&block], (name, false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, 1), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
    }
    let print = c.printed();
    for line in [
        "mod _ (x : Nat.ℕ) (x' : Nat.ℕ) where\n",
        "  a = x\n",
        "  b = x'\n",
    ] {
        assert!(print.contains(line), "{line}{print}");
    }
}

const ARITH: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\ninfixl 7 ◌*◌\nabbrev pub ◌*◌ : ℕ → ℕ → ℕ\nzero * n = zero\nsuc m * n = n + m * n\n\nabbrev pub one : ℕ\none = suc zero\n";

/// The host lent an author an operator under a fixity other than its row's: what was read by the lent fixity is written by the row's, in parentheses. (Bare, `(a + b) * c` would be read as `a + b * c`, and admitted.)
#[test]
fn an_operand_that_holds_an_operator_stands_in_parentheses() {
    let text = "suc zero + suc zero times zero";
    let mut c = Citing::over(text, &[("lib.Arith", ARITH)], &[]);
    let (nat, zero) = (c.item("lib.Arith", "ℕ"), c.item("lib.Arith", "zero"));
    let star = c.item("lib.Arith", "◌*◌");
    // (the module declares `times`, so no line may bring `_times_`)
    c.h.define(("times", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let mut scope = lent("lib.Arith", None, &["zero", "suc", "◌+◌"]);
    let loose = Fixity {
        assoc: Assoc::Left,
        level: 5,
    };
    (scope.globals).push(crate::scope::Import::lent(
        &nm("◌times◌"),
        star,
        Some(loose),
    ));
    c.h.define(("n", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(
        print.ends_with("n = (Arith.suc Arith.zero + Arith.suc Arith.zero) * Arith.zero\n"),
        "{print}"
    );
}

/// A variable that was respelled for the sake of an item stays respelled, though an author's words that the walk comes to later cite it by its old spelling.
/// Here the words stand in another arena than the binder, a `where` function's.
#[test]
fn a_variable_that_was_respelled_stays_so() {
    let mut c = Citing::over("one", &[("lib.Arith", ARITH)], &[]);
    c.headed(&[], &[stated("lib.Arith.one")]);
    let (nat, plus) = (c.item("lib.Arith", "ℕ"), c.item("lib.Arith", "◌+◌"));
    let one = c.item("lib.Arith", "one");
    let h = &mut c.h;
    let x = Var::generated(&mut h.names, &nm("one"), BY, AT).expect("a hint");
    let scope = GuestScope {
        locals: vec![(nm("one"), x)],
        ..GuestScope::default()
    };
    let helper = h.names.given(&nm("helper"), BY, AT).expect("a name");
    let mut w = h.b.group(&[], &[]);
    let body = (h.entry).term(&mut h.names, &mut w, Span::new(0, 3), &scope);
    w.clause(Lhs::Alias, body.expect("it reads"), Vec::new(), AT);
    let ty = w.global(nat, AT);
    let w = w.where_function(helper, ty).expect("a where-function");
    let mut g = h.b.group(&[], &[]);
    let sum = g.global(plus, AT);
    let item = g.global(one, AT);
    let sum = g.app(sum, Argument::Explicit(item), AT);
    let called = g.where_ref(helper, AT);
    let sum = g.app(sum, Argument::Explicit(called), AT);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(Pat::var(x))],
        head_parts: vec![AT],
    };
    g.clause(lhs, sum, vec![w], AT);
    let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
    let ty = arrow(&mut g, dom, cod);
    let f = h.names.given(&nm("f"), BY, AT).expect("a name");
    let out = h
        .entry
        .submit(&h.names, &g.function(f, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.printed();
    for line in ["f one' = Arith.◌+◌ one helper\n", "    helper = one'\n"] {
        assert!(print.contains(line), "{line}{print}");
    }
}

/// A `do` block looks `◌>>=◌` up, and does not write it. Here the module declares that name itself, and the host lent the author another's: the tree has that one applied, and
/// so has the print. (The block's bytes, read back, would take the module's own, and be admitted.)
#[test]
fn what_a_do_block_looked_up_is_written_though_the_module_declares_that_name() {
    let text = "do x ← zero; suc x";
    let mut c = Citing::over(text, &[("lib.Do", DO)], &[]);
    let nat = c.item("lib.Do", "ℕ");
    c.h.define(("◌>>=◌", false), |h, g| {
        let m = Var::given(&mut h.names, &nm("m"), BY, AT).expect("a name");
        let f = Var::given(&mut h.names, &nm("f"), BY, AT).expect("a name");
        let [n1, n2, n3, n4] = [(); 4].map(|()| g.global(nat, AT));
        let (step, first) = (arrow(g, n1, n2), g.local(m, AT));
        let rest = arrow(g, step, n3);
        (
            arrow(g, n4, rest),
            g.lam(vec![LamBind::Name(m), LamBind::Name(f)], first, AT),
        )
    });
    let scope = lent("lib.Do", None, &["zero", "suc", "◌>>=◌"]);
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    let said = "-- in `one` its author wrote:\n\
                --   do x ← zero; suc x\nabbrev pub one";
    assert!(print.contains(said), "{print}");
    assert!(
        print.ends_with("one = Do.◌>>=◌ Do.zero λ x. Do.suc x\n"),
        "{print}"
    );
}

/// Bytes that spell a name escaped are held as the name that they spell: `«foo»` is `foo`.
#[test]
fn a_name_that_a_stretch_writes_escaped_is_held_like_any() {
    let text = "«foo»";
    let mut c = Citing::over(text, &[("lib.Arith", ARITH)], &[]);
    let (nat, zero) = (c.item("lib.Arith", "ℕ"), c.item("lib.Arith", "zero"));
    let one = c.item("lib.Arith", "one");
    c.h.define(("foo", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let mut scope = GuestScope::default();
    (scope.globals).push(crate::scope::Import::lent(&nm("foo"), one, None));
    c.h.define(("x", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.ends_with("x = Arith.one\n"), "{print}");
}

const PARTS: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev pub plus : ℕ\nplus = zero\n\nabbrev pub f : ℕ → ℕ → ℕ\nf a b = a\n\ninfixl 6 ◌plus◌\nabbrev pub ◌plus◌ : (ℕ → ℕ → ℕ) → ℕ → ℕ\n◌plus◌ g n = n\n";

/// A bare name of a stretch that is spelled like a part of an operator which the print has in force, and the stretch's scope had not: a reader asks for parts
/// before anything else, so the name stands in parentheses.
#[test]
fn a_name_of_a_stretch_that_is_spelled_like_a_part_stands_in_parentheses() {
    let text = "f plus zero";
    let mut c = Citing::over(text, &[("lib.P", PARTS)], &[]);
    let lines = ["ℕ", "zero", "plus", "f", "◌plus◌"].map(|name| stated(&format!("lib.P.{name}")));
    c.headed(&[], &lines);
    let nat = c.item("lib.P", "ℕ");
    let scope = lent("lib.P", None, &["f", "plus", "zero"]);
    c.h.define(("x", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.ends_with("x = f (plus) zero\n"), "{print}");
}

const SPEC_U: &str = "abbrev pub U : Type 0\nU = Unit {0}\n\npub record R : Type 0 where\n  pub tt : U\n\nabbrev pub rec : R\nrec = record { tt = Prim.tt }\n";

/// A declaration under a generated name is a bare name of the print's too, and hides the head of a path. (The module's own `tt` hides the bare name.)
#[test]
fn a_generated_declaration_hides_the_head_of_a_path() {
    let mut c = Citing::of(&[("lib.Spec", SPEC_U)]);
    let lines = ["U", "R", "rec"].map(|name| stated(&format!("lib.Spec.{name}")));
    c.headed(&[], &lines);
    let (u, r) = (c.item("lib.Spec", "U"), c.item("lib.Spec", "R"));
    let rec = c.item("lib.Spec", "rec");
    let tt = c.h.entry.prelude().named("tt")[0].global;
    c.h.define(("Prim", true), |_, g| (g.global(r, AT), g.global(rec, AT)));
    c.h.define(("tt", false), |_, g| (g.global(r, AT), g.global(rec, AT)));
    c.h.define(("b", false), |_, g| (g.global(u, AT), g.global(tt, AT)));
    let print = c.h.entry.printed();
    assert!(
        print.text.ends_with("b = package.Prim.tt\n"),
        "{}",
        print.text
    );
}

/// Constructors that share a name which the module has declared for something else are brought under the next spelling that is free, the same for them all. Where no one name can
/// serve them, since they are operators of two fixities, the group gets no print.
#[test]
fn constructors_whose_shared_name_means_something_else_are_brought_under_another() {
    let mut c = Citing::of(&[("lib.A", LA), ("lib.B", LB)]);
    let (ta, cons) = (c.item("lib.A", "A"), c.item("lib.A", "◌∙◌"));
    let (nil_a, nil_b) = (c.item("lib.A", "nil"), c.item("lib.B", "nil"));
    c.h.define(("nil", false), |_, g| {
        let f = g.constructor_ref(vec![cons], AT);
        let (a, b) = (
            g.constructor_ref(vec![nil_a], AT),
            g.constructor_ref(vec![nil_a], AT),
        );
        let f = g.app(f, Argument::Explicit(a), AT);
        (g.global(ta, AT), g.app(f, Argument::Explicit(b), AT))
    });
    c.h.define(("x", false), |_, g| {
        (g.global(ta, AT), g.constructor_ref(vec![nil_a, nil_b], AT))
    });
    let print = c.printed();
    for said in [
        "from lib.A use nil as nil'\n",
        "from lib.B use nil as nil'\n",
        "nil = A.◌∙◌ A.nil A.nil\n",
        "x = nil'\n",
    ] {
        assert!(print.contains(said), "{said}{print}");
    }
    let other = "infixl 7 ◌∙◌\npub data D : Type 0 where\n  ◌∙◌ : D → D → D\n";
    let mut c = Citing::of(&[("lib.A", LA), ("lib.D", other)]);
    let (ta, nil) = (c.item("lib.A", "A"), c.item("lib.A", "nil"));
    let both = vec![c.item("lib.A", "◌∙◌"), c.item("lib.D", "◌∙◌")];
    c.h.define(("◌∙◌", false), |_, g| {
        (g.global(ta, AT), g.constructor_ref(vec![nil], AT))
    });
    c.h.define(("x", false), |_, g| {
        let [l, r] = [(); 2].map(|()| Some(g.constructor_ref(vec![nil], AT)));
        (
            g.global(ta, AT),
            g.op_app(OpHead::Con(both), vec![AT], vec![l, r], AT),
        )
    });
    let print = c.h.entry.printed();
    let said = "-- `x` is left out of this print (no verdict changes): no name here means each of the constructors that share a name in it, and that name means something else here\n";
    assert!(
        print.incomplete && print.text.contains(said),
        "{}",
        print.text
    );
}

const TU: &str =
    "pub data U : Type 0 where\n  b : U\n\npub data T : Type 0 where\n  a : T\n  s : U → T\n";

/// `f p̄ = body`, with `body` read from the whole text in `scope`, and each of `params` a variable with its type.
fn a_function_over(
    c: &mut Citing,
    text: &str,
    scope: &GuestScope<'static>,
    params: &[(Var<'static>, GlobalId)],
    cod: GlobalId,
) {
    let h = &mut c.h;
    let mut g = h.b.group(&[], &[]);
    let body = (h.entry).term(&mut h.names, &mut g, Span::new(0, text.len()), scope);
    let lhs = Lhs::Patterns {
        pats: (params.iter())
            .map(|(x, _)| ArgPat::explicit(Pat::var(*x)))
            .collect(),
        head_parts: vec![AT],
    };
    g.clause(lhs, body.expect("it reads"), Vec::new(), AT);
    let mut ty = g.global(cod, AT);
    for (_, dom) in params.iter().rev() {
        let dom = g.global(*dom, AT);
        ty = arrow(&mut g, dom, ty);
    }
    let f = h.names.given(&nm("f"), BY, AT).expect("a name");
    let out = h
        .entry
        .submit(&h.names, &g.function(f, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
}

/// A pattern's variable that an author wrote, spelled like a constructor that the print has and the author's scope had not: a reader would match the constructor, so it is
/// respelled.
#[test]
fn a_patterns_variable_of_an_authors_that_a_reader_would_match_is_respelled() {
    let text = "elim t [ a ↦ u | s b ↦ b ]";
    let mut c = Citing::over(text, &[("lib.T", TU)], &[]);
    c.headed(
        &[],
        &["T", "U", "b"].map(|name| stated(&format!("lib.T.{name}"))),
    );
    let (tt, tu) = (c.item("lib.T", "T"), c.item("lib.T", "U"));
    let t = Var::given(&mut c.h.names, &nm("t"), BY, AT).expect("a name");
    let u = Var::given(&mut c.h.names, &nm("u"), BY, AT).expect("a name");
    let mut scope = lent("lib.T", None, &["a", "s"]);
    scope.locals = vec![(nm("t"), t), (nm("u"), u)];
    a_function_over(&mut c, text, &scope, &[(t, tt), (u, tu)], tu);
    let print = c.printed();
    assert!(
        print.ends_with("f t u = elim t [ T'.a ↦ u | T'.s b' ↦ b' ]\n"),
        "{print}"
    );
}

/// A projection that an author writes as a dotted name is written as the print writes a projection.
#[test]
fn a_dotted_projection_of_an_authors_is_a_projection() {
    let rec = "from lib.Nat use ℕ\n\npub record Q : Type 0 where\n  pub g : ℕ\n";
    let mut c = Citing::over("r.g", &[("lib.Nat", NAT), ("lib.Rec", rec)], &[]);
    let (nat, q) = (c.item("lib.Nat", "ℕ"), c.item("lib.Rec", "Q"));
    let r = Var::given(&mut c.h.names, &nm("r"), BY, AT).expect("a name");
    let scope = GuestScope {
        locals: vec![(nm("r"), r)],
        ..GuestScope::default()
    };
    a_function_over(&mut c, "r.g", &scope, &[(r, q)], nat);
    let print = c.printed();
    assert!(print.ends_with("f r = r.g\n"), "{print}");
}

/// A definition stands bare before the dot of a projection, unless it is written as a path or a module has its name too.
#[test]
fn a_definition_that_a_dot_would_lead_past_stands_in_parentheses() {
    let rec = "from lib.Nat use ℕ, zero\n\npub q : ℕ × ℕ\nq = (zero, zero)\n";
    let q_a_module = UseLine {
        rename: Some(nm("q")),
        ..stated("lib.Nat")
    };
    for (uses, wanted) in [
        (vec![stated("lib.Rec.q")], "f = q.0\n"),
        (vec![stated("lib.Rec")], "f = (Rec.q).0\n"),
        (vec![stated("lib.Rec.q"), q_a_module], "f = (q).0\n"),
    ] {
        let mut c = Citing::of(&[("lib.Nat", NAT), ("lib.Rec", rec)]);
        c.headed(&[], &uses);
        let (nat, q) = (c.item("lib.Nat", "ℕ"), c.item("lib.Rec", "q"));
        c.h.define(("f", false), |_, g| {
            let q = g.global(q, AT);
            (g.global(nat, AT), g.proj_n(q, 0, AT))
        });
        let print = c.printed();
        assert!(print.ends_with(wanted), "{print}");
    }
}

/// A field cited as a function, where the header brings the record by a `use` line and has no line for its module: the print adds a line for the module, and writes the
/// record's name once. That is the name under which the module's table has the record, which need not be the record's own.
#[test]
fn a_field_behind_its_record_has_the_records_name_once() {
    let m = "pub data T : Type 0 where\n  t : T\n\npub record R : Type 0 where\n  pub f : T\n";
    let pass = "pub from lib.M use R as S\npub from lib.M use T\n";
    let own: (&[_], &[_]) = (&[("lib.M", m)], &[]);
    let passed_on: (&[_], &[_]) = (&[("lib.Pass", pass)], &[("lib.M", m)]);
    for (module, record, text, (stated_files, others), wanted) in [
        ("lib.M", "R", "R.f", own, "get = M.R.f\n"),
        ("lib.Pass", "S", "S.f", passed_on, "get = Pass.S.f\n"),
    ] {
        let mut c = Citing::over(text, stated_files, others);
        c.headed(
            &[],
            &[record, "T"].map(|name| stated(&format!("{module}.{name}"))),
        );
        let (r, t) = (c.item(module, record), c.item(module, "T"));
        let scope = lent(module, None, &[record, "T"]);
        c.h.define(("get", false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
            let (dom, cod) = (g.global(r, AT), g.global(t, AT));
            (arrow(g, dom, cod), body.expect("it reads"))
        });
        let print = c.printed();
        assert!(print.contains(wanted), "{print}");
    }
}

/// Behind `unfold` the grammar takes names alone, and a reader asks for no operator's parts: a name that is spelled like one stays as it is.
#[test]
fn a_name_behind_unfold_takes_no_parentheses() {
    let text = "unfold plus in plus'";
    let parts = format!("{PARTS}\npub plus' : ℕ\nplus' = zero\n");
    let mut c = Citing::over(text, &[("lib.P", &parts)], &[]);
    let lines = ["ℕ", "plus", "plus'", "◌plus◌"].map(|name| stated(&format!("lib.P.{name}")));
    c.headed(&[], &lines);
    let nat = c.item("lib.P", "ℕ");
    let scope = lent("lib.P", None, &["plus", "plus'"]);
    c.h.define(("x", false), |h, g| {
        // (abstract: in a body that other modules can unfold, the print's `unfold … in` would be refused as text)
        g.set_abstract();
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.ends_with(&format!("x = {text}\n")), "{print}");
}

/// An author's words of several lines stand above their group line by line, each as a comment.
#[test]
fn an_authors_words_of_several_lines_stand_above_their_group() {
    let text = "do x ← none; y ← do z ← x; suc z\n   suc y";
    let mut c = Citing::over(text, &[("lib.Do", DO)], &[]);
    let (nat, zero) = (c.item("lib.Do", "ℕ"), c.item("lib.Do", "zero"));
    // (the module declares `none`, so a reader would not take the bytes for the item that the host lent under that name)
    c.h.define(("none", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let mut scope = lent("lib.Do", None, &["zero", "suc", "◌>>=◌"]);
    rename_item(&mut scope.uses[0], "none");
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    let below =
        "its author wrote:\n--   do x ← none; y ← do z ← x; suc z\n--      suc y\nabbrev pub one";
    assert!(print.contains(below), "{print}");
    let written = "one = do\n  x ← Do.zero\n  y ← do z ← x; Do.suc z\n  Do.suc y\n";
    assert!(print.ends_with(written), "{print}");
}

/// Here the host lent `◌*◌` under its own name and a looser fixity than its row's. A line of the print's own brings the operator, with the row's fixity: under that a reader
/// would group the author's words otherwise, which the kernel would admit. The print has the tree's grouping, in parentheses, and reads back.
#[test]
fn what_an_author_wrote_under_a_lent_fixity_keeps_its_grouping() {
    let text = "suc zero + suc zero * zero";
    let mut c = Citing::over(text, &[("lib.Arith", ARITH)], &[]);
    let (nat, star) = (c.item("lib.Arith", "ℕ"), c.item("lib.Arith", "◌*◌"));
    let mut scope = lent("lib.Arith", None, &["zero", "suc", "◌+◌"]);
    let loose = Fixity {
        assoc: Assoc::Left,
        level: 5,
    };
    (scope.globals).push(crate::scope::Import::lent(&nm("◌*◌"), star, Some(loose)));
    c.h.define(("n", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    let said = "-- in `n` its author wrote:\n\
                --   suc zero + suc zero * zero\n";
    assert!(print.contains(said), "{print}");
    assert!(
        print.ends_with("n = (Arith.suc Arith.zero + Arith.suc Arith.zero) * Arith.zero\n"),
        "{print}"
    );
}

/// What the net evens out before it compares: the numerals `0` and `1`, which a host builds as numbers and a text's reader takes for a dimension's ends until
/// the elaborator wants a number. And it stands an application of an operator with no place at all, which a host can build.
#[test]
fn the_net_evens_out_what_means_the_same() {
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    let (nat, plus) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "◌+◌"));
    c.h.define(("n", false), |_, g| {
        let (f, zero, one) = (g.global(plus, AT), g.numeral("0", AT), g.numeral("1", AT));
        let f = g.app(f, Argument::Explicit(zero), AT);
        (g.global(nat, AT), g.app(f, Argument::Explicit(one), AT))
    });
    let print = c.h.entry.printed();
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    let (nat, plus) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "◌+◌"));
    let mut g = c.h.b.group(&[], &[]);
    let body = g.op_app(OpHead::Global(plus), vec![], vec![], AT);
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let [n1, n2, n3] = [(); 3].map(|()| g.global(nat, AT));
    let ty = arrow(&mut g, n2, n3);
    let ty = arrow(&mut g, n1, ty);
    let name = c.h.names.given(&nm("n"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.h.entry.printed();
    assert!(print.text.contains("n = "), "{}", print.text);
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// A header of a `mod _` block that is too wide is broken between its binder groups, with as many groups on a line as fit. The block's members stand two columns past
/// the header's first line all the same, and the print reads back. So it is for a `data` and a `record` head.
#[test]
fn a_wide_head_is_broken_between_its_binder_groups() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let path = root.join("fixtures/surface/accept/signatures/SharedConstructors.antt");
    let group = |name: &str| format!("({name} : N → N → N → N → N)");
    let groups = |names: &[&str]| names.iter().map(|n| group(n)).collect::<Vec<_>>().join(" ");
    let all = groups(&["a", "b", "c", "d", "e"]);
    let text = format!(
        "pub data N : Type 0 where
  z : N

mod _ {all} where
  pub g : N
  g = z

pub data D {all} : Type 0 where
  d : D a b c d e

pub record R {all} : Type 0 where
  pub f : N
"
    );
    let stack = antt_terms::StackBudget::UNLIMITED;
    let driven = super::entry::printed(&path, &text, stack, None, false).expect("it is driven");
    let (three, two) = (groups(&["a", "b", "c"]), groups(&["d", "e"]));
    for (head, end, member) in [
        ("mod _", "where", "pub g : N"),
        ("pub data D", ": Type 0 where", "d : D a b c d e"),
        ("pub record R", ": Type 0 where", "pub f : N"),
    ] {
        let broken = format!("\n{head} {three}\n    {two} {end}\n  {member}\n");
        assert!(driven.print.text.contains(&broken), "{}", driven.print.text);
    }
    assert!(
        driven
            .print
            .text
            .lines()
            .all(|l| l.chars().count() <= crate::fmt::WIDTH),
        "{}",
        driven.print.text
    );
    reads_back(&path, &driven, true, stack, None).unwrap_or_else(|said| panic!("{said:?}"));
}

/// A list written as a nest, `◌∷◌ a (◌∷◌ b …)`, has a line for each level that does not fit, and stands no further in past the deepest margin. The print
/// reads back, and `antt fmt` leaves it as it is.
#[test]
fn a_deep_nest_stays_within_the_width() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let path = root.join("fixtures/surface/accept/signatures/SharedConstructors.antt");
    let nest = |items: usize| {
        (0..items).fold("[]".to_string(), |tail, n| {
            let item = if n % 3 == 0 { "(s z)" } else { "z" };
            match n {
                0 => format!("◌∷◌ {item} {tail}"),
                _ => format!("◌∷◌ {item} ({tail})"),
            }
        })
    };
    let text = format!(
        "pub data N : Type 0 where
  z : N
  s : N → N

pub data L : Type 0 where
  [] : L
  ◌∷◌ : N → L → L

pub deep : L
deep = {}

pub shallow : L
shallow = {}
",
        nest(400),
        nest(12)
    );
    antt_terms::with_large_stack(move |stack| {
        let driven = super::entry::printed(&path, &text, stack, None, false).expect("it is driven");
        let print = &driven.print.text;
        assert!(
            print
                .lines()
                .all(|l| l.chars().count() <= crate::fmt::WIDTH),
            "{print}"
        );
        let (deep, shallow) = print
            .split_once("pub shallow : L")
            .expect("two definitions");
        assert!(deep.lines().count() < 900, "{}", deep.lines().count());
        assert!(
            shallow.contains("\nshallow = ◌∷◌ z (\n    ◌∷◌ z"),
            "{shallow}"
        );
        reads_back(&path, &driven, true, stack, None).unwrap_or_else(|said| panic!("{said:?}"));
    });
}

/// A λ with more binders than a line holds. They are filled: alone, as an argument in brackets, where the binders share a type, and where the λ is a
/// statement of a `do` block by itself; and binders of every kind. The print reads back, and `antt fmt` leaves it as it is.
#[test]
fn a_lambda_with_more_binders_than_a_line_holds_is_filled() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let path = root.join("fixtures/surface/accept/signatures/SharedConstructors.antt");
    let names: Vec<String> = (0..24)
        .map(|k| format!("a-routine-of-a-crate-{k}"))
        .collect();
    let text = format!(
        "pub data N : Type 0 where
  z : N
  s : N → N

pub many : {}N
many = λ {}. s (s a-routine-of-a-crate-0)

pub inside : ({}N) → N
inside f = z

pub applied : N
applied = s (inside (λ {}. s a-routine-of-a-crate-23))

pub shared : {}N
shared = λ ({} : N). z

infixl 1 ◌>>=◌
abbrev pub ◌>>=◌ : {{A B : Type 0}} → A → (A → B) → B
m >>= f = f m

pub a-statement : {}N
a-statement = do
  x ← z
  λ {}. x

pub record R : Type 0 where
  pub x : N
  pub y : N

pub all : {{A : Type 0}} → {{B : Type 0}} → N → N → N → N × N → R → N × N → R → N → N → A → B → N
all = λ {{A}} {{B = Other}} (a-first-name-of-a-group a-second-name-of-a-group : N) (a-name-by-itself-in-a-group : N) (first-of-the-pair, second-of-the-pair) record {{ x = first-of-the-record; y = second-of-the-record }} ((first-of-the-annotated, second-of-the-annotated) : N × N) (record {{ x = x-of-the-annotated; y = y-of-the-annotated }} : R) _ _ a-plain-name-at-the-end the-last-name-of-them-all. z

pub few : N → N → N
few = λ a b. s a
",
        "N → ".repeat(24),
        names.join(" "),
        "N → ".repeat(24),
        names.join(" "),
        "N → ".repeat(24),
        names.join(" "),
        "N → ".repeat(24),
        names.join(" ")
    );
    antt_terms::with_large_stack(move |stack| {
        let driven = super::entry::printed(&path, &text, stack, None, false).expect("it is driven");
        let print = &driven.print.text;
        assert!(
            print
                .lines()
                .all(|l| l.chars().count() <= crate::fmt::WIDTH),
            "{print}"
        );
        assert!(
            print.contains("\nmany =\n    λ a-routine-of-a-crate-0 a-routine-of-a-crate-1 a-routine-of-a-crate-2 a-routine-of-a-crate-3\n        a-routine-of-a-crate-4 "),
            "{print}"
        );
        assert!(print.contains("\nfew = λ a b. s a\n"), "{print}");
        reads_back(&path, &driven, true, stack, None).unwrap_or_else(|said| panic!("{said:?}"));
    });
}

/// Three more places where binders can pass a line's width: a chain of λs with a binder each, which may be broken after a dot; the names in a bracket of
/// a function type that share a type; and a λ before a list that is itself too wide for a line. There the binders are filled, and the list is opened on the next line. The print reads back, and `antt fmt` leaves it as it is.
#[test]
fn binders_are_filled_in_a_chain_of_lambdas_in_a_bracket_and_before_a_wide_list() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let path = root.join("fixtures/surface/accept/signatures/SharedConstructors.antt");
    let names: Vec<String> = (0..24)
        .map(|k| format!("a-routine-of-a-crate-{k}"))
        .collect();
    let (arrows, chain, uses, names) = (
        "N → ".repeat(24),
        names.iter().map(|n| format!("λ {n}. ")).collect::<String>(),
        names
            .iter()
            .map(|n| format!("F {n} → "))
            .collect::<String>(),
        names.join(" "),
    );
    let text = format!(
        "pub data N : Type 0 where
  z : N
  s : N → N

pub a_chain : {arrows}N
a_chain = {chain}s a-routine-of-a-crate-0

pub in-a-bracket : ({names} : N) → N
in-a-bracket = λ {names}. z

pub data F (n : N) : Type 0 where
  f : F n

pub in-braces : {{{names} : N}} → {uses}N
in-braces = λ {}. z

pub record R : Type 0 where
  pub the-first-field-of-the-record : N
  pub the-second-field-of-the-record : N
  pub the-third-field-of-the-record : N

pub before-a-list : {arrows}R
before-a-list = λ {names}. record {{ the-first-field-of-the-record = a-routine-of-a-crate-0; the-second-field-of-the-record = a-routine-of-a-crate-1; the-third-field-of-the-record = z }}

pub few : N → N → N
few = λ a. λ b. s a
",
        "_ ".repeat(24).trim_end()
    );
    antt_terms::with_large_stack(move |stack| {
        let driven = super::entry::printed(&path, &text, stack, None, false).expect("it is driven");
        let print = &driven.print.text;
        assert!(
            print
                .lines()
                .all(|l| l.chars().count() <= crate::fmt::WIDTH),
            "{print}"
        );
        assert!(
            print.contains("\na_chain = λ a-routine-of-a-crate-0. λ a-routine-of-a-crate-1. λ a-routine-of-a-crate-2.\n    λ a-routine-of-a-crate-3. "),
            "{print}"
        );
        assert!(
            print.contains(" a-routine-of-a-crate-23.\n      record {\n        the-first-field-of-the-record = a-routine-of-a-crate-0;\n")
                && print.contains("\n        the-third-field-of-the-record = z;\n      }\n"),
            "{print}"
        );
        assert!(print.contains("\nfew = λ a. λ b. s a\n"), "{print}");
        assert!(driven.errors.is_empty(), "{:?}", driven.errors);
        reads_back(&path, &driven, true, stack, None).unwrap_or_else(|said| panic!("{said:?}"));
    });
}

/// A chain of projections that is longer than a line is broken
/// before the brackets that it goes on behind: as an argument, in a type, in an item of an opened list, and in a chain of numbered projections. The print reads back,
/// and `antt fmt` leaves it as it is. A chain that a line holds stays whole.
#[test]
fn a_chain_of_projections_that_is_longer_than_a_line_is_filled() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let path = root.join("fixtures/surface/accept/signatures/SharedConstructors.antt");
    let record = |k: usize| {
        let before = k - 1;
        format!("pub record R{k} : Type 0 where\n  pub the-state-before : R{before}\n\n")
    };
    let pair = |k: usize| {
        let before = k - 1;
        format!("abbrev pub P{k} : Type 0\nP{k} = N × P{before}\n\n")
    };
    let (records, pairs) = (
        (1..=12).map(record).collect::<String>(),
        (1..=40).map(pair).collect::<String>(),
    );
    let (chain, seconds) = (".the-state-before".repeat(12), ".1".repeat(40));
    let text = format!(
        "pub data N : Type 0 where
  z : N
  s : N → N

pub record R0 : Type 0 where
  pub x : N

{records}pub T : N → Type 0
T n = N

pub in-brackets : R12 → N
in-brackets c = s (c{chain}).x

pub in-a-type : (c : R12) → T (c{chain}).x → N
in-a-type c t = z

pub in-an-item : R12 → N × N × N
in-an-item c = (z, (c{chain}).x, s z)

abbrev pub P0 : Type 0
P0 = N × N

{pairs}pub by-numbers : P40 → N
by-numbers p = (p{seconds}).0

pub record Inner : Type 0 where
  pub the-first-field-of-the-inner-record : N
  pub the-second-field-of-the-inner-record : N

pub record Outer : Type 0 where
  pub the-field-that-holds-the-inner-record : Inner
  pub other : N

pub beside-a-list : R12 → Outer
beside-a-list c = record {{ the-field-that-holds-the-inner-record = record {{ the-first-field-of-the-inner-record = z; the-second-field-of-the-inner-record = z }}; other = (c{chain}).x }}

pub short : R2 → N
short c = c.the-state-before.the-state-before.x
"
    );
    antt_terms::with_large_stack(move |stack| {
        let driven = super::entry::printed(&path, &text, stack, None, false).expect("it is driven");
        let print = &driven.print.text;
        assert!(
            print
                .lines()
                .all(|l| l.chars().count() <= crate::fmt::WIDTH),
            "{print}"
        );
        let three = ".the-state-before".repeat(3);
        assert!(
            print.contains(&format!("\n    s\n      (((c{three}\n        ){three}\n")),
            "{print}"
        );
        assert!(
            print.contains(&format!("(z,\n    (((c{three}\n      ){three}\n")),
            "{print}"
        );
        // (a record that does not fit behind its field's name is opened there)
        assert!(
            print.contains("\n  the-field-that-holds-the-inner-record = record {\n    the-first-field-of-the-inner-record = z;\n"),
            "{print}"
        );
        assert!(
            print.contains("\nshort c = c.the-state-before.the-state-before.x\n"),
            "{print}"
        );
        assert!(driven.errors.is_empty(), "{:?}", driven.errors);
        reads_back(&path, &driven, true, stack, None).unwrap_or_else(|said| panic!("{said:?}"));
    });
}

/// A head inside a block is broken by its own margin: its further lines stand four columns past its first line, and its members two. A group that holds a list goes to
/// the next line whole, if it fits there; more groups may follow it on that line. One that is too wide for a line is broken on lines of its own.
#[test]
fn a_nested_head_and_a_group_that_holds_a_list() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let path = root.join("fixtures/surface/accept/signatures/SharedConstructors.antt");
    let group = |name: &str| format!("({name} : N → N → N → N → N)");
    let groups = |names: &[&str]| names.iter().map(|n| group(n)).collect::<Vec<_>>().join(" ");
    const LIST: &str = "(p : (i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ])";
    const WIDE: &str = "(p : (i : 𝕀) → N [ i = 0 ↦ longnameofaconstantthatisquitelong | i = 1 ↦ longnameofaconstantthatisquitelong ])";
    let text = format!(
        "pub data N : Type 0 where
  z : N

mod _ {} where
  mod _ {} where
    pub k : N
    k = z

mod _ {} {LIST} (w : N) where
  pub l : N
  l = z

pub longnameofaconstantthatisquitelong : N
longnameofaconstantthatisquitelong = z

mod _ {} {WIDE} {} where
  pub m : N
  m = z
",
        groups(&["a", "b", "c", "d", "e"]),
        groups(&["f", "g", "h", "i", "j"]),
        groups(&["q", "r", "s"]),
        groups(&["t"]),
        groups(&["u", "v"]),
    );
    let stack = antt_terms::StackBudget::UNLIMITED;
    let driven = super::entry::printed(&path, &text, stack, None, false).expect("it is driven");
    let nested = format!(
        "\n  mod _ {}\n      {} where\n    pub k : N\n",
        groups(&["f", "g", "h"]),
        groups(&["i", "j"])
    );
    assert!(driven.print.text.contains(&nested), "{}", driven.print.text);
    let with_a_list = format!(
        "\nmod _ {}\n    {LIST} (w : N) where\n  pub l : N\n",
        groups(&["q", "r", "s"])
    );
    assert!(
        driven.print.text.contains(&with_a_list),
        "{}",
        driven.print.text
    );
    // (the groups after it begin a line)
    let opened = format!(
        "\nmod _ {}\n    (p : (i : 𝕀)\n      → N [\n        | i = 0 ↦ longnameofaconstantthatisquitelong\n        | i = 1 ↦ longnameofaconstantthatisquitelong\n      ])\n    {} where\n  pub m : N\n",
        groups(&["t"]),
        groups(&["u", "v"])
    );
    assert!(driven.print.text.contains(&opened), "{}", driven.print.text);
    reads_back(&path, &driven, true, stack, None).unwrap_or_else(|said| panic!("{said:?}"));
}

/// One binder group that is too wide by itself has a line of its own, and is broken as a type is.
#[test]
fn a_binder_group_that_is_too_wide_is_broken_by_itself() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let path = root.join("fixtures/surface/accept/signatures/SharedConstructors.antt");
    let arrows = vec!["N"; 30].join(" → ");
    let text = format!(
        "pub data N : Type 0 where
  z : N

mod _ (f : {arrows}) where
  pub g : N
  g = z
"
    );
    let stack = antt_terms::StackBudget::UNLIMITED;
    let driven = super::entry::printed(&path, &text, stack, None, false).expect("it is driven");
    assert!(
        driven
            .print
            .text
            .contains("\nmod _\n    (f : N\n      → N\n")
            && driven.print.text.contains(" where\n  pub g : N\n"),
        "{}",
        driven.print.text
    );
    reads_back(&path, &driven, true, stack, None).unwrap_or_else(|said| panic!("{said:?}"));
}

/// Several data types share the constructor `◌∷◌`, whose one fixity line the tree has at each of them. The print writes the line once: a check refuses a second one
/// in a block, in a `mutual` block there, and in a `mod _` block there, whose lines join its surroundings' when it ends. (Driving the print group by
/// group does not show that; the net found it.)
#[test]
fn a_fixity_line_that_several_types_share_is_written_once() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let path = root.join("fixtures/surface/accept/signatures/SharedConstructors.antt");
    let fixture = std::fs::read_to_string(&path).expect("a fixture");
    let nested = "infixr 5 ◌∷◌
data L : Type 0 where
  nil : L
  ◌∷◌ : L → L → L

mod _ (A : Type 0) where
  data W : Type 0 where
    wnil : W
    ◌∷◌ : A → W → W

mutual
  data E : Type 0 where
    enil : E
    ◌∷◌ : L → O → E

  data O : Type 0 where
    one : L → E → O
";
    let stack = antt_terms::StackBudget::UNLIMITED;
    for text in [&*fixture, nested] {
        let Some(driven) = super::entry::printed(&path, text, stack, None, false) else {
            let c = crate::session::check_file(text, stack);
            let said: Vec<_> = (c.decls.iter())
                .flat_map(|d| {
                    d.errors
                        .iter()
                        .map(|e| (d.name.clone(), e.message.finding()))
                })
                .collect();
            let stopped = c.stopped.map(|e| e.message.finding());
            panic!("it is not driven: {stopped:?} {said:?}");
        };
        let admitted = driven.statuses.iter().all(|(_, s)| *s == Status::Admitted);
        assert!(admitted, "{:?}", driven.errors);
        let print = driven.print;
        let lines = print.text.matches("infixr 5 ◌∷◌\n").count();
        assert_eq!(lines, 1, "{}", print.text);
        assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
        let main = ("Main".to_string(), print.text.clone());
        let mut resolve = MemoryModules(Map::from_iter([main]));
        let checked = check_modules(&["Main".to_string()], &mut resolve, CheckOptions::on(stack));
        assert!(checked.expect("it opens").accepted(), "{}", print.text);
    }
}

/// `pick`, which antt's own scope checker would read as something other than what was built (`a_hypothesis_that_a_respelling_would_bring_into_reach_costs_the_group_its_print` says why), and
/// `outside = pick`.
fn one_that_is_read_otherwise_and_one_that_cites_it() -> Citing {
    const TU: &str = "pub data T : Type 0 where\n  t0 : T\n\npub data U : Type 0 where\n  u0 : U\n";
    let mut c = Citing::of(&[("lib.TU", TU)]);
    let (t, u) = (c.item("lib.TU", "T"), c.item("lib.TU", "U"));
    let search = c.h.entry.prelude().named("search")[0].global;
    let ty = move |g: &mut Group<'static>| {
        let [d0, d1, d2, cod] = [t, t, u, t].map(|ty| g.global(ty, AT));
        let ty = arrow(g, d2, cod);
        let ty = arrow(g, d1, ty);
        arrow(g, d0, ty)
    };
    let pick = c.h.define(("pick", false), |h, g| {
        let mut given = |name: &str| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
        let binds = [given("y"), given("x"), given("x")].map(LamBind::Name);
        let call = g.tactic(search, 1, AT, Vec::new(), AT);
        (ty(g), g.lam(binds.into(), call, AT))
    });
    c.h.define(("outside", false), |_, g| (ty(g), g.global(pick, AT)));
    c
}

/// A group that would be read as something else is left out, with a line; one that the reader then refuses stays, under a line that says so. Here `outside` cites `pick`, which is left out: the
/// reader finds no `pick`. Beside it, two things that read back: three members of one `mod _` block, of which the later ones cite the first as their sibling, with no parameter, and a group
/// outside that cites one of them; and two blocks with one header, the second's member giving the parameter. (A block that is entered again is refused: `a_block_is_filled_once`.)
#[test]
fn what_would_be_read_as_something_else_is_left_out_and_what_is_refused_stays() {
    type Block = (Var<'static>, crate::build::Module<'static>);
    let header = |c: &mut Citing| -> Block {
        let mut header = c.h.b.module_group(&[]);
        let a = Var::given(&mut c.h.names, &nm("A"), BY, AT).expect("a name");
        let param = Bind::Named {
            name: a,
            kind: BinderKind::Explicit,
            ty: header.universe(Level::num(0), AT),
        };
        (a, header.module_header(vec![param], AT).expect("a header"))
    };
    // `f : A → A`, `f = λ x. x`
    let member = |c: &mut Citing, (a, block): &Block| {
        c.h.define_under(&[block], ("f", false), |h, g| {
            let (dom, cod) = (g.local(*a, AT), g.local(*a, AT));
            let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
            let body = g.local(x, AT);
            (arrow(g, dom, cod), g.lam(vec![LamBind::Name(x)], body, AT))
        })
    };
    // `h : A → A`, `h = f`, or `h = f A`
    let cites = |c: &mut Citing, (a, block): &Block, f: GlobalId, given: bool| {
        c.h.define_under(&[block], ("h", false), |_, g| {
            let (dom, cod) = (g.local(*a, AT), g.local(*a, AT));
            let (f, p) = (g.global(f, AT), g.local(*a, AT));
            let body = if given {
                g.app(f, Argument::Explicit(p), AT)
            } else {
                f
            };
            (arrow(g, dom, cod), body)
        })
    };
    // `k : ℕ`, `k = let y = f in zero`
    let drops = |c: &mut Citing, (_, block): &Block, f: GlobalId| {
        let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
        c.h.define_under(&[block], ("k", false), |h, g| {
            let y = Var::given(&mut h.names, &nm("y"), BY, AT).expect("a name");
            let parts = Let {
                pat: LetBind::Name(y),
                ty: None,
                value: g.global(f, AT),
                body: g.constructor_ref(vec![zero], AT),
            };
            (g.global(nat, AT), g.let_(parts, AT))
        });
    };
    {
        // (one block, filled at once)
        let mut c = Citing::of(&[("lib.Nat", NAT)]);
        let one = header(&mut c);
        let f = member(&mut c, &one);
        let h = cites(&mut c, &one, f, false);
        drops(&mut c, &one, f);
        // `outside : (B : Type 0) → B → B`, `outside = h`
        c.h.define(("outside", false), |host, g| {
            let b = Var::given(&mut host.names, &nm("B"), BY, AT).expect("a name");
            let (dom, cod) = (g.local(b, AT), g.local(b, AT));
            let cod = arrow(g, dom, cod);
            let of_b = Bind::Named {
                name: b,
                kind: BinderKind::Explicit,
                ty: g.universe(Level::num(0), AT),
            };
            (g.pi(vec![of_b], cod, AT), g.global(h, AT))
        });
        c.printed();
    }
    let print = one_that_is_read_otherwise_and_one_that_cites_it()
        .h
        .entry
        .printed();
    let line = "-- `pick` is left out of this print (no verdict changes): antt's own scope checker would read it as something other than what was built\n";
    assert!(print.text.contains(line), "{}", print.text);
    let refusal = "the scope checker refuses it: `pick` is not in scope";
    let line = format!(
        "-- `outside` does not read back as it stands here (no verdict changes): {refusal}\n"
    );
    assert!(
        print.text.contains(&line) && print.incomplete,
        "{}",
        print.text
    );
    assert!(print.text.ends_with("outside = pick\n"), "{}", print.text);
    let listed = [("outside".to_string(), refusal.to_string())];
    assert_eq!(print.read_otherwise, listed, "{}", print.text);
    let mut c = Citing::of(&[]);
    let (first, second) = (header(&mut c), header(&mut c));
    let f = member(&mut c, &first);
    cites(&mut c, &second, f, true);
    c.printed();
}

/// A tactic takes the variables in reach in the order in which they are bound, whenever the host made their names and wherever it placed them: so the print, in which
/// the names stand in that order, reads back to the same kernel items, and two builds of one tree are one definition. `search` finds
/// both variables fit. The host binds `x` outside `y`, by a λ or by a clause's patterns. Their names are given, `y` made before `x` or after it; or written, `y` standing before `x` in the host's text or after it.
#[test]
fn a_tactic_takes_what_is_in_reach_in_the_order_in_which_it_is_bound() {
    #[derive(Clone, Copy, Debug)]
    enum Names {
        Given { y_first: bool },
        Written { y_first: bool },
    }
    let ways = [false, true].map(|y_first| [Names::Given { y_first }, Names::Written { y_first }]);
    for by_patterns in [false, true] {
        let mut held = Vec::new();
        for names in ways.as_flattened() {
            let mut c = Citing::over("x y x", &[("lib.Nat", NAT)], &[]);
            let nat = c.item("lib.Nat", "ℕ");
            let search = c.h.entry.prelude().named("search")[0].global;
            let mut g = c.h.b.group(&[], &[]);
            let table = &mut c.h.names;
            let (x, y) = match *names {
                Names::Given { y_first: true } => {
                    let y = Var::given(table, &nm("y"), BY, AT).expect("a name");
                    (Var::given(table, &nm("x"), BY, AT).expect("a name"), y)
                }
                Names::Given { y_first: false } => {
                    let x = Var::given(table, &nm("x"), BY, AT).expect("a name");
                    (x, Var::given(table, &nm("y"), BY, AT).expect("a name"))
                }
                Names::Written { y_first } => {
                    let at = if y_first { 4 } else { 0 };
                    let x = Var::named(table, &nm("x"), Span::new(at, at + 1)).expect("a name");
                    (
                        x,
                        Var::named(table, &nm("y"), Span::new(2, 3)).expect("a name"),
                    )
                }
            };
            let [n1, n2, n3] = [(); 3].map(|()| g.global(nat, AT));
            let ty = arrow(&mut g, n2, n3);
            let ty = arrow(&mut g, n1, ty);
            let call = g.tactic(search, 1, AT, Vec::new(), AT);
            match by_patterns {
                true => {
                    let lhs = Lhs::Patterns {
                        pats: [x, y].map(|v| ArgPat::explicit(Pat::var(v))).into(),
                        head_parts: vec![AT],
                    };
                    g.clause(lhs, call, Vec::new(), AT);
                }
                false => {
                    let body = g.lam(vec![LamBind::Name(x), LamBind::Name(y)], call, AT);
                    g.clause(Lhs::Alias, body, Vec::new(), AT);
                }
            }
            let name = c.h.names.given(&nm("pick"), BY, AT).expect("a name");
            let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
            assert!(out.refused.is_none(), "{names:?}: {:?}", out.refused);
            held.push(c.h.entry.held_so_far());
            c.printed();
        }
        assert!(
            held.iter().all(|h| *h == held[0]),
            "by patterns: {by_patterns}"
        );
    }
}

/// So too under a match, where the clause compiler's context has an order of its own (it binds `k` again after the matched constructor's field `m`) and the clause's
/// body is read a second time in another: `f k (suc m) = search`, built with given names of which `k` is made before `m` or after it, or
/// with written ones of which `m` stands first in the host's text. Each is admitted, all are one definition, and the print reads back to it.
#[test]
fn under_a_match_too_a_tactic_goes_by_where_each_is_bound() {
    let mut held = Vec::new();
    for way in 0..3 {
        let mut c = Citing::over("m k", &[("lib.Nat", NAT)], &[]);
        let (nat, zero, suc) = (
            c.item("lib.Nat", "ℕ"),
            c.item("lib.Nat", "zero"),
            c.item("lib.Nat", "suc"),
        );
        let search = c.h.entry.prelude().named("search")[0].global;
        let mut g = c.h.b.group(&[], &[]);
        let table = &mut c.h.names;
        let given = |table: &mut NameTable<'static, 'static>, name: &str| {
            Var::given(table, &nm(name), BY, AT).expect("a name")
        };
        let (m, k) = match way {
            0 => {
                let m = given(table, "m");
                (m, given(table, "k"))
            }
            1 => {
                let k = given(table, "k");
                (given(table, "m"), k)
            }
            _ => {
                let k = Var::named(table, &nm("k"), Span::new(2, 3)).expect("a name");
                (
                    Var::named(table, &nm("m"), Span::new(0, 1)).expect("a name"),
                    k,
                )
            }
        };
        let k0 = given(table, "k");
        let [n1, n2, n3] = [(); 3].map(|()| g.global(nat, AT));
        let ty = arrow(&mut g, n2, n3);
        let ty = arrow(&mut g, n1, ty);
        let at_zero = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), AT);
        let lhs = Lhs::Patterns {
            pats: vec![ArgPat::explicit(Pat::var(k0)), ArgPat::explicit(at_zero)],
            head_parts: vec![AT],
        };
        let body = g.local(k0, AT);
        g.clause(lhs, body, Vec::new(), AT);
        let at_suc = g.pat_con(
            PatHead::Con(vec![suc]),
            vec![ArgPat::explicit(Pat::var(m))],
            AT,
        );
        let lhs = Lhs::Patterns {
            pats: vec![ArgPat::explicit(Pat::var(k)), ArgPat::explicit(at_suc)],
            head_parts: vec![AT],
        };
        let call = g.tactic(search, 1, AT, Vec::new(), AT);
        g.clause(lhs, call, Vec::new(), AT);
        let name = c.h.names.given(&nm("f"), BY, AT).expect("a name");
        let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
        assert!(out.refused.is_none(), "{way}: {:?}", out.refused);
        held.push(c.h.entry.held_so_far());
        c.printed();
    }
    assert!(held.iter().all(|h| *h == held[0]));
}

/// The order goes by the call and not by the name. A host may bind one name at several places: here `x` and `y` are bound by `λ y x` in one component of a pair
/// and by `λ x y` in the other, by the same two names or by four. The trees are alike, and so are their keys: so are the proofs.
#[test]
fn a_name_that_is_bound_at_two_places_is_taken_by_where_it_is_bound_at_each() {
    let mut held = Vec::new();
    for shared in [true, false] {
        let mut c = Citing::of(&[("lib.Nat", NAT)]);
        let nat = c.item("lib.Nat", "ℕ");
        let search = c.h.entry.prelude().named("search")[0].global;
        c.h.define(("picks", false), |h, g| {
            let mut given =
                |name: &str| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
            let (y1, x1) = (given("y"), given("x"));
            let (x2, y2) = if shared {
                (x1, y1)
            } else {
                (given("x"), given("y"))
            };
            let binary = |g: &mut Group<'static>| {
                let [n1, n2, n3] = [(); 3].map(|()| g.global(nat, AT));
                let cod = arrow(g, n2, n3);
                arrow(g, n1, cod)
            };
            let kinds = [binary(g), binary(g)].map(|ty| Bind::Domain {
                kind: BinderKind::Explicit,
                ty,
                marker: AT,
            });
            let picks = [(y1, x1), (x2, y2)].map(|(outer, inner)| {
                let call = g.tactic(search, 1, AT, Vec::new(), AT);
                g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], call, AT)
            });
            (g.times(kinds.into(), AT), g.tuple(picks.into(), AT))
        });
        held.push(c.h.entry.held_so_far());
        c.printed();
    }
    assert_eq!(held[0], held[1]);
}

/// Written and given names are merged. The host binds `x`, whose name it gave, and hands antt an author's text `λ y. search` to read under it: the inner, written
/// `y` is the last bound, as in the print.
#[test]
fn a_written_name_inside_a_given_one_is_the_last_bound() {
    let text = "λ y. search";
    let mut c = Citing::over(text, &[("lib.Nat", NAT)], &[]);
    let nat = c.item("lib.Nat", "ℕ");
    c.h.define(("pick", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let mut scope = lent("lib.Nat", None, &[]);
        scope.locals.push((nm("x"), x));
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        let [n1, n2, n3] = [(); 3].map(|()| g.global(nat, AT));
        let ty = arrow(g, n2, n3);
        (
            arrow(g, n1, ty),
            g.lam(vec![LamBind::Name(x)], body.expect("it reads"), AT),
        )
    });
    let print = c.printed();
    assert!(print.ends_with("pick = λ x. λ y. search\n"), "{print}");
}

/// A check of antt's own that fails while the print is read costs the reading, and nothing else: the failure is listed among what was caught, the list and a line at
/// the print's end say that the print has not been read back, and the verdicts and the rest of the text are as they would be.
#[test]
fn a_fault_in_the_reading_of_the_print_costs_the_reading_alone() {
    use crate::report::CaughtDuring;
    use crate::session::{Fault, FaultAt, with_planted_fault};
    let built = || {
        let mut h = Host::over("");
        h.define(("first", false), |_, g| {
            (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
        });
        (h.entry.printed(), h.entry.finish(&h.names))
    };
    let fault = Fault {
        declaration: crate::print::THE_MODULE.to_string(),
        at: FaultAt::Printing,
    };
    let ((print, fin), (whole, _)) = (with_planted_fault(fault, built), built());
    assert!((fin.report.decls.iter()).all(|d| d.status == Status::Admitted));
    let caught: Vec<_> = (fin.report.caught.iter())
        .map(|c| (c.declaration.as_str(), c.during))
        .collect();
    let module = crate::print::THE_MODULE;
    assert_eq!(caught, [(module, CaughtDuring::PrintingWhatWasBuilt)]);
    let line = "\n-- antt's own scope checker has not read this print back, or not all of it: the stack ran out on this run, or a check of antt's own failed\n";
    assert_eq!(print.text, format!("{}{line}", whole.text));
    assert!(!print.incomplete);
    let [(name, how)] = &print.read_otherwise[..] else {
        panic!("{:?}", print.read_otherwise);
    };
    assert!(
        name == module && how.starts_with("antt's reading of the print stopped"),
        "{how}"
    );
    assert_eq!(whole.read_otherwise, Vec::new());
}

/// A group that the reader refuses stays, under a line that says so. Here the session has refused `f`, so a line stands for it, and an author's text cites it: the reader
/// finds no `f`. (As it was built the group was skipped, for the sake of `f`: a line says that too.)
#[test]
fn a_group_that_the_reader_refuses_stays_under_a_line() {
    let mut c = Citing::over("f", &[], &[]);
    // (a use of a variable that nothing binds)
    let mut g = c.h.b.group(&[], &[]);
    let loose = Var::given(&mut c.h.names, &nm("x"), BY, AT).expect("a name");
    let (ty, body) = (g.universe(Level::num(1), AT), g.local(loose, AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("f"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_some());
    let mut scope = GuestScope::default();
    let f = crate::scope::Import::lent(&nm("f"), out.minted[0].1, None);
    scope.globals.push(f);
    let mut g = c.h.b.group(&[], &[]);
    let body = (c.h.entry).term(&mut c.h.names, &mut g, Span::new(0, 1), &scope);
    g.clause(Lhs::Alias, body.expect("it reads"), Vec::new(), AT);
    let ty = g.universe(Level::num(1), AT);
    let name = c.h.names.given(&nm("cites"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.h.entry.printed();
    let refusal = "the scope checker refuses it: `f` is not in scope";
    let above = format!(
        "-- `cites` does not read back as it stands here (no verdict changes): {refusal}\n"
    );
    let skipped = "-- antt refused `cites` as it was built: the module's report says why\n";
    let group = format!(
        "-- in `cites` its author wrote:\n--   f\n{skipped}{above}abbrev pub cites : Type 1\ncites = f\n"
    );
    assert!(print.text.ends_with(&group), "{}", print.text);
    let listed = [("cites".to_string(), refusal.to_string())];
    assert_eq!(print.read_otherwise, listed, "{}", print.text);
}

/// The same for a record that names `f` below an `open` line with `*`: the reader does not take `f` for a field that the line may bring.
#[test]
fn a_record_that_the_reader_refuses_below_a_star_stays_under_a_line() {
    let lib = "pub record P : Type 0 where\n";
    let mut c = Citing::over("f", &[("lib.P", lib)], &[]);
    let mut g = c.h.b.group(&[], &[]);
    let loose = Var::given(&mut c.h.names, &nm("x"), BY, AT).expect("a name");
    let (ty, body) = (g.universe(Level::num(1), AT), g.local(loose, AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("f"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    let mut scope = GuestScope::default();
    let f = crate::scope::Import::lent(&nm("f"), out.minted[0].1, None);
    scope.globals.push(f);
    let (mut g, parent) = (c.h.b.group(&[], &[]), c.item("lib.P", "P"));
    let [p, x] = ["p", "x"].map(|f| Var::given(&mut c.h.names, &nm(f), BY, AT).expect("a name"));
    let of_p = g.global(parent, AT);
    g.field_decl(p, of_p, None);
    g.last_field_is_opened(true);
    let of_x = (c.h.entry).term(&mut c.h.names, &mut g, Span::new(0, 1), &scope);
    g.field_decl(x, of_x.expect("it reads"), None);
    let ty = g.universe(Level::num(0), AT);
    let name = c.h.names.given(&nm("R"), BY, AT).expect("a name");
    (c.h.entry).submit(&c.h.names, &g.record(name, Vec::new(), ty).expect("closes"));
    let print = c.h.entry.printed();
    let refusal = "the scope checker refuses it: `f` is not in scope";
    let listed = [("R".to_string(), refusal.to_string())];
    assert_eq!(print.read_otherwise, listed, "{}", print.text);
    let line =
        format!("-- `R` does not read back as it stands here (no verdict changes): {refusal}\n");
    assert!(print.text.contains(&line), "{}", print.text);
    let end = "pub open p use *\n  pub x : f\n";
    assert!(print.text.ends_with(end), "{}", print.text);
}

/// A tactic reaches only what a text could write where its call stands. Here `y`, `x` and `x` are bound, the first two at the goal's type: as built the outer `x` is
/// hidden, and `search` takes `y`. The print has to respell one `x`, which brings the other into reach: read back, `search` would take it, and the
/// kernel would admit that. The net sees that, and a line stands for the group.
#[test]
fn a_hypothesis_that_a_respelling_would_bring_into_reach_costs_the_group_its_print() {
    const TU: &str = "pub data T : Type 0 where\n  t0 : T\n\npub data U : Type 0 where\n  u0 : U\n";
    let mut c = Citing::of(&[("lib.TU", TU)]);
    let (t, u) = (c.item("lib.TU", "T"), c.item("lib.TU", "U"));
    let search = c.h.entry.prelude().named("search")[0].global;
    c.h.define(("pick", false), |h, g| {
        let mut given = |name: &str| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
        let binds = [given("y"), given("x"), given("x")].map(LamBind::Name);
        let [d0, d1, d2, cod] = [t, t, u, t].map(|ty| g.global(ty, AT));
        let ty = arrow(g, d2, cod);
        let ty = arrow(g, d1, ty);
        let call = g.tactic(search, 1, AT, Vec::new(), AT);
        (arrow(g, d0, ty), g.lam(binds.into(), call, AT))
    });
    let print = c.h.entry.printed();
    let line = "-- `pick` is left out of this print (no verdict changes): antt's own scope checker would read it as something other than what was built\n";
    assert!(
        print.text.ends_with(line) && print.incomplete,
        "{}",
        print.text
    );
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// No text ends a product in `(a b : A)`, so the print writes `A` again, under `a`, which a tactic in `A` would reach. A line stands for the group.
#[test]
fn a_tactic_in_the_type_that_a_products_last_component_shares_costs_the_group_its_print() {
    const TF: &str =
        "pub data T : Type 0 where\n  t0 : T\n\npub data F (t : T) : Type 0 where\n  f0 : F t\n";
    let mut c = Citing::of(&[("lib.TF", TF)]);
    let (t, f) = (c.item("lib.TF", "T"), c.item("lib.TF", "F"));
    let search = c.h.entry.prelude().named("search")[0].global;
    c.h.define(("both", false), |h, g| {
        let mut given = |name: &str| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
        let [y, a, b] = [given("y"), given("a"), given("b")];
        let (head, call) = (g.global(f, AT), g.tactic(search, 1, AT, Vec::new(), AT));
        let first = Bind::Named {
            name: a,
            kind: BinderKind::Explicit,
            ty: g.app(head, Argument::Explicit(call), AT),
        };
        let product = g.times(vec![first, Bind::Again { name: b }], AT);
        let (from, to) = (g.global(t, AT), g.universe(Level::num(0), AT));
        (
            arrow(g, from, to),
            g.lam(vec![LamBind::Name(y)], product, AT),
        )
    });
    let print = c.h.entry.printed();
    assert!(
        print.text.contains("-- `both` is left out") && print.incomplete,
        "{}",
        print.text
    );
}

/// A blank in the value of a `let` belongs to a hole below it if whoever fills the hole can use the definition (spec §5.7): by its name, or, where a host built the tree and the binder's name is
/// generated, by its `Var`, which nothing hides. So `h = let x : ℕ = _ in ?` fares alike whichever name `x` has: with the option it is assumed with its hole, and what
/// cites it is admitted. And the print fares as what was built. It gives a generated binder a name; were that the name of a nearer or a farther `let` of the hole's context, one of the two
/// would be hidden from whoever fills the hole in the print. antt's own scope checker sees that, and the binder gets the next name. (Formerly the blank of a generated
/// `x` was an obligation of its own, `h` had no kernel item, and `after` was skipped, while the print, which names `x`, was assumed; and a given `x` under a generated one was hidden in the print
/// alone. Neither had a line.)
#[test]
fn a_blank_in_a_let_above_a_hole_belongs_to_the_hole_whatever_name_the_binder_has() {
    // (Whether each `let`'s binder is generated: the one with the blank, and one below it that has the same spelling or hint. `part`: the first is `let (x , o) : D _ × ℕ = (mk , zero)`,
    // where the blank stands in the type of the part `x`.)
    let run = |part: bool, outer: bool, inner: Option<bool>| {
        let lib = format!("{NAT}\npub data D : ℕ → Type 0 where\n  mk : {{n : ℕ}} → D n\n");
        let files = vec![("lib.Nat".to_string(), lib)];
        let lines = [ImportLine {
            module: "lib.Nat".to_string(),
            at: AT,
        }];
        let opts = || CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        };
        let mut resolve = MemoryModules(files.iter().cloned().collect());
        let mut entry = Entry::open("Main", &lines, &mut resolve, opts()).expect("opens");
        entry.prints();
        let h = Host {
            b: entry.builder(),
            names: NameTable::unbranded(""),
            entry,
        };
        let mut c = Citing { h, files };
        let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
        let (d, mk) = (c.item("lib.Nat", "D"), c.item("lib.Nat", "mk"));
        type Body<'a> = &'a dyn Fn(&mut Citing, &mut Group<'static>) -> Node;
        let submit = |c: &mut Citing, name: &str, body: Body<'_>| {
            let mut g = c.h.b.group(&[], &[]);
            let (ty, body) = (g.global(nat, AT), body(c, &mut g));
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let name = c.h.names.given(&nm(name), BY, AT).expect("a name");
            let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            (
                out.minted[0].1,
                (out.reports[0].status, out.reports[0].assumed),
            )
        };
        let x = |c: &mut Citing, generated: bool| match generated {
            true => Var::generated(&mut c.h.names, &nm("x"), BY, AT).expect("a hint"),
            false => Var::given(&mut c.h.names, &nm("x"), BY, AT).expect("a name"),
        };
        let (h, of_h) = submit(&mut c, "h", &|c, g| {
            let mut body = g.hole(None, None, AT);
            if let Some(generated) = inner {
                let parts = Let {
                    pat: LetBind::Name(x(c, generated)),
                    ty: Some(g.global(nat, AT)),
                    value: g.constructor_ref(vec![zero], AT),
                    body,
                };
                body = g.let_(parts, AT);
            }
            let parts = match part {
                false => Let {
                    pat: LetBind::Name(x(c, outer)),
                    ty: Some(g.global(nat, AT)),
                    value: g.placeholder(AT),
                    body,
                },
                true => {
                    let o = Var::given(&mut c.h.names, &nm("o"), BY, AT).expect("a name");
                    let (head, blank) = (g.global(d, AT), g.placeholder(AT));
                    let of = |ty| Bind::Domain {
                        kind: BinderKind::Explicit,
                        ty,
                        marker: AT,
                    };
                    let both = vec![
                        of(g.app(head, Argument::Explicit(blank), AT)),
                        of(g.global(nat, AT)),
                    ];
                    let value = vec![
                        g.constructor_ref(vec![mk], AT),
                        g.constructor_ref(vec![zero], AT),
                    ];
                    Let {
                        pat: LetBind::Tuple(vec![
                            TuplePattern::name(x(c, outer)),
                            TuplePattern::name(o),
                        ]),
                        ty: Some(g.times(both, AT)),
                        value: g.tuple(value, AT),
                        body,
                    }
                }
            };
            g.let_(parts, AT)
        });
        let (_, of_after) = submit(&mut c, "after", &|_, g| g.global(h, AT));
        let print = c.h.entry.printed();
        assert!(print.read_otherwise.is_empty(), "{}", print.text);
        let main = ("Main".to_string(), print.text.clone());
        let mut resolve = MemoryModules(c.files.into_iter().chain([main]).collect());
        let checked = check_modules(&["Main".to_string()], &mut resolve, opts()).expect("it opens");
        let read: Vec<_> = (checked.module("Main").expect("reported").decls.iter())
            // (with an undecided blank a text's definition stands in and a host's does not)
            .map(|d| match d.depends_on_refused.is_empty() {
                true => (d.status, d.stands_in_with_holes()),
                false => (Status::Skipped, false),
            })
            .collect();
        assert_eq!(
            read,
            [of_h, of_after],
            "{part} {outer} {inner:?}:\n{}",
            print.text
        );
        (of_h, of_after)
    };
    let belongs = ((Status::HasHoles, true), (Status::Admitted, false));
    for (outer, inner) in [
        (false, None),
        (true, None),
        (true, Some(true)),
        (true, Some(false)),
        (false, Some(true)),
    ] {
        assert_eq!(run(false, outer, inner), belongs, "{outer} {inner:?}");
        assert_eq!(
            run(true, outer, inner),
            belongs,
            "a part: {outer} {inner:?}"
        );
    }
    // (of two written alike the nearer hides the other, in the tree as in the print)
    assert_eq!(
        run(false, false, Some(false)),
        ((Status::HasHoles, false), (Status::Skipped, false))
    );
}

/// …and only a `let` counts there. Here a host cites the outer of two given binders `x` of a λ beside a hole, so the print has to respell one of the two, and the outer one, hidden as it was built,
/// is in reach in the print. No verdict hangs on that: a blank in a λ's binder stands in the hole's context, in reach or not. The print stands, and reads back; under a `let` too, whose own
/// binder is the only one that counts. (A tactic's call in the hole's place would cost the group its print.)
#[test]
fn a_variable_that_a_respelling_brings_into_a_holes_reach_costs_nothing() {
    for under_a_let in [false, true] {
        let mut c = Citing::of(&[("lib.Nat", NAT)]);
        let [nat, zero, plus] = ["ℕ", "zero", "◌+◌"].map(|name| c.item("lib.Nat", name));
        let mut g = c.h.b.group(&[], &[]);
        let [outer, inner] =
            [(); 2].map(|()| Var::given(&mut c.h.names, &nm("x"), BY, AT).expect("a name"));
        let places = vec![Some(g.local(outer, AT)), Some(g.hole(None, None, AT))];
        let sum = g.op_app(OpHead::Global(plus), vec![AT], places, AT);
        let mut body = g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], sum, AT);
        if under_a_let {
            let parts = Let {
                pat: LetBind::Name(Var::given(&mut c.h.names, &nm("y"), BY, AT).expect("a name")),
                ty: Some(g.global(nat, AT)),
                value: g.constructor_ref(vec![zero], AT),
                body,
            };
            body = g.let_(parts, AT);
        }
        let [n1, n2, n3] = [(); 3].map(|()| g.global(nat, AT));
        let cod = arrow(&mut g, n2, n3);
        let ty = arrow(&mut g, n1, cod);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = c.h.names.given(&nm("h"), BY, AT).expect("a name");
        let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
        assert_eq!(
            out.reports[0].status,
            Status::HasHoles,
            "{:?}",
            out.reports[0].errors
        );
        let print = c.h.entry.printed();
        assert!(print.text.ends_with("λ x x'. x + ?\n"), "{}", print.text);
        assert!(
            !print.incomplete && print.read_otherwise.is_empty(),
            "{}",
            print.text
        );
    }
}

/// A hole that a host names. antt's own token of a named hole holds the `?`, and the name that a host gives cannot: the print writes `?q`, and the comparison with what is read back takes `q` and
/// `?q` for one name. A host's name may hold marks, `max_len`, and no token of a named hole does. A hole's name is no operator's, so a `_` in it marks no argument and the marks say nothing: the print
/// writes `?max_len`, and the goal is reported under that name as built and as read. (Formerly a group with a host's named hole was never printed, and a name with marks cost
/// the whole print its parse.)
#[test]
fn a_hole_that_a_host_names_is_printed() {
    let names = [
        (nm("q"), "q"),
        (
            crate::names::Name::atom("max_len").expect("an atom"),
            "max_len",
        ),
    ];
    for (given, shown) in names {
        let mut c = Citing::of(&[("lib.Nat", NAT)]);
        let nat = c.item("lib.Nat", "ℕ");
        let mut g = c.h.b.group(&[], &[]);
        let q = c.h.names.given(&given, BY, AT).expect("a name");
        let (ty, body) = (g.global(nat, AT), g.hole(Some(q), None, AT));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = c.h.names.given(&nm("h"), BY, AT).expect("a name");
        let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
        assert_eq!(
            out.reports[0].status,
            Status::HasHoles,
            "{:?}",
            out.reports[0].errors
        );
        assert_eq!(out.reports[0].goals[0].name.as_deref(), Some(shown));
        let print = c.h.entry.printed();
        assert!(
            print.text.ends_with(&format!("h = ?{shown}\n")),
            "{}",
            print.text
        );
        assert!(
            !print.incomplete && print.read_otherwise.is_empty(),
            "{}",
            print.text
        );
    }
}

/// So is a hole in code that is never elaborated, which is reported as a goal that cannot be reached: here under `i = 0` and `i = 1` at once.
#[test]
fn a_hole_that_cannot_be_reached_is_reported_without_its_names_marks() {
    use crate::build::{Cof, Dim};
    // (the hole has a place of its own in the host's text: a goal is listed by its place)
    let mut c = Citing::over("?", &[("lib.Nat", NAT)], &[]);
    let nat = c.item("lib.Nat", "ℕ");
    let mut g = c.h.b.group(&[], &[]);
    let i = Var::given(&mut c.h.names, &nm("i"), BY, AT).expect("a name");
    // `h : (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → ℕ`, `h = λ i. ?max_len`
    let [first, second] = [Dim::ZERO, Dim::ONE].map(|end| g.prf(Cof::eq(Dim::var(i), end), AT));
    let cod = g.global(nat, AT);
    let cod = arrow(&mut g, second, cod);
    let cod = arrow(&mut g, first, cod);
    let of_i = Bind::Named {
        name: i,
        kind: BinderKind::Explicit,
        ty: g.interval(AT),
    };
    let ty = g.pi(vec![of_i], cod, AT);
    let atom = crate::names::Name::atom("max_len").expect("an atom");
    let q = c.h.names.given(&atom, BY, AT).expect("a name");
    let hole = g.hole(Some(q), None, Span::new(0, 1));
    let body = g.lam(vec![LamBind::Name(i)], hole, AT);
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("h"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    // (such a goal is listed when the module ends)
    let fin = c.h.entry.finish(&c.h.names);
    let goals: Vec<_> = (fin.report.decls[0].goals.iter())
        .map(|goal| (goal.name.as_deref(), goal.unreachable.is_some()))
        .collect();
    assert_eq!(
        goals,
        [(Some("max_len"), true)],
        "{:?}",
        fin.report.decls[0].errors
    );
}

/// A hole in text that is never elaborated is listed wherever a host placed the nodes around it. In `h : [ 0 = 1 ] → ℕ`, `h = λ p. ?q` the codomain is passed over, and so is the λ: each gets its note,
/// and the hole becomes a goal that cannot be reached, so the declaration has a hole, as the text's has. (Formerly a text counted as told of already if a note stood at
/// its PLACE. With the λ at the codomain's place the hole was never listed, and the declaration passed as admitted, with `allow_holes` and without.)
#[test]
fn a_hole_that_cannot_be_reached_is_listed_wherever_a_host_places_what_stands_around_it() {
    use crate::build::{Cof, Dim};
    let [one, two, three, rest] = [0, 2, 4, 6].map(|k| Span::new(k, k + 1));
    // (the places of the hole, the λ and the codomain)
    for (hole_at, lam_at, cod_at) in [
        (rest, rest, rest),
        (one, rest, rest),
        (rest, two, rest),
        (rest, rest, three),
        (one, two, three),
    ] {
        for allow_holes in [false, true] {
            let files = vec![("lib.Nat".to_string(), NAT.to_string())];
            let lines = [ImportLine {
                module: "lib.Nat".to_string(),
                at: AT,
            }];
            let opts = CheckOptions {
                allow_holes,
                ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            };
            let mut resolve = MemoryModules(files.iter().cloned().collect());
            let entry = Entry::open("Main", &lines, &mut resolve, opts).expect("opens");
            let h = Host {
                b: entry.builder(),
                names: NameTable::unbranded("? l N r"),
                entry,
            };
            let mut c = Citing { h, files };
            let nat = c.item("lib.Nat", "ℕ");
            let mut g = c.h.b.group(&[], &[]);
            let p = Var::given(&mut c.h.names, &nm("p"), BY, rest).expect("a name");
            let dom = Bind::Domain {
                kind: BinderKind::Explicit,
                ty: g.prf(Cof::eq(Dim::ZERO, Dim::ONE), rest),
                marker: rest,
            };
            let cod = g.global(nat, cod_at);
            let ty = g.pi(vec![dom], cod, rest);
            let q = c.h.names.given(&nm("q"), BY, rest).expect("a name");
            let hole = g.hole(Some(q), None, hole_at);
            let body = g.lam(vec![LamBind::Name(p)], hole, lam_at);
            g.clause(Lhs::Alias, body, Vec::new(), rest);
            let name = c.h.names.given(&nm("h"), BY, rest).expect("a name");
            let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            let fin = c.h.entry.finish(&c.h.names);
            let d = &fin.report.decls[0];
            let goals: Vec<_> = (d.goals.iter())
                .map(|goal| (goal.name.as_deref(), goal.unreachable.is_some()))
                .collect();
            assert_eq!(
                (d.status, goals, d.notes.len()),
                (Status::HasHoles, vec![(Some("q"), true)], 2),
                "{hole_at:?} {lam_at:?} {cod_at:?} {allow_holes}"
            );
        }
    }
}

/// A binder with a generated name is in a tactic's reach, as whoever built the call can cite it; it hides nothing, and nothing hides it. The print first gives it its hint for a
/// name, under which one of two binders alike would be hidden: antt's own scope checker sees that, the spelling is struck, and the binder gets the next name of
/// the supply. The given name stays. The print reads back to the same proof.
#[test]
fn a_generated_name_hides_nothing_from_a_tactic() {
    for outer_generated in [true, false] {
        let mut c = Citing::of(&[("lib.Nat", NAT)]);
        let nat = c.item("lib.Nat", "ℕ");
        let search = c.h.entry.prelude().named("search")[0].global;
        c.h.define(("pick", false), |h, g| {
            let generated = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
            let given = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
            let (outer, inner) = match outer_generated {
                true => (generated, given),
                false => (given, generated),
            };
            let [n1, n2, n3] = [(); 3].map(|()| g.global(nat, AT));
            let ty = arrow(g, n2, n3);
            let call = g.tactic(search, 1, AT, Vec::new(), AT);
            let body = g.lam(vec![LamBind::Name(inner)], call, AT);
            (
                arrow(g, n1, ty),
                g.lam(vec![LamBind::Name(outer)], body, AT),
            )
        });
        let written = match outer_generated {
            true => "pick = λ x'. λ x. search\n",
            false => "pick = λ x. λ x'. search\n",
        };
        let print = c.printed();
        assert!(print.ends_with(written), "{print}");
    }
}

/// When the rounds are up, what the last reading asked for is done, the outcome is read once more, and what is still read otherwise gets a line at the print's end.
/// Here there are three rounds: the reading finds that `pick` would be read as something else, so `pick` is tried under other names, then with its operators in prefix form, and then left
/// out; and only the last reading finds that `outside`, which cites it, is now refused.
#[test]
fn when_the_rounds_are_up_what_is_still_read_otherwise_gets_a_line_at_the_end() {
    let mut c = one_that_is_read_otherwise_and_one_that_cites_it();
    // (the rounds after which `pick` has its two tries, and the one that leaves it out)
    crate::print::ROUNDS_IN_THIS_TEST.set(Some(3));
    let print = c.h.entry.printed();
    crate::print::ROUNDS_IN_THIS_TEST.set(None);
    let refusal = "the scope checker refuses it: `pick` is not in scope";
    let end = format!(
        "outside = pick\n\n-- `outside` does not read back as it stands here (no verdict changes): {refusal}\n"
    );
    assert!(
        print.text.ends_with(&end) && print.incomplete,
        "{}",
        print.text
    );
    assert!(
        print.text.contains("-- `pick` is left out of this print"),
        "{}",
        print.text
    );
    let listed = [("outside".to_string(), refusal.to_string())];
    assert_eq!(print.read_otherwise, listed, "{}", print.text);
}

/// What the scope checker refuses and names no group by gets a line at the print's end. Two data types share the constructor `◌∙◌`, and a host gave it two fixities, which
/// no text can say: the print has both lines. With the second type in a `mod _` block its line is refused when the block ends, which stops the
/// reading: of the group after that nothing is said. At the top level the second line is refused at once, and its type is read with the first
/// one's fixity: so the type is left out, and the refusal with it; with no round allowed both get their lines at the end.
#[test]
fn a_refusal_that_names_no_group_gets_a_line_at_the_end() {
    let built = |in_a_block: bool, rounds: Option<usize>| {
        let mut c = Citing::of(&[]);
        let mut header = c.h.b.module_group(&[]);
        let a = Var::given(&mut c.h.names, &nm("A"), BY, AT).expect("a name");
        let param = Bind::Named {
            name: a,
            kind: BinderKind::Explicit,
            ty: header.universe(Level::num(0), AT),
        };
        let block = header.module_header(vec![param], AT).expect("a header");
        for (sort, assoc, under) in [("L", Assoc::Right, false), ("R", Assoc::Left, in_a_block)] {
            let blocks: &[&crate::build::Module<'static>] = if under { &[&block] } else { &[] };
            let mut g = c.h.b.group(&[], blocks);
            let [sort, con] =
                [sort, "◌∙◌"].map(|name| c.h.names.given(&nm(name), BY, AT).expect("a name"));
            let [l, r, own] = [(); 3].map(|()| g.sibling(sort, AT));
            let ty = arrow(&mut g, r, own);
            let ty = arrow(&mut g, l, ty);
            g.constructor_decl(&[con], ty);
            g.fixity(con, Fixity { assoc, level: 5 });
            let ty = g.universe(Level::num(0), AT);
            let out =
                (c.h.entry).submit(&c.h.names, &g.data(sort, Vec::new(), ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
        }
        c.h.define(("after", false), |_, g| {
            (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
        });
        crate::print::ROUNDS_IN_THIS_TEST.set(rounds);
        let print = c.h.entry.printed();
        crate::print::ROUNDS_IN_THIS_TEST.set(None);
        print
    };
    let of_the_print = |refusal: &str| {
        format!(
            "-- this print does not read back as it stands here (no verdict changes): {refusal}\n"
        )
    };
    let module = crate::print::THE_MODULE.to_string();
    // in a block
    let print = built(true, None);
    let refusal = "the scope checker refuses it: `◌∙◌` already has a fixity in the enclosing block";
    let end = format!("after = Type 0\n\n{}", of_the_print(refusal));
    assert!(
        print.text.ends_with(&end) && print.incomplete,
        "{}",
        print.text
    );
    assert_eq!(
        print.text.matches("does not read back").count(),
        1,
        "{}",
        print.text
    );
    assert_eq!(
        print.read_otherwise,
        [(module, refusal.to_string())],
        "{}",
        print.text
    );
    // at the top level
    let print = built(false, None);
    assert!(
        print.text.contains("-- `R` is left out of this print"),
        "{}",
        print.text
    );
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
    let print = built(false, Some(0));
    let refusal = "the scope checker refuses it: `◌∙◌` already has a fixity in this block";
    let of_r = "-- `R` does not read back as it stands here (no verdict changes): it is read as another tree than was built\n";
    let (_, after) = print
        .text
        .split_once("after = Type 0\n")
        .expect("the last group");
    assert!(
        after.contains(&of_the_print(refusal)) && after.contains(of_r),
        "{}",
        print.text
    );
}

/// A `mod _` block's header stands in the tree of each group under it: so what its author wrote for the header is among the words above each of those groups. The lines
/// stand at the block's margin.
#[test]
fn what_an_author_wrote_for_a_blocks_header_stands_above_each_group_under_it() {
    // (`plus` is what the host lent `◌+◌` as; `max_sig` would make `sig` a part of an operator's name, and the module declares `sig`)
    let text = "zero plus max_sig max_sig";
    let mut c = Citing::over(text, &[("lib.Nat", NAT)], &[]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    c.h.define(("sig", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let mut scope = lent("lib.Nat", None, &["zero", "zero", "◌+◌"]);
    rename_item(&mut scope.uses[1], "max_sig");
    rename_item(&mut scope.uses[2], "◌plus◌");
    // (the header's parameter has its type from the author too: `max_sig` again, lent for `ℕ` this time)
    let mut of_the_header = lent("lib.Nat", None, &["ℕ"]);
    rename_item(&mut of_the_header.uses[0], "max_sig");
    let mut header = c.h.b.module_group(&[]);
    let a = Var::given(&mut c.h.names, &nm("a"), BY, AT).expect("a name");
    let ty = (c.h.entry).term(
        &mut c.h.names,
        &mut header,
        Span::new(18, 25),
        &of_the_header,
    );
    let param = Bind::Named {
        name: a,
        kind: BinderKind::Explicit,
        ty: ty.expect("it reads"),
    };
    let block = header.module_header(vec![param], AT).expect("a header");
    c.h.define_under(&[&block], ("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 17), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    // (a second group of the block, with no author's words but the header's, goes with it too: the header stands in its tree as well)
    c.h.define_under(&[&block], ("two", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let print = c.printed();
    let said = "mod _ (a : Nat.ℕ) where\n  \
                -- in `one` its author wrote:\n  \
                --   zero plus max_sig\n  --   max_sig\n  abbrev pub one : Nat.ℕ\n  one = Nat.zero + Nat.zero\n\n  \
                -- in `two` its author wrote:\n  \
                --   max_sig\n  abbrev pub two : Nat.ℕ\n  two = Nat.zero\n";
    assert!(print.ends_with(said), "{print}");
    assert_eq!(print.matches("mod _ ").count(), 1, "{print}");
}

/// The numbers that the list gives of two trees, for whoever looks into it, hang on the session's ids, and are no part of a print. Here no round is allowed, so that a group
/// which is read as another tree stays, under a line at the end. (The group is that of the test
/// `a_hypothesis_that_a_respelling_would_bring_into_reach_costs_the_group_its_print`.)
#[test]
fn a_line_of_the_print_has_no_numbers_of_the_sessions() {
    const TU: &str = "pub data T : Type 0 where\n  t0 : T\n\npub data U : Type 0 where\n  u0 : U\n";
    let mut c = Citing::of(&[("lib.TU", TU)]);
    let (t, u) = (c.item("lib.TU", "T"), c.item("lib.TU", "U"));
    let search = c.h.entry.prelude().named("search")[0].global;
    c.h.define(("pick", false), |h, g| {
        let mut given = |name: &str| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
        let binds = [given("y"), given("x"), given("x")].map(LamBind::Name);
        let [d0, d1, d2, cod] = [t, t, u, t].map(|ty| g.global(ty, AT));
        let ty = arrow(g, d2, cod);
        let ty = arrow(g, d1, ty);
        let call = g.tactic(search, 1, AT, Vec::new(), AT);
        (arrow(g, d0, ty), g.lam(binds.into(), call, AT))
    });
    crate::print::ROUNDS_IN_THIS_TEST.set(Some(0));
    let print = c.h.entry.printed();
    crate::print::ROUNDS_IN_THIS_TEST.set(None);
    let end = "\n-- `pick` does not read back as it stands here (no verdict changes): it is read as another tree than was built\n";
    assert!(
        print.text.ends_with(end) && print.incomplete,
        "{}",
        print.text
    );
    let [(name, how)] = &print.read_otherwise[..] else {
        panic!("{:?}", print.read_otherwise);
    };
    assert!(
        name == "pick" && how.contains("(written out as bytes"),
        "{how}"
    );
}

/// What was a `do` block is a chain of `◌>>=◌ e λ x. …` in the tree. Where it cannot be written as a block and is too long for a line, it is broken at its λs.
#[test]
fn what_was_a_do_block_is_broken_at_its_lambdas() {
    let text =
        "do a ← zero; b ← suc (suc a); c ← suc (suc b); d ← suc (suc c); e ← suc (suc d); suc e";
    let mut c = Citing::over(text, &[("lib.Do", DO)], &[]);
    let nat = c.item("lib.Do", "ℕ");
    c.h.define(("◌>>=◌", false), |h, g| {
        let m = Var::given(&mut h.names, &nm("m"), BY, AT).expect("a name");
        let f = Var::given(&mut h.names, &nm("f"), BY, AT).expect("a name");
        let [n1, n2, n3, n4] = [(); 4].map(|()| g.global(nat, AT));
        let (step, first) = (arrow(g, n1, n2), g.local(m, AT));
        let rest = arrow(g, step, n3);
        (
            arrow(g, n4, rest),
            g.lam(vec![LamBind::Name(m), LamBind::Name(f)], first, AT),
        )
    });
    let scope = lent("lib.Do", None, &["zero", "suc", "◌>>=◌"]);
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    let (_, body) = print.rsplit_once("one =").expect("the last declaration");
    let lines: Vec<&str> = body
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    let wanted = [
        "Do.◌>>=◌ Do.zero λ a. Do.◌>>=◌ (Do.suc (Do.suc a)) λ b.",
        "Do.◌>>=◌ (Do.suc (Do.suc b))",
        "λ c. Do.◌>>=◌ (Do.suc (Do.suc c)) λ d. Do.◌>>=◌ (Do.suc (Do.suc d)) λ e. Do.suc e",
    ];
    assert_eq!(lines, wanted, "{print}");
}

/// The commas of a tuple are no tokens: `antt fmt` writes them. They count in a line's width all the same: a tuple that fits its line only without them is
/// broken. One that fits with them stays on its line.
#[test]
fn what_fmt_writes_between_the_items_of_a_list_counts_in_a_lines_width() {
    let printed = |items: usize| {
        let text = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n\none : {}\none = ({})\n",
            vec!["ℕ"; items].join(" × "),
            vec!["zero"; items].join(", ")
        );
        let (path, stack) = (
            std::path::Path::new("Main.antt"),
            antt_terms::StackBudget::UNLIMITED,
        );
        let first = super::entry::printed(path, &text, stack, None, false).expect("it is driven");
        assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
        let print = first.print.text;
        let (_, body) = print.rsplit_once("one =").expect("the last declaration");
        format!("one ={body}")
    };
    // (seventeen items: 92 columns without the commas, 108 with them)
    let more = printed(17);
    let widest = more.lines().map(|l| l.chars().count()).max();
    assert!(
        more.trim_end().lines().count() == 2 && widest.is_some_and(|w| w <= crate::fmt::WIDTH),
        "{more}"
    );
    // (fifteen: 96 with them)
    let fewer = printed(15);
    assert_eq!(fewer.trim_end().lines().count(), 1, "{fewer}");
}

/// The members of a `data` or `record` block stand two columns past the head's first line, also where the print breaks the head. A field of 98
/// columns is reckoned so, and keeps its one line.
#[test]
fn a_line_under_a_broken_head_is_reckoned_at_its_own_margin() {
    let arrows = |n| vec!["N"; n].join(" → ");
    let (wide, field) = (arrows(30), format!("  pub gggg : {}", arrows(22)));
    assert_eq!(field.chars().count(), 98);
    let text = format!(
        "pub data N : Type 0 where\n  z : N\n\npub record R (f : {wide}) : Type 0 where\n{field}\n"
    );
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let driven = super::entry::printed(path, &text, stack, None, false).expect("it is driven");
    assert!(
        driven
            .print
            .text
            .contains(&format!(" : Type 0 where\n{field}\n")),
        "{}",
        driven.print.text
    );
    reads_back(path, &driven, true, stack, None).unwrap_or_else(|said| panic!("{said:?}"));
}

/// The members of a clause's `where` block stand two columns past the line that holds the `where`, which has a line of its own, two past the clause. So what stands in
/// such a block is four columns in, and is broken by that.
#[test]
fn a_line_in_a_where_block_is_reckoned_at_its_own_margin() {
    // ("    g = one + one + zero + …": 101 columns)
    let sum = ["one", "one"]
        .into_iter()
        .chain(std::iter::repeat_n("zero", 12))
        .collect::<Vec<_>>()
        .join(" + ");
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
         one : ℕ\none = suc zero\n\nf : ℕ\nf = g\n  where\n    g : ℕ\n    g = {sum}\n"
    );
    assert_eq!(format!("    g = {sum}").chars().count(), 101);
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, &text, stack, None, false).expect("it is driven");
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
    let print = first.print.text;
    let widest = print.lines().map(|l| l.chars().count()).max();
    assert!(
        print.contains("\n  where\n    g : ℕ\n") && widest.is_some_and(|w| w <= crate::fmt::WIDTH),
        "{print}"
    );
}

/// What goes on after a `do` block of several lines inside a term: the closer stays behind the last statement, and the operators behind it lead their lines.
#[test]
fn what_follows_a_do_block_inside_a_term_is_reckoned_at_its_own_margin() {
    let long = format!("{}zero{}", "suc (".repeat(9), ")".repeat(9));
    for (text, begins) in [
        (
            format!("suc (do x ← {long}; x) >> zero >> zero"),
            "\n      x)\n    >> Do.zero\n",
        ),
        (
            format!("elim zero [ zero ↦ suc (do x ← {long}; x) >> zero | suc n ↦ zero ]"),
            "\n        x)\n      >> Do.zero\n",
        ),
    ] {
        let text: &'static str = text.leak();
        let mut c = Citing::over(text, &[("lib.Do", DO)], &[]);
        let nat = c.item("lib.Do", "ℕ");
        let scope = lent("lib.Do", None, &["zero", "suc", "◌>>=◌", "◌>>◌"]);
        c.h.define(("one", false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
        let print = c.printed();
        // (the author's words, in a comment above, are as wide as they are)
        let (_, body) = print.rsplit_once("one =").expect("the last declaration");
        let widest = body.lines().map(|l| l.chars().count()).max();
        assert!(
            body.contains(begins) && widest.is_some_and(|w| w <= crate::fmt::WIDTH),
            "{print}"
        );
    }
}

/// The statements of a block in a case stand two columns past the case's line, which stands two past the opener's, and are broken by that.
#[test]
fn a_statement_of_a_do_block_in_a_case_is_reckoned_at_its_own_margin() {
    // ("    xxx ← Do.zero >> …": 101 columns)
    let sum = [vec!["zero"; 7], vec!["suc zero"]].concat().join(" >> ");
    let text: &'static str =
        format!("elim zero [ zero ↦ do xxx ← {sum}; xxx | suc n ↦ zero ]").leak();
    let mut c = Citing::over(text, &[("lib.Do", DO)], &[]);
    let nat = c.item("lib.Do", "ℕ");
    let scope = lent("lib.Do", None, &["zero", "suc", "◌>>=◌", "◌>>◌"]);
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    // (the author's words, in a comment above, are as wide as they are)
    let (_, body) = print.rsplit_once("one =").expect("the last declaration");
    let widest = body.lines().map(|l| l.chars().count()).max();
    assert!(
        body.contains("↦ do\n    xxx ←\n        Do.zero >> Do.zero >> ")
            && widest.is_some_and(|w| w <= crate::fmt::WIDTH),
        "{print}"
    );
}

/// A variable of a formula that an author wrote. The host binds two dimensions, both named `i`, one within the other, and lends the author the outer one: the inner one is
/// respelled.
#[test]
fn a_formulas_variable_of_an_authors_is_kept_from_a_nearer_binder() {
    let text = "[ i = 0 ] → ℕ";
    let mut c = Citing::over(text, &[("lib.Nat", NAT)], &[]);
    let zero = c.item("lib.Nat", "zero");
    c.h.define(("f", false), |h, g| {
        let [outer, inner, a, b] = ["i", "i", "a", "b"]
            .map(|name| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name"));
        let mut scope = lent("lib.Nat", None, &["ℕ"]);
        scope.locals.push((nm("i"), outer));
        let cod = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        let mut ty = cod.expect("it reads");
        for name in [inner, outer] {
            let dim = Bind::Named {
                name,
                kind: BinderKind::Explicit,
                ty: g.interval(AT),
            };
            ty = g.pi(vec![dim], ty, AT);
        }
        // (no text writes the proof of `[ i = 0 ]`)
        let binds = [a, b].map(LamBind::Name);
        let body = g.constructor_ref(vec![zero], AT);
        (ty, g.lam(binds.into(), body, AT))
    });
    let print = c.printed();
    let said = "-- in `f` its author wrote:\n--   [ i = 0 ] → ℕ\n";
    assert!(print.contains(said), "{print}");
    assert!(
        print.contains("f : (i : 𝕀) → (i' : 𝕀) → [ i = 0 ] → Nat.ℕ\n"),
        "{print}"
    );
}

/// The line that stands for a group which is left out stands in the group's own `mod _` blocks. Here a front end refuses the first member of a block, which it had begun
/// to build, and hands the session that group: the line waits for the block's header, which the next member brings. Handed no group, the session
/// does not know the block, and the line stands where the group before left off. And where no member of the block is printed, no header is
/// written for the line's sake.
#[test]
fn the_line_for_a_group_that_is_left_out_stands_in_its_block() {
    let printed = |hands_the_group: bool, a_second_member: bool| {
        let mut c = Citing::of(&[("lib.Nat", NAT)]);
        let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
        c.h.define(("before", false), |_, g| {
            (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
        });
        let a = Var::given(&mut c.h.names, &nm("a"), BY, AT).expect("a name");
        let block = c.block(a, nat);
        let begun = c.h.b.group(&[], &[&block]);
        let declared = [crate::session::entry::Declared {
            name: c.h.names.given(&nm("first"), BY, AT).expect("a name"),
            kind: crate::session::entry::DeclaredKind::Def,
            fixity: None,
            private: false,
        }];
        let err = crate::scope::ScopeError {
            span: AT,
            message: "the front end's own refusal".to_string().into(),
            kind: crate::scope::ScopeErrorKind::Scope,
        };
        let out = match hands_the_group {
            true => (c.h.entry).submit_refused_group(&c.h.names, &begun, &declared, err),
            false => c.h.entry.submit_refused(&c.h.names, &declared, err),
        };
        assert!(out.refused.is_none(), "{:?}", out.refused);
        if a_second_member {
            c.h.define_under(&[&block], ("second", false), |_, g| {
                (g.global(nat, AT), g.local(a, AT))
            });
        }
        let print = c.h.entry.printed();
        assert!(print.incomplete, "{}", print.text);
        let (_, after) = print
            .text
            .split_once("before = Nat.zero\n")
            .expect("the first group");
        after.to_string()
    };
    let line =
        "-- `first` is left out of this print (no verdict changes): its front end refused it\n";
    let second = "abbrev pub second : Nat.ℕ\n  second = a\n";
    assert_eq!(
        printed(true, true),
        format!("\nmod _ (a : Nat.ℕ) where\n  {line}\n  {second}")
    );
    assert_eq!(
        printed(false, true),
        format!("\n{line}\nmod _ (a : Nat.ℕ) where\n  {second}")
    );
    assert_eq!(printed(true, false), format!("\n{line}"));
}

/// Lines for groups that are left out, where blocks nest and where several lines wait. Each stands in as many of its own blocks as are open or are opened for what
/// comes next, and none overtakes another.
#[test]
fn lines_for_groups_that_are_left_out_keep_their_blocks_and_their_order() {
    // what is submitted, in its order: a name, how many of the two nested blocks it stands in, and whether its front end refuses it
    let printed = |groups: &[(&str, usize, bool)]| {
        let mut c = Citing::of(&[("lib.Nat", NAT)]);
        let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
        let a = Var::given(&mut c.h.names, &nm("a"), BY, AT).expect("a name");
        let outer = c.block(a, nat);
        // (a header is given no enclosing block: each group of the body is given every block)
        let b = Var::given(&mut c.h.names, &nm("b"), BY, AT).expect("a name");
        let inner = c.block(b, nat);
        let blocks = [&outer, &inner];
        for (name, depth, refused) in groups {
            if !refused {
                c.h.define_under(&blocks[..*depth], (name, false), |_, g| {
                    (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
                });
                continue;
            }
            let begun = c.h.b.group(&[], &blocks[..*depth]);
            let declared = [crate::session::entry::Declared {
                name: c.h.names.given(&nm(name), BY, AT).expect("a name"),
                kind: crate::session::entry::DeclaredKind::Def,
                fixity: None,
                private: false,
            }];
            let err = crate::scope::ScopeError {
                span: AT,
                message: "the front end's own refusal".to_string().into(),
                kind: crate::scope::ScopeErrorKind::Scope,
            };
            let out = (c.h.entry).submit_refused_group(&c.h.names, &begun, &declared, err);
            assert!(out.refused.is_none(), "{:?}", out.refused);
        }
        // (each line of the print, less what is the same in all: a margin, and a word that tells what stands there)
        let print = c.h.entry.printed();
        let told = |line: &str| {
            let margin = line.len() - line.trim_start().len();
            let word = match line.split_whitespace().collect::<Vec<_>>()[..] {
                ["--", name, "is", "left", "out", ..] => format!("-- {}", name.trim_matches('`')),
                ["mod", "_", binder, ..] => format!("module {}", binder.trim_matches('(')),
                [name, "=", ..] => name.to_string(),
                _ => return None,
            };
            Some(format!("{margin} {word}"))
        };
        print.text.lines().filter_map(told).collect::<Vec<_>>()
    };
    // the line's block is opened on the way to a deeper one
    assert_eq!(
        printed(&[("r", 1, true), ("g", 2, false)]),
        ["0 module a", "2 -- r", "2 module b", "4 g"]
    );
    // of the line's two blocks the next group opens the outer one alone: the line follows that header
    assert_eq!(
        printed(&[("r", 2, true), ("g", 1, false)]),
        ["0 module a", "2 -- r", "2 g"]
    );
    // the line's inner block is never opened: it stands in the outer one, which is open, before that is left
    assert_eq!(
        printed(&[("p", 1, false), ("r", 2, true), ("q", 0, false)]),
        ["0 module a", "2 p", "2 -- r", "0 q"]
    );
    assert_eq!(
        printed(&[("p", 1, false), ("r", 2, true)]),
        ["0 module a", "2 p", "2 -- r"]
    );
    // the inner block is left for the line
    assert_eq!(
        printed(&[("p", 2, false), ("r", 1, true), ("q", 1, false)]),
        ["0 module a", "2 module b", "4 p", "2 -- r", "2 q"]
    );
    assert_eq!(
        printed(&[("p", 2, false), ("r", 1, true)]),
        ["0 module a", "2 module b", "4 p", "2 -- r"]
    );
    // no line overtakes another: the second, of the top level, follows the first into its block
    assert_eq!(
        printed(&[("r", 1, true), ("s", 0, true), ("g", 1, false)]),
        ["0 module a", "2 -- r", "2 -- s", "2 g"]
    );
}

/// A group that is left out takes the headers with it that were opened for its sake: a block that holds nothing but a comment is no text, and would cost the whole print its
/// parse. Here the one member of a block cannot be written (a label hides a label). With a second member, the header stands, and the line in the block.
#[test]
fn a_group_that_is_left_out_leaves_no_empty_block() {
    let printed = |a_second_member: bool| {
        let mut c = Citing::of(&[("lib.Nat", NAT)]);
        let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
        c.h.define(("before", false), |_, g| {
            (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
        });
        let a = Var::given(&mut c.h.names, &nm("a"), BY, AT).expect("a name");
        let block = c.block(a, nat);
        // f : {A : Type 0} {A : Type 0} → A → A, of the outer `A`
        let mut g = c.h.b.group(&[], &[&block]);
        let outer = Var::given(&mut c.h.names, &nm("A"), BY, AT).expect("a name");
        let inner = Var::given(&mut c.h.names, &nm("A"), BY, AT).expect("a name");
        let implicit = |g: &mut Group<'static>, name| Bind::Named {
            name,
            kind: BinderKind::Implicit,
            ty: g.universe(Level::num(0), AT),
        };
        let (dom, cod) = (g.local(outer, AT), g.local(outer, AT));
        let cod = arrow(&mut g, dom, cod);
        let binders = vec![implicit(&mut g, outer), implicit(&mut g, inner)];
        let ty = g.pi(binders, cod, AT);
        let x = Var::given(&mut c.h.names, &nm("x"), BY, AT).expect("a name");
        let body = g.local(x, AT);
        let body = g.lam(vec![LamBind::Name(x)], body, AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = c.h.names.given(&nm("f"), BY, AT).expect("a name");
        let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        if a_second_member {
            c.h.define_under(&[&block], ("second", false), |_, g| {
                (g.global(nat, AT), g.local(a, AT))
            });
        }
        let print = c.h.entry.printed();
        assert!(print.incomplete, "{}", print.text);
        // (the text parses, and the groups that it holds are read as they were built)
        assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
        let (_, after) = (print.text)
            .split_once("before = Nat.zero\n")
            .expect("the first group");
        after.to_string()
    };
    assert_eq!(printed(false), format!("\n{}", hidden("A")));
    assert_eq!(
        printed(true),
        format!(
            "\nmod _ (a : Nat.ℕ) where\n  {}\n  abbrev pub second : Nat.ℕ\n  second = a\n",
            hidden("A")
        )
    );
}

/// Constructors that share a name in a tree which a host built, with no author: the name is brought for each of them; under another's name where their own names differ. One of
/// them alone is still written behind its module's name: bare, a reader would find them all.
#[test]
fn a_name_that_constructors_share_in_a_built_tree_is_brought_for_each() {
    let a = "pub data A : Type 0 where\n  nil : A\n";
    for (other, line) in [
        ("nil", "from lib.B use nil\n"),
        ("empty", "from lib.B use empty as nil\n"),
    ] {
        let b = format!("pub data B : Type 0 where\n  {other} : B\n");
        let mut c = Citing::of(&[("lib.A", a), ("lib.B", &b)]);
        let (ta, tb) = (c.item("lib.A", "A"), c.item("lib.B", "B"));
        let (na, nb) = (c.item("lib.A", "nil"), c.item("lib.B", other));
        for (name, ty, candidates) in [
            ("alone", ta, vec![na]),
            ("x", ta, vec![na, nb]),
            ("y", tb, vec![na, nb]),
        ] {
            c.h.define((name, false), |_, g| {
                (g.global(ty, AT), g.constructor_ref(candidates, AT))
            });
        }
        let print = c.printed();
        for said in [
            "from lib.A use nil\n",
            line,
            "alone = A.nil\n",
            "x = nil\n",
            "y = nil\n",
        ] {
            assert!(print.contains(said), "{said}{print}");
        }
    }
}

/// Such a name is not brought as it is where the module has a child of its characters, or a stated line brings a module of them: a reader takes the spelling for something already. It is
/// brought under the next spelling that is free. A name that needs an escape is held as a plain one is.
#[test]
fn a_name_that_constructors_share_is_brought_primed_beside_a_module_of_its_characters() {
    for (name, module, primed) in [("nil", "nil", "nil'"), ("a_b", "a_b", "a_b'")] {
        let a = format!("pub data A : Type 0 where\n  {name} : A\n");
        let b = format!("pub data B : Type 0 where\n  {name} : B\n");
        for a_child in [true, false] {
            let (child, beside) = (format!("Main.{module}"), format!("lib.{module}"));
            let mut c = match a_child {
                true => Citing::over("", &[("lib.A", &a), ("lib.B", &b)], &[(&child, "")]),
                false => Citing::of(&[("lib.A", &a), ("lib.B", &b), (&beside, LOW)]),
            };
            match a_child {
                true => c.headed(&[module], &[]),
                false => c.headed(&[], &[stated(&beside)]),
            }
            let ta = c.item("lib.A", "A");
            let (na, nb) = (c.item("lib.A", name), c.item("lib.B", name));
            c.h.define(("x", false), |_, g| {
                (g.global(ta, AT), g.constructor_ref(vec![na, nb], AT))
            });
            let print = c.printed();
            assert!(
                print.contains(&format!("from lib.A use {name} as {primed}\n"))
                    && print.contains(&format!("from lib.B use {name} as {primed}\n"))
                    && print.ends_with(&format!("x = {primed}\n")),
                "{name}, a child: {a_child}: {print}"
            );
        }
    }
}

/// So too where stated lines bring them under one name: one of them that is cited alone is not written bare. It is written behind its module's name if the header gives
/// one, and else whole.
#[test]
fn one_of_the_constructors_that_stated_lines_bring_under_one_name_is_not_written_bare() {
    for (first, alone) in [
        ("lib.A.A", "alone = lib.A.nil\n"),
        ("lib.A", "alone = A.nil\n"),
    ] {
        let mut c = Citing::of(&[("lib.A", LA), ("lib.B", LB)]);
        c.headed(&[], &[first, "lib.A.nil", "lib.B.nil"].map(stated));
        let (ta, na, nb) = (
            c.item("lib.A", "A"),
            c.item("lib.A", "nil"),
            c.item("lib.B", "nil"),
        );
        c.h.define(("alone", false), |_, g| {
            (g.global(ta, AT), g.constructor_ref(vec![na], AT))
        });
        c.h.define(("either", false), |_, g| {
            (g.global(ta, AT), g.constructor_ref(vec![na, nb], AT))
        });
        let print = c.printed();
        assert!(print.contains("either = nil\n"), "{print}");
        assert!(print.contains(alone), "{print}");
    }
}

/// A name that constructors share hides only a bare name. A path is held to the general rule: here the header brings a type that a reader takes the module's name for, and it is
/// the constructor's own type, so the path stands.
#[test]
fn a_shared_name_hides_no_path_behind_the_constructors_own_type() {
    const TYPES: &str = "pub data data_types : Type 0 where\n  nil : data_types\n";
    let mut c = Citing::of(&[("lib.data_types", TYPES), ("lib.B", LB)]);
    let lines = [
        "lib.data_types",
        "lib.data_types.data_types",
        "lib.data_types.nil",
        "lib.B.nil",
    ];
    c.headed(&[], &lines.map(stated));
    let (ty, nil) = (
        c.item("lib.data_types", "data_types"),
        c.item("lib.data_types", "nil"),
    );
    c.h.define(("alone", false), |_, g| {
        (g.global(ty, AT), g.constructor_ref(vec![nil], AT))
    });
    let print = c.printed();
    assert!(print.contains("alone = data_types.nil\n"), "{print}");
}

/// Two constructors that are operators, share a name and have two fixities: no header may bring one name with two, so neither is brought, and the header stands. Only the group
/// that has them both fails to read back, and the print says so.
#[test]
fn constructors_that_share_a_name_with_two_fixities_do_not_cost_the_header() {
    let a = "infixl 5 ◌∙◌\npub data A : Type 0 where\n  one : A\n  ◌∙◌ : A → A → A\n";
    let b = "infixr 6 ◌∙◌\npub data B : Type 0 where\n  ◌∙◌ : B → B → B\n";
    let mut c = Citing::of(&[("lib.A", a), ("lib.B", b)]);
    let (ta, one) = (c.item("lib.A", "A"), c.item("lib.A", "one"));
    let both = vec![c.item("lib.A", "◌∙◌"), c.item("lib.B", "◌∙◌")];
    c.h.define(("fine", false), |_, g| {
        (g.global(ta, AT), g.constructor_ref(vec![one], AT))
    });
    c.h.define(("x", false), |_, g| {
        let f = g.constructor_ref(both, AT);
        let [l, r] = [(); 2].map(|()| g.constructor_ref(vec![one], AT));
        let f = g.app(f, Argument::Explicit(l), AT);
        (g.global(ta, AT), g.app(f, Argument::Explicit(r), AT))
    });
    let print = c.h.entry.printed();
    assert!(!print.text.contains(".◌∙◌\n"), "{}", print.text);
    assert!(
        print.text.contains("fine = A.one\n") && print.incomplete,
        "{}",
        print.text
    );
    let others = (print.read_otherwise.iter()).filter(|(name, _)| name != "x");
    assert_eq!(
        others.count(),
        0,
        "{:?}\n{}",
        print.read_otherwise,
        print.text
    );
}

/// Constructors that share a name and are applied as operators: the name is brought once for each, and not again for the sake of the operator form.
#[test]
fn constructors_that_share_a_name_and_are_applied_are_brought_once() {
    let a = "infixl 5 ◌∙◌\npub data A : Type 0 where\n  one : A\n  ◌∙◌ : A → A → A\n";
    let b = "infixl 5 ◌∙◌\npub data B : Type 0 where\n  ◌∙◌ : B → B → B\n";
    let mut c = Citing::of(&[("lib.A", a), ("lib.B", b)]);
    let (ta, one) = (c.item("lib.A", "A"), c.item("lib.A", "one"));
    let both = vec![c.item("lib.A", "◌∙◌"), c.item("lib.B", "◌∙◌")];
    c.h.define(("x", false), |_, g| {
        let [l, r] = [(); 2].map(|()| Some(g.constructor_ref(vec![one], AT)));
        (
            g.global(ta, AT),
            g.op_app(OpHead::Con(both), vec![AT], vec![l, r], AT),
        )
    });
    let print = c.printed();
    for line in ["from lib.A use ◌∙◌\n", "from lib.B use ◌∙◌\n"] {
        assert_eq!(print.matches(line).count(), 1, "{line}{print}");
    }
    assert!(print.ends_with("x = A.one ∙ A.one\n"), "{print}");
}

/// A `let` among the statements of what was a `do` block is a statement again, and a block under a λ in the last statement is a block of its own. (The shape of a clause of
/// Rattle's: `do w ← ⟦s⟧; returns λ r. do d ← dst; let n = now d; claim …`.)
#[test]
fn a_let_among_the_statements_is_a_statement() {
    let text = "do x ← zero; let y = suc x; z ← y; keep λ r. do w ← r; let v = suc w; suc v";
    let with_keep = format!("{DO}\nabbrev pub keep : (ℕ → ℕ) → ℕ\nkeep f = f zero\n");
    let mut c = Citing::over(text, &[("lib.Do", &with_keep)], &[]);
    let nat = c.item("lib.Do", "ℕ");
    let scope = lent("lib.Do", None, &["zero", "suc", "keep", "◌>>=◌"]);
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    let written = "one = do x ← Do.zero; let y = Do.suc x; z ← y; Do.keep λ r. do w ← r; let v = Do.suc w; Do.suc v\n";
    assert!(print.ends_with(written), "{print}");
}

/// No `do` block is made of a chain of `◌>>=◌` that a host built at no place of a text: nothing shows that anybody wrote it as one. (The text is there, with a `←` in it, which
/// the built nodes are not placed at.)
#[test]
fn a_chain_that_a_host_built_is_no_do_block() {
    let mut c = Citing::over("x ← zero", &[("lib.Do", DO)], &[]);
    let (nat, zero) = (c.item("lib.Do", "ℕ"), c.item("lib.Do", "zero"));
    let bind = c.item("lib.Do", "◌>>=◌");
    c.h.define(("one", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let (f, e, body) = (
            g.global(bind, AT),
            g.constructor_ref(vec![zero], AT),
            g.local(x, AT),
        );
        let rest = g.lam(vec![LamBind::Name(x)], body, AT);
        let f = g.app(f, Argument::Explicit(e), AT);
        (g.global(nat, AT), g.app(f, Argument::Explicit(rest), AT))
    });
    let print = c.printed();
    assert!(
        print.ends_with("one = Do.◌>>=◌ Do.zero λ x. x\n"),
        "{print}"
    );
}

/// A block that ends an item of a tuple or a field of a record, whether it is the item or only ends it: the separator follows the block's last word, and the print
/// parses, reads back, and is left alone by `antt fmt`. So it is with blocks that fit on a line and with blocks that do not.
#[test]
fn a_separator_follows_a_block_that_ends_an_item() {
    let more = "abbrev pub keep : (ℕ → ℕ) → ℕ\nkeep f = f zero\n\npub record Two : Type 0 where\n  pub one : ℕ\n  pub two : ℕ\n";
    let lib = format!("{DO}\n{more}");
    let tuple = "(do x ← zero; suc x, keep λ r. do w ← zero; suc w, do y ← zero; y)";
    let record = "record { one = (do x ← zero; suc x) ; two = keep λ r. (do w ← zero; suc w) }";
    let long = format!("{}zero{}", "suc (".repeat(10), ")".repeat(10));
    let wide = |text: &str| &*text.replace("zero", &long).leak();
    for (text, blocks, a_record) in [
        (tuple, 0, false),
        (wide(tuple), 3, false),
        (record, 2, true),
        (wide(record), 2, true),
    ] {
        let mut c = Citing::over(text, &[("lib.Do", &lib)], &[]);
        let (nat, two) = (c.item("lib.Do", "ℕ"), c.item("lib.Do", "Two"));
        let scope = lent("lib.Do", None, &["zero", "suc", "keep", "◌>>=◌"]);
        c.h.define(("all", false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
            let of = |ty| Bind::Domain {
                kind: BinderKind::Explicit,
                ty,
                marker: AT,
            };
            let ty = match a_record {
                true => g.global(two, AT),
                false => {
                    let all = [(); 3].map(|()| of(g.global(nat, AT)));
                    g.times(all.into(), AT)
                }
            };
            (ty, body.expect("it reads"))
        });
        let print = c.printed();
        assert_eq!(print.matches("do\n").count(), blocks, "{print}");
        let stack = antt_terms::StackBudget::UNLIMITED;
        let again = crate::fmt::format(&print, stack).expect("it parses");
        assert_eq!(again, print);
    }
}

/// A block looks `◌>>=◌` up where it stands, and no binder of a statement of its own is found. So a statement whose head the block itself binds begins a block of its own.
/// (The outer block goes by the module's own `◌>>=◌`, the inner one by the `let`'s.)
#[test]
fn a_statement_whose_head_the_block_binds_begins_a_block_of_its_own() {
    let text = "do x ← zero; let ◌>>=◌ = other; do y ← x; suc y";
    let with_other = format!("{DO}\nabbrev pub other : ℕ → (ℕ → ℕ) → ℕ\nother m f = f m\n");
    let mut c = Citing::over(text, &[("lib.Do", &with_other)], &[]);
    let nat = c.item("lib.Do", "ℕ");
    let own = c.h.define(("◌>>=◌", false), |h, g| {
        let m = Var::given(&mut h.names, &nm("m"), BY, AT).expect("a name");
        let f = Var::given(&mut h.names, &nm("f"), BY, AT).expect("a name");
        let [n1, n2, n3, n4] = [(); 4].map(|()| g.global(nat, AT));
        let (step, first) = (arrow(g, n1, n2), g.local(m, AT));
        let rest = arrow(g, step, n3);
        (
            arrow(g, n4, rest),
            g.lam(vec![LamBind::Name(m), LamBind::Name(f)], first, AT),
        )
    });
    let mut scope = lent("lib.Do", None, &["zero", "suc", "other"]);
    (scope.globals).push(crate::scope::Import::lent(&nm("◌>>=◌"), own, None));
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    let written = "one = do x ← Do.zero; let ◌>>=◌ = Do.other; do y ← x; Do.suc y\n";
    assert!(print.ends_with(written), "{print}");
}

/// Whatever a λ may bind may stand left of a `←`.
#[test]
fn every_binder_of_a_statement_is_written() {
    let text = "do (x : ℕ) ← zero; _ ← x; suc x";
    let mut c = Citing::over(text, &[("lib.Do", DO)], &[]);
    let nat = c.item("lib.Do", "ℕ");
    let scope = lent("lib.Do", None, &["ℕ", "zero", "suc", "◌>>=◌"]);
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    let written = "one = do (x : Do.ℕ) ← Do.zero; _ ← x; Do.suc x\n";
    assert!(print.ends_with(written), "{print}");
}

/// Nor of a chain of `◌>>◌` all of whose nodes a host has given one and the same place of its text. (Rattle's driver builds its `all-requires` so.)
#[test]
fn a_chain_that_a_host_built_at_one_place_is_no_do_block() {
    let mut c = Citing::over("requires", &[("lib.Do", DO)], &[]);
    let (nat, zero) = (c.item("lib.Do", "ℕ"), c.item("lib.Do", "zero"));
    let then = c.item("lib.Do", "◌>>◌");
    let here = Span::new(0, 8);
    c.h.define(("all", false), |_, g| {
        let [a, b] = [(); 2].map(|()| g.constructor_ref(vec![zero], here));
        let f = g.global(then, here);
        let f = g.app(f, Argument::Explicit(a), here);
        (g.global(nat, AT), g.app(f, Argument::Explicit(b), here))
    });
    let print = c.printed();
    assert!(
        print.ends_with("all = Do.◌>>◌ Do.zero Do.zero\n"),
        "{print}"
    );
}

/// A declaration under a generated name is spelled like none that a group of the module declares under a given name, a LATER group's too: it is respelled where it is declared
/// and where it is cited, and the print reads back whole. (At first that took a try: the reader took the first for the later one.)
#[test]
fn a_generated_declaration_gives_way_to_a_later_one_of_its_spelling() {
    let mut h = Host::over("");
    let type_0 =
        |g: &mut Group<'static>| (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
    let first = h.define(("h", true), |_, g| type_0(g));
    h.define(("k", false), |_, g| {
        (g.universe(Level::num(1), AT), g.global(first, AT))
    });
    // (a generated BINDER of that hint, in a group that reads back: it is in view of no other group, and keeps its spelling)
    h.define(("j", false), |h, g| {
        let x = Var::generated(&mut h.names, &nm("h"), BY, AT).expect("a hint");
        let [dom, cod] = [(); 2].map(|()| g.universe(Level::num(0), AT));
        let body = g.local(x, AT);
        (arrow(g, dom, cod), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    h.define(("h", false), |_, g| type_0(g));
    // (it takes no try: one round does)
    crate::print::ROUNDS_IN_THIS_TEST.set(Some(1));
    let print = h.printed();
    crate::print::ROUNDS_IN_THIS_TEST.set(None);
    assert_eq!(
        print.text,
        "abbrev h' : Type 1\nh' = Type 0\n\nabbrev pub k : Type 1\nk = h'\n\nabbrev pub j : Type 0 → Type 0\nj = λ h. h\n\nabbrev pub h : Type 1\nh = Type 0\n"
    );
}

/// So too where it is spelled like a child of the module, or like a parameter of the `mod _` block that it stands in.
#[test]
fn a_generated_declaration_gives_way_to_a_child_and_to_a_blocks_parameter() {
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    c.headed(&["Sub"], &[]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    c.h.define(("Sub", true), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let print = c.h.entry.printed();
    assert!(
        !print.incomplete && print.read_otherwise.is_empty(),
        "{:?}\n{}",
        print.read_otherwise,
        print.text
    );
    assert!(
        print
            .text
            .ends_with("abbrev Sub' : Nat.ℕ\nSub' = Nat.zero\n"),
        "{}",
        print.text
    );

    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    let a = Var::given(&mut c.h.names, &nm("a"), BY, AT).expect("a name");
    let block = c.block(a, nat);
    c.h.define_under(&[&block], ("a", true), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    c.h.define_under(&[&block], ("b", false), |_, g| {
        (g.global(nat, AT), g.local(a, AT))
    });
    let print = c.h.entry.printed();
    assert!(
        !print.incomplete && print.read_otherwise.is_empty(),
        "{:?}\n{}",
        print.read_otherwise,
        print.text
    );
    assert!(
        print.text.contains("abbrev a' : Nat.ℕ\n") && print.text.ends_with("b = a\n"),
        "{}",
        print.text
    );
}

/// A group that no other names mend is left out as before, and what was struck for its sake is free again: nothing is respelled for nothing. (The group is that of the test
/// `a_hypothesis_that_a_respelling_would_bring_into_reach_costs_the_group_its_print`. `other` binds the same spellings; the generated declaration `x` is primed while
/// `pick` has its try, and is `x` again in the print that goes out.)
#[test]
fn a_group_that_no_names_mend_costs_no_other_group_its_names() {
    const TU: &str = "pub data T : Type 0 where\n  t0 : T\n\npub data U : Type 0 where\n  u0 : U\n";
    let mut c = Citing::of(&[("lib.TU", TU)]);
    let (t, u) = (c.item("lib.TU", "T"), c.item("lib.TU", "U"));
    let search = c.h.entry.prelude().named("search")[0].global;
    c.h.define(("x", true), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    c.h.define(("other", false), |h, g| {
        let [x, y] = ["x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let [d0, d1, cod] = [t, t, t].map(|ty| g.global(ty, AT));
        let (ty, body) = (arrow(g, d1, cod), g.local(x, AT));
        (
            arrow(g, d0, ty),
            g.lam(vec![LamBind::Name(x), LamBind::Name(y)], body, AT),
        )
    });
    c.h.define(("pick", false), |h, g| {
        let mut given = |name: &str| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
        let binds = [given("y"), given("x"), given("x")].map(LamBind::Name);
        let [d0, d1, d2, cod] = [t, t, u, t].map(|ty| g.global(ty, AT));
        let ty = arrow(g, d2, cod);
        let ty = arrow(g, d1, ty);
        let call = g.tactic(search, 1, AT, Vec::new(), AT);
        (arrow(g, d0, ty), g.lam(binds.into(), call, AT))
    });
    let print = c.h.entry.printed();
    assert!(print.text.contains("other = λ x y. x\n"), "{}", print.text);
    assert!(print.text.contains("abbrev x : Type 1\n"), "{}", print.text);
    let line = "-- `pick` is left out of this print (no verdict changes): antt's own scope checker would read it as something other than what was built\n";
    assert!(
        print.text.ends_with(line) && print.incomplete,
        "{}",
        print.text
    );
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// When the rounds are up, a try that no reading has borne out is undone: the group is written as at first, nothing else is respelled for its sake, and a line at the end says
/// that it does not read back.
#[test]
fn a_try_that_no_reading_has_borne_out_is_undone_when_the_rounds_are_up() {
    // (a generated declaration that is spelled like a child of the module, which a try would mend)
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    c.headed(&["Sub"], &[]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    c.h.define(("Sub", true), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    crate::print::ROUNDS_IN_THIS_TEST.set(Some(1));
    let print = c.h.entry.printed();
    crate::print::ROUNDS_IN_THIS_TEST.set(None);
    assert!(
        print.text.contains("abbrev Sub : Nat.ℕ\nSub = Nat.zero\n"),
        "{}",
        print.text
    );
    assert!(
        print.incomplete && !print.read_otherwise.is_empty(),
        "{}",
        print.text
    );
    assert!(
        print.text.contains("does not read back as it stands here"),
        "{}",
        print.text
    );
}

/// A tactic takes a binder with a generated name as a hypothesis: the only one of the goal's type here. The group is admitted as built, as
/// its print is, which names the binder.
#[test]
fn a_tactic_reaches_a_binder_with_a_generated_name() {
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    let nat = c.item("lib.Nat", "ℕ");
    let search = c.h.entry.prelude().named("search")[0].global;
    c.h.define(("same", false), |h, g| {
        let x = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let [dom, cod] = [(); 2].map(|()| g.global(nat, AT));
        let call = g.tactic(search, 1, AT, Vec::new(), AT);
        (arrow(g, dom, cod), g.lam(vec![LamBind::Name(x)], call, AT))
    });
    let print = c.printed();
    assert!(print.ends_with("same = λ x. search\n"), "{print}");
}

/// Nothing is respelled to a name that a group of the module declares under a given name, a later group's too: `h` and `h'` are later declarations', so the generated `h`
/// becomes `h''`, in one round.
#[test]
fn a_new_name_keeps_clear_of_a_later_groups() {
    let mut h = Host::over("");
    let type_0 =
        |g: &mut Group<'static>| (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
    h.define(("h", true), |_, g| type_0(g));
    h.define(("h", false), |_, g| {
        (g.universe(Level::num(2), AT), g.universe(Level::num(1), AT))
    });
    h.define(("h'", false), |_, g| type_0(g));
    crate::print::ROUNDS_IN_THIS_TEST.set(Some(1));
    let print = h.printed();
    crate::print::ROUNDS_IN_THIS_TEST.set(None);
    assert_eq!(
        print.text,
        "abbrev h'' : Type 1\nh'' = Type 0\n\nabbrev pub h : Type 2\nh = Type 1\n\nabbrev pub h' : Type 1\nh' = Type 0\n"
    );
}

/// Two declarations of one spelling that are alike, marks and all, the first of them under a generated name. (Formerly the reader took the first
/// for the second, found nothing amiss in it, and listed only what it went past: nothing was tried, and both stood as `h` under lines.)
#[test]
fn a_generated_declaration_gives_way_to_a_later_one_that_is_like_it() {
    let mut h = Host::over("");
    let type_0 =
        |g: &mut Group<'static>| (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
    h.define(("h", true), |_, g| type_0(g));
    h.define(("k", false), |_, g| type_0(g));
    h.define(("h", false), |_, g| {
        g.set_private();
        type_0(g)
    });
    crate::print::ROUNDS_IN_THIS_TEST.set(Some(1));
    let print = h.printed();
    crate::print::ROUNDS_IN_THIS_TEST.set(None);
    assert_eq!(
        print.text,
        "abbrev h' : Type 1\nh' = Type 0\n\nabbrev pub k : Type 1\nk = Type 0\n\nabbrev h : Type 1\nh = Type 0\n"
    );
}

/// The module `Main` with `◌⊕◌`, whose form is not in force, and `uses : ℕ`, which holds the section `(◌⊕ zero)` at the place that `at` names: `applied` to an
/// argument; `bound` by a `let` with no type, or `typed` by one with its type; `beneath` a `let` that is itself applied.
fn with_a_section(at: &str) -> Citing {
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    let op = c.h.define(("◌⊕◌", false), |h, g| {
        let [x, y] = ["x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let [n1, n2, n3] = [(); 3].map(|()| g.global(nat, AT));
        let (cod, body) = (arrow(g, n2, n3), g.local(x, AT));
        (
            arrow(g, n1, cod),
            g.lam(vec![LamBind::Name(x), LamBind::Name(y)], body, AT),
        )
    });
    c.h.define(("uses", false), |h, g| {
        let [right, a] = [(); 2].map(|()| g.constructor_ref(vec![zero], AT));
        let section = g.op_app(OpHead::Global(op), vec![AT], vec![None, Some(right)], AT);
        let body = match at {
            "applied" => g.app(section, Argument::Explicit(a), AT),
            "bound" | "typed" => {
                let s = Var::given(&mut h.names, &nm("s"), BY, AT).expect("a name");
                let ty = (at == "typed").then(|| {
                    let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
                    arrow(g, dom, cod)
                });
                let f = g.local(s, AT);
                let parts = Let {
                    pat: LetBind::Name(s),
                    ty,
                    value: section,
                    body: g.app(f, Argument::Explicit(a), AT),
                };
                g.let_(parts, AT)
            }
            _ => {
                let y = Var::given(&mut h.names, &nm("y"), BY, AT).expect("a name");
                let parts = Let {
                    pat: LetBind::Name(y),
                    ty: None,
                    value: g.constructor_ref(vec![zero], AT),
                    body: section,
                };
                let head = g.let_(parts, AT);
                g.app(head, Argument::Explicit(a), AT)
            }
        };
        (g.global(nat, AT), body)
    });
    c
}

/// A section is printed as a section, or its group is left out under a line that says why. No text writes a section of an operator that has open ends and no fixity, wherever
/// it stands; nor one with every place open, or with a place filled that is not at an end of the name. As built each of these is admitted.
#[test]
fn a_section_that_the_print_cannot_write_costs_the_group_its_print() {
    const LINE: &str = "-- `uses` is left out of this print (no verdict changes): it holds an operator with a place left open, a section, which this print cannot write here: the operator has no fixity, or cannot be written by its bare name here; or every place is open, or a place that is filled is not at an end of the name\n";
    let left_out = |what: &str, print: Printed| {
        assert!(
            print.text.ends_with(LINE) && print.incomplete,
            "{what}: {}",
            print.text
        );
        assert_eq!(print.read_otherwise, Vec::new(), "{what}: {}", print.text);
    };
    for at in ["applied", "bound", "typed", "beneath"] {
        left_out(at, with_a_section(at).h.entry.printed());
    }
    const LIB: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n\ninfixl 6 ◌⊕◌\nabbrev pub ◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ m n = m\n\n\
                       infixl 6 ◌⟨◌⟩◌\nabbrev pub ◌⟨◌⟩◌ : ℕ → ℕ → ℕ → ℕ\n◌⟨◌⟩◌ l m n = m\n";
    let names = ["ℕ", "zero", "◌⊕◌", "◌⟨◌⟩◌"];
    let with = |which: usize, filled: &'static [usize], places: usize| {
        let mut c = Citing::of(&[("lib.Q", LIB)]);
        c.headed(&[], &names.map(|name| stated(&format!("lib.Q.{name}"))));
        let items = names.map(|name| c.item("lib.Q", name));
        c.h.define(("uses", false), |_, g| {
            let at = |g: &mut Group<'static>, k: usize| {
                (filled.contains(&k)).then(|| g.constructor_ref(vec![items[1]], AT))
            };
            let args: Vec<Option<Node>> = (0..places).map(|k| at(g, k)).collect();
            let mut ty = g.global(items[0], AT);
            for _ in filled.len()..places {
                let dom = g.global(items[0], AT);
                ty = arrow(g, dom, ty);
            }
            (
                ty,
                g.op_app(OpHead::Global(items[which]), vec![AT], args, AT),
            )
        });
        c
    };
    left_out("every place open", with(2, &[], 2).h.entry.printed());
    left_out(
        "the middle place filled",
        with(3, &[1], 3).h.entry.printed(),
    );
    // (and what a text does write is written, and reads back to the same kernel items)
    assert!(with(2, &[1], 2).printed().ends_with("uses = ◌⊕ zero\n"));
    assert!(
        with(3, &[0, 2], 3)
            .printed()
            .ends_with("uses = zero ⟨◌⟩ zero\n")
    );
}

/// A section in the header of a `mod _` block, of an operator that only a line of the print's own brings. The first walk, which has no such line yet, cannot write it, and does not count that
/// against the header yet: the header stands, the group under it is walked, and what it needs is noted too. (Were the header given up there, no line would be chosen for the group's own names.)
#[test]
fn a_section_in_a_header_waits_for_the_line_that_brings_its_operator() {
    const LIB: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n\ninfixl 6 ◌⊕◌\nabbrev pub ◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ m n = m\n\n\
                       infixr 8 ◌⊗◌\nabbrev pub ◌⊗◌ : ℕ → ℕ → ℕ\n◌⊗◌ m n = n\n\npub data P : (ℕ → ℕ) → Type 0 where\n  p : (f : ℕ → ℕ) → P f\n";
    let mut c = Citing::of(&[("lib.G", LIB)]);
    let [nat, zero, plus, times, pred] =
        ["ℕ", "zero", "◌⊕◌", "◌⊗◌", "P"].map(|name| c.item("lib.G", name));
    let mut header = c.h.b.module_group(&[]);
    let (head, right) = (
        header.global(pred, AT),
        header.constructor_ref(vec![zero], AT),
    );
    let section = header.op_app(OpHead::Global(plus), vec![AT], vec![None, Some(right)], AT);
    let param = Bind::Named {
        name: Var::given(&mut c.h.names, &nm("q"), BY, AT).expect("a name"),
        kind: BinderKind::Explicit,
        ty: header.app(head, Argument::Explicit(section), AT),
    };
    let block = header.module_header(vec![param], AT).expect("a header");
    let mut g = c.h.b.group(&[], &[&block]);
    let [l, r] = [(); 2].map(|()| Some(g.constructor_ref(vec![zero], AT)));
    let (ty, body) = (
        g.global(nat, AT),
        g.op_app(OpHead::Global(times), vec![AT], vec![l, r], AT),
    );
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("s"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert_eq!(
        out.reports[0].status,
        Status::Admitted,
        "{:?}",
        out.reports[0].errors
    );
    let print = c.printed();
    let block = "mod _ (q : G.P (◌⊕ G.zero)) where\n  abbrev pub s : G.ℕ\n  s = G.zero ⊗ G.zero\n";
    assert!(
        print.contains("from lib.G use ◌⊕◌, ◌⊗◌\n") && print.ends_with(block),
        "{print}"
    );
}

/// The fixity lines of a clause's `where` block are in force in the clause's body, which stands above them: so a section of a `where` function, and its application, are written as a text
/// writes them, and read back to the same kernel items.
#[test]
fn an_operator_of_a_where_block_is_in_force_in_the_body_above_it() {
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    let op = c.h.names.given(&nm("◌⊡◌"), BY, AT).expect("a name");
    let mut w = c.h.b.group(&[], &[]);
    let [m, n] = ["m", "n"].map(|x| Var::given(&mut c.h.names, &nm(x), BY, AT).expect("a name"));
    let [n1, n2, n3] = [(); 3].map(|()| w.global(nat, AT));
    let (cod, first) = (arrow(&mut w, n2, n3), w.local(m, AT));
    let (ty, body) = (
        arrow(&mut w, n1, cod),
        w.lam(vec![LamBind::Name(m), LamBind::Name(n)], first, AT),
    );
    w.clause(Lhs::Alias, body, Vec::new(), AT);
    w.fixity(
        op,
        Fixity {
            assoc: Assoc::Left,
            level: 6,
        },
    );
    let helper = w.where_function(op, ty).expect("closes");
    let mut g = c.h.b.group(&[], &[]);
    let [a, b, d] = [(); 3].map(|()| g.constructor_ref(vec![zero], AT));
    let whole = g.op_app(OpHead::Where(op), vec![AT], vec![Some(a), Some(b)], AT);
    let section = g.op_app(OpHead::Where(op), vec![AT], vec![None, Some(d)], AT);
    let (ty, body) = (
        g.global(nat, AT),
        g.app(section, Argument::Explicit(whole), AT),
    );
    g.clause(Lhs::Alias, body, vec![helper], AT);
    let name = c.h.names.given(&nm("s"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert_eq!(
        out.reports[0].status,
        Status::Admitted,
        "{:?}",
        out.reports[0].errors
    );
    let print = c.printed();
    assert!(
        print.contains("s = (◌⊡ Nat.zero) (Nat.zero ⊡ Nat.zero)\n  where\n    infixl 6 ◌⊡◌\n"),
        "{print}"
    );
}

/// A section of an operator whose own name is taken in the module. Here an author wrote `_+ zero` in a scope that the host lent, and the module declares a `◌+◌` of its own. A section can be
/// written in no other form than the operator's, so a line of the print's own brings the operator under its name with each part primed, with its fixity, and the print reads back to the
/// same kernel items. (A module that holds no section of the operator gets no such line: there an application is written prefix, behind the module's name.)
#[test]
fn an_operator_whose_name_is_taken_is_brought_under_another_for_a_section() {
    const TEXT: &str = "◌+ zero";
    let with = |section: bool| {
        let mut c = Citing::over(TEXT, &[("lib.Nat", NAT)], &[]);
        let (nat, zero, plus) = (
            c.item("lib.Nat", "ℕ"),
            c.item("lib.Nat", "zero"),
            c.item("lib.Nat", "◌+◌"),
        );
        c.h.define(("◌+◌", false), |h, g| {
            let [x, y] =
                ["x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
            let [n1, n2, n3] = [(); 3].map(|()| g.global(nat, AT));
            let (ty, body) = (arrow(g, n2, n3), g.local(x, AT));
            (
                arrow(g, n1, ty),
                g.lam(vec![LamBind::Name(x), LamBind::Name(y)], body, AT),
            )
        });
        let scope = lent("lib.Nat", None, &["zero", "suc", "◌+◌"]);
        c.h.define(("s", false), |h, g| match section {
            true => {
                let read = (h.entry).term(&mut h.names, g, Span::new(0, TEXT.len()), &scope);
                let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
                (arrow(g, dom, cod), read.expect("it reads"))
            }
            false => {
                let [l, r] = [(); 2].map(|()| Some(g.constructor_ref(vec![zero], AT)));
                (
                    g.global(nat, AT),
                    g.op_app(OpHead::Global(plus), vec![AT], vec![l, r], AT),
                )
            }
        });
        c.printed()
    };
    let print = with(true);
    assert!(
        print.contains("from lib.Nat use ◌+◌ as ◌+'◌\n") && print.ends_with("s = ◌+' Nat.zero\n"),
        "{print}"
    );
    let print = with(false);
    assert!(
        !print.contains(" as ") && print.ends_with("s = Nat.◌+◌ Nat.zero Nat.zero\n"),
        "{print}"
    );
}

/// A section can be written in no other form than the operator's. So a variable that is spelled like the operator, or like the section's token, gives way to it, part by part, `◌+'◌`, past what is
/// taken. The operator is one that a stated line brings, or the module's own; the variable is a λ's, or a `mod _` block's parameter.
#[test]
fn a_variable_gives_way_to_a_section_of_an_operator_of_its_spelling() {
    const TEXT: &str = "◌+ (zero + zero)";
    let fixity = Fixity {
        assoc: Assoc::Left,
        level: 6,
    };
    for (own, in_a_block) in [(false, false), (true, false), (false, true)] {
        let mut c = Citing::over(TEXT, &[("lib.Nat", NAT)], &[]);
        let lines = if own {
            &["ℕ", "zero"][..]
        } else {
            &["ℕ", "zero", "◌+◌"]
        };
        let lines: Vec<_> = (lines.iter())
            .map(|name| stated(&format!("lib.Nat.{name}")))
            .collect();
        c.headed(&[], &lines);
        let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
        let arrows = |g: &mut Group<'static>, n: usize| {
            let mut ty = g.global(nat, AT);
            for _ in 0..n {
                let dom = g.global(nat, AT);
                ty = arrow(g, dom, ty);
            }
            ty
        };
        let (plus, scope) = match own {
            false => (
                c.item("lib.Nat", "◌+◌"),
                lent("lib.Nat", None, &["zero", "◌+◌"]),
            ),
            true => {
                let mut g = c.h.b.group(&[], &[]);
                let [x, y] =
                    ["x", "y"].map(|n| Var::given(&mut c.h.names, &nm(n), BY, AT).expect("a name"));
                let body = g.local(x, AT);
                let body = g.lam(vec![LamBind::Name(x), LamBind::Name(y)], body, AT);
                g.clause(Lhs::Alias, body, Vec::new(), AT);
                let ty = arrows(&mut g, 2);
                let name = c.h.names.given(&nm("◌+◌"), BY, AT).expect("a name");
                g.fixity(name, fixity);
                let built = g.function(name, ty).expect("closes");
                let plus = c.h.entry.submit(&c.h.names, &built).minted[0].1;
                let mut scope = lent("lib.Nat", None, &["zero"]);
                scope.globals = vec![crate::scope::Import::lent(&nm("◌+◌"), plus, Some(fixity))];
                (plus, scope)
            }
        };
        c.h.define(("beside", false), |_, g| {
            let [l, r] = [(); 2].map(|()| Some(g.constructor_ref(vec![zero], AT)));
            (
                g.global(nat, AT),
                g.op_app(OpHead::Global(plus), vec![AT], vec![l, r], AT),
            )
        });
        // (the section is applied, so it stands in parentheses; the `+` is a part of the operator, so it gives way too, past the parts of the name before it)
        c.h.define(("past", false), |h, g| {
            let [p, v, q] = ["+'", "◌+◌", "+"]
                .map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
            let filled = Some(g.local(p, AT));
            let section = g.op_app(OpHead::Global(plus), vec![AT], vec![None, filled], AT);
            let to = g.local(q, AT);
            let body = g.app(section, Argument::Explicit(to), AT);
            let binders = [p, v, q].map(LamBind::Name).into();
            (arrows(g, 3), g.lam(binders, body, AT))
        });
        c.h.define(("token", false), |h, g| {
            let v = Var::given(&mut h.names, &nm("◌+"), BY, AT).expect("a name");
            let filled = Some(g.constructor_ref(vec![zero], AT));
            let section = g.op_app(OpHead::Global(plus), vec![AT], vec![None, filled], AT);
            (arrows(g, 2), g.lam(vec![LamBind::Name(v)], section, AT))
        });
        let v = Var::given(&mut c.h.names, &nm("◌+◌"), BY, AT).expect("a name");
        let (written, token) = match in_a_block {
            false => {
                c.h.define(("s", false), |h, g| {
                    let read = (h.entry).term(&mut h.names, g, Span::new(0, TEXT.len()), &scope);
                    let body = g.lam(vec![LamBind::Name(v)], read.expect("it reads"), AT);
                    (arrows(g, 2), body)
                });
                ("s = λ ◌+'◌. ◌+ (zero + zero)\n", "token = λ ◌+'. ◌+ zero\n")
            }
            true => {
                let mut header = c.h.b.module_group(&[]);
                let param = Bind::Named {
                    name: v,
                    kind: BinderKind::Explicit,
                    ty: header.global(nat, AT),
                };
                let block = header.module_header(vec![param], AT).expect("a header");
                c.h.define_under(&[&block], ("s", false), |h, g| {
                    let read = (h.entry).term(&mut h.names, g, Span::new(0, TEXT.len()), &scope);
                    (arrows(g, 1), read.expect("it reads"))
                });
                // (a further walk respells nothing to what a walk before it met anywhere in the module: the `+'` of `past`)
                ("mod _ (◌+''◌ : ℕ) where\n", "token = λ ◌+''. ◌+ zero\n")
            }
        };
        let print = c.printed();
        assert!(
            print.contains(written)
                && print.ends_with("s = ◌+ (zero + zero)\n") == in_a_block
                && print.contains("beside = zero + zero\n")
                && print.contains("past = λ +' ◌+''◌ +'3. (◌+ +') +'3\n")
                && print.contains(token)
                && !print.contains(" as "),
            "own={own} in_a_block={in_a_block}:\n{print}"
        );
    }
}

/// An atom that holds a `_` is one part of an operator's name: `◌a_b◌` has two places and the one part `a_b`. So it is written in operator form as any operator is, and a section of it as a
/// section; where its name is taken, the prime goes inside the marks.
#[test]
fn an_atom_that_holds_an_underscore_is_one_part_of_an_operators_name() {
    const LIB: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n\ninfixl 6 ◌a_b◌\nabbrev pub ◌a_b◌ : ℕ → ℕ → ℕ\n◌a_b◌ m n = m\n";
    const TEXT: &str = "◌a_b (zero a_b zero)";
    for (taken, written) in [
        (false, "s = ◌a_b (Q.zero a_b Q.zero)\n"),
        (true, "s = ◌a_b' (Q.zero a_b' Q.zero)\n"),
    ] {
        let mut c = Citing::over(TEXT, &[("lib.Q", LIB)], &[]);
        let nat = c.item("lib.Q", "ℕ");
        if taken {
            c.h.define(("◌a_b◌", false), |_, g| {
                (g.universe(Level::num(0), AT), g.global(nat, AT))
            });
        }
        let scope = lent("lib.Q", None, &["zero", "◌a_b◌"]);
        c.h.define(("s", false), |h, g| {
            let read = (h.entry).term(&mut h.names, g, Span::new(0, TEXT.len()), &scope);
            let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
            (arrow(g, dom, cod), read.expect("it reads"))
        });
        let print = c.printed();
        assert!(
            print.ends_with(written) && print.contains(" as ◌a_b'◌\n") == taken,
            "taken={taken}:\n{print}"
        );
    }
}

/// A name under which the tree has several constructors serves only if it is brought for them all. So where the module takes the name, for a variable or for a declaration of its own, all of
/// them are brought under the next spelling that is free, and each application of theirs goes by that, a section too.
#[test]
fn a_shared_operator_whose_name_is_taken_is_brought_under_another_for_all_the_fellows() {
    const TEXT: &str = "◌∙ nil";
    for (own, name) in [(false, "◌∙''◌"), (true, "◌∙'◌")] {
        let mut c = Citing::over(TEXT, &[("lib.A", LA), ("lib.B", LB)], &[]);
        let (a, nil) = (c.item("lib.A", "A"), c.item("lib.A", "nil"));
        let nils = vec![nil, c.item("lib.B", "nil")];
        let both = vec![c.item("lib.A", "◌∙◌"), c.item("lib.B", "◌∙◌")];
        let mut scope = lent("lib.A", None, &["nil", "◌∙◌"]);
        scope.uses.extend(lent("lib.B", None, &["nil", "◌∙◌"]).uses);
        if own {
            c.h.define(("◌∙◌", false), |_, g| {
                (g.global(a, AT), g.constructor_ref(vec![nil], AT))
            });
        }
        c.h.define(("beside", false), |_, g| {
            let [l, r] = [(); 2].map(|()| Some(g.constructor_ref(nils.clone(), AT)));
            (
                g.global(a, AT),
                g.op_app(OpHead::Con(both), vec![AT], vec![l, r], AT),
            )
        });
        c.h.define(("s", false), |h, g| {
            let read = (h.entry).term(&mut h.names, g, Span::new(0, TEXT.len()), &scope);
            let read = read.expect("it reads");
            let [d0, d1, cod] = [(); 3].map(|()| g.global(a, AT));
            let ty = arrow(g, d1, cod);
            match own {
                true => (ty, read),
                false => {
                    let v = Var::given(&mut h.names, &nm("◌∙◌"), BY, AT).expect("a name");
                    (arrow(g, d0, ty), g.lam(vec![LamBind::Name(v)], read, AT))
                }
            }
        });
        let print = c.printed();
        let part = name.trim_matches('◌');
        let s = match own {
            true => format!("s = ◌{part} nil\n"),
            false => format!("s = λ ◌∙◌. ◌{part} nil\n"),
        };
        for said in [
            format!("from lib.A use ◌∙◌ as {name}\n"),
            format!("from lib.B use ◌∙◌ as {name}\n"),
            format!("beside = nil {part} nil\n"),
            s,
        ] {
            assert!(print.contains(&said), "own={own}: {said}{print}");
        }
    }
}

/// A closed operator's name is primed part by part too: with the prime at its end alone, `⟪◌⟫'`, its first part would stay taken.
#[test]
fn a_closed_operator_that_constructors_share_is_primed_part_by_part() {
    let a = "pub data A : Type 0 where\n  nil : A\n  ⟪◌⟫ : A → A\n";
    let b = "pub data B : Type 0 where\n  nil : B\n  ⟪◌⟫ : B → B\n";
    let mut c = Citing::of(&[("lib.A", a), ("lib.B", b)]);
    let (ta, nil) = (c.item("lib.A", "A"), c.item("lib.A", "nil"));
    let both = vec![c.item("lib.A", "⟪◌⟫"), c.item("lib.B", "⟪◌⟫")];
    c.h.define(("⟪◌⟫", false), |_, g| {
        (g.global(ta, AT), g.constructor_ref(vec![nil], AT))
    });
    c.h.define(("x", false), |_, g| {
        let inside = Some(g.constructor_ref(vec![nil], AT));
        (
            g.global(ta, AT),
            g.op_app(OpHead::Con(both), vec![AT, AT], vec![inside], AT),
        )
    });
    let print = c.printed();
    for said in [
        "from lib.A use ⟪◌⟫ as ⟪'◌⟫'\n",
        "from lib.B use ⟪◌⟫ as ⟪'◌⟫'\n",
        "x = ⟪' A.nil ⟫'\n",
    ] {
        assert!(print.contains(said), "{said}{print}");
    }
}

/// Where a stated line brings the shared name for one of the constructors, the print's own lines bring it for the others, also where the tree has them in operator form alone, in which the
/// name itself is not written.
#[test]
fn a_shared_operator_is_brought_beside_a_stated_line_for_one_of_the_fellows() {
    for text in ["◌∙ nil", "nil ∙ nil"] {
        let mut c = Citing::over(text, &[("lib.A", LA), ("lib.B", LB)], &[]);
        c.headed(&[], &[stated("lib.A.◌∙◌")]);
        let a = c.item("lib.A", "A");
        let mut scope = lent("lib.A", None, &["nil", "◌∙◌"]);
        scope.uses.extend(lent("lib.B", None, &["nil", "◌∙◌"]).uses);
        c.h.define(("s", false), |h, g| {
            let read = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
            let (dom, cod) = (g.global(a, AT), g.global(a, AT));
            let ty = if text.starts_with('◌') {
                arrow(g, dom, cod)
            } else {
                cod
            };
            (ty, read.expect("it reads"))
        });
        let print = c.printed();
        assert!(
            print.contains("from lib.B use nil, ◌∙◌\n")
                && print.ends_with(&format!("s = {text}\n")),
            "{print}"
        );
    }
}

/// A reader takes a name that constructors share for them all, and a section has no other form than the operator's bare name. So a constructor of which the tree has a section by itself is brought
/// under a name of its own, beside the shared one, whether the print's own lines bring that or stated ones do. Where a stated line gives it such a name already, that name serves, and the print adds
/// none: so a print of this kind, read as a text, is printed as it stands. An author's text gives such a tree where it is read in two scopes: in one that has both constructors, and in one
/// that has one of them.
#[test]
fn a_section_of_one_of_the_constructors_that_share_a_name_goes_by_a_name_of_its_own() {
    const TEXT: &str = "nil ∙ nil ◌∙ nil";
    let cut = "nil ∙ nil".len();
    let both_stated = ["lib.A", "lib.A.◌∙◌", "lib.B.◌∙◌"].map(stated);
    let its_own = UseLine {
        rename: Some(nm("◌∙'◌")),
        ..stated("lib.A.◌∙◌")
    };
    for lines in [
        Vec::new(),
        both_stated.to_vec(),
        [&both_stated[..], &[its_own]].concat(),
    ] {
        let mut c = Citing::over(TEXT, &[("lib.A", LA), ("lib.B", LB)], &[]);
        if !lines.is_empty() {
            c.headed(&[], &lines);
        }
        let a = c.item("lib.A", "A");
        let one = lent("lib.A", None, &["nil", "◌∙◌"]);
        let mut both = one.clone();
        both.uses.extend(lent("lib.B", None, &["nil", "◌∙◌"]).uses);
        c.h.define(("either", false), |h, g| {
            let read = (h.entry).term(&mut h.names, g, Span::new(0, cut), &both);
            (g.global(a, AT), read.expect("it reads"))
        });
        for (name, scope) in [("all", &both), ("alone", &one)] {
            c.h.define((name, false), |h, g| {
                let at = Span::new(cut + 1, TEXT.len());
                let read = (h.entry).term(&mut h.names, g, at, scope);
                let (dom, cod) = (g.global(a, AT), g.global(a, AT));
                (arrow(g, dom, cod), read.expect("it reads"))
            });
        }
        let print = c.printed();
        for said in [
            "from lib.A use ◌∙◌ as ◌∙'◌\n",
            "either = nil ∙ nil\n",
            "all = ◌∙ nil\n",
            "alone = ◌∙' A.nil\n",
        ] {
            assert!(print.contains(said), "{}: {said}{print}", lines.len());
        }
        assert!(!print.contains("◌∙''◌"), "{print}");
    }
}

/// `nil` and `◌∙◌` of each of `modules`, lent in this order.
fn lent_in_order(modules: &[&str]) -> GuestScope<'static> {
    let uses = (modules.iter()).flat_map(|module| lent(module, None, &["nil", "◌∙◌"]).uses);
    GuestScope {
        uses: uses.collect(),
        ..GuestScope::default()
    }
}

/// A stated line may give an operator a name of any shape. A name that has another number of places than a section, is closed, or is open at the other end alone cannot write that section. So the
/// print brings the operator by a line of its own, unless another stated name can write it: a constructor beside its fellows, a constructor by itself, and a definition.
#[test]
fn a_stated_name_that_cannot_write_a_section_does_not_keep_the_print_from_bringing_one_that_can() {
    const TEXT: &str = "nil ∙ nil ◌∙ nil";
    let cut = "nil ∙ nil".len();
    let alias = |path: &str, name: &str| UseLine {
        rename: Some(nm(name)),
        ..stated(path)
    };
    let (one, both) = (
        lent_in_order(&["lib.A"]),
        lent_in_order(&["lib.A", "lib.B"]),
    );
    // the names that are stated for lib.A's alone; the section's token beside the fellows, and with none
    let cases: [(&[&str], _, _); 5] = [
        (&["◌⊕"], "◌∙'", "◌∙"),
        (&["⟪◌∣◌⟫"], "◌∙'", "◌∙"),
        (&["◌⊕◌⊗"], "◌∙'", "◌∙"),
        (&["⊕◌⊗◌"], "⊕◌⊗", "⊕◌⊗"),
        (&["◌⊛◌", "⟪◌∣◌⟫"], "◌⊛", "◌⊛"),
    ];
    for (names, beside_fellows, by_itself) in cases {
        for fellows in [true, false] {
            let mut c = Citing::over(TEXT, &[("lib.A", LA), ("lib.B", LB)], &[]);
            let mut lines = vec![stated("lib.A")];
            lines.extend(names.iter().map(|name| alias("lib.A.◌∙◌", name)));
            if fellows {
                lines.extend(["lib.A.◌∙◌", "lib.B.◌∙◌"].map(stated));
            }
            c.headed(&[], &lines);
            let a = c.item("lib.A", "A");
            if fellows {
                c.h.define(("either", false), |h, g| {
                    let read = (h.entry).term(&mut h.names, g, Span::new(0, cut), &both);
                    (g.global(a, AT), read.expect("it reads"))
                });
            }
            c.h.define(("alone", false), |h, g| {
                let at = Span::new(cut + 1, TEXT.len());
                let read = (h.entry).term(&mut h.names, g, at, &one);
                let (dom, cod) = (g.global(a, AT), g.global(a, AT));
                (arrow(g, dom, cod), read.expect("it reads"))
            });
            let print = c.printed();
            let token = if fellows { beside_fellows } else { by_itself };
            let said = format!("alone = {token} A.nil\n");
            assert!(print.contains(&said), "{names:?}: {said}{print}");
        }
    }
    for (names, token) in [(&["⟪◌∣◌⟫"][..], "◌+"), (&["◌⊛◌", "⟪◌∣◌⟫"], "◌⊛")]
    {
        const TEXT: &str = "◌+ zero";
        let mut c = Citing::over(TEXT, &[("lib.N", SECTIONS)], &[]);
        let mut lines = vec![stated("lib.N.ℕ"), stated("lib.N.zero")];
        lines.extend(names.iter().map(|name| alias("lib.N.◌+◌", name)));
        c.headed(&[], &lines);
        let (nat, scope) = (c.item("lib.N", "ℕ"), lent("lib.N", None, &["zero", "◌+◌"]));
        c.h.define(("s", false), |h, g| {
            let read = (h.entry).term(&mut h.names, g, Span::new(0, TEXT.len()), &scope);
            let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
            (arrow(g, dom, cod), read.expect("it reads"))
        });
        let print = c.printed();
        let said = format!("s = {token} zero\n");
        assert!(print.contains(&said), "{names:?}: {said}{print}");
    }
    // (of two modules that pass the definition on, the line goes by the one whose name for it can write the section)
    let files = [
        ("lib.P", "pub from lib.N use ℕ, zero, ◌+◌ as ◌⊕\n"),
        ("lib.Q", "pub from lib.N use ◌+◌\n"),
    ];
    let mut c = Citing::over("", &files, &[("lib.N", SECTIONS)]);
    let names = ["ℕ", "zero", "◌⊕"];
    c.headed(&[], &names.map(|name| stated(&format!("lib.P.{name}"))));
    let [nat, zero, plus] = names.map(|name| c.item("lib.P", name));
    c.h.define(("s", false), |_, g| {
        let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
        let places = vec![None, Some(g.constructor_ref(vec![zero], AT))];
        let section = g.op_app(OpHead::Global(plus), vec![AT], places, AT);
        (arrow(g, dom, cod), section)
    });
    let print = c.printed();
    assert!(
        print.contains("from lib.Q use ◌+◌\n\nabbrev pub s : ℕ → ℕ\ns = ◌+ zero\n"),
        "{print}"
    );
}

/// The constructors that share a name have one order in elaboration, whatever order the tree has. So a group reads back though the print's lines bring them in another: where an author's text
/// had them lent `lib.B`'s first and stated lines bring `lib.A`'s first, or `lib.A`'s alone; with both orders in one module; through a module that passes one on. The print's
/// own lines stand in the order of their paths.
#[test]
fn a_shared_name_reads_back_in_whatever_order_the_tree_has_its_constructors() {
    const TEXT: &str = "nil ∙ nil";
    const PASSES_ON: &str = "pub from lib.A use A, nil, ◌∙◌\n";
    let of = |module: &str| ["◌∙◌", "nil"].map(|name| stated(&format!("{module}.{name}")));
    let (ab, ba, rb) = (["lib.A", "lib.B"], ["lib.B", "lib.A"], ["lib.R", "lib.B"]);
    for (lines, orders) in [
        ([of("lib.A"), of("lib.B")].concat(), vec![ba]),
        (of("lib.A").to_vec(), vec![ba]),
        (Vec::new(), vec![ba]),
        (Vec::new(), vec![ab, ba]),
        (Vec::new(), vec![rb]),
    ] {
        let files = [("lib.A", LA), ("lib.B", LB), ("lib.R", PASSES_ON)];
        let (there, others): (Vec<_>, Vec<_>) =
            (files.into_iter()).partition(|(name, _)| orders[0].contains(name));
        let mut c = Citing::over(TEXT, &there, &others);
        if !lines.is_empty() {
            c.headed(&[], &lines);
        }
        let b = c.item("lib.B", "B");
        for (name, order) in ["x", "y"].into_iter().zip(&orders) {
            let scope = lent_in_order(order);
            c.h.define((name, false), |h, g| {
                let read = (h.entry).term(&mut h.names, g, Span::new(0, TEXT.len()), &scope);
                (g.global(b, AT), read.expect("it reads"))
            });
        }
        let print = c.printed();
        let at: Vec<_> = (there.iter())
            .map(|(module, _)| {
                // (a stated line keeps its order; the print's own is sorted)
                let line = |names: &str| print.find(&format!("from {module} use {names}\n"));
                line("◌∙◌, nil").or_else(|| line("nil, ◌∙◌"))
            })
            .collect();
        assert!(at[0].is_some() && at[0] < at[1], "{print}");
    }
}

const HOLD: &str = "pub data H : Type 1 where\n  hold : (X : Type 0) → X → H\n";

impl Citing {
    /// `name : H`, `name = search (hold, nil)`, where `nil` is any of `nils` ([`HOLD`] is `lib.H`).
    fn searches(&mut self, name: &str, nils: Vec<GlobalId>) {
        let search = self.h.entry.prelude().named("search")[0].global;
        let [h, hold] = ["H", "hold"].map(|name| self.item("lib.H", name));
        self.h.define((name, false), |_, g| {
            let list = [vec![hold], nils].map(|entry| g.constructor_ref(entry, AT));
            let list = g.tuple(list.into(), AT);
            (g.global(h, AT), g.tactic(search, 0, AT, vec![list], AT))
        });
    }
}

/// The same where the order would decide which term `search` finds: under stated lines in either order, and of the module's own two data types, which count as it declares them.
#[test]
fn what_search_finds_under_a_shared_name_reads_back() {
    let files = [("lib.A", LA), ("lib.B", LB), ("lib.H", HOLD)];
    for [first, second] in [["lib.A", "lib.B"], ["lib.B", "lib.A"]] {
        let mut c = Citing::of(&files);
        c.headed(&[], &[stated("lib.A.nil"), stated("lib.B.nil")]);
        let nils = vec![c.item(first, "nil"), c.item(second, "nil")];
        c.searches("x", nils);
        c.printed();
    }
    for swapped in [false, true] {
        let mut c = Citing::of(&files);
        let mut nils = vec![c.data_with_nil("G").1, c.data_with_nil("F").1];
        if swapped {
            nils.reverse();
        }
        c.searches("x", nils);
        c.printed();
    }
}

/// In a host's list, which no text need be able to write, the module's own constructors come before another module's; and those of a module that the entry began earlier are another's.
#[test]
fn in_a_hosts_list_the_modules_own_constructors_come_first() {
    let mut c = Citing::of(&[("A", LA), ("lib.H", HOLD)]);
    let (z, y, a) = (
        c.data_with_nil("Z").1,
        c.data_with_nil("Y").1,
        c.item("A", "nil"),
    );
    let finds = |c: &mut Citing, nils: [GlobalId; 2], first: GlobalId| {
        let [one, other] = nils;
        let from = c.h.entry.held_so_far().len();
        for (k, nils) in [vec![first], vec![one, other], vec![other, one]]
            .into_iter()
            .enumerate()
        {
            c.searches(&format!("x{}", from + k), nils);
        }
        let held = c.h.entry.held_so_far().split_off(from);
        let bodies: Vec<_> = (held.into_iter())
            .map(|(_, view)| view.expect("admitted").body_hash)
            .collect();
        assert!(bodies.iter().all(|body| *body == bodies[0]), "{bodies:?}");
    };
    finds(&mut c, [a, z], z);
    finds(&mut c, [y, z], z);
    c.h.entry.next_module("Next").expect("it begins");
    finds(&mut c, [y, z], y);
}

/// The same of two constructors of one `mutual` block under one name, in a term and in the case of an `elim`.
#[test]
fn a_shared_name_of_one_block_reads_back_under_lines_in_either_order() {
    const BLOCK: &str = "mutual\n  pub data S : Type 0 where\n    nil : S\n    cons : T → S\n\n  pub data T : Type 0 where\n    tip : T\n";
    let tip_as_nil = UseLine {
        rename: Some(nm("nil")),
        ..stated("lib.M.tip")
    };
    for lines in [
        vec![],
        vec![tip_as_nil.clone(), stated("lib.M.nil")],
        vec![stated("lib.M.nil"), tip_as_nil],
    ] {
        let mut c = Citing::of(&[("lib.M", BLOCK)]);
        if !lines.is_empty() {
            c.headed(&[], &lines);
        }
        let [s, nil, cons, tip] = ["S", "nil", "cons", "tip"].map(|name| c.item("lib.M", name));
        c.h.define(("f", false), |h, g| {
            let [x, t] =
                ["x", "t"].map(|v| Var::given(&mut h.names, &nm(v), BY, AT).expect("a name"));
            let mut case = |con: Vec<GlobalId>, pats| crate::build::Case {
                con: PatHead::Con(con),
                at: AT,
                pats,
                body: g.constructor_ref(vec![tip, nil], AT),
            };
            let cases = vec![
                case(vec![tip, nil], Vec::new()),
                case(vec![cons], vec![ArgPat::explicit(Pat::var(t))]),
            ];
            let of = g.local(x, AT);
            let body = g.elim(Some(of), Vec::new(), cases, AT);
            let (dom, cod) = (g.global(s, AT), g.global(s, AT));
            (arrow(g, dom, cod), g.lam(vec![LamBind::Name(x)], body, AT))
        });
        c.printed();
    }
}

/// What antt's scope checker refuses in a text outside any group, such as a fixity line that names nothing of its block, is handed to the entry like any other refusal of a front end's, under no name.
/// So the print says that something is left out.
#[test]
fn a_refused_line_that_belongs_to_no_group_is_left_out_under_a_line() {
    const HEAD: &str = "from Prim use ¬◌ as ∼◌\n";
    const BODY: &str = "\nabbrev pub u : Type 0\nu = ∼ ⊥\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let text = format!("{HEAD}infix 5 ∼◌\n{BODY}");
    let driven = super::entry::printed(path, &text, stack, None, false).expect("it is driven");
    let refusal = "this fixity names `∼◌`, which is not declared in this block";
    assert_eq!(driven.errors, [(String::new(), refusal.to_string())]);
    let line =
        "-- a group is left out of this print (no verdict changes): its front end refused it\n";
    assert_eq!(driven.print.text, format!("{HEAD}{BODY}\n{line}"));
    assert!(driven.print.incomplete);
}

const SECTIONS: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nm + n = m\n\npub data Q (n : ℕ) : Type 0 where\n  q : Q n\n";
const TOKENS: &str = "from lib.N use ℕ\n\nabbrev pub ◌+ : ℕ → ℕ\n◌+ n = n\n\ninfixr 4 ◌+◌⁇◌\nabbrev pub ◌+◌⁇◌ : ℕ → ℕ → ℕ → ℕ\n◌+◌⁇◌ a b c = a\n";

impl Citing {
    /// Over [`SECTIONS`] and [`TOKENS`], with lines stated for the names of the first and for `more` of the second; with `ℕ`, `zero`, `◌+◌` and `Q`.
    fn over_sections(text: &'static str, more: &[&str]) -> (Citing, [GlobalId; 4]) {
        let mut c = Citing::over(text, &[("lib.N", SECTIONS), ("lib.S", TOKENS)], &[]);
        let first = ["ℕ", "zero", "◌+◌", "Q", "q"].map(|name| stated(&format!("lib.N.{name}")));
        let more = more.iter().map(|name| stated(&format!("lib.S.{name}")));
        c.headed(&[], &first.into_iter().chain(more).collect::<Vec<_>>());
        let ids = ["ℕ", "zero", "◌+◌", "Q"].map(|name| c.item("lib.N", name));
        (c, ids)
    }
}

/// A section can be written in no other form than the operator's. Where what is spelled like the operator, a part of it or the section's token cannot give way, a line of the print's own brings the
/// operator under another name, even where a stated line brings it: beside a `where` function under a given name, and beside a stated or declared `◌+`. The operator then goes by the new name in
/// the whole module.
#[test]
fn an_operator_is_brought_under_another_name_for_a_section_that_nothing_makes_way_for() {
    const TEXT: &str = "◌+ zero";
    #[derive(Clone, Copy, Debug)]
    enum Hider {
        Where(&'static str),
        Stated,
        Declared,
    }
    for hider in [
        Hider::Where("◌+◌"),
        Hider::Where("+"),
        Hider::Stated,
        Hider::Declared,
    ] {
        let stated: &[&str] = if matches!(hider, Hider::Stated) {
            &["◌+"]
        } else {
            &[]
        };
        let (mut c, [nat, zero, plus, _]) = Citing::over_sections(TEXT, stated);
        let scope = lent("lib.N", None, &["zero", "◌+◌"]);
        if matches!(hider, Hider::Declared) {
            c.h.define(("◌+", false), |_, g| {
                (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
            });
        }
        c.h.define(("beside", false), |_, g| {
            let [l, r] = [(); 2].map(|()| Some(g.constructor_ref(vec![zero], AT)));
            (
                g.global(nat, AT),
                g.op_app(OpHead::Global(plus), vec![AT], vec![l, r], AT),
            )
        });
        let mut g = c.h.b.group(&[], &[]);
        let read = (c.h.entry).term(&mut c.h.names, &mut g, Span::new(0, TEXT.len()), &scope);
        let read = read.expect("it reads");
        let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
        let ty = arrow(&mut g, dom, cod);
        let (helpers, written) = match hider {
            Hider::Where(name) => {
                let mut helper = c.h.b.group(&[], &[]);
                let body = helper.constructor_ref(vec![zero], AT);
                helper.clause(Lhs::Alias, body, Vec::new(), AT);
                let of = helper.global(nat, AT);
                let name = c.h.names.given(&nm(name), BY, AT).expect("a name");
                let helper = helper.where_function(name, of).expect("closes");
                (vec![helper], "s = ◌+' zero\n  where\n")
            }
            Hider::Stated | Hider::Declared => (Vec::new(), "s = ◌+' zero\n"),
        };
        g.clause(Lhs::Alias, read, helpers, AT);
        let name = c.h.names.given(&nm("s"), BY, AT).expect("a name");
        let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
        assert!(out.reports.iter().all(|d| d.status == Status::Admitted));
        let print = c.printed();
        for said in [
            "from lib.N use ◌+◌ as ◌+'◌\n",
            "beside = zero +' zero\n",
            written,
        ] {
            assert!(print.contains(said), "{hider:?}: {said}{print}");
        }
    }
}

/// A pun, `{x}`, cannot be respelled as it stands: text finds the argument by that spelling. Where it hides what can be written in no other way, it is written out, `{x = x'}`, and the variable alone
/// is respelled: in a λ and in a clause, over a section of an operator that a stated line brings. A caller still names the argument, and no other group's print moves.
#[test]
fn a_pun_that_is_in_the_way_is_written_out() {
    const TEXT: &str = "◌+ zero";
    for in_a_clause in [false, true] {
        let (mut c, [nat, zero, plus, q]) = Citing::over_sections(TEXT, &[]);
        let scope = lent("lib.N", None, &["zero", "◌+◌"]);
        c.h.define(("beside", false), |_, g| {
            let [l, r] = [(); 2].map(|()| Some(g.constructor_ref(vec![zero], AT)));
            (
                g.global(nat, AT),
                g.op_app(OpHead::Global(plus), vec![AT], vec![l, r], AT),
            )
        });
        // `s : {◌+◌ : ℕ} → Q ◌+◌ → ℕ → ℕ`
        let mut g = c.h.b.group(&[], &[]);
        let b = Var::given(&mut c.h.names, &nm("◌+◌"), BY, AT).expect("a name");
        let [d0, d1, cod] = [(); 3].map(|()| g.global(nat, AT));
        let (head, of) = (g.global(q, AT), g.local(b, AT));
        let index = g.app(head, Argument::Explicit(of), AT);
        let ty = arrow(&mut g, d1, cod);
        let ty = arrow(&mut g, index, ty);
        let implicit = Bind::Named {
            name: b,
            kind: BinderKind::Implicit,
            ty: d0,
        };
        let ty = g.pi(vec![implicit], ty, AT);
        let read = (c.h.entry).term(&mut c.h.names, &mut g, Span::new(0, TEXT.len()), &scope);
        let read = read.expect("it reads");
        let field = c.h.names.given(&nm("◌+◌"), BY, AT).expect("a name");
        let name = Var::of(&c.h.names, field);
        let y = Var::given(&mut c.h.names, &nm("y"), BY, AT).expect("a name");
        let written = match in_a_clause {
            true => {
                let pats = vec![
                    ArgPat::named(field, Pat::var(name)),
                    ArgPat::explicit(Pat::var(y)),
                ];
                let lhs = Lhs::Patterns {
                    pats,
                    head_parts: vec![AT],
                };
                g.clause(lhs, read, Vec::new(), AT);
                "s {◌+◌ = ◌+'◌} y = ◌+ zero\n"
            }
            false => {
                let binders = vec![LamBind::Implicit { field, name }, LamBind::Name(y)];
                let body = g.lam(binders, read, AT);
                g.clause(Lhs::Alias, body, Vec::new(), AT);
                "s = λ {◌+◌ = ◌+'◌} y. ◌+ zero\n"
            }
        };
        let s = c.h.names.given(&nm("s"), BY, AT).expect("a name");
        let out = (c.h.entry).submit(&c.h.names, &g.function(s, ty).expect("closes"));
        assert!(out.reports.iter().all(|d| d.status == Status::Admitted));
        let (s, made) = (out.minted[0].1, c.item("lib.N", "q"));
        c.h.define(("caller", false), |h, g| {
            let label = h.names.given(&nm("◌+◌"), BY, AT).expect("a name");
            let (f, given) = (g.global(s, AT), g.constructor_ref(vec![zero], AT));
            let f = g.app(f, Argument::Named(label, given), AT);
            let of = g.constructor_ref(vec![made], AT);
            let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
            (arrow(g, dom, cod), g.app(f, Argument::Explicit(of), AT))
        });
        let print = c.printed();
        for said in [
            "beside = zero + zero\n",
            written,
            "caller = s {◌+◌ = zero} q\n",
        ] {
            assert!(
                print.contains(said) && !print.contains(" as "),
                "{said}{print}"
            );
        }
    }
}

/// Between a pun and a `mod _` block's parameter that it hides, the pun gives way: the block, and what else mentions its parameter, keep their text.
#[test]
fn a_pun_gives_way_before_a_blocks_parameter() {
    let (mut c, [nat, _, _, q]) = Citing::over_sections("", &[]);
    let k = Var::given(&mut c.h.names, &nm("k"), BY, AT).expect("a name");
    let block = c.block(k, nat);
    // `s : {k : ℕ} → Q k → ℕ`, `s = λ {k} y. k`, where the last `k` is the block's
    c.h.define_under(&[&block], ("s", false), |h, g| {
        let b = Var::given(&mut h.names, &nm("k"), BY, AT).expect("a name");
        let (head, of, cod) = (g.global(q, AT), g.local(b, AT), g.global(nat, AT));
        let index = g.app(head, Argument::Explicit(of), AT);
        let ty = arrow(g, index, cod);
        let implicit = Bind::Named {
            name: b,
            kind: BinderKind::Implicit,
            ty: g.global(nat, AT),
        };
        let field = h.names.given(&nm("k"), BY, AT).expect("a name");
        let name = Var::of(&h.names, field);
        let y = Var::given(&mut h.names, &nm("y"), BY, AT).expect("a name");
        let body = g.local(k, AT);
        let binders = vec![LamBind::Implicit { field, name }, LamBind::Name(y)];
        (g.pi(vec![implicit], ty, AT), g.lam(binders, body, AT))
    });
    c.h.define_under(&[&block], ("t", false), |_, g| {
        (g.global(nat, AT), g.local(k, AT))
    });
    let print = c.printed();
    for said in [
        "mod _ (k : ℕ) where\n",
        "  s = λ {k = k'} y. k\n",
        "  t = k\n",
    ] {
        assert!(print.contains(said), "{said}{print}");
    }
}

/// What a reader makes of `a + b` hangs on more than the walk models: it refuses the form where another name in scope begins like `◌+◌` and has another fixity, or none, and it takes the operator for all the
/// constructors of that name. So a group that other names do not mend is tried once more with its operators in prefix form, which a reader takes as it stands. A group beside it keeps the
/// operator form.
#[test]
fn a_group_that_other_names_do_not_mend_is_tried_with_its_operators_in_prefix_form() {
    const TEXT: &str = "zero + zero";
    for (binder, stated, written) in [
        (Some("◌+"), &[][..], "full = λ ◌+. ◌+◌ zero zero\n"),
        (Some("◌+◌'"), &[], "full = λ ◌+◌'. ◌+◌ zero zero\n"),
        (None, &["◌+◌⁇◌"], "full = ◌+◌ zero zero\n"),
    ] {
        let (mut c, [nat, zero, plus, _]) = Citing::over_sections(TEXT, stated);
        let scope = lent("lib.N", None, &["zero", "◌+◌"]);
        c.h.define(("full", false), |h, g| {
            let read = (h.entry).term(&mut h.names, g, Span::new(0, TEXT.len()), &scope);
            let (read, dom, cod) = (
                read.expect("it reads"),
                g.global(nat, AT),
                g.global(nat, AT),
            );
            match binder {
                Some(name) => {
                    let v = Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
                    (arrow(g, dom, cod), g.lam(vec![LamBind::Name(v)], read, AT))
                }
                None => (cod, read),
            }
        });
        if binder.is_some() {
            c.h.define(("beside", false), |_, g| {
                let [l, r] = [(); 2].map(|()| Some(g.constructor_ref(vec![zero], AT)));
                (
                    g.global(nat, AT),
                    g.op_app(OpHead::Global(plus), vec![AT], vec![l, r], AT),
                )
            });
        }
        let print = c.printed();
        assert!(
            print.contains(written)
                && print.ends_with("beside = zero + zero\n") == binder.is_some(),
            "{print}"
        );
    }
    // (one of two constructors that share an operator's name, applied alone)
    let mut c = Citing::of(&[("lib.A", LA), ("lib.B", LB)]);
    let (a, nil) = (c.item("lib.A", "A"), c.item("lib.A", "nil"));
    let both = vec![c.item("lib.A", "◌∙◌"), c.item("lib.B", "◌∙◌")];
    for (name, applied) in [("either", both.clone()), ("alone", vec![both[0]])] {
        c.h.define((name, false), |_, g| {
            let [l, r] = [(); 2].map(|()| Some(g.constructor_ref(vec![nil], AT)));
            (
                g.global(a, AT),
                g.op_app(OpHead::Con(applied), vec![AT], vec![l, r], AT),
            )
        });
    }
    let print = c.printed();
    assert!(
        print.contains("either = A.nil ∙ A.nil\n")
            && print.ends_with("alone = A.◌∙◌ A.nil A.nil\n"),
        "{print}"
    );
}

/// In the type that is expected here an implicit binder comes after an explicit one. A section's open places pass over it, as a written λ's binders do, so as built `s` is refused: there is
/// room for one place. The print leaves it out all the same, and writes no λ.
#[test]
fn a_section_past_an_implicit_binder_is_left_out_and_not_written_as_a_lambda() {
    const LIB: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data Rg : ℕ → Type 0 where\n  rg : (n : ℕ) → Rg n\n\naxiom pub ◌⊕◌ : (a : ℕ) → (n : ℕ) → Rg n\n";
    let mut c = Citing::of(&[("lib.I", LIB)]);
    let [nat, rg, plus] = ["ℕ", "Rg", "◌⊕◌"].map(|name| c.item("lib.I", name));
    let mut g = c.h.b.group(&[], &[]);
    let [a, n] = ["a", "n"].map(|x| Var::given(&mut c.h.names, &nm(x), BY, AT).expect("a name"));
    let (head, at) = (g.global(rg, AT), g.local(n, AT));
    let cod = g.app(head, Argument::Explicit(at), AT);
    let binds =
        [(a, BinderKind::Explicit), (n, BinderKind::Implicit)].map(|(name, kind)| Bind::Named {
            name,
            kind,
            ty: g.global(nat, AT),
        });
    let ty = g.pi(binds.into(), cod, AT);
    let body = g.op_app(OpHead::Global(plus), vec![AT], vec![None, None], AT);
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("s"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert_eq!(
        out.reports[0].status,
        Status::Rejected,
        "{:?}",
        out.reports[0].errors
    );
    let print = c.h.entry.printed();
    assert!(
        print.text.contains("-- `s` is left out of this print") && !print.text.contains('λ'),
        "{}",
        print.text
    );
    assert!(
        print.incomplete && print.read_otherwise.is_empty(),
        "{}",
        print.text
    );
}

/// Among the arguments of an application a closed operator in operator form is one operand, so there it takes no parentheses.
#[test]
fn a_closed_operator_as_an_argument_takes_no_parentheses() {
    const LIB: &str =
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub ⌜◌⌝ : ℕ → ℕ\n⌜◌⌝ n = n\n";
    let mut c = Citing::of(&[("lib.Q", LIB)]);
    c.headed(
        &[],
        &["ℕ", "zero", "suc", "⌜◌⌝"].map(|name| stated(&format!("lib.Q.{name}"))),
    );
    let (nat, zero) = (c.item("lib.Q", "ℕ"), c.item("lib.Q", "zero"));
    let (suc, quote) = (c.item("lib.Q", "suc"), c.item("lib.Q", "⌜◌⌝"));
    c.h.define(("one", false), |_, g| {
        let inner = g.constructor_ref(vec![zero], AT);
        let quoted = g.op_app(OpHead::Global(quote), vec![AT, AT], vec![Some(inner)], AT);
        let head = g.constructor_ref(vec![suc], AT);
        (
            g.global(nat, AT),
            g.app(head, Argument::Explicit(quoted), AT),
        )
    });
    let print = c.printed();
    assert!(print.ends_with("one = suc ⌜ zero ⌝\n"), "{print}");
}

/// Where another operator goes on at the closed one's first part, a reader takes `f ⟪ x ⟫` for that other one; where another begins with that part, it refuses
/// `f ⟪ x ⟫`. antt's own scope checker sees it, and the group is written again with the parentheses.
#[test]
fn a_closed_operator_keeps_its_parentheses_where_another_goes_on_at_its_first_part() {
    const NAT: &str =
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub ⟪◌⟫ : ℕ → ℕ\n⟪◌⟫ n = n\n\n";
    let others = [
        (
            "◌⟪◌⟫",
            "infixl 9 ◌⟪◌⟫\npub ◌⟪◌⟫ : ℕ → ℕ → ℕ\n◌⟪◌⟫ m n = m\n",
        ),
        ("⟪◌", "infix 9 ⟪◌\npub ⟪◌ : ℕ → ℕ\n⟪◌ n = n\n"),
    ];
    for (other, declared) in others {
        let lib = format!("{NAT}{declared}");
        let mut c = Citing::of(&[("lib.Q", &lib)]);
        c.headed(
            &[],
            &["ℕ", "zero", "suc", "⟪◌⟫", other].map(|name| stated(&format!("lib.Q.{name}"))),
        );
        let (nat, zero) = (c.item("lib.Q", "ℕ"), c.item("lib.Q", "zero"));
        let (suc, boxed) = (c.item("lib.Q", "suc"), c.item("lib.Q", "⟪◌⟫"));
        c.h.define(("one", false), |_, g| {
            let inner = g.constructor_ref(vec![zero], AT);
            let boxed = g.op_app(OpHead::Global(boxed), vec![AT, AT], vec![Some(inner)], AT);
            let head = g.constructor_ref(vec![suc], AT);
            (
                g.global(nat, AT),
                g.app(head, Argument::Explicit(boxed), AT),
            )
        });
        let print = c.printed();
        assert!(
            print.ends_with("one = suc (⟪ zero ⟫)\n"),
            "{other}: {print}"
        );
    }
}

/// Where a keyword's form wants ONE item, the parser cuts one off before any operator is looked for: there a closed operator keeps its parentheses. (Bare, the whole print would
/// not parse.)
#[test]
fn a_closed_operator_keeps_its_parentheses_where_one_item_is_wanted() {
    const LIB: &str = "pub data 𝟙 : Type 0 where\n  ★ : 𝟙\n\npub ⌜◌⌝ : 𝟙 → 𝟙\n⌜◌⌝ n = n\n";
    let mut c = Citing::of(&[("lib.Q", LIB)]);
    c.headed(
        &[],
        &["𝟙", "★", "⌜◌⌝"].map(|name| stated(&format!("lib.Q.{name}"))),
    );
    let (one, star, quote) = (
        c.item("lib.Q", "𝟙"),
        c.item("lib.Q", "★"),
        c.item("lib.Q", "⌜◌⌝"),
    );
    c.h.define(("pick", false), |_, g| {
        let inner = g.constructor_ref(vec![star], AT);
        let quoted = g.op_app(OpHead::Global(quote), vec![AT, AT], vec![Some(inner)], AT);
        let case = crate::build::Case {
            con: PatHead::Con(vec![star]),
            at: AT,
            pats: Vec::new(),
            body: g.constructor_ref(vec![star], AT),
        };
        (
            g.global(one, AT),
            g.elim(Some(quoted), Vec::new(), vec![case], AT),
        )
    });
    let print = c.printed();
    assert!(print.contains("pick = elim (⌜ ★ ⌝) ["), "{print}");
}

/// In a group with a section too a closed operator that is an argument stands bare where nothing else can be read.
#[test]
fn parentheses_are_spared_in_a_group_that_leaves_a_place_open() {
    const LIB: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub ⟪◌⟫ : ℕ → ℕ\n⟪◌⟫ n = n\n\ninfixl 6 ◌⊕◌\npub ◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ m n = m\n";
    let mut c = Citing::of(&[("lib.Q", LIB)]);
    c.headed(
        &[],
        &["ℕ", "zero", "suc", "⟪◌⟫", "◌⊕◌"].map(|name| stated(&format!("lib.Q.{name}"))),
    );
    let (nat, zero, suc) = (
        c.item("lib.Q", "ℕ"),
        c.item("lib.Q", "zero"),
        c.item("lib.Q", "suc"),
    );
    let (boxed, plus) = (c.item("lib.Q", "⟪◌⟫"), c.item("lib.Q", "◌⊕◌"));
    c.h.define(("section", false), |_, g| {
        let inner = g.constructor_ref(vec![zero], AT);
        let boxed = g.op_app(OpHead::Global(boxed), vec![AT, AT], vec![Some(inner)], AT);
        let head = g.constructor_ref(vec![suc], AT);
        let filled = g.app(head, Argument::Explicit(boxed), AT);
        let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
        (
            arrow(g, dom, cod),
            g.op_app(OpHead::Global(plus), vec![AT], vec![Some(filled), None], AT),
        )
    });
    let print = c.printed();
    assert!(print.contains("section = suc ⟪ zero ⟫ ⊕◌\n"), "{print}");
}

/// A group that antt refused as it was built stands in the print whole, under a line that names what was refused; so does one that was skipped for its sake. What is ill typed as it was
/// built need not be so as it is read: here a host builds the NUMBER 0 where a dimension is wanted ([`Group::numeral`]), which antt refuses, and no text says that a `0` is a number and no
/// end of the interval. (Formerly nothing in such a print told that it is admitted though what was built was not.) The print lacks nothing, so it is not
/// marked incomplete. Of a `mutual` block the line names the members that were refused.
#[test]
fn a_group_that_was_refused_as_it_was_built_stands_under_a_line_that_says_so() {
    const LINE: &str =
        "pub data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev pub line : (i : 𝕀) → ℕ\nline i = zero\n";
    let mut c = Citing::of(&[("lib.L", LINE)]);
    let (nat, line) = (c.item("lib.L", "ℕ"), c.item("lib.L", "line"));
    type Body<'a> = &'a dyn Fn(&mut Group<'static>) -> Node;
    fn function(c: &mut Citing, nat: GlobalId, name: &str, body: Body<'_>) -> Built<'static> {
        let mut g = c.h.b.group(&[], &[]);
        let (ty, body) = (g.global(nat, AT), body(&mut g));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = c.h.names.given(&nm(name), BY, AT).expect("a name");
        g.function(name, ty).expect("closes")
    }
    let define = |c: &mut Citing, name: &str, body: Body<'_>| {
        let built = function(c, nat, name, body);
        let out = (c.h.entry).submit(&c.h.names, &built);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        (out.minted[0].1, out.reports[0].status)
    };
    let at = |g: &mut Group<'static>, end: Node| {
        let f = g.global(line, AT);
        g.app(f, Argument::Explicit(end), AT)
    };
    let (_, an_end) = define(&mut c, "end", &|g| {
        let end = g.dim(crate::build::Dim::ZERO, AT);
        at(g, end)
    });
    let (number, a_number) = define(&mut c, "number", &|g| {
        let end = g.numeral("0", AT);
        at(g, end)
    });
    let (_, after) = define(&mut c, "after", &|g| g.global(number, AT));
    assert_eq!(
        [an_end, a_number, after],
        [Status::Admitted, Status::Rejected, Status::Skipped]
    );
    // (no function of a `mutual` block is an alias, so both members are rejected)
    let members = ["m1", "m2"].map(|name| function(&mut c, nat, name, &|g| g.global(number, AT)));
    let block = crate::build::mutual(&[], members.into(), false).expect("a block");
    let out = (c.h.entry).submit(&c.h.names, &block);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert!(
        out.reports.iter().all(|d| d.status.is_rejected()),
        "{:?}",
        out.reports
    );
    let print = c.h.entry.printed();
    let said = |names: &str| {
        format!("-- antt refused {names} as it was built: the module's report says why\n")
    };
    let text = &print.text;
    assert!(
        text.contains("\n\nabbrev pub end : L.ℕ\nend = L.line 0\n"),
        "{text}"
    );
    let number = format!(
        "{}abbrev pub number : L.ℕ\nnumber = L.line 0\n",
        said("`number`")
    );
    let after = format!(
        "{}abbrev pub after : L.ℕ\nafter = number\n",
        said("`after`")
    );
    assert!(text.contains(&number) && text.contains(&after), "{text}");
    assert!(
        text.contains(&format!("{}abbrev mutual\n", said("`m1`, `m2`"))),
        "{text}"
    );
    assert_eq!(text.matches("antt refused").count(), 3, "{text}");
    assert!(
        !print.incomplete && print.read_otherwise.is_empty(),
        "{text}"
    );
}

/// What the net holds of a module's table ([`crate::print::tables_differ`]): every row that was built is read with its marks, and the reading has no `pub` row more. A private row more is
/// none of its business: the print's own `use` lines and the names that it gives generated declarations make such rows.
#[test]
fn the_net_holds_the_modules_table() {
    use crate::scope::{Exports, Import, ModuleExports, ModuleRow, ModuleRows};
    let row = |spelling: &str, id: u32, public: bool| Import {
        own: Default::default(),
        passes: Default::default(),
        spelling: spelling.to_string(),
        global: GlobalId(id),
        fixity: None,
        public,
        unfold: true,
    };
    let table =
        |module: &str, names: Vec<Import>, modules: Vec<ModuleRow>, sealed: &[u32]| ModuleExports {
            taken_at: Default::default(),
            block_in: 0,
            takes: Default::default(),
            module: module.to_string(),
            whole: true,
            file: FileId(0),
            names: Exports::new(names),
            modules: ModuleRows::new(modules),
            hidden: Default::default(),
            sealed: sealed.iter().map(|id| GlobalId(*id)).collect(),
            namespaces: Default::default(),
            beside_a_child: Vec::new(),
            syntax: Vec::new(),
            identity: String::new(),
            reach: Default::default(),
        };
    let module = |spelling: &str, public: bool| ModuleRow {
        spelling: antt_text::atoms::Unmarked::of(spelling).kept(),
        table: std::sync::Arc::new(table("lib.Low", Vec::new(), Vec::new(), &[])),
        public,
    };
    let built = || vec![row("a", 1, true), row("b", 2, false)];
    let was = table("Main", built(), vec![module("Low", true)], &[1]);
    let differ = |names: Vec<Import>, modules: Vec<ModuleRow>, sealed: &[u32]| -> Vec<_> {
        let is = table("Main", names, modules, sealed);
        let all = crate::print::tables_differ(&was, &is, &|_| true, true);
        all.into_iter().map(|(of, _)| of.map(|g| g.0)).collect()
    };
    let low = || vec![module("Low", true)];
    assert_eq!(differ(built(), low(), &[1]), []);
    // rows more that are private
    let more = [built(), vec![row("aux", 3, false)]].concat();
    assert_eq!(
        differ(more, vec![module("Low", true), module("L", false)], &[1]),
        []
    );
    // a row more that is `pub`; a row that is lost; one that has lost its `pub`, or got one
    let more = [built(), vec![row("aux", 3, true)]].concat();
    assert_eq!(differ(more, low(), &[1]), [Some(3)]);
    assert_eq!(differ(vec![row("a", 1, true)], low(), &[1]), [Some(2)]);
    assert_eq!(
        differ(vec![row("a", 1, false), row("b", 2, false)], low(), &[1]),
        [Some(1)]
    );
    assert_eq!(
        differ(vec![row("a", 1, true), row("b", 2, true)], low(), &[1]),
        [Some(2)]
    );
    // another fixity; another item under the name; another right to unfold
    let fixity = Some(Fixity {
        assoc: Assoc::Left,
        level: 6,
    });
    let infix = Import {
        fixity,
        ..row("a", 1, true)
    };
    assert_eq!(
        differ(vec![infix, row("b", 2, false)], low(), &[1]),
        [Some(1)]
    );
    assert_eq!(
        differ(vec![row("a", 4, true), row("b", 2, false)], low(), &[1]),
        [Some(1), Some(4)]
    );
    assert_eq!(differ(built(), low(), &[]), [Some(1)]);
    // the rows that denote modules
    assert_eq!(differ(built(), Vec::new(), &[1]), [None]);
    assert_eq!(differ(built(), vec![module("Low", false)], &[1]), [None]);
    assert_eq!(
        differ(built(), vec![module("Low", true), module("L", true)], &[1]),
        [None]
    );
    // what does not count is not held
    let is = table("Main", vec![row("a", 1, true)], Vec::new(), &[1]);
    assert_eq!(
        crate::print::tables_differ(&was, &is, &|g| g.0 != 2, false),
        []
    );
}

/// …and a print whose header exports otherwise than was built says so at its end. No print is known to: here a test's switch has the stated `use` lines written without their `pub`. The header
/// is in no group's tree, so only the table shows it.
#[test]
fn a_print_that_exports_otherwise_than_was_built_says_so() {
    const LIB: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n";
    let printed = |without_pub: bool| {
        let mut c = Citing::of(&[("lib.L", LIB)]);
        let public = |path: &str| UseLine {
            public: true,
            ..stated(path)
        };
        c.headed(
            &[],
            &[public("lib.L.ℕ"), public("lib.L"), stated("lib.L.zero")],
        );
        let nat = c.item("lib.L", "ℕ");
        c.h.define(("T", false), |_, g| {
            (g.universe(Level::num(0), AT), g.global(nat, AT))
        });
        crate::print::NO_LINE_IS_PUB_IN_THIS_TEST.set(without_pub);
        let print = c.h.entry.printed();
        crate::print::NO_LINE_IS_PUB_IN_THIS_TEST.set(false);
        print
    };
    let right = printed(false);
    assert!(
        right
            .text
            .starts_with("pub from lib.L use ℕ\npub use lib.L\nfrom lib.L use zero\n"),
        "{}",
        right.text
    );
    assert!(
        !right.incomplete && right.read_otherwise.is_empty(),
        "{}",
        right.text
    );
    let wrong = printed(true);
    assert!(
        wrong
            .text
            .starts_with("from lib.L use ℕ\nuse lib.L\nfrom lib.L use zero\n"),
        "{}",
        wrong.text
    );
    let of_the_item = "as it is printed the module does not export `ℕ` as it was built";
    let of_the_module =
        "as it is printed the module does not pass the module `L` on as it was built";
    for said in [of_the_item, of_the_module] {
        let line = format!(
            "-- this print does not read back as it stands here (no verdict changes): {said}"
        );
        assert!(wrong.text.contains(&line), "{}", wrong.text);
        assert!(
            wrong
                .read_otherwise
                .iter()
                .any(|(_, how)| how.starts_with(said)),
            "{:?}",
            wrong.read_otherwise
        );
    }
    assert!(
        wrong.incomplete && wrong.read_otherwise.len() == 2,
        "{:?}",
        wrong.read_otherwise
    );
}

/// The plug-in of the root `K`, whose one module `K.Main` exports the syntax `⟦◌⟧` and is filled over a text. It declares `⟦k⟧ : Type 1 → Type 1`, and `c = λ v w. ` the
/// text. Both variables have no name; both are lent to the text as `x`. It answers `⟦ k(key) ⟧` with `⟦k⟧` applied to the variable that it handed over under that key, and
/// `⟦ t(term) ⟧` with the term, which it has antt read.
struct Handing {
    built: crate::tests::cells::Cell<Option<GlobalId>>,
    /// what the author wrote
    text: &'static str,
}

impl Plugin for Handing {
    fn root(&self) -> &str {
        "K"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let main = Child {
            name: "Main".to_string(),
            public: true,
        };
        Some(if name == "K" { vec![main] } else { Vec::new() })
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "K.Main" => Ok(PluginModule {
                built: Some(BuiltModule {
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                        self.text,
                        crate::span::Handle(0),
                    )],
                    ..BuiltModule::default()
                }),
                syntax: vec!["⟦◌⟧".to_string()],
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("no module `{name}`")),
        }
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let k = self.built.get().expect("a module is being filled");
        // (what stands between the first `(` and the last `)`)
        let (from, to) = (
            at.text().find('(').expect("("),
            at.text().rfind(')').expect(")"),
        );
        if at.text().trim_start().starts_with('t') {
            let start = at.body.start as usize;
            return cx.term(Span::new(start + from + 1, start + to));
        }
        let key = &at.text()[from + 1..to];
        let Some(x) = cx.handed(key) else {
            let why = format!("nothing is handed over as `{key}`");
            return Err(Refusal::new(at.body, why));
        };
        let (head, x) = (cx.group().global(k, at.body), cx.group().local(x, at.body));
        Ok(cx.group().app(head, Argument::Explicit(x), at.body))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let mut b = m.builder();
        let of = |g: &mut Group<'t>| Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.universe(Level::num(1), AT),
            marker: AT,
        };
        // ⟦k⟧ : Type 1 → Type 1, ⟦k⟧ = λ y. y
        let mut g = b.group(&[], &[]);
        let y = Var::generated(&mut names, &nm("y"), BY, AT).expect("a hint");
        let (dom, cod, body) = (of(&mut g), g.universe(Level::num(1), AT), g.local(y, AT));
        let (ty, body) = (
            g.pi(vec![dom], cod, AT),
            g.lam(vec![LamBind::Name(y)], body, AT),
        );
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let k = names.given(&nm("⟦k⟧"), BY, AT)?;
        let k = m.submit(&names, &g.function(k, ty).expect("closes")).minted[0].1;
        // c : Type 1 → Type 1 → Type 1, c = λ v w. the text; with one domain more where the text is a λ
        let mut g = b.group(&[], &[]);
        let [v, w] =
            ["v", "w"].map(|n| Var::generated(&mut names, &nm(n), BY, AT).expect("a hint"));
        let scope = GuestScope {
            uses: super::leaves(&["K.Main.{syntax ⟦◌⟧}"]),
            locals: vec![(nm("x"), v), (nm("x"), w)],
            handed: [("x", v), ("x", w), ("entry x", v), ("mutual", w), ("z", v)]
                .map(|(key, var)| (key.to_string(), var))
                .into(),
            ..GuestScope::default()
        };
        self.built.set(Some(k));
        let body = m.term(&mut names, &mut g, m.stretch(0), &scope);
        self.built.set(None);
        let body = g.lam(vec![LamBind::Name(v), LamBind::Name(w)], body?, AT);
        let domains = if self.text.starts_with('λ') { 3 } else { 2 };
        let doms = (0..domains).map(|_| of(&mut g)).collect();
        let cod = g.universe(Level::num(1), AT);
        let ty = g.pi(doms, cod, AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let c = names.given(&nm("c"), BY, AT)?;
        m.submit(&names, &g.function(c, ty).expect("closes"));
        Ok(())
    }
}

impl Handing {
    /// The module filled over `text`: what was checked, with the prints.
    fn over(text: &'static str, stack: antt_terms::StackBudget) -> crate::session::Prints {
        let built = Default::default();
        let plugins = Plugins::new(vec![Arc::new(Handing { built, text })]).expect("one");
        let inner = Box::new(MemoryModules(Map::default()));
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let names = ["K.Main".to_string()];
        print_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("opens")
    }
}

/// The plug-in of the root `K`. `K.Hid` and what lies below it are texts. `K.Main` is filled: `c` is an author's term, which is read with the leaves that are given
/// after it, and the module's own lines bring the modules that are given last.
struct PassedOn(
    &'static str,
    &'static [&'static str],
    &'static [&'static str],
);

impl Plugin for PassedOn {
    fn root(&self) -> &str {
        "K"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let child = |name: &str| Child {
            name: name.to_string(),
            public: true,
        };
        match name {
            "K" => Some(vec![child("Hid"), child("Main")]),
            "K.Main" => Some(Vec::new()),
            _ => None,
        }
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let main = || BuiltModule {
            stretches: vec![crate::plugin::Stretch::at_the_margin(
                self.0,
                crate::span::Handle(0),
            )],
            reads: super::leaves(self.1),
            uses: (self.2.iter())
                .map(|path| super::stated_use(UseLine::new(*path, None, false, false, AT)))
                .collect(),
            ..BuiltModule::default()
        };
        match name {
            "K.Main" | "K.Hid" | "K.Hid.In" | "K.Hid.In.Low" => Ok(PluginModule {
                built: (name == "K.Main").then(main),
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("no module `{name}`")),
        }
    }
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.body, "no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let mut g = m.builder().group(&[], &[]);
        let scope = GuestScope {
            uses: super::leaves(self.1),
            ..GuestScope::default()
        };
        let body = m.term(&mut names, &mut g, m.stretch(0), &scope)?;
        let ty = g.universe(Level::num(1), AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let c = names.given(&nm("c"), BY, AT)?;
        m.submit(&names, &g.function(c, ty).expect("closes"));
        Ok(())
    }
}

#[test]
fn an_item_with_no_other_way_is_written_through_a_row_for_a_plug_ins_module() {
    antt_terms::with_large_stack(|stack| {
        let texts = [
            ("K.Hid", "mod In\npub use K.Hid.In.Low as Pub\n"),
            ("K.Hid.In", "pub mod Low\n"),
            ("K.Hid.In.Low", LOW),
        ];
        let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
        let inner = Box::new(MemoryModules(texts.into_iter().collect()));
        let host = PassedOn("two", &["K.Hid.Pub.{two}"], &[]);
        let plugins = Plugins::new(vec![Arc::new(host)]).expect("one");
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let names = ["K.Main".to_string()];
        let printed = print_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("opens");
        let built = printed.checked.module("K.Main").expect("reported");
        assert!(built.accepted(), "{:?} {:?}", built.stopped, built.decls);
        let print = &printed.prints[0].1;
        assert!(
            print.read_otherwise.is_empty() && print.text.contains("Pub.two"),
            "{}",
            print.text
        );
    });
}

/// A module that is passed on by a row has children of its own, and a leaf may lead to one of them through the row. The print's path through that row reads back, and no line says otherwise.
#[test]
fn a_path_through_a_row_reads_back_where_a_leaf_leads_below_the_row() {
    antt_terms::with_large_stack(|stack| {
        let texts = [
            ("core.List", format!("pub mod Sorted\n\n{LOW}")),
            ("core.List.Sorted", LOW.replace("two", "one")),
            ("std.Specs", "pub use core.List\n".to_string()),
            ("std.Alias", "pub use core.List\n".to_string()),
        ];
        let texts = texts.map(|(name, text)| (name.to_string(), text));
        let leaves = &["std.Specs.List.{two}", "std.Specs.List.Sorted.{one}"];
        let below = &["std.Specs.List.Sorted.{one}"];
        for (host, written) in [
            (PassedOn("two", leaves, &[]), "c = Specs.List.two\n"),
            (
                PassedOn("one", leaves, &["std.Specs.List"]),
                "c = List.Sorted.one\n",
            ),
            // the stated line comes to `List` by another way than the leaf
            (
                PassedOn("one", below, &["core.List"]),
                "c = List.Sorted.one\n",
            ),
            (
                PassedOn("one", below, &["std.Alias.List"]),
                "c = List.Sorted.one\n",
            ),
        ] {
            let inner = Box::new(MemoryModules(texts.iter().cloned().collect()));
            let plugins = Plugins::new(vec![Arc::new(host)]).expect("one");
            let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
            let names = ["K.Main".to_string()];
            let printed = print_modules(&names, &mut resolve, CheckOptions::on(stack));
            let print = &printed.expect("opens").prints[0].1;
            assert!(
                !print.incomplete && print.text.ends_with(written),
                "{}",
                print.text
            );
            let main = ("Main".to_string(), print.text.clone());
            let mut resolve = MemoryModules(texts.iter().cloned().chain([main]).collect());
            let read = check_modules(&["Main".to_string()], &mut resolve, CheckOptions::on(stack));
            let read = read.expect("it opens");
            let read = read.module("Main").expect("reported");
            assert!(read.accepted(), "{}\n{:?}", print.text, read.decls);
        }
    });
}

/// Texts, and where libraries are mounted for all of them.
struct Mounted(MemoryModules, antt_text::show::Mounts);

impl crate::session::Modules for Mounted {
    fn mounts(&mut self, _: &str) -> antt_text::show::Mounts {
        self.1.clone()
    }
    fn read(&mut self, name: &str) -> Result<crate::session::ModuleText, String> {
        self.0.read(name)
    }
    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
        self.0.children_given(name)
    }
}

/// A line of the print's own brings a mounted library under the last name of the path at which it is mounted, unless that is `package`. A stated line keeps the name that it gave.
#[test]
fn a_mounted_library_goes_by_the_last_name_of_its_mount() {
    antt_terms::with_large_stack(|stack| {
        let texts = [("a-specs", "two"), ("b-specs", "one")];
        let texts = texts.map(|(name, item)| (name.to_string(), LOW.replace("two", item)));
        let alike = &["R.a.specs.{two}", "R.b.specs.{one}"];
        for (at, leaves, stated, header, written) in [
            (
                ["R.a.specs", "R.b.specs"],
                alike,
                &[][..],
                format!("{OWN}use R.a.specs\nuse R.b.specs as specs'\n"),
                "c = specs.two → specs'.one\n",
            ),
            (
                ["R.a.specs", "R.b.specs"],
                alike,
                &["b-specs"],
                format!("use R.b.specs as b-specs\n{OWN}use R.a.specs\n"),
                "c = specs.two → b-specs.one\n",
            ),
            (
                ["R.a-specs", "R.package"],
                &["R.a-specs.{two}", "R.«package».{one}"],
                &[],
                format!("{OWN}use R.a-specs\nuse R.package as package'\n"),
                "c = a-specs.two → package'.one\n",
            ),
        ] {
            let over = |texts: Vec<(String, String)>| {
                let top = at.iter().zip(["a-specs", "b-specs"]);
                let mounts = antt_text::show::Mounts {
                    top: top
                        .map(|(at, it)| (at.to_string(), it.to_string()))
                        .collect(),
                    ..Default::default()
                };
                Mounted(MemoryModules(texts.into_iter().collect()), mounts)
            };
            let host = PassedOn("two → one", leaves, stated);
            let plugins = Plugins::new(vec![Arc::new(host)]).expect("one");
            let inner = Box::new(over(texts.to_vec()));
            let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
            let names = ["K.Main".to_string()];
            let printed = print_modules(&names, &mut resolve, CheckOptions::on(stack));
            let print = &printed.expect("opens").prints[0].1;
            let text = &print.text;
            assert!(
                !print.incomplete && text.starts_with(&header) && text.ends_with(written),
                "{text}"
            );
            let main = ("Main".to_string(), text.clone());
            let mut resolve = over(texts.iter().cloned().chain([main]).collect());
            let read = check_modules(&["Main".to_string()], &mut resolve, CheckOptions::on(stack));
            let read = read.expect("it opens");
            let read = read.module("Main").expect("reported");
            assert!(read.accepted(), "{text}\n{:?}", read.decls);
        }
    });
}

/// What a plug-in binds around an author's text while it fills a module reaches its `build` by a key of its own ([`Scope::handed`]). All is admitted, and the print reads
/// back with no plug-in at all.
#[test]
fn a_plug_in_is_handed_the_variables_that_it_bound_around_the_text() {
    antt_terms::with_large_stack(|stack| {
        for (text, wanted) in [
            // of two under one key, the last
            ("⟦ k(x) ⟧", "c = λ v w. ⟦k⟧ w\n"),
            // a binder of the author's own does not come between, though the text's `x` would mean it
            ("λ x. ⟦ k(x) ⟧", "c = λ v w. λ x. ⟦k⟧ w\n"),
            // a key need not be a name: so the outer of two that are lent under one spelling is reached,
            ("⟦ k(entry x) ⟧", "c = λ v w. ⟦k⟧ v\n"),
            // and a variable whose name in the plug-in's language is a reserved word of antt's
            ("⟦ k(mutual) ⟧", "c = λ v w. ⟦k⟧ w\n"),
            // a use within a term that the plug-in has antt read for another use gets the same list
            ("⟦ t(⟦ k(x) ⟧) ⟧", "c = λ v w. ⟦k⟧ w\n"),
        ] {
            let printed = Handing::over(text, stack);
            let built = printed.checked.module("K.Main").expect("reported");
            assert!(built.accepted(), "{:?} {:?}", built.stopped, built.decls);
            let [(_, print)] = &printed.prints[..] else {
                panic!("one is filled: {:?}", printed.prints);
            };
            assert!(print.text.ends_with(wanted), "{}", print.text);
            assert!(
                !print.incomplete && print.read_otherwise.is_empty(),
                "{}",
                print.text
            );
            let main = [("Main".to_string(), print.text.clone())];
            let mut resolve = MemoryModules(main.into_iter().collect());
            let read = check_modules(&["Main".to_string()], &mut resolve, CheckOptions::on(stack));
            let read = read.expect("it opens");
            let read = read.module("Main").expect("reported");
            assert!(read.accepted(), "{}\n{:?}", print.text, read.decls);
        }
    });
}

/// The list and the text's scope are apart. A key under which nothing was handed over gives nothing, whatever the text binds under that spelling; and no text sees what
/// is handed over and not lent.
#[test]
fn what_is_handed_over_and_the_texts_scope_are_apart() {
    antt_terms::with_large_stack(|stack| {
        for (text, why) in [
            ("λ y. ⟦ k(y) ⟧", "nothing is handed over as `y`"),
            ("z", "`z` is not in scope"),
        ] {
            let printed = Handing::over(text, stack);
            let built = printed.checked.module("K.Main").expect("reported");
            assert!(!built.accepted(), "{:?}", built.decls);
            let said = format!("{:?} {:?}", built.stopped, built.decls);
            assert!(said.contains(why), "{said}");
        }
    });
}

/// A front end's call of a prefix operator `←_` is written prefix, `←_ a`: in operator form it would put `←` first in a bracket wherever it is an argument, and
/// `(← a)` is a nested action, or is refused as ambiguous. The print reads back, alone and as an argument. (No text
/// gives the second: `(← a)` is refused. What a text does give, sections and a `do` block's statements among it, is the fixture
/// `core/OperatorsWithTheArrow.antt`, whose print [`the_prints_of_the_accepted_fixtures_and_the_library_read_back`] reads back.)
#[test]
fn a_call_of_an_operator_that_begins_with_the_arrow_is_written_prefix() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let t1 = |g: &mut Group<'static>| {
        let (a, b) = (g.global(t, AT), g.global(t, AT));
        arrow(g, a, b)
    };
    let ident = |h: &mut Host, g: &mut Group<'static>| {
        let x = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let body = g.local(x, AT);
        g.lam(vec![LamBind::Name(x)], body, AT)
    };
    let idf = h.define(("idf", false), |h, g| (t1(g), ident(h, g)));
    let mut g = h.b.group(&[], &[]);
    let (ty, body) = (t1(&mut g), ident(&mut h, &mut g));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("←◌"), BY, AT).expect("a name");
    let (assoc, level) = (Assoc::Right, 20);
    g.fixity(name, Fixity { assoc, level });
    let out = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
    let op = out.minted[0].1;
    for as_an_argument in [false, true] {
        let name = if as_an_argument { "nested" } else { "bare" };
        h.define((name, false), |h, g| {
            let a = Var::given(&mut h.names, &nm("a"), BY, AT).expect("a name");
            let l = g.local(a, AT);
            let mut whole = g.op_app(OpHead::Global(op), vec![AT], vec![Some(l)], AT);
            if as_an_argument {
                let f = g.global(idf, AT);
                whole = g.app(f, Argument::Explicit(whole), AT);
            }
            (t1(g), g.lam(vec![LamBind::Name(a)], whole, AT))
        });
    }
    let print = h.entry.printed();
    assert!(
        print.read_otherwise.is_empty(),
        "{:?}\n{}",
        print.read_otherwise,
        print.text
    );
    assert!(print.text.contains("bare = λ a. ←◌ a"), "{}", print.text);
    assert!(
        print.text.contains("nested = λ a. idf (←◌ a)"),
        "{}",
        print.text
    );
    let stack = antt_terms::StackBudget::UNLIMITED;
    let path = std::path::Path::new("Main.antt");
    let read = super::entry::printed(path, &print.text, stack, None, false).expect("it is driven");
    assert!(read.errors.is_empty(), "{:?}\n{}", read.errors, print.text);
}
