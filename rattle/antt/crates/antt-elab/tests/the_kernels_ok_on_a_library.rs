// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Globals::judge` on well-typed terms in number. The kernel's own tests of it ask
//! about a small cast and about random raw terms, nearly all of which are refused. Here a whole
//! library is elaborated, and every definition that has a body gives questions whose answer is
//! known, or can be had from `Globals::add_definition` in a second session that holds the same library.
//! The answers on pairs of types are also held to a law: equality is an equivalence relation. And each
//! sealed constant (`docs/kernel/sealed.md`) is compared with what it seals, with its face assumed and,
//! where that is well typed, with nothing assumed.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "a test reads what it likes"
)]

use antt_elab::project::Project;
use antt_elab::session::{CheckOptions, Verdict, check_library};
use antt_terms::globals::{DefBody, Statement};
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{DefId, Ix, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The library with this source root, elaborated in one session of the kernel's.
fn session_of(src: &Path, stack: StackBudget) -> Globals {
    let project = Project::locate(src).expect("readable").expect("a project");
    let here = std::fs::canonicalize(src).expect("a directory");
    let library = (project.libraries.iter())
        .position(|l| {
            std::fs::canonicalize(l.src().expect("a library of files"))
                .ok()
                .as_ref()
                == Some(&here)
        })
        .expect("a library's source root");
    let limits = Limits::on(stack);
    let options = CheckOptions::under(limits);
    let checked = check_library(&project, library, options).expect("checked");
    let verdict = Verdict::of_file(&[], None, &checked.modules);
    assert!(
        checked.unusable.is_empty()
            && matches!(verdict, Verdict::Accepted | Verdict::AcceptedWithAxioms),
        "the library is not admitted in full"
    );
    checked.globals
}

/// "yes", "no", or the kind of the refusal.
fn in_words<T>(answer: Result<Option<T>, Error>) -> String {
    match answer {
        Ok(Some(_)) => "yes".to_string(),
        Ok(None) => "no".to_string(),
        Err(e) => format!("{:?}", e.kind),
    }
}

/// A definition with a body: its number, level parameters, type and body.
struct Defined {
    id: DefId,
    name: String,
    levels: Vec<String>,
    ty: TmId,
    body: TmId,
}

/// (An abbreviation's twin is left out: it is the abbreviation's own body over fewer parameters. The far pairs of the sample go by how
/// many definitions there are, so each new twin would move them all. `Prim.Axiom.resize`, which came after the floors were set, is left out for that reason alone.)
fn defined(g: &Globals) -> Vec<Defined> {
    let with_body = g
        .defs()
        .iter()
        .enumerate()
        .filter_map(|(i, d)| Some((i, d?)))
        .filter(|(_, d)| !d.name.ends_with(".@abbrev"))
        .filter(|(_, d)| !d.name.starts_with("Prim.Axiom.resize"))
        .filter_map(|(i, d)| {
            Some(Defined {
                id: DefId(u32::try_from(i).expect("few")),
                name: d.name.to_string(),
                levels: d.level_names.iter().map(|n| n.to_string()).collect(),
                ty: d.ty,
                body: d.body.term()?,
            })
        });
    with_body.collect()
}

/// A sealed constant `f : A [ψ ↦ u]` (`docs/kernel/sealed.md`): its number, level parameters, and `A`, `ψ` and `u`.
struct Sealed {
    id: DefId,
    name: String,
    levels: Vec<String>,
    ty: TmId,
    face: TmId,
    behind: TmId,
}

fn sealed(g: &Globals) -> Vec<Sealed> {
    let rows = g.defs().iter().enumerate();
    rows.filter_map(|(i, d)| Some((i, d?)))
        .filter(|(_, d)| d.body == DefBody::Sealed)
        .map(|(i, d)| {
            let Tm::SubTy(ty, face, behind) = g.terms().get(d.ty) else {
                panic!("{}: sealed, but its declared type is not a subtype", d.name)
            };
            Sealed {
                id: DefId(u32::try_from(i).expect("few")),
                name: d.name.to_string(),
                levels: d.level_names.iter().map(|n| n.to_string()).collect(),
                ty,
                face,
                behind,
            }
        })
        .collect()
}

/// A reference to definition `id`, at its own level parameters, of which there are `levels`.
fn reference(ts: &Terms, id: DefId, levels: usize) -> TmId {
    let own: Vec<_> = (0..levels)
        .map(|k| ts.level(Level::param(LevelParam(u32::try_from(k).expect("few")), 0)))
        .collect();
    ts.add(Tm::Def(id, ts.level_args(&own)))
}

#[derive(Default, Debug)]
struct Counts {
    definitions: usize,
    /// `body : type`, of each definition: a yes, as it was when the definition was admitted
    own_body: usize,
    /// `the constant ≡ body : type`, of each definition: a yes, unless the task runs past a limit, which the definition's own check stayed
    /// within: the comparison can cost far more than the check. (In the cubical port all of `Hopf.sect-sq`'s kernel tasks come to 4,568
    /// steps; `Hopf.sect-sq.@unfolding` compared with its body runs past 50,000,000.)
    unfolds_yes: usize,
    unfolds_lost: usize,
    /// `body : another definition's type`, as the second session's admitting call answers
    elsewhere_yes: usize,
    elsewhere_refused: usize,
    /// `type ≡ another definition's type`
    types_yes: usize,
    types_no: usize,
    types_refused: usize,
    /// Of `types_yes`, those that the ones before them imply by symmetry and transitivity. Most are one pair asked the other way
    /// round. A "no" in the place of one of these is a breach of the law ([`Joined::breach`]).
    types_yes_implied: usize,
    /// `type ≡ type`, asked of each ordered pair inside a class that the sample did not answer yes to: a yes, by the law
    types_yes_by_law: usize,
    /// Of `types_yes` and `types_yes_by_law`, those between two types that are not one term, so that conversion has more to do than
    /// walk two copies. (By antt-text's content hash.)
    types_yes_apart: usize,
    /// a question on a body at another type, or on two types, where the task runs past a limit
    sampled_lost: usize,
    sealed: usize,
    /// `λ[ψ]. f ≡ λ[ψ]. u : [ψ] → A`, of each sealed constant `f : A [ψ ↦ u]`: a yes
    opens_yes: usize,
    /// `f ≡ u : A` with no symbol assumed: a "no"; a yes where any two elements of `A` are equal; refused where `u` has the type
    /// `A` only under `ψ`
    shut_no: usize,
    shut_by_eta: usize,
    shut_refused: usize,
    /// the question under the face or the one with nothing assumed, where the task runs past a limit
    sealed_lost: usize,
}

type Pairs = [(usize, usize)];

/// Positions in a list of types, in classes: two positions share a class if a chain of yes answers joins them.
struct Joined {
    /// each position's class, named by one of its members
    class: Vec<usize>,
    /// how many of the answers joined two positions that those before had joined already
    implied: usize,
}

/// `equal`: the pairs that got a yes, as positions in a list of `n`.
fn joined(n: usize, equal: &Pairs) -> Joined {
    fn root(class: &mut [usize], mut x: usize) -> usize {
        while class[x] != x {
            class[x] = class[class[x]];
            x = class[x];
        }
        x
    }
    let mut class: Vec<usize> = (0..n).collect();
    let mut implied = 0;
    for &(a, b) in equal {
        let (a, b) = (root(&mut class, a), root(&mut class, b));
        implied += usize::from(a == b);
        class[a] = b;
    }
    let class = (0..n).map(|x| root(&mut class, x)).collect();
    Joined { class, implied }
}

impl Joined {
    /// Judgmental equality is an equivalence relation. So no "no" lies between two types that a chain of "yes" joins, whichever
    /// way round each link was asked. Returns the first pair of `unequal`, the pairs that got a "no", that lies inside a class. One of the
    /// answers is then wrong: that "no", or a "yes" of the chain. (A conversion that is weaker alike in both orders can keep the law.)
    fn breach(&self, unequal: &Pairs) -> Option<(usize, usize)> {
        let within = |&&(a, b): &&(usize, usize)| self.class[a] == self.class[b];
        unequal.iter().find(within).copied()
    }

    /// The classes of more than one member.
    fn classes(&self) -> Vec<Vec<usize>> {
        let mut members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (x, &c) in self.class.iter().enumerate() {
            members.entry(c).or_default().push(x);
        }
        members.into_values().filter(|m| m.len() > 1).collect()
    }
}

#[test]
fn the_law_sees_a_no_between_two_that_answers_of_yes_join() {
    let three = joined(4, &[(0, 1), (2, 1), (1, 0)]);
    assert_eq!((three.implied, three.classes()), (1, vec![vec![0, 1, 2]]));
    assert_eq!(three.breach(&[(0, 3)]), None);
    assert_eq!(three.breach(&[(3, 0), (2, 0)]), Some((2, 0)));
    assert_eq!(joined(2, &[(0, 1)]).breach(&[(1, 0)]), Some((1, 0)));
}

/// What is known of a sealed constant `f : A [ψ ↦ u]`: a reference to it has the type `A`; under `ψ` it is `u`; nothing else unfolds it.
/// So with no symbol assumed `f ≡ u : A` is a "no", with three exceptions. It is a yes if any two elements of `A` are equal, which is
/// asked of two variables: `λ x y. x ≡ λ x y. y : A → A → A`. It is a yes if `ψ` holds with nothing assumed, or if `A` looks at its
/// elements only under `ψ`, as `[ψ] → B` does: no library here has either, so the assertion below does not allow them. Any other yes
/// means that the seal leaks.
fn sealed_counted(g: &Globals, counts: &mut Counts) {
    let ts = g.terms();
    for s in sealed(g) {
        let levels: Vec<&str> = s.levels.iter().map(String::as_str).collect();
        let f = reference(ts, s.id, levels.len());
        let under = |t| ts.add(Tm::LamP(s.face, t));
        let opens = Statement::Equal {
            ty: ts.add(Tm::Pi(ts.name("ψ"), ts.add(Tm::PrfType(s.face)), s.ty)),
            a: under(f),
            b: under(s.behind),
        };
        let shut = Statement::Equal {
            ty: s.ty,
            a: f,
            b: s.behind,
        };
        let (x, y) = (ts.name("x"), ts.name("y"));
        let of_two = |k| ts.add(Tm::Lam(x, ts.add(Tm::Lam(y, ts.add(Tm::Var(Ix(k)))))));
        let any_two = Statement::Equal {
            ty: ts.add(Tm::Pi(x, s.ty, ts.add(Tm::Pi(y, s.ty, s.ty)))),
            a: of_two(1),
            b: of_two(0),
        };
        let _region = ts.scratch();
        counts.sealed += 1;
        assert_eq!(
            in_words(g.judge(&levels, Statement::Holds { ty: s.ty, tm: f })),
            "yes",
            "{}: a reference to it should have the type `A` of its declared `A [ψ ↦ u]`",
            s.name
        );
        let ask = |what: &str, question: Statement| {
            let answer = in_words(g.judge(&levels, question));
            if answer == "ResourceLimit" {
                println!("{}: {what}: past a limit", s.name);
            }
            answer
        };
        *(match ask("under its face, it and what it seals", opens).as_str() {
            "yes" => &mut counts.opens_yes,
            "ResourceLimit" => &mut counts.sealed_lost,
            other => panic!(
                "{}: under its face it should equal what it seals, and the answer is {other}",
                s.name
            ),
        }) += 1;
        let shut = ask("with nothing assumed, it and what it seals", shut);
        *(match shut.as_str() {
            "CofibrationNotEntailed" => &mut counts.shut_refused,
            "ResourceLimit" => &mut counts.sealed_lost,
            _ => {
                let any_two = ask("any two of its type", any_two);
                assert!(
                    shut == any_two && (shut == "yes" || shut == "no"),
                    "{}: with nothing assumed, it against what it seals gives {shut}, and two variables of its type give {any_two}; the two should agree",
                    s.name
                );
                if shut == "no" {
                    &mut counts.shut_no
                } else {
                    &mut counts.shut_by_eta
                }
            }
        }) += 1;
    }
}

fn counted(src: &Path, by_name: &[(&str, &str)], stack: StackBudget) -> Counts {
    let (g, mut second) = (session_of(src, stack), session_of(src, stack));
    let (all, twins) = (defined(&g), defined(&second));
    let names = |ds: &[Defined]| ds.iter().map(|d| d.name.clone()).collect::<Vec<_>>();
    assert_eq!(names(&all), names(&twins), "the two sessions differ");
    let ts = g.terms();
    let mut counts = Counts {
        definitions: all.len(),
        ..Counts::default()
    };
    // the answers to `type ≡ another definition's type`, by the two definitions' places in `all`
    let (mut equal, mut unequal) = (Vec::new(), Vec::new());
    for (i, (d, twin)) in all.iter().zip(&twins).enumerate() {
        let levels: Vec<&str> = d.levels.iter().map(String::as_str).collect();
        let ask = |s: Statement| in_words(g.judge(&levels, s));
        let (ty, body) = (d.ty, d.body);
        let constant = reference(ts, d.id, levels.len());
        // (so that the questions leave nothing in the arena)
        let _region = ts.scratch();
        assert_eq!(
            ask(Statement::Holds { ty, tm: body }),
            "yes",
            "{}: its body at its type",
            d.name
        );
        let unfolds = Statement::Equal {
            ty,
            a: constant,
            b: body,
        };
        counts.own_body += 1;
        match g.judge(&levels, unfolds) {
            Ok(Some(_)) => counts.unfolds_yes += 1,
            Err(e) if e.kind == ErrorKind::ResourceLimit => {
                println!("{}: the constant and its body: {e}", d.name);
                counts.unfolds_lost += 1;
            }
            other => panic!("{}: the constant and its body: {}", d.name, in_words(other)),
        }
        // the two definitions before it, the two after it, and two far from it
        let n = all.len();
        let mut asked: Vec<usize> = Vec::new();
        for k in [
            i + n - 2,
            i + n - 1,
            i + 1,
            i + 2,
            i * 7919 + 13,
            i * 104_729 + 7,
        ]
        .map(|k| k % n)
        {
            // (one of the far two may be a near one, or the other far one. Asked twice, a body that fits there would be admitted
            // twice under one name, and the second session would refuse the name)
            if k == i || asked.contains(&k) {
                continue;
            }
            asked.push(k);
            let here = ask(Statement::Holds {
                ty: all[k].ty,
                tm: body,
            });
            let name = format!("{} at the type of {}", d.name, all[k].name);
            let door = second.add_definition(&name, &levels, twins[k].ty, twin.body);
            assert_eq!(here, in_words(door.map(Some)), "{name}");
            let types = ask(Statement::EqualTypes {
                a: ty,
                b: all[k].ty,
            });
            assert!(
                types != "yes" || here == "yes" || here == "ResourceLimit",
                "{name}: the types are equal, and it is refused"
            );
            for (what, answer) in [("the body there", &here), ("the two types", &types)] {
                if answer == "ResourceLimit" {
                    println!("{name}: {what}: past a limit");
                    counts.sampled_lost += 1;
                }
            }
            match here.as_str() {
                "yes" => counts.elsewhere_yes += 1,
                "ResourceLimit" => {}
                _ => counts.elsewhere_refused += 1,
            }
            match types.as_str() {
                "yes" => equal.push((i, k)),
                "no" => unequal.push((i, k)),
                "ResourceLimit" => {}
                _ => counts.types_refused += 1,
            }
        }
    }
    (counts.types_yes, counts.types_no) = (equal.len(), unequal.len());
    let by_yes = joined(all.len(), &equal);
    counts.types_yes_implied = by_yes.implied;
    if let Some((a, b)) = by_yes.breach(&unequal) {
        panic!(
            "the kernel says no of the types of {} and {}, though answers of yes join them: one of those answers is wrong",
            all[a].name, all[b].name
        );
    }
    // Each ordered pair inside a class that the sample did not answer yes to is asked directly, so that the ends of a chain are compared and
    // not only its links.
    let sampled: BTreeSet<(usize, usize)> = equal.iter().copied().collect();
    for class in by_yes.classes() {
        for &a in &class {
            for &b in &class {
                if a == b || sampled.contains(&(a, b)) {
                    continue;
                }
                let levels: Vec<&str> = all[a].levels.iter().map(String::as_str).collect();
                let _region = ts.scratch();
                let types = Statement::EqualTypes {
                    a: all[a].ty,
                    b: all[b].ty,
                };
                let (a_name, b_name) = (&all[a].name, &all[b].name);
                match in_words(g.judge(&levels, types)).as_str() {
                    "yes" => equal.push((a, b)),
                    "ResourceLimit" => {
                        println!("the types of {a_name} and {b_name}: past a limit");
                        counts.sampled_lost += 1;
                    }
                    // (the second type names a level parameter that the first definition has not)
                    "LevelScope" => counts.types_refused += 1,
                    other => panic!(
                        "asked whether the types of {a_name} and {b_name} are equal, the kernel answers {other}, though answers of yes join them: one of those answers is wrong"
                    ),
                }
            }
        }
    }
    counts.types_yes_by_law = equal.len() - counts.types_yes;
    // The pairs that are asked by name, whatever the sample holds.
    for (a, b) in by_name {
        let at = |name: &str| {
            (all.iter().position(|d| d.name == name))
                .unwrap_or_else(|| panic!("no definition {name}"))
        };
        let (a, b) = (at(a), at(b));
        if equal.contains(&(a, b)) {
            continue;
        }
        let levels: Vec<&str> = all[a].levels.iter().map(String::as_str).collect();
        let _region = ts.scratch();
        let types = Statement::EqualTypes {
            a: all[a].ty,
            b: all[b].ty,
        };
        assert_eq!(
            in_words(g.judge(&levels, types)),
            "yes",
            "the types of {} and {}",
            all[a].name,
            all[b].name
        );
        equal.push((a, b));
    }
    let text = |x: usize| antt_text::digest::hash_term(ts, &g, all[x].ty);
    let apart: Vec<(usize, usize)> = (equal.iter().copied())
        .filter(|&(a, b)| text(a) != text(b))
        .collect();
    // (told, so that a count which moves can be laid to its pairs)
    for &(a, b) in &apart {
        println!(
            "equal types that are two terms: those of {} and {}",
            all[a].name, all[b].name
        );
    }
    counts.types_yes_apart = apart.len();
    sealed_counted(&g, &mut counts);
    counts
}

fn library(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

/// What a library's counts are held to: five floors and a ceiling.
struct Expected {
    definitions: usize,
    elsewhere_yes: usize,
    types_yes: usize,
    /// A floor for a weaker conversion: `types_yes` is mostly pairs of one term, which a conversion that only walks two copies equates. It
    /// fires on a large loss, not on one wrong pair.
    types_yes_apart: usize,
    /// Pairs of definitions whose types are equal and are two terms, asked by name and counted with the others. The far pairs of the sample go by how many
    /// definitions there are, so one definition more or fewer moves which such pairs it meets.
    equal_types: &'static [(&'static str, &'static str)],
    sealed: usize,
    /// The most answers that may run past a limit. It is set to the number seen: the limit met is the count of steps, which depends on the
    /// kernel and the library and not on the machine. One more means that a comparison has become expensive, or that a new one is:
    /// look at it before raising this.
    lost: usize,
}

/// The counts are over a floor, so that the test cannot pass on nothing. The assertions in [`counted`] catch the kernel contradicting itself or
/// the law. Any other "no" that should be a "yes", given alike by `judge` and `add_definition`, passes them and shows only as a low count
/// here. So before moving a floor, find out why its count fell: the sample moved, the library's types did, or conversion finds less.
fn run(path: &'static str, expected: Expected) {
    let by_name = expected.equal_types;
    let counts = antt_terms::with_large_stack(move |stack| counted(&library(path), by_name, stack));
    println!("{path}: {counts:?}");
    assert_eq!(counts.own_body, counts.definitions);
    // Near pairs are asked both ways, so the floor on `types_yes_implied`, a third of the floor on `types_yes`, is met by symmetry alone. A
    // sealed constant with an `unfolding` line seals a term that is typed only under its face, and cannot answer "no": so the floor on
    // `shut_no` is a quarter of the floor on `sealed`.
    assert!(
        counts.definitions >= expected.definitions
            && counts.elsewhere_yes >= expected.elsewhere_yes
            && counts.types_yes >= expected.types_yes
            && counts.types_yes_implied >= expected.types_yes / 3
            && counts.types_yes_apart >= expected.types_yes_apart
            && counts.elsewhere_refused >= expected.definitions
            && counts.types_no >= expected.definitions
            && counts.types_refused >= 1
            && counts.sealed >= expected.sealed
            && counts.shut_no >= expected.sealed / 4,
        "{path}: fewer than expected: {counts:?}"
    );
    assert!(
        counts.unfolds_lost + counts.sampled_lost + counts.sealed_lost <= expected.lost,
        "{path}: more than {} answers were lost to a limit: {counts:?}",
        expected.lost
    );
}

/// (The floors lie about a quarter under the counts. Which pairs are sampled goes by the order of the definitions, so the pairs
/// of `Prim.Derive.sym` with the two of `std.Path` are asked by name.)
#[test]
fn on_the_standard_library() {
    run(
        "lib/src",
        Expected {
            definitions: 2000,
            elsewhere_yes: 110,
            types_yes: 90,
            types_yes_apart: 10,
            equal_types: &[
                ("Prim.Derive.sym", "std.Path.sym"),
                ("Prim.Derive.sym", "std.Path.sym'.@unfolding"),
            ],
            sealed: 1200,
            lost: 0,
        },
    );
}

/// (The definition that holds the body of an abstract `x : S` has the
/// type `[ψ'] → S`, ψ' being the guards of what x's `unfolding` line opens (docs/elaborator/s4-bidirectional-rules.md §4.14), so two such
/// definitions share a type only if their ψ' agree.
/// A floor of 200 lies about a quarter under the counts of 275 and 255 yes answers; a re-ordering of the definitions
/// moved the counts by 6 to 7%. The two lost answers are `Hopf.sect-sq`'s.)
#[test]
#[ignore = "slow: run it by name when Globals::judge or what it calls changes"]
fn on_the_cubical_port() {
    run(
        "port/cubical/src",
        Expected {
            definitions: 3000,
            elsewhere_yes: 200,
            types_yes: 200,
            types_yes_apart: 20,
            equal_types: &[],
            sealed: 2000,
            lost: 2,
        },
    );
}
