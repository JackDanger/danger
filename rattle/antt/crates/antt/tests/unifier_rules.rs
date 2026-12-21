// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules of blanks (spec §5, §4.5, §4.11, §4.11a), one small text each, in `tests/unifier_rules/`. The line above a declaration says what antt answers: `admit`, `holes` (goals
//! and nothing else), or `refuse KIND`. A declaration with no such line is admitted. `refuse KIND forced`: the text has one solution, which antt does not find; every other refused
//! text is wrong or has several.

use antt_elab::session::{CheckOptions, Checked, DeclReport, MemoryModules, Status, check_with};

macro_rules! modules {
    ($($test:ident $name:literal)*) => {
        const TEXTS: &[(&str, &str)] = &[$(($name, include_str!(concat!("unifier_rules/", $name, ".antt")))),*];
        $(#[test]
        fn $test() {
            holds_its_marks($name);
        })*
    };
}

modules! {
    base "Base"
    cubes "Cubes"
    determined "Determined"
    faces "Faces"
    fit "Fit"
    holes "Holes"
    horizons "Horizons"
    implicits "Implicits"
    left "Left"
    levels "Levels"
    lookup "Lookup"
    native "Native"
    over_instances "OverInstances"
    pattern "Pattern"
    places "Places"
    premises "Premises"
    records "Records"
    rigid "Rigid"
    scope "Scope"
    sites "Sites"
    sites_applied "SitesApplied"
    sites_block "SitesBlock"
    sites_lib "SitesLib"
    sites_match "SitesMatch"
    skipped "Skipped"
    spelling "Spelling"
    stated "Stated"
    stuck "Stuck"
    waits "Waits"
}

fn checked<R: Send + 'static>(text: String, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat,char,string")
            .expect("they are offered");
        let options = CheckOptions {
            natives,
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let all = TEXTS
            .iter()
            .map(|(name, text)| (format!("unify.{name}"), text.to_string()));
        let c = check_with(
            &text,
            "unify.Main",
            &mut MemoryModules(all.collect()),
            options,
        );
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        f(&c)
    })
}

fn text_of(module: &str) -> &'static str {
    TEXTS.iter().find(|it| it.0 == module).expect("a module").1
}

fn answer(d: &DeclReport) -> String {
    match (d.status, d.errors.first()) {
        (Status::Admitted | Status::Axiom, _) => "admit".into(),
        (_, Some(e)) => format!("refuse {}", e.kind.name()),
        _ if d.status == Status::Unsolved || !d.obligations.is_empty() => "refuse Unsolved".into(),
        (Status::HasHoles, _) => "holes".into(),
        _ => "refuse".into(),
    }
}

/// Each marked declaration's name and mark.
fn marks(text: &str) -> Vec<(&str, &str)> {
    const HEADS: [&str; 8] = [
        "abbrev",
        "instance",
        "data",
        "record",
        "pub",
        "unfoldable",
        "pattern",
        "axiom",
    ];
    let lines = Vec::from_iter(text.lines().map(str::trim));
    let marked = |pair: &[&'_ str]| {
        ["-- admit", "-- refuse", "-- holes"]
            .iter()
            .any(|m| pair[0].starts_with(m))
    };
    (lines.windows(2).filter(|it| marked(it)))
        .map(|pair| {
            let name = pair[1].split(' ').find(|word| !HEADS.contains(word));
            (name.expect("a declaration"), &pair[0][3..])
        })
        .collect()
}

fn holds_its_marks(module: &'static str) {
    let text = text_of(module);
    // (the text is checked as the module `Main`)
    let as_main = text.replace(&format!("mod {module} "), "mod Main ");
    let differ = checked(as_main, move |c| {
        let marks = marks(text);
        let last = |d: &DeclReport| d.name.rsplit('.').next().expect("a name").to_string();
        let mut differ = Vec::new();
        for d in c.decls.iter().filter(|d| !d.name.contains('@')) {
            let mark = marks
                .iter()
                .find(|it| it.0 == last(d))
                .map_or("admit", |it| it.1);
            let got = answer(d);
            if mark.trim_end_matches(" forced") != got
                && !(mark == "refuse" && got.starts_with(mark))
            {
                let words = d
                    .errors
                    .first()
                    .map(|e| e.words().to_string())
                    .unwrap_or_default();
                differ.push(format!("{module} {}: {mark} => {got} {words}", d.name));
            }
        }
        let told = |name: &str| c.decls.iter().any(|d| last(d) == name);
        differ.extend(
            marks
                .iter()
                .filter(|it| !told(it.0))
                .map(|it| format!("{module} {}: no report", it.0)),
        );
        differ
    });
    assert!(differ.is_empty(), "{}", differ.join("\n"));
}

/// What a blank is solved by is written as `SPELLING.txt` has it: tactics, limits and prints turn on the spelling.
#[test]
fn solutions_are_spelled_as_listed() {
    let differ = checked(text_of("Spelling").into(), |c| {
        let printer = antt_text::print::Printer::of(&c.globals, antt_terms::StackBudget::UNLIMITED);
        let mut differ = Vec::new();
        for line in include_str!("unifier_rules/SPELLING.txt").lines() {
            let (name, listed) = line.split_once(" = ").expect("name = term");
            let whole = format!("unify.Main.{name}");
            let held = c
                .globals
                .lookup(&format!("{whole}.@unfolding"))
                .or(c.globals.lookup(&whole));
            let body = held.and_then(|d| c.globals.def(d)?.body.term());
            let got = body.map_or("nothing".into(), |it| printer.term(&[], it));
            let got = (["unify.Main.", "unify.Base.", "Prim.Core.", "Prim."].iter())
                .fold(got, |it, module| it.replace(module, ""));
            if got != listed {
                differ.push(format!("{name} = {got}\n   listed: {listed}"));
            }
        }
        differ
    });
    assert!(differ.is_empty(), "{}", differ.join("\n"));
}

const HEAD: &str =
    "from unify.Base use ℕ, zero, suc, add, idn, K, Pair, pair\n\nrecord W {ℓ} : Type 0 where\n\n";

/// What antt answers of each declaration of `text` whose name begins with `t`, and its body if it is admitted.
fn answers(text: String) -> Vec<(String, String)> {
    checked(format!("{HEAD}{text}"), |c| {
        let printer = antt_text::print::Printer::of(&c.globals, antt_terms::StackBudget::UNLIMITED);
        let body = |d: &DeclReport| {
            Some(
                printer.term(
                    &[],
                    c.globals
                        .def(c.globals.lookup(&c.kernel_name(&d.name))?)?
                        .body
                        .term()?,
                ),
            )
        };
        let (asked, helpers): (Vec<_>, Vec<_>) =
            c.decls.iter().partition(|d| d.name.starts_with('t'));
        helpers
            .iter()
            .for_each(|d| assert_eq!(d.status, Status::Admitted, "{d:?}"));
        (asked
            .iter()
            .map(|d| (answer(d), body(d).unwrap_or_default())))
        .collect()
    })
}

/// Two terms beside a blank are equal just if the kernel says so of the two alone.
#[test]
fn beside_a_blank_two_terms_are_equal_just_if_they_convert() {
    fn terms(depth: u32) -> Vec<String> {
        if depth == 0 {
            return vec!["x".into(), "y".into(), "zero".into()];
        }
        let below = terms(depth - 1);
        let mut all = below.clone();
        all.extend(
            below
                .iter()
                .flat_map(|t| [format!("suc ({t})"), format!("idn ({t})")]),
        );
        all.extend(
            below[..3]
                .iter()
                .flat_map(|a| below.iter().map(move |b| format!("add ({a}) ({b})"))),
        );
        all.sort();
        all.dedup();
        all
    }
    let all = terms(2);
    let pairs = (0..all.len()).flat_map(|i| (i..all.len()).map(move |j| (i, j)));
    let pairs = Vec::from_iter(
        pairs
            .filter(|(i, j)| (i + 3 * j) % 5 == 0)
            .map(|(i, j)| (&all[i], &all[j])),
    );
    let mut text = String::new();
    for (k, (l, r)) in pairs.iter().enumerate() {
        let forms = [
            format!("ℕ ({l}) ({r})"),
            format!("ℕ (K ({l}) m) ({r})"),
            format!("Pair (pair ({l}) m) (pair ({r}) zero)"),
        ];
        for (form, sides) in forms.iter().enumerate() {
            let name = format!("t{k}_{form}");
            let blank = if form == 0 { "zero" } else { "_" };
            text += &format!(
                "abbrev {name} : ℕ → ℕ → ℕ\n{name} x y = let m : ℕ = {blank} in let e : Id {sides} = refl in let k : Id ℕ m zero = refl in zero\n\n"
            );
        }
    }
    let said = answers(text);
    let mut equal = 0;
    for (pair, three) in pairs.iter().zip(said.chunks(3)) {
        assert!(
            three.iter().all(|it| it.0 == three[0].0),
            "{pair:?}: {three:?}"
        );
        equal += usize::from(three[0].0 == "admit");
    }
    assert!(
        equal > 30 && equal + 30 < pairs.len(),
        "{equal} of {}",
        pairs.len()
    );
}

/// A level over four names: a constant, and for each name its offset if it stands there.
#[derive(Clone, PartialEq, Debug)]
struct Level(u32, [Option<u32>; 4]);

impl Level {
    const NAMES: [&str; 4] = ["β", "p", "q", "r"];

    fn of(c: u32, atoms: &[(usize, u32)]) -> Level {
        let atom = |(name, k): &(usize, u32)| {
            Level(0, std::array::from_fn(|at| (at == *name).then_some(*k)))
        };
        (atoms.iter().map(atom)).fold(Level(c, [None; 4]), |all, it| all.join(&it))
    }

    /// In normal form: a constant that an offset covers is 0.
    fn join(&self, other: &Level) -> Level {
        let atoms: [_; 4] = std::array::from_fn(|k| self.1[k].max(other.1[k]));
        let c = self.0.max(other.0);
        Level(
            if atoms.iter().flatten().any(|k| *k >= c) {
                0
            } else {
                c
            },
            atoms,
        )
    }

    fn plus(&self, k: u32) -> Level {
        Level(self.0 + k, self.1.map(|it| it.map(|n| n + k))).join(&Level(0, [None; 4]))
    }

    /// With `p`, `q` and `r` put in.
    fn at(&self, values: &[Level; 3]) -> Level {
        let rest = Level(self.0, [self.1[0], None, None, None]);
        (self.1[1..].iter().zip(values)).fold(rest, |all, (k, it)| {
            k.map_or(all.clone(), |k| all.join(&it.plus(k)))
        })
    }

    fn text(&self) -> String {
        let atom = |(name, k): (&&str, &Option<u32>)| {
            k.map(|k| {
                if k == 0 {
                    name.to_string()
                } else {
                    format!("({name} + {k})")
                }
            })
        };
        let mut all = Vec::from_iter(Self::NAMES.iter().zip(&self.1).filter_map(atom));
        if self.0 > 0 || all.is_empty() {
            all.insert(0, self.0.to_string());
        }
        all.join(" ⊔ ")
    }
}

/// `L ⊔ (?r + k) ≡ b` is refused if no level solves it, solved if one does, and left open if several do: every `L` over two parameters with numbers up to 2, every `b` with numbers up to 3.
#[test]
fn a_level_beside_rigid_summands_is_solved_just_if_one_level_fits() {
    let levels = |most: u32| {
        let offsets = || std::iter::once(None).chain((0..=most).map(Some));
        let mut all = Vec::new();
        for (c, a, b) in
            (0..=most).flat_map(|c| offsets().flat_map(move |a| offsets().map(move |b| (c, a, b))))
        {
            let it = Level(c, [a, b, None, None]).plus(0);
            if !all.contains(&it) {
                all.push(it);
            }
        }
        all
    };
    let (rigid, candidates) = (levels(2), levels(3));
    let mut met = [0; 3];
    for l in &rigid {
        let (mut text, mut wanted) = (String::new(), Vec::new());
        for k in 0..=2 {
            let left = l.join(&Level::of(0, &[(3, k)])).text();
            text += &format!(
                "abbrev at{k} {{β p r}} : W {{{left}}} → W {{r}}\nat{k} w = record {{}}\n\n"
            );
            for b in &candidates {
                let fit = Vec::from_iter(candidates.iter().filter(|s| l.join(&s.plus(k)) == *b));
                let (n, result) = (wanted.len(), fit.first().map_or("0".into(), |it| it.text()));
                text += &format!(
                    "abbrev t{n} {{β p}} : W {{{}}} → ℕ\nt{n} w = let u = at{k} {{β, p, _}} w in zero\n\n",
                    b.text()
                );
                wanted.push((fit.len().min(2), format!("{left} ≡ {}", b.text()), result));
            }
        }
        for ((said, body), (fit, asked, result)) in answers(text).iter().zip(&wanted) {
            assert_eq!(
                said,
                ["refuse TypeMismatch", "admit", "refuse Unsolved"][*fit],
                "{asked}"
            );
            assert!(
                *fit != 1 || written(body, "W {") == [plainly(result)],
                "{asked}: {body}"
            );
            met[*fit] += 1;
        }
    }
    assert!(met.iter().all(|it| *it > 100), "{met:?}");
}

/// A level's text with no brackets, its summands in order, its parameters named as the texts name them.
fn plainly(level: &str) -> String {
    let level = level
        .replace(['(', ')'], "")
        .replace("α0", "β")
        .replace("α1", "p");
    let mut all = Vec::from_iter(level.split('⊔').map(str::trim));
    all.sort();
    all.join(" ⊔ ")
}

/// The level arguments that stand behind the first `head` in `body`.
fn written(body: &str, head: &str) -> Vec<String> {
    let from = body
        .find(head)
        .unwrap_or_else(|| panic!("no {head} in {body}"))
        + head.len();
    let to = from + body[from..].find('}').expect("it closes");
    body[from..to].split(',').map(plainly).collect()
}

/// The order in which level equations come decides nothing: fixed systems, and random ones that have a solution. In every order the answer is the same; a system with a solution is
/// never refused; what is solved is that solution.
#[test]
fn the_order_of_level_equations_decides_nothing() {
    type System = Vec<(Level, Level)>;
    let (e, [b, p, q, r]) = (Level::of, [0, 1, 2, 3]);
    let fixed: [(&str, System); 17] = [
        (
            "1, 1, 1",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(r, 0)])),
                (e(0, &[(p, 0)]), e(1, &[])),
            ],
        ),
        (
            "β + 6, β + 5, β + 4",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 2)])),
                (e(0, &[(q, 1)]), e(0, &[(p, 0)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 5)])),
            ],
        ),
        (
            "6, 5, 4",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 2)])),
                (e(0, &[(q, 1)]), e(0, &[(p, 0)])),
                (e(0, &[(q, 0)]), e(5, &[])),
            ],
        ),
        (
            "0, β + 5, β + 4",
            vec![
                (e(0, &[(q, 1)]), e(0, &[(q, 0), (r, 2)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 5)])),
            ],
        ),
        (
            "β + 1, β + 1, 0",
            vec![
                (e(0, &[(p, 0)]), e(1, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 1)])),
            ],
        ),
        (
            "β, β, 0",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(b, 0), (q, 0)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 0)])),
            ],
        ),
        (
            "1 ⊔ β, 1, β",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 0)])),
                (e(0, &[(q, 0)]), e(1, &[])),
                (e(0, &[(r, 0)]), e(0, &[(b, 0)])),
            ],
        ),
        (
            "β + 1, β + 2, β",
            vec![
                (e(0, &[(p, 2)]), e(0, &[(q, 0), (r, 3)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 2)])),
                (e(0, &[(r, 0)]), e(0, &[(b, 0)])),
            ],
        ),
        (
            "refuse Unsolved",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(r, 0)])),
            ],
        ),
        (
            "refuse Unsolved",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 1)])),
                (e(0, &[(p, 0)]), e(0, &[(r, 1)])),
                (e(0, &[(r, 0)]), e(0, &[(b, 0)])),
            ],
        ),
        (
            "β + 1, β + 1, 0",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(b, 0), (q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(b, 1)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 1)])),
            ],
        ),
        (
            "refuse TypeMismatch",
            vec![
                (e(0, &[(p, 0)]), e(1, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(q, 0)]), e(0, &[(b, 0)])),
            ],
        ),
        (
            "refuse TypeMismatch",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(p, 1), (r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(b, 0)])),
            ],
        ),
        (
            "β, β, 0",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 0)])),
                (e(0, &[(p, 1)]), e(0, &[(q, 1)])),
                (e(0, &[(r, 0)]), e(0, &[])),
                (e(0, &[(q, 0)]), e(0, &[(b, 0)])),
            ],
        ),
        (
            "refuse Unsolved",
            vec![
                (e(0, &[(p, 0)]), e(0, &[(q, 0), (r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(b, 0)])),
            ],
        ),
        (
            "2, 2, 2",
            vec![
                (e(0, &[(p, 0)]), e(1, &[(q, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(r, 0)])),
                (e(0, &[(p, 0)]), e(0, &[(q, 0)])),
                (e(0, &[(r, 0)]), e(2, &[])),
            ],
        ),
        (
            "β + 5, 0, β + 4",
            vec![
                (
                    Level(0, [None, Some(1), None, None]),
                    e(0, &[(p, 0), (r, 2)]),
                ),
                (e(0, &[(p, 0)]), e(0, &[(b, 5)])),
            ],
        ),
    ];
    let mut seed = 0x5eed_1eaf_cafe_f00d_u64;
    let mut next = move |below: u32| {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((seed >> 33) % u64::from(below)) as u32
    };
    let mut systems = Vec::from_iter(
        fixed
            .into_iter()
            .map(|(said, it)| (said.to_string(), it, true)),
    );
    for _ in 0..400 {
        let truth =
            [(); 3].map(|_| [e(next(3), &[]), e(0, &[(b, next(3))])][next(2) as usize].clone());
        let (many, most, mut system) = (3 + next(2) as usize, 2 + next(2), System::new());
        while system.len() < many {
            let [l, r] = [(); 2].map(|_| {
                (0..=next(most)).fold(e(0, &[]), |all, _| match (next(6) as usize, next(3)) {
                    (name @ 0..4, k) => all.join(&e(0, &[(name, k)])),
                    (_, k) => all.join(&e(k + next(3), &[])),
                })
            });
            let open = |it: &Level| it.1[1..] != [None; 3];
            if (open(&l) || open(&r)) && l != r && l.at(&truth) == r.at(&truth) {
                system.push((l, r));
            }
        }
        let named = |k: usize| {
            system
                .iter()
                .any(|(l, r)| l.1[k + 1].or(r.1[k + 1]).is_some())
        };
        let truth = Vec::from_iter((0..3).map(|k| {
            if named(k) {
                truth[k].text()
            } else {
                "0".into()
            }
        }));
        systems.push((truth.join(", "), system, false));
    }
    fn orders(n: usize) -> Vec<Vec<usize>> {
        let with = |it: Vec<usize>| (0..n).map(move |at| [&it[..at], &[n - 1], &it[at..]].concat());
        if n == 0 {
            vec![vec![]]
        } else {
            orders(n - 1).into_iter().flat_map(with).collect()
        }
    }
    let mut solved = 0;
    for lot in systems.chunks(20) {
        let mut text = String::from("record S {p q r β} : Type 0 where\n\n");
        for (n, (_, system, _)) in lot.iter().enumerate() {
            for (k, (l, r)) in system.iter().enumerate() {
                let (l, r) = (l.text(), r.text());
                text += &format!(
                    "abbrev e{n}_{k} {{p q r β}} : S {{p, q, r, β}} → (W {{{l}}} → W {{{r}}}) → ℕ\ne{n}_{k} s f = zero\n\n"
                );
            }
            let blank = |k: usize| {
                if system.iter().any(|(l, r)| l.1[k].or(r.1[k]).is_some()) {
                    "_"
                } else {
                    "0"
                }
            };
            for (k, order) in orders(system.len()).iter().enumerate() {
                let lets = String::from_iter(
                    order
                        .iter()
                        .map(|it| format!("let u = e{n}_{it} s (λ w. w) in ")),
                );
                text += &format!(
                    "abbrev t{n}_{k} {{β}} : ℕ\nt{n}_{k} = let s : S {{{}, {}, {}, β}} = record {{}} in {lets}zero\n\n",
                    blank(p),
                    blank(q),
                    blank(r)
                );
            }
        }
        let mut said = answers(text).into_iter();
        for (wanted, system, pinned) in lot {
            let all = Vec::from_iter(said.by_ref().take(orders(system.len()).len()));
            let shown = Vec::from_iter(
                system
                    .iter()
                    .map(|(l, r)| format!("{} ≡ {}", l.text(), r.text())),
            );
            assert!(all.iter().all(|it| it.0 == all[0].0), "{shown:?}: {all:?}");
            if all[0].0 == "admit" {
                let wanted = Vec::from_iter(wanted.split(',').chain(["β"]).map(plainly));
                all.iter()
                    .for_each(|it| assert_eq!(written(&it.1, ".S {"), wanted, "{shown:?}"));
                solved += 1;
            } else {
                assert_eq!(
                    all[0].0,
                    if *pinned { wanted } else { "refuse Unsolved" },
                    "{shown:?}"
                );
            }
        }
    }
    assert!(solved > 100, "{solved}");
}
