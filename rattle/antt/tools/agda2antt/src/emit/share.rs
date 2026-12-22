// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sharing: where the same application stands several times in a clause's right-hand side, it is
//! printed once, bound by antt's 'let', and each copy becomes the bound name with whatever
//! followed the call there (a projection, further arguments).
//!
//! The bound text is the repeated text, letter for letter, and antt's 'let' unfolds to its value,
//! so the clause keeps its meaning as long as the copies are one term. That needs two things,
//! both checked in 'share': no binder (λ, Π, Σ) between the 'let' and a copy binds a name the
//! text mentions; and the text holds no placeholder '_' (antt solves each from its own place)
//! and no hole '?' (each stands for a term of its own), so two spelled alike may be two terms.
//!
//! Names are looked for in the PRINTED TEXT, word by word ('words'), not in the expression tree:
//! the tree keeps names where a walk does not look (a pattern-matching λ's binder is its
//! pattern's text, '(a , p)'; a record pattern's variable is spelled '(r).fst'; an 'elim' is
//! text packed into a name), and one missed name lifts a call above its binder or makes a copy
//! read another variable. The text is what antt reads.

use crate::antt::{self, EArg, Ex, LamB};
use std::collections::{HashMap, HashSet};

/// "Is this name a word of the right-hand side's text?": what 'share' hands to its 'fresh'.
pub type Taken<'a> = &'a dyn Fn(&str) -> bool;

/// the shortest text worth a name
const MIN_TEXT: usize = 60;
/// the most bindings made for one right-hand side
const MOST: usize = 8;

/// The part of an application that can be bound: the head with its arguments up to the first
/// projection (the call whose result is then taken apart), or all of it. None where 'bindable'
/// refuses the head, or where no argument is explicit (the hidden arguments antt fills in can
/// differ from place to place).
fn call_of(e: &Ex, bindable: &dyn Fn(&str) -> bool) -> Option<Ex> {
    let Ex::App(h, args) = e else { return None };
    let Ex::Name(head) = &**h else { return None };
    if !bindable(head) {
        return None;
    }
    let k = args
        .iter()
        .position(|a| matches!(a, EArg::Proj(_)))
        .unwrap_or(args.len());
    if !args[..k].iter().any(|a| matches!(a, EArg::Ex(_))) {
        return None;
    }
    Some(Ex::App(h.clone(), args[..k].to_vec()))
}

/// The words of a printed text: its name runs, cut as antt's lexer cuts them (antt::name_runs),
/// so a variable's use and its binder's name are the same word ('r' in 'λ r.', '(r).fst', 'M.r').
/// A field's, a module's and a label's name are words too, which errs on the safe side (a call
/// stays where it is, a name gets one prime more).
fn words(text: &str) -> HashSet<&str> {
    antt::name_runs(text).collect()
}

/// Does the text say all there is to the term? Not where a placeholder '_' or a hole '?' stands
/// in it: each of those is a term of its own that the text does not show.
fn spelled_out(words: &HashSet<&str>) -> bool {
    !words.contains("_") && !words.contains("?")
}

/// The names that a binder's text binds, as the walk's path holds them (antt::binder_names: a
/// binder may be a pattern, '(a , p)', and then binds every name in it).
fn bound_by(binder: &str) -> impl Iterator<Item = String> + '_ {
    antt::binder_names(binder).map(str::to_string)
}

/// Visit every sub-expression that this pass looks into, with the names bound on the way to it.
/// (The cubical forms, packed names and holes are not looked into: what stands in them is left
/// as it is, by the count and by the replacement alike.)
fn walk(e: &Ex, path: &mut Vec<String>, f: &mut dyn FnMut(&Ex, &[String])) {
    f(e, path);
    match e {
        Ex::App(h, args) => {
            walk(h, path, f);
            for a in args {
                if let EArg::Ex(x) | EArg::Imp(_, x) = a {
                    walk(x, path, f);
                }
            }
        }
        Ex::Lam(bs, b) => {
            let n = path.len();
            path.extend(bs.iter().flat_map(|LamB::Plain(x)| bound_by(x)));
            walk(b, path, f);
            path.truncate(n);
        }
        Ex::Pi(bs, b) => {
            let n = path.len();
            for p in bs {
                walk(&p.ty, path, f);
                path.extend(p.names.iter().flat_map(|x| bound_by(x)));
            }
            walk(b, path, f);
            path.truncate(n);
        }
        Ex::Sg(bs, b) => {
            let n = path.len();
            for (x, t) in bs {
                walk(t, path, f);
                path.extend(bound_by(x));
            }
            walk(b, path, f);
            path.truncate(n);
        }
        Ex::Tuple(xs) => xs.iter().for_each(|x| walk(x, path, f)),
        Ex::Record(fs) => fs.iter().for_each(|(_, x)| walk(x, path, f)),
        _ => {}
    }
}

/// 'e' with every application whose bindable part prints as 'text' made an application of
/// 'name' to what followed that part.
fn replace(e: &Ex, text: &str, name: &str, bindable: &dyn Fn(&str) -> bool) -> Ex {
    let go = |x: &Ex| replace(x, text, name, bindable);
    match e {
        Ex::App(h, args) => {
            if let Some(c) = call_of(e, bindable)
                && antt::show(&c) == text
            {
                let Ex::App(_, taken) = &c else {
                    unreachable!()
                };
                let rest: Vec<EArg> = args[taken.len()..]
                    .iter()
                    .map(|a| match a {
                        EArg::Ex(x) => EArg::Ex(go(x)),
                        EArg::Imp(n, x) => EArg::Imp(n.clone(), go(x)),
                        other => other.clone(),
                    })
                    .collect();
                return if rest.is_empty() {
                    Ex::name(name)
                } else {
                    Ex::App(Box::new(Ex::name(name)), rest)
                };
            }
            Ex::App(
                Box::new(go(h)),
                args.iter()
                    .map(|a| match a {
                        EArg::Ex(x) => EArg::Ex(go(x)),
                        EArg::Imp(n, x) => EArg::Imp(n.clone(), go(x)),
                        other => other.clone(),
                    })
                    .collect(),
            )
        }
        Ex::Lam(bs, b) => Ex::Lam(bs.clone(), Box::new(go(b))),
        Ex::Pi(bs, b) => Ex::Pi(
            bs.iter()
                .map(|p| antt::PiB {
                    names: p.names.clone(),
                    ty: go(&p.ty),
                    implicit: p.implicit,
                })
                .collect(),
            Box::new(go(b)),
        ),
        Ex::Sg(bs, b) => Ex::Sg(
            bs.iter().map(|(x, t)| (x.clone(), go(t))).collect(),
            Box::new(go(b)),
        ),
        Ex::Tuple(xs) => Ex::Tuple(xs.iter().map(go).collect()),
        Ex::Record(fs) => Ex::Record(fs.iter().map(|(n, x)| (n.clone(), go(x))).collect()),
        other => other.clone(),
    }
}

/// The bindings to write before a clause's right-hand side, outermost first, and the right-hand
/// side over their names. 'fresh' is handed the test "is this name a word of the right-hand
/// side's text?" and must give a name of which it says no; 'bindable' says of a head's printed
/// name whether its application may be bound.
pub fn share(
    body: &Ex,
    fresh: &mut dyn FnMut(Taken<'_>) -> String,
    bindable: &dyn Fn(&str) -> bool,
) -> (Vec<(String, Ex)>, Ex) {
    let mut lets: Vec<(String, Ex)> = Vec::new();
    let mut body = body.clone();
    while lets.len() < MOST {
        // text -> (copies, none under a binder of a name it mentions, the call)
        let mut found: HashMap<String, (usize, bool, Ex)> = HashMap::new();
        let mut path: Vec<String> = Vec::new();
        walk(&body, &mut path, &mut |e, path| {
            let Some(c) = call_of(e, bindable) else {
                return;
            };
            let text = antt::show(&c);
            if text.chars().count() < MIN_TEXT {
                return;
            }
            let said = words(&text);
            if !spelled_out(&said) {
                return;
            }
            let free = !path.iter().any(|b| said.contains(b.as_str()));
            let entry = found.entry(text).or_insert((0, true, c));
            entry.0 += 1;
            entry.1 &= free;
        });
        // the one that saves most text (the text itself breaks a tie, so the choice is the same
        // in every run)
        let best = found
            .into_iter()
            .filter(|(_, (n, free, _))| *n >= 2 && *free)
            .max_by_key(|(t, (n, _, _))| (t.chars().count() * (n - 1), t.clone()));
        let Some((text, (_, _, value))) = best else {
            break;
        };
        let whole = antt::show(&body);
        let taken = words(&whole);
        let name = fresh(&|n| taken.contains(n));
        body = replace(&body, &text, &name, bindable);
        lets.push((name, value));
    }
    (lets, body)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn app(h: &str, args: Vec<EArg>) -> Ex {
        Ex::App(Box::new(Ex::name(h)), args)
    }
    fn arg(e: Ex) -> EArg {
        EArg::Ex(e)
    }
    /// 'spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x))', over y
    fn call(y: &str) -> Vec<EArg> {
        let s3 = |v: &str| {
            app(
                "suc",
                vec![arg(app(
                    "suc",
                    vec![arg(app("suc", vec![arg(Ex::name(v))]))],
                ))],
            )
        };
        let plus = |a: &str, b: &str| {
            app(
                "plus",
                vec![arg(Ex::name(a)), arg(app("suc", vec![arg(Ex::name(b))]))],
            )
        };
        vec![
            arg(s3("x")),
            arg(s3(y)),
            arg(plus("x", y)),
            arg(plus(y, "x")),
        ]
    }
    fn proj(mut args: Vec<EArg>, f: &str) -> Ex {
        args.push(EArg::Proj(f.into()));
        app("spread", args)
    }
    fn run(body: &Ex) -> (Vec<(String, Ex)>, Ex) {
        share(body, &mut |_| "r".into(), &|h| h != "◌∷◌")
    }

    /// 'h xxx…x': an application that prints at the head's length, a blank and 'n' characters
    fn wide(h: &str, n: usize) -> Ex {
        app(h, vec![arg(Ex::name("x".repeat(n)))])
    }

    #[test]
    fn a_call_is_bound_from_sixty_characters_of_text_on() {
        for (n, lets) in [(57, 0), (58, 1)] {
            // 'f ' and n characters: 59 and 60
            let body = app("k", vec![arg(wide("f", n)), arg(wide("f", n))]);
            assert_eq!(run(&body).0.len(), lets, "{} characters", n + 2);
        }
    }

    #[test]
    fn of_two_calls_that_save_the_same_the_one_with_the_greater_text_is_bound_first() {
        // 'fa x…' and 'fb x…', twice each, in either order of appearance: the same saving, so the
        // text decides, and the choice is the same in every run
        for heads in [["fa", "fb"], ["fb", "fa"]] {
            let body = app(
                "k",
                heads
                    .iter()
                    .flat_map(|h| [arg(wide(h, 60)), arg(wide(h, 60))])
                    .collect(),
            );
            let mut n = 0;
            let (lets, _) = share(
                &body,
                &mut |_| {
                    n += 1;
                    format!("r{n}")
                },
                &|_| true,
            );
            let texts: Vec<String> = lets.iter().map(|(_, v)| antt::show(v)).collect();
            assert_eq!(
                texts,
                [
                    format!("fb {}", "x".repeat(60)),
                    format!("fa {}", "x".repeat(60))
                ]
            );
        }
    }

    #[test]
    fn a_call_that_stands_twice_under_projections_is_bound_once_and_not_under_its_binder() {
        // plus (spread … .fst) (spread … .snd): one 'let', the body projects from its name
        let body = app(
            "plus",
            vec![arg(proj(call("y"), "fst")), arg(proj(call("y"), "snd"))],
        );
        let (lets, rest) = run(&body);
        assert_eq!(lets.len(), 1);
        assert_eq!(
            antt::show(&lets[0].1),
            "spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x))"
        );
        assert_eq!(antt::show(&rest), "plus (r).fst (r).snd");
        // the same under 'λ y.': the call mentions y, so nothing is bound above the λ
        let under = Ex::Lam(vec![LamB::Plain("y".into())], Box::new(body.clone()));
        let (lets, rest) = run(&under);
        assert!(lets.is_empty());
        assert_eq!(antt::show(&rest), antt::show(&under));
        // one copy is none; and a constructor's application is never bound
        assert!(run(&proj(call("y"), "fst")).0.is_empty());
        let long = |n: &str| {
            app(
                "◌∷◌",
                vec![
                    arg(app("plus", vec![arg(Ex::name(n)), arg(Ex::name(n))])),
                    arg(app(
                        "◌∷◌",
                        vec![
                            arg(app("plus", vec![arg(Ex::name(n)), arg(Ex::name("zero"))])),
                            arg(app("plus", vec![arg(Ex::name("zero")), arg(Ex::name(n))])),
                        ],
                    )),
                ],
            )
        };
        let pair = Ex::Tuple(vec![long("a-long-name"), long("a-long-name")]);
        assert!(antt::show(&long("a-long-name")).chars().count() >= MIN_TEXT);
        assert!(run(&pair).0.is_empty());
    }

    #[test]
    fn a_pattern_binder_binds_every_name_in_it() {
        // a pattern-matching λ's binder is its pattern's text, '(y , p)': one string, two names
        let body = app(
            "plus",
            vec![arg(proj(call("y"), "fst")), arg(proj(call("y"), "snd"))],
        );
        // the call mentions y, which the pattern binds: nothing is bound above the λ
        let under = Ex::Lam(vec![LamB::Plain("(y , p)".into())], Box::new(body.clone()));
        let (lets, rest) = run(&under);
        assert!(lets.is_empty());
        assert_eq!(antt::show(&rest), antt::show(&under));
        // the pattern binds r and the body does not use it: the copies do not mention r and ARE
        // bound above the λ, under a name that is not r (r is a word of the text)
        let unused = app(
            "ap",
            vec![arg(Ex::Lam(
                vec![LamB::Plain("(r , q)".into())],
                Box::new(body.clone()),
            ))],
        );
        assert!(unused.mentions("r") && unused.mentions("q") && !unused.mentions("p"));
        let (lets, rest) = share(
            &unused,
            &mut |taken| {
                ["r", "r'", "r''"]
                    .into_iter()
                    .find(|n| !taken(n))
                    .unwrap()
                    .to_string()
            },
            &|_| true,
        );
        assert_eq!(lets.len(), 1);
        assert_eq!(lets[0].0, "r'");
        assert_eq!(antt::show(&rest), "ap (λ (r , q). plus (r').fst (r').snd)");
    }

    #[test]
    fn a_record_pattern_s_variable_under_a_constructor_mentions_its_binder() {
        // a declared record's pattern is ONE binder 'r' whose variables are spelled '(r).fst', and
        // a constructor's argument that is a bare variable is kept as Dim::Var("(r).fst")
        use crate::antt::Dim;
        let var = |f: &str| Ex::Dim(Dim::Var(format!("(r).{f}")));
        let call = |f: &str| {
            Ex::App(
                Box::new(Ex::name("tri3")),
                vec![
                    arg(app("plus", vec![arg(app("suc", vec![arg(var("fst"))]))])),
                    arg(app(
                        "plus",
                        vec![arg(app(
                            "suc",
                            vec![arg(app("suc", vec![arg(var("snd"))]))],
                        ))],
                    )),
                    arg(app("plus", vec![arg(Ex::name("x")), arg(Ex::name("y"))])),
                    EArg::Proj(f.into()),
                ],
            )
        };
        assert!(call("fst").mentions("r"));
        let body = app(
            "ap",
            vec![arg(Ex::Lam(
                vec![LamB::Plain("r".into())],
                Box::new(app("w", vec![arg(call("fst")), arg(call("snd"))])),
            ))],
        );
        let (lets, rest) = run(&body);
        assert!(lets.is_empty(), "{}", antt::show(&rest));
    }

    #[test]
    fn a_pi_s_and_a_sigma_s_binder_count_as_a_lambda_s_does() {
        let body = app(
            "plus",
            vec![arg(proj(call("y"), "fst")), arg(proj(call("y"), "snd"))],
        );
        // '(y : T) → …' and '(y : T) × …' bind y for what follows: the call, which mentions y,
        // stays; under a binder it does not mention it goes above
        for binder in ["y", "z"] {
            let pi = Ex::Pi(
                vec![antt::PiB {
                    names: vec![binder.into()],
                    ty: Ex::name("T"),
                    implicit: false,
                }],
                Box::new(body.clone()),
            );
            let sg = Ex::Sg(vec![(binder.into(), Ex::name("T"))], Box::new(body.clone()));
            for e in [pi, sg] {
                let (lets, rest) = run(&e);
                if binder == "y" {
                    assert!(lets.is_empty(), "{}", antt::show(&e));
                    assert_eq!(antt::show(&rest), antt::show(&e));
                } else {
                    assert_eq!(lets.len(), 1, "{}", antt::show(&e));
                }
            }
        }
        // and the call in a later binder's TYPE stands under the earlier binder
        let tel = Ex::Pi(
            vec![
                antt::PiB {
                    names: vec!["y".into()],
                    ty: Ex::name("T"),
                    implicit: false,
                },
                antt::PiB {
                    names: vec!["w".into()],
                    ty: proj(call("y"), "fst"),
                    implicit: false,
                },
            ],
            Box::new(proj(call("y"), "snd")),
        );
        assert!(run(&tel).0.is_empty());
    }

    #[test]
    fn a_call_that_holds_a_placeholder_or_a_hole_is_not_bound() {
        // 'spread {A = _} … .fst' beside 'spread {A = _} … .snd': the two placeholders are two
        // terms that print alike, so the calls are left as they are; the same with a hole
        for gap in [Ex::Under, Ex::Hole("why".into())] {
            let with_gap = |f: &str| {
                let mut args = vec![EArg::Imp("A".into(), gap.clone())];
                args.extend(call("y"));
                proj(args, f)
            };
            let body = app("plus", vec![arg(with_gap("fst")), arg(with_gap("snd"))]);
            let (lets, rest) = run(&body);
            assert!(lets.is_empty(), "{}", antt::show(&body));
            assert_eq!(antt::show(&rest), antt::show(&body));
        }
        assert!(spelled_out(&words(
            "f (g x) {A = B} [ i = 0 ] ◌∘◌ ∣◌∣ ◌>>=◌ ◌::◌ ◌|◌"
        )));
        assert!(!spelled_out(&words("f {A = _} x")));
        assert!(!spelled_out(&words("f (g ?) x")));
        assert!(
            words("λ (a' , p). M.g r.fst {A = X}")
                .is_superset(&HashSet::from(["a'", "p", "M", "g", "r", "fst", "A", "X"]))
        );
    }
}
