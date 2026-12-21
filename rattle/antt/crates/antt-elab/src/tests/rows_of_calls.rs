// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is told of the calls of a `first_of`: which gave the term (s7 §7.1), and which gave up.

use crate::session::{DeclReport, check_file};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data B : Type 0 where
  t : B
  f : B

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))))))

abbrev spin : ℕ → ℕ
spin zero = suc zero
spin (suc n) = spin n

data Q : ℕ → Type 0 where
  q : (n : ℕ) → Q (suc n)

q-suc : (n : ℕ) → Q (suc n)
q-suc n = q n

abbrev mixed : B → ℕ
mixed t = spin many
mixed f = suc zero

";

const FAILS: &str = "search only q-suc steps 200000";

fn of_it<T: Send + 'static>(decls: &str, look: fn(&DeclReport) -> T) -> T {
    let src = format!("{HEAD}{decls}");
    super::with_large_stack(move |stack| {
        let c = check_file(&src, stack);
        look((c.decls.iter().find(|d| d.name == "it")).expect("declared"))
    })
}

#[test]
fn the_report_says_which_calls_gave_the_term() {
    let gave = |d: &DeclReport| {
        let calls = d.spent.iter().flat_map(|it| &it.tactic_calls);
        Vec::from_iter(calls.map(|it| (it.tactic.clone(), it.gave_the_term)))
    };
    let row = format!("first_of ({FAILS}, assumption)");
    let once = format!("it : Q (spin many) → Q (spin many)\nit h = {row}\n");
    let both = |first| [("search".into(), first), ("assumption".into(), true)];
    assert_eq!(of_it(&once, gave), both(false));
    // (the row serves two cases, and its first call one of them)
    let twice = format!(
        "it : (a b : B) → Q (mixed b) → Q (mixed b)\nit t t k = k\nit f f k = k\nit a b k = {row}\n"
    );
    assert_eq!(of_it(&twice, gave), both(true));
}

#[test]
fn a_refusal_tells_of_the_other_calls_that_gave_up() {
    let lines = |row: &str| {
        of_it(&format!("it : Q (spin many)\nit = {row}\n"), |d| {
            let said = crate::message::antt_syntax::message(&d.errors[0].message);
            let all = said
                .lines()
                .filter_map(|it| it.strip_prefix("also tried: "));
            Vec::from_iter(all.map(str::to_string))
        })
    };
    let line = |call| format!("`{call}` stopped at a limit of its own; call it alone to see which");
    let in_a_list = "assumption only (let p : Q zero = assumption in p)";
    // (after the call that is told, before it, in a row inside, before a call in a list, and with a blank in a list)
    for row in [
        format!("first_of (assumption, {FAILS})"),
        format!("first_of ({FAILS}, rw q-suc)"),
        format!("first_of (assumption, first_of ({FAILS}, hlevel))"),
        format!("first_of ({FAILS}, {in_a_list})"),
        format!("first_of (assumption only (q-suc _), {FAILS}, hlevel)"),
        "first_of (assumption, search only (q-suc _) steps 200000, hlevel)".into(),
    ] {
        assert_eq!(lines(&row), [line("search")], "{row}");
    }
    // (not of the call that is told, nor of one that looked to the end; and what reads alike is told once)
    assert!(lines(&format!("first_of ({FAILS}, assumption)")).is_empty());
    let row = format!("first_of (assumption, {FAILS}, cc steps 10, {FAILS})");
    assert_eq!(lines(&row), [line("search"), line("cc")]);
    let row = format!("it : Q (spin many)\nit = first_of (assumption, {FAILS})\n");
    let data = of_it(&row, |d| {
        let mut data = serde_json::json!({});
        crate::report::matter_json(&mut data, &d.errors[0].message, &|_| ().into());
        data.to_string()
    });
    assert!(data.contains(r#""form":"another-call-gave-up""#), "{data}");
}

/// A host gives its texts any places, so what is written after a refused call goes by the tree.
#[test]
fn a_form_before_a_refused_call_is_read_wherever_the_host_has_put_them() {
    use crate::build::{Argument, Lhs};
    use crate::names::{NameTable, branded};
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    use crate::session::{CheckOptions, MemoryModules, Status};
    use crate::span::Span;
    const M: &str = "pub data N : Type 0 where\n  z : N\n\npub data B : Type 0 where\n  t : B\n\npub data L (A : Type 0) : Type 0 where\n  nil : L A\n\nunfoldable pub one : N\none = z\n\npub two : N → N → N\ntwo a b = a\n";
    const HOST: [&str; 9] = [
        "M.{N, z, t, L, nil, one, two}",
        "search only t",
        "unfold one in (let q : L _ = nil in z)",
        "search only t",
        "search only z",
        "two",
        "N",
        "early",
        "late",
    ];
    super::with_large_stack(|stack| {
        let host = HOST.join("\n");
        let at = |k: usize| {
            let start = HOST[..k].iter().map(|it| it.len() + 1).sum::<usize>();
            Span::new(start, start + HOST[k].len())
        };
        let mut resolve = MemoryModules([("M".to_string(), M.to_string())].into_iter().collect());
        let lines = [ImportLine::new("M", Span::default())];
        branded(|brand| {
            let options = CheckOptions::on(stack);
            let mut entry = Entry::open("Host", &lines, &mut resolve, options).expect("opens");
            let mut names = NameTable::new(&host, brand);
            let uses = crate::plugin::use_tree_at(&host, at(0), stack).expect("a use line");
            let scope = GuestScope {
                uses,
                ..GuestScope::default()
            };
            let [first_of, search] =
                ["first_of", "search"].map(|it| entry.prelude().named(it)[0].global);
            for (refused, name) in [(1, 7), (3, 8)] {
                let mut g = entry.builder().group(&[], &[]);
                g.set_abstract();
                let [two, form, call, next, ty] = [5, 2, refused, 4, 6]
                    .map(|k| (entry.term(&mut names, &mut g, at(k), &scope)).expect("a term"));
                let entry_of_the_list = g.app(two, Argument::Explicit(form), at(name));
                let entry_of_the_list =
                    g.app(entry_of_the_list, Argument::Explicit(call), at(name));
                let first = g.tactic(search, 0, at(name), vec![entry_of_the_list], at(name));
                let calls = g.tuple(vec![first, next], at(name));
                let row = g.tactic(first_of, 0, at(name), vec![calls], at(name));
                g.clause(Lhs::Alias, row, Vec::new(), at(name));
                let it = names
                    .name(&super::nm(HOST[name]), at(name))
                    .expect("a name");
                let out = entry.submit(&names, &g.function(it, ty).expect("built"));
                assert_eq!(out.reports[0].status, Status::Rejected, "{}", HOST[name]);
                let said = out.reports[0].errors[0].words();
                assert!(said.contains("`unfold … in`"), "{said}");
            }
            entry.finish(&names);
        });
    });
}
