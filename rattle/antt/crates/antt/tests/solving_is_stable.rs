// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Wrapping one side of an equation in what computes away (`mk (const zero y)` for `mk zero`) must
//! not change whether a declaration is admitted: `docs/elaborator/s5-metavariables.md` §5.3.
//! Reordering independent equations may, and a wrap can expose that: "Order and spelling" in
//! short. Linux only: `ulimit` and `timeout` bound each run.
#![cfg(target_os = "linux")]

mod common;

use std::process::Command;

const FAMILIES: usize = 60;

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a

data P : ℕ → Type 0 where
  mk : (k : ℕ) → P k

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev const : {A B : Type 0} → A → B → A
const a b = a

abbrev H : ℕ → Type 0
H zero = ℕ
H (suc n) = Bool

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev toN : (k : ℕ) → H k → ℕ
toN zero x = x
toN (suc k) x = zero
";

/// A small generator of numbers, the same on every machine (xorshift).
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

#[derive(Clone)]
enum Let {
    /// `name : ty = value`
    Plain(String, String, String),
    /// `name : Eq ℕ a c = rfl`, or with `by_mk`, `name : P a = mk c`
    Equation {
        name: String,
        a: String,
        c: String,
        by_mk: bool,
    },
}

impl Let {
    fn written(&self) -> String {
        match self {
            Let::Plain(n, t, v) => format!("  let {n} : {t} = {v} in\n"),
            Let::Equation {
                name,
                a,
                c,
                by_mk: false,
            } => {
                format!("  let {name} : Eq ℕ {a} {c} = rfl in\n")
            }
            Let::Equation {
                name,
                a,
                c,
                by_mk: true,
            } => format!("  let {name} : P {a} = mk {c} in\n"),
        }
    }
}

fn numeral(v: u32) -> String {
    (0..v).fold("zero".to_string(), |n, _| format!("(suc {n})"))
}

/// A term of type ℕ over `env` (what may be named, with its value under the hidden solution), and
/// its value.
fn term(rng: &mut Rng, env: &[(String, u32)], depth: u32) -> (String, u32) {
    match rng.below(100) {
        0..=14 => ("zero".to_string(), 0),
        15..=21 => ("(suc zero)".to_string(), 1),
        c if c <= 71 || depth > 1 => env[rng.below(env.len())].clone(),
        72..=87 => {
            let (t, v) = term(rng, env, depth + 1);
            (format!("(suc {t})"), v + 1)
        }
        _ => {
            let ((t, v), (u, w)) = (term(rng, env, depth + 1), term(rng, env, depth + 1));
            (format!("(plus {t} {u})"), v + w)
        }
    }
}

/// A program that has a solution: values are drawn for its blanks, every equation is true under
/// them, and one gives a blank outright. Its terms `x : H b = zero` wait until `b` is known.
fn problem(rng: &mut Rng) -> Vec<Let> {
    let (mut lets, mut env, mut zeros) = (Vec::new(), Vec::new(), Vec::new());
    for i in 0..1 + rng.below(3) {
        let v = if i == 0 || rng.below(10) < 6 {
            0
        } else {
            1 + rng.below(2) as u32
        };
        lets.push(Let::Plain(
            format!("n{i}"),
            "ℕ".to_string(),
            "_".to_string(),
        ));
        env.push((format!("n{i}"), v));
        if v == 0 {
            zeros.push(format!("n{i}"));
        }
    }
    let blanks = env.clone();
    for j in 0..1 + rng.below(2) {
        // (`H b` is ℕ under the solution, so `zero : H b` is right)
        let b = zeros[rng.below(zeros.len())].clone();
        let (written, v) = if rng.below(10) < 3 {
            blanks[rng.below(blanks.len())].clone()
        } else {
            ("zero".to_string(), 0)
        };
        lets.push(Let::Plain(format!("x{j}"), format!("H {b}"), written));
        if rng.below(10) < 7 {
            lets.push(Let::Plain(
                format!("y{j}"),
                "ℕ".to_string(),
                format!("x{j}"),
            ));
            env.push((format!("y{j}"), v));
        } else {
            env.push((format!("(toN {b} x{j})"), v));
        }
    }
    let mut equations = Vec::new();
    for _ in 0..2 + rng.below(3) {
        let (a, v) = term(rng, &env, 0);
        let c = (0..60)
            .map(|_| term(rng, &env, 0))
            .find(|(c, w)| *w == v && *c != a)
            .map_or_else(|| numeral(v), |(c, _)| c);
        equations.push((a, c));
    }
    let (b, v) = blanks[rng.below(blanks.len())].clone();
    equations.push((b, numeral(v)));
    for (k, (a, c)) in equations.into_iter().enumerate() {
        let by_mk = rng.below(4) == 0;
        lets.push(Let::Equation {
            name: format!("q{k}"),
            a,
            c,
            by_mk,
        });
    }
    lets
}

/// The problem as made, then one member for each equation and each of five wrappers: that
/// equation's second side inside something that computes away (`y` is any ℕ in scope there).
fn family(rng: &mut Rng, lets: &[Let]) -> Vec<Vec<Let>> {
    let mut members = vec![lets.to_vec()];
    for (i, l) in lets.iter().enumerate() {
        let Let::Equation { name, a, c, by_mk } = l else {
            continue;
        };
        let in_scope: Vec<&String> = (lets[..i].iter())
            .filter_map(|m| match m {
                Let::Plain(n, t, _) if t == "ℕ" => Some(n),
                _ => None,
            })
            .collect();
        let y = in_scope[rng.below(in_scope.len())];
        for wrapped in [
            format!("(const {c} {y})"),
            format!("(idf {c})"),
            format!("(plus zero {c})"),
            format!("(const {c} (suc {y}))"),
            format!("(const (const {c} {y}) {y})"),
        ] {
            let mut member = lets.to_vec();
            member[i] = Let::Equation {
                name: name.clone(),
                a: a.clone(),
                c: wrapped,
                by_mk: *by_mk,
            };
            members.push(member);
        }
    }
    members
}

#[test]
fn what_a_definition_computes_away_does_not_change_which_blanks_are_solved() {
    let dir = std::env::temp_dir().join(format!("antt-solving-is-stable-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    let mut rng = Rng(0x2026_1002);
    let (mut vary, mut admitted, mut refused) = (Vec::new(), 0, 0);
    for k in 0..FAMILIES {
        let lets = problem(&mut rng);
        let members = family(&mut rng, &lets);
        let mut text = PRELUDE.to_string();
        for (v, member) in members.iter().enumerate() {
            let body: String = member.iter().map(Let::written).collect();
            text += &format!("\nf{v} : ℕ\nf{v} =\n{body}  zero\n");
        }
        let file = dir.join(format!("family-{k}.antt"));
        common::write(&file, &text).expect("written");
        let out = Command::new("sh")
            .args([
                "-c",
                "ulimit -v 8000000 && exec timeout 60 \"$0\" report --no-cache \"$1\"",
            ])
            .arg(common::antt_program())
            .arg(&file)
            .output()
            .expect("antt runs");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|_| {
            panic!(
                "family {k}: antt printed no JSON report ({}; exit status 124 means it ran past the 60 s limit)\n{}\n{text}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            )
        });
        let is_admitted: Vec<bool> = (0..members.len())
            .map(|v| {
                let d = (doc["declarations"].as_array().expect("declarations").iter())
                    .find(|d| d["name"] == format!("f{v}"))
                    .unwrap_or_else(|| panic!("family {k}: the report has no declaration f{v}"));
                d["status"] == "admitted"
            })
            .collect();
        match (
            is_admitted.iter().all(|a| *a),
            is_admitted.iter().any(|a| *a),
        ) {
            (true, _) => admitted += 1,
            (_, false) => refused += 1,
            _ => {
                let v = is_admitted
                    .iter()
                    .position(|a| *a != is_admitted[0])
                    .expect("one differs");
                let show = |m: &[Let]| m.iter().map(Let::written).collect::<String>();
                vary.push(format!(
                    "family {k}: as made, admitted: {}\n{}member {v}, admitted: {}\n{}",
                    is_admitted[0],
                    show(&members[0]),
                    is_admitted[v],
                    show(&members[v])
                ));
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!(
        "{FAMILIES} families: all admitted {admitted}; none {refused}; VARY {}",
        vary.len()
    );
    assert!(
        vary.is_empty(),
        "In {} of {FAMILIES} families, wrapping one side of one equation in something that computes \
         away (const e y, idf e, plus zero e) changes whether the declaration is admitted. If many \
         vary: does a check in Unifier::solve read the candidate only with definitions folded? If \
         one varies: the wrap may only have changed the order in which blanks are solved; see this \
         file's header.\n{}",
        vary.len(),
        vary.join("\n")
    );
    // A family with no member admitted cannot vary, so it tests nothing.
    assert!(
        admitted >= FAMILIES / 3,
        "Every member is admitted in only {admitted} of {FAMILIES} generated families, and none in \
         {refused}, so this test checks little. Each program has a solution, and over a third \
         should pass whole: does the elaborator leave more blanks unsolved?"
    );
}
