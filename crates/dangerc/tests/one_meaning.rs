//! Programs of which one part of Danger once said what another part, or Rust, did not.

use std::path::PathBuf;
use std::process::Command;

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let dir = std::env::temp_dir().join(format!("danger-one-meaning-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Dir(dir)
    }

    fn write(&self, file: &str, text: &str) {
        std::fs::write(self.0.join(file), text).unwrap();
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut out = Command::new(env!("CARGO_BIN_EXE_danger"));
        out.args(args).current_dir(&self.0).env("DANGER_TARGET_DIR", self.0.join("t"));
        out
    }

    fn run(&self, args: &[&str]) -> (i32, String) {
        let out = self.command(args).output().unwrap();
        (out.status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    }

    /// Asserts that `claim` of `model` breaks, in the search and by a proof that does not hold it.
    fn breaks(&self, model: &str, claim: &str) {
        self.write("m.dg", model);
        for args in [&["check", "m.dg"][..], &["check", "m.dg", "--prove"], &["prove", "m.dg"]] {
            let (code, text) = self.run(args);
            assert!(code == 1 || (args[0] == "prove" && code == 2), "{args:?} gave {code} for\n{model}\n{text}");
            assert!(text.contains(claim) && !text.contains("every claim is proved"), "{args:?}\n{text}");
        }
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn step(body: &str, claim: &str) -> String {
    format!("shared a: i8 = 0;\nproc p {{\n    let x: i8 = choose(0..3) as i8 - 4i8;\n    {body}\n}}\ninvariant c0: {claim};\n")
}

#[test]
fn signed_numbers_are_clamped_as_signed() {
    let dir = Dir::new("clamp");
    dir.breaks(&step("store a = x.clamp(-5i8, -3i8);", "a != -3"), "c0");
    dir.breaks(&step("store a = x.clamp(-3i8, 3i8);", "a != -2"), "c0");
}

#[test]
fn no_shift_is_by_less_than_zero() {
    let dir = Dir::new("shift");
    for shift in ["x << -1", "x >> -1", "x << 8"] {
        dir.breaks(&step(&format!("store a = {shift};"), "true"), "overflow");
    }
    dir.write("m.dg", &step("store a = x >> 7;", "a <= 0"));
    let (code, text) = dir.run(&["prove", "m.dg"]);
    assert_eq!(code, 0, "{text}");
}

/// Rust skips the right side of `&&` and `||`, and the guard of an arm whose pattern does not fit,
/// with all that they write.
#[test]
fn what_is_skipped_writes_nothing() {
    let dir = Dir::new("skipped");
    let model = |body: &str, claim: &str| {
        format!("shared s: u8 = 0;\nfn bump(x: &mut u8) -> bool {{ *x += 1; *x > 100 }}\nfn f(a: u8) -> u8 {{ let mut x: u8 = 1; {body} }}\nproc p {{ let a: u8 = choose(1..3); store s = f(a); }}\ninvariant c0: {claim};\n")
    };
    for body in [
        "if a > 9 && bump(&mut x) { return 0; } x",
        "if a < 9 || bump(&mut x) { return x; } 0",
        "if a > 9 && { x = 7; true } { return 0; } x",
        "match a { 9 if bump(&mut x) => 0, _ => x }",
        "let all = a > 9 && (a > 8 || bump(&mut x)) && bump(&mut x); if all { 0 } else { x }",
    ] {
        dir.breaks(&model(body, "s != 1"), "c0");
        dir.write("m.dg", &model(body, "s <= 1"));
        for command in ["check", "prove"] {
            let (code, text) = dir.run(&[command, "m.dg"]);
            assert_eq!(code, 0, "{command} {body}\n{text}");
        }
    }
    // What does run writes.
    dir.breaks(&model("if a < 9 && bump(&mut x) { return 0; } x", "s != 2"), "c0");
}

/// Code that changes a variable from inside an expression. The prover may refuse it, but never prove
/// what a run breaks.
#[test]
fn no_change_inside_an_expression_is_lost() {
    let dir = Dir::new("inside");
    let model = |body: &str, claim: &str| {
        format!(
            "shared s: u8 = 0;\nstruct S {{ v: bool }}\nenum E {{ V {{ a: u8, b: u8 }} }}\nfn set(y: &mut u8) {{ *y = 3; }}\n\
             fn put(y: &mut u8, v: u8) {{ *y = v; }}\nfn both(y: &mut u8, i: &mut usize) {{ *i = 1; *y = 1; }}\n\
             fn ends(a: u8) -> bool {{ #[invariant(true)] while a < 9 {{}} true }}\n\
             fn f(a: u8) -> u8 {{ let mut x: u8 = 1; {body} }}\nproc p {{ let a: u8 = choose(1..3); store s = f(a); }}\ninvariant c0: {claim};\n"
        )
    };
    for (body, claim) in [
        // A side that is skipped, with a loop, a struct, a guard or a jump in it.
        ("let b = a > 9 && { loop { x = 2; break; } true }; x", "s != 1"),
        ("let b = a < 9 || { loop { x = 2; break; } true }; x", "s != 1"),
        ("let b = a > 9 && { while x == 1 { x = 2; } true }; x", "s != 1"),
        ("let b = a > 9 && { for i in 0..1 { x = 2; } true }; x", "s != 1"),
        ("let b = a > 9 && { loop { return 2; } true }; x", "s != 1"),
        ("let b = a > 9 && S { v: { x = 2; true } }.v; x", "s != 1"),
        ("let b = a > 9 && { let b = match a { _ if { x = 2; true } => true, _ => false }; true }; x", "s != 1"),
        ("loop { let b = a > 9 && match a { _ if { break; true } => true, _ => false }; x = 2; break; } x", "s != 2"),
        ("match a { 9 if { loop { x = 2; break; } true } => 0, _ => x }", "s != 1"),
        // A loop that would not end is not entered.
        ("let b = a > 9 && ends(a); x", "s != 1"),
        ("match a { 9 if ends(a) => 2, _ => x }", "s != 1"),
        // A closure that runs for some members.
        ("let b = (0u8..3).any(|i| { x += 1; true }); x", "s != 2"),
        ("let b = (0u8..3).all(|i| { x += 1; false }); x", "s != 2"),
        ("let b = [1u8, 2, 3].iter().any(|i| { x += 1; true }); x", "s != 2"),
        ("let b = (0u8..2).any(|i| (0u8..2).any(|j| { x += 1; true })); x", "s != 2"),
        ("let mut it = 0u8..2; let b = it.any(|i| i == 0); if it.any(|i| i == 0) { 2 } else { 1 }", "s != 1"),
        ("let mut it = [1u8].iter(); let b = it.any(|i| *i == 1); if it.any(|i| *i == 1) { 2 } else { 1 }", "s != 1"),
        ("let mut it = [1u8].iter(); let b = it.all(|i| *i == 0); if it.all(|i| *i == 0) { 1 } else { 2 }", "s != 1"),
        // An index.
        ("let mut v = [0u8, 0]; let mut i = 0usize; put(&mut v[i], { i = 1; 1 }); v[0]", "s != 1"),
        ("let mut v = [0u8, 0]; let mut i = 0usize; both(&mut v[i], &mut i); v[0]", "s != 1"),
        ("let mut v = [0u8]; v[{ x += 1; 0 }] = 3; x", "s != 2"),
        ("let mut v = [0u8]; v[{ x += 1; 0 }] += 3; x", "s != 2"),
        ("let mut v = [1u8]; v[{ v[0] = 2; 0 }]", "s != 2"),
        ("let mut v = [1u8]; set(&mut v[{ x += 1; 0 }]); x", "s != 2"),
        // The order of operands, fields and arguments, and the alternatives of a pattern.
        ("let y = { x = 2; !0 } & { x = 3; a }; x", "s != 3"),
        ("let e = E::V { b: { x = 2; a }, a: { x = 3; a } }; x", "s != 3"),
        ("let v = Some(a).expect({ x = 2; \"ok\" }); x", "s != 2"),
        ("match (a, 4u8) { (1, v) | (v, 1) => v, _ => 0 }", "s != 4"),
        ("match (a, 4u8) { (v, _) | (_, v) if v == 4 => 4, _ => 0 }", "s != 4"),
        ("match a { 1 | 1 if { x += 1; false } => 0, _ => x }", "s != 3"),
        ("match (Some(a), 4u8) { (Some(v), _) | (_, v) if v == 4 => 4, _ => 0 }", "s != 4"),
        ("if matches!((a, 4u8), (v, _) | (_, v) if v == 4) { 4 } else { 0 }", "s != 4"),
        // A message that is not shown.
        ("assert!(true, \"{}\", { x = 2; x }); x", "s != 1"),
        ("assert_eq!(a, a, \"{}\", { x = 2; x }); x", "s != 1"),
        ("assert!(true, \"{}\", { return 2; x }); x", "s != 1"),
    ] {
        dir.write("m.dg", &model(body, claim));
        let (code, text) = dir.run(&["check", "m.dg"]);
        assert!(code == 1 && text.contains("INVARIANT VIOLATED: `c0`"), "check {body}\n{text}");
        let (code, text) = dir.run(&["prove", "m.dg", "--fresh"]);
        assert!(code != 0, "prove {body}\n{text}");
    }
    for guard in ["_ if { x = 2; true } => {}", "M::A if { x = 2; true } => {}"] {
        let model = format!("#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]\nenum M {{ A, B }}\nshared s: u8 = 0;\nproc p {{ send to q: M::A; }}\nproc q mailbox<M> {{ let mut x: u8 = 1; receive {{ M::A if x == 1 => {{ store s = x; }} {guard} _ => {{}} }} }}\ninvariant c0: s != 1;\n");
        dir.write("m.dg", &model);
        let (code, text) = dir.run(&["prove", "m.dg", "--fresh"]);
        assert!(code != 0, "{model}\n{text}");
    }
}

/// The sizes of things: rows are counted as rows, a range does not run backwards, and a cast narrows.
#[test]
fn lengths_ranges_and_casts_are_those_of_rust() {
    let dir = Dir::new("sizes");
    for (body, claim, broken) in [
        ("let mut v: Vec<[u8; 200]> = Vec::with_capacity(2); v.push([x; 200]); v.len() as u8", "s != 1", "c0"),
        ("let mut v: Vec<[u8; 200]> = Vec::with_capacity(2); v.push([x; 200]); let i: usize = 2; v[i][0]", "s < 3", "panic"),
        ("let mut v: Vec<[u8; 200]> = Vec::with_capacity(2); v.push([x; 200]); v.push([x; 200]); v[1][2] = 9; v[1][2]", "s != 9", "c0"),
        ("let mut v: Vec<[u8; 200]> = Vec::with_capacity(2); v.push([x; 200]); v.push([x; 200]); let j: usize = 201; v[0][j] = 9; v[1][1]", "s < 3", "panic"),
        ("let v: Vec<u8> = vec![x, 7, 9]; let hi: usize = 1; let lo: usize = 2; let s = &v[lo..hi]; s.len() as u8", "s == s", "panic"),
        ("let v: Vec<u8> = vec![x, 7, 9]; let hi: usize = 4; let lo: usize = 2; let s = &v[lo..hi]; s.len() as u8", "s == s", "panic"),
        ("let v: Vec<u8> = Vec::with_capacity(usize::MAX); x", "s < 3", "panic"),
        ("let v: Vec<u64> = Vec::with_capacity(1 << 60); x", "s < 3", "panic"),
        ("let mut v: Vec<u8> = Vec::new(); v.reserve(usize::MAX); x", "s < 3", "panic"),
        ("let mut v = vec![0u8]; v.resize(usize::MAX, 0); x", "s < 3", "panic"),
        ("let w: Vec<u8> = Vec::new(); let mut v: Vec<u8> = vec![x, 7]; v.extend_from_slice(&w); v[1]", "s != 7", "c0"),
        ("let w: Vec<u8> = Vec::new(); let mut v: Vec<u8> = vec![x, 7]; v.extend_from_slice(&w); v[2]", "s < 3", "panic"),
        ("x.trailing_zeros() as u8", "s != 8", "c0"),
        ("(x as i16).trailing_zeros() as u8", "s != 16", "c0"),
    ] {
        dir.write("m.dg", &format!("shared s: u8 = 0;\nfn f(x: u8) -> u8 {{ {body} }}\nproc p {{ let x: u8 = choose(0..3); store s = f(x); }}\ninvariant c0: {claim};\n"));
        let (code, text) = dir.run(&["check", "m.dg"]);
        assert_eq!(code, 1, "check {body}\n{text}");
        let (_, text) = dir.run(&["prove", "m.dg", "--fresh"]);
        assert!(!text.contains("every claim is proved") && !text.contains(&format!("`{broken}`: proved")), "prove {body}\n{text}");
    }
    for (body, claim) in [
        ("let v: Vec<u8> = vec![x, 7, 9]; let hi: usize = 3; let lo: usize = 2; let s = &v[lo..hi]; s.len() as u8", "s <= 1"),
        ("let v: Vec<u8> = vec![x, 7, 9]; let hi: usize = 3; let lo: usize = 1; let s = &v[lo..hi]; s[1]", "s == 0 || s == 9"),
        ("let mut v: Vec<[u8; 200]> = Vec::with_capacity(2); v.push([x; 200]); v.push([x; 200]); v[1][2] = 9; v[0][2] = 8; v[1][2]", "s == 0 || s == 9"),
        ("let mut v: Vec<[u8; 200]> = Vec::with_capacity(2); v.push([x; 200]); v.push([x; 200]); v[1][2] = 9; v[1][4]", "s < 3"),
        ("let mut v: Vec<u64> = Vec::with_capacity(3); v.reserve(4); v.len() as u8", "s == 0"),
        ("let w: Vec<u8> = Vec::new(); let mut v: Vec<u8> = vec![x, 7]; v.extend_from_slice(&w); v.len() as u8", "s == 0 || s == 2"),
        ("x.trailing_zeros() as u8", "s == 0 || s == 1 || s == 8"),
        ("let mut v = [x, 5]; let i: usize = 1; v[i] += i as u8; v[1]", "s == 0 || s == 6"),
    ] {
        dir.write("m.dg", &format!("shared s: u8 = 0;\nfn f(x: u8) -> u8 {{ {body} }}\nproc p {{ let x: u8 = choose(0..3); store s = f(x); }}\ninvariant c0: {claim};\n"));
        let (code, text) = dir.run(&["prove", "m.dg", "--fresh"]);
        assert!(code == 0 && text.contains("every claim is proved"), "prove {body}\n{text}");
    }
    dir.breaks("shared x: u8 = 1;\nproc p[i in 0..1] {\n    let t: u64 = 256;\n    store x = t as u8;\n    label end;\n}\ninvariant never: !p[0].at(end) || x != 0;\n", "never");
}

/// What the prover still follows, with the same words near by.
#[test]
fn what_changes_nothing_is_still_proved() {
    let dir = Dir::new("still");
    for (body, claim) in [
        ("let v = [1u8, 2, 3]; let i = a as usize; v[i - 1] + v[{ let k = i; k }]", "s <= 5"),
        ("match a { 1 | 2 if x == 1 => 4, _ => 0 }", "s == 0 || s == 4"),
        ("match (a, 4u8) { (1, v) | (v, 1) => v, _ => 0 }", "s == 0 || s == 4"),
        ("let b = (0u8..3).any(|i| i == a) && a > 0; if b { 1 } else { 0 }", "s <= 1"),
        ("assert!(a > 0, \"a is {}\", a + 1); x", "s <= 1"),
    ] {
        dir.write("m.dg", &format!("shared s: u8 = 0;\nfn f(a: u8) -> u8 {{ let mut x: u8 = 1; {body} }}\nproc p {{ let a: u8 = choose(1..3); store s = f(a); }}\ninvariant c0: {claim};\n"));
        for command in ["check", "prove"] {
            let (code, text) = dir.run(&[command, "m.dg"]);
            assert_eq!(code, 0, "{command} {body}\n{text}");
        }
    }
}

/// Each was read by the interpreter alone as something that Rust does not do.
#[test]
fn the_interpreter_does_what_the_compiled_checker_does() {
    let dir = Dir::new("interpreted");
    for (model, broken) in [
        ("shared s: u8 = 9;\nproc p { let mut x: u8 = choose(0..3); let mut y: u8 = 5; (x, y) = (y, x); store s = y; }\ninvariant c0: s == 9 || s == 5;\n", "c0"),
        ("shared s: u8 = 0;\nfn f(a: u8) -> u8 { let mut x = a; x.min({ x = 0; 9 }) }\nproc p { let a: u8 = choose(1..3); store s = f(a); }\ninvariant c0: s == 0;\n", "c0"),
        ("shared s: i32 = 0;\nfn g(a: i32) -> i32 { let mut c = a; let mut f = move || { c += 1; c }; f(); f() + c }\nproc p { let a: i32 = choose(1..3); store s = g(a); }\ninvariant c0: s != 4;\n", "c0"),
        ("#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]\nenum E { A = 5, B = 1 }\nshared s: u8 = 0;\nproc p { let i: u8 = choose(0..2); let e: E = if i == 0 { E::A } else { E::B }; store s = if e < E::A { 1 } else { 0 }; }\ninvariant c0: s != 1;\n", "c0"),
    ] {
        for checker in ["interpreted", "compiled"] {
            dir.write("m.dg", model);
            let out = dir.command(&["check", "m.dg"]).env("DANGER_CHECKER", checker).output().unwrap();
            let text = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.code() == Some(1) && text.lines().any(|l| l.contains("BROKEN") && l.contains(broken)), "{checker}\n{model}\n{text}");
        }
    }
}

/// The quotient of the least number by -1 does not fit, and rustc stops at the remainder too.
#[test]
fn the_least_number_has_no_remainder_by_minus_one() {
    let dir = Dir::new("least");
    let model = |value: &str, claim: &str| format!("shared a: i8 = -128;\nshared b: i8 = 0;\nproc p {{ let x: i8 = load a; let d: i8 = -1; store b = {value}; }}\ninvariant c0: {claim};\n");
    for (value, claim, broken) in [("x % d", "b == 0", "overflow"), ("x / d", "b == 0", "overflow"), ("if x.checked_rem(d).is_none() { 1 } else { 2 }", "b != 1", "c0")] {
        for checker in ["interpreted", "compiled"] {
            dir.write("m.dg", &model(value, claim));
            let out = dir.command(&["check", "m.dg"]).env("DANGER_CHECKER", checker).output().unwrap();
            let text = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.code() == Some(1) && text.lines().any(|l| l.contains("BROKEN") && l.contains(broken)), "{value}, {checker}\n{text}");
        }
    }
}

/// Rust evaluates the right side of `x += ..` first where `x` is a number.
#[test]
fn a_compound_assignment_reads_its_place_after_its_value() {
    let dir = Dir::new("order");
    let model = |value: &str, claim: &str| format!("shared a: u8 = 0;\nproc p {{ let mut x: u8 = 0; x += {value}; store a = x; }}\ninvariant c0: {claim};\n");
    dir.breaks(&model("{ x = 5; 1 }", "a != 6"), "c0");
    dir.write("m.dg", &model("{ x = 5; 1 }", "a != 1"));
    for args in [&["check", "m.dg"][..], &["prove", "m.dg"]] {
        let (code, text) = dir.run(args);
        assert_eq!(code, 0, "{args:?}\n{text}");
    }
}

/// A label is a place where a process stops, also where nothing or another label follows it.
#[test]
fn a_process_stops_at_each_of_its_labels() {
    let dir = Dir::new("labels");
    let model = |body: &str, at: &str| format!("shared x: u8 = 0;\nproc p[i in 0..1] {{ let mut t: u8 = 0; t = 1; store x = t; {body} }}\ninvariant never: !p[0].at({at});\n");
    dir.breaks(&model("label end;", "end"), "never");
    dir.breaks(&model("label one; label two; store x = 2;", "one"), "never");
    dir.breaks(&model("t = 2; label mid; store x = t;", "mid"), "never");
}

#[test]
fn a_release_build_computes_what_the_source_says() {
    let dir = Dir::new("release");
    dir.write(
        "m.rs",
        "#[ensures(result >= 1)]\nfn step(a: u32, n: u8) -> u32 { let m: u32 = n as u32 | 1; a % m + 1 }\nfn main() { println!(\"{}\", step(std::env::args().count() as u32 + 22, 7)); }\n",
    );
    let (code, text) = dir.run(&["check", "m.rs", "--prove"]);
    assert_eq!(code, 0, "{text}");
    for args in [&["run", "m.rs", "--backend", "rustc"][..], &["run", "m.rs", "--release", "--backend", "rustc"]] {
        let (code, text) = dir.run(args);
        assert_eq!((code, text.lines().last()), (0, Some("3")), "{args:?}\n{text}");
    }
}

#[test]
fn a_contract_says_when_what_it_prints_may_panic() {
    let dir = Dir::new("prints");
    let shows = |index: &str| format!("#[ensures(result == 1)]\nfn f(i: usize) -> u32 {{ let a: [u32; 2] = [1, 2]; println!(\"{{}}\", a[{index}]); 1 }}\nfn main() {{ f(1); }}\n");
    dir.write("m.rs", &shows("i"));
    let (code, text) = dir.run(&["check", "m.rs", "--prove"]);
    assert!(code == 2 && text.contains("line 2 may panic"), "{code}\n{text}");
    dir.write("m.rs", &shows("i % 2"));
    let (code, text) = dir.run(&["check", "m.rs", "--prove"]);
    assert_eq!(code, 0, "{text}");
}

/// `b0` holds only while `a0` does, and the 40,001st step breaks both.
#[test]
fn a_claim_proved_alone_says_what_it_assumed() {
    let dir = Dir::new("only");
    dir.write(
        "m.dg",
        "spec S {\n    var x: u16 = 0;\n    var y: u8 = 0;\n    action a() when x < 40000 { x = x + 1; }\n    action b() when x == 40000 { y = 1; }\n    invariant a0: x < 40000;\n    invariant b0: y == 0;\n}\n",
    );
    let (code, text) = dir.run(&["prove", "m.dg", "--spec", "S", "--only", "b0"]);
    assert!(code == 2 && text.contains("`b0` is proved only given `a0`"), "{code}\n{text}");
    let (code, text) = dir.run(&["prove", "m.dg", "--spec", "S", "--only", "b0", "--verdict"]);
    assert_eq!(code, 2, "{text}");
}

/// The saved proof is current, which is another question than whether the claims are settled.
#[test]
fn a_current_proof_with_an_open_claim_is_no_pass() {
    let dir = Dir::new("current");
    dir.write("m.dg", "shared n: u32 = 0;\nproc p { loop { fetch n += 1; } }\ninvariant kept: n >= 0;\ninvariant less: n + 1 > n;\n");
    let (code, text) = dir.run(&["prove", "m.dg"]);
    assert_eq!(code, 2, "{text}");
    assert_eq!(dir.run(&["prove", "m.dg", "--check"]).0, 0);
    let (code, text) = dir.run(&["prove", "m.dg", "--check", "--verdict"]);
    assert!(code == 2 && text.contains("incomplete"), "{code}\n{text}");
}

/// At `N = 2` the gate never closes, so the larger model may not take it that it does.
#[test]
fn a_promise_of_a_component_is_checked_before_any_command_takes_it() {
    let dir = Dir::new("promise");
    dir.write(
        "gate.dg",
        "param N: u64 = 1;\ncomponent gate {\n    owns state in 0..5;\n    reads epoch in 0..3;\n    assume grows: epoch >= old(epoch);\n    guarantee closes: epoch >= 1 leads_to state == 4;\n}\n\
         shared epoch: u64 = 0;\nshared state: u64 = 0;\nproc closer {\n    loop { let e: u64 = load epoch; if e >= 1 { break; } }\n    if N == 1 { store state = 4; }\n}\n",
    );
    dir.write(
        "m.dg",
        "param N: u64 = 1;\ncomponent gate from \"gate.dg\";\nshared epoch: u64 = 0;\nproc bump { store epoch = 1; }\nproperty closed: bump.done() leads_to state == 4;\n",
    );
    let (code, text) = dir.run(&["check", "m.dg"]);
    assert_eq!(code, 0, "{text}");
    for command in ["check", "test", "audit"] {
        let (code, text) = dir.run(&[command, "m.dg", "-DN=2"]);
        assert!(code == 3 && text.contains("component `gate` does not pass"), "{command} gave {code}\n{text}");
    }
}

const STARTED: &str = "param A: u64 = 1;\nshared x: u64 = 0;\nshared y: u64 = 0;\nproc p dormant { store x = 2; }\n";

/// An unfair starter may stop before the `start`, and then the process never runs.
#[test]
fn a_process_runs_only_once_its_start_has() {
    let dir = Dir::new("start");
    for start in ["start p;", "if A == 1 { start p; }", "if A == 1 { if A >= 1 { start p; } } store y = 3;"] {
        dir.write("m.dg", &format!("{STARTED}proc main unfair {{ store y = 1; {start} }}\nproperty c0: y == 0 leads_to x == 2;\n"));
        assert_eq!(dir.run(&["check", "m.dg"]).0, 1, "{start}");
        let (code, text) = dir.run(&["prove", "m.dg"]);
        assert!(code != 0 && !text.contains("`c0`: proved"), "{start}\n{text}");
        dir.write("m.dg", &format!("{STARTED}proc main {{ store y = 1; {start} }}\ninvariant c0: x == 0 || y >= 1;\nproperty c1: y == 0 leads_to x == 2;\n"));
        let (code, text) = dir.run(&["prove", "m.dg"]);
        assert_eq!(code, 0, "{start}\n{text}");
    }
}

/// The second `start` of a process is a panic.
#[test]
fn a_second_start_is_not_proved_to_be_safe() {
    let dir = Dir::new("twice");
    for procs in [
        "proc main { start p; store y = 1; start p; }",
        "proc main { start p; }\nproc other { start p; }",
        "proc main[i in 0..2] { start p; }",
        "proc main[i in 0..1] { if A == 1 { start p; } }\nproc other { start p; }",
    ] {
        dir.write("m.dg", &format!("{STARTED}{procs}\ninvariant c0: x == 0 || x == 2;\n"));
        assert_eq!(dir.run(&["check", "m.dg"]).0, 1, "{procs}");
        let (code, text) = dir.run(&["prove", "m.dg"]);
        assert!(code != 0 && !text.contains("`panic`: proved"), "{procs}\n{text}");
    }
}

/// Every form of a destructuring assignment changes the locals in the step that it is in.
#[test]
fn a_destructuring_assignment_is_seen_at_once() {
    let dir = Dir::new("targets");
    for assign in ["(a, b) = (5, 6);", "[a, b] = [5, 6];", "S { a, b } = S { a: 5, b: 6 };", "W(a, b) = W(5, 6);", "(v[0], b) = (5, 6); a = v[0];", "((a, _), b) = ((5, 7), 6);"] {
        dir.write(
            "m.dg",
            &format!(
                "#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]\nstruct S {{ a: u64, b: u64 }}\n#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]\nstruct W(u64, u64);\n\
                 shared x: u64 = 0;\nproc p {{\n    let mut a: u64 = 1;\n    let mut b: u64 = 2;\n    let mut v: [u64; 2] = [1, 1];\n    {assign}\n    store x = a * 10 + b;\n}}\ninvariant stale: x != 56;\n"
            ),
        );
        for checker in ["interpreted", "compiled"] {
            let out = dir.command(&["check", "m.dg"]).env("DANGER_CHECKER", checker).output().unwrap();
            let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(out.status.code() == Some(1) && text.contains("VIOLATED: `stale`"), "{assign} {checker}\n{text}");
        }
    }
}
