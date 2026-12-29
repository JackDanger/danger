//! What Danger's own optimizer writes gives the same answers from every back end.
//!
//! A release build of a `.dg` file replaces loops, messages and locks by shorter forms before a back
//! end sees them. The random programs count in every way that `reduction.rs` accepts, and their
//! answers are worked out here by running the source's loops. The fixed ones take the other forms.
//!
//! It needs a Rattle toolchain, and clang and lld for `llvm`, so it runs only when asked:
//! `cargo test --release --test optimizer -- --ignored`. `BACKENDS` and `TARGETS` limit it, as in
//! `out_of_stack.rs`. `DANGER_SOUNDNESS_SEED` is the first seed, and `DANGER_OPTIMIZER_PROGRAMS` how many.
#![cfg(target_os = "linux")]

#[path = "support/backends.rs"]
mod backends;
#[path = "support/programs.rs"]
#[allow(dead_code)]
mod programs;
#[path = "support/start.rs"]
mod start;

use programs::Rng;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const TYPES: [(&str, u32, bool); 10] = [
    ("u8", 8, false),
    ("u16", 16, false),
    ("u32", 32, false),
    ("u64", 64, false),
    ("usize", 64, false),
    ("i8", 8, true),
    ("i16", 16, true),
    ("i32", 32, true),
    ("i64", 64, true),
    ("isize", 64, true),
];

/// `value` as the type keeps it.
fn wrap(value: i128, (_, bits, signed): (&str, u32, bool)) -> i128 {
    let low = value & ((1i128 << bits) - 1);
    if signed && low >> (bits - 1) & 1 == 1 { low - (1i128 << bits) } else { low }
}

/// An update's operand, as text and as its value in process `i`.
type Step = (String, Box<dyn Fn(i128) -> i128>);

struct Program {
    text: String,
    /// What it prints without the variant `other`, and with it.
    prints: [String; 2],
    /// The loops that have to become one operation for each counter.
    loops: usize,
}

const OTHER: usize = 1;

impl Program {
    fn random(rng: &mut Rng) -> Program {
        let mut text = String::from("param N: u64 = 700;\nparam SMALL: u8 = 3;\nmodel { N = 2; }\nvariant other;\nshared done: u64 = 0;\n");
        let mut procs = String::new();
        let mut last = String::new();
        let mut prints = [String::new(), String::new()];
        let mut loops = 0;
        let mut workers = 0;
        for w in 0..10 {
            let ty = rng.pick(&TYPES);
            let kind = rng.pick(&["+=", "+=", "-=", "&=", "|="]);
            let copies = 1 + rng.below(3);
            let array = rng.chance(30);
            let start = wrap(rng.below(1 << 20) as i128 * 0x1_0001_0001_0001, ty);
            let len = if array { "; 3]" } else { "" };
            let open = if array { "[" } else { "" };
            writeln!(text, "shared w{w}: {open}{}{len} = {open}{start}{len};\nshared after{w}: u64 = 0;", ty.0).unwrap();
            let mut cells = [[start; 3]; 2];
            let mut after = 0;

            writeln!(procs, "proc count{w}[i in 0..{copies}] {{\n    let by: u8 = {};", 2 + rng.below(9)).unwrap();
            let by: i128 = procs.lines().last().unwrap().trim_end_matches(';').rsplit(' ').next().unwrap().parse().unwrap();
            for l in 0..1 + rng.below(2) {
                let step = |rng: &mut Rng| -> Step {
                    let cast = ty.0;
                    let constant = rng.below(100) as i128;
                    match rng.below(6) {
                        0 => (constant.to_string(), Box::new(move |_| constant)),
                        1 => (format!("by as {cast}"), Box::new(move |_| by)),
                        2 => (format!("(by * SMALL) as {cast}"), Box::new(move |_| by * 3)),
                        3 => (format!("(i as {cast} + {constant})"), Box::new(move |i| i + constant)),
                        4 if ty.2 => (format!("0 - {constant}"), Box::new(move |_| -constant)),
                        _ => (format!("(N * 1000003 + by as u64) as {cast}"), Box::new(move |_| 700 * 1_000_003 + by)),
                    }
                };
                let branches = rng.chance(40);
                let steps: Vec<_> = (0..1 + rng.below(2)).map(|_| step(rng)).collect();
                let others: Vec<_> = if branches { vec![step(rng)] } else { Vec::new() };
                let index = if array { "[i]" } else { "" };
                let order = rng.pick(&["", "@relaxed", "@acqrel"]);
                let update = |steps: &[Step]| -> String {
                    steps.iter().map(|(s, _)| format!("fetch{order} w{w}{index} {kind} {s}; ")).collect()
                };
                let body = if branches {
                    format!("if other {{ {}}} else {{ {}}}", update(&others), update(&steps))
                } else {
                    update(&steps)
                };
                let trips: Box<dyn Fn(i128) -> i128> = if rng.chance(50) {
                    let counter = rng.pick(&["u8", "u16", "u32", "u64", "usize"]);
                    let from = rng.below(12) as i128;
                    let (limit, to): (String, i128) = match rng.below(4) {
                        0 => ("by".to_owned(), by),
                        1 => ("SMALL * 5".to_owned(), 15),
                        2 => ("9".to_owned(), 9),
                        _ => ("200".to_owned(), 200),
                    };
                    let limit = if limit == "9" || limit == "200" { limit } else { format!("({limit}) as {counter}") };
                    let turn = if rng.chance(50) { format!("{body} k{l} += 1;") } else { format!("k{l} += 1; {body}") };
                    writeln!(procs, "    let mut k{l}: {counter} = {from};\n    while k{l} < {limit} {{ {turn} }}\n    fetch after{w} += k{l} as u64;").unwrap();
                    after += from.max(to) * copies as i128;
                    Box::new(move |_| (to - from).max(0))
                } else {
                    let (range, from, to): (&str, i128, i128) = rng.pick(&[
                        ("2..N", 2, 700),
                        ("0..by", 0, by),
                        ("5..5u64", 5, 5),
                        ("9..4i32", 9, 4),
                        ("0 - 120..100i8", -120, 100),
                        ("0 - 5..70000i64", -5, 70_000),
                        ("1..SMALL * 80", 1, 240),
                    ]);
                    writeln!(procs, "    for j{l} in {range} {{ {body} }}").unwrap();
                    Box::new(move |_| (to - from).max(0))
                };
                loops += 1;
                for (variant, cells) in cells.iter_mut().enumerate() {
                    let steps = if variant == OTHER && branches { &others } else { &steps };
                    for i in 0..copies {
                        let cell = &mut cells[if array { i } else { 0 }];
                        for _ in 0..trips(i as i128) {
                            for (_, step) in steps {
                                let by = wrap(step(i as i128), ty);
                                *cell = match kind {
                                    "+=" => wrap(*cell + by, ty),
                                    "-=" => wrap(*cell - by, ty),
                                    "&=" => *cell & by,
                                    _ => *cell | by,
                                };
                            }
                        }
                    }
                }
            }
            writeln!(procs, "    fetch done += 1;\n}}").unwrap();
            workers += copies;
            let shown = if array { 3 } else { 1 };
            for c in 0..shown {
                let at = if array { format!("[{c}]") } else { String::new() };
                writeln!(last, "    let v{w}_{c} = load w{w}{at}; log!(\"w{w} {c} {{v{w}_{c}}}\");").unwrap();
                for (cells, prints) in cells.iter().zip(&mut prints) {
                    writeln!(prints, "w{w} {c} {}", cells[c]).unwrap();
                }
            }
            writeln!(last, "    let a{w} = load after{w}; log!(\"after{w} {{a{w}}}\");").unwrap();
            prints.iter_mut().for_each(|p| writeln!(p, "after{w} {after}").unwrap());
        }
        write!(text, "{procs}proc last {{\n    load done until |v| v == {workers};\n{last}}}\n").unwrap();
        Program { text, prints, loops }
    }
}

const STREAM: &str = include_str!("../../../bench/native/stream.dg");
const INBOX: &str = include_str!("../../../bench/native/inbox.dg");
const LOCK: &str = include_str!("../../../bench/native/ordinary_lock.dg");
const HANDOFF: &str = include_str!("../../../bench/agent/handoff/handoff.dg");

const SLOT: &str = "param END: u32 = 500; param READS: u32 = 500; model { END = 2; READS = 2; }
shared data: u32 = 0; shared full: bool = false;
proc sink {
    let mut total: u32 = 0;
    for j in 0..READS {
        loop { let seen = load full; if seen { break; } }
        let got = load data;
        total += got;
        store full = false;
    }
    log!(\"total {total}\");
}
proc sender {
    for n in 0..END {
        loop { let busy = load full; if !busy { break; } }
        store data = n;
        store full = true;
    }
}";

const FOLD: &str = "param STEPS: u64 = 300; param WORKERS: usize = 3; model { STEPS = 2; WORKERS = 1; }
shared turn: u64 = 0;
fn mix(seed: u64) -> u64 { let mut x = seed; for round in 0..STEPS { x = x.wrapping_mul(31) ^ round; } x }
proc p[i in 0..WORKERS] {
    let own: u64 = mix(i as u64);
    load turn until |v| v == i as u64;
    log!(\"own {i} {own}\");
    fetch turn += 1;
}";

/// A program, what its native source has once the optimizer has changed it.
const FORMS: [(&str, &str, &str); 7] = [
    ("stream", STREAM, "__dg_next(__mailboxes"),
    ("inbox", INBOX, "if cfg!(debug_assertions) {"),
    ("lock", LOCK, "let mut __scope = Some(&mut *__held);"),
    ("handoff", HANDOFF, "if __dg_batch.start < __dg_batch.end"),
    ("slot", SLOT, "if __dg_word != 0"),
    ("matched", SLOT, "for __dg_index in __dg_batch"),
    ("fold", FOLD, "2u64 =>"),
];

/// What a proof lets a release build leave out: a check of each index, atomic operations, and a lock.
const PROVED: [(&str, &str, &str); 3] = [
    ("index", include_str!("../../../bench/native/proved/index.dg"), "__in_range(&__g."),
    ("writer", include_str!("../../../bench/native/proved/writer.dg"), "pub count: __Plain_count"),
    ("lock", include_str!("../../../bench/native/proved/lock.dg"), "pub pool: __Alone<u64>"),
];

/// Each daemon would keep its program's build in memory for minutes, and no program is built twice.
fn danger() -> Command {
    let mut danger = start::with_toolchain();
    danger.env("DANGER_NO_DAEMON", "1");
    danger
}

fn printed(danger_args: &[&str], source: &Path, program: &Path, target: &str) -> String {
    let built = danger().arg("build").args(danger_args).args(["--release", "-o"]).args([program, source]).output().unwrap();
    let name = source.display();
    assert!(built.status.success(), "{name} {danger_args:?}: {}", String::from_utf8_lossy(&built.stderr));
    let ran = backends::start(program, target).output().unwrap();
    assert!(ran.status.success(), "{name} {danger_args:?}: {}", String::from_utf8_lossy(&ran.stderr));
    String::from_utf8(ran.stdout).unwrap()
}

/// The native source that the last build of `source` wrote.
fn built_source(source: &Path) -> String {
    let name = source.file_stem().unwrap().to_str().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/danger");
    let written = fs::read_dir(root).unwrap().filter_map(|d| {
        let file = d.unwrap().path().join(format!("{name}.rs"));
        Some((fs::metadata(&file).ok()?.modified().ok()?, file))
    });
    fs::read_to_string(written.max().unwrap().1).unwrap()
}

fn native_source(source: &Path) -> String {
    let emitted = danger().arg("emit").arg(source).output().unwrap();
    assert!(emitted.status.success(), "{}: {}", source.display(), String::from_utf8_lossy(&emitted.stderr));
    let dir = PathBuf::from(String::from_utf8(emitted.stdout).unwrap().trim());
    fs::read_to_string(dir.join(source.with_extension("rs").file_name().unwrap())).unwrap()
}

/// Every build but rustc's, as the arguments of `danger build`, and its target.
fn builds() -> Vec<([&'static str; 5], &'static str)> {
    let mut builds = Vec::new();
    for backend in backends::chosen("BACKENDS", &["rattle", "rattle-o3", "llvm"]) {
        for target in backends::targets(backend) {
            if (backend, target) != ("rattle-o3", "aarch64") {
                builds.push((["--unproved", "--backend", backend, "--target", target], target));
            }
        }
    }
    builds
}

fn setting(name: &str, otherwise: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(otherwise)
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn counted_loops_leave_what_the_source_leaves() {
    let root = std::env::temp_dir().join(format!("danger-optimizer-{}", std::process::id()));
    fs::create_dir_all(&root).unwrap();
    let first = setting("DANGER_SOUNDNESS_SEED", 1);
    for seed in first..first + setting("DANGER_OPTIMIZER_PROGRAMS", 6) {
        let program = Program::random(&mut Rng::new(seed));
        let source = root.join(format!("seed{seed}.dg"));
        fs::write(&source, &program.text).unwrap();
        let native = native_source(&source);
        assert!(native.matches("let __dg_trips").count() >= program.loops, "seed {seed}: a loop stays\n{}", program.text);
        for (variant, expected) in [None, Some("other")].into_iter().zip(&program.prints) {
            let selects: &[&str] = if variant.is_some() { &["--variant", "other"] } else { &[] };
            let rustc = printed(&[&["--backend", "rustc"], selects].concat(), &source, &root.join("rustc"), std::env::consts::ARCH);
            assert_eq!(&rustc, expected, "seed {seed} {variant:?} rustc\n{}", program.text);
            for (build, target) in builds() {
                let answer = printed(&[&build, selects].concat(), &source, &root.join("built"), target);
                assert_eq!(&answer, expected, "seed {seed} {variant:?} {build:?}\n{}", program.text);
            }
        }
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn the_other_forms_print_what_a_debug_build_prints() {
    let root = std::env::temp_dir().join(format!("danger-forms-{}", std::process::id()));
    fs::create_dir_all(&root).unwrap();
    for (name, text, form) in FORMS {
        let text = if name == "matched" { text.replace("0..READS", "0..END") } else { text.to_owned() };
        let text = text.replace("200_000", "2_000").replace("20_000_000", "2_000").replace("2_000_000", "2_000");
        let source = root.join(format!("{name}.dg"));
        fs::write(&source, &text).unwrap();
        let native = native_source(&source);
        assert!(native.contains(form), "{name} lost its short form:\n{native}");
        let debug = danger().args(["run", "--backend", "rustc"]).arg(&source).output().unwrap();
        assert!(debug.status.success(), "{name}: {}", String::from_utf8_lossy(&debug.stderr));
        let expected = String::from_utf8(debug.stdout).unwrap();
        assert!(!expected.is_empty(), "{name} prints nothing to compare");
        let rustc = printed(&["--backend", "rustc"], &source, &root.join("rustc"), std::env::consts::ARCH);
        assert_eq!(rustc, expected, "{name} rustc");
        for (build, target) in builds() {
            let answer = printed(&build, &source, &root.join("built"), target);
            assert_eq!(answer, expected, "{name} {build:?}");
        }
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
#[ignore = "needs a Rattle toolchain and Z3"]
fn a_build_that_relies_on_a_proof_prints_what_a_debug_build_prints() {
    let root = std::env::temp_dir().join(format!("danger-proved-{}", std::process::id()));
    fs::create_dir_all(&root).unwrap();
    for (name, text, form) in PROVED {
        let source = root.join(format!("proved_{name}_{}.dg", std::process::id()));
        fs::write(&source, text.replace("300_000_000", "1_000").replace("100_000", "100")).unwrap();
        let debug = danger().args(["run", "--backend", "rustc"]).arg(&source).output().unwrap();
        assert!(debug.status.success(), "{name}: {}", String::from_utf8_lossy(&debug.stderr));
        let expected = String::from_utf8(debug.stdout).unwrap();
        assert!(!expected.is_empty(), "{name} prints nothing to compare");
        for (build, target) in [(vec!["--backend", "rustc"], std::env::consts::ARCH)].into_iter().chain(builds().into_iter().map(|(b, t)| (b.to_vec(), t))) {
            let answer = printed(&[&build[..], &["--prove"]].concat(), &source, &root.join("built"), target);
            assert_eq!(answer, expected, "{name} {build:?}");
            assert!(built_source(&source).contains(form), "{name} {build:?}: the proof changes nothing");
        }
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
#[ignore = "needs a Rattle toolchain on an AArch64 host, which runs the probe natively"]
fn the_aarch64_intrinsics_print_the_same_from_each_back_end() {
    #![allow(unreachable_code)]
    if std::env::consts::ARCH != "aarch64" {
        eprintln!("skipped: the probe's reference is the rustc build of this host, and this is not aarch64");
        return;
    }
    let root = std::env::temp_dir().join(format!("danger-intrinsics-{}", std::process::id()));
    fs::create_dir_all(&root).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/arch_probe.dg");
    let debug = danger().args(["run", "--backend", "rustc"]).arg(&source).output().unwrap();
    let stderr = String::from_utf8_lossy(&debug.stderr);
    assert!(debug.status.success(), "rustc build: {stderr}");
    let expected = String::from_utf8(debug.stdout).unwrap();
    assert!(!expected.is_empty(), "the probe prints nothing to compare");
    for (build, target) in builds() {
        let answer = printed(&build, &source, &root.join("built"), target);
        assert_eq!(answer, expected, "{build:?} at {target}");
    }
    fs::remove_dir_all(root).unwrap();
}
