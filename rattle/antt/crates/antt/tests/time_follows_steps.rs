// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Time follows steps: of four long texts, made here, none takes longer for each step
//! counted as it grows. A file of many unfinished declarations takes time in
//! proportion to their number. A long literal takes about as long under a variable as with none. A function of many clauses or cases takes
//! about as long for a step as one of few. Blanks under many binders take no longer than the binders. And one refusal beside a long list, or at many nested calls, takes about as
//! long as many small ones. Many whole paths take time in proportion to their number.
//!
//! A limit on steps protects nobody from work that counts none. Five times code
//! that two changes had added took seconds that no step counted: three times a
//! walk, growing with the square or the cube of a chain of terms that wait; twice a reading of
//! the source, growing with the square of the declarations in a file.
//! No verdict moved, so no other
//! test saw it.
//!
//! Neither wall time nor processor time says much on a shared machine: processor time grows while other work runs on the same core's other hardware
//! thread. So the texts are compared only with one another, all running at once on one hardware thread ([`side_by_side`]).
//!
//! Linux only: it
//! runs `sh`, `ulimit`, `timeout` and `taskset`, and reads `/proc`.
#![cfg(target_os = "linux")]

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

/// How many times the least time for a step a text may take.
const MOST: f64 = 3.0;

/// The steps counted over all the text's declarations, in elaboration and in the kernel.
fn steps_counted(text: &Path) -> u64 {
    let run = format!(
        "ulimit -v 16000000 && exec timeout 300 '{}' report --no-cache --allow-holes '{}'",
        common::antt_program(),
        text.display()
    );
    let began = Instant::now();
    let out = Command::new("sh")
        .arg("-c")
        .arg(run)
        .output()
        .expect("sh runs");
    let took = began.elapsed();
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|_| panic!("{}: no report after {took:?}", text.display()));
    (doc["declarations"].as_array().expect("declarations").iter())
        .map(|d| {
            let of = |phase: &str| d["steps"][phase].as_u64().expect("a count of steps");
            of("elaboration") + of("kernel")
        })
        .sum()
}

/// The mean seconds of processor time that antt takes to report on each of `texts`, to compare with one another and not with a fixed time. All run at once,
/// pinned to one hardware thread, and a text that finishes starts again until every text has run `rounds` times. So whatever slows that hardware thread
/// slows them all alike. `status` is the exit status that antt is to give on each: "0" if it accepts them, "1" if it refuses them.
fn side_by_side(texts: &[&Path], rounds: usize, status: &str) -> Vec<f64> {
    side_by_side_over(texts, rounds, status, false)
}

/// [`side_by_side`]; if `cached`, each run is over an empty cache, for which antt records what it reads.
fn side_by_side_over(texts: &[&Path], rounds: usize, status: &str, cached: bool) -> Vec<f64> {
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    /// When dropped, even by a panic, marks its text as run often enough. Otherwise the other threads would rerun their texts for ever.
    struct Ended<'a>(&'a AtomicUsize);
    impl Drop for Ended<'_> {
        fn drop(&mut self) {
            self.0.store(usize::MAX, SeqCst);
        }
    }
    // (this thread's processor is field 39 of the line; the name in field 2 may hold spaces, so count from its closing bracket)
    let stat =
        std::fs::read_to_string("/proc/thread-self/stat").expect("read /proc/thread-self/stat");
    let after_the_name = stat.rsplit(')').next().expect("a line");
    let processor: u32 = (after_the_name.split_whitespace().nth(36))
        .and_then(|p| p.parse().ok())
        .expect("a processor's number");
    let runs: Vec<AtomicUsize> = texts.iter().map(|_| AtomicUsize::new(0)).collect();
    let mean_of = |k: usize| {
        let _ended = Ended(&runs[k]);
        let mut took = Vec::new();
        while runs.iter().any(|r| r.load(SeqCst) < rounds) {
            took.push(processor_seconds(texts[k], processor, (status, cached)));
            runs[k].fetch_add(1, SeqCst);
        }
        took.iter().sum::<f64>() / took.len() as f64
    };
    std::thread::scope(|s| {
        let running: Vec<_> = (0..texts.len())
            .map(|k| s.spawn(move || mean_of(k)))
            .collect();
        (running
            .into_iter()
            .map(|r| r.join().expect("a thread running a text panicked")))
        .collect()
    })
}

/// Four texts in each of which `n` terms wait for their types, by name: a chain in which each waits for the one before, begun by a
/// hole, by a blank that the last line decides, and by a hole with no use of the terms between; and a chain of blanks, each decided
/// through the term before, of which the last line decides the first.
fn long_texts(n: usize) -> Vec<(&'static str, String)> {
    let prelude = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Bool : Type 0 where\n  true false : Bool\n\n\
        pub data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n\npub data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
        pub data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nabbrev pub H : ℕ → Type 0\nH zero = ℕ\nH (suc n) = Bool\n\n\
        abbrev pub F : ℕ → Type 0\nF zero = Bool\nF (suc n) = ℕ\n\nabbrev pub f : (n : ℕ) → F n\nf zero = true\nf (suc n) = suc n\n\n\
        abbrev pub uses : (k : ℕ) → (Vec ℕ k → ℕ) → ℕ\nuses k g = zero\n\n";
    let chain = |first: &str, used: bool, last: &str| {
        let mut text = format!("{prelude}t : ℕ\nt = let h : ℕ = {first} in\n");
        for k in 1..=n {
            let before = if k == 1 {
                "h".to_string()
            } else {
                format!("y{}", k - 1)
            };
            text += &format!("  let x{k} : H {before} = zero in let y{k} : ℕ = x{k} in");
            text += &if used {
                format!(" let u{k} : ℕ = uses y{k} (λ v. zero) in\n")
            } else {
                "\n".to_string()
            };
        }
        text + last + "\n"
    };
    let mut blanks = format!("{prelude}t : ℕ\nt =\n  let n1 : ℕ = _ in\n  let x1 : ℕ = f n1 in\n");
    for k in 2..=n {
        blanks += &format!(
            "  let n{k} : ℕ = _ in\n  let x{k} : ℕ = f n{k} in\n  let e{k} : P n{k} = mk x{} in\n",
            k - 1
        );
    }
    blanks += &format!("  let e1 : P n1 = mk (suc zero) in\n  x{n}\n");
    vec![
        ("chain-from-a-hole", chain("?", true, "  zero")),
        (
            "chain-from-a-blank",
            chain("_", true, "  let q : Eq ℕ h zero = rfl in zero"),
        ),
        ("chain-from-a-hole-unused", chain("?", false, "  zero")),
        ("chain-of-blanks", blanks),
    ]
}

#[test]
fn no_long_text_takes_longer_for_a_step_as_it_grows() {
    let dir = std::env::temp_dir().join(format!(
        "antt-time-follows-steps-long-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    let mut texts: Vec<PathBuf> = Vec::new();
    for n in [500, 2000] {
        for (name, text) in long_texts(n) {
            texts.push(dir.join(format!("{name}-{n}.antt")));
            common::write(texts.last().expect("just pushed"), text).expect("written");
        }
    }
    let paths: Vec<&Path> = texts.iter().map(PathBuf::as_path).collect();
    let took: Vec<(u64, f64)> = (paths.iter().map(|t| steps_counted(t)))
        .zip(side_by_side(&paths, 3, "0"))
        .map(|(steps, seconds)| (steps, seconds * 1e9 / steps as f64))
        .collect();
    let table: Vec<String> = (texts.iter().zip(&took))
        .map(|(t, (steps, ns))| {
            let name = t.file_stem().expect("a name").to_string_lossy();
            format!("{name}: {steps} steps, {ns:.0} ns for each")
        })
        .collect();
    println!("{}", table.join("\n"));
    let _ = std::fs::remove_dir_all(&dir);
    let (short, long) = took.split_at(took.len() / 2);
    assert!(
        short
            .iter()
            .zip(long)
            .all(|(short, long)| long.1 <= 2.0 * short.1),
        "[needs a calm machine] a text takes over twice as long for a step at four times the length: work that no step counts?\n{}",
        table.join("\n")
    );
}

/// `n` small declarations, each with a goal that shows the metavariable of a term which waits for a
/// hole. The term and its hole stand in each declaration's own text; or, `in_a_header`, once, in the
/// header of a `mod _` round them all.
fn unfinished(n: usize, in_a_header: bool) -> String {
    let mut text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n\nabbrev idf : {A : Type 0} → A → A\nidf x = x\n\n".to_string();
    if in_a_header {
        text += "mod _ (v : Vec ℕ (let x : ℕ = idf {A = ?} zero in x)) where\n";
    }
    for k in 0..n {
        text += &if in_a_header {
            format!("  p{k} : ℕ\n  p{k} = let w : Vec ℕ zero = v in ?\n\n")
        } else {
            format!("abbrev p{k} : ℕ\np{k} = let x : ℕ = idf {{A = ?}} (suc zero) in ?\n\n")
        };
    }
    text
}

/// The seconds of processor time that antt takes to report on `text` when pinned to `processor`: the shell's `times`, whose second line is its children's.
///
/// # Panics
/// If antt's exit status is not `status`.
fn processor_seconds(text: &Path, processor: u32, (status, cached): (&str, bool)) -> f64 {
    let cache = text.with_extension("cache");
    let _ = std::fs::remove_dir_all(&cache);
    let run = format!(
        "timeout 1800 '{}' report {} --allow-holes '{}' > /dev/null; echo $?; times",
        common::antt_program(),
        if cached { "" } else { "--no-cache" },
        text.display()
    );
    // (some shells take the decimal point from the locale)
    let out = Command::new("taskset")
        .env("LC_ALL", "C")
        .env("ANTT_CACHE_DIR", &cache)
        .args(["-c", &processor.to_string(), "sh", "-c", &run])
        .output()
        .expect("taskset runs");
    let said = String::from_utf8_lossy(&out.stdout);
    let mut lines = said.lines();
    // (a run cut short or never begun, or a text refused that should be accepted, takes less time than a whole check)
    assert_eq!(
        lines.next(),
        Some(status),
        "`antt report` on {} gave an unexpected exit status (left; right is the one expected), so its time cannot be compared. Its error output: {}",
        text.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    // (`0m1.23s 0m0.04s`: in user code, in the system)
    (lines
        .nth(1)
        .expect("the children's line")
        .split_whitespace())
    .map(|t| {
        let (m, s) = t
            .trim_end_matches('s')
            .split_once('m')
            .expect("minutes and seconds");
        m.parse::<f64>().expect("minutes") * 60.0 + s.parse::<f64>().expect("seconds")
    })
    .sum()
}

/// What is done once for each unfinished declaration must not read the whole file: a file of
/// sixteen times as many takes about sixteen times as long, and not 256.
///
/// Two faults of that kind were made and found in the note that says what `?N` stands for (s7 §7.2).
/// It gave the hole's line and column, and made a map of the whole source's lines to find them,
/// for each such declaration. Then it gave the lines between the note and the hole, and counted
/// them up to the header of an enclosing `mod _`, for each declaration beneath. No step counts
/// either.
///
/// Measured one text at a time, from 2,000 to 32,000 declarations, on a busy box: the code as it is, 9.7 to 18.2
/// times as long (fourteen values, both shapes); with the count up to the header put back, 42, 45
/// and 51 in that shape. The sizes are so far apart because the milder fault shows late: at
/// 16,000 it gave 14 to 15 for a clean 6.4 to 9.0. The map was put back at 16,000 only: 22 to 32
/// in both shapes. These texts have too few steps for each declaration to be held to the long
/// texts above.
#[test]
fn a_file_of_unfinished_declarations_takes_time_in_proportion() {
    let dir = std::env::temp_dir().join(format!("antt-time-follows-steps-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    let mut wrong = Vec::new();
    for in_a_header in [false, true] {
        let written = |n: usize| {
            let text = dir.join(format!("unfinished-{n}-{in_a_header}.antt"));
            common::write(&text, unfinished(n, in_a_header)).expect("written");
            text
        };
        // (nothing under a header with a hole in it is admitted)
        let status = if in_a_header { "1" } else { "0" };
        let texts = [written(2_000), written(32_000)];
        // (a text that is refused at its first lines also exits with 1, and takes no time)
        assert!(
            steps_counted(&texts[0]) >= 2_000,
            "antt counted fewer steps than the 2,000 declarations of {}: it did not go through them, so their time says nothing",
            texts[0].display()
        );
        let took = side_by_side(&[&texts[0], &texts[1]], 1, status);
        let (few, many) = (took[0], took[1]);
        let line = format!(
            "in a header: {in_a_header}; 2,000: {few:.2} s; 32,000: {many:.2} s; {:.1} times",
            many / few
        );
        println!("{line}");
        if many > GROWTH * few {
            wrong.push(line);
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        wrong.is_empty(),
        "[needs a calm machine] sixteen times as many unfinished declarations take over {GROWTH} times as long: is the whole file read for each?\n{}",
        wrong.join("\n")
    );
}

/// How many times as long sixteen times as many may take.
const GROWTH: f64 = 28.0;

/// A vector literal of `n` elements, whose lengths are left to antt: a chain of `n` solutions, each of which names the next. `under_a_variable`: on the
/// right of `a w =`, so that each blank is made over `w`, which no solution names.
fn literal(n: usize, under_a_variable: bool) -> String {
    let (ty, left) = match under_a_variable {
        true => ("ℕ → One", "a w"),
        false => ("One", "a"),
    };
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata One : Type 0 where\n  one : One\n\n\
         data Vec : ℕ → Type 0 where\n  nil : Vec zero\n  cons : {{n : ℕ}} → ℕ → Vec n → Vec (suc n)\n\n\
         len : {{n : ℕ}} → Vec n → One\nlen _ = one\n\na : {ty}\n{left} = len {}nil{}\n",
        "(cons zero ".repeat(n),
        ")".repeat(n)
    )
}

/// How many times as long the literal may take under a variable.
const UNDER_A_VARIABLE: f64 = 1.8;

/// What is done once for each solution must not go through all the solutions before it. Under a variable that it does not name, each solution is cut to
/// its support when it is recorded, and gets a twin; with no variable in scope there is nothing to cut. So the two
/// texts differ by 8,000 cuts and little else. A cut leaves the twins folded in the type, by a set that is
/// kept as they are made. A first form put that set together for each cut: no step counts that.
///
/// Measured one text at a time, on a busy box: the code as it is, 0.86 s with no variable and 0.90 s under one; with the set put together for each cut, 0.89 s and
/// 2.47 s, and the test failed.
#[test]
fn a_long_literal_takes_about_as_long_under_a_variable_that_it_does_not_name() {
    let dir = std::env::temp_dir().join(format!(
        "antt-time-follows-steps-literal-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    let written = |under_a_variable: bool| {
        let text = dir.join(format!("literal-{under_a_variable}.antt"));
        common::write(&text, literal(8_000, under_a_variable)).expect("written");
        text
    };
    let took = side_by_side(&[&written(false), &written(true)], 3, "0");
    let (bare, under) = (took[0], took[1]);
    let _ = std::fs::remove_dir_all(&dir);
    println!("with no variable: {bare:.2} s; under one: {under:.2} s");
    assert!(
        under <= UNDER_A_VARIABLE * bare,
        "[needs a calm machine] a literal of 8,000 elements takes {bare:.2} s with no variable in scope and {under:.2} s under one that it does not name: does each cut go through all the solutions before it?"
    );
}

/// A function of `n` clauses, one for each constructor of a type. On the right of each stands a nest of four calls of a lemma whose implicit
/// arguments' types name earlier implicits (`shared_solutions_cost.rs` has the shape), so each clause's question has solutions to share.
fn clauses_with_a_nest_each(n: usize) -> String {
    let of_each = |line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Tag : ℕ → Type 0 where\n  tag : (n : ℕ) → Tag n\n\n\
         data One : Type 0 where\n  one : One\n\n\
         data Way : (n : ℕ) → Tag n → Type 0 where\n  base : Way zero (tag zero)\n  \
         more : (n : ℕ) (t : Tag n) → Way n t → (k : ℕ) (u : Tag k) → Way k u\n\n\
         done : {{n : ℕ}} {{t : Tag n}} → Way n t → One\ndone _ = one\n\n\
         mod _ {{n : ℕ}} {{t : Tag n}} (w : Way n t) where\n  up : ℕ\n  up = suc n\n\n  \
         upt : Tag up\n  upt = tag up\n\n  step : Way up upt\n  step = more n t w up upt\n\n\
         data E : Type 0 where\n{}\na : E → One\n{}",
        of_each(&|i| format!("  c{i} : E\n")),
        of_each(&|i| format!("a c{i} = done (step (step (step (step base))))\n")),
    )
}

/// What is done once for each clause's question must not go through all that the declaration has on record. Each clause is stated as a question
/// for the kernel, and the solutions worth sharing in it are planned as its own definitions, beside
/// one compiled case on record for each clause. A first form counted references from everything on record: no step counts that.
///
/// Measured one text at a time, on a busy box: the code as it is, 257 ns with 100 clauses and 466 ns with 800. By a script, on release
/// builds: 266 ns and 485 ns; with references read from everything on record, 335 ns and 1,195 ns, 3.6 times.
#[test]
fn a_function_of_many_clauses_takes_about_as_long_for_a_step_as_one_of_few() {
    let dir = std::env::temp_dir().join(format!(
        "antt-time-follows-steps-clauses-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    let written = |n: usize| {
        let text = dir.join(format!("clauses-{n}.antt"));
        common::write(&text, clauses_with_a_nest_each(n)).expect("written");
        text
    };
    let texts = [written(100), written(800)];
    let steps = [steps_counted(&texts[0]), steps_counted(&texts[1])];
    let took = side_by_side(&[&texts[0], &texts[1]], 3, "0");
    let a_step_took = |k: usize| took[k] * 1e9 / steps[k] as f64;
    let (few, many) = (a_step_took(0), a_step_took(1));
    let _ = std::fs::remove_dir_all(&dir);
    println!("a step takes {few:.0} ns with 100 clauses and {many:.0} ns with 800");
    assert!(
        many <= MOST * few,
        "[needs a calm machine] a step takes {few:.0} ns in a function of 100 clauses and {many:.0} ns in one of 800: does each clause's question go through all that is on record?"
    );
}

/// A match on two values of a type of `n` constructors. Its last clause stands for n² − n cases, and each has blanks of its own.
fn a_match_on_two_values(n: usize) -> String {
    let of_each = |line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    format!(
        "data E : Type 0 where\n{}\nsame {{ℓ}} : {{A : Type ℓ}} {{a : A}} → Id A a a\nsame = refl\n\n\
         f : (a b : E) → Id E a a\n{}f _ _ = same\n",
        of_each(&|i| format!("  c{i} : E\n")),
        of_each(&|i| format!("f c{i} c{i} = same\n")),
    )
}

/// What is done at the end of a case whose blanks are solved must not go through all the metavariables of the declaration.
///
/// Measured on debug builds: the code as it is, 524 ns with 900 cases and 448 ns with 8,100; with those walks, 2,014 ns and 9,568 ns.
#[test]
fn a_match_of_many_cases_with_blanks_takes_about_as_long_for_a_step_as_one_of_few() {
    let dir = std::env::temp_dir().join(format!(
        "antt-time-follows-steps-cases-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    let written = |n: usize| {
        let text = dir.join(format!("cases-{n}.antt"));
        common::write(&text, a_match_on_two_values(n)).expect("written");
        text
    };
    let texts = [written(30), written(90)];
    let steps = [steps_counted(&texts[0]), steps_counted(&texts[1])];
    let took = side_by_side(&[&texts[0], &texts[1]], 3, "0");
    let a_step_took = |k: usize| took[k] * 1e9 / steps[k] as f64;
    let (few, many) = (a_step_took(0), a_step_took(1));
    let _ = std::fs::remove_dir_all(&dir);
    println!("a step takes {few:.0} ns with 900 cases and {many:.0} ns with 8,100");
    assert!(
        many <= MOST * few,
        "[needs a calm machine] a step takes {few:.0} ns in a match of 900 cases and {many:.0} ns in one of 8,100: does the end of each case go through all the metavariables?"
    );
}

/// `blanks` calls, one inside the other, each with a blank, under `binders` variables that nothing names.
fn blanks_under_binders(blanks: usize, binders: usize) -> String {
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nidf : {{B : Type 0}} → B → B\nidf b = b\n\nt : {}ℕ\nt {}= {}zero{}\n",
        "ℕ → ".repeat(binders),
        (0..binders).map(|k| format!("a{k} ")).collect::<String>(),
        "idf {B = _} (".repeat(blanks),
        ")".repeat(blanks)
    )
}

/// How many times as long the text with the blanks may take.
const UNDER_MANY_BINDERS: f64 = 2.0;

/// A blank takes no time by the variables in scope: under 4,000 binders, 1,600 blanks add less than the binders take.
#[test]
fn blanks_under_many_binders_take_no_longer_than_the_binders() {
    let dir = std::env::temp_dir().join(format!(
        "antt-time-follows-steps-binders-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    let written = |blanks: usize, binders: usize| {
        let text = dir.join(format!("blanks-{blanks}.antt"));
        common::write(&text, blanks_under_binders(blanks, binders)).expect("written");
        text
    };
    let took = side_by_side(&[&written(0, 4_000), &written(1_600, 4_000)], 3, "0");
    let (few, many) = (took[0], took[1]);
    let _ = std::fs::remove_dir_all(&dir);
    println!("under 4,000 binders: no blank {few:.2} s; 1,600 blanks {many:.2} s");
    assert!(
        many <= UNDER_MANY_BINDERS * few,
        "[needs a calm machine] under 4,000 binders no blank takes {few:.2} s, and 1,600 take {many:.2} s: does each go through the context?"
    );
}

/// `goals` refusals, each at a type that goes through `rows` elements of a list. `gathers`: it gathers those of an unknown list, so that the last case names them all. Otherwise it looks
/// an unknown position up in a computed list. (`At` unfolds in the normal form alone, so the report shows that there is one.)
fn refusals_beside_a_list(goals: usize, rows: usize, gathers: bool) -> String {
    let call = match gathers {
        true => format!("taken {rows} nil xs"),
        false => format!("cons (get (zeros {rows}) k) nil"),
    };
    let goal = |n| {
        format!(
            "t{n} : (P : List → Type 0) (k : ℕ) (xs : List) → At P ({call})\nt{n} P k xs = assumption\n\n"
        )
    };
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata List : Type 0 where\n  nil : List\n  cons : ℕ → List → List\n\n\
         abbrev At : (List → Type 0) → List → Type 0\nAt P xs = P xs\n\n\
         abbrev zeros : ℕ → List\nzeros zero = nil\nzeros (suc n) = cons zero (zeros n)\n\n\
         abbrev get : List → ℕ → ℕ\nget nil i = zero\nget (cons x xs) zero = x\nget (cons x xs) (suc i) = get xs i\n\n\
         abbrev taken : ℕ → List → List → List\ntaken zero so_far xs = so_far\ntaken (suc n) so_far nil = nil\ntaken (suc n) so_far (cons x xs) = taken n (cons x so_far) xs\n\n{}",
        (0..goals).map(goal).collect::<String>()
    )
}

/// How many times as long one refusal may take as sixteen beside lists a sixteenth as long.
const BESIDE_A_LONG_LIST: f64 = 2.5;

/// The refusal tells the goal's normal form, an `elim` inside an `elim` for each row. The print asks of each whether its case uses the induction hypothesis. A walk over all
/// that lies below takes the square, and no step counts that.
///
/// Measured on a busy box, the sixteen and the one: the code as it is, 0.59 s and 0.67 s, and 0.72 s and 0.77 s where it gathers; with the walk, 0.76 s and 5.29 s, and 0.92 s and 7.71 s.
#[test]
fn one_refusal_beside_a_long_list_takes_about_as_long_as_many_beside_short_ones() {
    let dir = std::env::temp_dir().join(format!(
        "antt-time-follows-steps-list-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    for gathers in [false, true] {
        let written = |goals: usize, rows: usize| {
            let text = dir.join(format!("list-{rows}-{gathers}.antt"));
            common::write(&text, refusals_beside_a_list(goals, rows, gathers)).expect("written");
            text
        };
        let (many, one) = (written(16, 200), written(1, 3_200));
        let said = (Command::new(common::antt_program()).args(["report", "--no-cache"]))
            .arg(&one)
            .output()
            .expect("antt runs");
        let doc: serde_json::Value = serde_json::from_slice(&said.stdout).expect("a report");
        let all = doc["declarations"].as_array().expect("declarations");
        let told = all[all.len() - 1]["errors"][0]["related"].as_array();
        assert!(
            (told.into_iter().flatten()).any(|it| it["normal"].is_string()),
            "the refusal beside 3,200 rows tells no normal form, so its time says nothing of the print (gathers: {gathers})"
        );
        let took = side_by_side(&[&many, &one], 3, "1");
        let (short, long) = (took[0], took[1]);
        println!("16 refusals beside 200 rows: {short:.2} s; one beside 3,200: {long:.2} s");
        assert!(
            long <= BESIDE_A_LONG_LIST * short,
            "[needs a calm machine] 16 refusals beside 200 rows take {short:.2} s, and one beside 3,200 takes {long:.2} s (gathers: {gathers}): does the print walk the rest of the term at each `elim`?"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// `goals` refusals of `assumption`, each at `app xs (app xs …)`, `deep` calls that are stuck on the variable `xs`.
fn refusals_at_nested_calls(goals: usize, deep: usize) -> String {
    let goal = |n| {
        format!(
            "t{n} : (P : List → Type 0) (xs : List) → At P (appr {deep} xs)\nt{n} P xs = assumption\n\n"
        )
    };
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata List : Type 0 where\n  nil : List\n  cons : ℕ → List → List\n\n\
         abbrev At : (List → Type 0) → List → Type 0\nAt P xs = P xs\n\n\
         abbrev app : List → List → List\napp nil ys = ys\napp (cons x xs) ys = cons x (app xs ys)\n\n\
         abbrev appr : ℕ → List → List\nappr zero xs = xs\nappr (suc n) xs = app xs (appr n xs)\n\n{}",
        (0..goals).map(goal).collect::<String>()
    )
}

/// The refusal tells the normal form of what is left. Printing each stuck call again, for a note that only a hole shows, takes many times longer, and so does
/// a walk of each call to record what it names.
#[test]
fn one_refusal_at_many_nested_calls_takes_about_as_long_as_many_at_few() {
    let dir = std::env::temp_dir().join(format!(
        "antt-time-follows-steps-nested-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a directory");
    common::scratch_project(&dir);
    let written = |goals: usize, deep: usize| {
        let text = dir.join(format!("nested-{deep}.antt"));
        common::write(&text, refusals_at_nested_calls(goals, deep)).expect("written");
        text
    };
    let (many, one) = (written(8, 150), written(1, 2_400));
    let said = (Command::new(common::antt_program()).args(["report", "--no-cache"]))
        .arg(&one)
        .output()
        .expect("antt runs");
    let doc: serde_json::Value = serde_json::from_slice(&said.stdout).expect("a report");
    let all = doc["declarations"].as_array().expect("declarations");
    let told = all[all.len() - 1]["errors"][0]["related"].as_array();
    assert!(
        (told.into_iter().flatten()).any(|it| it["normal"].is_string()),
        "the refusal at 2,400 calls tells no normal form, so its time says nothing of the print"
    );
    let took = side_by_side_over(&[&many, &one], 2, "1", true);
    let (few, deep) = (took[0], took[1]);
    println!("8 refusals at 150 calls: {few:.2} s; one at 2,400: {deep:.2} s");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        deep <= MOST * few,
        "[needs a calm machine] 8 refusals at 150 calls take {few:.2} s, and one at 2,400 takes {deep:.2} s: is each stuck call printed or walked again?"
    );
}

/// Each path is refused in the first reading, while its module is still to be fetched. No such refusal is to go through the whole file.
#[test]
fn many_whole_paths_take_time_in_proportion_to_their_number() {
    let dir = std::env::temp_dir().join(format!(
        "antt-time-follows-steps-paths-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(dir.join("src")).expect("a directory");
    common::lay_project(&dir, r#"{"name": "top", "mounts": {"a-b": "low"}}"#);
    let low = "pub data T : Type 0 where\n  t : T\n";
    common::write(dir.join("low/Lib.antt"), low).expect("written");
    let written = |paths: usize| {
        let one = |n| format!("f{n} : a-b.T → (A : Type 0) → A → A\nf{n} u A x = x\n\n");
        let text = dir.join(format!("src/P{paths}.antt"));
        common::write(&text, (0..paths).map(one).collect::<String>()).expect("written");
        text
    };
    let took = side_by_side(&[&written(500), &written(4_000)], 2, "0");
    let (few, many) = (took[0], took[1]);
    println!("500 paths: {few:.2} s; 4,000: {many:.2} s");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        many <= MOST * 8.0 * few,
        "[needs a calm machine] 500 paths take {few:.2} s, and 4,000 take {many:.2} s: is the file gone through for each?"
    );
}
