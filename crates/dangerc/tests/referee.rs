//! `rustc` judges what each part of Danger takes the same text to mean: the interpreter, the compiled
//! checker and the prover. Each case is a function with some inputs. Rust runs it, and a model then
//! claims the result that Rust gave, and that the result is another.
//!
//! `DANGER_REFEREE_CASES` and `DANGER_REFEREE_SEED` widen the search.

#[path = "support/programs.rs"]
#[allow(dead_code)]
mod programs;
#[path = "support/typed_cases.rs"]
mod typed_cases;

use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

use programs::Rng;
use typed_cases::{case, Case, Out, ROWS, TYPES};

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let dir = std::env::temp_dir().join(format!("danger-referee-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Dir(dir)
    }

    fn danger(&self, args: &[&str]) -> Command {
        let mut out = Command::new(env!("CARGO_BIN_EXE_danger"));
        out.args(args).current_dir(&self.0).env("DANGER_TARGET_DIR", self.0.join("t"));
        out
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn setting(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

const ALLOW: &str = "#![allow(warnings, arithmetic_overflow, unconditional_panic, overflowing_literals)]\n";

fn built(dir: &Dir, name: &str, source: &str) -> Result<String, String> {
    let (rs, bin) = (dir.0.join(format!("{name}.rs")), dir.0.join(name));
    std::fs::write(&rs, source).unwrap();
    let out = Command::new("rustc")
        .args(["--edition", "2021", "-Coverflow-checks=on", "-Cdebuginfo=0", "--error-format=short", "-o"])
        .arg(&bin)
        .arg(&rs)
        .output()
        .unwrap();
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    let out = Command::new(&bin).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    Ok(String::from_utf8(out.stdout).unwrap())
}

/// What Rust makes of each row of each case. A case that `rustc` refuses is left out.
fn judged(dir: &Dir, cases: Vec<Case>) -> Vec<(Case, Vec<Out>)> {
    let mut live = cases;
    for _ in 0..8 {
        // One case a line, so that the line of an error names its case.
        let mut source = ALLOW.to_owned();
        for (k, case) in live.iter().enumerate() {
            let rows: Vec<String> = case.rows.iter().map(|[a, b]| format!("({a}, {b})")).collect();
            let (ty, call) = (case.output, format!("f{k}(std::hint::black_box(a), std::hint::black_box(b))"));
            let shown = format!("if r == {ty}::MIN {{ \"{ty}::MIN\".to_owned() }} else if r < (0 as {ty}) {{ format!(\"({{r}}{ty})\") }} else {{ format!(\"{{r}}{ty}\") }}");
            writeln!(source, "{} fn g{k}(i: usize) -> String {{ let (a, b): ({}, {}) = [{}][i]; let r = {call}; {shown} }}", case.function.replace("NAME", &format!("f{k}")), case.inputs[0], case.inputs[1], rows.join(", ")).unwrap();
        }
        let all: Vec<String> = (0..live.len()).map(|k| format!("g{k}")).collect();
        write!(
            source,
            "fn main() {{ std::panic::set_hook(Box::new(|_| {{}})); let all: &[fn(usize) -> String] = &[{}]; for g in all {{ for i in 0..{ROWS} {{ match std::panic::catch_unwind(|| g(i)) {{ Ok(s) => println!(\"{{s}}\"), Err(e) => {{ let m = e.downcast_ref::<String>().cloned().or(e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default(); println!(\"{{}}\", if m.contains(\"with overflow\") {{ \"overflow\" }} else {{ \"panic\" }}); }} }} }} }} }}",
            all.join(", ")
        )
        .unwrap();
        match built(dir, "rows", &source) {
            Ok(text) => {
                let outs: Vec<Out> = text
                    .lines()
                    .map(|l| match l {
                        "overflow" => Out::Overflow,
                        "panic" => Out::Panic,
                        value => Out::Value(value.to_owned()),
                    })
                    .collect();
                assert_eq!(outs.len(), live.len() * ROWS);
                return live.into_iter().zip(outs.chunks(ROWS).map(<[Out]>::to_vec)).collect();
            }
            Err(errors) => {
                let bad: std::collections::BTreeSet<usize> = errors.lines().filter(|l| l.contains(": error")).filter_map(|l| l.split(".rs:").nth(1)?.split(':').next()?.parse::<usize>().ok()).collect();
                assert!(!bad.is_empty(), "{errors}");
                let mut line = 1;
                live.retain(|_| {
                    line += 1;
                    !bad.contains(&line)
                });
            }
        }
    }
    panic!("rustc went on finding errors");
}

/// One case as part of a model: which rows it runs, and what it claims of them.
struct Asked<'c> {
    case: &'c Case,
    rows: Vec<(usize, Out)>,
}

/// The process picks a row and stores 1 in `sK` if case `K` gives there what Rust does, and else 2.
/// So `rightK` holds, and `wrongK` is broken. All of it is one function of the row, which the prover
/// follows without a lemma about the locals of the process.
fn model(asked: &[Asked<'_>]) -> String {
    let (mut head, mut body, mut claims) = (String::new(), String::new(), String::new());
    for (k, Asked { case, rows }) in asked.iter().enumerate() {
        let table = |of: &dyn Fn(&(usize, Out)) -> String| {
            let (last, first) = rows.split_last().unwrap();
            let mut out = String::new();
            for (at, row) in first.iter().enumerate() {
                write!(out, "if i == {at} {{ {} }} else ", of(row)).unwrap();
            }
            if first.is_empty() { of(last) } else { format!("{out}{{ {} }}", of(last)) }
        };
        let want = |(_, out): &(usize, Out)| match out {
            Out::Value(v) => v.clone(),
            _ => format!("0{}", case.output),
        };
        write!(head, "{}\nshared s{k}: u8 = 0;\nfn t{k}(i: u8) -> u8 {{", case.function.replace("NAME", &format!("f{k}"))).unwrap();
        write!(head, " let a: {} = {};", case.inputs[0], table(&|r| case.rows[r.0][0].clone())).unwrap();
        write!(head, " let b: {} = {};", case.inputs[1], table(&|r| case.rows[r.0][1].clone())).unwrap();
        write!(head, " let w: {} = {};", case.output, table(&want)).unwrap();
        writeln!(head, " if f{k}(a, b) == w {{ 1 }} else {{ 2 }} }}").unwrap();
        writeln!(body, "    store s{k} = t{k}(i);").unwrap();
        writeln!(claims, "invariant right{k}: s{k} != 2;\ninvariant wrong{k}: s{k} != 1;").unwrap();
    }
    format!("{head}proc p {{\n    let i: u8 = choose(0..{ROWS});\n{body}}}\n{claims}")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Said {
    Holds,
    Broken,
    Open,
}

/// What an engine says of a claim, or why it does not take the model.
type Answers = Result<Box<dyn Fn(&str) -> Said>, String>;

fn interpreted(dir: &Dir, file: &str) -> Answers {
    let out = dir.danger(&["emit", file]).output().unwrap();
    if !out.status.success() {
        return Err(format!("emit: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)));
    }
    let made = String::from_utf8(out.stdout).unwrap().trim().lines().last().unwrap().to_owned() + "/src/check.rs";
    let out = dir.danger(&["interpret-check", &made, file.trim_end_matches(".dg"), ""]).output().unwrap();
    let (text, errors) = (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned());
    if out.status.code() == Some(3) || !text.contains("RESULT") {
        return Err(errors);
    }
    Ok(Box::new(move |claim| {
        let broken = match claim {
            "overflow" => text.contains("OVERFLOW in"),
            "panic" => text.contains("ASSERTION FAILED in"),
            _ => text.contains(&format!("INVARIANT VIOLATED: `{claim}`")),
        };
        if broken { Said::Broken } else { Said::Holds }
    }))
}

/// The value of the string field `name` in `text`, which starts inside an object.
fn field<'t>(text: &'t str, name: &str) -> Option<&'t str> {
    text.split(&format!("\"{name}\":\"")).nth(1)?.split('"').next()
}

fn compiled(dir: &Dir, file: &str) -> Answers {
    let out = dir.danger(&["check", file, "--json"]).env("DANGER_CHECKER", "compiled").output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    if !text.contains("\"claims\":[{") {
        return Err(text + &String::from_utf8_lossy(&out.stderr));
    }
    Ok(Box::new(move |claim| {
        let status = text.split("{\"id\":\"").skip(1).find(|c| c.starts_with(&format!("{claim}\""))).and_then(|c| field(c, "status"));
        match status {
            Some("broken") => Said::Broken,
            Some("checked") => Said::Holds,
            _ => Said::Open,
        }
    }))
}

fn proved(dir: &Dir, file: &str) -> Answers {
    let out = dir.danger(&["prove", file, "--fresh", "--json", "--timeout", "20"]).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    if !text.contains("\"findings\":[{") {
        return Err(text + &String::from_utf8_lossy(&out.stderr));
    }
    if let Some(message) = text.split("\"message\":\"").find(|m| m.contains("the prover cannot read that line")) {
        return Err(message.split("\\u000a").next().unwrap().to_owned());
    }
    Ok(Box::new(move |claim| {
        let Some(found) = text.split("{\"severity\":\"").skip(1).find(|f| f.contains(&format!("\"claim\":\"{claim}\""))) else { return Said::Open };
        let message = field(found, "message").unwrap_or_default();
        if found.starts_with("pass") && message.contains("proved for runs of every length") {
            Said::Holds
        } else if message.contains("a run reaches") {
            Said::Broken
        } else {
            if std::env::var_os("DANGER_REFEREE_SHOW").is_some() {
                println!("open: {}", message.chars().take(400).collect::<String>());
            }
            Said::Open
        }
    }))
}

#[derive(Default, Debug)]
struct Count {
    asked: usize,
    refused: usize,
    open: usize,
}

/// Holds an engine to what Rust gave, and returns each claim on which they differ.
fn held(name: &str, answers: &Answers, asked: &[Asked<'_>], count: &mut Count) -> Vec<String> {
    count.asked += asked.len();
    let said = match answers {
        Ok(said) => said,
        Err(why) => {
            count.refused += asked.len();
            if std::env::var_os("DANGER_REFEREE_SHOW").is_some() {
                println!("{name} refuses: {}\n{}", why.trim().lines().last().unwrap_or_default(), asked[0].case.function);
            }
            return Vec::new();
        }
    };
    let mut wrong = Vec::new();
    for (k, Asked { case, rows }) in asked.iter().enumerate() {
        for (claim, holds) in [(format!("right{k}"), true), (format!("wrong{k}"), false)] {
            match said(&claim) {
                Said::Open => count.open += 1,
                said if (said == Said::Holds) != holds => wrong.push(format!("{name} says {said:?} of `{claim}`\n{}\nrows {:?}\nRust gives {rows:?}", case.function, case.rows)),
                _ => {}
            }
        }
    }
    wrong
}

type Engine = fn(&Dir, &str) -> Answers;

/// Asks `engine` about all of `asked` in one model, and where it does not take that about each alone.
fn ask(dir: &Dir, (name, engine): (&str, Engine), asked: Vec<Asked<'_>>, count: &mut Count) -> Vec<String> {
    std::fs::write(dir.0.join("m.dg"), model(&asked)).unwrap();
    let answers = engine(dir, "m.dg");
    if answers.is_ok() || asked.len() == 1 {
        return held(name, &answers, &asked, count);
    }
    asked.into_iter().flat_map(|one| ask(dir, (name, engine), vec![one], count)).collect()
}

const ENGINES: [(&str, Engine); 3] = [("the interpreter", interpreted), ("the compiled checker", compiled), ("the prover", proved)];

#[test]
fn every_part_gives_what_rust_gives() {
    let (wanted, seed) = (setting("DANGER_REFEREE_CASES", 240), setting("DANGER_REFEREE_SEED", 1));
    let dir = Dir::new("random");
    let mut rng = Rng::new(seed as u64);
    let cases = judged(&dir, (0..wanted).map(|k| case(&mut rng, k % 2 == 0)).collect());
    assert!(cases.len() * 10 >= wanted * 7, "rustc takes only {} of {wanted} cases", cases.len());

    let (mut wrong, mut stops) = (Vec::new(), 0);
    let mut counts = [Count::default(), Count::default(), Count::default()];
    let fine: Vec<(&Case, Vec<(usize, Out)>)> = cases
        .iter()
        .map(|(case, outs)| (case, outs.iter().cloned().enumerate().filter(|(_, o)| matches!(o, Out::Value(_))).collect::<Vec<_>>()))
        .filter(|(_, rows)| !rows.is_empty())
        .collect();
    std::thread::scope(|scope| {
        let fine = &fine;
        let runs: Vec<_> = ENGINES
            .into_iter()
            .map(|engine| {
                scope.spawn(move || {
                    let (dir, mut count, mut wrong) = (Dir::new(&engine.0.replace(' ', "-")), Count::default(), Vec::new());
                    // A large model costs the compiled checker no more, and keeps the prover from settling anything.
                    for group in fine.chunks(if engine.0 == ENGINES[1].0 { 24 } else { 3 }) {
                        let asked = group.iter().map(|(case, rows)| Asked { case, rows: rows.clone() }).collect();
                        wrong.extend(ask(&dir, engine, asked, &mut count));
                    }
                    (count, wrong)
                })
            })
            .collect();
        for (k, run) in runs.into_iter().enumerate() {
            let (count, found) = run.join().unwrap();
            counts[k] = count;
            wrong.extend(found);
        }
    });
    let values = fine.iter().map(|f| f.1.len()).sum::<usize>();

    // Where Rust stops, so must each part. One row to a model, as nothing runs after it.
    for (n, (case, outs)) in cases.iter().enumerate() {
        let Some((row, out)) = outs.iter().cloned().enumerate().find(|(_, o)| !matches!(o, Out::Value(_))) else { continue };
        stops += 1;
        std::fs::write(dir.0.join("m.dg"), model(&[Asked { case, rows: vec![(row, out.clone())] }])).unwrap();
        for (name, engine) in ENGINES {
            if name == ENGINES[1].0 && n % 8 != 0 {
                continue;
            }
            let Ok(said) = engine(&dir, "m.dg") else { continue };
            let of = if out == Out::Overflow { "overflow" } else { "panic" };
            if said(of) == Said::Holds {
                wrong.push(format!("{name} finds no {of}\n{}\nrow {:?}", case.function, case.rows[row]));
            }
        }
    }
    println!("{} cases, {values} values, {stops} that stop, {counts:?}", cases.len());
    assert!(wrong.is_empty(), "{} differ from Rust:\n\n{}", wrong.len(), wrong.join("\n\n"));
    // A referee that is not asked, or not answered, finds nothing.
    assert!(values >= wanted && stops * 20 >= wanted, "{values} values and {stops} stops are too few");
    for (count, part) in counts.iter().zip([4, 20, 5]) {
        assert!(count.refused * part <= count.asked, "too many cases refused: {counts:?}");
        assert!(count.open * 4 <= count.asked, "too many claims left open: {counts:?}");
    }
}

/// Every pair of 8-bit numbers under every operator: a digest of the results, which Rust gives too.
#[test]
fn every_pair_of_small_numbers_gives_what_rust_gives() {
    let dir = Dir::new("pairs");
    let (mut functions, mut names) = (String::new(), Vec::new());
    for ty in ["u8", "i8"] {
        let least = if ty == "i8" { "b == -1 && a == i8::MIN" } else { "false" };
        let plain = ["a & b", "a | b", "a ^ b", "!a ^ b", "a.wrapping_add(b)", "a.wrapping_sub(b)", "a.wrapping_mul(b)", "a.saturating_add(b)", "a.saturating_sub(b)", "a.saturating_mul(b)", "a.min(b)", "a.max(b)"];
        let mut all: Vec<String> = plain.iter().map(|e| (*e).to_owned()).collect();
        all.extend(["add", "sub", "mul", "div", "rem"].map(|op| format!("a.checked_{op}(b).unwrap_or(77)")));
        all.extend(["/", "%"].map(|op| format!("if b == 0 || {least} {{ 77 }} else {{ a {op} b }}")));
        all.extend(["<<", ">>"].map(|op| format!("a {op} (b & 7)")));
        all.extend(["<", "<=", "==", ">"].map(|op| format!("if a {op} b {{ 1 }} else {{ 0 }}")));
        for (k, e) in all.iter().enumerate() {
            let name = format!("{ty}_{k}");
            writeln!(functions, "fn {name}() -> u64 {{ let mut h: u64 = 7; for i in 0..=255u8 {{ for j in 0..=255u8 {{ let a: {ty} = i as {ty}; let b: {ty} = j as {ty}; let r: {ty} = {e}; h = h.wrapping_mul(1099511628211) ^ (r as u64); }} }} h }}").unwrap();
            names.push((name, e.clone()));
        }
    }
    let shown: String = names.iter().map(|(n, _)| format!("println!(\"{{}}\", {n}());")).collect();
    let digests = built(&dir, "pairs", &format!("{ALLOW}{functions}fn main() {{ {shown} }}")).unwrap();
    let mut model = functions;
    for (k, digest) in digests.lines().enumerate() {
        write!(model, "shared s{k}: u8 = 0;\nproc p{k} {{ store s{k} = if {}() == {digest}u64 {{ 1 }} else {{ 2 }}; }}\ninvariant right{k}: s{k} != 2;\ninvariant wrong{k}: s{k} != 1;\n", names[k].0).unwrap();
    }
    // One process after another, or the processes would be searched in every order.
    let mut body = String::from("proc p {\n");
    let mut kept = String::new();
    for line in model.lines() {
        match line.split_once("{ store ").filter(|_| line.starts_with("proc ")) {
            Some((_, store)) => writeln!(body, "    store {}", store.trim_end_matches(" }")).unwrap(),
            None => writeln!(kept, "{line}").unwrap(),
        }
    }
    std::fs::write(dir.0.join("m.dg"), format!("{kept}{body}}}\n")).unwrap();
    for (part, engine) in &ENGINES[..2] {
        let said = engine(&dir, "m.dg").unwrap_or_else(|why| panic!("{part} refuses: {why}"));
        for (k, (name, e)) in names.iter().enumerate() {
            assert_eq!((said(&format!("right{k}")), said(&format!("wrong{k}"))), (Said::Holds, Said::Broken), "{part} on {name}: {e}");
        }
    }
    assert!(names.len() == 2 * 25 && TYPES.len() == 12);
}
