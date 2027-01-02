//! What a check or a build reuses or leaves out to be quick, through the real command.

#[path = "support/start.rs"]
mod start;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str, source: &str) -> Dir {
        let dir = std::env::temp_dir().join(format!("danger-tiers-{name}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("m.dg"), source).unwrap();
        Dir(dir)
    }

    fn run(&self, args: &[&str]) -> (i32, String) {
        self.ran(&mut start::danger(), args)
    }

    /// With a runtime library of its own.
    fn run_apart(&self, args: &[&str]) -> (i32, String) {
        self.ran(start::danger().env("DANGER_SHARED_DIR", self.0.join("cache/shared")), args)
    }

    fn ran(&self, danger: &mut Command, args: &[&str]) -> (i32, String) {
        let out = danger.current_dir(&self.0).env("DANGER_TARGET_DIR", self.0.join("cache")).args(args).output().unwrap();
        (out.status.code().unwrap(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    }

    fn built(&self, profile: &str) -> bool {
        built(&self.0.join("cache"), profile)
    }
}

/// Whether a checker was built in this target directory with this profile.
fn built(target: &Path, profile: &str) -> bool {
    fs::read_dir(target.join("danger-build").join(profile)).is_ok_and(|all| all.flatten().any(|f| f.file_name().to_string_lossy().contains("-check")))
}

impl Drop for Dir {
    fn drop(&mut self) {
        fn clear(dir: &Path) {
            for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
                if entry.file_type().is_ok_and(|t| t.is_dir()) { clear(&entry.path()) } else { let _ = fs::remove_file(entry.path()); }
            }
            let _ = fs::remove_dir(dir);
        }
        clear(&self.0);
    }
}

const DAMAGED: &str = "not a library";

/// Where the tests share what is named by its content.
fn shared() -> PathBuf {
    std::env::var_os("DANGER_SHARED_DIR").filter(|d| !d.is_empty()).map_or_else(|| Path::new(env!("CARGO_TARGET_TMPDIR")).join("shared"), PathBuf::from)
}

fn counters(to: u32) -> String {
    let count = |name: &str| format!("shared {name}: u32 = 0;\nproc count_{name} {{ loop {{ let was: u32 = fetch {name} += 1; if was == {} {{ break; }} }} }}\n", to - 1);
    format!("{}{}invariant bounded: a <= {to} && b <= {to};\n", count("a"), count("b"))
}

fn states(text: &str) -> usize {
    text.lines().find_map(|l| l.strip_prefix("explored ")?.split(' ').next()?.parse().ok()).unwrap_or_else(|| panic!("{text}"))
}

#[test]
fn a_small_model_never_waits_for_the_optimizer() {
    let dir = Dir::new("small", &counters(3));
    let (code, text) = dir.run(&["check", "m.dg"]);
    assert_eq!(code, 0, "{text}");
    assert!(!dir.built("fast"), "{text}");
}

/// The same file, not an equal one, so that the second directory cannot have compiled it.
#[cfg(unix)]
#[test]
fn a_checker_is_compiled_once_for_all_directories_that_share() {
    use std::os::unix::fs::MetadataExt as _;
    let shared = shared();
    let source = counters(4);
    let (one, two) = (Dir::new("one", &source), Dir::new("two", &source));
    let check = |dir: &Dir| dir.ran(start::danger().env("DANGER_SHARED_DIR", &shared).env("DANGER_CHECKER", "compiled"), &["check", "m.dg", "--json"]);
    let files = |dir: &Dir| -> Vec<u64> {
        let all = fs::read_dir(dir.0.join("cache/danger-build/quick")).unwrap().flatten();
        all.filter(|f| f.file_name().to_string_lossy().contains("-check")).map(|f| f.metadata().unwrap().ino()).collect()
    };
    let (first, second) = (check(&one), check(&two));
    assert_eq!((first.0, second.0), (0, 0), "{first:?} {second:?}");
    assert!(files(&one).len() == 1 && files(&one) == files(&two), "{first:?} {second:?}");
    fs::write(two.0.join("m.dg"), source.replace("a <= 4", "a <= 3")).unwrap();
    let changed = check(&two);
    assert_eq!((changed.0, check(&one).0), (1, 0), "{changed:?}");
    assert!(files(&two).len() == 2 && files(&one).len() == 1, "{changed:?}");
}

#[test]
fn a_large_model_is_explored_to_its_end() {
    let dir = Dir::new("large", &counters(600));
    let (code, text) = dir.run(&["check", "m.dg"]);
    assert_eq!(code, 0, "{text}");
    assert_eq!(states(&text), 362_404, "{text}");
    let (code, again) = dir.run(&["check", "m.dg"]);
    assert_eq!((code, states(&again)), (0, states(&text)), "{again}");
    let (code, text) = dir.run(&["check", "m.dg", "--max-states", "30"]);
    assert_eq!(code, 2, "{text}");
}

#[test]
fn a_search_past_a_failure_goes_as_far_whichever_checker_makes_it() {
    let source = counters(1000).replace("a <= 1000 && b <= 1000", "a + b <= 690");
    let dir = Dir::new("past", &source);
    let (code, text) = dir.run(&["check", "m.dg"]);
    assert_eq!(code, 1, "{text}");
    let far = "searched on past the failure to 479558 states";
    assert!(text.contains(far), "{text}");
    // This names the hint that a case takes long, after which only an optimized checker runs.
    let hints = |dir: &Path| fs::read_dir(dir).unwrap().flatten().map(|d| d.path()).filter(|d| d.join("src").is_dir()).collect::<Vec<_>>();
    for checker in hints(&dir.0.join("cache/danger")) {
        fs::write(checker.join("long----coarse"), "").unwrap();
    }
    fs::write(dir.0.join("m.dg"), format!("{source}\n")).unwrap();
    let (code, text) = dir.run(&["check", "m.dg", "--no-liveness"]);
    assert_eq!(code, 1, "{text}");
    assert!(dir.built("fast") && text.contains(far), "{text}");
}

#[test]
fn an_unchanged_program_is_not_compiled_again_and_a_changed_one_is() {
    let program = |word: &str| format!("shared n: u32 = 0;\nproc p {{ fetch n += 1; log!(\"{word}\"); }}\n");
    let dir = Dir::new("native", &program("one"));
    let said = "nothing changed since the last build";
    let first = dir.run(&["run", "m.dg", "--verbose"]);
    let second = dir.run(&["run", "m.dg", "--verbose"]);
    assert!(first.0 == 0 && first.1.contains("one") && !first.1.contains(said), "{first:?}");
    assert!(second.0 == 0 && second.1.contains("one") && second.1.contains(said), "{second:?}");
    fs::write(dir.0.join("m.dg"), program("two")).unwrap();
    let third = dir.run(&["run", "m.dg", "--verbose"]);
    assert!(third.0 == 0 && third.1.contains("two") && !third.1.contains(said), "{third:?}");
}

#[test]
fn a_program_is_optimized_once_it_has_run_long() {
    let dir = Dir::new("draft", "shared n: u32 = 0;\nproc p { std::thread::sleep(std::time::Duration::from_millis(1300)); fetch n += 1; }\n");
    let programs = || {
        let bin = dir.0.join("cache/danger-build/bin");
        let mut all: Vec<String> = fs::read_dir(bin).unwrap().flatten().flat_map(|d| fs::read_dir(d.path()).unwrap().flatten().map(|f| f.file_name().to_string_lossy().into_owned())).collect();
        all.sort();
        all
    };
    let first = dir.run(&["run", "m.dg"]);
    assert!(first.0 == 0 && programs().iter().all(|p| p.contains("-draft")), "{first:?} {:?}", programs());
    let second = dir.run(&["run", "m.dg"]);
    assert!(second.0 == 0 && programs().iter().any(|p| !p.contains("-draft")), "{second:?} {:?}", programs());
}

#[test]
fn an_unoptimized_program_still_stops_at_an_overflow() {
    let dir = Dir::new("overflow", "shared n: u8 = 255;\nproc p { let was: u8 = load n; store n = was + 1; }\n");
    let (code, text) = dir.run(&["run", "m.dg"]);
    assert!(code != 0 && text.contains("overflow"), "{text}");
}

/// Every example says the same of itself interpreted and compiled, and most are interpreted.
#[test]
fn an_interpreted_check_says_what_a_compiled_one_does() {
    let examples = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let names = ["peterson", "two_phase_commit", "alternating_bit", "bank", "quorum_ack", "s3_cleanup", "stale_generation", "fairness_probe", "even"];
    let mut interpreted = 0;
    for name in names {
        // No checker of this text was ever built, so none is there to be used again.
        let text = format!("{}\nconst RUN: u64 = {};\n", fs::read_to_string(examples.join(format!("{name}.dg"))).unwrap(), std::process::id());
        let dir = Dir::new(&format!("both-{name}"), &text);
        let check = |mode: &str, target: &str, how: &str| {
            let out = start::danger().current_dir(&dir.0).args(["check", "m.dg", mode]).env("DANGER_TARGET_DIR", dir.0.join(target)).env("DANGER_CHECKER", how).output().unwrap();
            (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned())
        };
        let modes = ["--no-symmetry", "--fine"];
        // Once a checker is built, it answers in every directory.
        let ours = modes.map(|mode| check(mode, "one", ""));
        assert_eq!(ours, modes.map(|mode| check(mode, "two", "compiled")), "{name}");
        assert!(built(&dir.0.join("two"), "quick"), "{name}");
        interpreted += usize::from(!built(&dir.0.join("one"), "quick"));
    }
    assert!(interpreted > names.len() / 2, "only {interpreted} were interpreted");
}

/// The interpreter runs this program to its end. Only rustc knows that a type or a borrow in it is wrong.
#[test]
fn a_program_that_rustc_refuses_is_not_passed_by_the_interpreter() {
    for body in ["let was: u32 = load n; let next: u64 = was; store n = next as u32;", "let mut all = vec![1u32]; let first = &all[0]; all.push(2); store n = *first;"] {
        let dir = Dir::new("refused", &format!("shared n: u32 = 0;\nproc p {{ {body} }}\ninvariant small: n <= 9;\n"));
        let (code, text) = dir.run(&["check", "m.dg"]);
        assert_eq!(code, 4, "{body}\n{text}");
        assert!(!text.contains("PASS"), "{body}\n{text}");
    }
}

#[test]
fn a_checker_follows_its_source_there_and_back() {
    let dir = Dir::new("back", "");
    let check = |last: u32| {
        fs::write(dir.0.join("m.dg"), counters(3).replace("a <= 3", &format!("a <= {last}"))).unwrap();
        dir.run(&["check", "m.dg"]).0
    };
    assert_eq!([check(3), check(2), check(3), check(2)], [0, 1, 0, 1]);
}

#[test]
fn a_model_that_is_interpreted_does_not_wait_for_the_runtime_library() {
    let dir = Dir::new("types", &counters(3));
    let library = |dir: &Dir| {
        let kept = fs::read_dir(dir.0.join("cache/shared")).unwrap().flatten().map(|f| f.path()).find(|f| f.file_name().unwrap().to_string_lossy().starts_with("runtime-")).unwrap();
        assert!(kept.join("libdanger_rt.rmeta").is_file(), "its types are known");
        kept.join("libdanger_rt.rlib").is_file()
    };
    let (code, text) = dir.run_apart(&["check", "m.dg"]);
    assert_eq!(code, 0, "{text}");
    assert!(!library(&dir), "{text}");
    let wrong = counters(3).replacen('{', "{ let _wrong: u64 = \"text\"; ", 1);
    fs::write(dir.0.join("m.dg"), wrong).unwrap();
    let (code, text) = dir.run_apart(&["check", "m.dg"]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("m.dg:") && text.contains("expected `u64`"), "{text}");
    assert!(!library(&dir), "a program that rustc refuses needs no library: {text}");
}

#[test]
fn a_damaged_runtime_library_is_built_again() {
    let dir = Dir::new("damaged", &counters(3));
    assert_eq!(dir.ran(start::danger().env("DANGER_CHECKER", "compiled"), &["check", "m.dg"]).0, 0);
    let libraries = |shared: &Path| -> Vec<PathBuf> {
        let named = |d: &fs::DirEntry| d.file_name().to_string_lossy().starts_with("runtime-");
        fs::read_dir(shared).unwrap().flatten().filter(named).map(|d| d.path().join("libdanger_rt.rlib")).collect()
    };
    let own = dir.0.join("cache/shared");
    for library in libraries(&shared()).into_iter().filter(|l| l.is_file()) {
        let damaged = own.join(library.parent().unwrap().file_name().unwrap());
        fs::create_dir_all(&damaged).unwrap();
        fs::write(damaged.join("libdanger_rt.rlib"), DAMAGED).unwrap();
    }
    let before = libraries(&own).len();
    fs::write(dir.0.join("m.dg"), counters(4)).unwrap();
    let (code, text) = dir.run_apart(&["check", "m.dg"]);
    assert!(code == 0 && dir.built("quick") && !dir.built("fast"), "{text}");
    let after = libraries(&own);
    let whole = after.iter().filter(|l| fs::read(l).unwrap() != DAMAGED.as_bytes()).count();
    assert_eq!((after.len(), whole), (before, 1), "the damaged library in use was not built again in its place");
}

#[test]
fn a_type_error_is_told_in_the_source_without_cargo() {
    let dir = Dir::new("error", "shared n: u32 = 0;\nproc p { let was: u32 = \"x\"; store n = was; }\n");
    let (code, text) = dir.run(&["check", "m.dg"]);
    assert!(code != 0 && text.contains("m.dg:2: mismatched types") && !dir.0.join("cache/danger-build/release").exists(), "{text}");
}

/// Rust reads a number that nothing gives a type as an `i32`, which a shift by 32 overflows.
#[test]
fn a_long_shift_of_a_number_without_a_type_overflows_however_it_is_checked() {
    for claim in ["(5 >> (x + 29)) != 2", "(0 << (x + 29)) == 0", "(if (5 >> (x + 29)) == 2 { 5 } else { 1 }) == 1"] {
        let source = format!("shared x: u64 = 3;\nproc p {{ let v = load x; store x = v; }}\ninvariant c: {claim};\n");
        let quick = Dir::new("shift", &source).run(&["check", "m.dg"]);
        let compiled = Dir::new("shift", &source).ran(start::danger().env("DANGER_CHECKER", "compiled"), &["check", "m.dg"]);
        for (code, text) in [quick, compiled] {
            assert!(code == 1 && text.contains("BROKEN    overflow"), "{claim}\n{text}");
        }
    }
}

/// `!x as i16` is `(!x) as i16`: every prefix binds more tightly than `as`.
#[test]
fn a_cast_is_of_all_that_stands_before_it_however_it_is_checked() {
    let claims = [
        "(!x as i16) == 250",
        "((!x) as i16) == 250",
        "(!x as i16 + 1) == 251",
        "(!!x as i16) == 5",
        "(-y as u8) == 253",
        "(-y as i64 as u16) == 65533",
        "(*&x as i16) == 5",
        "(!*&x as u32) == 250",
    ];
    let mut source = String::from("shared x: u8 = 5;\nshared y: i8 = 3;\nproc p { let v = load x; store x = v; }\n");
    for (n, claim) in claims.iter().enumerate() {
        source += &format!("invariant c{n}: {claim};\n");
    }
    for checker in ["", "compiled"] {
        let (code, text) = Dir::new("casts", &source).ran(start::danger().env("DANGER_CHECKER", checker), &["check", "m.dg"]);
        assert_eq!(code, 0, "{checker}\n{text}");
    }
}
