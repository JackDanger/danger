//! What a check or a build reuses or leaves out to be quick, through the real command.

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
        let out = Command::new(env!("CARGO_BIN_EXE_danger")).current_dir(&self.0).env("DANGER_TARGET_DIR", self.0.join("cache")).args(args).output().unwrap();
        (out.status.code().unwrap(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    }

    /// Whether a checker was built with this Cargo profile.
    fn built(&self, profile: &str) -> bool {
        fs::read_dir(self.0.join("cache/danger-build").join(profile)).is_ok_and(|all| all.flatten().any(|f| f.file_name().to_string_lossy().contains("-check")))
    }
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
    assert!(dir.built("quick") && !dir.built("release"), "{text}");
}

#[test]
fn a_large_model_is_explored_to_its_end() {
    let dir = Dir::new("large", &counters(200));
    let (code, text) = dir.run(&["check", "m.dg"]);
    assert_eq!(code, 0, "{text}");
    assert!(states(&text) > 40_000 && dir.built("release"), "{text}");
    let (code, again) = dir.run(&["check", "m.dg"]);
    assert_eq!((code, states(&again)), (0, states(&text)), "{again}");
    let (code, text) = dir.run(&["check", "m.dg", "--max-states", "30"]);
    assert_eq!(code, 2, "{text}");
}

#[test]
fn a_search_past_a_failure_goes_as_far_as_the_optimized_one_would() {
    let source = counters(200).replace("a <= 200", "a <= 1");
    let dir = Dir::new("past", &source);
    let (code, text) = dir.run(&["check", "m.dg"]);
    assert_eq!(code, 1, "{text}");
    assert!(dir.built("release") && text.contains("searched on past the failure to 20000 states"), "{text}");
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
