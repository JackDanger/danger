use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Project(PathBuf);

impl Project {
    fn new(name: &str) -> Self {
        let dir =
            std::env::temp_dir().join(format!("danger-welcome-{name}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, name: &str, contents: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    fn invoke(&self, args: &[&str]) -> String {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_danger"));
        cmd.current_dir(&self.0)
            .env_remove("DANGER_HOME")
            .env("DANGER_TARGET_DIR", self.0.join("cache"))
            .env("DANGER_BUILD_HOST", "exit 37");
        let doctor = args.first() == Some(&"doctor");
        if !doctor {
            cmd.env("PATH", "");
        }
        let output = cmd.args(args).output().unwrap();
        let success = args.is_empty() || doctor;
        assert_eq!(output.status.success(), success, "{output:?}");
        assert!(!self.0.join("cache").exists());
        assert!(!self.0.join("Cargo.lock").exists());
        String::from_utf8(if success {
            output.stdout
        } else {
            output.stderr
        })
        .unwrap()
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn workspace_guide_does_not_treat_member_models_as_root_models() {
    let p = Project::new("workspace");
    p.write(
        "Cargo.toml",
        "[workspace] # virtual\nmembers = [\"src/lib\"]\n",
    );
    p.write(
        "src/lib/src/nested.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    let shown = p.invoke(&[]);
    assert!(
        shown.contains("Cargo workspace")
            && shown.contains("danger build --workspace")
            && !shown.contains("NAME")
    );
    assert!(shown.contains("danger check --workspace") && !shown.contains("nested"));
    assert!(p.invoke(&["doctor"]).contains("danger check --workspace"));
}

#[test]
fn only_real_models_change_the_check_and_test_suggestions() {
    let p = Project::new("models");
    p.write(
        "Cargo.toml",
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    );
    p.write("src/data.dg", "pub fn model() {}");
    let rust = p.invoke(&[]);
    assert!(rust.contains("Type-check Rust") && !rust.contains("--module"));
    p.write(
        "src/queue/worker.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    let mixed = p.invoke(&[]);
    assert!(mixed.contains("queue::worker") && mixed.contains("danger check --variant racy"));
    for result in [mixed, p.invoke(&["doctor"])] {
        for hint in [
            "danger test --list",
            "danger check --cargo",
            "danger test --cargo",
        ] {
            assert!(result.contains(hint), "{result}");
        }
    }
}

#[test]
fn help_typos_preserve_intent_and_paths_are_quoted() {
    let p = Project::new("hint");
    for args in [["help", "buidl"], ["buidl", "--help"]] {
        assert!(p.invoke(&args).contains("danger help build"));
    }
    assert!(p
        .invoke(&["my file.rs"])
        .contains("danger check 'my file.rs'"));
    assert!(p.invoke(&["./lib.rt"]).contains("danger check ./lib.rt"));
    assert!(p.invoke(&["trial.dg"]).contains("danger check trial.dg"));
}

#[test]
fn a_rattle_project_with_two_entry_points_offers_both() {
    let p = Project::new("dual");
    p.write("src/main.rt", "fn main() {}");
    p.write("src/lib.rt", "pub fn answer() -> u32 { 42 }");
    for output in [p.invoke(&[]), p.invoke(&["doctor"])] {
        assert!(output.contains("danger check --lib") && output.contains("danger run"));
    }
}

#[test]
fn single_package_with_empty_workspace_table_gets_package_hints() {
    let p = Project::new("nested-package");
    p.write(
        "Cargo.toml",
        "[package]\nname='demo'\nversion='0.1.0'\n[workspace]\n",
    );
    let shown = p.invoke(&[]);
    assert!(
        shown.contains("Cargo project") && !shown.contains("-p NAME"),
        "{shown}"
    );
    assert!(shown.contains("danger test") && shown.contains("danger check"));
}
