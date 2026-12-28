use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn danger() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_danger"));
    cmd.env_remove("DANGER_HOME");
    cmd
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "danger-go-test-{name}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .subsec_nanos()
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, rel: &str, contents: &str) {
        let p = self.0.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, contents).unwrap();
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn out_str(o: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

#[test]
fn go_module_welcome_doctor_check_test_build_run_and_clean_overlay() {
    let tmp = TempDir::new("go-app");
    let app_dir = tmp.0.join("go_app");
    fs::create_dir_all(&app_dir).unwrap();
    let src_example = repo_root().join("examples/go_app");
    for entry in fs::read_dir(&src_example).unwrap() {
        let entry = entry.unwrap();
        fs::copy(entry.path(), app_dir.join(entry.file_name())).unwrap();
    }
    let cache = tmp.0.join("cache");

    // 1. Welcome screen detects Go module + .dg model
    let welcome = danger()
        .current_dir(&app_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .output()
        .unwrap();
    assert!(welcome.status.success(), "{}", out_str(&welcome));
    let wtext = String::from_utf8_lossy(&welcome.stdout);
    assert!(
        wtext.contains("Go module with .dg models")
            && wtext.contains("example.com/danger-go-app")
            && wtext.contains("handoff.dg"),
        "{wtext}"
    );

    // 2. Doctor reports go version, Go module, and .dg models
    let doctor = danger()
        .current_dir(&app_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .arg("doctor")
        .output()
        .unwrap();
    assert!(doctor.status.success(), "{}", out_str(&doctor));
    let dtext = String::from_utf8_lossy(&doctor.stdout);
    assert!(
        dtext.contains("Go module with .dg models")
            && dtext.contains("go version")
            && dtext.contains("handoff.dg"),
        "{dtext}"
    );

    // 3. Check (human + JSON) passes on both .dg model and Go concurrency
    let check = danger()
        .current_dir(&app_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .arg("check")
        .output()
        .unwrap();
    assert!(check.status.success(), "{}", out_str(&check));
    let ctext = String::from_utf8_lossy(&check.stdout);
    assert!(
        ctext.contains("PASS  handoff.dg") && ctext.contains("RESULT: PASS"),
        "{ctext}"
    );

    let check_json = danger()
        .current_dir(&app_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .args(["check", "--json"])
        .output()
        .unwrap();
    assert!(check_json.status.success(), "{}", out_str(&check_json));
    let jtext = String::from_utf8_lossy(&check_json.stdout);
    assert_eq!(jtext.lines().count(), 1, "{jtext}");
    assert!(
        jtext.contains("\"outcome\":\"pass\"")
            && jtext.contains("\"dg_passed\":1")
            && jtext.contains("\"kind\":\"go_mixed_check\""),
        "{jtext}"
    );

    // 4. `danger test` runs both .dg expectations AND `go test ./...` via -overlay
    let test = danger()
        .current_dir(&app_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .arg("test")
        .output()
        .unwrap();
    assert!(test.status.success(), "{}", out_str(&test));
    let ttext = String::from_utf8_lossy(&test.stdout);
    assert!(
        ttext.contains("4 matched, 0 failed") && ttext.contains("example.com/danger-go-app"),
        "{ttext}"
    );

    // 5. `danger test --go -v` runs Go tests directly with -overlay
    let test_go = danger()
        .current_dir(&app_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .args(["test", "--go", "-v"])
        .output()
        .unwrap();
    assert!(test_go.status.success(), "{}", out_str(&test_go));
    let tgtext = String::from_utf8_lossy(&test_go.stdout);
    assert!(
        tgtext.contains("PASS: TestHandoffFromDangerModel")
            && tgtext.contains("PASS: TestWorkerPool"),
        "{tgtext}"
    );

    // 6. `danger run` executes Go + .dg via clean -overlay
    let run = danger()
        .current_dir(&app_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .arg("run")
        .output()
        .unwrap();
    assert!(run.status.success(), "{}", out_str(&run));
    let rtext = String::from_utf8_lossy(&run.stdout);
    assert!(
        rtext.contains("handoff sum 50005000")
            && rtext.contains("verified checksum=50005000 pool=12"),
        "{rtext}"
    );

    // 7. Cross-compile with GOOS=linux GOARCH=amd64 produces an ELF x86-64 binary
    let linux_bin = tmp.0.join("app_linux");
    let cross = danger()
        .current_dir(&app_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .env("GOOS", "linux")
        .env("GOARCH", "amd64")
        .args(["build", "-o"])
        .arg(&linux_bin)
        .output()
        .unwrap();
    assert!(cross.status.success(), "{}", out_str(&cross));
    let elf_magic = fs::read(&linux_bin).unwrap();
    assert_eq!(&elf_magic[0..4], b"\x7fELF", "expected ELF header");

    // 8. Verify ZERO generated `*_dg.go` files exist in the Go module directory!
    let leftover: Vec<_> = fs::read_dir(&app_dir)
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().to_string())
        .filter(|n| n.ends_with("_dg.go"))
        .collect();
    assert!(
        leftover.is_empty(),
        "leftover generated Go files: {leftover:?}"
    );
}

#[test]
fn go_check_catches_all_four_bug_classes_with_locations() {
    let bugs = repo_root().join("examples/go_bugs");
    let cache = TempDir::new("go-bugs");

    for (file, expected_kind, expected_file) in [
        ("race_counter.go", "DATA_RACE", "race_counter.go:"),
        ("goroutine_leak.go", "GOROUTINE_LEAK", "goroutine_leak.go:"),
        ("lock_inversion.go", "DEADLOCK", "lock_inversion.go:"),
        ("closed_channel.go", "CLOSED_CHANNEL", "closed_channel.go:"),
    ] {
        let path = bugs.join(file);
        let out = danger()
            .env("DANGER_TARGET_DIR", &cache.0)
            .args(["check"])
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{file}: {}", out_str(&out));
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(
            text.contains(expected_kind)
                && text.contains(expected_file)
                && text.contains("Counterexample trace:"),
            "{file}: {text}"
        );

        let jout = danger()
            .env("DANGER_TARGET_DIR", &cache.0)
            .args(["check", "--json"])
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(
            jout.status.code(),
            Some(1),
            "{file} json: {}",
            out_str(&jout)
        );
        let jtext = String::from_utf8_lossy(&jout.stdout);
        assert!(
            jtext.contains("\"outcome\":\"fail\"") && jtext.contains("\"trace\":["),
            "{file} json: {jtext}"
        );
    }
}

#[test]
fn dg_emit_go_and_init_model_go_and_backend_go() {
    let tmp = TempDir::new("go-emit");
    let cache = tmp.0.join("cache");

    // 1. `danger init --model --go` inside a Go module creates `<name>.dg` at module root
    let mod_dir = tmp.0.join("mygo");
    fs::create_dir_all(&mod_dir).unwrap();
    fs::write(
        mod_dir.join("go.mod"),
        "module example.com/mygo\n\ngo 1.21\n",
    )
    .unwrap();
    let init = danger()
        .current_dir(&mod_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .args(["init", "--model", "--go", "ring"])
        .output()
        .unwrap();
    assert!(init.status.success(), "{}", out_str(&init));
    assert!(mod_dir.join("ring.dg").is_file());
    assert!(!mod_dir.join("src").exists());

    // 2. `danger emit --go` emits valid Go with erased aux/invariant/expect
    let emitted = tmp.0.join("emitted.go");
    let emit = danger()
        .env("DANGER_TARGET_DIR", &cache)
        .args(["emit", "--go"])
        .arg(mod_dir.join("ring.dg"))
        .args(["-o"])
        .arg(&emitted)
        .output()
        .unwrap();
    assert!(emit.status.success(), "{}", out_str(&emit));
    let code = fs::read_to_string(&emitted).unwrap();
    assert!(code.contains("// Code generated by danger; DO NOT EDIT."));
    assert!(code.contains("func RunRing()"));
    assert!(!code.contains("assert!"));
    assert!(!code.contains("expect"));

    // 3. `danger build FILE.dg --backend go` compiles a standalone .dg model to native Go binary
    let bin = tmp.0.join("peterson_go");
    let build = danger()
        .env("DANGER_TARGET_DIR", &cache)
        .args(["build"])
        .arg(repo_root().join("examples/peterson.dg"))
        .args(["--backend", "go", "-o"])
        .arg(&bin)
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", out_str(&build));
    assert!(bin.is_file());
}

#[test]
fn dual_cargo_and_go_directory_handles_both_flags_gracefully() {
    let tmp = TempDir::new("dual");
    tmp.write(
        "Cargo.toml",
        "[package]\nname = \"dual\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    tmp.write("src/main.rs", "fn main() {}\n");
    tmp.write("go.mod", "module example.com/dual\n\ngo 1.21\n");
    tmp.write(
        "main.go",
        "package main\nimport \"sync\"\nfunc main() {\n\tvar wg sync.WaitGroup\n\twg.Add(1)\n\tgo func() { defer wg.Done() }()\n\twg.Wait()\n}\n",
    );

    let cache = tmp.0.join("cache");
    // `--go` selects Go concurrency checker
    let go_check = danger()
        .current_dir(&tmp.0)
        .env("DANGER_TARGET_DIR", &cache)
        .args(["check", "--go"])
        .output()
        .unwrap();
    assert!(go_check.status.success(), "{}", out_str(&go_check));
    assert!(
        String::from_utf8_lossy(&go_check.stdout).contains("RESULT: PASS"),
        "{}",
        out_str(&go_check)
    );

    // `--cargo` selects Cargo
    let cargo_check = danger()
        .current_dir(&tmp.0)
        .env("DANGER_TARGET_DIR", &cache)
        .args(["check", "--cargo"])
        .output()
        .unwrap();
    assert!(cargo_check.status.success(), "{}", out_str(&cargo_check));
}

#[test]
fn go_rootless_multi_package_module_and_standalone_go_dir() {
    let tmp = TempDir::new("go-rootless");
    let cache = tmp.0.join("cache");

    // 1. Multi-package Go module with NO `.go` files at root (like deepeval-go)
    let mod_dir = tmp.0.join("libmod");
    fs::create_dir_all(mod_dir.join("evaluate")).unwrap();
    fs::write(
        mod_dir.join("go.mod"),
        "module example.com/libmod\n\ngo 1.21\n",
    )
    .unwrap();
    fs::write(
        mod_dir.join("evaluate/eval.go"),
        r#"package evaluate

import "sync"

func Run(items []int) int {
	ch := make(chan int, len(items))
	var wg sync.WaitGroup
	for i := range items {
		wg.Add(1)
		go func(v int) {
			defer wg.Done()
			ch <- v
		}(i)
	}
	go func() {
		wg.Wait()
		close(ch)
	}()
	total := 0
	for v := range ch {
		total += v
	}
	return total
}
"#,
    )
    .unwrap();

    // `danger build` at module root falls back to `./...` instead of failing with "no Go files"
    let build = danger()
        .current_dir(&mod_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .arg("build")
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", out_str(&build));

    // `danger check ./...` works cleanly
    let check_wild = danger()
        .current_dir(&mod_dir)
        .env("DANGER_TARGET_DIR", &cache)
        .args(["check", "./..."])
        .output()
        .unwrap();
    assert!(check_wild.status.success(), "{}", out_str(&check_wild));
    assert!(
        String::from_utf8_lossy(&check_wild.stdout).contains("PASS  Run"),
        "{}",
        out_str(&check_wild)
    );

    // `danger check /abs/path/to/subpkg` resolves ancestor go.mod cleanly from outside
    let check_sub = danger()
        .current_dir(&tmp.0)
        .env("DANGER_TARGET_DIR", &cache)
        .arg("check")
        .arg(mod_dir.join("evaluate"))
        .output()
        .unwrap();
    assert!(check_sub.status.success(), "{}", out_str(&check_sub));
    assert!(
        String::from_utf8_lossy(&check_sub.stdout).contains("PASS  Run"),
        "{}",
        out_str(&check_sub)
    );

    // 2. Standalone Go directory without go.mod (like tcp-tee)
    let standalone = tmp.0.join("standalone");
    fs::create_dir_all(&standalone).unwrap();
    fs::write(
        standalone.join("main.go"),
        "package main\nimport \"sync\"\nfunc main() {\n\tvar wg sync.WaitGroup\n\twg.Add(1)\n\tgo func() { defer wg.Done() }()\n\twg.Wait()\n}\n",
    )
    .unwrap();

    let check_dir = danger()
        .current_dir(&tmp.0)
        .env("DANGER_TARGET_DIR", &cache)
        .arg("check")
        .arg(&standalone)
        .output()
        .unwrap();
    assert!(check_dir.status.success(), "{}", out_str(&check_dir));
    assert!(
        String::from_utf8_lossy(&check_dir.stdout).contains("RESULT: PASS"),
        "{}",
        out_str(&check_dir)
    );

    let out_bin = tmp.0.join("standalone_bin");
    let build_dir = danger()
        .current_dir(&tmp.0)
        .env("DANGER_TARGET_DIR", &cache)
        .arg("build")
        .arg(&standalone)
        .args(["-o", "standalone_bin"])
        .output()
        .unwrap();
    assert!(build_dir.status.success(), "{}", out_str(&build_dir));
    assert!(
        out_bin.is_file(),
        "expected relative -o to resolve from caller cwd"
    );
}

#[test]
fn go_overlay_preserves_real_vet_and_test_failures() {
    let tmp = TempDir::new("go-vet");
    let module = tmp.0.join("module & space");
    let cache = tmp.0.join("cache & space");
    tmp.write("module & space/go.mod", "module example.org/m\n\ngo 1.21\n");
    tmp.write(
        "module & space/lib/counter.dg",
        "shared n: u64 = 0;\nproc worker { store n = 1; }\nexpect [] => pass;\n",
    );
    let run = || {
        danger()
            .current_dir(&module)
            .env("DANGER_TARGET_DIR", &cache)
            .args(["test", "--go", "-count=1", "./lib"])
            .output()
            .unwrap()
    };

    // Neither the package nor its internal tests may bypass vet.
    tmp.write(
        "module & space/lib/lib.go",
        "package lib\nimport \"fmt\"\nfunc Run() { RunCounter(); fmt.Printf(\"%d\", \"bad\") }\n",
    );
    tmp.write(
        "module & space/lib/lib_test.go",
        "package lib\nimport \"testing\"\nfunc TestRun(t *testing.T) { t.Errorf(\"%d\", \"bad\") }\n",
    );
    let vet = run();
    let text = out_str(&vet);
    assert!(!vet.status.success(), "{text}");
    assert!(
        text.contains("lib.go:3:") && text.contains("fmt.Printf format %d"),
        "{text}"
    );
    assert!(
        text.contains("lib_test.go:3:") && text.contains("Errorf format %d"),
        "{text}"
    );

    tmp.write(
        "module & space/lib/lib.go",
        "package lib\nfunc Run() { RunCounter() }\n",
    );
    tmp.write(
        "module & space/lib/lib_test.go",
        r#"package lib
import ("os"; "testing")
func TestRun(t *testing.T) {
    Run()
    if _, err := os.Stat("counter.dg"); err != nil { t.Fatal(err) }
    if _, err := os.Stat("counter_dg.go"); !os.IsNotExist(err) { t.Fatal("generated file in package") }
    t.Fatal("intentional test failure")
}
"#,
    );
    let test = run();
    let text = out_str(&test);
    assert!(
        !test.status.success() && text.contains("intentional test failure"),
        "{text}"
    );
    assert!(!module.join("lib/counter_dg.go").exists());
}

#[cfg(unix)]
#[test]
fn go_overlay_keeps_the_callers_toolexec_command() {
    let tmp = TempDir::new("go-tool");
    tmp.write("app/go.mod", "module example.org/app\n\ngo 1.21\n");
    tmp.write(
        "app/handoff.dg",
        include_str!("../../../examples/go_app/handoff.dg"),
    );
    tmp.write("app/app.go", "package app\nfunc Run() { RunHandoff() }\n");
    tmp.write("tool.sh", "echo \"$1\" >> \"$GO_TEST_LOG\"\nexec \"$@\"\n");
    let wrapper = format!("sh '{}'", tmp.0.join("tool.sh").display());
    let log = tmp.0.join("calls");
    for from_env in [false, true] {
        let mut test = danger();
        test.current_dir(tmp.0.join("app"))
            .env("DANGER_TARGET_DIR", tmp.0.join("cache"))
            .env("GO_TEST_LOG", &log)
            .args(["test", "--go"]);
        if from_env {
            test.env("GOFLAGS", format!("\"-toolexec={wrapper}\""));
        } else {
            // Command-line flags override a configured wrapper, including on a cold cache.
            test.env("GOFLAGS", "-toolexec=missing-default-tool")
                .args(["-toolexec", &wrapper]);
        }
        // A test filter is a value, even when it looks like a tool flag.
        test.args(["-run", "-toolexec=not-a-tool"]);
        let out = test.output().unwrap();
        assert!(out.status.success(), "{}", out_str(&out));
        let calls = fs::read_to_string(&log).unwrap();
        assert!(calls.lines().any(|s| s.ends_with("/vet")), "{calls}");
        fs::remove_file(&log).unwrap();
    }
}

#[test]
fn go_module_limits_reach_both_checkers_and_cannot_turn_into_passes() {
    let tmp = TempDir::new("go-budget");
    tmp.write("app/go.mod", "module example.org/budget\n\ngo 1.21\n");
    tmp.write(
        "app/main.go",
        "package main\nfunc main() { go func() {}() }\n",
    );
    tmp.write(
        "app/tick.dg",
        r#"shared count: u64 = 0;
proc worker {
    let mut n: u64 = 0;
    while n < 205_001 {
        fetch count += 1;
        n += 1;
    }
}
invariant bounded: count <= 205_001;
expect [] => pass;
"#,
    );
    let run = |args: &[&str], code| {
        let out = danger()
            .current_dir(tmp.0.join("app"))
            .env("DANGER_TARGET_DIR", tmp.0.join("cache"))
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(code), "{args:?}: {}", out_str(&out));
        String::from_utf8(out.stdout).unwrap()
    };
    let cutoff = r#""outcome":"incomplete","verdict":null"#;
    for args in [
        &["check", "--go", "--json", "--", "--max-states", "1"][..],
        &[
            "check",
            "--module",
            "tick",
            "--json",
            "--",
            "--max-states=1",
        ],
        &["check", "--json", "--", "--max-states", "1"],
    ] {
        let text = run(args, 2);
        assert!(
            text.contains(cutoff) && text.contains(r#""states":1,"exit_code":2"#),
            "{text}"
        );
    }
    for args in [
        &["check", "--json", "--", "--max-states=0"][..],
        &[
            "check",
            "--json",
            "--max-states",
            "1",
            "--",
            "--max-states",
            "2",
        ],
        &["test", "--go", "--json", "--max-states", "1"],
    ] {
        let text = run(args, 4);
        assert!(
            text.contains(r#""outcome":"error","verdict":null"#),
            "{text}"
        );
    }
    let tests = run(&["test", "--json", "--", "--max-states", "1"], 2);
    assert!(
        tests.contains(r#""complete":false"#) && tests.matches(cutoff).count() == 2,
        "{tests}"
    );

    // Go can finish at exactly five states. The .dg chain still has work.
    let text = run(&["check", "--json", "--max-states=5"], 2);
    assert!(
        text.contains(r#""dg_failed":0,"dg_incomplete":1"#),
        "{text}"
    );
    assert!(
        text.contains(r#""outcome":"pass","verdict":"pass","states":5"#),
        "{text}"
    );
    assert!(
        text.contains(&format!(r#"{cutoff},"exit_code":2"#)),
        "{text}"
    );
    let human = run(&["check", "--max-states", "5"], 2);
    assert!(
        human
            .lines()
            .last()
            .unwrap()
            .starts_with("RESULT: INCOMPLETE"),
        "{human}"
    );

    // A real failure in Go takes precedence over the .dg cutoff.
    tmp.write(
        "app/main.go",
        "package main\nfunc main() { go func() { panic(\"boom\") }() }\n",
    );
    let failed = run(&["check", "--json", "--max-states", "5"], 1);
    assert!(
        failed.contains(r#""outcome":"fail","verdict":null,"exit_code":1"#),
        "{failed}"
    );
    assert!(failed.contains(cutoff), "{failed}");

    // Above the old default, the .dg search completes one state before Go.
    tmp.write(
        "app/main.go",
        "package main\nimport \"sync\"\nfunc main() { var m sync.Mutex; for i:=0; i<41000; i++ { m.Lock(); m.Unlock() } }\n",
    );
    let short = run(&["check", "--json", "--", "--max-states=205003"], 2);
    assert!(short.contains(r#""dg_passed":1,"dg_failed":0"#), "{short}");
    assert!(
        short.contains(&format!(r#"{cutoff},"states":205003"#)),
        "{short}"
    );
    for args in [
        &["check", "--json"][..],
        &["check", "--json", "--max-states", "205004"],
    ] {
        let text = run(args, 0);
        assert!(text.contains(r#""states":205003,"exit_code":0"#), "{text}");
        assert!(text.contains(r#""states":205004,"exit_code":0"#), "{text}");
    }
}
