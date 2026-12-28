use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn danger_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_danger"))
}

fn temp_dir() -> PathBuf {
    // Leave room for the daemon's socket name on both Linux and macOS.
    loop {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("di{}-{id}", std::process::id()));
        match fs::create_dir(&dir) {
            Ok(()) => return dir,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => panic!("cannot create {}: {e}", dir.display()),
        }
    }
}

fn has_local_rattle_toolchain() -> bool {
    if std::env::var("DANGER_BUILD_HOST").is_ok_and(|host| !host.trim().is_empty()) {
        return false;
    }
    let out = Command::new(danger_bin())
        .args(["doctor", "--json"])
        .output();
    let Ok(out) = out else { return false };
    let text = String::from_utf8_lossy(&out.stdout);
    text.contains(r#""name":"Rattle","status":"configured""#)
}

fn shared_mir_cache() -> PathBuf {
    if let Some(dir) = std::env::var_os("MIR_CACHE").filter(|v| !v.is_empty()) {
        return PathBuf::from(dir);
    }
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/mir")
}

fn run_danger(
    args: &[&str],
    cwd: &Path,
    target_dir: &Path,
    extra_env: &[(&str, &str)],
) -> std::process::Output {
    let mut cmd = Command::new(danger_bin());
    cmd.args(args)
        .current_dir(cwd)
        .env("DANGER_TARGET_DIR", target_dir)
        .env("MIR_CACHE", shared_mir_cache())
        .env_remove("DANGER_NO_DAEMON")
        .env("DANGER_DAEMON_IDLE_SECS", "30");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.output().expect("failed to execute danger")
}

#[test]
fn daemon_help_and_status_succeed() {
    let dir = temp_dir();
    let target = dir.join("t");
    let help = run_danger(&["daemon", "--help"], &dir, &target, &[]);
    assert!(
        help.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&help.stderr)
    );
    let stdout = String::from_utf8_lossy(&help.stdout);
    assert!(
        stdout.contains("danger daemon <status|stop>"),
        "stdout: {stdout}"
    );

    let status = run_danger(&["daemon", "status"], &dir, &target, &[]);
    assert!(
        status.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&status.stderr)
    );

    let stop = run_danger(&["daemon", "stop"], &dir, &target, &[]);
    assert!(
        stop.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&stop.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn watch_flag_validation() {
    let dir = temp_dir();
    let target = dir.join("t");
    let src = dir.join("a.rs");
    fs::write(&src, "fn main() {}\n").unwrap();

    let bad_cmd = run_danger(
        &["check", "--watch", src.to_str().unwrap()],
        &dir,
        &target,
        &[],
    );
    assert!(!bad_cmd.status.success());
    assert!(
        String::from_utf8_lossy(&bad_cmd.stderr).contains("--watch applies only to `danger build`"),
        "stderr: {}",
        String::from_utf8_lossy(&bad_cmd.stderr)
    );

    let bad_backend = run_danger(
        &[
            "build",
            "--watch",
            "--backend",
            "rustc",
            src.to_str().unwrap(),
        ],
        &dir,
        &target,
        &[],
    );
    assert!(!bad_backend.status.success());
    assert!(
        String::from_utf8_lossy(&bad_backend.stderr).contains("--watch requires --backend rattle"),
        "stderr: {}",
        String::from_utf8_lossy(&bad_backend.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn watch_rebuilds_live_on_edit() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    use std::io::{BufRead, BufReader};
    use std::process::Stdio;
    let dir = temp_dir();
    let target = dir.join("t");
    let src = dir.join("live.rs");
    let out_bin = dir.join("live-bin");
    fs::write(&src, "fn main() { println!(\"watch-v1\"); }\n").unwrap();

    let mut child = Command::new(danger_bin())
        .args(["build", "--watch", "-o"])
        .arg(&out_bin)
        .arg(&src)
        .current_dir(&dir)
        .env("DANGER_TARGET_DIR", &target)
        .env("MIR_CACHE", shared_mir_cache())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn danger build --watch");

    let mut reader = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();
    reader.read_line(&mut line).unwrap();
    assert_eq!(Path::new(line.trim()), out_bin.as_path());
    let run1 = Command::new(&out_bin).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run1.stdout).trim(), "watch-v1");

    // Edit source while --watch stays resident and wait for the live rebuild line.
    fs::write(&src, "fn main() { println!(\"watch-v2\"); }\n").unwrap();
    line.clear();
    reader.read_line(&mut line).unwrap();
    assert_eq!(Path::new(line.trim()), out_bin.as_path());
    let run2 = Command::new(&out_bin).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run2.stdout).trim(), "watch-v2");

    let _ = child.kill();
    let _ = child.wait();
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn incremental_cargo_edit_error_recovery_and_features() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let pkg = dir.join("app");
    let target = dir.join("t");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Cargo.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[features]\nalt = []\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.rs"),
        "#[cfg(feature = \"alt\")] fn tag() -> &'static str { \"alt\" }\n\
         #[cfg(not(feature = \"alt\"))] fn tag() -> &'static str { \"base\" }\n\
         fn main() { println!(\"{}:v1\", tag()); }\n",
    )
    .unwrap();

    // 1. Initial build via daemon
    let out1 = run_danger(
        &["build", "--backend", "rattle", "--unproved"],
        &pkg,
        &target,
        &[],
    );
    assert!(
        out1.status.success(),
        "build 1 failed:\n{}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let bin1 = PathBuf::from(
        String::from_utf8_lossy(&out1.stdout)
            .lines()
            .last()
            .unwrap()
            .trim(),
    );
    let run1 = Command::new(&bin1).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run1.stdout).trim(), "base:v1");

    let status = run_danger(&["daemon", "status"], &pkg, &target, &[]);
    let running = String::from_utf8_lossy(&status.stdout);
    assert!(
        running.contains("pid=") && running.contains("cargo:app"),
        "{running}"
    );
    // These sessions share a public output path. Returning to the original
    // configuration must restore its own image after an alternate build.
    for (features, expected) in [(vec!["--features", "alt"], "alt:v1"), (vec![], "base:v1")] {
        let mut args = vec!["build", "--backend", "rattle", "--unproved"];
        args.extend(features);
        let out = run_danger(&args, &pkg, &target, &[]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let run = Command::new(String::from_utf8_lossy(&out.stdout).trim())
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), expected);
    }

    // 2. Edit main.rs -> incremental rebuild produces new output
    fs::write(
        pkg.join("src/main.rs"),
        "mod helper;\nfn main() { println!(\"v2:{}\", helper::num()); }\n",
    )
    .unwrap();
    fs::write(pkg.join("src/helper.rs"), "pub fn num() -> u32 { 42 }\n").unwrap();
    let out2 = run_danger(
        &["build", "--backend", "rattle", "--unproved"],
        &pkg,
        &target,
        &[],
    );
    assert!(
        out2.status.success(),
        "build 2 failed:\n{}",
        String::from_utf8_lossy(&out2.stderr)
    );
    let bin2 = PathBuf::from(
        String::from_utf8_lossy(&out2.stdout)
            .lines()
            .last()
            .unwrap()
            .trim(),
    );
    let run2 = Command::new(&bin2).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run2.stdout).trim(), "v2:42");

    // 3. Introduce type error -> fails and removes stale binary
    fs::write(
        pkg.join("src/helper.rs"),
        "pub fn num() -> u32 { \"nope\" }\n",
    )
    .unwrap();
    let out3 = run_danger(
        &["build", "--backend", "rattle", "--unproved"],
        &pkg,
        &target,
        &[],
    );
    assert!(!out3.status.success(), "expected type error to fail build");
    assert!(
        !bin2.exists(),
        "stale executable should be removed on failed incremental build"
    );

    // 4. Fix error -> recovery build succeeds with updated output
    fs::write(pkg.join("src/helper.rs"), "pub fn num() -> u32 { 99 }\n").unwrap();
    let out4 = run_danger(
        &["build", "--backend", "rattle", "--unproved"],
        &pkg,
        &target,
        &[],
    );
    assert!(
        out4.status.success(),
        "recovery failed:\n{}",
        String::from_utf8_lossy(&out4.stderr)
    );
    let run4 = Command::new(&bin2).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run4.stdout).trim(), "v2:99");

    // 5. Custom --output + DANGER_NO_DAEMON=1 fallback
    let custom = dir.join("custom_out");
    let out5 = run_danger(
        &[
            "build",
            "--backend",
            "rattle",
            "--unproved",
            "--output",
            custom.to_str().unwrap(),
        ],
        &pkg,
        &target,
        &[("DANGER_NO_DAEMON", "1")],
    );
    assert!(
        out5.status.success(),
        "NO_DAEMON failed:\n{}",
        String::from_utf8_lossy(&out5.stderr)
    );
    let run5 = Command::new(&custom).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run5.stdout).trim(), "v2:99");

    // Cleanly stop isolated daemon
    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn incremental_standalone_rs_edits() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let target = dir.join("t");
    let rs = dir.join("prog.rs");
    fs::write(&rs, "fn main() { println!(\"standalone=1\"); }\n").unwrap();

    let out1 = run_danger(
        &[
            "build",
            "--backend",
            "rattle",
            "--unproved",
            rs.to_str().unwrap(),
        ],
        &dir,
        &target,
        &[],
    );
    assert!(
        out1.status.success(),
        "standalone 1 failed:\n{}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let bin = PathBuf::from(
        String::from_utf8_lossy(&out1.stdout)
            .lines()
            .last()
            .unwrap()
            .trim(),
    );
    let run1 = Command::new(&bin).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run1.stdout).trim(), "standalone=1");

    fs::write(&rs, "fn main() { println!(\"standalone=2\"); }\n").unwrap();
    let out2 = run_danger(
        &[
            "build",
            "--backend",
            "rattle",
            "--unproved",
            rs.to_str().unwrap(),
        ],
        &dir,
        &target,
        &[],
    );
    assert!(
        out2.status.success(),
        "standalone 2 failed:\n{}",
        String::from_utf8_lossy(&out2.stderr)
    );
    let status = run_danger(&["daemon", "status"], &dir, &target, &[]);
    let running = String::from_utf8_lossy(&status.stdout);
    assert!(
        running.contains("pid=") && running.contains("file:prog"),
        "{running}"
    );
    let run2 = Command::new(&bin).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run2.stdout).trim(), "standalone=2");

    let _ = run_danger(&["daemon", "stop"], &dir, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// Exercise the real Cargo planner without a checkout of the Rattle compiler.
/// The stub records the source and arguments it actually receives. It never
/// supplies a verdict or interprets the source.
#[cfg(unix)]
mod plan {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    const RATTLE: &str = r#"#!/bin/sh
set -eu
action=$1
shift
root=
flags=
incremental=
while test $# -gt 0; do
  case "$1" in
    --output) shift; out=$1 ;;
    --codegen-output|--export-output) shift; echo built > "$1" ;;
    --incremental) incremental=1 ;;
    --env|--feature|--cfg) shift; flags="$flags $1" ;;
    std=*) std=${1#*=} ;;
    sample=*) root=${1#*=}; root=${root%%,*} ;;
  esac
  shift
done
if test "$action" != build; then
  echo built > "$out"
  exit 0
fi
while :; do
  if test -z "${SKIP_OUTPUT:-}"; then
    { echo "$std"; echo "$flags"; cat "$root"; } > "$out"
    chmod +x "$out"
  fi
  test -n "$incremental" || exit 0
  echo ok
  read -r line || exit 0
done
"#;

    struct Project(PathBuf);
    impl Project {
        fn new() -> Self {
            let p = Self(temp_dir());
            p.write("tools/rattle", RATTLE);
            fs::set_permissions(p.0.join("tools/rattle"), fs::Permissions::from_mode(0o755))
                .unwrap();
            // An installed kit can have a manifest without covering edits to
            // individual compiler or library files.
            p.write("tools/manifest.txt", "installed");
            for name in ["core", "os", "access", "heap", "global", "alloc", "std"] {
                p.write(
                    &format!("tools/sources/library/{name}/src/lib.rt"),
                    "// stub",
                );
            }
            p.write("app/Cargo.toml", "[workspace]\n[package]\nname='sample'\nversion='0.1.0'\nedition='2021'\n[features]\nalt=[]\n");
            p.write("app/src/main.rs", "fn main() {}");
            p
        }

        fn write(&self, file: &str, body: &str) {
            let path = self.0.join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, body).unwrap();
        }

        fn cmd(&self) -> Command {
            let mut cmd = Command::new(danger_bin());
            cmd.current_dir(self.0.join("app"))
                .env_remove("DANGER_BUILD_HOST")
                .env_remove("DANGER_TOOLCHAIN")
                .env(
                    "DANGER_HOME",
                    Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
                )
                .env("DANGER_TARGET_DIR", self.0.join("t"))
                .env("CARGO_NET_OFFLINE", "true")
                .env("MIR_CACHE", self.0.join("mir"))
                .env("RATTLE", self.0.join("tools/rattle"))
                .env("RATTLE_SOURCES", self.0.join("tools/sources"))
                .env("DANGER_NO_DAEMON", "1")
                .args(["build", "--backend", "rattle", "--unproved", "--verbose"]);
            cmd
        }

        fn build(&self, args: &[&str]) -> (String, String) {
            let out = self.cmd().args(args).output().unwrap();
            let stderr = String::from_utf8(out.stderr).unwrap();
            assert!(out.status.success(), "{stderr}");
            let file = String::from_utf8(out.stdout).unwrap();
            (fs::read_to_string(file.trim()).unwrap(), stderr)
        }
    }

    impl Drop for Project {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn direct_edits_features_and_new_auto_targets_use_the_selected_inputs() {
        let p = Project::new();
        p.build(&[]);
        p.write("app/src/main.rs", "fn main() { let changed = 1; }");
        let (source, log) = p.build(&[]);
        assert!(
            source.contains("changed") && log.contains("fast plan hit"),
            "{source}\n{log}"
        );
        let (alt, _) = p.build(&["--features", "alt"]);
        assert!(alt.contains("sample/alt"), "{alt}");
        let (default, _) = p.build(&[]);
        assert!(!default.contains("sample/alt"), "{default}");
        p.write("app/src/bin/other.rs", "fn main() {}");
        let out = p.cmd().output().unwrap();
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("several binaries"));
    }

    #[test]
    fn staged_resources_and_cached_non_macro_rewrites_stay_current() {
        let p = Project::new();
        p.build(&[]);
        p.write("app/src/main.rs", "include!(\"title.inc\");\nfn main() {}");
        p.write("app/src/title.inc", "const TITLE: &str = \"old\";");
        assert!(p.build(&[]).0.contains("\"old\""));
        let path = p.0.join("app/src/title.inc");
        let time = path.metadata().unwrap().modified().unwrap();
        p.write("app/src/title.inc", "const TITLE: &str = \"new\";");
        fs::File::options()
            .write(true)
            .open(&path)
            .unwrap()
            .set_modified(time)
            .unwrap();
        let (changed, _) = p.build(&[]);
        assert!(changed.contains("\"new\""), "{changed}");
        // Force a new plan with a cached unit. include! does not count as a
        // procedural macro expansion, but the staged file is still required.
        let manifest = fs::read_to_string(p.0.join("app/Cargo.toml")).unwrap();
        p.write("app/Cargo.toml", &(manifest + "\n"));
        let (cached, _) = p.build(&[]);
        assert!(
            cached.contains("\"new\"") && !cached.contains("include!"),
            "{cached}"
        );
    }

    #[test]
    fn cargo_rechecks_script_inputs_and_environment() {
        let p = Project::new();
        p.write(
            "app/build.rs",
            r#"fn main() {
            println!("cargo:rerun-if-changed=label.txt");
            println!("cargo:rerun-if-env-changed=SAMPLE_FLAG");
            let label = std::fs::read_to_string("label.txt").unwrap();
            println!("cargo:rustc-env=LABEL={}-{}", label, std::env::var("SAMPLE_FLAG").unwrap());
        }"#,
        );
        for (label, flag) in [("one", "a"), ("two", "a"), ("two", "b")] {
            p.write("app/label.txt", label);
            let out = p.cmd().env("SAMPLE_FLAG", flag).output().unwrap();
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let file = String::from_utf8(out.stdout).unwrap();
            let args = fs::read_to_string(file.trim()).unwrap();
            assert!(args.contains(&format!("LABEL={label}-{flag}")), "{args}");
        }
    }

    #[test]
    fn nested_toolchain_edits_and_incomplete_stdlib_are_not_cache_hits() {
        let p = Project::new();
        let nested = "tools/sources/library/alloc/src/vec.rt";
        p.write(nested, "// v1");
        let first = p.build(&[]).0;
        let dir = Path::new(first.lines().next().unwrap()).parent().unwrap();
        fs::remove_file(dir.join("core.rtc")).unwrap();
        p.build(&[]);
        assert!(dir.join("core.rtc").is_file());
        p.write(nested, "// v2");
        let second = p.build(&[]).0;
        assert_ne!(first.lines().next(), second.lines().next());
        let path = p.0.join("tools/rattle");
        let time = path.metadata().unwrap().modified().unwrap();
        p.write("tools/rattle", &RATTLE.replace("echo built", "echo fresh"));
        fs::File::options()
            .write(true)
            .open(path)
            .unwrap()
            .set_modified(time)
            .unwrap();
        let third = p.build(&[]).0;
        assert_ne!(second.lines().next(), third.lines().next());
    }

    #[test]
    fn a_zero_exit_without_output_cannot_publish_a_previous_build() {
        let p = Project::new();
        p.build(&[]);
        p.write("app/src/main.rs", "fn main() { let changed = 1; }");
        let out = p.cmd().env("SKIP_OUTPUT", "1").output().unwrap();
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("without producing"),
            "{out:?}"
        );
    }

    #[test]
    fn a_daemon_cannot_redirect_a_relative_output_to_its_old_working_directory() {
        let p = Project::new();
        p.write("sample.rs", "fn main() {}");
        for name in ["one", "two"] {
            let dir = p.0.join(name);
            fs::create_dir(&dir).unwrap();
            let out = p
                .cmd()
                .current_dir(&dir)
                .env_remove("DANGER_NO_DAEMON")
                .env("DANGER_DAEMON_IDLE_SECS", "5")
                .args(["--output", "relative"])
                .arg(p.0.join("sample.rs"))
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(dir.join("relative").is_file());
        }
        let _ = run_danger(&["daemon", "stop"], &p.0, &p.0.join("t"), &[]);
    }

    #[test]
    fn bundled_stdlib_built_avoids_rebuilding_until_sources_change() {
        let p = Project::new();
        // First build populates `mir/stdlib-built/<key>` via the stub compiler.
        let first = p.build(&[]).0;
        let built_dir = Path::new(first.lines().next().unwrap())
            .parent()
            .unwrap()
            .to_path_buf();

        // Simulate a bundled `stdlib-built/debug` beside `tools/sources/` inside an
        // installed toolchain, then clear `mir/` completely to prove a cold cache
        // reuses the bundled artifacts without invoking `rattle interface/bodies`.
        let bundled = p.0.join("tools/stdlib-built/debug");
        fs::create_dir_all(&bundled).unwrap();
        for entry in fs::read_dir(&built_dir).unwrap() {
            let entry = entry.unwrap();
            let dst = bundled.join(entry.file_name());
            if entry.file_type().unwrap().is_symlink() {
                let target = fs::read_link(entry.path()).unwrap();
                std::os::unix::fs::symlink(target, dst).unwrap();
            } else {
                fs::copy(entry.path(), dst).unwrap();
            }
        }
        // Compute the matching `.content-sha256` manifest.
        let target_name = if cfg!(target_arch = "aarch64") {
            if cfg!(target_os = "macos") {
                "arm64-macos"
            } else {
                "aarch64-linux"
            }
        } else {
            "x86_64-linux"
        };
        let hash_of = |path: &Path| -> String {
            let out = Command::new("shasum")
                .args(["-a", "256"])
                .arg(path)
                .output()
                .or_else(|_| Command::new("sha256sum").arg(path).output())
                .unwrap();
            String::from_utf8(out.stdout)
                .unwrap()
                .split_whitespace()
                .next()
                .unwrap()
                .to_string()
        };
        let mut manifest = format!(
            "stdlib-content-v1\ntarget={target_name}\nrelease=false\nrattle={}\n",
            hash_of(&p.0.join("tools/rattle"))
        );
        let mut crates = ["access", "alloc", "core", "global", "heap", "os", "std"];
        crates.sort();
        for name in crates {
            let rel = format!("{name}/src/lib.rt");
            let sha = hash_of(&p.0.join("tools/sources/library").join(&rel));
            manifest.push_str(&format!("{rel}={sha}\n"));
        }
        let manifest_path = p.0.join("manifest-tmp.txt");
        fs::write(&manifest_path, manifest).unwrap();
        fs::write(
            bundled.join(".content-sha256"),
            format!("{}\n", hash_of(&manifest_path)),
        )
        .unwrap();

        // Wipe `mir/` so ONLY the bundled stdlib is available.
        fs::remove_dir_all(p.0.join("mir")).unwrap();
        let bundled_canon = bundled.canonicalize().unwrap();
        let second = p.build(&[]).0;
        let second_path = Path::new(second.lines().next().unwrap())
            .canonicalize()
            .unwrap();
        assert!(
            second_path.starts_with(&bundled_canon),
            "expected bundled stdlib hit under {}, got:\n{second}",
            bundled_canon.display()
        );
        assert!(
            bundled.join(".key").is_file(),
            "bundled stdlib should stamp .key"
        );
        assert!(
            !p.0.join("mir/stdlib-built").exists(),
            "should not rebuild into mir/"
        );

        // Editing a nested library file must invalidate BOTH `.key` and `.content-sha256`
        // and fall back to rebuilding into `mir/stdlib-built/`.
        p.write("tools/sources/library/core/src/extra.rt", "// edited");
        let third = p.build(&[]).0;
        let third_path = Path::new(third.lines().next().unwrap())
            .canonicalize()
            .unwrap();
        assert!(
            !third_path.starts_with(&bundled_canon),
            "edited stdlib must not reuse bundled stdlib:\n{third}"
        );
    }
}
