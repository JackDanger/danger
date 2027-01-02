#[path = "support/start.rs"]
mod start;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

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
    let out = start::with_toolchain()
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

fn run_danger(args: &[&str], cwd: &Path, target_dir: &Path, extra_env: &[(&str, &str)]) -> std::process::Output {
    let mut cmd = start::with_toolchain();
    cmd.args(args)
        .current_dir(cwd)
        .env("DANGER_TARGET_DIR", target_dir)
        .env("MIR_CACHE", shared_mir_cache())
        .env_remove("DANGER_NO_DAEMON")
        // Among the machine's daemons, this one could be stopped for another's sake, or another for its.
        .env("DANGER_DAEMON_REGISTRY_DIR", target_dir.join("registry"))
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
    assert!(help.status.success(), "stderr: {}", String::from_utf8_lossy(&help.stderr));
    let stdout = String::from_utf8_lossy(&help.stdout);
    assert!(stdout.contains("danger daemon <status|stop [--all]>"), "stdout: {stdout}");

    let status = run_danger(&["daemon", "status"], &dir, &target, &[]);
    assert!(status.status.success(), "stderr: {}", String::from_utf8_lossy(&status.stderr));

    let stop = run_danger(&["daemon", "stop"], &dir, &target, &[]);
    assert!(stop.status.success(), "stderr: {}", String::from_utf8_lossy(&stop.stderr));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn watch_flag_validation() {
    let dir = temp_dir();
    let target = dir.join("t");
    let src = dir.join("a.rs");
    fs::write(&src, "fn main() {}\n").unwrap();

    let bad_cmd = run_danger(&["check", "--watch", src.to_str().unwrap()], &dir, &target, &[]);
    assert!(!bad_cmd.status.success());
    assert!(
        String::from_utf8_lossy(&bad_cmd.stderr).contains("--watch applies only to `danger build`"),
        "stderr: {}",
        String::from_utf8_lossy(&bad_cmd.stderr)
    );

    let bad_backend = run_danger(
        &["build", "--watch", "--backend", "rustc", src.to_str().unwrap()],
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

    let mut child = start::with_toolchain()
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
    let out1 = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, &target, &[]);
    assert!(out1.status.success(), "build 1 failed:\n{}", String::from_utf8_lossy(&out1.stderr));
    let bin1 = PathBuf::from(String::from_utf8_lossy(&out1.stdout).lines().last().unwrap().trim());
    let run1 = Command::new(&bin1).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run1.stdout).trim(), "base:v1");

    let status = run_danger(&["daemon", "status"], &pkg, &target, &[]);
    let running = String::from_utf8_lossy(&status.stdout);
    assert!(running.contains("pid=") && running.contains("cargo:app"), "{running}");
    // These sessions share a public output path. Returning to the original
    // configuration must restore its own image after an alternate build.
    for (features, expected) in [(vec!["--features", "alt"], "alt:v1"), (vec![], "base:v1")] {
        let mut args = vec!["build", "--backend", "rattle", "--unproved"];
        args.extend(features);
        let out = run_danger(&args, &pkg, &target, &[]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let run = Command::new(String::from_utf8_lossy(&out.stdout).trim()).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), expected);
    }

    // 2. Edit main.rs -> incremental rebuild produces new output
    fs::write(
        pkg.join("src/main.rs"),
        "mod helper;\nfn main() { println!(\"v2:{}\", helper::num()); }\n",
    )
    .unwrap();
    fs::write(pkg.join("src/helper.rs"), "pub fn num() -> u32 { 42 }\n").unwrap();
    let out2 = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, &target, &[]);
    assert!(out2.status.success(), "build 2 failed:\n{}", String::from_utf8_lossy(&out2.stderr));
    let bin2 = PathBuf::from(String::from_utf8_lossy(&out2.stdout).lines().last().unwrap().trim());
    let run2 = Command::new(&bin2).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run2.stdout).trim(), "v2:42");

    // 3. Introduce type error -> fails and removes stale binary
    fs::write(pkg.join("src/helper.rs"), "pub fn num() -> u32 { \"nope\" }\n").unwrap();
    let out3 = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, &target, &[]);
    assert!(!out3.status.success(), "expected type error to fail build");
    assert!(!bin2.exists(), "stale executable should be removed on failed incremental build");

    // 4. Fix error -> recovery build succeeds with updated output
    fs::write(pkg.join("src/helper.rs"), "pub fn num() -> u32 { 99 }\n").unwrap();
    let out4 = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, &target, &[]);
    assert!(out4.status.success(), "recovery failed:\n{}", String::from_utf8_lossy(&out4.stderr));
    let run4 = Command::new(&bin2).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run4.stdout).trim(), "v2:99");

    // 5. Custom --output + DANGER_NO_DAEMON=1 fallback
    let custom = dir.join("custom_out");
    let out5 = run_danger(
        &["build", "--backend", "rattle", "--unproved", "--output", custom.to_str().unwrap()],
        &pkg,
        &target,
        &[("DANGER_NO_DAEMON", "1")],
    );
    assert!(out5.status.success(), "NO_DAEMON failed:\n{}", String::from_utf8_lossy(&out5.stderr));
    let run5 = Command::new(&custom).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run5.stdout).trim(), "v2:99");

    // Cleanly stop isolated daemon
    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// Every file below `dir`, by its place there.
fn files_below(dir: &Path) -> std::collections::BTreeMap<PathBuf, Vec<u8>> {
    let (mut found, mut folders) = (std::collections::BTreeMap::new(), vec![dir.to_path_buf()]);
    while let Some(folder) = folders.pop() {
        for entry in fs::read_dir(&folder).unwrap().flatten() {
            if entry.path().is_dir() {
                folders.push(entry.path());
            } else {
                found.insert(entry.path().strip_prefix(dir).unwrap().to_owned(), fs::read(entry.path()).unwrap());
            }
        }
    }
    found
}

/// The staged crates of the only package that was built with this target folder.
fn staged(target: &Path) -> PathBuf {
    let only = |dir: PathBuf| {
        let mut all: Vec<PathBuf> = fs::read_dir(&dir).unwrap().flatten().map(|entry| entry.path()).filter(|path| path.is_dir()).collect();
        assert_eq!(all.len(), 1, "{all:?}");
        all.remove(0)
    };
    only(only(target.join("danger-cargo")).join("inc-stage")).join("units")
}

/// A crate with a build script is staged, so an edit has to reach the copy. That must neither prepare
/// the package again nor leave anything that preparing it afresh would not.
#[test]
fn an_edit_of_a_staged_crate_restages_one_file() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    fs::create_dir_all(pkg.join("src/deep")).unwrap();
    let write = |name: &str, text: &str| fs::write(pkg.join(name), text).unwrap();
    write("Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\nbuild = \"build.rs\"\n");
    write("build.rs", "fn main() { println!(\"cargo:rerun-if-changed=note.txt\"); println!(\"cargo:rustc-env=NOTE={}\", std::fs::read_to_string(\"note.txt\").unwrap().trim()); }\n");
    write("note.txt", "a\n");
    write("src/deep/more.txt", "x");
    let main = |value: u32| format!("mod deep;\n#[cfg(test)]\nmod tests {{ fn unused() {{}} }}\nfn main() {{ println!(\"{{}}:{{}}:{{}}\", env!(\"NOTE\"), deep::value(), {value}); }}\n");
    write("src/main.rs", &main(1));
    write("src/deep/mod.rs", "pub fn value() -> u32 { 10 }\n");

    let build = |expected: &str, is_planned: bool| {
        let out = run_danger(&["build", "--backend", "rattle", "--unproved", "--verbose"], &pkg, &target, &[]);
        let errors = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{errors}");
        let run = Command::new(String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim()).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), expected);
        assert_eq!(errors.contains("fast plan hit"), is_planned, "{expected}: {errors}");
    };
    build("a:10:1", false);
    build("a:10:1", true);
    write("src/main.rs", &main(2));
    build("a:10:2", true);
    write("src/deep/mod.rs", "pub fn value() -> u32 { 20 }\n");
    build("a:20:2", true);

    let fresh = dir.join("fresh");
    let out = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, &fresh, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(files_below(&staged(&target)), files_below(&staged(&fresh)));

    // These need more than the file that was edited.
    write("src/deep/mod.rs", "pub fn value() -> usize { include_str!(\"more.txt\").len() }\n");
    build("a:1:2", false);
    write("src/deep/more.txt", "xyz");
    build("a:3:2", false);
    write("note.txt", "b\n");
    build("b:3:2", false);
    write("src/main.rs", &main(3));
    build("b:3:3", true);

    for target in [&target, &fresh] {
        let _ = run_danger(&["daemon", "stop"], &pkg, target, &[]);
    }
    let _ = fs::remove_dir_all(&dir);
}

/// Files that come, move and go are staged by themselves, and leave what preparing the package afresh
/// does. The first package is staged for its build script, and the compiler reads the second one itself.
#[test]
fn files_come_and_go_without_staging_the_others() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    for has_script in [true, false] {
        let dir = temp_dir();
        let (pkg, target) = (dir.join("app"), dir.join("t"));
        let write = |name: &str, text: &str| {
            fs::create_dir_all(pkg.join(name).parent().unwrap()).unwrap();
            fs::write(pkg.join(name), text).unwrap();
        };
        write("Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n");
        if has_script {
            write("build.rs", "fn main() { println!(\"cargo:rerun-if-changed=build.rs\"); println!(\"cargo:rustc-env=NOTE=a\"); }\n");
        }
        let main = |modules: &str, value: &str| write("src/main.rs", &format!("{modules}\nfn main() {{ println!(\"{{}}\", {value}); }}\n"));
        main("", "1");

        let run = |target: &Path| {
            let out = run_danger(&["build", "--backend", "rattle", "--unproved", "--verbose"], &pkg, target, &[]);
            (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
        };
        let build = |expected: &str, is_planned: bool| {
            let (is_built, program, errors) = run(&target);
            assert!(is_built, "{errors}");
            let run = Command::new(program.lines().last().unwrap().trim()).output().unwrap();
            assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), expected);
            assert_eq!(errors.contains("fast plan hit"), is_planned, "{expected}: {errors}");
        };
        let mut count = 0;
        let mut as_afresh = || {
            count += 1;
            let fresh = dir.join(format!("fresh{count}"));
            let (is_built, _, errors) = run(&fresh);
            assert!(is_built, "{errors}");
            if has_script {
                assert_eq!(files_below(&staged(&target)), files_below(&staged(&fresh)));
            }
            let _ = run_danger(&["daemon", "stop"], &pkg, &fresh, &[]);
        };
        build("1", false);

        write("src/one.rs", "pub fn value() -> u32 { 10 }\n");
        write("src/deep/er/two.rs", "pub fn value() -> u32 { 20 }\n");
        main("mod one; mod deep { pub mod er { pub mod two; } }", "one::value() + deep::er::two::value()");
        build("30", true);
        write("src/one.rs", "pub fn value() -> u32 { 11 }\n");
        build("31", true);
        as_afresh();

        fs::rename(pkg.join("src/one.rs"), pkg.join("src/uno.rs")).unwrap();
        main("mod uno; mod deep { pub mod er { pub mod two; } }", "uno::value() + deep::er::two::value()");
        build("31", true);
        fs::remove_file(pkg.join("src/deep/er/two.rs")).unwrap();
        let (is_built, _, errors) = run(&target);
        assert!(!is_built && errors.contains("two"), "a file that is gone was still found: {errors}");
        main("mod uno;", "uno::value()");
        assert!(run(&target).0);
        build("11", true);
        as_afresh();

        // Another package, and folders that no build of this one looks in.
        write("inner/Cargo.toml", "[package]\nname = \"inner\"\nversion = \"0.1.0\"\n[workspace]\n");
        write("inner/src/lib.rs", "pub fn unused() {}\n");
        write("tests/whole.rs", "fn unused() {}\n");
        build("11", true);
        as_afresh();

        // These need more than the file that came or went.
        write("src/three.rs", "pub fn value() -> usize { include_str!(\"uno.rs\").len() }\n");
        main("mod uno; mod three;", "uno::value() as usize + three::value() * 0");
        build("11", false);
        write("src/bin/other.rs", "fn main() {}\n");
        let (_, _, errors) = run(&target);
        assert!(!errors.contains("fast plan hit"), "{errors}");
        fs::remove_file(pkg.join("src/bin/other.rs")).unwrap();
        let (_, _, errors) = run(&target);
        assert!(!errors.contains("fast plan hit"), "{errors}");

        let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
        let _ = fs::remove_dir_all(&dir);
    }
}

/// A module that goes takes all of its own with it, and one that comes back by an earlier name counts as new.
#[test]
fn modules_that_go_and_come_back_are_as_in_a_fresh_build() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("pkg"), dir.join("t"));
    let write = |file: &str, text: &str| {
        let path = pkg.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    };
    let build = || run_danger(&["fast"], &pkg, &target, &[]);
    let gives = |expected: &str, what: &str| {
        let out = build();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{what}: {stderr}");
        let program = Command::new(String::from_utf8_lossy(&out.stdout).trim()).arg("fail").output().unwrap();
        let (said, error) = (String::from_utf8_lossy(&program.stdout), String::from_utf8_lossy(&program.stderr));
        let place = error.lines().find_map(|line| line.split_once("panicked at ")).map_or("", |it| it.1);
        let place = place.split_once("/pkg/").map_or(place, |it| it.1);
        assert_eq!(format!("{} {}", said.trim(), place.trim_end_matches(':')), expected, "{what}: {stderr}");
    };
    let fails = |said: &str, what: &str| {
        let out = build();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains(said), "{what}: {stderr}");
    };
    let code = "pub struct Own(pub u32);\n\
        impl crate::Shape for Own { fn area(&self) -> u32 { self.0 } }\n\
        impl crate::Shape for [u8; 3] { fn area(&self) -> u32 { 3 } }\n\
        pub fn value(x: u32) -> u32 { assert!(x != 7); crate::area(&Own(x)) + crate::area(&[0u8; 3]) }\n";
    let main = |module: &str, user: &str| {
        format!(
            "{module}\nmod user;\npub trait Shape {{ fn area(&self) -> u32; }}\n\
             pub fn area(it: &dyn Shape) -> u32 {{ it.area() }}\n\
             fn main() {{ println!(\"{{}}\", user::run(1)); if std::env::args().len() > 1 {{ {user}; }} }}\n"
        )
    };
    let uses = |path: &str| write("src/user.rs", &format!("pub fn run(x: u32) -> u32 {{ crate::{path}::value(x) }}\n"));

    write("Cargo.toml", "[package]\nname = \"goes\"\nversion = \"0.1.0\"\nedition = \"2021\"\n");
    for (name, earlier) in [("one", ""), ("two", "one"), ("one", "two"), ("two", "one")] {
        if !earlier.is_empty() {
            fs::remove_file(pkg.join(format!("src/{earlier}.rs"))).unwrap();
        }
        write(&format!("src/{name}.rs"), code);
        uses(name);
        write("src/main.rs", &main(&format!("mod {name};"), &format!("{name}::value(7)")));
        gives(&format!("4 src/{name}.rs:4:31"), &format!("a file is `{name}` after `{earlier}`"));
    }

    fs::remove_file(pkg.join("src/two.rs")).unwrap();
    write("src/main.rs", &main(&format!("mod three {{\n{code}}}"), "three::value(7)"));
    fails("two", "a module that is gone still has a user");
    uses("three");
    gives("4 src/main.rs:5:31", "the module is in `main`");

    write("src/main.rs", &main("mod four { pub fn value(x: u32) -> u32 { x + 40 } }", "area(&[0u8; 3])"));
    uses("four");
    fails("Shape", "an impl went with its module");
    write("src/main.rs", &main("mod four { pub fn value(x: u32) -> u32 { x + 40 } }", "panic!()"));
    gives("41 src/main.rs:5:75", "nothing is left of the others");

    run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    fs::remove_dir_all(&dir).unwrap();
}

/// An edit that changes which files there are reads the others from memory, once they are some seconds old.
#[test]
fn a_change_of_files_is_seen_beside_files_that_stay() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("pkg"), dir.join("t"));
    let write = |file: &str, text: &str| {
        let path = pkg.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    };
    let value = |file: &str, n: u32| write(file, &format!("pub fn value() -> u32 {{ {n} }}\n"));
    let main = |names: &[&str]| {
        let mods: String = names.iter().map(|it| format!("mod {it};\n")).collect();
        let sum: Vec<String> = names.iter().map(|it| format!("{it}::value()")).collect();
        write("src/main.rs", &format!("{mods}fn main() {{ println!(\"{{}}\", {}); }}\n", sum.join(" + ")));
    };
    let gives = |expected: u32, what: &str| {
        let out = run_danger(&["fast"], &pkg, &target, &[]);
        let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{what}: {stderr}");
        let program = Command::new(stdout.trim()).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&program.stdout).trim(), expected.to_string(), "{what}: {stderr}");
    };
    let fails = |said: &str, what: &str| {
        let out = run_danger(&["fast"], &pkg, &target, &[]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains(said), "{what}: {stderr}");
    };
    let settle = || std::thread::sleep(std::time::Duration::from_secs(5));

    write("Cargo.toml", "[package]\nname = \"comes\"\nversion = \"0.1.0\"\nedition = \"2021\"\n");
    value("src/a.rs", 1);
    value("src/b.rs", 10);
    write("src/c.rs", "pub mod inner;\npub fn value() -> u32 { inner::value() }\n");
    value("src/c/inner.rs", 100);
    write("src/d.rs", "pub fn value() -> u32 { include_str!(\"d.txt\").len() as u32 * 1000 }\n");
    write("src/d.txt", "1");
    main(&["a", "b", "c", "d"]);
    gives(1111, "the first build");

    for is_old in [false, true] {
        let when = if is_old { "old files" } else { "new files" };
        let pause = || if is_old { settle() };
        pause();
        value("src/a/mod.rs", 2);
        fails("src/a", &format!("{when}: a second file for a module"));
        fs::remove_file(pkg.join("src/a/mod.rs")).unwrap();
        gives(1111, &format!("{when}: the second file is gone"));

        pause();
        fs::rename(pkg.join("src/a.rs"), pkg.join("src/a/mod.rs")).unwrap();
        gives(1111, &format!("{when}: a module's file moves into its folder"));
        value("src/a/mod.rs", 3);
        gives(1113, &format!("{when}: an edit where it is now"));
        fs::rename(pkg.join("src/a/mod.rs"), pkg.join("src/a.rs")).unwrap();
        value("src/a.rs", 1);
        gives(1111, &format!("{when}: and back"));

        pause();
        fs::remove_file(pkg.join("src/c/inner.rs")).unwrap();
        fails("inner", &format!("{when}: a module's file goes away"));
        value("src/c/inner.rs", 200);
        gives(1211, &format!("{when}: it is back with another text"));

        pause();
        value("src/e.rs", 10_000);
        value("src/b.rs", 20);
        write("src/d.txt", "12");
        main(&["a", "b", "c", "d", "e"]);
        gives(12_221, &format!("{when}: a new file, an edit of another and of an included one"));

        pause();
        fs::remove_file(pkg.join("src/e.rs")).unwrap();
        value("src/c/inner.rs", 100);
        value("src/b.rs", 10);
        write("src/d.txt", "1");
        main(&["a", "b", "c", "d"]);
        gives(1111, &format!("{when}: and all of that undone"));
    }
    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// A build script that names no input runs once after each edit, and what it does then is used.
#[test]
fn an_edit_runs_a_build_script_that_names_no_input() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    fs::create_dir_all(pkg.join("src")).unwrap();
    let write = |name: &str, text: &str| fs::write(pkg.join(name), text).unwrap();
    write("Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\ndescription = \"it's `one`\"\n");
    write(
        "build.rs",
        r#"use std::{env, fs, io::Write};
        fn main() {
            let made = format!("pub const MADE: u32 = {};", fs::read_to_string("made.txt").unwrap().trim());
            fs::write(env::var("OUT_DIR").unwrap() + "/made.rs", made).unwrap();
            println!("cargo:rustc-env=NOTE={}{}", fs::read_to_string("note.txt").unwrap().trim(), env::var("TARGET").unwrap().len() > 3);
            assert_eq!(env::var("CARGO_PKG_DESCRIPTION").unwrap(), "it's `one`");
            writeln!(fs::OpenOptions::new().create(true).append(true).open("../runs").unwrap(), "run").unwrap();
        }"#,
    );
    write("note.txt", "a");
    write("made.txt", "1");
    write("src/main.rs", "mod value;\ninclude!(concat!(env!(\"OUT_DIR\"), \"/made.rs\"));\nfn main() { println!(\"{}:{}:{}\", env!(\"NOTE\"), MADE, value::value()); }\n");
    let value = |value: u32| write("src/value.rs", &format!("pub fn value() -> u32 {{ {value} }}\n"));
    value(1);

    let runs = || fs::read_to_string(dir.join("runs")).unwrap().lines().count();
    let build = |expected: &str, is_planned: bool, more: usize| {
        let before = if dir.join("runs").exists() { runs() } else { 0 };
        let out = run_danger(&["fast", "--verbose"], &pkg, &target, &[]);
        let errors = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{errors}");
        let run = Command::new(String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim()).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), expected);
        assert_eq!(errors.contains("fast plan hit"), is_planned, "{expected}: {errors}");
        assert_eq!(runs() - before, more, "{expected}");
    };
    build("atrue:1:1", false, 1);
    build("atrue:1:1", true, 0);
    value(2);
    build("atrue:1:2", true, 1);
    value(3);
    build("atrue:1:3", true, 1);
    build("atrue:1:3", true, 0);
    // It does something else, which is taken over as it is.
    write("note.txt", "bc");
    build("bctrue:1:3", false, 1);
    write("made.txt", "22");
    build("bctrue:22:3", true, 1);
    value(4);
    build("bctrue:22:4", true, 1);

    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// The first call of foreign code, and each of another function, need a new image. None needs a build script.
#[test]
fn foreign_calls_come_and_go() {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n").unwrap();
    let steps = [
        ("fn main() { println!(\"none\"); }", "none"),
        ("extern \"C\" { fn abs(x: i32) -> i32; } fn main() { println!(\"{}\", unsafe { abs(-3) }); }", "3"),
        ("extern \"C\" { fn abs(x: i32) -> i32; } fn main() { println!(\"{}\", unsafe { abs(-4) }); }", "4"),
        ("extern \"C\" { fn abs(x: i32) -> i32; fn labs(x: i64) -> i64; } fn main() { println!(\"{}\", unsafe { labs(-5) + abs(1) as i64 }); }", "6"),
        ("fn main() { println!(\"no more\"); }", "no more"),
    ];
    for (source, expected) in steps {
        fs::write(pkg.join("src/main.rs"), source).unwrap();
        for _ in 0..2 {
            let out = run_danger(&["fast"], &pkg, &target, &[]);
            assert!(out.status.success(), "{expected}: {}", String::from_utf8_lossy(&out.stderr));
            let run = Command::new(String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim()).output().unwrap();
            assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), expected);
        }
    }
    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// Each edit is to a file that a source includes, alone or with one of the source itself.
#[test]
fn an_edit_to_an_included_file_reaches_what_includes_it() {
    if !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n").unwrap();
    let write = |name: &str, text: &str| fs::write(pkg.join("src").join(name), text).unwrap();
    let texts = |after: &str| {
        write("texts.rs", &format!(
            "pub const SIZE: usize = include_str!(\"a\").len();\n\
             pub static BYTES: &[u8] = include_bytes!(\"b\");\n\
             pub fn both() -> &'static str {{ static KEPT: u8 = 0; let _ = KEPT; concat!(include_str!(\"a\"), \"-\", include_str!(\"b\")) }}\n\
             macro_rules! make {{ ($n:ident) => {{ pub fn $n() -> &'static str {{ include_str!(\"a\") }} }} }}\nmake!(made);\n\
             pub fn after() -> &'static str {{ \"{after}\" }}\n"
        ))
    };
    write("main.rs", "mod texts;\nfn main() { println!(\"{} {:?} {} {} {}\", texts::SIZE, texts::BYTES, texts::both(), texts::made(), texts::after()); }\n");
    texts("one");
    write("a", "a");
    write("b", "b");
    let run = |expected: &str| {
        let out = run_danger(&["fast"], &pkg, &target, &[]);
        assert!(out.status.success(), "{expected}: {}", String::from_utf8_lossy(&out.stderr));
        let path = String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim().to_owned();
        assert_eq!(String::from_utf8_lossy(&Command::new(path).output().unwrap().stdout).trim(), expected);
    };

    run("1 [98] a-b a one");
    write("a", "\\\"");
    run("2 [98] \\\"-b \\\" one");
    write("b", "cc");
    run("2 [99, 99] \\\"-cc \\\" one");
    write("a", "a");
    write("b", "b");
    texts("two");
    run("1 [98] a-b a two");
    texts("three");
    run("1 [98] a-b a three");
    write("b", "");
    run("1 [] a- a three");
    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// An optimized build starts programs and calls C, compiles only after a change, and notices each: of the
/// source, of a file that it includes, and of the executable. A file outside the package may be one of them.
#[test]
fn an_optimized_build_runs_again_only_after_a_change() {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n").unwrap();
    let source = |text: &str| fs::write(pkg.join("src/main.rs"), text).unwrap();
    let run = |expected: &str| {
        let out = run_danger(&["build", "--backend", "rattle-o3"], &pkg, &target, &[]);
        assert!(out.status.success(), "{expected}: {}", String::from_utf8_lossy(&out.stderr));
        let path = PathBuf::from(String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim());
        let ran = Command::new(&path).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), expected);
        let made = fs::metadata(&path).unwrap().modified().unwrap();
        (path, made)
    };

    source("fn main() { println!(\"{}\", std::process::Command::new(\"true\").status().unwrap().success()); }");
    run("true");
    source("extern \"C\" { fn abs(x: i32) -> i32; } fn main() { println!(\"{}\", unsafe { abs(-3) }); }");
    let (path, made) = run("3");
    assert_eq!(run("3"), (path.clone(), made), "nothing changed");
    fs::write(&path, "not a program").unwrap();
    run("3");
    fs::remove_file(&path).unwrap();
    run("3");

    fs::write(pkg.join("src/text"), "within").unwrap();
    source("fn main() { println!(\"{}\", include_str!(\"text\")); }");
    run("within");
    fs::write(pkg.join("src/text"), "changed").unwrap();
    run("changed");
    fs::write(dir.join("text"), "outside").unwrap();
    source("fn main() { println!(\"{}\", include_str!(\"../../text\")); }");
    run("outside");
    fs::write(dir.join("text"), "outside, changed").unwrap();
    run("outside, changed");
    let _ = fs::remove_dir_all(&dir);
}

/// Rattle starts while Cargo still checks the root package. A program that rustc refuses still fails, in
/// rustc's words, and so does the next build of it.
#[test]
fn a_first_build_waits_for_what_cargo_says_of_the_root() {
    if !cfg!(target_os = "linux") || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    for (name, manifest, file, source) in [
        ("dep", "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nedition = \"2021\"\n", "lib.rs", "pub fn three() -> u32 { 3 }\n"),
        (
            "app",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\ndep = { path = \"../dep\" }\n",
            "main.rs",
            "#![deny(unused_variables)]\nfn main() { let forgotten = 1; println!(\"{}\", dep::three()); }\n",
        ),
    ] {
        fs::create_dir_all(dir.join(name).join("src")).unwrap();
        fs::write(dir.join(name).join("Cargo.toml"), manifest).unwrap();
        fs::write(dir.join(name).join("src").join(file), source).unwrap();
    }
    for _ in 0..2 {
        let out = run_danger(&["fast"], &pkg, &target, &[]);
        let told = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && told.contains("unused variable: `forgotten`"), "{told}");
    }
    fs::write(pkg.join("src/main.rs"), "fn main() { println!(\"{}\", dep::three()); }\n").unwrap();
    let out = run_danger(&["fast"], &pkg, &target, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let run = Command::new(String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim()).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "3");
    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// Only Cargo's last word tells which features the root package has. `cargo metadata` adds those that other
/// members of the workspace ask for, and a compiler that starts early goes by them.
#[test]
fn a_first_build_has_the_features_that_cargo_gives_the_root() {
    if !cfg!(target_os = "linux") || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    fs::write(dir.join("Cargo.toml"), "[workspace]\nmembers = [\"app\", \"dep\", \"other\"]\nresolver = \"2\"\n").unwrap();
    let head = |name: &str| format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\n");
    let app = "pub fn kind() -> &'static str { if cfg!(feature = \"extra\") { \"extra\" } else { \"plain\" } }\n";
    for (name, more, file, source) in [
        ("dep", "", "lib.rs", "pub fn three() -> u32 { 3 }\n"),
        ("app", "dep = { path = \"../dep\" }\n[features]\nextra = []\n", "lib.rs", app),
        ("app", "dep = { path = \"../dep\" }\n[features]\nextra = []\n", "main.rs", "fn main() { println!(\"{} {}\", app::kind(), dep::three()); }\n"),
        ("other", "app = { path = \"../app\", features = [\"extra\"] }\n", "lib.rs", ""),
    ] {
        fs::create_dir_all(dir.join(name).join("src")).unwrap();
        fs::write(dir.join(name).join("Cargo.toml"), head(name) + more).unwrap();
        fs::write(dir.join(name).join("src").join(file), source).unwrap();
    }
    for _ in 0..2 {
        let out = run_danger(&["fast"], &pkg, &target, &[]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let run = Command::new(String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim()).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "plain 3");
    }
    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// The build goes on when its new daemon ends with the request unread, as one that is stopped to keep
/// to the limit on daemons may.
#[test]
fn a_new_daemon_that_ends_at_once_fails_no_build() {
    let Some(rattle) = std::env::var_os("RATTLE").filter(|_| cfg!(target_os = "linux") && has_local_rattle_toolchain()) else {
        return;
    };
    use std::os::unix::fs::PermissionsExt;
    let dir = temp_dir();
    let (pkg, wrapper) = (dir.join("app"), dir.join("rattle"));
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n").unwrap();
    fs::write(pkg.join("src/main.rs"), "fn main() { println!(\"built\"); }\n").unwrap();
    // Whether the client has connected when the daemon freezes is chance, so try a few times.
    for at in 0..4 {
        let (target, done) = (dir.join(format!("t{at}")), dir.join(format!("done{at}")));
        let script = format!(
            "#!/bin/sh\ncase \" $* \" in *' --incremental '*) if [ ! -e '{0}' ]; then : > '{0}'; \
             kill -STOP $PPID; sleep 0.5; kill -KILL $PPID; exit 1; fi;; esac\nexec '{1}' \"$@\"\n",
            done.display(),
            Path::new(&rattle).display()
        );
        fs::write(&wrapper, script).unwrap();
        fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755)).unwrap();
        let out = run_danger(&["fast"], &pkg, &target, &[("RATTLE", wrapper.to_str().unwrap())]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(done.exists(), "no daemon was started");
        let run = Command::new(String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim()).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "built");
        let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    }
    let _ = fs::remove_dir_all(&dir);
}

/// A library is never linked, so it needs no image, and each edit is still checked.
#[test]
fn a_library_that_calls_foreign_code_is_checked_after_each_edit() {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n").unwrap();
    for (value, compiles) in [("1", true), ("2", true), ("\"3\"", false), ("4", true)] {
        let source = format!("extern \"C\" {{ fn abs(x: i32) -> i32; }}\npub fn it() -> i32 {{ unsafe {{ abs({value}) }} }}\n");
        fs::write(pkg.join("src/lib.rs"), source).unwrap();
        let out = run_danger(&["fast", "--lib", "--verbose"], &pkg, &target, &[]);
        let errors = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), compiles, "{value}: {errors}");
        assert!(value == "1" || errors.contains("fast plan hit"), "{value}: {errors}");
    }
    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// The second build links foreign code from the image that the first one kept. No code of the program refers
/// to the recipe of the struct that `div` returns.
#[test]
fn a_struct_from_foreign_code_is_laid_out_in_every_build() {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) || !has_local_rattle_toolchain() {
        return;
    }
    let Some(rattle) = std::env::var_os("RATTLE") else { return };
    let help = Command::new(rattle).arg("--help").output().unwrap();
    if !String::from_utf8_lossy(&help.stdout).contains("--no-link") {
        eprintln!("skipped: toolchain 0.1.38 and those before it can't do this");
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n").unwrap();
    for value in [17, 18, 19] {
        let source = format!(
            "#[repr(C)] struct Div {{ quot: i32, rem: i32 }}\n\
             extern \"C\" {{ fn div(a: i32, b: i32) -> Div; }}\n\
             fn main() {{ let it = unsafe {{ div({value}, 5) }}; println!(\"{{}} {{}}\", it.quot, it.rem); }}\n"
        );
        fs::write(pkg.join("src/main.rs"), source).unwrap();
        let out = run_danger(&["fast"], &pkg, &target, &[("DANGER_NO_DAEMON", "1")]);
        assert!(out.status.success(), "{value}: {}", String::from_utf8_lossy(&out.stderr));
        let program = String::from_utf8(out.stdout).unwrap();
        let said = Command::new(program.trim()).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&said.stdout), format!("3 {}\n", value - 15));
    }
    let _ = fs::remove_dir_all(&dir);
}

/// A table that the compiler computes is kept for as long as all that it is made of is the same.
/// The length of an array in a struct is part of its type. Lent as a struct that ends in a slice, it had no
/// length, and its elements were read as the slice's address and length.
#[test]
fn an_array_in_a_struct_is_never_read_as_a_slice() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let target = dir.join("t");
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("Cargo.toml"), "[package]\nname = \"tails\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[workspace]\n").unwrap();
    let fast = |main: &str| {
        let row = "struct Row<T: ?Sized> { number: usize, seats: T }\nconst fn none() -> &'static mut [u64] { &mut [] }\n";
        fs::write(dir.join("src/main.rs"), format!("{row}fn main() {{ {main} }}\n")).unwrap();
        run_danger(&["fast"], &dir, &target, &[])
    };
    for lent in ["let lent: &Row<[u64]> = &row;", "let lent = unsafe { &*(&row as *const Row<[u64; 2]> as *const Row<[u64]>) };"] {
        let out = fast(&format!("let row = Row {{ number: 1, seats: [7u64, 3] }}; {lent} println!(\"{{}} {{}}\", lent.number, lent.seats.len());"));
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && said.contains("a struct that ends in a slice"), "{lent}\n{said}");
    }
    let out = fast("let held = [7u64, 3]; let row = Row { number: 1, seats: &held[..] }; let lent: &Row<&[u64]> = &row; println!(\"{} {} {}\", lent.number, lent.seats.len(), none().len());");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let ran = Command::new(String::from_utf8_lossy(&out.stdout).trim()).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "1 2 0\n");
    let _ = run_danger(&["daemon", "stop"], &dir, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// The bound of `run` and the clause of `CondTimed` both lead to the lock's impl of `Timed`, as in `lock_api`.
#[test]
fn a_reference_to_an_associated_type_is_one_by_either_bound() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let target = dir.join("t");
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("Cargo.toml"), "[package]\nname = \"routes\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[workspace]\n").unwrap();
    let traits = "trait Timed { type Span; type Other; fn make(&self) -> Self::Span; }
trait Cond { type Lock; }
trait CondTimed: Cond where Self::Lock: Timed {
    fn push(s: &mut <Self::Lock as Timed>::Span);
    fn same<'a>(s: &'a <Self::Lock as Timed>::Span) -> &'a <Self::Lock as Timed>::Span;
    fn size(s: &<Self::Lock as Timed>::Span) -> usize;
}
struct L;
impl Timed for L { type Span = (u64, String); type Other = [u8; 99]; fn make(&self) -> (u64, String) { (4, \"ab\".into()) } }
struct C;
impl Cond for C { type Lock = L; }
impl CondTimed for C {
    fn push(s: &mut (u64, String)) { s.0 += 1; s.1.push('x'); }
    fn same<'a>(s: &'a (u64, String)) -> &'a (u64, String) { s }
    fn size(s: &(u64, String)) -> usize { s.0 as usize + s.1.len() }
}
";
    let fast = |run: &str| {
        fs::write(dir.join("src/main.rs"), format!("{traits}fn run<C: CondTimed>(l: &C::Lock, other: <C::Lock as Timed>::Other) -> usize where C::Lock: Timed {{ {run} }}\nfn main() {{ println!(\"{{}}\", run::<C>(&L, [0; 99])); }}\n")).unwrap();
        run_danger(&["fast"], &dir, &target, &[])
    };
    for (run, why) in [
        ("C::size(&other)", "expected"),
        ("let r; { let s = l.make(); r = C::same(&s); } C::size(r)", "dropped while it is borrowed"),
        ("let mut s = l.make(); let r = C::same(&s); C::push(&mut s); C::size(r)", "already borrowed"),
    ] {
        let out = fast(run);
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && said.contains(why), "{run}\n{said}");
    }
    let out = fast("let mut s = l.make(); C::push(&mut s); { let m = &mut s; C::push(m); C::push(m); } C::size(C::same(&s))");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let ran = Command::new(String::from_utf8_lossy(&out.stdout).trim()).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "12\n");
    let _ = run_danger(&["daemon", "stop"], &dir, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_computed_table_outlives_edits_of_other_code() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    fs::create_dir_all(pkg.join("src")).unwrap();
    let write = |name: &str, text: &str| fs::write(pkg.join(name), text).unwrap();
    write("Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n");
    let table = |start: u64, factor: u64, step: &str| {
        format!(
            "const START: u64 = {start};\n\
             pub struct Mix {{ factor: u64 }}\n\
             impl Mix {{ const fn next(&self, x: u64) -> u64 {{ x.wrapping_mul(self.factor) {step} }} }}\n\
             static MIX: Mix = Mix {{ factor: {factor} }};\n\
             const fn filled() -> [u64; 512] {{\n\
             let mix = Mix {{ factor: {factor} }};\n\
             let (mut all, mut i, mut x) = ([0; 512], 0, START);\n\
             while i < 512 {{ let mut k = 0; while k < 400 {{ x = mix.next(x); k += 1; }} all[i] = x; i += 1; }}\n\
             all }}\n\
             pub static TABLE: [u64; 512] = filled();\n\
             pub fn again() -> u64 {{ let mut x = START; let mut k = 0; while k < 512 * 400 {{ x = MIX.next(x); k += 1; }} x }}\n"
        )
    };
    let main = |value: u32| {
        format!(
            "mod table;\nfn promoted() -> &'static [u32; 2] {{ &[{value}, 7] }}\n\
             fn main() {{ const HERE: u32 = {value}; assert_eq!(promoted()[0], HERE);\n\
             println!(\"{{HERE}} {{}}\", table::TABLE[511] == table::again()); }}\n"
        )
    };
    write("src/table.rs", &table(1, 3, "^ 5"));
    write("src/main.rs", &main(1));

    // Rattle writes, for each build, how many computed values it took from an earlier one and how
    // many steps its interpreter ran (`RATTLE_KEPT_LOG`), so the test reads the work done, not how
    // long a busy machine took.
    let log = dir.join("kept.log");
    let log_env = log.to_str().unwrap().to_owned();
    // An older toolchain writes no line, or `kept N` without the steps. The test then has nothing to
    // count, so it says why and stops; with a toolchain that counts the steps it asserts.
    let build = |expected: &str| -> Option<(u64, u64)> {
        let before = fs::read_to_string(&log).unwrap_or_default().lines().count();
        let out = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, &target, &[("RATTLE_KEPT_LOG", &log_env)]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let run = Command::new(String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim()).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), expected);
        let text = fs::read_to_string(&log).unwrap_or_default();
        let lines: Vec<&str> = text.lines().skip(before).collect();
        let mut sum = (0, 0);
        for line in &lines {
            let words: Vec<&str> = line.split_whitespace().collect();
            let ["kept", k, "steps", s] = words[..] else { return None };
            sum = (sum.0 + k.parse::<u64>().unwrap(), sum.1 + s.parse::<u64>().unwrap());
        }
        (!lines.is_empty()).then_some(sum)
    };
    if build("1 true").is_none() {
        eprintln!(
            "skipped: the Rattle toolchain writes no `kept K steps S` line to RATTLE_KEPT_LOG, so it is older than 7ac14709e, which counts the interpreter's steps. Name a newer one with DANGER_TOOLCHAIN"
        );
        let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
        let _ = fs::remove_dir_all(&dir);
        return;
    }
    let counted = |expected: &str| build(expected).expect("the toolchain counted the first build's steps but not this one's");
    let table_edits = [(2, 3, "^ 5"), (2, 11, "^ 5"), (2, 11, "^ 6")].map(|(start, factor, step)| {
        write("src/table.rs", &table(start, factor, step));
        counted("1 true")
    });
    let main_edits = [2, 3, 4].map(|value| {
        write("src/main.rs", &main(value));
        counted(&format!("{value} true"))
    });
    // An edit of the table computes it again. An edit of `main` keeps it: what the interpreter runs
    // then is `main`'s own constants, a small part of the table's cost.
    let least = table_edits.iter().map(|it| it.1).min().unwrap();
    let most = main_edits.iter().map(|it| it.1).max().unwrap();
    assert!(least > 0, "an edit of the table ran no steps: {table_edits:?} (kept, steps) after edits of the table");
    assert!(
        most.saturating_mul(10) < least,
        "an edit of main ran the interpreter about as long as an edit of the table did, so the table was computed again: {main_edits:?} (kept, steps) after edits of main, {table_edits:?} after edits of the table"
    );

    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// An edit of the statements around an item in a body moves the item, and an edit of a value reaches
/// only what computed with it. Each build after one has to give what a build from nothing does: the program's output, or the errors and where they are.
#[test]
fn edits_around_items_in_bodies_match_fresh_builds() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir();
    let (pkg, target) = (dir.join("app"), dir.join("t"));
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n").unwrap();
    let mut text = String::from(
        "macro_rules! constant { ($n:ident) => { const $n: u32 = 9; } }\n\
         fn outer(x: u32) -> u32 { x + 1 }\n\
         fn early() -> u32 {\n    constant!(NINE);\n    // early\n    NINE\n}\n\
         fn sums(start: u32) -> u32 {\n    let mut sum = start;\n    // before\n\
             \x20   const FACTOR: u32 = 3;\n\
             \x20   fn inner(x: u32) -> u32 { outer(x) * FACTOR }\n\
             \x20   // between\n\
             \x20   if sum > 0 {\n        // deep\n        struct Pair(u32, u32);\n        let pair = Pair(1, FACTOR);\n        sum += pair.0 + pair.1;\n    }\n\
             \x20   sum + inner(start)\n}\n\
         fn main() { println!(\"{} {}\", sums(1), early()); }\n",
    );
    let build = |target: &Path| {
        let out = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, target, &[]);
        if out.status.success() {
            let run = Command::new(String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim()).output().unwrap();
            return String::from_utf8(run.stdout).unwrap();
        }
        let errors = String::from_utf8(out.stderr).unwrap();
        errors.lines().filter(|line| !line.starts_with("danger: ")).map(|line| format!("{line}\n")).collect()
    };
    fs::write(pkg.join("src/main.rs"), &text).unwrap();
    assert_eq!(build(&target).trim(), "11 9");
    let edits = [
        ("// before", "sum += 1;\n    sum += 1;", "13 9"),
        ("outer(x: u32)", "outer(x: u64)", "main.rs:13:"),
        ("// between", "sum += 2;\n", "main.rs:13:"),
        ("outer(x: u64)", "outer(x: u32)", "15 9"),
        ("// deep", "sum += 5;", "20 9"),
        ("// early", "let _ = 1;", "20 9"),
        ("sum += 5;", "let outer = 1; sum += outer;", "16 9"),
        ("sum += 1;\n    sum += 1;", "let outer = 1; sum += outer;", "can't use the variables around it"),
        ("let outer = 1; sum += outer;\n    const", "{ const EXTRA: u32 = 7; sum += EXTRA; }\n    const", "21 9"),
        ("* FACTOR", "* FACTOR + 1", "22 9"),
        ("FACTOR: u32 = 3;", "FACTOR: u32 = 4;", "25 9"),
        ("outer(x) * FACTOR", "outer(x) * 3 * FACTOR", "41 9"),
        (
            "fn outer(x: u32) -> u32 { x + 1 }",
            "const STEP: u32 = step(2);\nconst fn step(x: u32) -> u32 { x }\nfn outer(x: u32) -> u32 { x + STEP }",
            "53 9",
        ),
        ("step(x: u32) -> u32 { x }", "step(x: u32) -> u32 { x + 1 }", "65 9"),
        ("step(2);", "step(3 - 4);", "main.rs:2:"),
        ("step(3 - 4);", "step(0);", "41 9"),
    ];
    for (at, (old, new, expected)) in edits.into_iter().enumerate() {
        assert!(text.contains(old), "{old}");
        text = text.replacen(old, new, 1);
        fs::write(pkg.join("src/main.rs"), &text).unwrap();
        let (rebuilt, fresh) = (build(&target), build(&dir.join(format!("fresh{at}"))));
        assert!(fresh.contains(expected), "{new}: {fresh}");
        assert_eq!(rebuilt, fresh, "{new}");
        let _ = run_danger(&["daemon", "stop"], &pkg, &dir.join(format!("fresh{at}")), &[]);
    }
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
        &["build", "--backend", "rattle", "--unproved", rs.to_str().unwrap()],
        &dir,
        &target,
        &[],
    );
    assert!(out1.status.success(), "standalone 1 failed:\n{}", String::from_utf8_lossy(&out1.stderr));
    let bin = PathBuf::from(String::from_utf8_lossy(&out1.stdout).lines().last().unwrap().trim());
    let run1 = Command::new(&bin).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run1.stdout).trim(), "standalone=1");

    fs::write(&rs, "fn main() { println!(\"standalone=2\"); }\n").unwrap();
    let out2 = run_danger(
        &["build", "--backend", "rattle", "--unproved", rs.to_str().unwrap()],
        &dir,
        &target,
        &[],
    );
    assert!(out2.status.success(), "standalone 2 failed:\n{}", String::from_utf8_lossy(&out2.stderr));
    let status = run_danger(&["daemon", "status"], &dir, &target, &[]);
    let running = String::from_utf8_lossy(&status.stdout);
    assert!(running.contains("pid=") && running.contains("file:prog"), "{running}");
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
            fs::set_permissions(p.0.join("tools/rattle"), fs::Permissions::from_mode(0o755)).unwrap();
            // An installed kit can have a manifest without covering edits to
            // individual compiler or library files.
            p.write("tools/manifest.txt", "installed");
            for name in ["core", "os", "access", "heap", "global", "alloc", "std"] {
                p.write(&format!("tools/sources/library/{name}/src/lib.rt"), "// stub");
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
            self.cmd_of("rattle")
        }

        fn cmd_of(&self, backend: &str) -> Command {
            let mut cmd = start::with_toolchain();
            cmd.current_dir(self.0.join("app"))
                .env_remove("DANGER_BUILD_HOST").env_remove("DANGER_TOOLCHAIN")
                .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
                .env("DANGER_TARGET_DIR", self.0.join("t"))
                .env("CARGO_NET_OFFLINE", "true")
                // Danger reads what Cargo says, and a user may have asked for this.
                .env("CARGO_TERM_COLOR", "always")
                .env("MIR_CACHE", self.0.join("mir"))
                .env("RATTLE", self.0.join("tools/rattle"))
                .env("RATTLE_SOURCES", self.0.join("tools/sources"))
                .env("DANGER_NO_DAEMON", "1")
                .args(["build", "--backend", backend, "--unproved", "--verbose"]);
            cmd
        }

        fn build(&self, args: &[&str]) -> (String, String) {
            Self::built(self.cmd().args(args))
        }

        fn built(cmd: &mut Command) -> (String, String) {
            let out = cmd.output().unwrap();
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
        assert!(source.contains("changed") && log.contains("fast plan hit"), "{source}\n{log}");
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
        fs::File::options().write(true).open(&path).unwrap().set_modified(time).unwrap();
        let (changed, _) = p.build(&[]);
        assert!(changed.contains("\"new\""), "{changed}");
        // Force a new plan with a cached unit. include! does not count as a
        // procedural macro expansion, but the staged file is still required.
        let manifest = fs::read_to_string(p.0.join("app/Cargo.toml")).unwrap();
        p.write("app/Cargo.toml", &(manifest + "\n"));
        let (cached, _) = p.build(&[]);
        assert!(cached.contains("\"new\"") && !cached.contains("include!"), "{cached}");
    }

    #[test]
    fn an_edit_of_a_file_outside_the_package_reaches_the_one_that_includes_it() {
        let p = Project::new();
        p.write("app/src/main.rs", "const NOTE: &str = include_str!(\"../../note.txt\");\nfn main() {}");
        for note in ["one", "three"] {
            p.write("note.txt", note);
            let (source, _) = p.build(&[]);
            assert!(source.contains(&format!("NOTE: &str = \"{note}\";")), "{source}");
        }
    }

    /// Such a script runs after each edit, and Cargo is asked only if it prints or writes something else.
    #[test]
    fn an_edit_runs_a_build_script_that_names_all_sources() {
        let p = Project::new();
        p.write("app/build/part.rs", "fn part() -> String { std::fs::read_to_string(\"src/part.txt\").unwrap() }");
        p.write("app/build.rs", r#"include!("build/part.rs");
        fn main() {
            println!("cargo:rerun-if-changed=src");
            println!("cargo:rustc-env=PART={}", part());
        }"#);
        p.write("app/src/part.txt", "a");
        let edits = [
            ("app/src/main.rs", "fn main() { let first = 1; }", "PART=a", false),
            ("app/src/main.rs", "fn main() { let second = 2; }", "PART=a", true),
            ("app/src/part.txt", "bc", "PART=bc", false),
            ("app/src/main.rs", "fn main() { let third = 3; }", "PART=bc", true),
            ("app/build/part.rs", "fn part() -> String { \"new\".into() }", "PART=new", false),
        ];
        for (file, text, expected, is_quick) in edits {
            p.write(file, text);
            // A file that changed while Cargo ran is never taken as an input.
            std::thread::sleep(std::time::Duration::from_millis(20));
            let (source, log) = p.build(&[]);
            assert!(source.contains(expected) && (!file.ends_with("main.rs") || source.contains(text)), "{file}: {source}");
            assert_eq!(log.contains("fast plan hit"), is_quick, "{file}: {log}");
        }
    }

    /// The script makes code and data from `words.txt`, and `main.rs` has both in it.
    #[test]
    fn an_edit_of_what_a_build_script_reads_restages_what_it_makes() {
        let p = Project::new();
        p.write("app/build.rs", r#"fn main() {
            println!("cargo:rerun-if-changed=words.txt");
            let words = std::fs::read_to_string("words.txt").unwrap();
            let out = std::path::PathBuf::from(std::env::var("OUT_DIR").unwrap());
            std::fs::write(out.join("words.rs"), format!("const WORDS: &str = {words:?};")).unwrap();
            std::fs::write(out.join("raw.txt"), &words).unwrap();
            if words.contains("more") { std::fs::write(out.join("more.txt"), "").unwrap(); }
            if words.contains("set") { println!("cargo:rustc-env=SET={words}"); }
        }"#);
        let main = |name: &str| {
            format!("include!(\"part.rs\");\ninclude!(concat!(env!(\"OUT_DIR\"), \"/words.rs\"));\nconst RAW: &str = include_str!(concat!(env!(\"OUT_DIR\"), \"/raw.txt\"));\nfn main() {{ let {name} = 1; }}")
        };
        p.write("app/src/part.rs", "const PART: u32 = 1;");
        p.write("app/src/main.rs", &main("first"));
        let edits = [
            ("one", "first", "rattle", false),
            ("two", "first", "rattle", true),
            ("two", "second", "rattle", true),
            // Both backends' plans are made from what the script did last.
            ("two", "second", "rattle-o3", false),
            ("three", "second", "rattle", true),
            ("three", "second", "rattle-o3", true),
            ("more", "second", "rattle", false),
            ("set", "third", "rattle", false),
        ];
        for (at, (words, name, backend, is_quick)) in edits.into_iter().enumerate() {
            p.write("app/words.txt", words);
            p.write("app/src/main.rs", &main(name));
            std::thread::sleep(std::time::Duration::from_millis(20));
            let (source, log) = Project::built(&mut p.cmd_of(backend));
            assert!(source.contains(&format!("WORDS: &str = \"{words}\"")) && source.contains(name), "{at}: {source}\n{log}");
            assert!(source.contains(&format!("RAW: &str = \"{words}\"")), "{at}: {source}");
            assert_eq!(source.contains("SET=set"), words == "set", "{at}: {source}");
            assert_eq!(log.contains("fast plan hit"), is_quick, "{at}: {log}");
            let mut raw = Vec::new();
            find(&p.0.join("t"), "raw.txt", &mut raw);
            let staged: Vec<_> = raw.iter().filter(|path| path.to_string_lossy().contains("inc-stage")).collect();
            assert!(staged.iter().any(|path| fs::read_to_string(path).unwrap() == words), "{at}: {staged:?}");
        }
    }

    fn find(dir: &Path, name: &str, found: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                find(&path, name, found);
            } else if path.file_name().is_some_and(|it| it == name) {
                found.push(path);
            }
        }
    }

    /// `include!` puts the text of `part.rs` in the staged `main.rs`.
    #[test]
    fn an_edit_of_an_included_source_reaches_the_file_that_includes_it() {
        let p = Project::new();
        p.write("app/src/main.rs", "include!(\"part.rs\");\nfn main() {}");
        for value in ["1", "2", "3"] {
            p.write("app/src/part.rs", &format!("const PART: u32 = {value};"));
            p.write("app/src/other.rs", &format!("const OTHER: u32 = {value};"));
            let (source, _) = p.build(&[]);
            assert!(source.contains(&format!("PART: u32 = {value};")), "{source}");
            // An edit of the file that includes it is quick, unless it then includes other files.
            let other = "include!(\"other.rs\");\n";
            for (at, (included, is_quick)) in [(other, false), (other, true), ("", false), ("", true)].into_iter().enumerate() {
                p.write("app/src/main.rs", &format!("include!(\"part.rs\");\n{included}fn main() {{ let edit = {value}{at}; }}"));
                let (source, log) = p.build(&[]);
                assert!(source.contains(&format!("PART: u32 = {value};")) && source.contains(&format!("edit = {value}{at};")), "{source}");
                assert_eq!(source.contains(&format!("OTHER: u32 = {value};")), !included.is_empty(), "{source}");
                assert_eq!(log.contains("fast plan hit"), is_quick, "{value}{at}: {log}");
            }
        }
    }

    /// The macro reads a file of code and one of words, so an edit of either changes what it gives.
    const READS: &str = r##"extern crate proc_macro;
        use proc_macro::TokenStream;
        #[proc_macro_derive(Reads)]
        pub fn reads(item: TokenStream) -> TokenStream {
            let folder = std::env::var("CARGO_MANIFEST_DIR").unwrap();
            let read = |file: &str| std::fs::read_to_string(format!("{folder}/{file}")).unwrap_or_default().replace('"', "'");
            let name = item.to_string().split_whitespace().skip_while(|word| *word != "struct").nth(1).unwrap().trim_end_matches(';').to_string();
            format!("impl {name} {{ const READ: &'static str = \"MARK {} {}\"; }}", read("words.txt"), read("src/other.rs")).parse().unwrap()
        }"##;

    #[test]
    fn an_edit_expands_macros_again_with_all_that_they_read() {
        let p = Project::new();
        p.write("reads/Cargo.toml", "[workspace]\n[package]\nname='reads'\nversion='0.1.0'\nedition='2021'\n[lib]\nproc-macro=true\n[dependencies]\nproc-macro2='1'\n");
        p.write("reads/src/lib.rs", READS);
        p.write("app/Cargo.toml", "[workspace]\n[package]\nname='sample'\nversion='0.1.0'\nedition='2021'\n[dependencies]\nreads={path='../reads'}\n");
        p.write("app/words.txt", "word1");
        p.write("app/src/other.rs", "pub const OTHER: u32 = 1;");
        let main = |name: &str| format!("mod other;\n#[derive(reads::Reads)]\nstruct {name};\nfn main() {{}}");
        p.write("app/src/main.rs", &main("One"));
        let fetched = Command::new("cargo").arg("fetch").current_dir(p.0.join("app")).output().unwrap();
        if !fetched.status.success() {
            eprintln!("skipped, as proc-macro2 is not here: {}", String::from_utf8_lossy(&fetched.stderr));
            return;
        }
        let (first, _) = p.build(&[]);
        assert!(first.contains("impl One") && first.contains("MARK word1 pub const OTHER: u32 = 1;"), "{first}");

        let edits = [
            ("app/src/main.rs", main("Two"), "impl Two", true),
            ("app/src/other.rs", "pub const OTHER: u32 = 2;".into(), "u32 = 2;", true),
            ("app/words.txt", "word2".into(), "MARK word2", false),
            ("app/src/other.rs", "#[derive(reads::Reads)] pub struct Other;".into(), "pub struct Other;", false),
            ("app/src/other.rs", "#[derive(reads::Reads)] pub struct Again;".into(), "pub struct Again;", true),
            ("reads/src/lib.rs", READS.replace("MARK", "SIGN"), "SIGN word2", false),
        ];
        for (file, text, expected, is_quick) in edits {
            p.write(file, &text);
            let (source, log) = p.build(&[]);
            assert!(source.contains(expected), "{file}: {source}");
            assert_eq!(log.contains("fast plan hit"), is_quick, "{file}: {log}");
            let out = p.cmd().env("DANGER_TARGET_DIR", p.0.join("fresh")).output().unwrap();
            let fresh = fs::read_to_string(String::from_utf8(out.stdout).unwrap().trim()).unwrap();
            assert!(source.lines().skip(2).eq(fresh.lines().skip(2)), "{file}: {source}\n{fresh}");
            fs::remove_dir_all(p.0.join("fresh")).unwrap();
        }
    }

    #[test]
    fn cargo_rechecks_script_inputs_and_environment() {
        let p = Project::new();
        p.write("app/build.rs", r#"fn main() {
            println!("cargo:rerun-if-changed=label.txt");
            println!("cargo:rerun-if-env-changed=SAMPLE_FLAG");
            let label = std::fs::read_to_string("label.txt").unwrap();
            println!("cargo:rustc-env=LABEL={}-{}", label, std::env::var("SAMPLE_FLAG").unwrap());
        }"#);
        for (label, flag) in [("one", "a"), ("two", "a"), ("two", "b")] {
            p.write("app/label.txt", label);
            let out = p.cmd().env("SAMPLE_FLAG", flag).output().unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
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
        fs::File::options().write(true).open(path).unwrap().set_modified(time).unwrap();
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
        assert!(String::from_utf8_lossy(&out.stderr).contains("without producing"), "{out:?}");
    }

    #[test]
    fn a_daemon_cannot_redirect_a_relative_output_to_its_old_working_directory() {
        let p = Project::new();
        p.write("sample.rs", "fn main() {}");
        for name in ["one", "two"] {
            let dir = p.0.join(name);
            fs::create_dir(&dir).unwrap();
            let out = p.cmd().current_dir(&dir).env_remove("DANGER_NO_DAEMON")
                .env("DANGER_DAEMON_IDLE_SECS", "5")
                .args(["--output", "relative"]).arg(p.0.join("sample.rs")).output().unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            assert!(dir.join("relative").is_file());
        }
        let _ = run_danger(&["daemon", "stop"], &p.0, &p.0.join("t"), &[]);
    }

    #[test]
    fn bundled_stdlib_built_avoids_rebuilding_until_sources_change() {
        let p = Project::new();
        // First build populates `mir/stdlib-built/<key>` via the stub compiler.
        let first = p.build(&[]).0;
        let built_dir = Path::new(first.lines().next().unwrap()).parent().unwrap().to_path_buf();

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
            if cfg!(target_os = "macos") { "arm64-macos" } else { "aarch64-linux" }
        } else {
            "x86_64-linux"
        };
        let hash_of = |path: &Path| -> String {
            let out = Command::new("shasum").args(["-a", "256"]).arg(path).output()
                .or_else(|_| Command::new("sha256sum").arg(path).output())
                .unwrap();
            String::from_utf8(out.stdout).unwrap().split_whitespace().next().unwrap().to_string()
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
        fs::write(bundled.join(".content-sha256"), format!("{}\n", hash_of(&manifest_path))).unwrap();

        // Wipe `mir/` so ONLY the bundled stdlib is available.
        fs::remove_dir_all(p.0.join("mir")).unwrap();
        let bundled_canon = bundled.canonicalize().unwrap();
        let second = p.build(&[]).0;
        let second_path = Path::new(second.lines().next().unwrap()).canonicalize().unwrap();
        assert!(
            second_path.starts_with(&bundled_canon),
            "expected bundled stdlib hit under {}, got:\n{second}",
            bundled_canon.display()
        );
        assert!(bundled.join(".key").is_file(), "bundled stdlib should stamp .key");
        assert!(!p.0.join("mir/stdlib-built").exists(), "should not rebuild into mir/");

        // Editing a nested library file must invalidate BOTH `.key` and `.content-sha256`
        // and fall back to rebuilding into `mir/stdlib-built/`.
        p.write("tools/sources/library/core/src/extra.rt", "// edited");
        let third = p.build(&[]).0;
        let third_path = Path::new(third.lines().next().unwrap()).canonicalize().unwrap();
        assert!(
            !third_path.starts_with(&bundled_canon),
            "edited stdlib must not reuse bundled stdlib:\n{third}"
        );
    }
}

#[cfg(unix)]
mod daemon_watchdog_tests {
    use super::{start, temp_dir};
    use std::fs;
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::net::UnixStream;
    use std::path::Path;
    use std::process::Child;
    use std::time::{Duration, Instant};

    fn spawn_fake_daemon(dir: &Path, child_script: &str) -> (Child, std::path::PathBuf) {
        let sock = dir.join("d.sock");
        let reg = dir.join("reg");
        fs::create_dir_all(&reg).unwrap();
        let child = start::with_toolchain()
            .args([
                "__rattle-daemon",
                "--sock",
                sock.to_str().unwrap(),
                "--meta",
                dir.join("d.meta").to_str().unwrap(),
                "--err",
                dir.join("d.err").to_str().unwrap(),
                "--config",
                "cfg",
                "--label",
                "fake",
                "--output",
                dir.join("out").to_str().unwrap(),
                "--idle-secs",
                "60",
                "--trim-secs",
                "0",
                "--",
                "/bin/sh",
                "-c",
                child_script,
            ])
            .env("DANGER_DAEMON_REGISTRY_DIR", &reg)
            .spawn()
            .expect("spawn __rattle-daemon");

        let deadline = Instant::now() + Duration::from_secs(3);
        while Instant::now() < deadline {
            if UnixStream::connect(&sock).is_ok() {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        (child, sock)
    }

    fn send_cmd(sock: &Path, cmd: &str) -> String {
        let mut s = UnixStream::connect(sock).expect("connect to fake daemon");
        s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
        s.write_all(cmd.as_bytes()).unwrap();
        s.flush().unwrap();
        let mut line = String::new();
        BufReader::new(s).read_line(&mut line).unwrap();
        line
    }

    fn wait_exit(child: &mut Child, timeout: Duration) -> bool {
        let deadline = Instant::now() + timeout;
        while Instant::now() < deadline {
            if child.try_wait().unwrap().is_some() {
                return true;
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        false
    }

    #[test]
    fn unlinking_socket_terminates_daemon_and_child() {
        let dir = temp_dir();
        let pid_file = dir.join("child.pid");
        let script = format!(
            "echo $$ > '{}'; echo ok; while IFS= read -r _; do echo ok; done",
            pid_file.display()
        );
        let (mut daemon, sock) = spawn_fake_daemon(&dir, &script);
        let pong = send_cmd(&sock, "PING\n");
        assert!(pong.starts_with("PONG "), "got: {pong}");

        // The daemon may answer before its child has written this.
        let mut child_pid = String::new();
        let written_by = Instant::now() + Duration::from_secs(5);
        while !child_pid.ends_with('\n') && Instant::now() < written_by {
            std::thread::sleep(Duration::from_millis(5));
            child_pid = fs::read_to_string(&pid_file).unwrap_or_default();
        }
        let child_pid = child_pid.trim().to_string();
        assert!(!child_pid.is_empty(), "the child never started");
        fs::remove_file(&sock).unwrap();

        let exited = wait_exit(&mut daemon, Duration::from_secs(5));
        if !exited {
            let _ = daemon.kill();
            let _ = daemon.wait();
        }
        assert!(exited, "daemon should exit promptly once its socket is unlinked");

        let alive_deadline = Instant::now() + Duration::from_secs(2);
        let mut child_dead = false;
        while Instant::now() < alive_deadline {
            let status = std::process::Command::new("kill")
                .args(["-0", &child_pid])
                .output()
                .unwrap();
            if !status.status.success() {
                child_dead = true;
                break;
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        assert!(child_dead, "child pid {child_pid} should be killed with daemon");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn replacing_socket_does_not_unlink_new_socket() {
        let dir = temp_dir();
        let (mut daemon, sock) =
            spawn_fake_daemon(&dir, "echo ok; while IFS= read -r _; do echo ok; done");
        let pong = send_cmd(&sock, "PING\n");
        assert!(pong.starts_with("PONG "), "got: {pong}");

        fs::remove_file(&sock).unwrap();
        fs::write(&sock, b"replacement").unwrap();

        let exited = wait_exit(&mut daemon, Duration::from_secs(5));
        if !exited {
            let _ = daemon.kill();
            let _ = daemon.wait();
        }
        assert!(exited, "old daemon should exit once its socket inode is replaced");
        assert_eq!(
            fs::read(&sock).unwrap(),
            b"replacement",
            "old daemon must not unlink the replacement file"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn trim_command_forwards_and_falls_back_for_legacy_child() {
        let dir = temp_dir();
        let (mut trim_daemon, trim_sock) = spawn_fake_daemon(
            &dir,
            "echo ok; while IFS= read -r l; do if [ \"$l\" = trim ]; then echo trimmed; else echo ok; fi; done",
        );
        assert_eq!(send_cmd(&trim_sock, "BUILD cfg\n"), "OK 0\n");
        assert_eq!(send_cmd(&trim_sock, "TRIM\n"), "TRIMMED\n");
        assert_eq!(send_cmd(&trim_sock, "BUILD cfg\n"), "OK 0\n");
        assert_eq!(send_cmd(&trim_sock, "STOP\n"), "BYE\n");
        assert!(wait_exit(&mut trim_daemon, Duration::from_secs(3)));

        let legacy_dir = temp_dir();
        let (mut legacy_daemon, legacy_sock) = spawn_fake_daemon(
            &legacy_dir,
            "echo ok; while IFS= read -r _; do echo ok; done",
        );
        assert_eq!(send_cmd(&legacy_sock, "BUILD cfg\n"), "OK 0\n");
        assert_eq!(send_cmd(&legacy_sock, "TRIM\n"), "UNSUPPORTED\n");
        assert_eq!(send_cmd(&legacy_sock, "TRIM\n"), "SKIPPED\n");
        assert_eq!(send_cmd(&legacy_sock, "BUILD cfg\n"), "OK 0\n");
        assert_eq!(send_cmd(&legacy_sock, "STOP\n"), "BYE\n");
        assert!(wait_exit(&mut legacy_daemon, Duration::from_secs(3)));

        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&legacy_dir);
    }

    #[test]
    fn prebuilt_dependency_rti_works_with_incremental_daemon() {
        if !super::has_local_rattle_toolchain() {
            return;
        }
        let rattle = std::env::var_os("RATTLE")
            .map(std::path::PathBuf::from)
            .filter(|p| p.is_file());
        let sources = std::env::var_os("RATTLE_SOURCES")
            .map(std::path::PathBuf::from)
            .filter(|p| p.is_dir());
        let (Some(rattle), Some(sources)) = (rattle, sources) else {
            return;
        };
        let is_arm64 = cfg!(target_arch = "aarch64");
        let dir = temp_dir();
        let dep_dir = dir.join("mydep");
        let app_dir = dir.join("app");
        let out_dir = dir.join("out");
        let std_dir = dir.join("std");
        fs::create_dir_all(dep_dir.join("src")).unwrap();
        fs::create_dir_all(app_dir.join("src")).unwrap();
        fs::create_dir_all(&out_dir).unwrap();
        fs::create_dir_all(&std_dir).unwrap();

        let dep_lib = dep_dir.join("src/lib.rs");
        fs::write(&dep_lib, "pub fn bonus() -> u32 { 41 }\n").unwrap();
        let app_main = app_dir.join("src/main.rs");
        fs::write(&app_main, "fn main() { println!(\"v1:{}\", mydep::bonus() + 1); }\n").unwrap();

        let stdlib = "core,os,access,heap,global,alloc,std";
        let target_flag = if cfg!(target_arch = "aarch64") {
            if cfg!(target_os = "macos") { Some("arm64-macos") } else { Some("aarch64-linux") }
        } else {
            None
        };
        let run_step = |args: &[String]| {
            let out = std::process::Command::new(&rattle).args(args).output().unwrap();
            assert!(
                out.status.success(),
                "rattle {args:?} failed:\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
        };

        let std_crates: [(&str, &[&str]); 7] = [
            ("core", &[]),
            ("os", &["core"]),
            ("global", &["core"]),
            ("access", &["core", "os"]),
            ("alloc", &["core", "global"]),
            ("heap", &["core", "access", "os"]),
            ("std", &["core", "access", "alloc", "global", "heap", "os"]),
        ];
        for (name, deps) in std_crates {
            let root = sources.join("library").join(name).join("src/lib.rt");
            let mut common = vec![
                "--library-crates".to_string(),
                stdlib.to_string(),
                "--crate-name".to_string(),
                name.to_string(),
                "--threads".to_string(),
                "2".to_string(),
            ];
            if let Some(tf) = target_flag {
                common.push("--target".into());
                common.push(tf.into());
            }
            for d in deps {
                common.push("--interface".into());
                common.push(std_dir.join(format!("{d}.rti")).to_string_lossy().into_owned());
                common.push("--codegen-interface".into());
                common.push(std_dir.join(format!("{d}.rtc")).to_string_lossy().into_owned());
            }
            let mut iface = vec!["interface".into()];
            iface.extend(common.clone());
            iface.extend([
                "--output".into(),
                std_dir.join(format!("{name}.rti")).to_string_lossy().into_owned(),
                "--codegen-output".into(),
                std_dir.join(format!("{name}.rtc")).to_string_lossy().into_owned(),
                root.to_string_lossy().into_owned(),
            ]);
            run_step(&iface);

            let mut bodies = vec!["bodies".into()];
            bodies.extend(common);
            bodies.extend([
                "--output".into(),
                std_dir.join(format!("{name}.rtb")).to_string_lossy().into_owned(),
            ]);
            if !is_arm64 {
                bodies.extend([
                    "--export-output".into(),
                    std_dir.join(format!("{name}.rtg")).to_string_lossy().into_owned(),
                ]);
            }
            bodies.push(root.to_string_lossy().into_owned());
            run_step(&bodies);

            if !is_arm64 {
                let rts = std_dir.join(format!("{name}.rts"));
                let rto = std_dir.join(format!("{name}.rto"));
                let mut obj = vec![
                    "object".into(),
                    "--library-crates".into(),
                    stdlib.into(),
                    "--crate-name".into(),
                    name.into(),
                    "--threads".into(),
                    "2".into(),
                    "--output".into(),
                    rts.to_string_lossy().into_owned(),
                    std_dir.join(format!("{name}.rtb")).to_string_lossy().into_owned(),
                ];
                for d in deps {
                    obj.push(std_dir.join(format!("{d}.rtg")).to_string_lossy().into_owned());
                }
                run_step(&obj);
                std::os::unix::fs::symlink(format!("{name}.rts"), &rto).unwrap();
            }
        }

        // Precompile `mydep` to `.rti`/`.rtc`/`.rtb`/`.rtg`/`.rts`/`.rto` exactly like `daemon/deps.rs`.
        let mut dep_common = vec![
            "--library-crates".to_string(),
            stdlib.to_string(),
            "--crate-name".to_string(),
            "mydep".to_string(),
            "--max-macro-steps".to_string(),
            "67108864".to_string(),
            "--threads".to_string(),
            "2".to_string(),
            "--edition".to_string(),
            "mydep/2021".to_string(),
        ];
        if let Some(tf) = target_flag {
            dep_common.push("--target".into());
            dep_common.push(tf.into());
        }
        for d in ["core", "std"] {
            dep_common.push("--interface".into());
            dep_common.push(std_dir.join(format!("{d}.rti")).to_string_lossy().into_owned());
            dep_common.push("--codegen-interface".into());
            dep_common.push(std_dir.join(format!("{d}.rtc")).to_string_lossy().into_owned());
        }
        let mut dep_iface = vec!["interface".into()];
        dep_iface.extend(dep_common.clone());
        dep_iface.extend([
            "--output".into(),
            out_dir.join("mydep.rti").to_string_lossy().into_owned(),
            "--codegen-output".into(),
            out_dir.join("mydep.rtc").to_string_lossy().into_owned(),
            dep_lib.to_string_lossy().into_owned(),
        ]);
        run_step(&dep_iface);

        let mut dep_bodies = vec!["bodies".into()];
        dep_bodies.extend(dep_common);
        dep_bodies.extend([
            "--output".into(),
            out_dir.join("mydep.rtb").to_string_lossy().into_owned(),
        ]);
        if !is_arm64 {
            dep_bodies.extend([
                "--export-output".into(),
                out_dir.join("mydep.rtg").to_string_lossy().into_owned(),
            ]);
        }
        dep_bodies.push(dep_lib.to_string_lossy().into_owned());
        run_step(&dep_bodies);

        if !is_arm64 {
            let rts = out_dir.join("mydep.rts");
            let rto = out_dir.join("mydep.rto");
            let mut dep_obj = vec![
                "object".into(),
                "--library-crates".into(),
                stdlib.into(),
                "--crate-name".into(),
                "mydep".into(),
                "--threads".into(),
                "2".into(),
                "--output".into(),
                rts.to_string_lossy().into_owned(),
                out_dir.join("mydep.rtb").to_string_lossy().into_owned(),
            ];
            for (n, _) in std_crates {
                dep_obj.push(std_dir.join(format!("{n}.rtg")).to_string_lossy().into_owned());
            }
            run_step(&dep_obj);
            std::os::unix::fs::symlink("mydep.rts", &rto).unwrap();
        }

        // Load `mydep` as Origin::Built (`.rti`) in `rattle build --incremental`, edit `app`, and rebuild.
        let app_bin = dir.join("app-bin");
        let mut cmd = std::process::Command::new(&rattle);
        cmd.args([
            "build", "--unproved", "--incremental",
            "--crate-name", "app",
            "--output", app_bin.to_str().unwrap(),
            "--library-crates", stdlib,
            "--threads", "2",
            "--edition", "app/2021",
        ]);
        if let Some(tf) = target_flag {
            cmd.args(["--target", tf]);
        }
        for (n, _) in std_crates {
            cmd.arg(format!("{n}={}", std_dir.join(format!("{n}.rti")).display()));
        }
        cmd.arg(format!("mydep={}", out_dir.join("mydep.rti").display()));
        cmd.arg(format!("app={},core,std,mydep", app_main.display()));
        let mut child = cmd
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdin = child.stdin.take().unwrap();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        assert_eq!(line.trim(), "ok", "round 1 failed");
        let run1 = std::process::Command::new(&app_bin).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run1.stdout).trim(), "v1:42");

        fs::write(&app_main, "fn main() { println!(\"v2:{}\", mydep::bonus() + 2); }\n").unwrap();
        stdin.write_all(b"\n").unwrap();
        stdin.flush().unwrap();
        line.clear();
        stdout.read_line(&mut line).unwrap();
        assert_eq!(line.trim(), "ok", "round 2 failed");
        let run2 = std::process::Command::new(&app_bin).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run2.stdout).trim(), "v2:43");

        drop(stdin);
        let _ = child.wait();
        let _ = fs::remove_dir_all(&dir);
    }
}

/// Whether `name` runs from PATH.
fn on_path(name: &str) -> bool {
    std::env::var_os("PATH").is_some_and(|path| std::env::split_paths(&path).any(|dir| dir.join(name).is_file()))
}

/// Rattle takes an export only as `#[unsafe(no_mangle)]`. The native program of a `.dg` file, its own
/// entries and those its author wrote as `#[no_mangle]`, builds with the llvm back end and runs.
#[test]
fn a_dg_program_with_exports_builds_with_the_llvm_back_end() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    if !on_path("clang-19") || !on_path("ld.lld") {
        eprintln!("skipped: the llvm back end needs clang-19 and ld.lld on PATH");
        return;
    }
    let dir = temp_dir();
    let target = dir.join("t");
    fs::write(
        dir.join("ex.dg"),
        "shared total: u64 = 0;\n\
         #[no_mangle]\npub extern \"C\" fn ex_twice(x: u64) -> u64 { x * 2 }\n\
         proc adder[i in 0..3] {\n    fetch total += ex_twice(1);\n}\n",
    )
    .unwrap();
    let out = run_danger(&["build", "ex.dg", "--backend", "llvm"], &dir, &target, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let program = String::from_utf8_lossy(&out.stdout).lines().last().unwrap().trim().to_owned();
    let native = fs::read_to_string(target.join("danger").read_dir().unwrap().flatten().find(|e| e.file_name().to_string_lossy().starts_with("ex-")).unwrap().path().join("ex.rs")).unwrap();
    let tight: String = native.chars().filter(|c| !c.is_whitespace()).collect();
    assert!(!tight.contains("#[no_mangle]") && tight.contains("#[unsafe(no_mangle)]pubextern\"C\"fnex_twice"), "{native}");
    let run = Command::new(&program).output().unwrap();
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    assert!(String::from_utf8_lossy(&run.stderr).contains("ex: all non-daemon processes finished"), "{}", String::from_utf8_lossy(&run.stderr));
    let _ = run_danger(&["daemon", "stop"], &dir, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

/// The mir-llvm of the toolchain that `DANGER_TOOLCHAIN` names, if it builds hosted libraries: its
/// `digests` command came with them.
fn hosted_mir_llvm() -> Option<PathBuf> {
    let tool = PathBuf::from(std::env::var_os("DANGER_TOOLCHAIN")?).join("mir-llvm/target/release/mir-llvm");
    let out = Command::new(&tool).output().ok()?;
    String::from_utf8_lossy(&out.stderr).contains("mir-llvm digests").then_some(tool)
}

/// `--lib --backend llvm`: mir-llvm compiles the archive from the crate's MIR, and the C++ host that
/// `danger build --lib` serves links it as it links the rustc one. The archive says which MIR it is.
#[test]
fn a_hosted_library_built_by_the_llvm_back_end_serves_its_host() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    if !on_path("clang-19") || !on_path("ld.lld") || !on_path("c++") {
        eprintln!("skipped: a hosted llvm library needs clang-19, ld.lld and c++ on PATH");
        return;
    }
    let Some(_) = hosted_mir_llvm() else {
        eprintln!("skipped: the toolchain that DANGER_TOOLCHAIN names has no mir-llvm that builds hosted libraries (`mir-llvm digests`)");
        return;
    };
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/hosted");
    let dir = temp_dir();
    let target = dir.join("t");
    let lib = dir.join("libcalls.a");
    let out = run_danger(&["build", fixtures.join("calls.dg").to_str().unwrap(), "--lib", "--backend", "llvm", "--verbose", "-o", lib.to_str().unwrap()], &dir, &target, &[]);
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(out.status.success(), "{said}");
    let sha = said.split("compiled from MIR sha256 ").nth(1).map(|s| s[..64].to_owned()).unwrap_or_else(|| panic!("{said}"));
    let archive = fs::read(&lib).unwrap();
    let note = format!("rtm-sha256 {sha}\n");
    assert!(archive.windows(note.len()).any(|w| w == note.as_bytes()), "the .danger.mir section of {} lacks {note}", lib.display());
    let entry: &[u8] = b"\tcalls::calls_call\n";
    assert!(archive.windows(entry.len()).any(|w| w == entry), "the section names no digest of calls_call");

    let header = dir.join("calls.h");
    let out = run_danger(&["emit", fixtures.join("calls.dg").to_str().unwrap(), "--abi", "cpp", "-o", header.to_str().unwrap()], &dir, &target, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let host = dir.join("calls");
    let built = Command::new("c++").args(["-std=c++20", "-O1", "-I"]).arg(&dir).arg(fixtures.join("calls.cpp")).arg(&lib)
        .args(["-lpthread", "-ldl", "-o"]).arg(&host).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    // A cancel unwinds the processes that wait: with an abort build each would end the host.
    for _ in 0..3 {
        let ran = Command::new("timeout").arg("120").arg(&host).output().unwrap();
        assert!(ran.status.success() && String::from_utf8_lossy(&ran.stdout).contains("calls ok"), "{}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
    }
    let _ = run_danger(&["daemon", "stop"], &dir, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}
