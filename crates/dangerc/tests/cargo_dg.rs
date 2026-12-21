use std::{fs, process::Command};

#[test]
fn explicit_dg_roots_can_use_cargo_without_ignoring_mixed_modules() {
    let dir = std::env::temp_dir().join(format!("danger-cargo-dg-{}", std::process::id()));
    fs::create_dir_all(dir.join("src")).unwrap();
    let manifest = dir.join("Cargo.toml");
    let package = "[package]\nname='shared'\nversion='0.1.0'\nedition='2021'\n";
    fs::write(
        &manifest,
        format!("{package}[[bin]]\nname='shared'\npath='src/main.dg'\n"),
    )
    .unwrap();
    fs::write(
        dir.join("src/main.dg"),
        "#[path=\"counter.dg\"] mod counter; fn main(){println!(\"{}\",counter::N);}",
    )
    .unwrap();
    fs::write(dir.join("src/counter.dg"), "pub const N:u32=42;").unwrap();
    assert!(Command::new("cargo")
        .current_dir(&dir)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_danger"))
            .current_dir(&dir)
            .args(["run", "."])
            .output()
            .unwrap()
    };
    let built = run();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    assert_eq!(built.stdout, b"42\n");
    fs::write(&manifest, package).unwrap();
    fs::rename(dir.join("src/main.dg"), dir.join("src/main.rs")).unwrap();
    let mixed = run();
    assert!(!mixed.status.success());
    assert!(String::from_utf8_lossy(&mixed.stderr).contains("--backend llvm"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn host_build_accepts_virtual_workspaces_and_cargo_flags() {
    let dir = std::env::temp_dir().join(format!("danger-workspace-{}", std::process::id()));
    fs::create_dir_all(dir.join("app/src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        "[workspace]\nmembers=['app']\nresolver='2'\n",
    )
    .unwrap();
    fs::write(
        dir.join("app/Cargo.toml"),
        "[package]\nname='app'\nversion='0.1.0'\nedition='2021'\n",
    )
    .unwrap();
    fs::write(dir.join("app/src/main.rs"), "fn main(){}").unwrap();
    for args in [
        vec!["build", "--workspace", "--offline"],
        vec!["build", ".", "-p", "app", "--locked"],
    ] {
        assert!(Command::new(env!("CARGO_BIN_EXE_danger"))
            .current_dir(&dir)
            .env("CARGO_TARGET_DIR", dir.join("out"))
            .args(args)
            .status()
            .unwrap()
            .success());
    }
    assert!(dir
        .join("out/debug")
        .join(format!("app{}", std::env::consts::EXE_SUFFIX))
        .is_file());
    assert!(!dir.join("target/danger-cargo").exists());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn cargo_diagnostics_and_failure_status_survive_from_a_subdirectory() {
    let dir = std::env::temp_dir().join(format!("danger-bad-{}", std::process::id()));
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname='bad'\nversion='0.1.0'\nedition='2021'\n",
    )
    .unwrap();
    fs::write(dir.join("src/main.rs"), "fn main(){}").unwrap();
    let build = |exe| {
        Command::new(exe)
            .current_dir(dir.join("src"))
            .args(["build", "--offline", "--bin", "missing", "--color", "never"])
            .output()
            .unwrap()
    };
    let expected = build("cargo");
    let actual = build(env!("CARGO_BIN_EXE_danger"));
    assert!(!actual.status.success());
    assert_eq!(actual.status, expected.status);
    assert_eq!(actual.stderr, expected.stderr);
    fs::remove_dir_all(dir).unwrap();
}
