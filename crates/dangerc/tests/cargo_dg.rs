#[path = "support/start.rs"]
mod start;

use std::{fs, process::Command};

#[test]
fn declared_port_explains_the_default_without_changing_cargo_output() {
    let dir = std::env::temp_dir().join(format!("danger-cargo-port-{}", std::process::id()));
    fs::create_dir_all(dir.join("src")).unwrap();
    let manifest = dir.join("Cargo.toml");
    let package = "[package]\nname='shared'\nversion='0.1.0'\nedition='2021'\n\
                   [features]\nport=[]\n[[bin]]\nname='shared'\npath='src/main.dg'\n";
    fs::write(
        &manifest,
        format!("{package}[package.metadata.danger.rattle] # optional\ncfg-features=['port']\n"),
    )
    .unwrap();
    fs::write(
        dir.join("src/main.dg"),
        "#[cfg(feature=\"port\")] compile_error!(\"port enabled\"); fn main() {}",
    )
    .unwrap();
    let run = |args: &[&str]| {
        let out = start::danger()
            .current_dir(&dir)
            .env("CARGO_TARGET_DIR", dir.join("out"))
            .env("CARGO_NET_OFFLINE", "true")
            .args(args)
            .output()
            .unwrap();
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(out.status.success(), "{args:?}\n{err}");
        (String::from_utf8(out.stdout).unwrap(), err)
    };
    let (welcome, _) = run(&[]);
    assert!(welcome.contains("danger build --release --backend rattle-o3"));
    assert!(welcome.contains("danger build --release --backend llvm"));
    for args in [&["build", "--release"][..], &["build", ".", "--release"]] {
        let out = start::danger()
            .current_dir(&dir)
            .env("CARGO_TARGET_DIR", dir.join("out"))
            .env("CARGO_NET_OFFLINE", "true")
            .args(args)
            .output()
            .unwrap();
        let err = String::from_utf8(out.stderr).unwrap();
        if out.status.success() {
            assert!(err.contains("llvm"), "{err}");
        } else {
            assert!(err.contains("To fall back to rustc, run:"), "{err}");
            assert!(err.contains("danger build --backend rustc"), "{err}");
        }
    }
    for flags in [
        &["build", "--quiet"][..],
        &["build", "-rq"],
        &["build", "--message-format=json"],
        &["build", "--backend", "rustc"],
        &["build", "--cargo"],
    ] {
        assert!(!run(flags).1.contains("port in Cargo.toml"));
    }
    fs::write(
        &manifest,
        format!("{package}# [package.metadata.danger.rattle]\n"),
    )
    .unwrap();
    let out = start::danger()
        .current_dir(&dir)
        .env("CARGO_TARGET_DIR", dir.join("out"))
        .env("CARGO_NET_OFFLINE", "true")
        .args(["build"])
        .output()
        .unwrap();
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(!err.contains("port in Cargo.toml"), "{err}");
    fs::remove_dir_all(dir).unwrap();
}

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
        start::danger()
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
        vec!["build"],
        vec!["build", "--workspace", "--offline"],
        vec!["build", ".", "-p", "app", "--locked"],
    ] {
        assert!(start::danger()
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
            .args([
                "build",
                "--offline",
                "--quiet",
                "--bin",
                "missing",
                "--color",
                "never",
            ])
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

#[test]
fn danger_owns_build_help_and_backend_selection() {
    let dir = std::env::temp_dir().join(format!("danger-help-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let build = |args: &[&str]| {
        start::danger()
            .current_dir(&dir)
            .arg("build")
            .args(args)
            .output()
            .unwrap()
    };
    for flag in ["-h", "--help"] {
        let out = build(&[flag]);
        assert!(out.status.success());
        let text = String::from_utf8(out.stdout).unwrap();
        for option in [
            "Usage: danger build",
            "--backend",
            "rustc",
            "rattle-o3",
            "aarch64 (Rattle or LLVM)",
            "llvm",
            "--verdict",
            "--workspace",
        ] {
            assert!(text.contains(option), "{text}");
        }
    }
    fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname='app'\nversion='0.1.0'\nedition='2021'\n",
    )
    .unwrap();
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("src/main.rs"), "fn main() {}").unwrap();
    for args in [
        vec!["--backend", "rustc", "--offline"],
        vec!["--backend=rustc", "--locked", "--workspace"],
    ] {
        assert!(build(&args).status.success());
    }
    for args in [
        vec!["--backend", "rattle", "--target", "aarch64"],
        vec![
            "--manifest-path=Cargo.toml",
            "--backend=rattle-o3",
            "--target=aarch64",
        ],
    ] {
        // A native ARM64 --verdict build without a prepared proof kit fails closed
        // (never silently falls back to --unproved).
        let mut proof = args.clone();
        proof.push("--verdict");
        let out = start::danger()
            .current_dir(&dir)
            .env("RATTLE_PROOFS", dir.join("no-such-kit"))
            .env("DANGER_TARGET_DIR", dir.join("cache"))
            .arg("build")
            .args(&proof)
            .output()
            .unwrap();
        assert!(!out.status.success());
        let error = String::from_utf8_lossy(&out.stderr);
        // Without Rattle it is refused before it looks for a kit.
        let no_kit = error.contains("No matching proof kit") && error.contains("--unproved");
        assert!(no_kit || error.contains("Rattle is not configured"), "{error}");

        // A native ARM64 build reaches the selected host. Capture the
        // request so this test needs neither a cross compiler nor hardware.
        #[cfg(unix)]
        {
            let mut arm_elf = [0_u8; 64];
            arm_elf[..6].copy_from_slice(b"\x7fELF\x02\x01");
            arm_elf[18..20].copy_from_slice(&183_u16.to_le_bytes());
            fs::write(dir.join("arm-elf"), arm_elf).unwrap();
            let out = start::danger()
                .current_dir(&dir)
                .env("DANGER_BUILD_HOST", "cat > arm-request && cat arm-elf")
                .env("DANGER_TARGET_DIR", dir.join("cache"))
                .arg("build")
                .args(&args)
                .args(["--unproved", "-o", "arm-bin"])
                .output()
                .unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            assert!(!String::from_utf8_lossy(&out.stderr).contains("rustup target add"));
            let script = fs::read_to_string(dir.join("arm-request")).unwrap();
            let backend = if args.contains(&"--backend=rattle-o3") { "rattle-o3" } else { "rattle" };
            assert!(script.contains(&format!("--backend {backend} --target aarch64")));
            assert_eq!(fs::read(dir.join("arm-bin")).unwrap(), arm_elf);
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn riscv64_builds_with_llvm_and_without_a_verdict() {
    let dir = std::env::temp_dir().join(format!("danger-riscv-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("empty.rs"), "fn main() {}").unwrap();
    for (options, says) in [
        (["--backend", "rattle", "--unproved"], "use --backend llvm"),
        (["--backend", "llvm", "--verdict"], "no --verdict yet"),
    ] {
        let out = start::danger().current_dir(&dir).args(["build", "empty.rs", "--target", "riscv64"]).args(options).output().unwrap();
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && error.contains(says), "{error}");
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn virtual_workspace_fast_watch_and_output_list_member_packages() {
    let dir = std::env::temp_dir().join(format!("danger-vw-fast-{}", std::process::id()));
    fs::create_dir_all(dir.join("alpha/src")).unwrap();
    fs::create_dir_all(dir.join("beta/src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        "[workspace]\nmembers = [\"alpha\", \"beta\"]\nresolver = \"2\"\n",
    )
    .unwrap();
    fs::write(
        dir.join("alpha/Cargo.toml"),
        "[package]\nname = \"alpha\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(dir.join("alpha/src/lib.rs"), "pub fn a() -> u32 { 1 }\n").unwrap();
    fs::write(
        dir.join("beta/Cargo.toml"),
        "[package]\nname = \"beta\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(dir.join("beta/src/main.rs"), "fn main() {}\n").unwrap();

    // --watch on a multi-member virtual workspace asks for a single -p package.
    let watch_out = start::danger()
        .current_dir(&dir)
        .args(["fast", "--watch"])
        .output()
        .unwrap();
    assert!(!watch_out.status.success());
    let stderr = String::from_utf8_lossy(&watch_out.stderr);
    assert!(
        stderr.contains("alpha") && stderr.contains("beta") && stderr.contains("--watch"),
        "unexpected stderr: {stderr}"
    );

    // --output on a multi-member virtual workspace asks for a single -p package.
    let output_out = start::danger()
        .current_dir(&dir)
        .args(["fast", "-o", "out"])
        .output()
        .unwrap();
    assert!(!output_out.status.success());
    let stderr = String::from_utf8_lossy(&output_out.stderr);
    assert!(
        stderr.contains("alpha") && stderr.contains("beta") && stderr.contains("--output"),
        "unexpected stderr: {stderr}"
    );

    // --bin targeting a nonexistent binary lists available workspace packages.
    let bad_bin = start::danger()
        .current_dir(&dir)
        .args(["fast", "--bin", "missing"])
        .output()
        .unwrap();
    assert!(!bad_bin.status.success());
    let stderr = String::from_utf8_lossy(&bad_bin.stderr);
    assert!(
        stderr.contains("missing") && stderr.contains("alpha") && stderr.contains("beta"),
        "unexpected stderr: {stderr}"
    );

    fs::remove_dir_all(dir).unwrap();
}
