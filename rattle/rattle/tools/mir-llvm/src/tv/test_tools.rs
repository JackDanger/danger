//! Clean-checkout tests run the same external checkers as a build. The
//! repository's CI checks mir-llvm before any installation of either tool.
//! Never substitute a checker when the user specified one.
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

fn target() -> PathBuf {
    let exe = std::env::current_exe().unwrap();
    exe.parent().unwrap().join("tv-tools")
}

pub(super) fn antt(home: &Path) -> PathBuf {
    static BUILT: OnceLock<PathBuf> = OnceLock::new();
    BUILT
        .get_or_init(|| {
            // Pass a separate target-dir even when CI sets CARGO_TARGET_DIR.
            let dest = target().join("antt");
            let status = Command::new(env!("CARGO"))
                .args(["build", "--locked", "-p", "antt", "--bin", "antt"])
                .arg("--manifest-path")
                .arg(home.join("Cargo.toml"))
                .arg("--target-dir")
                .arg(&dest)
                .status()
                .expect("cannot build bundled AnTT");
            assert!(status.success(), "building bundled AnTT failed");
            dest.join("debug/antt")
        })
        .clone()
}

pub(super) fn z3() -> std::ffi::OsString {
    static Z3: OnceLock<PathBuf> = OnceLock::new();
    Z3.get_or_init(|| {
        if !cfg!(all(target_os = "linux", target_arch = "x86_64"))
            || std::env::var("GITHUB_ACTIONS").as_deref() != Ok("true")
            || Command::new("z3").arg("--version").output().is_ok()
        {
            return "z3".into();
        }
        // The same version as .github/workflows/ci.yml. Install a
        // hash-pinned wheel privately under target, only on Actions.
        let dir = target().join("z3-5.5.0");
        let bin = dir.join("solver/bin/z3");
        let intact = || std::fs::read(&bin).is_ok_and(|data| {
            crate::sha256::hex_digest(&data) ==
                "da6ff4e0768c4deb4fff02b9feb77d7f0a300fcef85dccb96dff896330e874fa"
        });
        if intact() {
            return bin;
        }
        std::fs::create_dir_all(&dir).unwrap();
        let req = dir.join("requirements.txt");
        std::fs::write(
            &req,
            "z3-solver==5.5.0 --hash=sha256:fd14a8733748c4e5a6f8aa458ab592753436c97ee0900a17bcfd6f618bc7d060\n",
        )
        .unwrap();
        let status = Command::new("python3")
            .args(["-m", "pip", "install", "--no-input", "--disable-pip-version-check",
                   "--upgrade", "--no-deps", "--only-binary=:all:", "--require-hashes", "--target"])
            .arg(dir.join("solver"))
            .arg("-r")
            .arg(req)
            .status()
            .expect("provision Z3 for mir-llvm tests");
        assert!(status.success(), "installing Z3 failed");
        assert!(intact(), "unexpected executable in Z3 wheel");
        bin
    })
    .clone()
    .into_os_string()
}
