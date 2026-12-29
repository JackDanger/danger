use super::sha256::Sha256;
use super::*;
use std::os::unix::fs::PermissionsExt;

fn make_executable(path: &Path, content: &[u8]) {
    if let Some(p) = path.parent() {
        fs::create_dir_all(p).unwrap();
    }
    fs::write(path, content).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

fn build_fake_archive(
    dir: &Path,
    archive_name: &str,
    target: &str,
    wrapped_dir: Option<&str>,
    with_mir_llvm: bool,
    corrupt_rattle_sha: bool,
) -> PathBuf {
    let stage = dir.join("pack-stage");
    let root = match wrapped_dir {
        Some(name) => stage.join(name),
        None => stage.clone(),
    };
    let rattle_bytes = b"#!/bin/sh\necho fake-rattle\n";
    let mir_llvm_bytes = b"#!/bin/sh\necho fake-mir-llvm\n";
    make_executable(&root.join("bin/rattle"), rattle_bytes);
    fs::create_dir_all(root.join("rattle/library/core/src")).unwrap();
    fs::write(root.join("rattle/library/core/src/lib.rt"), "// core\n").unwrap();
    fs::create_dir_all(root.join("rattle/library/std/src")).unwrap();
    fs::write(root.join("rattle/library/std/src/lib.rt"), "// std\n").unwrap();

    let mir_sha = if with_mir_llvm {
        make_executable(&root.join("mir-llvm/target/release/mir-llvm"), mir_llvm_bytes);
        make_executable(&root.join("mir-llvm/compile.sh"), b"#!/bin/sh\n");
        make_executable(&root.join("mir-llvm/library.sh"), b"#!/bin/sh\n");
        sha256_bytes(mir_llvm_bytes)
    } else {
        "none".into()
    };

    let rattle_sha = if corrupt_rattle_sha {
        "0".repeat(64)
    } else {
        sha256_bytes(rattle_bytes)
    };

    let manifest = format!(
        "format=danger-rattle-toolchain-v1\n\
         version=0.1.0\n\
         target={target}\n\
         git_rev=deadbeef1234\n\
         rattle_sha256={rattle_sha}\n\
         mir_llvm_sha256={mir_sha}\n"
    );
    fs::write(root.join("manifest.txt"), manifest).unwrap();

    let archive_path = dir.join(archive_name);
    let mut tar = Command::new("tar");
    tar.arg("-C").arg(&stage).arg("-czf").arg(&archive_path);
    #[cfg(target_os = "macos")]
    tar.env("COPYFILE_DISABLE", "1");
    if let Some(name) = wrapped_dir {
        tar.arg(name);
    } else {
        tar.args(["bin", "manifest.txt", "rattle"]);
        if with_mir_llvm {
            tar.arg("mir-llvm");
        }
    }
    let status = tar.status().unwrap();
    assert!(status.success(), "tar pack failed");
    archive_path
}

#[test]
fn the_processor_hashes_as_the_plain_code_does() {
    let mut dice = 0x9e37_79b9_7f4a_7c15u64;
    let (mut fast, mut plain) = (Sha256::new(), Sha256::new());
    for _ in 0..2000 {
        let block: [u8; 64] = std::array::from_fn(|_| {
            dice ^= dice << 13;
            dice ^= dice >> 7;
            dice ^= dice << 17;
            (dice >> 32) as u8
        });
        fast.compress(&block);
        plain.compress_plain(&block);
        assert_eq!(fast.state, plain.state);
    }
}

#[test]
fn sha256_matches_nist_vectors() {
    assert_eq!(
        sha256_bytes(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_bytes(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_bytes(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
}

#[test]
fn manifest_parse_valid_and_rejects_bad_fields() {
    let good = format!(
        "# comment\n\
         format=danger-rattle-toolchain-v1\n\
         version=0.2.0\n\
         target=x86_64-unknown-linux-gnu\n\
         git_rev=abc123\n\
         rattle_sha256={}\n\
         mir_llvm_sha256=none\n",
        "a".repeat(64)
    );
    let parsed = Manifest::parse(&good).unwrap();
    assert_eq!(parsed.version, "0.2.0");
    assert_eq!(parsed.target, "x86_64-unknown-linux-gnu");
    assert_eq!(parsed.git_rev, "abc123");
    assert_eq!(parsed.mir_llvm_sha256, None);

    let bad_fmt = good.replace("v1", "v99");
    assert!(Manifest::parse(&bad_fmt)
        .unwrap_err()
        .contains("unsupported toolchain manifest format"));

    let bad_sha = good.replace(&"a".repeat(64), "not-hex");
    assert!(Manifest::parse(&bad_sha)
        .unwrap_err()
        .contains("64-character hexadecimal"));
}

#[test]
fn parse_sha256_file_handles_single_and_multi_line_files() {
    let h1 = "1".repeat(64);
    let h2 = "2".repeat(64);
    let multi = format!("{h1}  danger-rattle-0.1.0-x86_64-unknown-linux-gnu.tar.gz\n{h2}  danger-rattle-0.1.0-aarch64-apple-darwin.tar.gz\n");
    assert_eq!(
        parse_sha256_file(&multi, Some("danger-rattle-0.1.0-aarch64-apple-darwin.tar.gz"))
            .unwrap(),
        h2
    );
    assert_eq!(parse_sha256_file(&format!("{h1}\n"), None).unwrap(), h1);
}

#[test]
fn release_urls_strip_leading_v_and_validate() {
    let (a, s) = release_urls("v0.1.0", "x86_64-unknown-linux-gnu").unwrap();
    assert_eq!(
        a,
        "https://github.com/JackDanger/danger/releases/download/v0.1.0/danger-rattle-0.1.0-x86_64-unknown-linux-gnu.tar.gz"
    );
    assert_eq!(s, format!("{a}.sha256"));
    assert!(release_urls("../bad", "x86_64-unknown-linux-gnu").is_err());
    assert_eq!(
        parse_latest_tag_url("https://github.com/JackDanger/danger/releases/tag/v0.1.21")
            .unwrap(),
        "0.1.21"
    );
    assert!(parse_latest_tag_url("https://github.com/JackDanger/danger/releases").is_err());
    let told = missing("curl failed: The requested URL returned error: 404", "0.1.29", "aarch64-apple-darwin");
    assert!(told.starts_with("release 0.1.29 has no toolchain for aarch64-apple-darwin"), "{told}");
    assert_eq!(missing("no network", "0.1.29", "aarch64-apple-darwin"), "no network");
}

#[test]
fn default_path_resolution_finds_installed_toolchain_only_when_executable() {
    let tmp = TempDir::new(&std::env::temp_dir(), "danger-tc-path-test").unwrap();
    let target = "x86_64-unknown-linux-gnu";
    assert_eq!(installed_dir_in(&tmp.path, target), None);

    let dir = default_install_dir_in(&tmp.path, target);
    fs::create_dir_all(dir.join("bin")).unwrap();
    fs::write(dir.join("bin/rattle"), b"not-exec").unwrap();
    // Not executable yet
    assert_eq!(installed_dir_in(&tmp.path, target), None);

    fs::set_permissions(dir.join("bin/rattle"), fs::Permissions::from_mode(0o755)).unwrap();
    assert_eq!(installed_dir_in(&tmp.path, target), Some(dir));
}

#[test]
fn install_from_archive_extracts_verifies_and_respects_force() {
    let tmp = TempDir::new(&std::env::temp_dir(), "danger-tc-install-test").unwrap();
    let target = "x86_64-unknown-linux-gnu";
    let archive = build_fake_archive(
        &tmp.path,
        "danger-rattle-0.1.0-x86_64-unknown-linux-gnu.tar.gz",
        target,
        None,
        true,
        false,
    );
    let archive_sha = sha256_file(&archive).unwrap();
    let dest = default_install_dir_in(&tmp.path, target);

    let manifest =
        install_from_archive(&archive, &dest, target, Some(&archive_sha), false).unwrap();
    assert_eq!(manifest.version, "0.1.0");
    assert!(executable(&dest.join("bin/rattle")));
    assert!(executable(&dest.join("mir-llvm/target/release/mir-llvm")));
    assert!(dest.join("rattle/library/core/src/lib.rt").is_file());

    // Second install without --force fails cleanly
    let err = install_from_archive(&archive, &dest, target, Some(&archive_sha), false)
        .unwrap_err();
    assert!(err.contains("--force"), "got: {err}");

    // Second install with --force succeeds
    install_from_archive(&archive, &dest, target, Some(&archive_sha), true).unwrap();
    assert!(executable(&dest.join("bin/rattle")));
}

#[test]
fn install_from_archive_supports_single_wrapper_directory() {
    let tmp = TempDir::new(&std::env::temp_dir(), "danger-tc-wrap-test").unwrap();
    let target = "aarch64-apple-darwin";
    let archive = build_fake_archive(
        &tmp.path,
        "wrapped.tar.gz",
        target,
        Some("danger-rattle-0.1.0-aarch64-apple-darwin"),
        false,
        false,
    );
    let dest = tmp.path.join("prefix");
    let manifest = install_from_archive(&archive, &dest, target, None, false).unwrap();
    assert_eq!(manifest.target, target);
    assert!(executable(&dest.join("bin/rattle")));
    assert!(dest.join("manifest.txt").is_file());
}

#[test]
fn install_from_archive_rejects_bad_archive_sha_target_and_manifest_sha() {
    let tmp = TempDir::new(&std::env::temp_dir(), "danger-tc-err-test").unwrap();
    let target = "x86_64-unknown-linux-gnu";
    let archive = build_fake_archive(&tmp.path, "good.tar.gz", target, None, false, false);
    let dest = tmp.path.join("out");

    // Wrong archive sha256
    let err = install_from_archive(&archive, &dest, target, Some(&"f".repeat(64)), false)
        .unwrap_err();
    assert!(err.contains("SHA-256 mismatch"), "got: {err}");

    // Wrong target
    let err = install_from_archive(&archive, &dest, "aarch64-apple-darwin", None, false)
        .unwrap_err();
    assert!(err.contains("target mismatch"), "got: {err}");

    // Corrupt bin/rattle sha256 inside manifest.txt
    let tmp2 = TempDir::new(&std::env::temp_dir(), "danger-tc-corrupt-test").unwrap();
    let bad = build_fake_archive(&tmp2.path, "bad.tar.gz", target, None, false, true);
    let err = install_from_archive(&bad, &tmp2.path.join("out"), target, None, false)
        .unwrap_err();
    assert!(err.contains("bin/rattle SHA-256 mismatch"), "got: {err}");
}
