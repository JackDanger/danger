#![cfg(unix)]
use std::fs;
use std::process::Command;

#[test]
fn standalone_rattle_input_is_transferred_verbatim_and_host_command_stays_private() {
    let root = std::env::temp_dir().join(format!("danger-transfer-{}", std::process::id()));
    fs::create_dir_all(&root).unwrap();
    let source = root.join("source file.rt");
    let text = "// __DANGER_END_OF_TEXT__\nfn main() {}";
    fs::write(&source, text).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_danger"))
        .arg("build")
        .arg(&source)
        .env("DANGER_TARGET_DIR", &root)
        .env(
            "DANGER_BUILD_HOST",
            "private=host-details; cat > \"$DANGER_TARGET_DIR/input\"; exit 4",
        )
        .output()
        .unwrap();
    assert!(!out.status.success());
    let script = fs::read_to_string(root.join("input")).unwrap();
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(!stderr.contains("host-details"));
    assert!(stderr.contains("DANGER_BUILD_HOST"), "{stderr}");
    assert!(!script.contains(text));
    assert!(script.contains("base64 -d > \"$dir/source_file.rt\""));
    fs::remove_dir_all(root).unwrap();
}
