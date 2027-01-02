//! `danger downstream DIR --gates CMD`: a downstream's gates run with its pinned Danger and with this
//! one, and each verdict that changed (docs/cli.md#downstream).
#[path = "support/start.rs"]
mod start;

use std::path::Path;

#[cfg(unix)]
#[test]
fn a_verdict_that_passed_with_the_pinned_danger_and_fails_with_this_one_is_worse() {
    use std::os::unix::fs::PermissionsExt;
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("downstream");
    let (project, pin) = (root.join("project"), root.join("pin"));
    std::fs::create_dir_all(project.join("m")).unwrap();
    std::fs::create_dir_all(&pin).unwrap();
    std::fs::write(project.join("m/a.dg"), "shared x: u64 = 0;\nproc p { store x = 2; }\ninvariant small: x <= 1;\n").unwrap();
    std::fs::write(project.join("gates.sh"), "#!/bin/sh\ncd m && danger check a.dg --brief\n").unwrap();
    // A pinned danger that passes everything.
    std::fs::write(pin.join("danger"), "#!/bin/sh\necho '{\"outcome\":\"pass\"}'\n").unwrap();
    for f in [project.join("gates.sh"), pin.join("danger")] {
        std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    let out = start::danger()
        .args(["downstream", project.to_str().unwrap(), "--gates", "./gates.sh", "--pinned", pin.join("danger").to_str().unwrap(), "--json"])
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{text}{}", String::from_utf8_lossy(&out.stderr));
    assert!(text.contains(r#""run":"./m: danger check a.dg --brief","move":"worse","pinned":{"exit":0,"outcome":"pass"},"local":{"exit":1,"outcome":"fail"}"#), "{text}");
    assert!(text.contains(r#""outcome":"worse""#), "{text}");
}
