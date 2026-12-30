//! Choices of an effect that its guard narrows are looped over only where the guard allows.
#[path = "support/start.rs"]
mod start;

use std::path::Path;

#[test]
fn a_choice_that_the_guard_bounds_or_lists_by_or_is_looped_over_only_there() {
    // Each choice ranges over every u64: enumerated, the test would never end. Its variants show the
    // edge values of each bound and each `||` are still reached.
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/choices/narrowed.dg");
    let mut child = start::danger().args(["test"]).arg(&file).arg("--brief").stdout(std::process::Stdio::piped()).spawn().unwrap();
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(400);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if std::time::Instant::now() > deadline {
            let _ = child.kill();
            panic!("testing narrowed.dg did not finish: a bounded choice was enumerated");
        }
        std::thread::sleep(std::time::Duration::from_millis(100));
    };
    let mut said = String::new();
    std::io::Read::read_to_string(child.stdout.as_mut().unwrap(), &mut said).unwrap();
    assert!(status.success() && said.contains("\"passed\":8,\"failed\":0"), "{said}");
}
