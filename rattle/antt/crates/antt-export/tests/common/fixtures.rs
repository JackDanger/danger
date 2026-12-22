// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

/// The core texts under `fixtures/accept`.
pub fn accepted() -> Vec<std::path::PathBuf> {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept");
    let (mut dirs, mut files) = (vec![dir], Vec::new());
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(d).expect("a directory of fixtures") {
            let p = e.expect("an entry").path();
            match p.is_dir() {
                true => dirs.push(p),
                false if p.to_string_lossy().ends_with(".core.antt") => files.push(p),
                false => {}
            }
        }
    }
    files.sort();
    assert!(files.len() > 400, "only {} accept fixtures", files.len());
    files
}
