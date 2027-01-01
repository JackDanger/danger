// Records the hash of the runtime crate this binary is built with, so that it never compiles a
// model against another one.
include!("src/runtime_hash.rs");
include!("src/commit_files.rs");

use std::fs;
use std::path::Path;

fn main() {
    let manifest_dir = std::env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR");
    let manifest = Path::new(&manifest_dir);
    let dir = manifest.join("..").join("danger-rt");
    println!("cargo:rerun-if-changed={}", dir.join("Cargo.toml").display());
    watch_tree(&dir.join("src"));
    // Only what this script reads, so that an edit of the rest of danger doesn't run it. rustc itself knows
    // the files that `include_str!` names.
    let hash = runtime_hash(&dir).expect("the runtime crate's sources can be read");
    let out_dir = std::env::var("OUT_DIR").expect("OUT_DIR");
    // A file, since `danger fast` compiles every crate again after a change of a variable.
    fs::write(Path::new(&out_dir).join("runtime_hash"), format!("{hash:016x}")).expect("write the runtime's hash");
    commit(manifest);
}

fn watch_tree(dir: &Path) {
    println!("cargo:rerun-if-changed={}", dir.display());
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        if name.as_encoded_bytes().starts_with(b".") {
            continue;
        }
        let path = entry.path();
        if path.is_dir() {
            watch_tree(&path);
        } else {
            println!("cargo:rerun-if-changed={}", path.display());
        }
    }
}

/// Names the commit a checkout build comes from in `DANGER_COMMIT`, so that `danger --version` tells
/// a stale binary apart. Without git, or outside a checkout, it is left unset.
fn commit(manifest: &Path) {
    for file in commit_files(manifest) {
        println!("cargo:rerun-if-changed={}", file.display());
    }
    if let Some(short) = git(manifest, &["rev-parse", "--short=12", "HEAD"]) {
        println!("cargo:rustc-env=DANGER_COMMIT={short}");
    }
}
