// Records the hash of the runtime crate this binary is built with, so that it never compiles a
// model against another one.
include!("src/runtime_hash.rs");

fn main() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("danger-rt");
    println!("cargo:rerun-if-changed={}", dir.join("Cargo.toml").display());
    println!("cargo:rerun-if-changed={}", dir.join("src").display());
    let hash = runtime_hash(&dir).expect("the runtime crate's sources can be read");
    println!("cargo:rustc-env=DANGER_RUNTIME_HASH={hash:016x}");
}
