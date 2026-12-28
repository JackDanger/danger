// What a runtime crate's sources hash to: its `Cargo.toml` and every file under `src`, by path and
// contents, FNV-1a in a fixed order. `build.rs` includes this file too, so the binary carries the hash
// of the runtime it was built with and compares it with the one that it compiles models against.

/// The hash of the runtime crate at `dir`, or None if it cannot be read.
pub fn runtime_hash(dir: &std::path::Path) -> Option<u64> {
    fn files(dir: &std::path::Path, under: &str, out: &mut Vec<(String, std::path::PathBuf)>) -> Option<()> {
        for entry in std::fs::read_dir(dir).ok()? {
            let entry = entry.ok()?;
            let name = entry.file_name().to_string_lossy().into_owned();
            let path = entry.path();
            let named = if under.is_empty() { name } else { format!("{under}/{name}") };
            if entry.file_type().ok()?.is_dir() {
                files(&path, &named, out)?;
            } else {
                out.push((named, path));
            }
        }
        Some(())
    }
    let mut all = vec![("Cargo.toml".to_owned(), dir.join("Cargo.toml"))];
    files(&dir.join("src"), "src", &mut all)?;
    all.sort();
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    let mut eat = |bytes: &[u8]| {
        for b in bytes {
            hash ^= u64::from(*b);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
    };
    for (name, path) in all {
        let text = std::fs::read(&path).ok()?;
        eat(name.as_bytes());
        eat(&[0]);
        eat(&(text.len() as u64).to_le_bytes());
        eat(&text);
    }
    Some(hash)
}
