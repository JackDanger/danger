//! The code files of a package's folders, found again without listing a folder that is as it was.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use crate::daemon::FileStamp;

/// A folder's stamp changes with every name in it. A clock may be too coarse to tell two changes
/// apart, so a folder that has only just changed is listed again next time.
const SETTLED: Duration = Duration::from_secs(2);

#[derive(Default)]
pub(super) struct Listing {
    /// In order, each with its stamp.
    pub files: Vec<(PathBuf, FileStamp)>,
    /// Every folder that was looked in, with its stamp if that can show a later change.
    pub folders: BTreeMap<PathBuf, Option<FileStamp>>,
}

/// What each folder had last time.
#[derive(Default)]
struct Known<'a> {
    files: HashMap<&'a Path, Vec<&'a Path>>,
    folders: HashMap<&'a Path, Vec<&'a Path>>,
}

impl Listing {
    pub(super) fn of(roots: &[PathBuf], skipped: &Path, earlier: &Listing) -> Result<Listing, String> {
        Self::walk(roots, skipped, earlier, false)
    }

    pub(super) fn of_resources(roots: &[PathBuf], skipped: &Path, earlier: &Listing) -> Result<Listing, String> {
        Self::walk(roots, skipped, earlier, true)
    }

    fn walk(roots: &[PathBuf], skipped: &Path, earlier: &Listing, resources: bool) -> Result<Listing, String> {
        let mut known = Known::default();
        for (file, _) in &earlier.files {
            known.files.entry(file.parent().unwrap_or(file)).or_default().push(file);
        }
        for folder in earlier.folders.keys() {
            known.folders.entry(folder.parent().unwrap_or(folder)).or_default().push(folder);
        }
        let mut found = Listing::default();
        for root in roots {
            found.add(root, true, skipped, earlier, &known, resources)?;
        }
        found.files.sort_by(|a, b| a.0.cmp(&b.0));
        Ok(found)
    }

    fn add(&mut self, folder: &Path, is_root: bool, skipped: &Path, earlier: &Listing, known: &Known<'_>, resources: bool) -> Result<(), String> {
        if folder == skipped || self.folders.contains_key(folder) {
            return Ok(());
        }
        if resources && !is_root && (folder.join("Cargo.toml").is_file() || folder.join("CACHEDIR.TAG").is_file()) {
            return Ok(());
        }
        let stamp = fs::metadata(folder).ok().as_ref().and_then(FileStamp::of_folder);
        if stamp.is_some() && earlier.folders.get(folder) == Some(&stamp) {
            self.folders.insert(folder.to_owned(), stamp);
            for file in known.files.get(folder).into_iter().flatten() {
                self.files.extend(FileStamp::of(file).map(|stamp| (file.to_path_buf(), stamp)));
            }
            for inner in known.folders.get(folder).into_iter().flatten() {
                self.add(inner, false, skipped, earlier, known, resources)?;
            }
            return Ok(());
        }
        self.folders.insert(folder.to_owned(), stamp.filter(|stamp| stamp.is_older_than(SystemTime::now() - SETTLED)));
        let entries = fs::read_dir(folder).map_err(|e| format!("cannot read {}: {e}", folder.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("cannot inspect {}: {e}", folder.display()))?;
            let kind = entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
            if kind.is_symlink() {
                continue;
            }
            let (path, name) = (entry.path(), entry.file_name());
            let name = name.to_string_lossy();
            if resources {
                if matches!(name.as_ref(), "target" | ".git" | ".env" | "node_modules") {
                    continue;
                }
                if kind.is_dir() {
                    self.add(&path, false, skipped, earlier, known, true)?;
                } else if kind.is_file() && !super::stage::code(&path) {
                    self.files.extend(FileStamp::of(&path).map(|stamp| (path, stamp)));
                }
                continue;
            }
            if name.starts_with('.') || matches!(name.as_ref(), "target" | "node_modules") {
                continue;
            }
            if kind.is_dir() {
                if !(is_root && matches!(name.as_ref(), "tests" | "examples" | "benches" | "fuzz")) {
                    self.add(&path, false, skipped, earlier, known, false)?;
                }
            } else if kind.is_file() && matches!(path.extension().and_then(|e| e.to_str()), Some("rs" | "rt" | "dg")) {
                self.files.extend(FileStamp::of(&path).map(|stamp| (path, stamp)));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A file may come, go or change below any folder, and a listing that starts from an earlier one
    /// has to find the same as one that starts from nothing.
    #[test]
    fn a_listing_from_an_earlier_one_misses_no_change() {
        let dir = std::env::temp_dir().join(format!("danger-listing-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let make = |place: &str, text: &str| {
            let path = dir.join(place);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        };
        make("src/main.rs", "a");
        make("src/deep/er/mod.rs", "b");
        make("notes/x.txt", "c");
        make("tests/left_out.rs", "d");
        let roots = [dir.clone(), dir.join("src")];
        let fresh = || Listing::of(&roots, &dir.join("work"), &Listing::default()).unwrap();
        let mut earlier = fresh();
        assert_eq!(earlier.files.len(), 2);
        // Only a folder that changed long ago has a stamp to go by.
        assert!(earlier.folders.values().all(Option::is_none));

        let settle = |folder: &str| {
            let past = SystemTime::now() - Duration::from_secs(60);
            fs::File::open(dir.join(folder)).unwrap().set_modified(past).unwrap();
        };
        let changes: [&dyn Fn(); 6] = [
            &|| make("src/main.rs", "aa"),
            &|| make("notes/new.dg", "e"),
            &|| make("src/deep/er/more.rt", "f"),
            &|| fs::remove_file(dir.join("src/deep/er/mod.rs")).unwrap(),
            &|| fs::rename(dir.join("src/deep/er"), dir.join("src/deep/other")).unwrap(),
            &|| make("work/skipped.rs", "g"),
        ];
        for change in changes {
            for (folder, _) in fresh().folders {
                settle(folder.strip_prefix(&dir).unwrap().to_str().unwrap());
            }
            earlier = Listing::of(&roots, &dir.join("work"), &earlier).unwrap();
            assert!(earlier.folders.values().all(Option::is_some));
            change();
            let (now, clean) = (Listing::of(&roots, &dir.join("work"), &earlier).unwrap(), fresh());
            assert_eq!(now.files, clean.files);
            assert_eq!(now.folders.keys().collect::<Vec<_>>(), clean.folders.keys().collect::<Vec<_>>());
            earlier = now;
        }
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn resource_listing_skips_subpackages_and_tracks_non_code_changes() {
        let dir = std::env::temp_dir().join(format!("danger-res-listing-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let make = |place: &str, text: &str| {
            let path = dir.join(place);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        };
        make("Cargo.toml", "[package]\nname = \"root\"\n");
        make("src/lib.rs", "pub fn root() {}\n");
        make("assets/data.txt", "v1");
        make("crates/sub/Cargo.toml", "[package]\nname = \"sub\"\n");
        make("crates/sub/assets/sub.txt", "s1");

        let root_only = Listing::of_resources(std::slice::from_ref(&dir), &dir.join("work"), &Listing::default()).unwrap();
        assert!(root_only.files.iter().any(|(p, _)| p.ends_with("assets/data.txt")));
        assert!(!root_only.files.iter().any(|(p, _)| p.ends_with("src/lib.rs")));
        assert!(!root_only.files.iter().any(|(p, _)| p.ends_with("sub.txt")));

        let both_roots = [dir.clone(), dir.join("crates/sub")];
        let mut earlier = Listing::of_resources(&both_roots, &dir.join("work"), &Listing::default()).unwrap();
        assert!(earlier.files.iter().any(|(p, _)| p.ends_with("assets/data.txt")));
        assert!(earlier.files.iter().any(|(p, _)| p.ends_with("sub.txt")));

        let past = SystemTime::now() - Duration::from_secs(60);
        for folder in earlier.folders.keys() {
            fs::File::open(folder).unwrap().set_modified(past).unwrap();
        }
        earlier = Listing::of_resources(&both_roots, &dir.join("work"), &earlier).unwrap();
        assert!(earlier.folders.values().all(Option::is_some));

        // Another size, as both writes may share a tick of the file system's clock.
        make("crates/sub/assets/sub.txt", "s10");
        let after = Listing::of_resources(&both_roots, &dir.join("work"), &earlier).unwrap();
        assert_ne!(after.files, earlier.files);
        fs::remove_dir_all(&dir).unwrap();
    }
}
