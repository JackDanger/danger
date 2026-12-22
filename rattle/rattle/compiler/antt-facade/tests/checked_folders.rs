// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Steps that share one check of a folder.

use std::path::PathBuf;

use antt_facade::Error;
use antt_facade::Files;
use antt_facade::NO_LOCATION;
use antt_facade::Path;
use antt_facade::Project;

/// A test's own folder, with the library `Logic` and each step's cache.
struct Build(PathBuf);

impl Build {
    fn new(test: &str) -> Build {
        let name = format!("antt-facade-{}-{test}", std::process::id());
        let root = std::env::temp_dir().join(name);
        std::fs::create_dir_all(root.join("src")).unwrap();
        Build(root)
    }

    fn folder(&self, name: &str) -> String {
        self.0.join(name).to_str().unwrap().to_string()
    }

    fn set_limit(&self, limit: u32) {
        let text = format!("from Prim.Native.Nat use ℕ\nabbrev pub limit : ℕ\nlimit = {limit}\n");
        std::fs::write(self.0.join("src/Lib.antt"), text).unwrap();
    }

    fn check(&self, project: Project, cache: &str) -> Result<Vec<u8>, Error> {
        let report = antt_facade::check(project, &self.folder(cache), 2);
        if report.is_accepted() {
            return Ok(report.interface().to_vec());
        }
        Err(report.error(0))
    }

    fn check_logic(&self) {
        let mut project = Project::default();
        project.add_folder("Logic", &self.folder("src"));
        project.check_whole("Logic");

        // An empty interface would say that the check linked a build.
        assert!(!self.check(project, "checked").unwrap().is_empty());
    }

    /// Checks and exports a library of one file.
    fn step(&self, library: &str, below: &[&[u8]], text: &str) -> Result<Vec<u8>, Error> {
        let mut project = Project::default();
        project.add_folder("Logic", &self.folder("src"));
        project.add_cache(&self.folder("checked"));
        below.iter().for_each(|it| project.add_interface(it));

        let (mut path, mut files) = (Path::default(), Files::default());
        path.push(library);
        files.add("Lib.antt", text, NO_LOCATION);
        project.add_files(&path, files);
        project.export(&path);
        self.check(project, library)
    }
}

#[test]
fn refuses_a_folder_that_is_not_as_it_was_hashed() {
    let build = Build::new("hashed");
    let check = |paths: &str, bytes: &[u8], cache: &str| {
        let mut project = Project::default();
        project.add_folder("Logic", &build.folder("src"));
        project.hold_folder("Logic", paths, bytes);
        project.check_whole("Logic");
        build.check(project, cache).map_err(|it| it.message().to_string())
    };
    let write = |file: &str, text: &str| std::fs::write(build.0.join("src").join(file), text).unwrap();

    write("Lib.antt", "pub mod A\n");
    write("A.antt", "");
    assert!(check("A.antt Lib.antt", b"\0pub mod A\n\0", "same").is_ok());

    let edited = check("A.antt Lib.antt", b"\n\0pub mod A\n\0", "edited");
    let added = check("Lib.antt", b"pub mod A\n\0", "added");
    std::fs::remove_file(build.0.join("src/A.antt")).unwrap();
    let removed = check("A.antt Lib.antt", b"\0pub mod A\n\0", "removed");
    for outcome in [edited, added, removed] {
        assert!(outcome.unwrap_err().contains("`Logic.A` has changed"));
    }
}

const PROOF: &str = "from Logic use limit
from Prim.Native.Nat use ◌≤◌
pub is_small : limit ≤ 1
is_small = omega
";

const USE: &str = "from First use is_small
from Logic use limit
from Prim.Native.Nat use ◌≤◌
pub again : limit ≤ 1
again = is_small
";

#[test]
fn the_cache_has_the_hashes_and_the_built_in_modules() {
    let build = Build::new("kept");
    build.set_limit(1);
    build.check_logic();

    for file in ["carried/Logic.rests", "records/built-in"] {
        assert!(build.0.join("checked").join(file).is_file(), "{file}");
    }
}

#[test]
fn rejects_a_theorem_about_an_older_folder() {
    let build = Build::new("older");
    build.set_limit(1);
    build.check_logic();
    let theorem = build.step("First", &[], PROOF).unwrap();
    build.step("Second", &[&theorem], USE).unwrap();

    // The cache still has the old hashes.
    build.set_limit(2);
    build.step("Third", &[], PROOF).unwrap_err();
    let stale = build.step("Fourth", &[&theorem], USE).unwrap_err();

    build.check_logic();
    let fresh = build.step("Fifth", &[&theorem], USE).unwrap_err();

    for error in [stale, fresh] {
        assert!(
            error.message().contains("one state of the sources"),
            "{error:?}"
        );
    }
}
