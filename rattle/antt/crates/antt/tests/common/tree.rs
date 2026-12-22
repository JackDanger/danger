// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For tests that lay out a project on disk: the `mod` lines that make its files modules. Also taken in, by its path, by the
//! tests of other crates of this workspace.
#![allow(dead_code)] // (each test crate uses some of these)

/// [`std::fs::write`] for a test that lays out a project on disk. After the write, every `.antt` file under the `src` of
/// each library of the project above `path` is named by a `pub mod` line of its parent, from the root `src/Lib.antt`
/// down ([`lay_tree`]): antt checks no file that no `mod` line names (docs/packaging.md §2.2). With no project file
/// above `path` yet, nothing more is done: writing the project file through this function lays the tree too.
///
/// A test of what antt says of a file that no `mod` line names, of a `mod` line with no file or of a private module
/// writes those files with `std::fs::write`, and its headers by hand.
pub fn write(path: impl AsRef<std::path::Path>, contents: impl AsRef<[u8]>) -> std::io::Result<()> {
    std::fs::write(&path, contents)?;
    lay_trees_above(path.as_ref());
    Ok(())
}

/// [`std::fs::remove_file`], after which the parent's `pub mod` line for the file is gone too.
pub fn remove_file(path: impl AsRef<std::path::Path>) -> std::io::Result<()> {
    std::fs::remove_file(&path)?;
    lay_trees_above(path.as_ref());
    Ok(())
}

/// [`lay_tree`] for each library of the nearest project file at or above `path` whose `src` lies under that file's
/// folder (a dependency listed from another tree is not written to).
pub fn lay_trees_above(path: &std::path::Path) {
    let Some(dir) = (path.ancestors().skip(1)).find(|d| d.join("antt-project.json").is_file())
    else {
        return;
    };
    let Ok(text) = std::fs::read_to_string(dir.join("antt-project.json")) else {
        return;
    };
    for src in sources_listed(&text) {
        if !src.starts_with("..") && !std::path::Path::new(src).is_absolute() {
            lay_tree(&dir.join(src));
        }
    }
}

/// What stands after each `"src":` of a project file's text, read with the standard library alone, so that every crate's
/// tests can take this file in. A value with an escape in it is passed over, and so is a text that is no JSON (a
/// test may lay one on purpose): antt itself then says what is wrong with the file.
fn sources_listed(project: &str) -> Vec<&str> {
    let (mut found, mut rest) = (Vec::new(), project);
    while let Some(at) = rest.find("\"src\"") {
        rest = &rest[at + "\"src\"".len()..];
        // (a value may itself be "src": what is read as a value is not looked at again)
        let Some(value) = rest.trim_start().strip_prefix(':') else {
            continue;
        };
        let Some(value) = value.trim_start().strip_prefix('"') else {
            continue;
        };
        let Some(end) = value.find('"') else { break };
        if !value[..end].contains('\\') {
            found.push(&value[..end]);
        }
        rest = &value[end + 1..];
    }
    // (the source root of a project that names none)
    if !project.contains("\"src\"") && project.contains("\"name\"") {
        found.push("src");
    }
    found
}

/// Makes every `.antt` file under `src`, a library's source root, a module: its parent's header gets the line `pub mod X`
/// if it has neither that nor `mod X`, at the top, and a parent or a root `Lib.antt` that is missing is made, holding
/// such lines alone. A `pub mod X` line whose `X` has neither a file nor a folder any more is taken out. A file that
/// needs no change is not written.
pub fn lay_tree(src: &std::path::Path) {
    // (the tests of one process may share a folder)
    static ONE_AT_A_TIME: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _held = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    lay_children(src, &src.join("Lib.antt"), true);
}

/// The children of the module whose file is `parent` are the modules of the folder `dir`.
fn lay_children(dir: &std::path::Path, parent: &std::path::Path, root: bool) {
    let mut children = std::collections::BTreeSet::new();
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        // (a symbolic link is passed over: a test that plants one writes its headers by hand)
        if entry.file_type().is_ok_and(|t| t.is_symlink()) {
            continue;
        }
        let (path, name) = (entry.path(), entry.file_name());
        let Some(name) = name.to_str() else { continue };
        if path.is_dir() {
            // (a folder with a project file of its own is another project's)
            if !path.join("antt-project.json").exists() && holds_a_module(&path) {
                children.insert(name.to_string());
            }
        } else if let Some(stem) = name.strip_suffix(".antt")
            // (no core text, and no file whose name is not one segment of a module's name)
            && !stem.contains('.')
            && !(root && stem == "Lib")
        {
            children.insert(stem.to_string());
        }
    }
    let was = std::fs::read_to_string(parent).ok();
    if was.is_none() && children.is_empty() {
        return;
    }
    let was = was.unwrap_or_default();
    let named = |line: &str| {
        let line = line.strip_prefix("pub ").unwrap_or(line);
        // (a name may be written escaped: `mod «in»`)
        (line.strip_prefix("mod ")).map(|x| x.trim().trim_matches(['«', '»']).to_string())
    };
    let kept: Vec<&str> = (was.lines())
        .filter(|l| {
            !l.starts_with("pub mod ")
                || l.ends_with(" where")
                || named(l).is_some_and(|x| children.contains(&x))
        })
        .collect();
    let there: Vec<String> = kept.iter().filter_map(|l| named(l)).collect();
    let missing: Vec<&String> = children.iter().filter(|c| !there.contains(c)).collect();
    if !missing.is_empty() || kept.len() != was.lines().count() {
        let mut now = String::new();
        for child in missing {
            now.push_str(&format!("pub mod {child}\n"));
        }
        for line in kept {
            now.push_str(line);
            now.push('\n');
        }
        // (put in place whole: another test's antt may be reading it)
        let whole = parent.with_extension(format!("laid-{:?}", std::thread::current().id()));
        std::fs::write(&whole, now).expect("a module's file");
        std::fs::rename(&whole, parent).expect("a module's file");
    }
    for child in &children {
        lay_children(&dir.join(child), &dir.join(format!("{child}.antt")), false);
    }
}

fn holds_a_module(dir: &std::path::Path) -> bool {
    (std::fs::read_dir(dir).into_iter().flatten().flatten()).any(|entry| {
        if entry.file_type().is_ok_and(|t| t.is_symlink()) {
            return false;
        }
        let path = entry.path();
        match path.is_dir() {
            true => !path.join("antt-project.json").exists() && holds_a_module(&path),
            false => {
                (path.to_str()).is_some_and(|p| p.ends_with(".antt") && !p.ends_with(".core.antt"))
            }
        }
    })
}
