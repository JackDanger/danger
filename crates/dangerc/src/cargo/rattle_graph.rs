//! Read the literal Rattle crate declarations used by upstream examples.
//! No Starlark evaluation, glob expansion, repository fetching or import guessing.

use std::collections::HashSet;
use std::path::{Component, Path, PathBuf};

#[derive(Debug)]
pub(super) struct Unit {
    pub(super) name: String,
    pub(super) root: PathBuf,
    pub(super) deps: Vec<String>,
}

struct Reader<'a>(&'a str);

impl<'a> Reader<'a> {
    fn rest(&mut self) -> &'a str {
        self.0 = self.0.trim_start();
        while self.0.starts_with('#') {
            self.0 = self.0.split_once('\n').map_or("", |(_, s)| s.trim_start());
        }
        self.0
    }

    fn take(&mut self, ch: char) -> bool {
        if let Some(rest) = self.rest().strip_prefix(ch) {
            self.0 = rest;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, ch: char) -> Result<(), String> {
        if self.take(ch) {
            Ok(())
        } else {
            Err(format!(
                "expected `{ch}`. Only literal Rattle rules are supported"
            ))
        }
    }

    fn word(&mut self) -> Result<&'a str, String> {
        let s = self.rest();
        self.0 = s.trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
        if s.len() == self.0.len() {
            return Err("expected a Rattle rule or attribute name".into());
        }
        Ok(&s[..s.len() - self.0.len()])
    }

    fn string(&mut self) -> Result<&'a str, String> {
        let quote = if self.take('"') {
            '"'
        } else {
            self.expect('\'')?;
            '\''
        };
        let (value, rest) = self.0.split_once(quote).ok_or("unterminated string")?;
        if value.contains(['\\', '\n', '\r']) {
            return Err("use a single-line string without escapes".into());
        }
        self.0 = rest;
        Ok(value)
    }

    fn strings(&mut self, end: char) -> Result<Vec<&'a str>, String> {
        let mut values = Vec::new();
        while !self.take(end) {
            values.push(self.string()?);
            if !self.take(',') {
                self.expect(end)?;
                break;
            }
        }
        Ok(values)
    }

    // These sibling rules describe tests and proof-only logic. They cannot
    // supply a crate dependency for an explicitly unproved build.
    fn auxiliary_value(&mut self) -> Result<(), String> {
        if self.take('[') {
            self.strings(']')?;
        } else if self.take('{') {
            while !self.take('}') {
                self.string()?;
                self.expect(':')?;
                self.string()?;
                if !self.take(',') {
                    self.expect('}')?;
                    break;
                }
            }
        } else {
            self.string()?;
        }
        Ok(())
    }
}

fn identifier(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

const USE_BAZEL: &str = "Use Bazel for this target";

/// A hint for the requested project, even if a dependency failed. Only
/// recognize a literal name after the initial loads. This never resolves
/// dependencies or executes Starlark. Restrict every printed shell word.
fn build_label(workspace: &Path, project: &Path, library: bool) -> Option<String> {
    let mut package = Vec::new();
    for part in project.strip_prefix(workspace).ok()?.iter() {
        let name = part.to_str()?;
        if !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
        {
            return None;
        }
        package.push(name);
    }
    let text = std::fs::read_to_string(project.join("BUILD.bazel")).ok()?;
    let mut input = Reader(&text);
    loop {
        let rule = input.word().ok()?;
        input.expect('(').ok()?;
        match rule {
            "load" => {
                input.strings(')').ok()?;
            }
            "rattle_library" if library => break,
            "rattle_binary" if !library => break,
            _ => return None,
        }
    }
    if input.word().ok()? != "name" || !input.take('=') {
        return None;
    }
    let target = input.string().ok()?;
    if !identifier(target) || !(input.take(',') || input.take(')')) {
        return None;
    }
    Some(format!("//{}:{target}", package.join("/")))
}

fn declaration(text: &str, library: bool) -> Result<(&str, Vec<&str>), String> {
    let mut input = Reader(text);
    let mut found = None;
    while !input.rest().is_empty() {
        let rule = input.word()?;
        input.expect('(')?;
        let auxiliary = match rule {
            "load" => {
                let args = input.strings(')')?;
                match args.as_slice() {
                    ["//bazel:rules.bzl", "rattle_library" | "rattle_binary"]
                    | ["//tests:defs.bzl", "program_test" | "verdict_test"]
                    | ["//bazel:proofs.bzl", "rattle_logic"]
                    | ["@rules_shell//shell:sh_test.bzl", "sh_test"] => {}
                    _ => return Err(format!("unsupported Bazel load {args:?}. {USE_BAZEL}")),
                }
                continue;
            }
            "sh_test" | "verdict_test" | "rattle_logic" => true,
            "rattle_library" | "rattle_binary" | "program_test" => false,
            _ => return Err(format!("unsupported Bazel rule `{rule}`. {USE_BAZEL}")),
        };
        let mut name = None;
        let mut deps = Vec::new();
        let mut seen = HashSet::new();
        while !input.take(')') {
            let key = input.word()?;
            if !seen.insert(key) {
                return Err(format!("duplicate `{key}` in {rule}"));
            }
            input.expect('=')?;
            match key {
                _ if auxiliary => input.auxiliary_value()?,
                "name" => name = Some(input.string()?),
                "deps" => {
                    if !input.take('[') {
                        return Err("deps must be a literal list of local //package labels".into());
                    }
                    deps = input.strings(']')?;
                }
                "logic" => {
                    input.string()?;
                }
                "visibility" | "tags" => {
                    input.expect('[')?;
                    input.strings(']')?;
                }
                "proved" | "interpret" | "optimize_too" if rule == "program_test" => {
                    if !matches!(input.word()?, "True" | "False") {
                        return Err(format!("expected True or False for `{key}`"));
                    }
                }
                _ => return Err(format!("unsupported {rule} attribute `{key}`. {USE_BAZEL}")),
            }
            if !input.take(',') {
                input.expect(')')?;
                break;
            }
        }
        if auxiliary {
            continue;
        }
        if found.is_some() {
            return Err("multiple Rattle targets. Use Bazel to choose one".into());
        }
        if (rule == "rattle_library") != library {
            let expected = if library { "src/lib.rt" } else { "src/main.rt" };
            return Err(format!("`{rule}` does not match {expected}"));
        }
        let name = name.ok_or("missing Rattle crate name")?;
        if !identifier(name)
            || matches!(
                name.to_ascii_lowercase().as_str(),
                "core" | "std" | "os" | "access" | "heap" | "alloc" | "global"
            )
        {
            return Err(format!("invalid or reserved Rattle crate name `{name}`"));
        }
        found = Some((name, deps));
    }
    found.ok_or_else(|| "expected a literal rattle_library, rattle_binary or program_test".into())
}

fn regular(path: &Path, directory: bool) -> Result<bool, String> {
    match path.symlink_metadata() {
        Ok(m) if m.is_symlink() => Err(format!(
            "{} is a symlink. Use a regular Rattle checkout",
            path.display()
        )),
        Ok(m) if (directory && m.is_dir()) || (!directory && m.is_file()) => Ok(true),
        Ok(_) => Err(format!("unexpected file type at {}", path.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!("cannot inspect {}: {e}", path.display())),
    }
}

fn visit(
    workspace: &Path,
    root: &Path,
    library: bool,
    active: &mut HashSet<PathBuf>,
    units: &mut Vec<Unit>,
) -> Result<String, String> {
    if let Some(unit) = units.iter().find(|unit| unit.root == root) {
        return Ok(unit.name.clone());
    }
    if !active.insert(root.to_owned()) {
        return Err(format!("Rattle dependency cycle at {}", root.display()));
    }
    if active.len() > 64 {
        return Err(format!(
            "Rattle dependencies are nested too deeply. {USE_BAZEL}"
        ));
    }
    let build = root.join("BUILD.bazel");
    let src = root.join("src");
    let entry = src.join(if library { "lib.rt" } else { "main.rt" });
    if !regular(&build, false)? {
        return Err(format!(
            "no local Rattle rules at {}. Use Bazel to resolve this dependency.",
            build.display()
        ));
    }
    if !regular(&src, true)? || !regular(&entry, false)? {
        return Err(format!(
            "no crate entry at {}. Check for aliases or generated targets in {}. {USE_BAZEL}",
            entry.display(),
            build.display()
        ));
    }
    let text = std::fs::read_to_string(&build)
        .map_err(|e| format!("cannot read {}: {e}", build.display()))?;
    let (name, labels) =
        declaration(&text, library).map_err(|e| format!("{}: {e}", build.display()))?;
    let mut deps = Vec::new();
    for label in labels {
        if matches!(label, "//library/core" | "//library/std") {
            continue;
        }
        let invalid = || {
            format!(
                "{}: expected a local //package or //package:name dependency, got `{label}`",
                build.display()
            )
        };
        let path = label.strip_prefix("//").ok_or_else(invalid)?;
        let (package, target) = path
            .split_once(':')
            .unwrap_or((path, path.rsplit('/').next().unwrap_or("")));
        if !identifier(target) {
            return Err(invalid());
        }
        let mut folder = workspace.to_owned();
        for segment in package.split('/') {
            if segment.is_empty()
                || !segment
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
            {
                return Err(invalid());
            }
            folder.push(segment);
            if !regular(&folder, true)? {
                return Err(format!("{}: missing dependency `{label}`", build.display()));
            }
            if regular(&folder.join("MODULE.bazel"), false)? {
                return Err(format!(
                    "dependency `{label}` crosses into another Bazel workspace"
                ));
            }
        }
        let dep = visit(workspace, &folder, true, active, units)?;
        if dep != target {
            return Err(format!(
                "{}: dependency `{label}` names a target other than `{dep}`",
                build.display()
            ));
        }
        if deps.contains(&dep) {
            return Err(format!("duplicate Rattle dependency `{label}`"));
        }
        deps.push(dep);
    }
    if units
        .iter()
        .any(|unit| unit.name.eq_ignore_ascii_case(name))
    {
        return Err(format!(
            "duplicate Rattle crate name `{name}` at {}",
            root.display()
        ));
    }
    active.remove(root);
    units.push(Unit {
        name: name.to_owned(),
        root: root.to_owned(),
        deps,
    });
    Ok(name.to_owned())
}

pub(super) fn discover(project: &Path, entry: &Path) -> Result<Option<Vec<Unit>>, String> {
    if !project.is_absolute()
        || project
            .components()
            .any(|part| part == Component::ParentDir)
    {
        return Err("expected an absolute Rattle project directory".into());
    }
    let mut dir = PathBuf::new();
    for part in project.components() {
        dir.push(part);
        if matches!(part, Component::Normal(_)) && !regular(&dir, true)? {
            return Err(format!("missing project directory {}", dir.display()));
        }
    }
    if !regular(&project.join("BUILD.bazel"), false)? {
        return Ok(None);
    }
    let library = entry == project.join("src/lib.rt");
    if !library && entry != project.join("src/main.rt") {
        return Err("Rattle projects need src/main.rt or src/lib.rt".into());
    }
    for workspace in project.ancestors() {
        if regular(&workspace.join("MODULE.bazel"), false)? {
            let mut units = Vec::new();
            if let Err(error) = visit(workspace, project, library, &mut HashSet::new(), &mut units)
            {
                if let Some(reason) = error.strip_suffix(USE_BAZEL) {
                    if let Some(label) = build_label(workspace, project, library) {
                        return Err(format!("{reason}From this Bazel workspace on Linux, try `bazel build {label}`."));
                    }
                }
                return Err(error);
            }
            return Ok(Some(units));
        }
    }
    Err(format!("no MODULE.bazel above {}", project.display()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    struct Project(PathBuf);

    impl Project {
        fn new(name: &str) -> Self {
            let root = std::env::temp_dir()
                .canonicalize()
                .unwrap()
                .join(format!("danger-rattle-{name}-{}", std::process::id()));
            fs::create_dir(&root).unwrap();
            fs::write(root.join("MODULE.bazel"), "").unwrap();
            Self(root)
        }

        fn add(&self, package: &str, source: &str, rules: &str) -> PathBuf {
            let folder = self.0.join(package);
            fs::create_dir_all(folder.join("src")).unwrap();
            fs::write(folder.join("BUILD.bazel"), rules).unwrap();
            fs::write(folder.join("src").join(source), "").unwrap();
            folder
        }
    }

    impl Drop for Project {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn unsupported_rules_point_to_the_requested_target_not_the_failing_dependency() {
        let p = Project::new("build-hint");
        let dep = p.add(
            "dep",
            "lib.rt",
            r#"
            load("//bazel:rules.bzl", "rattle_library")
            load("//local:cpu.bzl", "CPU")
            rattle_library(name="dep", processor=CPU)"#,
        );
        let app = p.add(
            "apps/fast-cli",
            "main.rt",
            r#"
            # rattle_binary(name="stale")
            rattle_binary(name="driver", deps=["//dep"])"#,
        );
        for (root, source, target) in [
            (&app, "src/main.rt", "//apps/fast-cli:driver"),
            (&dep, "src/lib.rt", "//dep:dep"),
        ] {
            let error = discover(root, &root.join(source)).unwrap_err();
            assert!(error.contains("unsupported Bazel load"), "{error}");
            assert!(
                error.contains(&format!("`bazel build {target}`")),
                "{error}"
            );
        }
        for (package, rule) in [
            ("unsafe$name", "rattle_library(name='a')"),
            ("expr", "rattle_library(name='a' + suffix)"),
            ("variable", "rattle_library(name=NAME)"),
            ("multiline", "rattle_library(name='a\\nb')"),
            ("shell", "rattle_library(name='$(cmd)')"),
        ] {
            let path = p.add(package, "lib.rt", rule);
            assert_eq!(build_label(&p.0, &path, true), None);
        }
    }

    #[test]
    fn program_test_keeps_direct_dependencies_in_order_and_shares_transitive_library() {
        let p = Project::new("graph");
        let base = p.add("a", "lib.rt", r#"rattle_library(name="base")"#);
        p.add(
            "b",
            "lib.rt",
            r#"rattle_library(name="b", deps=["//a:base"])"#,
        );
        let app = p.add(
            "examples/tests",
            "main.rt",
            r#"
            load("//tests:defs.bzl", "program_test")
            # rattle_library(name="ignored")
            program_test(name = 'hard', interpret=False, optimize_too=True,
                         deps = ["//b", "//library/std", "//a:base",],)
        "#,
        );
        let graph = discover(&app, &app.join("src/main.rt")).unwrap().unwrap();
        assert_eq!(
            graph.iter().map(|u| u.name.as_str()).collect::<Vec<_>>(),
            ["base", "b", "hard"]
        );
        assert_eq!(graph[0].root, base);
        assert_eq!(graph[1].deps, ["base"]);
        assert_eq!(graph[2].deps, ["b", "base"]);
    }

    #[test]
    fn literal_proof_and_test_rules_are_not_crate_dependencies() {
        let rules = r#"
            load("//bazel:rules.bzl", "rattle_library")
            rattle_logic(name="proof", libraries={"//foo:bar": "Bar"}, visibility=[":__subpackages__"])
            rattle_library(name="exprc", logic=":proof", deps=["//library/std"])
            sh_test(name="run", args=["$(rootpath :cli)"], srcs=["run.sh"])
            verdict_test(name="verdict", program=":cli")
        "#;
        assert_eq!(
            declaration(rules, true).unwrap(),
            ("exprc", vec!["//library/std"])
        );
        for bad in [
            r#"rattle_binary(name="app", deps=select({}))"#,
            r#"rattle_binary(name="app", deps=[] + OTHER)"#,
            r#"rattle_binary(name="app", o3=True)"#,
            r#"rattle_binary(name="app", name="app")"#,
            r#"rattle_binary(name="app") rattle_binary(name="alt")"#,
            r#"rattle_binary(name="std")"#,
            r#"rattle_binary(name="bad;name")"#,
            r#"load("@repo//:rules.bzl","rattle_binary") rattle_binary(name="app")"#,
        ] {
            assert!(declaration(bad, false).is_err(), "{bad}");
        }
    }

    #[test]
    fn rejects_nonlocal_labels_cycles_and_mismatched_targets() {
        let p = Project::new("invalid");
        let dep = p.add("pkg", "lib.rt", "rattle_library(name='pkg')");
        for label in [
            "@repo//pkg",
            "//../pkg",
            "//pkg:other",
            "//app",
            "//pkg::pkg",
            ":pkg",
        ] {
            let app = p.add(
                "app",
                "lib.rt",
                &format!("rattle_library(name='app', deps=['{label}'])"),
            );
            assert!(discover(&app, &app.join("src/lib.rt")).is_err(), "{label}");
        }
        let app = p.add(
            "app",
            "lib.rt",
            "rattle_library(name='app', deps=['//pkg'])",
        );
        let entry = app.join("src/lib.rt");
        fs::write(dep.join("MODULE.bazel"), "").unwrap();
        assert!(discover(&app, &entry).unwrap_err().contains("workspace"));
        fs::remove_file(app.join("BUILD.bazel")).unwrap();
        assert!(discover(&app, &entry).unwrap().is_none());
    }

    #[cfg(unix)]
    #[test]
    fn refuses_symlinked_ancestors_and_sources() {
        use std::os::unix::fs::symlink;
        let p = Project::new("links");
        let dep = p.add("real/pkg", "lib.rt", "rattle_library(name='pkg')");
        let app = p.add(
            "app",
            "main.rt",
            "rattle_binary(name='app', deps=['//alias/pkg'])",
        );
        symlink(p.0.join("real"), p.0.join("alias")).unwrap();
        assert!(discover(&app, &app.join("src/main.rt"))
            .unwrap_err()
            .contains("symlink"));
        let entry = dep.join("src/lib.rt");
        fs::remove_file(&entry).unwrap();
        symlink(app.join("src/main.rt"), &entry).unwrap();
        assert!(discover(&dep, &entry).unwrap_err().contains("symlink"));
    }
}
