//! A build script has to run again after a change of what it reads, and one that names no input after any
//! change in its package. Many name all of `src`. Asking Cargo to run it also checks the whole package with
//! rustc, which takes seconds. So Danger runs the script that Cargo
//! compiled itself, in the environment that Cargo gave it. If it does something else, Danger takes that
//! over where it is plain what Cargo would make of it, and else asks Cargo.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use super::files::Inputs;
use super::json::Json;
use super::unit_cache::contents_of;
use crate::cli::quoted;

/// A run of a script by Cargo.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Run {
    pub program: PathBuf,
    /// What Cargo added to its own environment.
    pub variables: Vec<(String, String)>,
}

impl Run {
    pub(super) fn variable(&self, name: &str) -> Option<&str> {
        self.variables.iter().find(|it| it.0 == name).map(|it| it.1.as_str())
    }
}

/// The scripts' runs that `cargo check -vv` told of. A value may have any character, so only the shell's
/// rules say where one ends.
pub(super) fn runs_in(told: &str) -> Vec<Run> {
    let mut runs = Vec::new();
    for part in told.split("     Running `").skip(1) {
        let Some(mut words) = words(part) else { continue };
        let Some(program) = words.iter().position(|word| !is_assignment(word)) else { continue };
        // Cargo 1.101 spells it as a crate's name.
        let is_script = Path::new(&words[program]).file_stem().is_some_and(|name| name.to_string_lossy().replace('_', "-").starts_with("build-script-"));
        if !is_script || program + 1 != words.len() {
            continue;
        }
        words.truncate(program + 1);
        let program = PathBuf::from(words.pop().unwrap_or_default());
        let variables = words.iter().filter_map(|word| word.split_once('=')).map(|(a, b)| (a.to_owned(), b.to_owned())).collect();
        runs.push(Run { program, variables });
    }
    runs
}

fn is_assignment(word: &str) -> bool {
    word.split_once('=').is_some_and(|(name, _)| !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
}

/// Those of a command up to the backtick that ends it, or None if there is none.
fn words(command: &str) -> Option<Vec<String>> {
    let (mut all, mut word, mut is_quoted) = (Vec::new(), String::new(), false);
    let mut rest = command.chars();
    while let Some(c) = rest.next() {
        match c {
            '\'' => is_quoted = !is_quoted,
            _ if is_quoted => word.push(c),
            '\\' => word.push(rest.next()?),
            ' ' => all.push(std::mem::take(&mut word)),
            '`' => {
                all.push(word);
                return Some(all);
            }
            _ => word.push(c),
        }
    }
    None
}

/// A script, with what it did when its inputs were in this state.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Script {
    pub folder: PathBuf,
    /// What it named, or its whole package.
    pub inputs: Inputs,
    pub run: Run,
    /// The file that has what it printed.
    pub printed: PathBuf,
    pub out_dir: PathBuf,
    /// A digest of all that is there.
    pub made: String,
}

impl Script {
    /// Runs it, for what it prints. None if it fails.
    fn output(&self) -> Option<Vec<u8>> {
        let mut command = Command::new(&self.run.program);
        command.current_dir(&self.folder).stdin(Stdio::null()).stderr(Stdio::null());
        command.envs(toolchain_variables(&self.run)).envs(self.run.variables.iter().map(|(name, value)| (name, value)));
        command.output().ok().filter(|output| output.status.success()).map(|output| output.stdout)
    }

    /// Runs it if an input has changed, and gives the variables that it now sets, which were `before`.
    /// What it prints is kept in `folder`. None if only Cargo can tell what follows from that.
    pub(super) fn renew(&mut self, before: &[(String, String)], folder: &Path) -> Option<Vec<(String, String)>> {
        let started = std::time::SystemTime::now();
        let states = self.inputs.now();
        if states == self.inputs {
            return Some(before.to_vec());
        }
        let printed = std::fs::read(&self.printed).ok()?;
        let output = self.output()?;
        if output == printed && contents_of(&self.out_dir).as_ref() == Some(&self.made) {
            self.inputs = states;
            return Some(before.to_vec());
        }
        let old = Printed::read(std::str::from_utf8(&printed).ok()?)?;
        if old.variables != before {
            return None;
        }
        let text = String::from_utf8(output).ok()?;
        let new = Printed::read(&text)?;
        if new.others != old.others || new.inputs.is_empty() != old.inputs.is_empty() {
            return None;
        }
        self.inputs = if new.inputs.is_empty() { states } else { new.inputs_in(&self.folder, &states, started)? };
        self.made = contents_of(&self.out_dir)?;
        let printed = folder.join(format!("printed-{}", super::host::digest(&[&self.out_dir.to_string_lossy(), &text])));
        std::fs::write(&printed, text).ok()?;
        self.printed = printed;
        Some(new.variables)
    }

    pub(super) fn json(&self) -> String {
        let path = |path: &Path| quoted(&path.to_string_lossy());
        let variables: Vec<String> = self.run.variables.iter().map(|(a, b)| format!("[{},{}]", quoted(a), quoted(b))).collect();
        format!(
            "{{\"folder\":{},\"inputs\":{},\"program\":{},\"variables\":[{}],\"printed\":{},\"out_dir\":{},\"made\":{}}}",
            path(&self.folder),
            self.inputs.json(),
            path(&self.run.program),
            variables.join(","),
            path(&self.printed),
            path(&self.out_dir),
            quoted(&self.made)
        )
    }

    pub(super) fn read(json: &Json) -> Option<Self> {
        let text = |key: &str| json.get(key).str().map(str::to_owned);
        let pair = |pair: &Json| <[String; 2]>::try_from(pair.strings()).ok().map(|[a, b]| (a, b));
        Some(Self {
            folder: text("folder")?.into(),
            inputs: Inputs::read(json.get("inputs"))?,
            run: Run {
                program: text("program")?.into(),
                variables: json.get("variables").array().iter().map(pair).collect::<Option<_>>()?,
            },
            printed: text("printed")?.into(),
            out_dir: text("out_dir")?.into(),
            made: text("made")?,
        })
    }
}

/// What a script printed for Cargo.
#[derive(Debug, Default, PartialEq)]
struct Printed {
    /// Each `rustc-env`.
    variables: Vec<(String, String)>,
    /// Each `rerun-if-changed` and `rerun-if-env-changed`.
    inputs: Vec<(String, String)>,
    /// The rest of what it asks for, line by line.
    others: Vec<String>,
}

impl Printed {
    /// None if a line may mean something for another package, or if Cargo has rules of its own for it.
    fn read(text: &str) -> Option<Self> {
        let mut found = Self::default();
        for line in text.lines() {
            let Some(told) = line.strip_prefix("cargo::").or_else(|| line.strip_prefix("cargo:")) else { continue };
            let (name, value) = told.split_once('=')?;
            if value.trim_end() != value {
                return None;
            }
            match name {
                "rustc-env" => {
                    let (name, value) = value.split_once('=')?;
                    if name == "RUSTC_BOOTSTRAP" {
                        return None;
                    }
                    found.variables.push((name.to_owned(), value.to_owned()));
                }
                "rerun-if-changed" | "rerun-if-env-changed" => found.inputs.push((name.to_owned(), value.to_owned())),
                "warning" => {}
                _ if name.starts_with("rustc-") => found.others.push(told.to_owned()),
                _ => return None,
            }
        }
        Some(found)
    }

    /// The state of each input when the script `started`, which `states` has for those named before.
    fn inputs_in(&self, folder: &Path, states: &Inputs, started: std::time::SystemTime) -> Option<Inputs> {
        let mut found = Inputs::default();
        for (name, value) in &self.inputs {
            if name == "rerun-if-env-changed" {
                found.variable(value);
                continue;
            }
            let path = folder.join(value);
            // Cargo runs a script each time if what it named is not there.
            let changed = std::fs::metadata(&path).and_then(|it| it.modified()).ok()?;
            match states.state(&path) {
                Some(state) => found.path_as(path, state.to_owned()),
                None if changed >= started => return None,
                None => found.path(path),
            }
        }
        Some(found)
    }
}

/// What rustup's `cargo` sets for all below it, which Cargo doesn't tell of.
fn toolchain_variables(run: &Run) -> Vec<(&'static str, PathBuf)> {
    let mut found = Vec::new();
    let mut add = |name: &'static str, value: &Path| {
        if std::env::var_os(name).is_none() {
            found.push((name, value.to_owned()));
        }
    };
    if let Some(home) = std::env::home_dir() {
        add("CARGO_HOME", &home.join(".cargo"));
    }
    // It is `HOME/toolchains/NAME/bin/cargo`.
    let above: Vec<&Path> = run.variable("CARGO").map(|cargo| Path::new(cargo).ancestors().skip(2).take(3).collect()).unwrap_or_default();
    if let [toolchain, all, home] = above[..] {
        if all.file_name().is_some_and(|name| name == "toolchains") {
            add("RUSTUP_HOME", home);
            add("RUSTUP_TOOLCHAIN", Path::new(toolchain.file_name().unwrap_or_default()));
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_environment_of_a_script() {
        let told = "   Compiling vv v0.1.0 (/a)\n     Running `CARGO_CRATE_NAME=build_script_build /bin/rustc --crate-name build_script_build`\n\
            \x20    Running `A='' B='it'\\''s a \"x\" $y `z`\nsecond=line' C=/plain,1 '/a b/build-script-build'`\n[vv 0.1.0] D=4\n\
            \x20    Running `A=1 /b/build_script_main`\n     Running `A=1 /b/build-script-cut";
        let pair = |a: &str, b: &str| (a.to_owned(), b.to_owned());
        assert_eq!(
            runs_in(told),
            [
                Run { program: "/a b/build-script-build".into(), variables: vec![pair("A", ""), pair("B", "it's a \"x\" $y `z`\nsecond=line"), pair("C", "/plain,1")] },
                Run { program: "/b/build_script_main".into(), variables: vec![pair("A", "1")] },
            ]
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_script_runs_again_after_a_change() {
        use std::os::unix::fs::PermissionsExt;
        let root = std::env::temp_dir().join(format!("danger-rerun-{}", std::process::id()));
        let (folder, out_dir) = (root.join("p"), root.join("out"));
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::create_dir_all(&out_dir).unwrap();
        let program = root.join("build-script-build");
        std::fs::write(&program, "#!/bin/sh\necho \"$TOLD\"; cat a; cat b > \"$OUT_DIR/b\"; echo run >> ../runs; test ! -f fails\n").unwrap();
        std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)).unwrap();
        for (name, text) in [("a", "cargo:rustc-env=A=1"), ("b", "2"), ("c", "3")] {
            std::fs::write(folder.join(name), text).unwrap();
        }
        std::fs::write(root.join("printed"), "it\ncargo:rustc-env=A=1").unwrap();
        std::fs::write(out_dir.join("b"), "2").unwrap();
        let variables = vec![("TOLD".to_owned(), "it".to_owned()), ("OUT_DIR".to_owned(), out_dir.to_string_lossy().into_owned())];
        let mut inputs = Inputs::default();
        inputs.path(folder.clone());
        let script = Script {
            inputs,
            made: contents_of(&out_dir).unwrap(),
            run: Run { program, variables },
            printed: root.join("printed"),
            folder: folder.clone(),
            out_dir,
        };
        let mut script = Script::read(&Json::parse(&script.json()).unwrap()).unwrap();
        let runs = || std::fs::read_to_string(root.join("runs")).unwrap_or_default().lines().count();
        let write = |name: &str, text: &str| std::fs::write(folder.join(name), text).unwrap();
        let set = |value: &str| vec![("A".to_owned(), value.to_owned())];
        assert_eq!(script.renew(&set("1"), &root), Some(set("1")));
        assert_eq!(runs(), 0, "nothing changed");
        write("c", "other");
        let before = script.clone();
        assert_eq!(script.renew(&set("1"), &root), Some(set("1")), "it reads no `c`");
        assert_eq!((runs(), &script.made, &script.printed), (1, &before.made, &before.printed));
        assert_eq!(script.renew(&set("1"), &root), Some(set("1")));
        assert_eq!(runs(), 1, "it ran for this state");
        write("a", "cargo:rustc-env=A=longer");
        assert_eq!(script.clone().renew(&set("0"), &root), None, "Cargo said something else of what it printed");
        assert_eq!(script.renew(&set("1"), &root), Some(set("longer")));
        write("b", "longer");
        assert_eq!(script.renew(&set("longer"), &root), Some(set("longer")));
        assert_eq!(Some(&script.made), contents_of(&script.out_dir).as_ref());
        assert_ne!(script.made, before.made, "it makes another file");
        for (line, why) in [
            ("cargo:rustc-link-lib=z", "Cargo links it"),
            ("cargo:include=/usr", "another package's script may read it"),
            ("cargo::error=no", "it ends the build"),
            ("cargo:rustc-env=RUSTC_BOOTSTRAP=1", "Cargo has a rule for it"),
            ("cargo:rerun-if-changed=c", "it named nothing before"),
        ] {
            write("a", line);
            assert_eq!(script.clone().renew(&set("longer"), &root), None, "{why}");
        }
        write("a", "cargo:rustc-env=A=2");
        write("fails", "");
        assert_eq!(script.clone().renew(&set("longer"), &root), None, "it fails");
        std::fs::remove_file(folder.join("fails")).unwrap();
        assert_eq!(script.renew(&set("longer"), &root), Some(set("2")));
        std::fs::remove_dir_all(root).unwrap();
    }
}
