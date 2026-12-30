//! A build script has to run again after a change of what it reads, and one that names no input after any
//! change in its package. Many name all of `src`. Asking Cargo to run it also checks the whole package with
//! rustc, which takes seconds. So Danger runs the script that Cargo
//! compiled itself, in the environment that Cargo gave it, and asks Cargo only if it does something else.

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
        let is_script = Path::new(&words[program]).file_stem().is_some_and(|name| name.to_string_lossy().starts_with("build-script-"));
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
    /// Whether it would still do the same. It runs if an input has changed.
    pub(super) fn holds(&mut self) -> bool {
        let inputs = self.inputs.now();
        if inputs == self.inputs {
            return true;
        }
        let holds = self.does_the_same();
        if holds {
            self.inputs = inputs;
        }
        holds
    }

    fn does_the_same(&self) -> bool {
        let Ok(printed) = std::fs::read(&self.printed) else { return false };
        let mut command = Command::new(&self.run.program);
        command.current_dir(&self.folder).stdin(Stdio::null()).stderr(Stdio::null());
        command.envs(toolchain_variables(&self.run)).envs(self.run.variables.iter().map(|(name, value)| (name, value)));
        let Ok(output) = command.output() else { return false };
        output.status.success() && output.stdout == printed && contents_of(&self.out_dir).as_ref() == Some(&self.made)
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
            \x20    Running `A=1 /b/build-script-main`\n     Running `A=1 /b/build-script-cut";
        let pair = |a: &str, b: &str| (a.to_owned(), b.to_owned());
        assert_eq!(
            runs_in(told),
            [
                Run { program: "/a b/build-script-build".into(), variables: vec![pair("A", ""), pair("B", "it's a \"x\" $y `z`\nsecond=line"), pair("C", "/plain,1")] },
                Run { program: "/b/build-script-main".into(), variables: vec![pair("A", "1")] },
            ]
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_script_holds_until_it_does_something_else() {
        use std::os::unix::fs::PermissionsExt;
        let root = std::env::temp_dir().join(format!("danger-rerun-{}", std::process::id()));
        let (folder, out_dir) = (root.join("p"), root.join("out"));
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::create_dir_all(&out_dir).unwrap();
        let program = root.join("build-script-build");
        std::fs::write(&program, "#!/bin/sh\necho \"$TOLD\"; cat a; cat b > \"$OUT_DIR/b\"; echo run >> ../runs; test ! -f fails\n").unwrap();
        std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)).unwrap();
        for (name, text) in [("a", "1"), ("b", "2"), ("c", "3")] {
            std::fs::write(folder.join(name), text).unwrap();
        }
        std::fs::write(root.join("printed"), "it\n1").unwrap();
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
        assert!(script.holds());
        assert_eq!(runs(), 0, "nothing changed");
        std::fs::write(folder.join("c"), "other").unwrap();
        assert!(script.holds(), "it reads no `c`");
        assert_eq!(runs(), 1);
        assert!(script.holds());
        assert_eq!(runs(), 1, "it ran for this state");
        std::fs::write(folder.join("fails"), "").unwrap();
        assert!(!script.holds(), "it fails");
        std::fs::remove_file(folder.join("fails")).unwrap();
        std::fs::write(folder.join("a"), "longer").unwrap();
        assert!(!script.holds(), "it prints something else");
        assert!(!script.holds(), "it still does");
        std::fs::write(folder.join("a"), "1").unwrap();
        assert!(script.holds());
        std::fs::write(folder.join("b"), "longer").unwrap();
        assert!(!script.holds(), "it makes another file");
        std::fs::remove_dir_all(root).unwrap();
    }
}
