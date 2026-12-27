//! Reuses the native program of a `.dg` file when nothing that goes into it changed: not the source,
//! the options or the compiler. The program itself is hashed too, so a changed or damaged one is
//! built again.

use std::path::{Path, PathBuf};
use std::process::Command;

use crate::cli::toolchain::sha256_bytes;

/// What a source may name that is not in its text. Such a program is always built.
const OUTSIDE: [&str; 4] = ["include", "env!", "extern crate", "asm!"];
/// Attributes that name a file, as whole words, since `fastpath` names none.
const ATTRIBUTES: [&str; 2] = ["path", "link"];

pub(crate) struct Stamp {
    file: PathBuf,
    key: String,
    output: PathBuf,
}

impl Stamp {
    /// None if the text does not say all that `command` reads.
    pub(crate) fn of(command: &Command, source: &Path, output: &Path, dir: &Path) -> Option<Stamp> {
        let text = std::fs::read_to_string(source).ok()?;
        if !says_all(&text) {
            return None;
        }
        let compiler = Command::new(command.get_program()).arg("-vV").output().ok().filter(|o| o.status.success())?;
        let mut all = compiler.stdout;
        for arg in command.get_args() {
            all.extend(arg.as_encoded_bytes());
            all.push(0);
        }
        all.extend(text.as_bytes());
        let place = sha256_bytes(output.as_os_str().as_encoded_bytes());
        Some(Stamp { file: dir.join(format!("native-{}", &place[..16])), key: sha256_bytes(&all), output: output.to_owned() })
    }

    fn now(&self) -> Option<String> {
        Some(format!("{} {}\n", self.key, sha256_bytes(&std::fs::read(&self.output).ok()?)))
    }

    pub(crate) fn is_current(&self) -> bool {
        std::fs::read_to_string(&self.file).is_ok_and(|was| self.now().is_some_and(|now| now == was))
    }

    /// Remembers what was just built. A stamp that cannot be written costs the next build its time.
    pub(crate) fn built(&self) {
        match self.now() {
            Some(now) => drop(std::fs::write(&self.file, now)),
            None => self.forget(),
        }
    }

    pub(crate) fn forget(&self) {
        let _ = std::fs::remove_file(&self.file);
    }
}

/// Whether nothing but its text goes into a Rust program.
pub(crate) fn says_all(text: &str) -> bool {
    let mut words = text.split(|c: char| !c.is_alphanumeric() && c != '_');
    !OUTSIDE.iter().any(|word| text.contains(word)) && !words.any(|w| ATTRIBUTES.contains(&w)) && !names_a_file(text)
}

/// Whether the text has a `mod NAME;`, whose items are in another file.
fn names_a_file(text: &str) -> bool {
    let words: Vec<&str> = text.split_whitespace().collect();
    words.windows(2).any(|w| w[0] == "mod" && w[1].contains(';')) || words.windows(3).any(|w| w[0] == "mod" && w[2].starts_with(';'))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_attribute_that_names_a_file_is_seen() {
        assert!(!says_all("# [path = \"x.rs\"] mod a {}") && !says_all("#[link(name = \"c\")]") && says_all("fn fastpath() { linked() }"));
    }

    #[test]
    fn a_module_in_another_file_is_seen() {
        assert!(names_a_file("mod a;") && names_a_file("pub mod a ;") && !names_a_file("mod a { fn f() {} }"));
    }

    #[test]
    fn a_changed_source_option_or_program_is_built_again() {
        let dir = std::env::temp_dir().join(format!("danger-native-cache-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (source, output) = (dir.join("a.rs"), dir.join("a.out"));
        std::fs::write(&source, "fn main() {}").unwrap();
        std::fs::write(&output, "program").unwrap();
        let stamp = |options: &[&str]| Stamp::of(Command::new("rustc").args(options), &source, &output, &dir);
        assert!(!stamp(&["-O"]).unwrap().is_current());
        stamp(&["-O"]).unwrap().built();
        assert!(stamp(&["-O"]).unwrap().is_current() && !stamp(&[]).unwrap().is_current());
        std::fs::write(&output, "Program").unwrap();
        assert!(!stamp(&["-O"]).unwrap().is_current());
        std::fs::write(&output, "program").unwrap();
        std::fs::write(&source, "fn main() { }").unwrap();
        assert!(!stamp(&["-O"]).unwrap().is_current());
        std::fs::write(&source, "const A: &str = include_str!(\"a\"); fn main() {}").unwrap();
        assert!(stamp(&["-O"]).is_none());
        for file in std::fs::read_dir(&dir).unwrap() {
            std::fs::remove_file(file.unwrap().path()).unwrap();
        }
        std::fs::remove_dir(&dir).unwrap();
    }
}
