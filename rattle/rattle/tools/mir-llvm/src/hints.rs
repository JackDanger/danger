// Modified by Jack Danger for Danger, 2026.
use crate::mir::ItemId;
use std::collections::{HashMap, HashSet};

/// What `rattle mir` wrote beside each crate's MIR, as `MIR.inline`: the hints that Rattle's own
/// back end follows, which LLVM is given as rustc gives it `#[inline]`, `#[inline(always)]`,
/// `#[inline(never)]` and `#[cold]`.
#[derive(Debug, Default)]
pub struct Hints {
    inlining: HashMap<ItemId, Inlining>,
    cold: HashSet<ItemId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Inlining {
    Always,
    Inline,
    Never,
}

impl Inlining {
    fn attribute(self) -> &'static str {
        match self {
            Inlining::Always => "alwaysinline ",
            Inlining::Inline => "inlinehint ",
            Inlining::Never => "noinline ",
        }
    }
}

impl Hints {
    pub fn read(paths: &[String]) -> Result<Hints, String> {
        let mut hints = Hints::default();
        for path in paths {
            let hints_path = format!("{path}.inline");
            let text = std::fs::read_to_string(&hints_path).map_err(|e| {
                format!("{hints_path}: {e}; `rattle mir` writes it beside the MIR, or pass --no-inline-hints")
            })?;
            hints.add(&hints_path, &text)?;
        }
        Ok(hints)
    }

    pub fn read_file(&mut self, path: &str) -> Result<(), String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        self.add(path, &text)
    }

    /// The first line is `format 1`. Each other one is `always ID`, `inline ID`, `never ID` or
    /// `cold ID`, with the id in hexadecimal.
    fn add(&mut self, hints_path: &str, text: &str) -> Result<(), String> {
        let mut lines = text.lines();
        if lines.next() != Some("format 1") {
            return Err(format!("{hints_path}: not `format 1`; build the MIR again with this compiler"));
        }
        for line in lines {
            let (kind, id) = line.split_once(' ').ok_or_else(|| format!("{hints_path}: {line}"))?;
            let id = u64::from_str_radix(id.trim_start_matches("0x"), 16)
                .map_err(|_| format!("{hints_path}: not an id: {line}"))?;
            let inlining = match kind {
                "always" => Inlining::Always,
                "inline" => Inlining::Inline,
                "never" => Inlining::Never,
                "cold" => {
                    if !self.cold.insert(id) {
                        return Err(format!("{hints_path}: {id:#x} is cold twice"));
                    }
                    continue;
                }
                _ => return Err(format!("{hints_path}: {line}")),
            };
            if self.inlining.insert(id, inlining).is_some() {
                return Err(format!("{hints_path}: {id:#x} has two hints"));
            }
        }
        Ok(())
    }

    pub fn prefers_inline(&self, id: ItemId) -> bool {
        matches!(self.inlining.get(&id), Some(Inlining::Inline | Inlining::Always))
    }

    pub fn is_cold(&self, id: ItemId) -> bool {
        self.cold.contains(&id)
    }

    /// The function attributes for every instance of the function, each followed by a space.
    pub fn attributes(&self, id: ItemId) -> String {
        let mut attributes = String::new();
        if let Some(inlining) = self.inlining.get(&id) {
            attributes.push_str(inlining.attribute());
        }
        if self.cold.contains(&id) {
            attributes.push_str("cold ");
        }
        attributes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hints(text: &str) -> Result<Hints, String> {
        let mut hints = Hints::default();
        hints.add("test.inline", text)?;
        Ok(hints)
    }

    #[test]
    fn explicit_sidecars_accumulate_and_reject_duplicates() {
        let path = std::env::temp_dir().join(format!("mir-llvm-{}.inline", std::process::id()));
        let file = path.to_str().unwrap();
        let mut h = hints("format 1\ninline 1\n").unwrap();
        std::fs::write(&path, "format 1\ncold 2\n").unwrap();
        h.read_file(file).unwrap();
        assert_eq!(h.attributes(1), "inlinehint ");
        assert_eq!(h.attributes(2), "cold ");
        assert!(h.read_file(file).is_err());
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn gives_rustc_attributes() {
        let hints = hints("format 1\nalways 0x1\ninline 0x2\nnever 0x3\ncold 0x3\ncold 0x4\n").unwrap();
        assert_eq!(hints.attributes(1), "alwaysinline ");
        assert_eq!(hints.attributes(2), "inlinehint ");
        assert_eq!(hints.attributes(3), "noinline cold ");
        assert_eq!(hints.attributes(4), "cold ");
        assert_eq!(hints.attributes(5), "");
    }

    #[test]
    fn refuses_another_format() {
        assert!(hints("always 0x1\n").is_err());
        assert!(hints("").is_err());
    }

    #[test]
    fn refuses_two_hints_for_one_function() {
        assert!(hints("format 1\nalways 0x1\nnever 0x1\n").is_err());
        assert!(hints("format 1\ncold 0x1\ncold 0x1\n").is_err());
    }
}
