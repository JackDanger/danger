use crate::fx::FxHashMap;
use crate::mir::ItemId;
use std::collections::BTreeSet;

#[derive(Debug, Default)]
pub struct Sections {
    sections: FxHashMap<ItemId, String>,
    used: BTreeSet<ItemId>,
}

impl Sections {
    pub fn read(&mut self, paths: &[String]) -> Result<(), String> {
        for path in paths {
            let beside = format!("{path}.sections");
            if std::path::Path::new(&beside).exists() {
                self.read_file(&beside)?;
            }
        }
        Ok(())
    }

    pub fn read_file(&mut self, path: &str) -> Result<(), String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        self.add(path, &text)
    }

    pub fn add(&mut self, path: &str, text: &str) -> Result<(), String> {
        for line in text.lines().filter(|line| !line.trim().is_empty()) {
            let (kind, rest) = line
                .split_once(' ')
                .ok_or_else(|| format!("{path}: invalid line: {line}"))?;
            match kind {
                "section" => {
                    let (id_str, section) = rest
                        .split_once(' ')
                        .ok_or_else(|| format!("{path}: not `section ID NAME`: {line}"))?;
                    if section.is_empty() {
                        return Err(format!("{path}: empty section name: {line}"));
                    }
                    let id = parse_id(path, id_str, line)?;
                    self.sections.insert(id, section.to_string());
                }
                "used" => {
                    let id = parse_id(path, rest.trim(), line)?;
                    self.used.insert(id);
                }
                _ => return Err(format!("{path}: unknown directive: {line}")),
            }
        }
        Ok(())
    }

    pub fn section(&self, id: ItemId) -> Option<&str> {
        self.sections.get(&id).map(String::as_str)
    }

    pub fn is_used(&self, id: ItemId) -> bool {
        self.used.contains(&id)
    }

    pub fn used_ids(&self) -> impl Iterator<Item = ItemId> + '_ {
        self.used.iter().copied()
    }
}

fn parse_id(path: &str, text: &str, line: &str) -> Result<ItemId, String> {
    u64::from_str_radix(text.trim_start_matches("0x"), 16)
        .map_err(|_| format!("{path}: not an id: {line}"))
}

pub fn llvm_escape(section: &str) -> String {
    let mut out = String::with_capacity(section.len());
    for byte in section.bytes() {
        match byte {
            b'\\' => out.push_str("\\5C"),
            b'"' => out.push_str("\\22"),
            0x20..=0x7e => out.push(byte as char),
            other => {
                use std::fmt::Write;
                write!(out, "\\{other:02X}").unwrap();
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_sections_and_used() {
        let mut s = Sections::default();
        s.add(
            "test.sections",
            "section 0x10 .init_array\nused 0x10\nsection 0x20 __DATA,__mod_init_func\n",
        )
        .unwrap();
        assert_eq!(s.section(0x10), Some(".init_array"));
        assert!(s.is_used(0x10));
        assert_eq!(s.section(0x20), Some("__DATA,__mod_init_func"));
        assert!(!s.is_used(0x20));
        assert_eq!(s.section(0x30), None);
        assert_eq!(s.used_ids().collect::<Vec<_>>(), vec![0x10]);
    }

    #[test]
    fn escapes_llvm_section_names() {
        assert_eq!(llvm_escape(".init_array"), ".init_array");
        assert_eq!(llvm_escape("a\"b\\c"), "a\\22b\\5Cc");
    }

    #[test]
    fn rejects_malformed_lines() {
        let mut s = Sections::default();
        assert!(s.add("t", "bogus 0x1\n").is_err());
        assert!(s.add("t", "section 0x1 \n").is_err());
        assert!(s.add("t", "used nothex\n").is_err());
    }
}
