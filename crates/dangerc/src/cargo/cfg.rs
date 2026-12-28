//! The conditions of `cfg` and `cfg_attr`, as the fork evaluates them for one crate
//! (`syntax/expand/src/conditions.rt`): tests are off, a panic aborts, and target_* predicates
//! match the selected build target. A derive's input is configured with these before the macro sees
//! it, as rustc does.

use super::tokens::{Kind, Tokens};

#[derive(Clone, Debug)]
pub struct Cfg {
    pub features: Vec<String>,
    pub options: Vec<String>,
    pub valued: Vec<(String, String)>,
    pub debug_assertions: bool,
    pub target_arch: String,
    pub target_os: String,
    pub target_vendor: String,
}

impl Default for Cfg {
    fn default() -> Self {
        Self {
            features: Vec::new(),
            options: Vec::new(),
            valued: Vec::new(),
            debug_assertions: false,
            target_arch: "x86_64".to_string(),
            target_os: "linux".to_string(),
            target_vendor: "unknown".to_string(),
        }
    }
}

/// Whether the target or the build fixes this name, as the fork's `is_fixed_condition` says.
pub fn is_fixed(name: &str) -> bool {
    name.starts_with("target_")
        || matches!(
            name,
            "test"
                | "debug_assertions"
                | "true"
                | "false"
                | "unix"
                | "windows"
                | "feature"
                | "panic"
        )
}

impl Cfg {
    /// Whether the condition in the tokens from `first` up to `after` holds.
    pub fn holds(&self, tokens: &Tokens, first: usize, after: usize) -> Result<bool, String> {
        let mut all = true;
        let mut at = first;
        while at < after {
            let (value, next) = self.predicate(tokens, at, after)?;
            all &= value;
            if next == after {
                return Ok(all);
            }
            if tokens.is_punct(next, b',') {
                at = next + 1;
                continue;
            }
            return Err(format!(
                "a malformed `cfg` condition: `{}`",
                tokens.slice(first, after.saturating_sub(1).max(first))
            ));
        }
        Ok(all)
    }

    /// The value of the predicate at `index`, and the index after it.
    pub fn predicate(
        &self,
        tokens: &Tokens,
        index: usize,
        after: usize,
    ) -> Result<(bool, usize), String> {
        let malformed = || {
            format!(
                "a malformed `cfg` condition at `{}`",
                tokens.spelling(index)
            )
        };
        if index >= after || tokens.kind(index) != Some(Kind::Ident) {
            return Err(malformed());
        }
        let name = tokens.spelling(index);
        if tokens.kind(index + 1) == Some(Kind::Open(b'(')) && index + 1 < after {
            let close = tokens.partner[index + 1];
            let mut values = Vec::new();
            let mut at = index + 2;
            while at < close {
                let (value, next) = self.predicate(tokens, at, close)?;
                values.push(value);
                at = next;
                if tokens.is_punct(at, b',') {
                    at += 1;
                } else if at != close {
                    return Err(malformed());
                }
            }
            let value = match name {
                "all" => values.iter().all(|value| *value),
                "any" => values.iter().any(|value| *value),
                "not" if values.len() == 1 => !values[0],
                _ => return Err(malformed()),
            };
            return Ok((value, close + 1));
        }
        if tokens.is_punct(index + 1, b'=') && index + 2 < after {
            if tokens.kind(index + 2) != Some(Kind::Literal) {
                return Err(malformed());
            }
            let quoted = tokens.spelling(index + 2);
            let value = quoted
                .strip_prefix('"')
                .and_then(|it| it.strip_suffix('"'))
                .ok_or_else(malformed)?;
            return Ok((self.has_value(name, value), index + 3));
        }
        Ok((self.has(name), index + 1))
    }

    fn has(&self, name: &str) -> bool {
        match name {
            "debug_assertions" => self.debug_assertions,
            "true" | "unix" => true,
            _ if is_fixed(name) => false,
            _ => self.options.iter().any(|option| option == name),
        }
    }

    fn has_value(&self, name: &str, value: &str) -> bool {
        match name {
            "feature" => self.features.iter().any(|feature| feature == value),
            "panic" => value == "abort",
            "target_abi" => value.is_empty(),
            "target_env" => value == if self.target_os == "macos" { "" } else { "gnu" },
            "target_arch" => value == self.target_arch,
            "target_endian" => value == "little",
            "target_family" => value == "unix",
            "target_feature" if self.target_arch == "aarch64" => {
                value == "neon" || (value == "lse" && self.target_os == "macos")
            }
            "target_feature" => matches!(value, "fxsr" | "sse" | "sse2"),
            "target_has_atomic" => matches!(value, "8" | "16" | "32" | "64" | "ptr"),
            "target_os" => value == self.target_os,
            "target_pointer_width" => value == "64",
            "target_vendor" => value == self.target_vendor,
            _ if is_fixed(name) => false,
            _ => self
                .valued
                .iter()
                .any(|(given, given_value)| given == name && given_value == value),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Cfg;
    use crate::cargo::tokens::Tokens;

    fn holds(cfg: &Cfg, condition: &str) -> bool {
        let tokens = Tokens::lex(condition).unwrap();
        cfg.holds(&tokens, 0, tokens.len()).unwrap()
    }

    #[test]
    fn evaluates_as_the_fork_does() {
        let cfg = Cfg {
            features: vec!["std".into()],
            options: vec!["fast".into()],
            valued: vec![("level".into(), "3".into())],
            debug_assertions: true,
            ..Cfg::default()
        };
        assert!(holds(
            &cfg,
            r#"all(feature = "std", fast, level = "3", unix, target_os = "linux", target_arch = "x86_64")"#
        ));
        assert!(!holds(
            &cfg,
            r#"any(feature = "alloc", windows, test, target_os = "macos", target_arch = "aarch64")"#
        ));
        assert!(holds(&cfg, r#"not(any(slow, level = "2"),)"#));
        assert!(holds(&cfg, "debug_assertions"));
        assert!(holds(
            &cfg,
            r#"all(target_env = "gnu", target_feature = "sse2", not(target_feature = "neon"))"#
        ));

        let arm_linux = Cfg {
            target_arch: "aarch64".into(),
            ..Cfg::default()
        };
        assert!(holds(
            &arm_linux,
            r#"all(target_env = "gnu", target_feature = "neon", not(target_feature = "lse"))"#
        ));
        assert!(!holds(&arm_linux, r#"target_feature = "sse2""#));
        let arm_macos = Cfg {
            target_arch: "aarch64".into(),
            target_os: "macos".into(),
            target_vendor: "apple".into(),
            ..Cfg::default()
        };
        assert!(holds(
            &arm_macos,
            r#"all(target_arch = "aarch64", target_os = "macos", target_vendor = "apple")"#
        ));
        assert!(holds(
            &arm_macos,
            r#"all(target_env = "", target_feature = "neon", target_feature = "lse")"#
        ));
        assert!(!holds(
            &arm_macos,
            r#"any(target_arch = "x86_64", target_os = "linux")"#
        ));
        assert!(!holds(
            &cfg,
            r#"any(target_arch = "mips64", target_arch = "mips64r6"), any(target_env = "gnu", target_env = "uclibc")"#
        ));
        assert!(holds(
            &cfg,
            r#"target_os = "linux", target_arch = "x86_64""#
        ));
    }
}
