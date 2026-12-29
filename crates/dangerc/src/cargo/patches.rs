//! Source patches for published crates that use Rust the Rattle front end does not read yet.
//!
//! Each patch names the packages it is written for and runs on nothing else, so a program's own
//! code is never edited by text. `PATCHED` lists the versions each package's patches were
//! checked against. A build says so when it meets another version.

use std::collections::BTreeMap;

use super::metadata::Package;

/// Every patched package, with the versions whose source its patches match.
const PATCHED: &[(&str, &[&str])] = &[];

/// How a package's source is patched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coverage {
    /// The patches match this version's source.
    Checked,
    /// A published version the patches were not checked against.
    Unchecked,
}

/// Whether `package` is patched. A published package is recognized by name. A package on disk
/// must also have a version that was checked, which a local copy of a published crate has.
pub fn coverage(package: &Package, published: bool) -> Option<Coverage> {
    let idx = PATCHED.binary_search_by_key(&package.name.as_str(), |(name, _)| *name).ok()?;
    let (_, versions) = PATCHED[idx];
    if versions.contains(&package.version.as_str()) {
        Some(Coverage::Checked)
    } else {
        published.then_some(Coverage::Unchecked)
    }
}

/// What a build tells its user about the patched packages, each named with its version.
pub fn notice(patched: &BTreeMap<String, Coverage>) -> Option<String> {
    let names = |wanted| patched.iter().filter(|(_, coverage)| **coverage == wanted).map(|(name, _)| name.as_str()).collect::<Vec<_>>();
    let mut lines = Vec::new();
    let checked = names(Coverage::Checked);
    if !checked.is_empty() {
        lines.push(format!("danger: building with source patches for the Rattle front end: {}", checked.join(", ")));
    }
    let unchecked = names(Coverage::Unchecked);
    if !unchecked.is_empty() {
        lines.push(format!(
            "danger: source patches exist for these packages but were not checked against these versions: {}. If one fails to build, try a version from crates/dangerc/src/cargo/patches.rs or `--backend rustc`.",
            unchecked.join(", ")
        ));
    }
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// `text`, one file of `package`, with that package's patches applied.
#[cfg(test)]
pub fn apply(package: &str, text: &str) -> String {
    apply_owned(package, text.to_string())
}

/// `text`, one file of `package`, with that package's patches applied in place where possible.
pub fn apply_owned(package: &str, text: String) -> String {
    if PATCHED.binary_search_by_key(&package, |(name, _)| *name).is_err() {
        return text;
    }
    let text = patch_table(package, text);
    patch_blocks(package, text)
}

fn patch_blocks(_package: &str, out: String) -> String {
    out
}

struct CrateRewrite {
    /// The package these replacements are written for.
    package: &'static str,
    /// Only run `replacements` when `text` contains at least one of these markers.
    markers: &'static [&'static str],
    /// Exact `(from, to)` substitutions applied in order.
    replacements: &'static [(&'static str, &'static str)],
}

const CRATE_REWRITES: &[CrateRewrite] = &[];

/// Applies the table's replacements for `package`.
fn patch_table(package: &str, mut text: String) -> String {
    for group in CRATE_REWRITES.iter().filter(|group| group.package == package) {
        if group.markers.iter().any(|marker| text.contains(marker)) {
            for (from, to) in group.replacements {
                if text.contains(from) {
                    text = text.replace(from, to);
                }
            }
        }
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    fn package(name: &str, version: &str) -> Package {
        Package { name: name.to_string(), version: version.to_string(), ..Package::default() }
    }

    #[test]
    fn a_patch_runs_only_on_the_package_it_names() {
        let text = "pub struct f16(u16);";
        assert_eq!(apply("half", text), text);
        assert_eq!(apply("serde", text), text);
    }

    #[test]
    fn the_notice_separates_unchecked_versions() {
        let patched = BTreeMap::from([("nom 7.1.3".to_string(), Coverage::Checked), ("ring 9.0.0".to_string(), Coverage::Unchecked)]);
        let notice = notice(&patched).unwrap();
        let lines: Vec<&str> = notice.lines().collect();
        assert!(lines[0].ends_with("front end: nom 7.1.3"));
        assert!(lines[1].contains("ring 9.0.0") && !lines[1].contains("nom"));
        assert_eq!(super::notice(&BTreeMap::new()), None);
    }

    #[test]
    fn coverage_needs_a_checked_version_or_a_published_source() {
        if let Some(&(name, versions)) = PATCHED.first() {
            assert_eq!(coverage(&package(name, versions[0]), false), Some(Coverage::Checked));
            assert_eq!(coverage(&package(name, "999.0.0"), true), Some(Coverage::Unchecked));
            assert_eq!(coverage(&package(name, "999.0.0"), false), None);
        }
        assert_eq!(coverage(&package("my-program", "0.1.0"), true), None);
    }

    #[test]
    fn patched_table_is_sorted() {
        for pair in PATCHED.windows(2) {
            assert!(pair[0].0 < pair[1].0, "PATCHED out of order: {} >= {}", pair[0].0, pair[1].0);
        }
    }

}
