// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::path::{Path, PathBuf};

fn mix(digest: &mut u64, text: String) {
    for byte in text.bytes() {
        *digest = digest.wrapping_mul(0x100_0000_01b3) ^ byte as u64;
    }
}

fn main() {
    // Every path of up to six of these bytes.
    let mut paths = vec![String::new()];
    let mut start = 0;
    for _ in 0..6 {
        let end = paths.len();
        for index in start..end {
            for added in ['/', '.', 'a'] {
                paths.push(format!("{}{added}", paths[index]));
            }
        }
        start = end;
    }

    let (mut alone, mut edited, mut paired) = (1, 1, 1);
    for text in &paths {
        let path = Path::new(text);
        mix(&mut alone, format!("{:?} {:?} {:?}", path.parent(), path.file_name(), path.file_stem()));
        mix(&mut alone, format!("{:?} {:?}", path.extension(), path.components().collect::<Vec<_>>()));
        let mut ends = path.components();
        while let Some(first) = ends.next() {
            mix(&mut alone, format!("{first:?} {:?}", ends.as_path()));
            let last = ends.next_back();
            mix(&mut alone, format!("{last:?} {:?}", ends.as_path()));
        }
        let mut owned = PathBuf::from(text);
        let popped = owned.pop();
        mix(&mut alone, format!("{popped} {owned:?}"));
        for end in ["", "b", ".", "..", "b.c", ".b"] {
            let (mut set, mut renamed) = (PathBuf::from(text), PathBuf::from(text));
            let has_name = set.set_extension(end);
            renamed.set_file_name(end);
            mix(&mut edited, format!("{has_name} {set:?} {renamed:?}"));
            if path.file_stem().is_some_and(|stem| stem != ".") {
                mix(&mut edited, format!("{:?} {:?}", path.with_extension(end), path.with_added_extension(end)));
            }
            let mut added = PathBuf::from(text);
            let has_name = added.add_extension(end);
            mix(&mut edited, format!("{has_name} {added:?} {:?}", path.with_file_name(end)));
        }
        for other in &paths[..40] {
            mix(&mut paired, format!("{:?} {:?}", path.strip_prefix(other).ok(), path.join(other)));
            mix(&mut paired, format!("{} {}", path.starts_with(other), path.ends_with(other)));
        }
    }
    println!("{} {alone:x} {edited:x} {paired:x}", paths.len());
}
