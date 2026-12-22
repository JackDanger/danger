//! Translate a compiler's temporary Linux paths on this machine. Do not send
//! local checkout paths to a build host or change the binary or batch stream.
use std::collections::HashMap;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::{Component, Path, PathBuf};

#[derive(Clone)]
pub(super) struct Locations {
    // Exact mktemp prefix including the final dot. Match only six random
    // characters and a slash after it, even if a directory has a similar name.
    scratch: String,
    files: Files,
}

#[derive(Clone)]
enum Files {
    Standalone {
        source: PathBuf,
        root: PathBuf,
        remote: String,
    },
    Cargo {
        prepared: Option<PathBuf>,
        origins: HashMap<String, PathBuf>,
    },
}

impl Locations {
    pub(super) fn standalone(
        stem: &str,
        name: &str,
        source: &Path,
        project: Option<&Path>,
    ) -> Self {
        let extension = source.extension().and_then(|s| s.to_str()).unwrap_or("rs");
        Self {
            scratch: format!("/{stem}."),
            files: Files::Standalone {
                source: source.to_owned(),
                root: project
                    .or_else(|| source.parent())
                    .unwrap_or(Path::new("."))
                    .to_owned(),
                remote: format!("{name}.{extension}"),
            },
        }
    }

    pub(super) fn cargo(
        stem: &str,
        prepared: Option<PathBuf>,
        origins: HashMap<String, PathBuf>,
    ) -> Self {
        Self {
            scratch: format!("/{stem}."),
            files: Files::Cargo { prepared, origins },
        }
    }

    fn local(&self, path: &str) -> Option<PathBuf> {
        let relative = if matches!(self.files, Files::Cargo { .. }) && path.starts_with("units/") {
            path
        } else {
            let (_, suffix) = path.rsplit_once(&self.scratch)?;
            let (unique, relative) = suffix.split_once('/')?;
            if unique.len() != 6 || !unique.bytes().all(|b| b.is_ascii_alphanumeric()) {
                return None;
            }
            relative
        };
        // Interpret the host's slash separators only. In particular don't
        // accept a Windows prefix, a parent directory, or an absolute path.
        if relative.contains(['\\', ':'])
            || relative.split('/').any(|part| {
                part.is_empty()
                    || !matches!(
                        Path::new(part).components().next(),
                        Some(Component::Normal(_))
                    )
            })
        {
            return None;
        }
        match &self.files {
            Files::Standalone { source, remote, .. } if remote == relative => Some(source.clone()),
            Files::Standalone { root, .. } => Some(root.join(relative.strip_prefix("crate/")?)),
            Files::Cargo { prepared, origins } => {
                let (unit, file) = relative.strip_prefix("units/")?.split_once('/')?;
                let original = origins.get(unit)?.join(file);
                let Some(prepared) = prepared else {
                    return Some(original);
                };
                let staged = prepared.join(relative);
                // Generated code and expanded macros can have different line
                // numbers. Point to the actual prepared file in that case.
                let meta = staged.symlink_metadata().ok()?;
                if !meta.is_file() {
                    return None;
                }
                if meta.len() <= 4 * 1024 * 1024
                    && original
                        .symlink_metadata()
                        .is_ok_and(|f| f.is_file() && f.len() == meta.len())
                    && std::fs::read(&staged).ok()? == std::fs::read(&original).ok()?
                {
                    Some(original)
                } else {
                    Some(staged)
                }
            }
        }
    }

    fn line(&self, bytes: &[u8]) -> Option<String> {
        let line = std::str::from_utf8(bytes).ok()?;
        let text = line.trim_start();
        let location = text
            .strip_prefix("--> ")
            .or_else(|| text.strip_prefix("::: "))?;
        let (path, position) = location.trim_end().rsplit_once(':')?;
        if position.parse::<u64>().is_err() {
            return None;
        }
        let path = match path.rsplit_once(':') {
            Some((path, row)) if row.parse::<u64>().is_ok() => path,
            _ => path,
        };
        let local = self.local(path)?;
        let cwd = std::env::current_dir().ok();
        let display = cwd
            .as_deref()
            .and_then(|dir| local.strip_prefix(dir).ok())
            .unwrap_or(&local);
        let name = display.to_str()?;
        if name.chars().any(char::is_control) {
            return None;
        }
        Some(format!(
            "{}{}{}",
            &line[..line.len() - location.len()],
            name,
            &location[path.len()..]
        ))
    }

    pub(super) fn rewrite(&self, stderr: &mut Vec<u8>) {
        if !stderr.windows(4).any(|b| b == b"--> " || b == b"::: ") {
            return;
        }
        let mut result = Vec::with_capacity(stderr.len());
        for line in stderr.split_inclusive(|&b| b == b'\n') {
            if let Some(message) = self.line(line) {
                result.extend_from_slice(message.as_bytes());
            } else {
                result.extend_from_slice(line);
            }
        }
        *stderr = result;
    }

    /// Keep writes that are not diagnostic locations streaming, including
    /// non-UTF-8 output and progress messages without a trailing newline.
    pub(super) fn stream(&self, input: impl Read, mut output: impl Write) -> io::Result<()> {
        let mut reader = BufReader::new(input);
        let mut pending = Vec::new();
        let mut middle = false;
        loop {
            let block = reader.fill_buf()?;
            if block.is_empty() {
                break;
            }
            for fragment in block.split_inclusive(|&c| c == b'\n') {
                let end = fragment.ends_with(b"\n");
                if !middle
                    && (!pending.is_empty()
                        || matches!(fragment.first(), Some(b' ' | b'\t' | b'-' | b':')))
                {
                    pending.extend_from_slice(fragment);
                    if !end && pending.len() < 8192 {
                        continue;
                    }
                    if let Some(text) = self.line(&pending) {
                        output.write_all(text.as_bytes())?;
                    } else {
                        output.write_all(&pending)?;
                    }
                    pending.clear();
                } else {
                    output.write_all(fragment)?;
                }
                middle = !end;
            }
            let size = block.len();
            reader.consume(size);
        }
        if let Some(text) = self.line(&pending) {
            output.write_all(text.as_bytes())
        } else {
            output.write_all(&pending)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_rewrite_locations_for_the_selected_compilation() {
        let project = Path::new("some crate");
        let paths = Locations::standalone(
            "test-rattle-x86_64",
            "test",
            &project.join("src/lib.rt"),
            Some(project),
        );
        let host = "/home/runner/cache/test-rattle-x86_64.z97Rfc";
        let real = format!(" --> {host}/crate/src/help.rt:37:8\n");
        let other = format!(
            "source {host}/crate/src/help.rt:1:1\n --> /x/test-rattle-x86_64.xxx/test.rt:2:3\n ::: {host}/crate/../../secret:3:4\n --> {host}/test.rt:stub\n --> {host}/other.rt:3:1\n"
        );
        let mut input = [
            other.as_bytes(),
            real.as_bytes(),
            b"no trailing newline\xff",
        ]
        .concat();
        let expected = format!(" --> {}:37:8\n", project.join("src/help.rt").display());
        let expected = [
            other.as_bytes(),
            expected.as_bytes(),
            b"no trailing newline\xff",
        ]
        .concat();
        let mut out = Vec::new();
        paths.stream(input.as_slice(), &mut out).unwrap();
        assert_eq!(out, expected);
        paths.rewrite(&mut input);
        assert_eq!(input, expected);
    }

    #[test]
    fn preserve_non_diagnostic_bytes_even_when_writes_are_split() {
        struct Piece<'a>(&'a [u8]);
        impl Read for Piece<'_> {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                let n = buf.len().min(3);
                self.0.read(&mut buf[..n])
            }
        }
        let paths = Locations::standalone("explore-file", "file", Path::new("file name.rt"), None);
        let mut input = vec![b'x'; 20_000];
        input.extend_from_slice(b"\r\n\xff\x01\n --> /scratch/explore-file.123abc/file.rt:4:1\r\n ::: /scratch/explore-file.zzz123/file.rt:9");
        let mut actual = Vec::new();
        paths.stream(Piece(&input), &mut actual).unwrap();
        paths.rewrite(&mut input);
        assert!(actual.ends_with(b"\r\n\xff\x01\n --> file name.rt:4:1\r\n ::: file name.rt:9"));
        assert_eq!(actual, input);
    }

    #[test]
    fn only_map_unchanged_cargo_files_back_to_the_original() {
        let tmp = std::env::temp_dir().join(format!("danger-locations-{}", std::process::id()));
        let dir = tmp.join("project");
        let copy = tmp.join("prepared");
        std::fs::create_dir_all(copy.join("units/dep/src")).unwrap();
        std::fs::create_dir_all(dir.join("src")).unwrap();
        let original = dir.join("src/lib.rs");
        let staged = copy.join("units/dep/src/lib.rs");
        std::fs::write(&original, "original").unwrap();
        std::fs::write(&staged, "original").unwrap();
        let paths = Locations::cargo(
            "cargo-demo",
            Some(copy),
            HashMap::from([("dep".to_owned(), dir)]),
        );
        let remote = "/tmp/cargo-demo.X12345/units/dep/src/lib.rs";
        assert_eq!(paths.local("units/dep/src/lib.rs"), Some(original.clone()));
        assert!(paths.local("units/dep/../src/lib.rs").is_none());
        assert_eq!(paths.local(remote), Some(original));
        std::fs::write(&staged, "expanded").unwrap();
        assert_eq!(paths.local("units/dep/src/lib.rs"), Some(staged.clone()));
        assert_eq!(paths.local(remote), Some(staged));
        assert!(paths
            .local("/tmp/cargo-demo.X12345/units/other/src/lib.rs")
            .is_none());
        std::fs::remove_dir_all(tmp).unwrap();
    }
}
