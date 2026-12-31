//! Snapshot once, then compile and check only that snapshot. Replay rebuilds
//! from the captured MIR with the current checker, compares every file and
//! rechecks the actual bytes installed at the output path. A receipt is not
//! executable, and is never used to choose an external command.
use super::abi::Abi;
use super::cache::{BuildFlags, CacheMode};
use super::contract::identifier;
use crate::target::Target;
use crate::{decode, encode, sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::Command;

fn checked_payload(file: &[u8]) -> Result<bool, String> {
    // Validate the outer lengths before calling the encoder's checksum
    // helper, which assumes a previously decoded input.
    let h = file
        .iter()
        .position(|c| *c == b'\n')
        .ok_or("absent MIR header")?
        + 1;
    let version = file[h..].first_chunk::<8>().ok_or("truncated MIR header")?;
    if u64::from_le_bytes(*version) > file.len().saturating_sub(h + 28) as u64
        || file.len() < h + 28
    {
        return Err("invalid MIR envelope".into());
    }
    encode::checksum_matches(file)
}

fn read(path: &Path) -> Result<Vec<u8>, String> {
    let metadata = fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if !metadata.is_file() {
        return Err(format!("expected a regular file at {}", path.display()));
    }
    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

pub(super) fn put(path: &Path, data: impl AsRef<[u8]>) -> Result<(), String> {
    fs::write(path, data).map_err(|e| format!("{}: {e}", path.display()))
}

fn directory(parent: &Path) -> Result<PathBuf, String> {
    for i in 0..128 {
        let path = parent.join(format!(".danger-tv-{}-{i}", std::process::id()));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        match builder.create(&path) {
            Ok(()) => return Ok(path),
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!(
                    "cannot stage output under {}: {e}",
                    parent.display()
                ));
            }
        }
    }
    Err("could not reserve a temporary TV directory".into())
}

fn entries(path: &Path) -> Result<BTreeSet<PathBuf>, String> {
    let m = fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if !m.is_dir() {
        return Err(format!("expected a directory at {}", path.display()));
    }
    fs::read_dir(path)
        .map_err(|e| e.to_string())?
        .map(|r| {
            r.map(|e| PathBuf::from(e.file_name()))
                .map_err(|e| e.to_string())
        })
        .collect()
}

fn compare(a: &Path, b: &Path) -> Result<(), String> {
    let names = entries(a)?;
    if names != entries(b)? {
        return Err(format!("unexpected or missing evidence in {}", b.display()));
    }
    for name in names {
        let left = a.join(&name);
        let right = b.join(&name);
        if left.is_dir() {
            compare(&left, &right)?;
        } else if read(&left)? != read(&right)? {
            return Err(format!("TV replay mismatch: {}", right.display()));
        }
    }
    Ok(())
}

// The driver can compile for a different architecture from the host.
// Optimizer output must retain both settings, including the Darwin target
// version. Otherwise llc could silently fall back to host defaults.
fn require_target(text: &str, triple: &str, layout: &str) -> Result<(), String> {
    for (key, value) in [("datalayout", layout), ("triple", triple)] {
        let clause = format!("target {key} = \"{value}\"");
        if text.lines().filter(|line| line.trim() == clause).count() != 1 {
            return Err(format!("expected one matching LLVM target {key} directive"));
        }
    }
    Ok(())
}

#[test]
fn removing_or_changing_target_directives_is_refused() {
    let triple = "arm64-apple-macosx14.0.0";
    let layout = "test-layout";
    let datalayout = format!("target datalayout = \"{layout}\"\n");
    let architecture = format!("target triple = \"{triple}\"\n");
    let text = format!("{datalayout}{architecture}");
    require_target(&text, triple, layout).unwrap();
    for bad in [
        String::new(),
        datalayout,
        architecture,
        text.repeat(2),
        text.replace("14.", "15."),
        text.replace(layout, "changed-layout"),
        text.replace("target", "; target"),
    ] {
        assert!(require_target(&bad, triple, layout).is_err());
    }
}

// Keep this list in the validator, separate from the evidence directory
// handed to external tools. It binds the exact buffers used to construct
// the obligations. Even a successful checker must leave every input,
// proof and compiled artifact intact.
#[derive(Clone, Default)]
pub(super) struct Inventory(BTreeMap<PathBuf, String>);

impl Inventory {
    pub fn bind(&mut self, path: PathBuf, bytes: &[u8]) -> Result<String, String> {
        let digest = sha256::hex_digest(bytes);
        if self.0.insert(path, digest.clone()).is_some() {
            return Err("duplicate evidence path".into());
        }
        Ok(digest)
    }

    pub fn write(&mut self, path: PathBuf, bytes: impl AsRef<[u8]>) -> Result<String, String> {
        put(&path, &bytes)?;
        self.bind(path, bytes.as_ref())
    }

    fn verify(self, root: &Path, source: &Path) -> Result<Vec<u8>, String> {
        let mut paths = entries(root)?;
        for dir in ["inputs", "src", "queries"] {
            if !paths.remove(Path::new(dir)) {
                return Err(format!("missing evidence directory {dir}"));
            }
            for file in entries(&root.join(dir))? {
                paths.insert(Path::new(dir).join(file));
            }
        }
        let mut primary = None;
        let mut expected = self.0;
        for name in paths {
            let path = root.join(name);
            let digest = expected
                .remove(&path)
                .ok_or_else(|| format!("unexpected staged evidence {}", path.display()))?;
            let bytes = read(&path)?;
            if sha256::hex_digest(&bytes) != digest {
                return Err(format!(
                    "TV evidence changed during validation: {}",
                    path.display()
                ));
            }
            if path == source {
                primary = Some(bytes);
            }
        }
        if let Some(path) = expected.keys().next() {
            return Err(format!("missing staged evidence {}", path.display()));
        }
        primary.ok_or_else(|| "missing primary TV output".into())
    }
}

/// Snapshot the bytes once. The proof path must not read a program and
/// subsequently compile another one that happens to have the same filename.
/// The external digest comes from the verdict producer, not from the file.
pub(crate) struct Verdict {
    pub krate: String,
    pub bytes: Vec<u8>,
    whole: decode::WholeProgram,
}

impl Verdict {
    pub fn open(path: &str, digest: &str) -> Result<Self, String> {
        let bytes = read(Path::new(path))?;
        if sha256::hex_digest(&bytes) != digest {
            return Err(format!("{path}: verified MIR SHA-256 mismatch"));
        }
        let whole = decode::whole_program(&bytes).map_err(|e| format!("{path}: {e}"))?;
        let mut ids = BTreeSet::new();
        let mut declarations = BTreeSet::new();
        let mut name = None;
        for unit in &whole.crates {
            for (id, path, _) in &unit.functions {
                if !ids.insert(*id) {
                    return Err(format!("duplicate verified MIR function {path}"));
                }
                if *id == whole.main {
                    name = path.strip_suffix("::main").filter(|s| identifier(s));
                }
            }
            for (id, path, _) in &unit.declarations {
                if !declarations.insert(*id) {
                    return Err(format!("duplicate verified MIR declaration {path}"));
                }
            }
        }
        let krate = name.ok_or("missing verified entry point")?.to_string();
        if whole.main != crate::program::item_id(&[&krate, "main"]) {
            return Err("verified entry point ID does not match its path".into());
        }
        Ok(Self {
            krate,
            bytes,
            whole,
        })
    }

    pub fn program(
        self,
        references: &[String],
    ) -> Result<(crate::program::Program, crate::mir::ItemId), String> {
        Ok((
            crate::program::Program::from_verdict(self.whole.crates, self.whole.steps, references)?,
            self.whole.main,
        ))
    }
}

pub(crate) struct Config<'a> {
    pub selected: &'a [String],
    pub verdict: Option<&'a [u8]>,
    pub krate: &'a str,
    pub target: Target,
    pub triple: &'a str,
    pub layout: &'a str,
    pub cache: CacheMode,
    pub build_flags: BuildFlags,
}

pub(crate) struct Bundle {
    temp: PathBuf,
    pub(super) root: PathBuf,
    pub(super) output: PathBuf,
    pub(super) inputs: String,
    pub(super) inventory: Inventory,
    pub(super) abi: Abi,
    triple: String,
    layout: String,
    replay: bool,
    pub(super) cache: CacheMode,
    pub(super) build_flags: Option<BuildFlags>,
}

impl Drop for Bundle {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.temp);
    }
}

// A model for a relation need not be unique. Replay uses the recorded
// words only as a candidate for the closed domain proof. It still rebuilds
// every formula from the input, checks SAT and proves the sample in AnTT.
fn parse_sample(receipt: &str, sig: &super::sym::Sig) -> Result<Vec<u128>, String> {
    let malformed = || format!("TV replay mismatch: invalid domain sample for {}", sig.name);
    let mut rows = receipt.lines().filter_map(|line| {
        let mut words = line.split_ascii_whitespace();
        (words.next() == Some("sample")).then_some(words)
    });
    let mut row = rows.next().ok_or_else(malformed)?;
    let mut values = Vec::with_capacity(sig.params.len());
    for param in &sig.params {
        let token = row.next().ok_or_else(malformed)?;
        let value = token.parse::<u128>().map_err(|_| malformed())?;
        if !(1..=64).contains(&param.bits())
            || value >= 1_u128 << param.bits()
            || value.to_string() != token
        {
            return Err(malformed());
        }
        values.push(value);
    }
    if row.next().is_some() || rows.next().is_some() {
        return Err(malformed());
    }
    Ok(values)
}

impl Bundle {
    pub(super) fn fresh_antt_dir(&self) -> PathBuf {
        self.temp.join("antt-fresh")
    }

    pub(super) fn cache_dir(&self) -> Option<PathBuf> {
        self.cache.resolve(&self.output)
    }

    pub(super) fn replay_sample(
        &self,
        spec: &super::contract::Spec,
    ) -> Result<Option<Vec<u128>>, String> {
        if !self.replay || spec.comparisons.is_empty() {
            return Ok(None);
        }
        let dir = self.output.with_added_extension("tv");
        let data = read(&dir.join(format!("{}.tvcert", spec.sig.name)))
            .map_err(|e| format!("TV replay mismatch: {e}"))?;
        let receipt =
            std::str::from_utf8(&data).map_err(|_| "TV replay mismatch: invalid receipt")?;
        parse_sample(receipt, &spec.sig).map(Some)
    }

    pub(crate) fn start(
        config: Config<'_>,
        output: &str,
        replay: bool,
        inputs: &mut [String],
        facts: &mut [String],
    ) -> Result<Self, String> {
        let Config {
            selected,
            verdict,
            krate,
            target,
            triple,
            layout,
            cache,
            build_flags,
        } = config;
        let abi = Abi::new(target, triple, layout)?;
        if !identifier(krate)
            || (verdict.is_none() && inputs.is_empty())
            || inputs.len() > 4096
            || facts.len() > 4096
            || selected.len() > 4096
        {
            return Err("invalid TV crate or input count".into());
        }
        let mut bundle = Self::stage(PathBuf::from(output), replay, abi, triple, layout)?;
        bundle.cache = cache;
        bundle.build_flags = Some(build_flags);
        let dir = bundle.root.join("inputs");
        let version = match (verdict.is_some(), selected.is_empty()) {
            (false, true) => "tv1",
            (true, true) => "tv-verdict1",
            (false, false) => "tv-select1",
            (true, false) => "tv-verdict-select1",
        };
        let mut manifest = format!(
            "{version}\n{krate}\n{}\n{triple}\n{layout}\n{}\n{}\n",
            if target == Target::Aarch64 {
                "aarch64"
            } else {
                "x86_64"
            },
            inputs.len(),
            facts.len()
        );
        if !selected.is_empty() {
            manifest.push_str(&format!("{}\n{}\n", selected.len(), selected.join("\n")));
        }
        if let Some(bytes) = verdict {
            let hash = bundle.inventory.write(dir.join("program.mir"), bytes)?;
            manifest.push_str(&format!("{hash} program.mir\n"));
        }
        let mut copy = |name: &str, from: &str| -> Result<String, String> {
            let bytes = if replay {
                read(Path::new(from))?
            } else {
                fs::read(from).map_err(|e| format!("{from}: {e}"))?
            };
            if (name.ends_with(".rtm") || name.ends_with(".references"))
                && !checked_payload(&bytes)?
            {
                return Err(format!("bad MIR checksum: {from}"));
            }
            let path = dir.join(name);
            let digest = bundle.inventory.write(path.clone(), bytes)?;
            manifest.push_str(&format!("{digest} {name}\n"));
            path.into_os_string()
                .into_string()
                .map_err(|_| "expected UTF-8 TV paths".into())
        };
        for (i, src) in inputs.iter_mut().enumerate() {
            // A whole-program verdict may be accompanied by reference
            // headers only. Never add another unit of MIR to it.
            if verdict.is_some() {
                *src = copy(&format!("{i}.references"), src)?;
                continue;
            }
            let name = format!("{i}.rtm");
            let file = copy(&name, src)?;
            for suffix in [
                "references",
                "inline",
                "features",
                "sections",
                "rs",
                "contracts.rs",
            ] {
                let from = format!("{src}.{suffix}");
                if Path::new(&from).try_exists().map_err(|e| e.to_string())? {
                    copy(&format!("{name}.{suffix}"), &from)?;
                }
            }
            *src = file;
        }
        for (i, src) in facts.iter_mut().enumerate() {
            *src = copy(&format!("{i}.pfacts"), src)?;
        }
        // Check the complete input snapshot before invoking any lifter or
        // compiler on replay. The final comparison checks it again, together
        // with all generated proofs and the installed object.
        if replay {
            let supplied = bundle.output.with_added_extension("tv");
            if read(&supplied.join("inputs.tv"))? != manifest.as_bytes()
                || entries(&supplied.join("inputs"))? != entries(&dir)?
            {
                return Err("TV replay mismatch: input manifest".into());
            }
        }
        // Program::load uses maps. Reject duplicate function bodies rather
        // than silently using whichever definition was listed last.
        let mut ids = BTreeSet::new();
        for file in inputs.iter() {
            let bytes = read(Path::new(file))?;
            for (id, path, _) in decode::entries(&bytes)?.functions {
                if !ids.insert(id) {
                    return Err(format!("duplicate MIR definition {path}"));
                }
            }
        }
        bundle.inputs = bundle
            .inventory
            .write(bundle.root.join("inputs.tv"), &manifest)?;
        Ok(bundle)
    }

    pub(super) fn stage(
        output: PathBuf,
        replay: bool,
        abi: Abi,
        triple: &str,
        layout: &str,
    ) -> Result<Self, String> {
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        if !replay {
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        let temp = directory(parent)?;
        let root = temp.join("evidence");
        let bundle = Self {
            temp,
            root,
            output,
            replay,
            abi,
            triple: triple.into(),
            layout: layout.into(),
            inputs: String::new(),
            inventory: Inventory::default(),
            cache: CacheMode::Disabled,
            build_flags: None,
        };
        let dir = bundle.root.join("inputs");
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        Ok(bundle)
    }

    pub(super) fn emits_ll(&self) -> bool {
        self.output.extension().is_some_and(|s| s == "ll")
    }

    pub(super) fn publish(
        &self,
        mut inventory: Inventory,
        summary: Option<&str>,
    ) -> Result<(), String> {
        let source = self.root.join(if self.emits_ll() {
            "input.ll"
        } else {
            "code.o"
        });
        if let Some(text) = summary {
            inventory.write(self.root.join("summary.json"), text)?;
        }
        self.publish_primary(inventory, &source, summary)
    }

    pub(super) fn publish_primary(
        &self,
        inventory: Inventory,
        source: &Path,
        summary: Option<&str>,
    ) -> Result<(), String> {
        let dir = self.output.with_added_extension("tv");
        let sidecar = self.output.with_added_extension("tvcert.json");
        let primary = inventory.verify(&self.root, source)?;
        if self.replay || self.output.exists() || dir.exists() {
            compare(&self.root, &dir)?;
            if let Some(text) = summary
                && read(&sidecar)? != text.as_bytes()
            {
                return Err("TV replay mismatch: changed LLVM summary".into());
            }
            if read(&self.output)? != primary {
                return Err(format!(
                    "installed output differs from verified compilation: {}",
                    self.output.display()
                ));
            }
            return Ok(());
        }
        let payload = self.temp.join("output");
        put(&payload, primary)?;
        let extra = self.temp.join("summary");
        if let Some(text) = summary {
            put(&extra, text)?;
        }
        // Publish only a complete set. Never overwrite an unrelated output,
        // follow an output symlink, or leave a half-written object.
        fs::rename(&self.root, &dir).map_err(|e| format!("publishing {}: {e}", dir.display()))?;
        if summary.is_some()
            && let Err(e) = fs::hard_link(&extra, &sidecar)
        {
            let _ = fs::rename(&dir, &self.root);
            return Err(format!("publishing {}: {e}", sidecar.display()));
        }
        if let Err(e) = fs::hard_link(&payload, &self.output) {
            if summary.is_some() {
                let _ = fs::remove_file(&sidecar);
            }
            let _ = fs::rename(&dir, &self.root);
            return Err(format!("publishing {}: {e}", self.output.display()));
        }
        Ok(())
    }

    pub(super) fn llvm(&self, tool: &str, args: &[&str]) -> Result<Vec<u8>, String> {
        // A relative LLVM_BIN refers to the invocation directory. The
        // tool itself runs in staging to give its inputs stable names.
        let installed = match std::env::var_os("LLVM_BIN").filter(|p| !p.is_empty()) {
            Some(dir) => std::path::absolute(PathBuf::from(dir).join(tool))
                .map_err(|e| format!("resolving LLVM_BIN: {e}"))?,
            None => tool.into(),
        };
        let out = Command::new(&installed)
            .args(args)
            .current_dir(&self.root)
            .output()
            .map_err(|e| {
                format!(
                    "cannot execute {}: {e} (set LLVM_BIN to the LLVM bin directory)",
                    installed.display()
                )
            })?;
        if !out.status.success() || !out.stderr.is_empty() {
            return Err(format!(
                "{tool} {}: {}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        Ok(out.stdout)
    }

    pub(super) fn compile(&self, raw: &str) -> Result<(String, Vec<u8>, String), String> {
        require_target(raw, &self.triple, &self.layout)?;
        put(&self.root.join("input.ll"), raw)?;
        self.llvm("opt", &["-O3", "-S", "input.ll", "-o", "optimized.ll"])?;
        let optimized = read(&self.root.join("optimized.ll"))?;
        require_target(
            std::str::from_utf8(&optimized).map_err(|_| "invalid LLVM text")?,
            &self.triple,
            &self.layout,
        )?;
        self.llvm(
            "llc",
            &["-O3", "-filetype=obj", "optimized.ll", "-o", "code.o"],
        )?;
        let object = read(&self.root.join("code.o"))?;
        let assembly = self.llvm(
            "llvm-objdump",
            &[
                "-dr",
                "--show-all-symbols",
                "--no-print-imm-hex",
                "--x86-asm-syntax=intel",
                "--disassemble-zeroes",
                "code.o",
            ],
        )?;
        if read(&self.root.join("code.o"))? != object
            || read(&self.root.join("input.ll"))? != raw.as_bytes()
            || read(&self.root.join("optimized.ll"))? != optimized
        {
            return Err("translation changed during code generation".into());
        }
        put(&self.root.join("code.asm"), &assembly)?;
        Ok((
            String::from_utf8(optimized).map_err(|_| "invalid LLVM text")?,
            object,
            String::from_utf8(assembly).map_err(|_| "invalid disassembly")?,
        ))
    }
}

fn parse_replay_args(arguments: &[String]) -> Result<(String, CacheMode), String> {
    let mut file = None;
    let mut cache = None;
    let mut words = arguments.iter();
    while let Some(arg) = words.next() {
        match arg.as_str() {
            "--cache-dir" => {
                let dir = words
                    .next()
                    .filter(|v| !v.is_empty() && !v.starts_with('-'))
                    .ok_or("--cache-dir requires a directory path")?;
                if cache.replace(CacheMode::Dir(PathBuf::from(dir))).is_some() {
                    return Err("pass at most one of --cache-dir or --no-cache".into());
                }
            }
            "--no-cache" => {
                if cache.replace(CacheMode::Disabled).is_some() {
                    return Err("pass at most one of --cache-dir or --no-cache".into());
                }
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown replay-codegen option {other}"));
            }
            other => {
                if file.replace(other.to_owned()).is_some() {
                    return Err("replay-codegen accepts a single FILE".into());
                }
            }
        }
    }
    let path = file.ok_or("usage: mir-llvm replay-codegen [--cache-dir DIR | --no-cache] FILE")?;
    Ok((path, cache.unwrap_or(CacheMode::Default)))
}

pub(crate) fn replay(arguments: &[String]) -> Result<(), String> {
    let (path, cache) = parse_replay_args(arguments)?;
    let path = path.as_str();
    let root = Path::new(path).with_added_extension("tv");
    // Do not follow symlinks from a bundle into other directories.
    let artifacts = entries(&root)?;
    entries(&root.join("inputs"))?;
    let contents =
        String::from_utf8(read(&root.join("inputs.tv"))?).map_err(|_| "invalid TV manifest")?;
    let mut lines = contents.lines();
    let mut next = || lines.next().ok_or("truncated TV manifest");
    let (verified, selected) = match next()? {
        "tv1" => (false, false),
        "tv-verdict1" => (true, false),
        "tv-select1" => (false, true),
        "tv-verdict-select1" => (true, true),
        _ => return Err("unknown TV manifest".into()),
    };
    let (name, arch, triple, layout) = (next()?, next()?, next()?, next()?);
    let count = |n: &str| {
        n.parse::<usize>()
            .ok()
            .filter(|n| *n <= 4096)
            .ok_or("invalid TV input count")
    };
    let (mir, facts) = (count(next()?)?, count(next()?)?);
    let mut args = vec!["--verify-codegen".to_string()];
    if selected {
        // Reject a substituted filter *before* reading any witness for it.
        // The final byte comparison also binds the selected names, their
        // order, and the contract text to the checked code.
        let mut expected = BTreeSet::new();
        for _ in 0..count(next()?)? {
            let symbol = next()?;
            let short = symbol.strip_prefix(&format!("{name}::")).unwrap_or(symbol);
            if !identifier(short) || !expected.insert(PathBuf::from(format!("{short}.tvcert"))) {
                return Err("TV replay mismatch: invalid selected export".into());
            }
            args.extend(["--verify-codegen-fn".into(), symbol.to_owned()]);
        }
        let present = artifacts
            .into_iter()
            .filter(|p| p.extension().is_some_and(|s| s == "tvcert"))
            .collect();
        if expected.is_empty() || expected != present {
            return Err("TV replay mismatch: selected functions and receipts disagree".into());
        }
    }
    for (flag, value) in [
        ("--target", arch),
        ("--target-triple", triple),
        ("--target-datalayout", layout),
        ("--output", path),
    ] {
        args.push(flag.into());
        args.push(value.into());
    }
    let input = |file: String| {
        root.join("inputs")
            .join(file)
            .into_os_string()
            .into_string()
            .map_err(|_| "invalid TV path")
    };
    for i in 0..facts {
        args.push("--proof-facts".into());
        args.push(input(format!("{i}.pfacts"))?);
    }
    if verified {
        let digest = next()?
            .strip_suffix(" program.mir")
            .ok_or("missing verified MIR hash")?;
        args.extend([
            "--verified".into(),
            input("program.mir".into())?,
            "--sha256".into(),
            digest.to_owned(),
        ]);
        for i in 0..mir {
            args.extend(["--references".into(), input(format!("{i}.references"))?]);
        }
    } else {
        args.extend(["--crate".into(), name.to_owned()]);
        for i in 0..mir {
            args.push(input(format!("{i}.rtm"))?);
        }
    }
    match cache {
        CacheMode::Default => {}
        CacheMode::Disabled => args.push("--no-cache".into()),
        CacheMode::Dir(dir) => {
            args.push("--cache-dir".into());
            args.push(
                dir.into_os_string()
                    .into_string()
                    .map_err(|_| "invalid TV cache directory path")?,
            );
        }
    }
    crate::emit_command(&args, true)
}

#[test]
fn replay_samples_require_exact_order_arity_and_width() {
    use super::sym::{Param, Sig};
    let sig = Sig {
        name: "f".into(),
        params: vec![
            Param::Int {
                bits: 1,
                signed: false,
            },
            Param::Int {
                bits: 8,
                signed: true,
            },
        ],
        ret: 32,
        signed: false,
    };
    assert_eq!(
        parse_sample("tvcert 1\nsample 1 255\n", &sig).unwrap(),
        [1, 255]
    );
    for row in [
        "",
        "sample 1",
        "sample 1 0 1",
        "sample 255 1",
        "sample 1 256",
        "sample 0 -1",
        "sample 0 +1",
        "sample 1 01",
        "sample 0 0\nsample 0 0",
    ] {
        assert!(parse_sample(row, &sig).is_err(), "{row}");
    }
}

#[test]
fn replay_cli_accepts_cache_dir_and_no_cache_and_rejects_conflicts() {
    let parse = |s: &str| {
        let args: Vec<String> = s.split_whitespace().map(String::from).collect();
        parse_replay_args(&args)
    };
    assert_eq!(parse("a.o").unwrap(), ("a.o".into(), CacheMode::Default));
    assert_eq!(
        parse("--no-cache a.o").unwrap(),
        ("a.o".into(), CacheMode::Disabled)
    );
    assert_eq!(
        parse("a.o --no-cache").unwrap(),
        ("a.o".into(), CacheMode::Disabled)
    );
    assert_eq!(
        parse("--cache-dir /tmp/c a.o").unwrap(),
        ("a.o".into(), CacheMode::Dir(PathBuf::from("/tmp/c")))
    );
    assert_eq!(
        parse("a.o --cache-dir /tmp/c").unwrap(),
        ("a.o".into(), CacheMode::Dir(PathBuf::from("/tmp/c")))
    );
    for bad in [
        "",
        "--no-cache",
        "--cache-dir",
        "--cache-dir --no-cache a.o",
        "--cache-dir /tmp/c --no-cache a.o",
        "--cache-dir /tmp/a --cache-dir /tmp/b a.o",
        "--no-cache --no-cache a.o",
        "--unknown a.o",
        "a.o b.o",
    ] {
        assert!(parse(bad).is_err(), "{bad}");
    }
}
