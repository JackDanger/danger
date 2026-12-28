//! Manage prebuilt `danger-rattle` + `mir-llvm` toolchains under `~/.danger/toolchain/<target>/`.
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};

pub(crate) fn executable(file: &Path) -> bool {
    let Ok(meta) = file.metadata() else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    true
}

const GITHUB_RELEASES_BASE: &str = "https://github.com/JackDanger/danger/releases/download";
const GITHUB_RELEASES_LATEST: &str = "https://github.com/JackDanger/danger/releases/latest";
const MANIFEST_FORMAT: &str = "danger-rattle-toolchain-v1";
const DEFAULT_VERSION: &str = match option_env!("DANGER_RELEASE_VERSION") {
    Some(v) => v,
    None => "latest",
};

static TEMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

pub(crate) const HELP: &str = "Manage prebuilt Rattle + mir-llvm toolchains.

Usage: danger toolchain <SUBCOMMAND> [OPTIONS]

Subcommands
  status     Show the active Rattle/LLVM toolchain and installation status
  path       Print the installed toolchain directory (exits nonzero if none)
  install    Install a prebuilt danger-rattle toolchain archive

Install options
  --version VER    Download release vVER from GitHub Releases (default: current version)
  --url URL        Download an archive from an explicit URL
  --archive FILE   Install offline from a local .tar.gz archive
  --sha256 HEX     Verify the archive SHA-256 against an explicit hex digest
  --target TRIPLE  Override the host target triple
  --prefix DIR     Install into DIR instead of ~/.danger/toolchain/<target>
  --force          Replace an existing installation

Examples
  danger toolchain status
  danger toolchain path
  danger toolchain install --version 0.1.0
  danger toolchain install --archive danger-rattle-0.1.0-x86_64-unknown-linux-gnu.tar.gz";

pub(crate) fn host_target() -> &'static str {
    match (std::env::consts::ARCH, std::env::consts::OS) {
        ("x86_64", "linux") => "x86_64-unknown-linux-gnu",
        ("aarch64", "linux") => "aarch64-unknown-linux-gnu",
        ("aarch64", "macos") => "aarch64-apple-darwin",
        ("x86_64", "macos") => "x86_64-apple-darwin",
        ("x86_64", "windows") => "x86_64-pc-windows-msvc",
        ("aarch64", "windows") => "aarch64-pc-windows-msvc",
        _ => "unknown",
    }
}

pub(crate) fn user_home_dir() -> Option<PathBuf> {
    std::env::var_os("HOME")
        .or_else(|| std::env::var_os("USERPROFILE"))
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

pub(crate) fn default_install_dir_in(home_dir: &Path, target: &str) -> PathBuf {
    home_dir.join(".danger").join("toolchain").join(target)
}

pub(crate) fn default_install_dir(target: &str) -> Option<PathBuf> {
    user_home_dir().map(|home| default_install_dir_in(&home, target))
}

pub(crate) fn installed_dir_in(home_dir: &Path, target: &str) -> Option<PathBuf> {
    let dir = default_install_dir_in(home_dir, target);
    executable(&dir.join("bin/rattle")).then_some(dir)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Manifest {
    pub(crate) format: Option<String>,
    pub(crate) version: String,
    pub(crate) target: String,
    pub(crate) git_rev: String,
    pub(crate) rattle_sha256: String,
    pub(crate) mir_llvm_sha256: Option<String>,
}

impl Manifest {
    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        let mut format = None;
        let mut version = None;
        let mut target = None;
        let mut git_rev = None;
        let mut rattle_sha256 = None;
        let mut mir_llvm_sha256 = None;

        for (idx, raw_line) in text.lines().enumerate() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let Some((key, value)) = line.split_once('=') else {
                return Err(format!(
                    "invalid manifest.txt line {}: expected key=value",
                    idx + 1
                ));
            };
            let key = key.trim();
            let value = value.trim();
            match key {
                "format" => format = Some(value.to_string()),
                "version" => version = Some(value.to_string()),
                "target" => target = Some(value.to_string()),
                "git_rev" => git_rev = Some(value.to_string()),
                "rattle_sha256" => rattle_sha256 = Some(value.to_string()),
                "mir_llvm_sha256" if !value.is_empty() && value != "none" => {
                    mir_llvm_sha256 = Some(value.to_string());
                }
                _ => {}
            }
        }

        if let Some(ref fmt) = format {
            if fmt != MANIFEST_FORMAT {
                return Err(format!(
                    "unsupported toolchain manifest format `{fmt}` (expected `{MANIFEST_FORMAT}`)"
                ));
            }
        }
        let version = version
            .filter(|v| !v.is_empty())
            .ok_or("manifest.txt is missing `version`")?;
        let target = target
            .filter(|v| !v.is_empty())
            .ok_or("manifest.txt is missing `target`")?;
        let rattle_sha256 = rattle_sha256
            .ok_or_else(|| "manifest.txt is missing `rattle_sha256`".to_string())
            .and_then(|h| normalize_sha256(&h, "manifest.txt rattle_sha256"))?;
        let mir_llvm_sha256 = match mir_llvm_sha256 {
            Some(h) => Some(normalize_sha256(&h, "manifest.txt mir_llvm_sha256")?),
            None => None,
        };
        let git_rev = git_rev
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| "unknown".into());

        Ok(Self {
            format,
            version,
            target,
            git_rev,
            rattle_sha256,
            mir_llvm_sha256,
        })
    }

    pub(crate) fn read_from(dir: &Path) -> Result<Self, String> {
        let path = dir.join("manifest.txt");
        let text = fs::read_to_string(&path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        Self::parse(&text)
    }
}

fn normalize_sha256(hex: &str, label: &str) -> Result<String, String> {
    let trimmed = hex.trim();
    if trimmed.len() != 64 || !trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!(
            "{label} must be a 64-character hexadecimal SHA-256 digest, got `{trimmed}`"
        ));
    }
    Ok(trimmed.to_ascii_lowercase())
}

pub(crate) fn parse_sha256_file(text: &str, filename: Option<&str>) -> Result<String, String> {
    let mut entries: Vec<(String, Option<&str>)> = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.splitn(2, char::is_whitespace);
        let digest = parts.next().unwrap_or("");
        let rest = parts
            .next()
            .map(str::trim)
            .map(|s| s.strip_prefix('*').unwrap_or(s))
            .filter(|s| !s.is_empty());
        let normalized = normalize_sha256(digest, "SHA-256 checksum")?;
        entries.push((normalized, rest));
    }
    if entries.is_empty() {
        return Err("SHA-256 checksum file is empty".into());
    }
    if let Some(expected) = filename {
        let base = Path::new(expected)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(expected);
        if let Some((digest, _)) = entries.iter().find(|(_, name)| {
            name.is_some_and(|n| {
                n == expected
                    || n == base
                    || Path::new(n).file_name().and_then(|s| s.to_str()) == Some(base)
            })
        }) {
            return Ok(digest.clone());
        }
        if entries.len() > 1 {
            return Err(format!(
                "SHA-256 checksum file has no entry matching `{base}`"
            ));
        }
    }
    Ok(entries[0].0.clone())
}

pub(crate) fn parse_latest_tag_url(url: &str) -> Result<String, String> {
    let trimmed = url.trim().trim_end_matches('/');
    let tag = trimmed
        .rsplit_once("/tag/")
        .map(|(_, tag)| tag)
        .ok_or_else(|| format!("could not determine latest release version from `{trimmed}`"))?;
    let ver = tag.strip_prefix('v').unwrap_or(tag);
    if ver.is_empty()
        || !ver
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
    {
        return Err(format!("invalid release tag `{tag}` from `{trimmed}`"));
    }
    Ok(ver.to_string())
}

pub(crate) fn resolve_latest_version() -> Result<String, String> {
    let output = Command::new("curl")
        .args([
            "-fsSLI",
            "--retry",
            "3",
            "--proto",
            "=https",
            "--tlsv1.2",
            "-o",
            if cfg!(windows) { "NUL" } else { "/dev/null" },
            "-w",
            "%{url_effective}",
            GITHUB_RELEASES_LATEST,
        ])
        .output()
        .map_err(|e| format!("cannot run curl to resolve latest Danger release: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "could not resolve latest Danger release from {GITHUB_RELEASES_LATEST}: {}",
            stderr.trim()
        ));
    }
    let effective = String::from_utf8_lossy(&output.stdout);
    parse_latest_tag_url(&effective)
}

pub(crate) fn release_urls(version: &str, target: &str) -> Result<(String, String), String> {
    release_archive_urls("rattle", version, target)
}

/// The archive and checksum a release holds for one tagged artifact kind,
/// `danger-<kind>-<version>-<target>.tar.gz` beside its `.sha256` sidecar.
pub(crate) fn release_archive_urls(
    kind: &str,
    version: &str,
    target: &str,
) -> Result<(String, String), String> {
    let ver = version.strip_prefix('v').unwrap_or(version);
    if ver.is_empty()
        || !ver
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
    {
        return Err(format!("invalid version `{version}`"));
    }
    validate_target(target)?;
    let name = format!("danger-{kind}-{ver}-{target}.tar.gz");
    let archive_url = format!("{GITHUB_RELEASES_BASE}/v{ver}/{name}");
    let sha_url = format!("{archive_url}.sha256");
    Ok((archive_url, sha_url))
}

/// The release this binary was built for, or the newest one published.
pub(crate) fn current_release_version() -> Result<String, String> {
    match option_env!("DANGER_RELEASE_VERSION") {
        Some(version) if !version.is_empty() => Ok(version.to_owned()),
        _ => resolve_latest_version(),
    }
}

fn validate_target(target: &str) -> Result<(), String> {
    if target.is_empty()
        || !target
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
    {
        return Err(format!("invalid target `{target}`"));
    }
    Ok(())
}

pub(crate) fn run(args: &[OsString]) -> Result<ExitCode, String> {
    let Some((sub, rest)) = args.split_first() else {
        return run_status(&[]);
    };
    match sub.to_str() {
        Some("status") => run_status(rest),
        Some("path") => run_path(rest),
        Some("install") => run_install(rest),
        Some(other) => Err(format!(
            "unknown toolchain subcommand `{other}`. Use `status`, `path`, or `install`. See `danger toolchain --help`."
        )),
        None => Err("expected a UTF-8 toolchain subcommand".into()),
    }
}

fn env_non_empty(name: &str) -> Option<PathBuf> {
    std::env::var_os(name)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ActiveToolchain {
    BuildHost,
    EnvToolchain(PathBuf),
    BundledToolchain(PathBuf),
    UserInstalled(PathBuf),
    EnvForkOrRattle(String, PathBuf),
    InRepo(PathBuf),
    None,
}

fn resolve_active_toolchain(target: &str) -> ActiveToolchain {
    if std::env::var("DANGER_BUILD_HOST").is_ok_and(|s| !s.trim().is_empty()) {
        return ActiveToolchain::BuildHost;
    }
    if let Some(dir) = env_non_empty("DANGER_TOOLCHAIN") {
        return ActiveToolchain::EnvToolchain(dir);
    }
    if let Ok(home) = crate::home::Home::find() {
        if let Some(dir) = home.toolchain {
            return ActiveToolchain::BundledToolchain(dir);
        }
    }
    if let Some(rattle) = env_non_empty("RATTLE") {
        return ActiveToolchain::EnvForkOrRattle("RATTLE".into(), rattle);
    }
    if let Some(fork) = env_non_empty("DANGER_FORK_ROOT") {
        return ActiveToolchain::EnvForkOrRattle("DANGER_FORK_ROOT".into(), fork);
    }
    if let Some(sources) = env_non_empty("RATTLE_SOURCES") {
        return ActiveToolchain::EnvForkOrRattle("RATTLE_SOURCES".into(), sources);
    }
    if let Some(home_dir) = user_home_dir() {
        if let Some(dir) = installed_dir_in(&home_dir, target) {
            return ActiveToolchain::UserInstalled(dir);
        }
    }
    if let Ok(home) = crate::home::Home::find() {
        let in_repo = home.root.join("rattle/rattle");
        // On AArch64 Linux the in-repo x86-64 builds cannot run; prefer the
        // native `build/aarch64/rattle` there first.
        if crate::backend::BuildHost::is_aarch64_linux() {
            let native = in_repo.join("build/aarch64/rattle");
            if executable(&native) {
                return ActiveToolchain::InRepo(native);
            }
        }
        for cand in [
            in_repo.join("build/rattle"),
            in_repo.join("build/fast/rattle"),
        ] {
            if executable(&cand) {
                return ActiveToolchain::InRepo(cand);
            }
        }
    }
    ActiveToolchain::None
}

fn run_status(args: &[OsString]) -> Result<ExitCode, String> {
    let mut target = host_target().to_string();
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        match arg.to_str() {
            Some("--target") => {
                target = iter
                    .next()
                    .and_then(|v| v.to_str())
                    .ok_or("--target requires a target triple")?
                    .to_string();
                validate_target(&target)?;
            }
            Some(s) if s.starts_with("--target=") => {
                target = s["--target=".len()..].to_string();
                validate_target(&target)?;
            }
            _ => return Err("usage: danger toolchain status [--target TRIPLE]".into()),
        }
    }

    let active = resolve_active_toolchain(&target);
    let default_dir = default_install_dir(&target);
    let user_installed = default_dir
        .as_ref()
        .filter(|d| executable(&d.join("bin/rattle")));

    println!("Target:     {target}");
    match &active {
        ActiveToolchain::BuildHost => {
            println!("Active:     DANGER_BUILD_HOST (remote shell)");
        }
        ActiveToolchain::EnvToolchain(dir) => {
            let state = if executable(&dir.join("bin/rattle")) {
                "ready"
            } else {
                "missing bin/rattle"
            };
            println!("Active:     {} (via DANGER_TOOLCHAIN; {state})", dir.display());
            print_toolchain_details(dir);
        }
        ActiveToolchain::BundledToolchain(dir) => {
            println!("Active:     {} (bundled beside danger)", dir.display());
            print_toolchain_details(dir);
        }
        ActiveToolchain::UserInstalled(dir) => {
            println!("Active:     {} (installed)", dir.display());
            print_toolchain_details(dir);
        }
        ActiveToolchain::EnvForkOrRattle(var, path) => {
            println!("Active:     {} (via {var})", path.display());
        }
        ActiveToolchain::InRepo(bin) => {
            println!("Active:     {} (in-repo build)", bin.display());
        }
        ActiveToolchain::None => {
            println!("Active:     none (Rust backend only)");
        }
    }

    match (&default_dir, user_installed) {
        (Some(dir), Some(_)) => {
            println!("Installed:  yes ({})", dir.display());
            if !matches!(&active, ActiveToolchain::UserInstalled(a) if a == dir) {
                print_toolchain_details(dir);
            }
        }
        (Some(dir), None) => {
            println!("Installed:  no ({})", dir.display());
        }
        (None, _) => {
            println!("Installed:  unknown (HOME is not set)");
        }
    }

    if matches!(active, ActiveToolchain::None) {
        println!("\nNext steps:");
        println!("  danger toolchain install");
        println!("  danger toolchain install --archive /path/to/danger-rattle-<ver>-{target}.tar.gz");
        println!("  # Or use a remote Linux host: export DANGER_BUILD_HOST='ssh HOST bash -s'");
    }

    Ok(ExitCode::SUCCESS)
}

fn print_toolchain_details(dir: &Path) {
    if let Ok(manifest) = Manifest::read_from(dir) {
        println!(
            "  Version:  {} (target {}, rev {})",
            manifest.version, manifest.target, manifest.git_rev
        );
    }
    let has_stdlib = dir.join("rattle/library/core/src/lib.rt").is_file();
    let has_stdlib_built = dir.join("stdlib-built/debug/.complete").is_file();
    let has_mir_llvm = executable(&dir.join("mir-llvm/target/release/mir-llvm"))
        && executable(&dir.join("mir-llvm/compile.sh"));
    println!(
        "  Contents: bin/rattle{}{}{}",
        if has_stdlib { ", rattle/library" } else { "" },
        if has_stdlib_built { ", stdlib-built" } else { "" },
        if has_mir_llvm { ", mir-llvm" } else { "" }
    );
}

fn resolve_toolchain_path(target: &str) -> Result<PathBuf, String> {
    if let Some(dir) = env_non_empty("DANGER_TOOLCHAIN") {
        if executable(&dir.join("bin/rattle")) {
            return Ok(dir);
        }
        return Err(format!(
            "DANGER_TOOLCHAIN is set to {}, which has no executable bin/rattle.",
            dir.display()
        ));
    }
    if let Ok(home) = crate::home::Home::find() {
        if let Some(dir) = home.toolchain {
            if executable(&dir.join("bin/rattle")) {
                return Ok(dir);
            }
        }
    }
    if let Some(home_dir) = user_home_dir() {
        if let Some(dir) = installed_dir_in(&home_dir, target) {
            return Ok(dir);
        }
    }
    Err(format!(
        "no prebuilt Rattle toolchain is installed for {target}.\n  \
         Install one with `danger toolchain install` \
         or `danger toolchain install --archive FILE`."
    ))
}

fn run_path(args: &[OsString]) -> Result<ExitCode, String> {
    let mut target = host_target().to_string();
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        match arg.to_str() {
            Some("--target") => {
                target = iter
                    .next()
                    .and_then(|v| v.to_str())
                    .ok_or("--target requires a target triple")?
                    .to_string();
                validate_target(&target)?;
            }
            Some(s) if s.starts_with("--target=") => {
                target = s["--target=".len()..].to_string();
                validate_target(&target)?;
            }
            _ => return Err("usage: danger toolchain path [--target TRIPLE]".into()),
        }
    }
    let dir = resolve_toolchain_path(&target)?;
    println!("{}", dir.display());
    Ok(ExitCode::SUCCESS)
}

#[derive(Default)]
struct InstallOptions {
    version: Option<String>,
    url: Option<String>,
    archive: Option<PathBuf>,
    prefix: Option<PathBuf>,
    target: Option<String>,
    sha256: Option<String>,
    force: bool,
}

fn parse_install_options(args: &[OsString]) -> Result<InstallOptions, String> {
    let mut opts = InstallOptions::default();
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        let s = arg.to_str().ok_or("toolchain options must be UTF-8")?;
        let mut next_val = |flag: &str| -> Result<String, String> {
            iter.next()
                .and_then(|v| v.to_str())
                .map(str::to_owned)
                .ok_or_else(|| format!("{flag} requires a value"))
        };
        match s {
            "--version" => opts.version = Some(next_val("--version")?),
            "--url" => opts.url = Some(next_val("--url")?),
            "--archive" => {
                let p = iter.next().ok_or("--archive requires a file path")?;
                opts.archive = Some(PathBuf::from(p));
            }
            "--prefix" => {
                let p = iter.next().ok_or("--prefix requires a directory path")?;
                opts.prefix = Some(PathBuf::from(p));
            }
            "--target" => opts.target = Some(next_val("--target")?),
            "--sha256" => opts.sha256 = Some(next_val("--sha256")?),
            "--force" => opts.force = true,
            _ if s.starts_with("--version=") => {
                opts.version = Some(s["--version=".len()..].to_string())
            }
            _ if s.starts_with("--url=") => opts.url = Some(s["--url=".len()..].to_string()),
            _ if s.starts_with("--archive=") => {
                opts.archive = Some(PathBuf::from(&s["--archive=".len()..]))
            }
            _ if s.starts_with("--prefix=") => {
                opts.prefix = Some(PathBuf::from(&s["--prefix=".len()..]))
            }
            _ if s.starts_with("--target=") => {
                opts.target = Some(s["--target=".len()..].to_string())
            }
            _ if s.starts_with("--sha256=") => {
                opts.sha256 = Some(s["--sha256=".len()..].to_string())
            }
            other => {
                return Err(format!(
                    "unknown option `{other}` for `danger toolchain install`. See `danger toolchain --help`."
                ))
            }
        }
    }
    let sources = usize::from(opts.version.is_some())
        + usize::from(opts.url.is_some())
        + usize::from(opts.archive.is_some());
    if sources > 1 {
        return Err("choose at most one of --version, --url, or --archive".into());
    }
    if let Some(ref target) = opts.target {
        validate_target(target)?;
    }
    if let Some(ref sha) = opts.sha256 {
        opts.sha256 = Some(normalize_sha256(sha, "--sha256")?);
    }
    Ok(opts)
}

fn run_install(args: &[OsString]) -> Result<ExitCode, String> {
    let opts = parse_install_options(args)?;
    let target = opts.target.unwrap_or_else(|| host_target().to_string());
    let custom_prefix = opts.prefix.is_some();
    let dest = match opts.prefix {
        Some(dir) => dir,
        None => default_install_dir(&target).ok_or(
            "HOME is not set, so danger cannot locate ~/.danger/toolchain. Pass --prefix DIR.",
        )?,
    };

    let manifest = if let Some(archive) = opts.archive {
        let expected_sha = match opts.sha256 {
            Some(sha) => Some(sha),
            None => {
                let mut sidecar = archive.as_os_str().to_owned();
                sidecar.push(".sha256");
                let sidecar_path = PathBuf::from(sidecar);
                if sidecar_path.is_file() {
                    let text = fs::read_to_string(&sidecar_path)
                        .map_err(|e| format!("cannot read {}: {e}", sidecar_path.display()))?;
                    let archive_name = archive.file_name().and_then(|s| s.to_str());
                    Some(parse_sha256_file(&text, archive_name)?)
                } else {
                    None
                }
            }
        };
        install_from_archive(&archive, &dest, &target, expected_sha.as_deref(), opts.force)?
    } else if let Some(url) = opts.url {
        let dl = TempDir::new(&std::env::temp_dir(), "danger-tc-download")?;
        let filename = url
            .rsplit('/')
            .next()
            .filter(|s| !s.is_empty())
            .unwrap_or("danger-rattle.tar.gz");
        let archive_path = dl.path.join(filename);
        eprintln!("Downloading {url}...");
        download_file(&url, &archive_path)?;
        let expected_sha = match opts.sha256 {
            Some(sha) => Some(sha),
            None if url.ends_with(".tar.gz") => {
                let sha_url = format!("{url}.sha256");
                let sha_path = dl.path.join(format!("{filename}.sha256"));
                if download_file(&sha_url, &sha_path).is_ok() {
                    let text = fs::read_to_string(&sha_path)
                        .map_err(|e| format!("cannot read {}: {e}", sha_path.display()))?;
                    Some(parse_sha256_file(&text, Some(filename))?)
                } else {
                    None
                }
            }
            None => None,
        };
        install_from_archive(
            &archive_path,
            &dest,
            &target,
            expected_sha.as_deref(),
            opts.force,
        )?
    } else {
        let requested = opts.version.as_deref().unwrap_or(DEFAULT_VERSION);
        let resolved;
        let version = if requested == "latest" {
            resolved = resolve_latest_version()?;
            resolved.as_str()
        } else {
            requested
        };
        let (archive_url, sha_url) = release_urls(version, &target)?;
        let dl = TempDir::new(&std::env::temp_dir(), "danger-tc-release")?;
        let filename = archive_url.rsplit('/').next().unwrap_or("archive.tar.gz");
        let archive_path = dl.path.join(filename);
        let sha_path = dl.path.join(format!("{filename}.sha256"));
        eprintln!("Downloading {archive_url}...");
        download_file(&archive_url, &archive_path).map_err(|e| missing(&e, version, &target))?;
        let expected_sha = match opts.sha256 {
            Some(sha) => sha,
            None => {
                eprintln!("Verifying SHA-256 from {sha_url}...");
                download_file(&sha_url, &sha_path).map_err(|e| {
                    format!(
                        "could not download release checksum ({e}). \
                         Refusing to install an unverified GitHub release archive; pass --sha256 HEX or --archive FILE."
                    )
                })?;
                let text = fs::read_to_string(&sha_path)
                    .map_err(|e| format!("cannot read {}: {e}", sha_path.display()))?;
                parse_sha256_file(&text, Some(filename))?
            }
        };
        install_from_archive(
            &archive_path,
            &dest,
            &target,
            Some(&expected_sha),
            opts.force,
        )?
    };

    let sealed_stdlib = match manifest.target.as_str() {
        "aarch64-apple-darwin" | "aarch64-unknown-linux-gnu" => {
            crate::daemon::seal_bundled_stdlib(&dest, crate::backend::Target::Aarch64)
        }
        "x86_64-unknown-linux-gnu" | "x86_64-apple-darwin" => {
            crate::daemon::seal_bundled_stdlib(&dest, crate::backend::Target::X86_64)
        }
        _ => false,
    };
    let has_mir_llvm = executable(&dest.join("mir-llvm/target/release/mir-llvm"));
    println!(
        "Installed danger-rattle {} ({}) into {}",
        manifest.version,
        manifest.target,
        dest.display()
    );
    println!(
        "  rev:      {}\n  contents: bin/rattle, rattle/library{}{}",
        manifest.git_rev,
        if sealed_stdlib { ", stdlib-built" } else { "" },
        if has_mir_llvm { ", mir-llvm" } else { "" }
    );
    if custom_prefix {
        println!("\nUse it with:\n  export DANGER_TOOLCHAIN={}", dest.display());
    } else {
        println!("\nDanger discovers this toolchain automatically. Verify with:\n  danger doctor --probe");
    }
    Ok(ExitCode::SUCCESS)
}

/// What to do about a release without an archive for this platform: archives take longer to build
/// than the command line, and a platform's can fail.
fn missing(error: &str, version: &str, target: &str) -> String {
    if !error.contains("404") {
        return error.to_owned();
    }
    format!(
        "release {version} has no toolchain for {target}. One may still be building: try again in two hours. \
         An earlier one from https://github.com/JackDanger/danger/releases works too: danger toolchain install --version X.Y.Z\n  {error}"
    )
}

pub(crate) fn download_file(url: &str, dest: &Path) -> Result<(), String> {
    let curl = Command::new("curl")
        .args(["-fsSL", "--proto", "=https,http", "-o"])
        .arg(dest)
        .arg(url)
        .output();
    match curl {
        Ok(out) if out.status.success() => return Ok(()),
        Ok(out) => {
            let err = String::from_utf8_lossy(&out.stderr);
            return Err(format!(
                "curl failed for {url}: {}",
                err.trim().lines().next().unwrap_or("download failed")
            ));
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(format!("cannot run curl for {url}: {e}")),
    }
    let wget = Command::new("wget")
        .args(["-q", "-O"])
        .arg(dest)
        .arg(url)
        .output()
        .map_err(|e| {
            format!("cannot download {url}: neither curl nor wget is available ({e})")
        })?;
    if !wget.status.success() {
        let err = String::from_utf8_lossy(&wget.stderr);
        return Err(format!(
            "wget failed for {url}: {}",
            err.trim().lines().next().unwrap_or("download failed")
        ));
    }
    Ok(())
}

pub(crate) fn validate_tar_entries(archive: &Path) -> Result<(), String> {
    let out = Command::new("tar")
        .args(["-tzf"])
        .arg(archive)
        .output()
        .map_err(|e| format!("cannot run tar to inspect {}: {e}", archive.display()))?;
    if !out.status.success() {
        return Err(format!(
            "cannot read archive {}: {}",
            archive.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let listing = String::from_utf8_lossy(&out.stdout);
    for entry in listing.lines() {
        if entry.is_empty() {
            continue;
        }
        let path = Path::new(entry);
        if path.is_absolute()
            || path.components().any(|c| {
                matches!(
                    c,
                    Component::ParentDir | Component::RootDir | Component::Prefix(_)
                )
            })
        {
            return Err(format!(
                "refusing to extract unsafe archive path `{entry}` from {}",
                archive.display()
            ));
        }
    }
    Ok(())
}

/// The extracted root of a staged archive: the directory that holds the
/// expected entry at its top, whether the archive wraps one directory or not.
pub(crate) fn find_extracted_root(stage: &Path, expected: &str) -> Result<PathBuf, String> {
    if stage.join(expected).is_file() {
        return Ok(stage.to_path_buf());
    }
    let mut dirs = Vec::new();
    for entry in fs::read_dir(stage)
        .map_err(|e| format!("cannot inspect extracted archive {}: {e}", stage.display()))?
    {
        let entry = entry.map_err(|e| format!("cannot read staging entry: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            dirs.push(path);
        }
    }
    if dirs.len() == 1 && dirs[0].join(expected).is_file() {
        return Ok(dirs.remove(0));
    }
    Err(format!("archive does not contain {expected} at its root"))
}

pub(crate) fn install_from_archive(
    archive: &Path,
    dest: &Path,
    expected_target: &str,
    expected_sha256: Option<&str>,
    force: bool,
) -> Result<Manifest, String> {
    if !archive.is_file() {
        return Err(format!("archive not found: {}", archive.display()));
    }
    if let Some(expected) = expected_sha256 {
        let actual = sha256_file(archive)?;
        let expected_norm = normalize_sha256(expected, "expected SHA-256")?;
        if actual != expected_norm {
            return Err(format!(
                "SHA-256 mismatch for {}:\n  expected: {expected_norm}\n  actual:   {actual}",
                archive.display()
            ));
        }
    }
    if dest.exists() && !force {
        let non_empty = fs::read_dir(dest)
            .map(|mut it| it.next().is_some())
            .unwrap_or(true);
        if non_empty {
            return Err(format!(
                "toolchain already installed at {}. Pass --force to replace it.",
                dest.display()
            ));
        }
    }

    validate_tar_entries(archive)?;

    let parent = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)
        .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;

    let stage = TempDir::new(parent, ".danger-toolchain-stage")?;
    let status = Command::new("tar")
        .arg("-xzf")
        .arg(archive)
        .arg("-C")
        .arg(&stage.path)
        .output()
        .map_err(|e| format!("cannot run tar to extract {}: {e}", archive.display()))?;
    if !status.status.success() {
        return Err(format!(
            "tar failed extracting {}: {}",
            archive.display(),
            String::from_utf8_lossy(&status.stderr).trim()
        ));
    }

    let root = find_extracted_root(&stage.path, "bin/rattle")?;
    let rattle_bin = root.join("bin/rattle");
    if !executable(&rattle_bin) {
        return Err(format!(
            "extracted archive has non-executable {}",
            rattle_bin.display()
        ));
    }
    if !root.join("rattle/library/core/src/lib.rt").is_file() && !root.join("mir").is_dir() {
        return Err(
            "extracted archive is missing rattle/library/core/src/lib.rt (and has no prebuilt mir/)"
                .into(),
        );
    }

    let manifest = Manifest::read_from(&root)?;
    if !expected_target.is_empty() && manifest.target != expected_target {
        return Err(format!(
            "toolchain target mismatch: archive is for `{}`, expected `{expected_target}`.\n  \
             Pass --target {} if you intend to install it.",
            manifest.target, manifest.target
        ));
    }
    let actual_rattle_sha = sha256_file(&rattle_bin)?;
    if actual_rattle_sha != manifest.rattle_sha256 {
        return Err(format!(
            "bin/rattle SHA-256 mismatch against manifest.txt:\n  expected: {}\n  actual:   {actual_rattle_sha}",
            manifest.rattle_sha256
        ));
    }
    if let Some(ref expected_mir_llvm) = manifest.mir_llvm_sha256 {
        let mir_llvm_bin = root.join("mir-llvm/target/release/mir-llvm");
        if !executable(&mir_llvm_bin) {
            return Err("manifest.txt lists mir-llvm, but mir-llvm/target/release/mir-llvm is missing or not executable".into());
        }
        let actual_mir_llvm = sha256_file(&mir_llvm_bin)?;
        if &actual_mir_llvm != expected_mir_llvm {
            return Err(format!(
                "mir-llvm SHA-256 mismatch against manifest.txt:\n  expected: {expected_mir_llvm}\n  actual:   {actual_mir_llvm}"
            ));
        }
    }

    // Atomically swap into destination, keeping a backup to roll back if rename fails.
    let backup = if dest.exists() {
        let backup_path = unique_sibling(parent, ".danger-toolchain-backup");
        fs::rename(dest, &backup_path).map_err(|e| {
            format!(
                "cannot replace existing toolchain at {}: {e}",
                dest.display()
            )
        })?;
        Some(backup_path)
    } else {
        None
    };

    if let Err(e) = fs::rename(&root, dest) {
        if let Some(ref backup_path) = backup {
            let _ = fs::rename(backup_path, dest);
        }
        return Err(format!("cannot move toolchain into {}: {e}", dest.display()));
    }

    if let Some(backup_path) = backup {
        let _ = fs::remove_dir_all(&backup_path);
    }

    Ok(manifest)
}

fn unique_sibling(parent: &Path, prefix: &str) -> PathBuf {
    let n = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    parent.join(format!("{prefix}.{}.{n}", std::process::id()))
}

pub(crate) struct TempDir {
    pub(crate) path: PathBuf,
}

impl TempDir {
    pub(crate) fn new(parent: &Path, prefix: &str) -> Result<Self, String> {
        for _ in 0..32 {
            let path = unique_sibling(parent, prefix);
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self { path }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(format!(
                        "cannot create temporary directory {}: {e}",
                        path.display()
                    ))
                }
            }
        }
        Err(format!(
            "cannot allocate temporary directory under {}",
            parent.display()
        ))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

// --- Pure-Rust FIPS 180-4 SHA-256 (zero external crate or subprocess dependencies) ---

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
    0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
    0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
    0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
    0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
    0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
    0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
    0xc67178f2,
];

/// [`Sha256::compress_plain`] with the instructions that x86 has for it, several times as fast.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn compress_x86(state: &mut [u32; 8], block: &[u8; 64]) {
    use std::arch::x86_64::*;
    // SAFETY: every load and store is unaligned and stays within `state`, `block` or `K`.
    unsafe {
        let big = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b, 0x0405_0607_0001_0203);
        let dcba = _mm_shuffle_epi32(_mm_loadu_si128(state.as_ptr().cast()), 0xb1);
        let hgfe = _mm_shuffle_epi32(_mm_loadu_si128(state.as_ptr().add(4).cast()), 0x1b);
        // The instructions want the words as `abef` and `cdgh`.
        let (mut abef, mut cdgh) = (_mm_alignr_epi8(dcba, hgfe, 8), _mm_blend_epi16(hgfe, dcba, 0xf0));
        let (abef_before, cdgh_before) = (abef, cdgh);
        let mut w = [_mm_setzero_si128(); 4];
        for n in 0..16 {
            w[n % 4] = if n < 4 {
                _mm_shuffle_epi8(_mm_loadu_si128(block.as_ptr().add(16 * n).cast()), big)
            } else {
                let (a, b, c, d) = (w[n % 4], w[(n + 1) % 4], w[(n + 2) % 4], w[(n + 3) % 4]);
                _mm_sha256msg2_epu32(_mm_add_epi32(_mm_sha256msg1_epu32(a, b), _mm_alignr_epi8(d, c, 4)), d)
            };
            let words = _mm_add_epi32(w[n % 4], _mm_loadu_si128(K.as_ptr().add(4 * n).cast()));
            cdgh = _mm_sha256rnds2_epu32(cdgh, abef, words);
            abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32(words, 0x0e));
        }
        let feba = _mm_shuffle_epi32(_mm_add_epi32(abef, abef_before), 0x1b);
        let dchg = _mm_shuffle_epi32(_mm_add_epi32(cdgh, cdgh_before), 0xb1);
        _mm_storeu_si128(state.as_mut_ptr().cast(), _mm_blend_epi16(feba, dchg, 0xf0));
        _mm_storeu_si128(state.as_mut_ptr().add(4).cast(), _mm_alignr_epi8(dchg, feba, 8));
    }
}

struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bytes: u64,
}

impl Sha256 {
    fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c,
                0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let need = 64 - self.buf_len;
            let take = need.min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                self.compress(&block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            self.compress(&block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn finish(mut self) -> String {
        let bit_len = self.total_bytes.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            self.buf[self.buf_len..64].fill(0);
            let block = self.buf;
            self.compress(&block);
            self.buf_len = 0;
        }
        self.buf[self.buf_len..56].fill(0);
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        self.compress(&block);

        let mut hex = String::with_capacity(64);
        for word in self.state {
            use std::fmt::Write;
            let _ = write!(hex, "{word:08x}");
        }
        hex
    }

    fn compress(&mut self, block: &[u8; 64]) {
        #[cfg(target_arch = "x86_64")]
        if is_x86_feature_detected!("sha") && is_x86_feature_detected!("ssse3") && is_x86_feature_detected!("sse4.1") {
            // SAFETY: this processor has each instruction that the function is compiled for.
            unsafe { compress_x86(&mut self.state, block) };
            return;
        }
        self.compress_plain(block);
    }

    fn compress_plain(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        for (slot, delta) in self.state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *slot = slot.wrapping_add(delta);
        }
    }
}

pub(crate) fn sha256_bytes(data: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(data);
    hasher.finish()
}

pub(crate) fn sha256_file(path: &Path) -> Result<String, String> {
    let mut file =
        File::open(path).map_err(|e| format!("cannot open {} for SHA-256: {e}", path.display()))?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 65536];
    loop {
        let n = file
            .read(&mut buf)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(hasher.finish())
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    fn make_executable(path: &Path, content: &[u8]) {
        if let Some(p) = path.parent() {
            fs::create_dir_all(p).unwrap();
        }
        fs::write(path, content).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn build_fake_archive(
        dir: &Path,
        archive_name: &str,
        target: &str,
        wrapped_dir: Option<&str>,
        with_mir_llvm: bool,
        corrupt_rattle_sha: bool,
    ) -> PathBuf {
        let stage = dir.join("pack-stage");
        let root = match wrapped_dir {
            Some(name) => stage.join(name),
            None => stage.clone(),
        };
        let rattle_bytes = b"#!/bin/sh\necho fake-rattle\n";
        let mir_llvm_bytes = b"#!/bin/sh\necho fake-mir-llvm\n";
        make_executable(&root.join("bin/rattle"), rattle_bytes);
        fs::create_dir_all(root.join("rattle/library/core/src")).unwrap();
        fs::write(root.join("rattle/library/core/src/lib.rt"), "// core\n").unwrap();
        fs::create_dir_all(root.join("rattle/library/std/src")).unwrap();
        fs::write(root.join("rattle/library/std/src/lib.rt"), "// std\n").unwrap();

        let mir_sha = if with_mir_llvm {
            make_executable(&root.join("mir-llvm/target/release/mir-llvm"), mir_llvm_bytes);
            make_executable(&root.join("mir-llvm/compile.sh"), b"#!/bin/sh\n");
            make_executable(&root.join("mir-llvm/library.sh"), b"#!/bin/sh\n");
            sha256_bytes(mir_llvm_bytes)
        } else {
            "none".into()
        };

        let rattle_sha = if corrupt_rattle_sha {
            "0".repeat(64)
        } else {
            sha256_bytes(rattle_bytes)
        };

        let manifest = format!(
            "format=danger-rattle-toolchain-v1\n\
             version=0.1.0\n\
             target={target}\n\
             git_rev=deadbeef1234\n\
             rattle_sha256={rattle_sha}\n\
             mir_llvm_sha256={mir_sha}\n"
        );
        fs::write(root.join("manifest.txt"), manifest).unwrap();

        let archive_path = dir.join(archive_name);
        let mut tar = Command::new("tar");
        tar.arg("-C").arg(&stage).arg("-czf").arg(&archive_path);
        #[cfg(target_os = "macos")]
        tar.env("COPYFILE_DISABLE", "1");
        if let Some(name) = wrapped_dir {
            tar.arg(name);
        } else {
            tar.args(["bin", "manifest.txt", "rattle"]);
            if with_mir_llvm {
                tar.arg("mir-llvm");
            }
        }
        let status = tar.status().unwrap();
        assert!(status.success(), "tar pack failed");
        archive_path
    }

    #[test]
    fn the_processor_hashes_as_the_plain_code_does() {
        let mut dice = 0x9e37_79b9_7f4a_7c15u64;
        let (mut fast, mut plain) = (Sha256::new(), Sha256::new());
        for _ in 0..2000 {
            let block: [u8; 64] = std::array::from_fn(|_| {
                dice ^= dice << 13;
                dice ^= dice >> 7;
                dice ^= dice << 17;
                (dice >> 32) as u8
            });
            fast.compress(&block);
            plain.compress_plain(&block);
            assert_eq!(fast.state, plain.state);
        }
    }

    #[test]
    fn sha256_matches_nist_vectors() {
        assert_eq!(
            sha256_bytes(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_bytes(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_bytes(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn manifest_parse_valid_and_rejects_bad_fields() {
        let good = format!(
            "# comment\n\
             format=danger-rattle-toolchain-v1\n\
             version=0.2.0\n\
             target=x86_64-unknown-linux-gnu\n\
             git_rev=abc123\n\
             rattle_sha256={}\n\
             mir_llvm_sha256=none\n",
            "a".repeat(64)
        );
        let parsed = Manifest::parse(&good).unwrap();
        assert_eq!(parsed.version, "0.2.0");
        assert_eq!(parsed.target, "x86_64-unknown-linux-gnu");
        assert_eq!(parsed.git_rev, "abc123");
        assert_eq!(parsed.mir_llvm_sha256, None);

        let bad_fmt = good.replace("v1", "v99");
        assert!(Manifest::parse(&bad_fmt)
            .unwrap_err()
            .contains("unsupported toolchain manifest format"));

        let bad_sha = good.replace(&"a".repeat(64), "not-hex");
        assert!(Manifest::parse(&bad_sha)
            .unwrap_err()
            .contains("64-character hexadecimal"));
    }

    #[test]
    fn parse_sha256_file_handles_single_and_multi_line_files() {
        let h1 = "1".repeat(64);
        let h2 = "2".repeat(64);
        let multi = format!("{h1}  danger-rattle-0.1.0-x86_64-unknown-linux-gnu.tar.gz\n{h2}  danger-rattle-0.1.0-aarch64-apple-darwin.tar.gz\n");
        assert_eq!(
            parse_sha256_file(&multi, Some("danger-rattle-0.1.0-aarch64-apple-darwin.tar.gz"))
                .unwrap(),
            h2
        );
        assert_eq!(parse_sha256_file(&format!("{h1}\n"), None).unwrap(), h1);
    }

    #[test]
    fn release_urls_strip_leading_v_and_validate() {
        let (a, s) = release_urls("v0.1.0", "x86_64-unknown-linux-gnu").unwrap();
        assert_eq!(
            a,
            "https://github.com/JackDanger/danger/releases/download/v0.1.0/danger-rattle-0.1.0-x86_64-unknown-linux-gnu.tar.gz"
        );
        assert_eq!(s, format!("{a}.sha256"));
        assert!(release_urls("../bad", "x86_64-unknown-linux-gnu").is_err());
        assert_eq!(
            parse_latest_tag_url("https://github.com/JackDanger/danger/releases/tag/v0.1.21")
                .unwrap(),
            "0.1.21"
        );
        assert!(parse_latest_tag_url("https://github.com/JackDanger/danger/releases").is_err());
        let told = missing("curl failed: The requested URL returned error: 404", "0.1.29", "aarch64-apple-darwin");
        assert!(told.starts_with("release 0.1.29 has no toolchain for aarch64-apple-darwin"), "{told}");
        assert_eq!(missing("no network", "0.1.29", "aarch64-apple-darwin"), "no network");
    }

    #[test]
    fn default_path_resolution_finds_installed_toolchain_only_when_executable() {
        let tmp = TempDir::new(&std::env::temp_dir(), "danger-tc-path-test").unwrap();
        let target = "x86_64-unknown-linux-gnu";
        assert_eq!(installed_dir_in(&tmp.path, target), None);

        let dir = default_install_dir_in(&tmp.path, target);
        fs::create_dir_all(dir.join("bin")).unwrap();
        fs::write(dir.join("bin/rattle"), b"not-exec").unwrap();
        // Not executable yet
        assert_eq!(installed_dir_in(&tmp.path, target), None);

        fs::set_permissions(dir.join("bin/rattle"), fs::Permissions::from_mode(0o755)).unwrap();
        assert_eq!(installed_dir_in(&tmp.path, target), Some(dir));
    }

    #[test]
    fn install_from_archive_extracts_verifies_and_respects_force() {
        let tmp = TempDir::new(&std::env::temp_dir(), "danger-tc-install-test").unwrap();
        let target = "x86_64-unknown-linux-gnu";
        let archive = build_fake_archive(
            &tmp.path,
            "danger-rattle-0.1.0-x86_64-unknown-linux-gnu.tar.gz",
            target,
            None,
            true,
            false,
        );
        let archive_sha = sha256_file(&archive).unwrap();
        let dest = default_install_dir_in(&tmp.path, target);

        let manifest =
            install_from_archive(&archive, &dest, target, Some(&archive_sha), false).unwrap();
        assert_eq!(manifest.version, "0.1.0");
        assert!(executable(&dest.join("bin/rattle")));
        assert!(executable(&dest.join("mir-llvm/target/release/mir-llvm")));
        assert!(dest.join("rattle/library/core/src/lib.rt").is_file());

        // Second install without --force fails cleanly
        let err = install_from_archive(&archive, &dest, target, Some(&archive_sha), false)
            .unwrap_err();
        assert!(err.contains("--force"), "got: {err}");

        // Second install with --force succeeds
        install_from_archive(&archive, &dest, target, Some(&archive_sha), true).unwrap();
        assert!(executable(&dest.join("bin/rattle")));
    }

    #[test]
    fn install_from_archive_supports_single_wrapper_directory() {
        let tmp = TempDir::new(&std::env::temp_dir(), "danger-tc-wrap-test").unwrap();
        let target = "aarch64-apple-darwin";
        let archive = build_fake_archive(
            &tmp.path,
            "wrapped.tar.gz",
            target,
            Some("danger-rattle-0.1.0-aarch64-apple-darwin"),
            false,
            false,
        );
        let dest = tmp.path.join("prefix");
        let manifest = install_from_archive(&archive, &dest, target, None, false).unwrap();
        assert_eq!(manifest.target, target);
        assert!(executable(&dest.join("bin/rattle")));
        assert!(dest.join("manifest.txt").is_file());
    }

    #[test]
    fn install_from_archive_rejects_bad_archive_sha_target_and_manifest_sha() {
        let tmp = TempDir::new(&std::env::temp_dir(), "danger-tc-err-test").unwrap();
        let target = "x86_64-unknown-linux-gnu";
        let archive = build_fake_archive(&tmp.path, "good.tar.gz", target, None, false, false);
        let dest = tmp.path.join("out");

        // Wrong archive sha256
        let err = install_from_archive(&archive, &dest, target, Some(&"f".repeat(64)), false)
            .unwrap_err();
        assert!(err.contains("SHA-256 mismatch"), "got: {err}");

        // Wrong target
        let err = install_from_archive(&archive, &dest, "aarch64-apple-darwin", None, false)
            .unwrap_err();
        assert!(err.contains("target mismatch"), "got: {err}");

        // Corrupt bin/rattle sha256 inside manifest.txt
        let tmp2 = TempDir::new(&std::env::temp_dir(), "danger-tc-corrupt-test").unwrap();
        let bad = build_fake_archive(&tmp2.path, "bad.tar.gz", target, None, false, true);
        let err = install_from_archive(&bad, &tmp2.path.join("out"), target, None, false)
            .unwrap_err();
        assert!(err.contains("bin/rattle SHA-256 mismatch"), "got: {err}");
    }
}
