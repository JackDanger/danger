//! Manage prebuilt `danger-rattle` + `mir-llvm` toolchains under `~/.danger/toolchain/<target>/`.
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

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

pub(super) fn normalize_sha256(hex: &str, label: &str) -> Result<String, String> {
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

mod archive;
mod sha256;
#[cfg(all(test, unix))]
mod tests;

pub(crate) use self::archive::{
    download_file, find_extracted_root, install_from_archive, validate_tar_entries, TempDir,
};
pub(crate) use self::sha256::{sha256_bytes, sha256_file};
