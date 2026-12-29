//! Native static library validation and link staging for build-script outputs.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use super::metadata::{Graph, TargetPlatform};
use super::{scripts, Unit};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum NativeLibKind {
    Static,
    Dylib,
    Framework,
    Unspecified,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct NativeLibSpec {
    pub(super) kind: NativeLibKind,
    pub(super) name: String,
    pub(super) verbatim: bool,
}

fn is_safe_lib_name(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('-')
        && name != "."
        && name != ".."
        && !name.contains("..")
        && name.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
}

pub(super) fn parse_native_lib(spec: &str) -> Result<NativeLibSpec, String> {
    let spec = spec.trim();
    let (kind, verbatim, name_part) = if let Some((kind_part, rest)) = spec.split_once('=') {
        let mut segments = kind_part.split(':');
        let kind_word = segments.next().unwrap_or("");
        let kind = match kind_word {
            "static" => NativeLibKind::Static,
            "dylib" => NativeLibKind::Dylib,
            "framework" => NativeLibKind::Framework,
            "raw-dylib" => return Err(format!("unsupported Windows native link kind in `{spec}`")),
            other => return Err(format!("unsupported native library kind `{other}` in `{spec}`")),
        };
        let mut verbatim = false;
        for modifier in segments.flat_map(|seg| seg.split(',')) {
            match modifier {
                "+verbatim" => verbatim = true,
                "-verbatim" => verbatim = false,
                _ => {}
            }
        }
        (kind, verbatim, rest)
    } else {
        (NativeLibKind::Unspecified, false, spec)
    };
    let name = name_part.split(':').next().unwrap_or(name_part).trim();
    if !is_safe_lib_name(name) {
        return Err(format!("unsafe native library name `{spec}`"));
    }
    Ok(NativeLibSpec { kind, name: name.to_string(), verbatim })
}

pub(super) fn parse_link_search_path(spec: &str) -> Option<PathBuf> {
    let spec = spec.trim();
    if spec.is_empty() {
        return None;
    }
    if let Some((kind, path)) = spec.split_once('=') {
        match kind {
            "native" | "all" | "dependency" | "crate" => {
                (!path.is_empty()).then(|| PathBuf::from(path))
            }
            "framework" => None,
            _ => Some(PathBuf::from(spec)),
        }
    } else {
        Some(PathBuf::from(spec))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ArchiveFormat {
    Elf(Option<&'static str>),
    MachO,
    Unknown,
}

fn inspect_object_header(payload: &[u8]) -> ArchiveFormat {
    if payload.len() >= 20 && &payload[0..4] == b"\x7fELF" {
        let machine = match payload[5] {
            1 => u16::from_le_bytes([payload[18], payload[19]]),
            2 => u16::from_be_bytes([payload[18], payload[19]]),
            _ => return ArchiveFormat::Elf(None),
        };
        let arch = match machine {
            0x003e => Some("x86_64"),
            0x00b7 => Some("aarch64"),
            0x00f3 => Some("riscv64"),
            _ => None,
        };
        return ArchiveFormat::Elf(arch);
    }
    if payload.len() >= 4 {
        let magic = [payload[0], payload[1], payload[2], payload[3]];
        if matches!(
            magic,
            [0xcf, 0xfa, 0xed, 0xfe]
                | [0xfe, 0xed, 0xfa, 0xcf]
                | [0xce, 0xfa, 0xed, 0xfe]
                | [0xfe, 0xed, 0xfa, 0xce]
                | [0xca, 0xfe, 0xba, 0xbe]
                | [0xbe, 0xba, 0xfe, 0xca]
                | [0xca, 0xfe, 0xba, 0xbf]
                | [0xbf, 0xba, 0xfe, 0xca]
        ) {
            return ArchiveFormat::MachO;
        }
    }
    ArchiveFormat::Unknown
}

fn inspect_archive_format(bytes: &[u8]) -> ArchiveFormat {
    let direct = inspect_object_header(bytes);
    if direct != ArchiveFormat::Unknown {
        return direct;
    }
    if bytes.len() < 8 || &bytes[0..8] != b"!<arch>\n" {
        return ArchiveFormat::Unknown;
    }
    let mut offset = 8usize;
    while offset + 60 <= bytes.len() {
        let header = &bytes[offset..offset + 60];
        if &header[58..60] != b"`\n" {
            break;
        }
        let name_field = std::str::from_utf8(&header[0..16]).unwrap_or("").trim_end();
        let Ok(size) = std::str::from_utf8(&header[48..58]).unwrap_or("").trim().parse::<usize>() else {
            break;
        };
        let data_start = offset + 60;
        let data_end = data_start.saturating_add(size).min(bytes.len());
        let member = &bytes[data_start..data_end];
        offset = data_end.saturating_add(size & 1);
        let payload = if let Some(rest) = name_field.strip_prefix("#1/") {
            let Ok(ext_len) = rest.trim().parse::<usize>() else {
                continue;
            };
            if ext_len > member.len() {
                continue;
            }
            let real_name = std::str::from_utf8(&member[..ext_len]).unwrap_or("").trim_end_matches('\0');
            if real_name.starts_with("__.SYMDEF") {
                continue;
            }
            &member[ext_len..]
        } else if matches!(name_field, "/" | "//" | "/SYM64/") || name_field.starts_with("__.SYMDEF") {
            continue;
        } else {
            member
        };
        let found = inspect_object_header(payload);
        if found != ArchiveFormat::Unknown {
            return found;
        }
    }
    ArchiveFormat::Unknown
}

pub(super) fn validate_native_archive(
    package_name: &str,
    archive_path: &Path,
    target: TargetPlatform,
    host_os: &str,
    host_arch: &str,
    is_local_host: bool,
) -> Result<(), String> {
    let bytes = std::fs::read(archive_path)
        .map_err(|e| format!("cannot read native archive {}: {e}", archive_path.display()))?;
    let format = inspect_archive_format(&bytes);
    if target.os == "linux" {
        match format {
            ArchiveFormat::MachO => {
                return Err(format!(
                    "{package_name}'s native archive {} is a macOS Mach-O library, not a Linux {} ELF archive. \
                     Native C/asm dependencies for `--backend llvm` must be built natively on the Linux target host (or use `danger build --cargo`).",
                    archive_path.display(),
                    target.arch
                ));
            }
            ArchiveFormat::Elf(Some(arch)) if arch != target.arch => {
                return Err(format!(
                    "{package_name}'s native archive {} was built for {arch}, not {}. \
                     Native C/asm dependencies for `--backend llvm` must match the target architecture (or use `danger build --cargo`).",
                    archive_path.display(),
                    target.arch
                ));
            }
            ArchiveFormat::Unknown if host_os != target.os || (!is_local_host && host_arch != target.arch) => {
                return Err(format!(
                    "{package_name}'s native archive {} was built on {host_os}/{host_arch} and cannot be linked on {}/{}. \
                     Build native C/asm dependencies natively on the target host (or use `danger build --cargo`).",
                    archive_path.display(),
                    target.os,
                    target.arch
                ));
            }
            ArchiveFormat::Elf(_) | ArchiveFormat::Unknown => {}
        }
    }
    Ok(())
}

pub(super) struct HostInfo<'a> {
    pub(super) os: &'a str,
    pub(super) arch: &'a str,
    pub(super) is_local: bool,
}

pub(super) fn stage_native_links(
    prepared_dir: &Path,
    units: &[Unit],
    graph: &Graph,
    outputs: &HashMap<String, scripts::Output>,
    host: HostInfo<'_>,
) -> Result<Vec<String>, String> {
    let platform = graph.platform;
    let mut global_paths: Vec<PathBuf> = Vec::new();
    for unit in units {
        if let Some(output) = outputs.get(&unit.package) {
            for spec in &output.linked_paths {
                if let Some(path) = parse_link_search_path(spec) {
                    if !global_paths.contains(&path) {
                        global_paths.push(path);
                    }
                }
            }
            if let Some(out_dir) = &output.out_dir {
                if !global_paths.contains(out_dir) {
                    global_paths.push(out_dir.clone());
                }
            }
        }
    }

    let native_dir = prepared_dir.join("native");
    let mut staged_names: HashMap<String, PathBuf> = HashMap::new();
    let mut args: Vec<String> = Vec::new();
    let mut seen_args: HashSet<String> = HashSet::new();

    for unit in units {
        let Some(output) = outputs.get(&unit.package).filter(|o| !o.linked_libs.is_empty()) else {
            continue;
        };
        let package = graph.package(&unit.package)?;
        let mut search_paths: Vec<PathBuf> = output
            .linked_paths
            .iter()
            .filter_map(|spec| parse_link_search_path(spec))
            .collect();
        if let Some(out_dir) = &output.out_dir {
            if !search_paths.contains(out_dir) {
                search_paths.push(out_dir.clone());
            }
        }
        for path in &global_paths {
            if !search_paths.contains(path) {
                search_paths.push(path.clone());
            }
        }

        for raw_lib in &output.linked_libs {
            let parsed = parse_native_lib(raw_lib)?;
            if parsed.kind == NativeLibKind::Framework && platform.os != "macos" {
                return Err(format!(
                    "{}'s build script links macOS framework `{}` which cannot be linked into a {} executable. Use `danger build --cargo`.",
                    package.name, parsed.name, platform.triple
                ));
            }
            let mut found_archive = None;
            if matches!(parsed.kind, NativeLibKind::Static | NativeLibKind::Unspecified) {
                let archive_file = if parsed.verbatim {
                    parsed.name.clone()
                } else {
                    format!("lib{}.a", parsed.name)
                };
                for search_dir in &search_paths {
                    let candidate = search_dir.join(&archive_file);
                    if candidate.is_file() {
                        found_archive = Some((archive_file, candidate));
                        break;
                    }
                }
            }
            if let Some((archive_file, source_path)) = found_archive {
                validate_native_archive(&package.name, &source_path, platform, host.os, host.arch, host.is_local)?;
                std::fs::create_dir_all(&native_dir)
                    .map_err(|e| format!("cannot create {}: {e}", native_dir.display()))?;
                let canonical = source_path.canonicalize().unwrap_or_else(|_| source_path.clone());
                let staged_name = match staged_names.get(&archive_file) {
                    Some(existing) if existing == &canonical => archive_file.clone(),
                    None => {
                        staged_names.insert(archive_file.clone(), canonical);
                        archive_file.clone()
                    }
                    Some(_) => {
                        let mut candidate = format!("{}-{archive_file}", unit.name);
                        let mut n = 2usize;
                        while staged_names.get(&candidate).is_some_and(|existing| existing != &canonical) {
                            candidate = format!("{}-{n}-{archive_file}", unit.name);
                            n += 1;
                        }
                        staged_names.entry(candidate.clone()).or_insert(canonical);
                        candidate
                    }
                };
                let dest = native_dir.join(&staged_name);
                if !dest.exists() {
                    std::fs::copy(&source_path, &dest)
                        .map_err(|e| format!("cannot copy {}: {e}", source_path.display()))?;
                }
                let entry = format!("@DIR@/native/{staged_name}");
                if seen_args.insert(entry.clone()) {
                    args.push(entry);
                }
            } else {
                let flag = if parsed.verbatim {
                    format!("-l:{}", parsed.name)
                } else {
                    format!("-l{}", parsed.name)
                };
                if seen_args.insert(flag.clone()) {
                    args.push(flag);
                }
            }
        }
    }

    if !args.is_empty() {
        std::fs::write(prepared_dir.join("native-links.txt"), args.join("\n") + "\n")
            .map_err(|e| format!("cannot write native-links.txt: {e}"))?;
    }
    Ok(args)
}

