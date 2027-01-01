//! The static library that `danger build FILE.dg --lib` writes exports the Danger C ABI and nothing else.
//!
//! rustc's `--crate-type=staticlib` is an archive of every object of the program, of `std`, `core`,
//! `alloc`, `compiler_builtins` and the other crates, each with its symbols as the crate left them:
//! `rust_eh_personality`, `__rust_alloc`, the weak `compiler_builtins` math (`fmaf128`, `__floatunditf`)
//! and thousands of mangled `std` functions are strong or weak globals. A host that links one Danger
//! library next to another, or next to any other Rust static library, gets duplicate definitions or,
//! worse, one copy of `std` (its allocator, its panic count, its personality routine) answering calls
//! from code that was compiled against another. Hidden visibility does not help: a hidden global is
//! still one name to a static link.
//!
//! So the archive is sealed after it is compiled, whichever back end compiled it:
//!
//! 1. A partial link (`ld -r`) pulls, from the archive, the objects that the exported symbols reach,
//!    into one relocatable object. Every reference between them is now inside one object.
//! 2. `objcopy --keep-global-symbols` makes every defined symbol local except the exports; undefined
//!    symbols (libc, `pthread`, `_Unwind_*`, the host's `extern "C"` effects) stay as they are. The
//!    section groups (COMDAT) are dissolved, since a group keyed by a name such as
//!    `DW.ref.rust_eh_personality` would otherwise let the host's link keep another library's copy and
//!    drop this one's, and the bitcode that rustc embeds for its own LTO is dropped.
//! 3. The object is read back, and its defined global symbols must be exactly the exports.
//! 4. The archive is written again with that one object, and an index of the exports.
//!
//! The exports are generated from the native source that every back end compiles: each item marked
//! `#[no_mangle]` or `#[export_name = ".."]` (either also as `unsafe(..)`), which is how Danger emits
//! `STEM_danger_start` and the other `STEM_*` entries, and how a `.dg` file's own
//! `#[no_mangle] pub extern "C" fn` items are written. No list is kept by hand.
//!
//! The partial link and objcopy for ELF are the ones that ship with the Rust toolchain (`rust-lld`
//! and `rust-objcopy` in `lib/rustlib/HOST/bin`), so any ELF target works on any host; `ld.lld` or
//! `ld`, and `llvm-objcopy` or `objcopy` on `PATH`, are the fall backs. On macOS (Mach-O), Apple's
//! `ld -r -exported_symbols_list` partially links and localizes every non-exported symbol in one
//! pass, and `libtool -static` (falling back to `ar rcs`) writes the sealed BSD archive.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The C symbols that `source`, a Rust file, defines: every `#[no_mangle]` item's name, and every
/// `#[export_name = "x"]` item's `x`.
pub fn exported_names(source: &str) -> Vec<String> {
    let tokens = rust_tokens(source);
    let mut names = BTreeSet::new();
    let mut i = 0;
    while i < tokens.len() {
        if let Some((end, exported)) = attribute(&tokens, i) {
            if let Some(name) = exported.and_then(|e| match e {
                Exported::Named(name) => Some(name),
                Exported::Item => item_name(&tokens, end),
            }) {
                names.insert(name);
            }
            i = end;
        } else {
            i += 1;
        }
    }
    names.into_iter().collect()
}

/// `source` with each `#[no_mangle]` and `#[export_name = ".."]` written `#[unsafe(..)]`, as edition
/// 2024 and Rattle ask, and as rustc takes in every edition. Comments and strings are left alone.
pub fn unsafe_exports(source: &str) -> String {
    let chars: Vec<char> = source.chars().collect();
    let tokens = spanned_tokens(&chars);
    let mut out = String::with_capacity(source.len() + 64);
    let mut copied = 0;
    let mut i = 0;
    while i < tokens.len() {
        let is = |k: usize, c: char| matches!(tokens.get(k), Some((Token::Punct(p), _)) if *p == c);
        let word = |k: usize| match tokens.get(k) {
            Some((Token::Ident(w), _)) => Some(w.as_str()),
            _ => None,
        };
        if is(i, '#') && is(i + 1, '[') {
            let close = match word(i + 2) {
                Some("no_mangle") if is(i + 3, ']') => Some(i + 3),
                Some("export_name") if is(i + 3, '=') && matches!(tokens.get(i + 4), Some((Token::Str(_), _))) && is(i + 5, ']') => Some(i + 5),
                _ => None,
            };
            if let Some(close) = close {
                let (body, end) = (tokens[i + 2].1.start, tokens[close - 1].1.end);
                out.extend(&chars[copied..body]);
                out.push_str("unsafe(");
                out.extend(&chars[body..end]);
                out.push(')');
                copied = end;
                i = close;
            }
        }
        i += 1;
    }
    out.extend(&chars[copied..]);
    out
}

/// An archive of `object` alone, as [`seal`] takes it.
pub fn archive_of(object: &[u8]) -> Vec<u8> {
    ar::archive("danger.o", object, &[])
}

/// The one object of the archive at `path`, as [`seal`] leaves it.
pub fn sole_object(path: &Path) -> Result<Vec<u8>, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    match ar::members(&bytes)?.as_slice() {
        [one] => Ok(one.to_vec()),
        many => Err(format!("{} holds {} objects, not one", path.display(), many.len())),
    }
}

/// The symbols, defined or not, that the exports of the sealed ELF `object` reach: those that a link
/// which drops every section nothing reaches (`ld -shared --gc-sections`, whose roots are the global
/// symbols) keeps. `rustc` is the compiler whose toolchain's linker is used.
pub fn reached_symbols(object: &Path, rustc: &Path) -> Result<BTreeSet<String>, String> {
    reached_from_symbol(object, None, rustc)
}

/// The symbols reachable from `entry` alone (or from every global symbol when `entry` is `None`).
pub fn reached_from_symbol(object: &Path, entry: Option<&str>, rustc: &Path) -> Result<BTreeSet<String>, String> {
    let tools = Tools::find(rustc)?;
    let pid = std::process::id();
    let linked = object.with_extension(format!("{pid}.gc.so"));
    let script = entry.map(|_| object.with_extension(format!("{pid}.gc.ver")));
    if let (Some(sym), Some(path)) = (entry, &script) {
        std::fs::write(path, format!("{{ global: {sym}; local: *; }};\n"))
            .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
    let mut ld = Command::new(&tools.ld.0);
    ld.args(&tools.ld.1).args(["-shared", "--gc-sections"]);
    if let Some(path) = &script {
        ld.arg(format!("--version-script={}", path.display()));
    }
    ld.arg("-o").arg(&linked).arg(object);
    let result = run(ld, "reachability link").and_then(|_| {
        let bytes = std::fs::read(&linked).map_err(|e| format!("cannot read {}: {e}", linked.display()))?;
        Ok(elf::symbols(&bytes)?.symbols.into_iter().filter(|s| !s.name.is_empty()).map(|s| s.name).collect())
    });
    let _ = std::fs::remove_file(&linked);
    if let Some(path) = script {
        let _ = std::fs::remove_file(&path);
    }
    result
}

/// The bytes of the section `name` in the first object of the archive at `path` that has it.
pub fn archived_section(path: &Path, name: &str) -> Result<Option<Vec<u8>>, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    for object in ar::members(&bytes)? {
        if let Some(found) = elf::section(object, name)? {
            return Ok(Some(found.to_vec()));
        }
    }
    Ok(None)
}

#[derive(Debug, PartialEq)]
enum Token {
    Ident(String),
    Str(String),
    Punct(char),
}

/// Rust's tokens, enough to find attributes and item names: comments are dropped, and string and
/// character literals are single tokens, so that neither can be mistaken for an attribute.
fn rust_tokens(source: &str) -> Vec<Token> {
    spanned_tokens(&source.chars().collect::<Vec<_>>()).into_iter().map(|(token, _)| token).collect()
}

/// [`rust_tokens`], each with the chars it spans.
fn spanned_tokens(chars: &[char]) -> Vec<(Token, std::ops::Range<usize>)> {
    let mut tokens = Vec::new();
    let mut i = 0;
    let at = |i: usize| chars.get(i).copied().unwrap_or('\0');
    while i < chars.len() {
        let c = chars[i];
        let start = i;
        if c.is_whitespace() {
            i += 1;
        } else if c == '/' && at(i + 1) == '/' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else if c == '/' && at(i + 1) == '*' {
            let mut depth = 0;
            while i < chars.len() {
                if chars[i] == '/' && at(i + 1) == '*' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '*' && at(i + 1) == '/' {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
        } else if let Some((end, text)) = raw_string(chars, i) {
            i = end;
            tokens.push((Token::Str(text), start..i));
        } else if c == '"' || (c == 'b' || c == 'c') && at(i + 1) == '"' {
            let mut j = if c == '"' { i + 1 } else { i + 2 };
            let mut text = String::new();
            while j < chars.len() && chars[j] != '"' {
                if chars[j] == '\\' {
                    j += 1;
                }
                if let Some(&ch) = chars.get(j) {
                    text.push(ch);
                }
                j += 1;
            }
            i = j + 1;
            tokens.push((Token::Str(text), start..i));
        } else if c == '\'' {
            // A character literal (`'a'`, `'\n'`, `'\u{1F600}'`) or a lifetime (`'a`).
            if at(i + 1) == '\\' {
                let mut j = i + 2;
                while j < chars.len() && chars[j] != '\'' {
                    j += 1;
                }
                i = j + 1;
            } else if at(i + 2) == '\'' {
                i += 3;
            } else {
                i += 1;
                while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                    i += 1;
                }
            }
        } else if c.is_alphanumeric() || c == '_' {
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let mut word: String = chars[start..i].iter().collect();
            // `r#name`, a raw identifier, is the symbol `name`.
            if word == "r" && at(i) == '#' && (at(i + 1).is_alphabetic() || at(i + 1) == '_') {
                let start = i + 1;
                i = start;
                while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                    i += 1;
                }
                word = chars[start..i].iter().collect();
            }
            tokens.push((Token::Ident(word), start..i));
        } else {
            i += 1;
            tokens.push((Token::Punct(c), start..i));
        }
    }
    tokens
}

/// `r"..."`, `r#"..."#`, `br#"..."#` and `cr"..."` at `i`: where it ends, and its text.
fn raw_string(chars: &[char], i: usize) -> Option<(usize, String)> {
    let mut j = i;
    if matches!(chars.get(j), Some('b' | 'c')) {
        j += 1;
    }
    if chars.get(j) != Some(&'r') {
        return None;
    }
    j += 1;
    let mut hashes = 0;
    while chars.get(j) == Some(&'#') {
        hashes += 1;
        j += 1;
    }
    if chars.get(j) != Some(&'"') {
        return None;
    }
    let start = j + 1;
    let mut k = start;
    while k < chars.len() {
        if chars[k] == '"' && (1..=hashes).all(|h| chars.get(k + h) == Some(&'#')) {
            return Some((k + 1 + hashes, chars[start..k].iter().collect()));
        }
        k += 1;
    }
    Some((chars.len(), chars[start..].iter().collect()))
}

enum Exported {
    /// `#[no_mangle]`: the symbol is the item's name.
    Item,
    /// `#[export_name = "x"]`.
    Named(String),
}

/// The attribute that starts at `i` (`#[..]` or `#![..]`): where it ends, and what it exports.
fn attribute(tokens: &[Token], i: usize) -> Option<(usize, Option<Exported>)> {
    if tokens.get(i) != Some(&Token::Punct('#')) {
        return None;
    }
    let mut open = i + 1;
    if tokens.get(open) == Some(&Token::Punct('!')) {
        open += 1;
    }
    if tokens.get(open) != Some(&Token::Punct('[')) {
        return None;
    }
    let mut depth = 0;
    let mut end = open;
    while end < tokens.len() {
        match tokens[end] {
            Token::Punct('[' | '(' | '{') => depth += 1,
            Token::Punct(']' | ')' | '}') => {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            _ => {}
        }
        end += 1;
    }
    let mut body = &tokens[open + 1..end.min(tokens.len())];
    // `unsafe(no_mangle)` and `unsafe(export_name = "x")`, as edition 2024 writes them.
    if let [Token::Ident(u), Token::Punct('('), inner @ .., Token::Punct(')')] = body {
        if u == "unsafe" {
            body = inner;
        }
    }
    let exported = match body {
        [Token::Ident(name)] if name == "no_mangle" => Some(Exported::Item),
        [Token::Ident(name), Token::Punct('='), Token::Str(symbol)] if name == "export_name" => Some(Exported::Named(symbol.clone())),
        _ => None,
    };
    Some((end + 1, exported))
}

/// The name of the function or static that starts at `i`, after any more attributes and qualifiers.
fn item_name(tokens: &[Token], mut i: usize) -> Option<String> {
    loop {
        if let Some((end, _)) = attribute(tokens, i) {
            i = end;
            continue;
        }
        match tokens.get(i)? {
            Token::Ident(word) if word == "fn" || word == "static" => {
                i += 1;
                if tokens.get(i) == Some(&Token::Ident("mut".into())) {
                    i += 1;
                }
                return match tokens.get(i)? {
                    Token::Ident(name) => Some(name.clone()),
                    _ => None,
                };
            }
            Token::Ident(word) if ["pub", "unsafe", "extern", "const", "async", "safe", "crate", "super", "self", "in"].contains(&word.as_str()) => i += 1,
            // `pub(crate)`, `pub(in path)`, and the ABI string of `extern "C"`.
            Token::Punct('(' | ')' | ':') | Token::Str(_) => i += 1,
            _ => return None,
        }
    }
}

/// Discovers exported C symbols from the root crate objects inside `archive`, combining
/// `source_exports` with non-mangled global definitions living alongside `entry_symbol`
/// (so `#[no_mangle]` / `#[export_name]` items produced by macros are sealed as exports).
pub fn discover_exports(archive: &Path, entry_symbol: &str, source_exports: &[String]) -> Result<Vec<String>, String> {
    let raw = std::fs::read(archive).map_err(|e| format!("cannot read {}: {e}", archive.display()))?;
    let members = ar::named_members(&raw)?;
    let mut per_member: Vec<(String, Vec<String>)> = Vec::with_capacity(members.len());
    let mut root_prefixes: BTreeSet<String> = BTreeSet::new();
    let mut root_indices: BTreeSet<usize> = BTreeSet::new();
    for (name, bytes) in members {
        let syms: Vec<String> = if bytes.get(..4) == Some(b"\x7fELF") {
            elf::symbols(bytes)?
                .symbols
                .into_iter()
                .filter(|s| s.defined && s.bind != elf::LOCAL && s.visibility == elf::DEFAULT)
                .map(|s| s.name)
                .collect()
        } else if macho::is_macho64(bytes) {
            macho::symbols(bytes)?
                .symbols
                .into_iter()
                .filter(|s| s.defined && s.external && !s.private_ext)
                .map(|s| macho::c_name(&s.name).to_owned())
                .collect()
        } else {
            Vec::new()
        };
        if syms.iter().any(|s| s == entry_symbol) {
            let idx = per_member.len();
            if let Some(pos) = name.find("-cgu.") {
                root_prefixes.insert(name[..pos + "-cgu.".len()].to_owned());
            } else {
                root_indices.insert(idx);
            }
        }
        per_member.push((name, syms));
    }
    let mut out: BTreeSet<String> = source_exports.iter().cloned().collect();
    for (idx, (name, syms)) in per_member.into_iter().enumerate() {
        let is_root = root_indices.contains(&idx) || root_prefixes.iter().any(|p| name.starts_with(p));
        if !is_root {
            continue;
        }
        for sym in syms {
            if is_user_export(&sym) {
                out.insert(sym);
            }
        }
    }
    Ok(out.into_iter().collect())
}

fn is_user_export(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with("_ZN")
        && !name.starts_with("_R")
        && !name.starts_with("__rustc")
        && !name.starts_with("__rust_")
        && !name.starts_with("rust_")
        && !name.starts_with("DW.ref.")
        && !name.starts_with(".L")
        && !name.starts_with("_GLOBAL_")
        && !name.starts_with("__dg_")
        && !name.starts_with("anon.")
        && !name.contains(".llvm.")
        && name != "main"
}

/// Seals the static library at `archive`, as the module says: afterwards its one object defines, as
/// global symbols, exactly those of `exports` that the program defines, which this returns. `rustc` is
/// the compiler whose toolchain's linker and objcopy are used.
pub fn seal(archive: &Path, exports: &[String], rustc: &Path) -> Result<Vec<String>, String> {
    let raw = std::fs::read(archive).map_err(|e| format!("cannot read {}: {e}", archive.display()))?;
    let members = ar::members(&raw)?;
    let is_macho = members.iter().any(|m| macho::is_macho64(m));
    let is_elf = members.iter().any(|m| m.get(..4) == Some(b"\x7fELF"));
    if !is_elf && !is_macho {
        return Err("--lib seals ELF and Mach-O static libraries only for now".into());
    }
    let dir = archive.parent().unwrap_or(Path::new("."));
    let base = archive.file_name().and_then(|n| n.to_str()).unwrap_or("lib.a");
    let pid = std::process::id();
    let linked = dir.join(format!(".{base}.{pid}.linked.o"));
    let sealed = dir.join(format!(".{base}.{pid}.sealed.o"));
    let keep = dir.join(format!(".{base}.{pid}.keep"));
    let written = dir.join(format!(".{base}.{pid}.a"));
    let result = if is_macho {
        seal_macho(&members, archive, exports, &sealed, &keep, &written)
    } else {
        let tools = Tools::find(rustc)?;
        seal_with(&tools, archive, exports, &linked, &sealed, &keep, &written)
    };
    for temp in [&linked, &sealed, &keep, &written] {
        let _ = std::fs::remove_file(temp);
    }
    result
}

fn seal_macho(members: &[&[u8]], archive: &Path, exports: &[String], sealed: &Path, keep: &Path, written: &Path) -> Result<Vec<String>, String> {
    let mut arch: Option<&'static str> = None;
    let mut platform: Option<(&'static str, String, String)> = None;
    let mut defined: BTreeSet<String> = BTreeSet::new();
    for member in members {
        if !macho::is_macho64(member) {
            continue;
        }
        let obj = macho::symbols(member)?;
        if arch.is_none() {
            arch = Some(obj.arch);
        }
        if platform.is_none() {
            platform = obj.platform;
        }
        for sym in obj.symbols {
            if sym.defined && sym.external {
                defined.insert(macho::c_name(&sym.name).to_owned());
            }
        }
    }
    let arch = arch.ok_or_else(|| format!("{} contains no 64-bit Mach-O objects", archive.display()))?;
    let (plat, minos, sdk) = platform.unwrap_or_else(|| {
        let ver = if arch == "arm64" { "11.0" } else { "10.15" };
        ("macos", ver.to_owned(), ver.to_owned())
    });
    let exports: Vec<String> = exports.iter().filter(|e| defined.contains(e.as_str())).cloned().collect();
    if exports.is_empty() {
        return Err(format!("sealing {} found none of the expected exports in the archive", archive.display()));
    }
    let keep_text: String = exports.iter().map(|e| format!("_{e}\n")).collect();
    std::fs::write(keep, &keep_text).map_err(|e| format!("cannot write {}: {e}", keep.display()))?;
    let ld_bin = if Path::new("/usr/bin/ld").is_file() { Path::new("/usr/bin/ld") } else { Path::new("ld") };
    let mut ld = Command::new(ld_bin);
    ld.args(["-r", "-arch", arch, "-platform_version", plat, &minos, &sdk, "-exported_symbols_list"])
        .arg(keep);
    for name in &exports {
        ld.arg("-u").arg(format!("_{name}"));
    }
    ld.arg(archive).arg("-o").arg(sealed);
    run(ld, "Mach-O partial link")?;
    let object = std::fs::read(sealed).map_err(|e| format!("cannot read {}: {e}", sealed.display()))?;
    let after = macho::symbols(&object)?;
    let global: BTreeSet<&str> = after.symbols.iter().filter(|s| s.defined && s.external).map(|s| macho::c_name(&s.name)).collect();
    let wanted: BTreeSet<&str> = exports.iter().map(String::as_str).collect();
    if global != wanted {
        let extra: Vec<&&str> = global.difference(&wanted).take(8).collect();
        let missing: Vec<&&str> = wanted.difference(&global).collect();
        return Err(format!(
            "sealing {} left the wrong global symbols: {} more than the exports ({extra:?}), {} missing ({missing:?})",
            archive.display(),
            global.len().saturating_sub(wanted.len()),
            missing.len()
        ));
    }
    let libtool = if Path::new("/usr/bin/libtool").is_file() { Some(Path::new("/usr/bin/libtool")) } else { None };
    if let Some(libtool) = libtool {
        let mut cmd = Command::new(libtool);
        cmd.args(["-static", "-o"]).arg(written).arg(sealed);
        run(cmd, "libtool archive")?;
    } else {
        let mut cmd = Command::new("ar");
        cmd.args(["rcs"]).arg(written).arg(sealed);
        run(cmd, "ar archive")?;
    }
    std::fs::rename(written, archive).map_err(|e| format!("cannot replace {}: {e}", archive.display()))?;
    Ok(exports)
}

fn seal_with(tools: &Tools, archive: &Path, exports: &[String], linked: &Path, sealed: &Path, keep: &Path, written: &Path) -> Result<Vec<String>, String> {
    // A name of the source that the program does not define (an item that a `cfg` left out) is not
    // asked for again, or the partial link would leave it as an undefined reference of the library.
    tools.partial_link(archive, exports, linked)?;
    let first = elf::symbols(&std::fs::read(linked).map_err(|e| format!("cannot read {}: {e}", linked.display()))?)?;
    let defined: BTreeSet<&str> = first.symbols.iter().filter(|s| s.defined && s.bind != elf::LOCAL).map(|s| s.name.as_str()).collect();
    let exports: Vec<String> = exports.iter().filter(|e| defined.contains(e.as_str())).cloned().collect();
    if exports.len() != defined.len() || first.symbols.iter().any(|s| !s.defined && exports.contains(&s.name)) {
        tools.partial_link(archive, &exports, linked)?;
    }
    std::fs::write(keep, exports.iter().map(|e| format!("{e}\n")).collect::<String>()).map_err(|e| format!("cannot write {}: {e}", keep.display()))?;
    tools.localize(linked, keep, sealed)?;
    let object = std::fs::read(sealed).map_err(|e| format!("cannot read {}: {e}", sealed.display()))?;
    let after = elf::symbols(&object)?;
    let global: BTreeSet<&str> = after.symbols.iter().filter(|s| s.defined && s.bind != elf::LOCAL).map(|s| s.name.as_str()).collect();
    let wanted: BTreeSet<&str> = exports.iter().map(String::as_str).collect();
    if global != wanted {
        let extra: Vec<&&str> = global.difference(&wanted).take(8).collect();
        let missing: Vec<&&str> = wanted.difference(&global).collect();
        return Err(format!(
            "sealing {} left the wrong global symbols: {} more than the exports ({extra:?}), {} missing ({missing:?})",
            archive.display(),
            global.len().saturating_sub(wanted.len()),
            missing.len()
        ));
    }
    if after.groups > 0 {
        return Err(format!("sealing {} left {} section groups", archive.display(), after.groups));
    }
    std::fs::write(written, ar::archive("danger.o", &object, &exports)).map_err(|e| format!("cannot write {}: {e}", written.display()))?;
    std::fs::rename(written, archive).map_err(|e| format!("cannot replace {}: {e}", archive.display()))?;
    Ok(exports)
}

struct Tools {
    /// The linker and the arguments that make it GNU `ld`.
    ld: (PathBuf, Vec<&'static str>),
    objcopy: PathBuf,
    /// The directory of the toolchain's `libLLVM`, which `rust-objcopy` loads.
    llvm_lib: Option<PathBuf>,
}

impl Tools {
    fn find(rustc: &Path) -> Result<Tools, String> {
        let exe = std::env::consts::EXE_SUFFIX;
        let ask = |args: &[&str]| -> Option<String> {
            let out = Command::new(rustc).args(args).output().ok().filter(|o| o.status.success())?;
            String::from_utf8(out.stdout).ok()
        };
        let sysroot = ask(&["--print", "sysroot"]).map(|s| PathBuf::from(s.trim()));
        let host = ask(&["-vV"]).and_then(|v| v.lines().find_map(|l| l.strip_prefix("host: ").map(str::to_owned)));
        let bin = sysroot.as_ref().zip(host.as_ref()).map(|(root, host)| root.join("lib/rustlib").join(host).join("bin"));
        let on_path = |name: &str| -> Option<PathBuf> {
            let path = std::env::var_os("PATH")?;
            std::env::split_paths(&path).map(|dir| dir.join(format!("{name}{exe}"))).find(|p| p.is_file())
        };
        let lld = bin.as_ref().map(|b| b.join(format!("rust-lld{exe}"))).filter(|p| p.is_file());
        let ld = match lld {
            Some(lld) => (lld, vec!["-flavor", "gnu"]),
            None => match on_path("ld.lld").or_else(|| on_path("ld")) {
                Some(ld) => (ld, vec![]),
                None => return Err("--lib needs a linker for its partial link: rust-lld of the Rust toolchain, ld.lld or ld".into()),
            },
        };
        let own = bin.as_ref().map(|b| b.join(format!("rust-objcopy{exe}"))).filter(|p| p.is_file());
        let (objcopy, llvm_lib) = match own {
            Some(objcopy) => (objcopy, sysroot.map(|r| r.join("lib"))),
            None => match on_path("llvm-objcopy").or_else(|| on_path("objcopy")) {
                Some(objcopy) => (objcopy, None),
                None => return Err("--lib needs objcopy: rust-objcopy of the Rust toolchain, llvm-objcopy or objcopy".into()),
            },
        };
        Ok(Tools { ld, objcopy, llvm_lib })
    }

    fn partial_link(&self, archive: &Path, exports: &[String], output: &Path) -> Result<(), String> {
        let mut ld = Command::new(&self.ld.0);
        ld.args(&self.ld.1).arg("-r");
        for name in exports {
            ld.arg("-u").arg(name);
        }
        ld.arg(archive).arg("-o").arg(output);
        run(ld, "partial link")
    }

    fn localize(&self, input: &Path, keep: &Path, output: &Path) -> Result<(), String> {
        let mut objcopy = Command::new(&self.objcopy);
        if let Some(lib) = &self.llvm_lib {
            let var = if cfg!(target_os = "macos") { "DYLD_LIBRARY_PATH" } else { "LD_LIBRARY_PATH" };
            let mut paths = vec![lib.clone()];
            paths.extend(std::env::var_os(var).iter().flat_map(std::env::split_paths));
            objcopy.env(var, std::env::join_paths(paths).map_err(|e| e.to_string())?);
        }
        objcopy.arg(format!("--keep-global-symbols={}", keep.display()));
        for section in [".group", ".llvmbc", ".llvmcmd"] {
            objcopy.arg(format!("--remove-section={section}"));
        }
        objcopy.arg(input).arg(output);
        run(objcopy, "objcopy")
    }
}

fn run(mut command: Command, what: &str) -> Result<(), String> {
    let out = command.output().map_err(|e| format!("cannot run {:?} for the {what}: {e}", command.get_program()))?;
    if out.status.success() {
        return Ok(());
    }
    Err(format!("the {what} of the static library failed ({:?}):\n{}", command.get_program(), String::from_utf8_lossy(&out.stderr)))
}

/// What sealing needs of an ELF relocatable object: its symbols, and how many section groups it has.
pub mod elf {
    pub const LOCAL: u8 = 0;
    pub const DEFAULT: u8 = 0;

    pub struct Symbol {
        pub name: String,
        pub bind: u8,
        pub visibility: u8,
        pub defined: bool,
    }

    pub struct Object {
        pub symbols: Vec<Symbol>,
        pub groups: usize,
    }

    const SHT_SYMTAB: u32 = 2;
    const SHT_GROUP: u32 = 17;

    /// The symbols of a 64-bit little-endian ELF object (x86_64, AArch64 and RISC-V).
    pub fn symbols(bytes: &[u8]) -> Result<Object, String> {
        if bytes.get(..4) != Some(b"\x7fELF") {
            return Err("--lib seals ELF static libraries only".into());
        }
        if bytes.get(4) != Some(&2) || bytes.get(5) != Some(&1) {
            return Err("--lib seals 64-bit little-endian ELF objects only".into());
        }
        let u16_at = |o: usize| -> Result<u64, String> { bytes.get(o..o + 2).map(|b| u16::from_le_bytes([b[0], b[1]]) as u64).ok_or_else(truncated) };
        let u32_at = |o: usize| -> Result<u64, String> { bytes.get(o..o + 4).map(|b| u32::from_le_bytes(b.try_into().unwrap()) as u64).ok_or_else(truncated) };
        let u64_at = |o: usize| -> Result<u64, String> { bytes.get(o..o + 8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).ok_or_else(truncated) };
        let shoff = u64_at(0x28)? as usize;
        let shentsize = u16_at(0x3a)? as usize;
        let mut shnum = u16_at(0x3c)? as usize;
        // With 0xff00 sections or more, the count is the size of section 0.
        if shnum == 0 && shoff != 0 {
            shnum = u64_at(shoff + 32)? as usize;
        }
        let section = |i: usize| shoff + i * shentsize;
        let mut symbols = Vec::new();
        let mut groups = 0;
        for i in 0..shnum {
            let sh = section(i);
            let kind = u32_at(sh + 4)? as u32;
            if kind == SHT_GROUP {
                groups += 1;
            }
            if kind != SHT_SYMTAB {
                continue;
            }
            let (offset, size, link, entsize) = (u64_at(sh + 24)? as usize, u64_at(sh + 32)? as usize, u32_at(sh + 40)? as usize, u64_at(sh + 56)? as usize);
            let strtab = section(link);
            let (str_off, str_size) = (u64_at(strtab + 24)? as usize, u64_at(strtab + 32)? as usize);
            let names = bytes.get(str_off..str_off + str_size).ok_or_else(truncated)?;
            for s in (offset..offset + size).step_by(entsize.max(24)).skip(1) {
                let name_at = u32_at(s)? as usize;
                let name = names.get(name_at..).and_then(|n| n.split(|b| *b == 0).next()).ok_or_else(truncated)?;
                let info = *bytes.get(s + 4).ok_or_else(truncated)?;
                let other = *bytes.get(s + 5).ok_or_else(truncated)?;
                let shndx = u16_at(s + 6)?;
                symbols.push(Symbol {
                    name: String::from_utf8_lossy(name).into_owned(),
                    bind: info >> 4,
                    visibility: other & 0x3,
                    defined: shndx != 0,
                });
            }
        }
        Ok(Object { symbols, groups })
    }

    /// The contents of the section `name`, if the object has one.
    pub fn section<'a>(bytes: &'a [u8], name: &str) -> Result<Option<&'a [u8]>, String> {
        if bytes.get(..4) != Some(b"\x7fELF") || bytes.get(4) != Some(&2) || bytes.get(5) != Some(&1) {
            return Err("not a 64-bit little-endian ELF object".into());
        }
        let u16_at = |o: usize| -> Result<usize, String> { bytes.get(o..o + 2).map(|b| u16::from_le_bytes([b[0], b[1]]) as usize).ok_or_else(truncated) };
        let u32_at = |o: usize| -> Result<usize, String> { bytes.get(o..o + 4).map(|b| u32::from_le_bytes(b.try_into().unwrap()) as usize).ok_or_else(truncated) };
        let u64_at = |o: usize| -> Result<usize, String> { bytes.get(o..o + 8).map(|b| u64::from_le_bytes(b.try_into().unwrap()) as usize).ok_or_else(truncated) };
        let (shoff, shentsize, shnum, names_index) = (u64_at(0x28)?, u16_at(0x3a)?, u16_at(0x3c)?, u16_at(0x3e)?);
        let header = |i: usize| shoff + i * shentsize;
        let names_at = u64_at(header(names_index) + 24)?;
        for i in 0..shnum {
            let sh = header(i);
            let at = names_at + u32_at(sh)?;
            let found = bytes.get(at..).and_then(|n| n.split(|b| *b == 0).next()).ok_or_else(truncated)?;
            if found == name.as_bytes() {
                let (offset, size) = (u64_at(sh + 24)?, u64_at(sh + 32)?);
                return bytes.get(offset..offset + size).map(Some).ok_or_else(truncated);
            }
        }
        Ok(None)
    }

    fn truncated() -> String {
        "a truncated ELF object".into()
    }
}

/// What sealing needs of a 64-bit little-endian Mach-O relocatable object: its arch, platform
/// version, and symbol table.
pub mod macho {
    const MH_MAGIC_64: u32 = 0xFEED_FACF;
    const CPU_TYPE_X86_64: u32 = 0x0100_0007;
    const CPU_TYPE_ARM64: u32 = 0x0100_000C;
    const LC_SYMTAB: u32 = 0x02;
    const LC_VERSION_MIN_MACOSX: u32 = 0x24;
    const LC_BUILD_VERSION: u32 = 0x32;
    const N_STAB: u8 = 0xE0;
    const N_PEXT: u8 = 0x10;
    const N_TYPE: u8 = 0x0E;
    const N_EXT: u8 = 0x01;

    pub struct Symbol {
        pub name: String,
        pub external: bool,
        pub private_ext: bool,
        pub defined: bool,
    }

    pub struct Object {
        pub arch: &'static str,
        pub platform: Option<(&'static str, String, String)>,
        pub symbols: Vec<Symbol>,
    }

    pub fn is_macho64(bytes: &[u8]) -> bool {
        bytes.get(..4) == Some(&MH_MAGIC_64.to_le_bytes())
    }

    /// Strips the leading Mach-O C symbol underscore, if present.
    pub fn c_name(sym: &str) -> &str {
        sym.strip_prefix('_').unwrap_or(sym)
    }

    fn fmt_version(v: u32) -> String {
        let major = v >> 16;
        let minor = (v >> 8) & 0xFF;
        let patch = v & 0xFF;
        if patch == 0 {
            format!("{major}.{minor}")
        } else {
            format!("{major}.{minor}.{patch}")
        }
    }

    pub fn symbols(bytes: &[u8]) -> Result<Object, String> {
        if !is_macho64(bytes) {
            return Err("not a 64-bit little-endian Mach-O object".into());
        }
        let u32_at = |o: usize| -> Result<u32, String> {
            bytes.get(o..o + 4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).ok_or_else(truncated)
        };
        let cputype = u32_at(4)?;
        let arch = match cputype {
            CPU_TYPE_ARM64 => "arm64",
            CPU_TYPE_X86_64 => "x86_64",
            other => return Err(format!("unsupported Mach-O CPU type {other:#x}")),
        };
        let ncmds = u32_at(16)? as usize;
        let mut cursor = 32usize;
        let mut platform = None;
        let mut symbols = Vec::new();
        for _ in 0..ncmds {
            let cmd = u32_at(cursor)?;
            let cmdsize = u32_at(cursor + 4)? as usize;
            if cmdsize < 8 || cursor + cmdsize > bytes.len() {
                return Err(truncated());
            }
            if cmd == LC_BUILD_VERSION && cmdsize >= 24 {
                let plat = match u32_at(cursor + 8)? {
                    1 => "macos",
                    2 => "ios",
                    3 => "tvos",
                    4 => "watchos",
                    7 => "ios-simulator",
                    8 => "tvos-simulator",
                    9 => "watchos-simulator",
                    _ => "macos",
                };
                let minos = fmt_version(u32_at(cursor + 12)?);
                let sdk_raw = u32_at(cursor + 16)?;
                let sdk = if sdk_raw == 0 { minos.clone() } else { fmt_version(sdk_raw) };
                platform = Some((plat, minos, sdk));
            } else if cmd == LC_VERSION_MIN_MACOSX && cmdsize >= 16 && platform.is_none() {
                let minos = fmt_version(u32_at(cursor + 8)?);
                let sdk_raw = u32_at(cursor + 12)?;
                let sdk = if sdk_raw == 0 { minos.clone() } else { fmt_version(sdk_raw) };
                platform = Some(("macos", minos, sdk));
            } else if cmd == LC_SYMTAB && cmdsize >= 24 {
                let symoff = u32_at(cursor + 8)? as usize;
                let nsyms = u32_at(cursor + 12)? as usize;
                let stroff = u32_at(cursor + 16)? as usize;
                let strsize = u32_at(cursor + 20)? as usize;
                let strtab = bytes.get(stroff..stroff + strsize).ok_or_else(truncated)?;
                for i in 0..nsyms {
                    let entry = symoff + i * 16;
                    let n_strx = u32_at(entry)? as usize;
                    let n_type = *bytes.get(entry + 4).ok_or_else(truncated)?;
                    if (n_type & N_STAB) != 0 {
                        continue;
                    }
                    let name = strtab.get(n_strx..).and_then(|s| s.split(|b| *b == 0).next()).ok_or_else(truncated)?;
                    symbols.push(Symbol {
                        name: String::from_utf8_lossy(name).into_owned(),
                        external: (n_type & N_EXT) != 0,
                        private_ext: (n_type & N_PEXT) != 0,
                        defined: (n_type & N_TYPE) != 0,
                    });
                }
            }
            cursor += cmdsize;
        }
        Ok(Object { arch, platform, symbols })
    }

    fn truncated() -> String {
        "a truncated Mach-O object".into()
    }
}

/// A System V (GNU) or BSD archive reader, plus a System V single-object writer.
mod ar {
    fn header(out: &mut Vec<u8>, name: &str, size: usize) {
        out.extend(format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{size:<10}`\n", 0, 0, 0, 644).as_bytes());
    }

    /// The named members of an archive, skipping symbol indices and the GNU long-name table.
    pub fn named_members(bytes: &[u8]) -> Result<Vec<(String, &[u8])>, String> {
        let mut at = 8;
        if bytes.get(..at) != Some(b"!<arch>\n") {
            return Err("not an archive".into());
        }
        let mut long_names: &[u8] = &[];
        let mut found = Vec::new();
        while at + 60 <= bytes.len() {
            let head = &bytes[at..at + 60];
            let size: usize = std::str::from_utf8(&head[48..58]).ok().and_then(|s| s.trim().parse().ok()).ok_or("an archive member without a size")?;
            let body = bytes.get(at + 60..at + 60 + size).ok_or("a truncated archive")?;
            if &head[..2] == b"//" {
                long_names = body;
            } else if head.starts_with(b"#1/") {
                let name_len: usize = std::str::from_utf8(&head[3..16]).ok().and_then(|s| s.trim().parse().ok()).ok_or("a BSD archive member without a name length")?;
                let name_raw = body.get(..name_len).ok_or("a truncated BSD archive member name")?;
                let name_end = name_raw.iter().position(|&b| b == 0).unwrap_or(name_raw.len());
                let name = String::from_utf8_lossy(&name_raw[..name_end]).into_owned();
                if !name.starts_with("__.SYMDEF") {
                    found.push((name, body.get(name_len..).ok_or("a truncated BSD archive member")?));
                }
            } else if &head[..2] != b"/ " && !head.starts_with(b"__.SYMDEF") {
                let raw_name = std::str::from_utf8(&head[..16]).unwrap_or("").trim();
                let name = if let Some(off_s) = raw_name.strip_prefix('/') {
                    if let Ok(off) = off_s.trim().parse::<usize>() {
                        let tail = long_names.get(off..).unwrap_or(&[]);
                        let end = tail.iter().position(|&b| b == b'/' || b == b'\n').unwrap_or(tail.len());
                        String::from_utf8_lossy(&tail[..end]).into_owned()
                    } else {
                        raw_name.to_owned()
                    }
                } else {
                    raw_name.trim_end_matches('/').to_owned()
                };
                if !name.starts_with("__.SYMDEF") {
                    found.push((name, body));
                }
            }
            at += 60 + size + size % 2;
        }
        Ok(found)
    }

    /// The members of an archive, the index and the name table left out.
    pub fn members(bytes: &[u8]) -> Result<Vec<&[u8]>, String> {
        Ok(named_members(bytes)?.into_iter().map(|(_, body)| body).collect())
    }

    pub fn archive(member: &str, object: &[u8], symbols: &[String]) -> Vec<u8> {
        let mut index = Vec::new();
        let names: usize = symbols.iter().map(|s| s.len() + 1).sum();
        let index_size = 4 + 4 * symbols.len() + names;
        let padded = index_size + index_size % 2;
        let member_at = (8 + 60 + padded) as u32;
        index.extend((symbols.len() as u32).to_be_bytes());
        for _ in symbols {
            index.extend(member_at.to_be_bytes());
        }
        for s in symbols {
            index.extend(s.as_bytes());
            index.push(0);
        }
        let mut out = b"!<arch>\n".to_vec();
        header(&mut out, "/", index_size);
        out.extend(&index);
        if index_size % 2 == 1 {
            out.push(b'\n');
        }
        header(&mut out, &format!("{member}/"), object.len());
        out.extend(object);
        if object.len() % 2 == 1 {
            out.push(b'\n');
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exports_are_written_unsafe_outside_comments_and_strings() {
        let source = "#[no_mangle]\npub extern \"C\" fn a() {}\n#[ export_name = \"b_c\" ] pub extern \"C\" fn b() {}\n\
            #[unsafe(no_mangle)] pub extern \"C\" fn c() {}\n// #[no_mangle]\nconst S: &str = \"#[no_mangle]\";\n#[inline] fn d() {}\n";
        let written = unsafe_exports(source);
        assert_eq!(
            written,
            "#[unsafe(no_mangle)]\npub extern \"C\" fn a() {}\n#[ unsafe(export_name = \"b_c\") ] pub extern \"C\" fn b() {}\n\
            #[unsafe(no_mangle)] pub extern \"C\" fn c() {}\n// #[no_mangle]\nconst S: &str = \"#[no_mangle]\";\n#[inline] fn d() {}\n"
        );
        assert_eq!(exported_names(&written), exported_names(source));
        assert_eq!(unsafe_exports(&written), written);
    }

    #[test]
    fn the_exports_are_the_no_mangle_and_export_name_items() {
        let source = r##"
            // #[no_mangle] fn in_a_comment() {}
            /* #[no_mangle] fn in_a_block /* nested */ comment() {} */
            const S: &str = "#[no_mangle] fn in_a_string() {}";
            const R: &str = r#"#[no_mangle] fn in_a_raw_string() {}"#;
            const C: char = '"';
            fn lifetime<'a>(x: &'a str) -> &'a str { x }
            #[no_mangle]
            pub extern "C" fn rt_danger_start() -> i32 { 0 }
            #[unsafe(no_mangle)]
            pub(crate) unsafe extern "C" fn edition_2024() {}
            #[no_mangle]
            #[inline(never)]
            pub static mut COUNTER: u64 = 0;
            #[export_name = "renamed_symbol"]
            pub extern "C" fn rust_name() {}
            #[unsafe(export_name = "renamed_2024")]
            pub extern "C" fn other() {}
            #[no_mangle] pub extern "C" fn r#match() {}
            impl X { #[no_mangle] pub extern "C" fn in_an_impl() {} }
            #[inline] pub fn not_exported() {}
            mod m { #[no_mangle] pub extern "C" fn nested() {} }
            extern "C" { #[link_name = "host_fn"] fn imported(); }
        "##;
        assert_eq!(
            exported_names(source),
            ["COUNTER", "edition_2024", "in_an_impl", "match", "nested", "renamed_2024", "renamed_symbol", "rt_danger_start"]
        );
    }

    /// Seals a small Rust staticlib for `target` (when the toolchain has its std) and reads it back.
    fn seals_for(target: Option<&str>) {
        let rustc = Path::new("rustc");
        let Ok(out) = Command::new(rustc).args(["--print", "sysroot"]).output() else { return };
        let sysroot = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
        if let Some(target) = target {
            if !sysroot.join("lib/rustlib").join(target).join("lib").is_dir() {
                return;
            }
        }
        let dir = std::env::temp_dir().join(format!("danger-seal-{}-{}", target.unwrap_or("host"), std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let source = dir.join("sealme.rs");
        std::fs::write(&source, "#[no_mangle]\npub extern \"C\" fn sealme_danger_start() -> i32 { std::thread::spawn(|| vec![1u8; 9].len() as i32).join().unwrap() }\n#[cfg(any())]\n#[no_mangle]\npub extern \"C\" fn sealme_left_out() {}\n").unwrap();
        let archive = dir.join("libsealme.a");
        let mut compile = Command::new(rustc);
        compile.args(["--crate-type=staticlib", "-O", "--crate-name", "sealme"]).arg(&source).arg("-o").arg(&archive);
        if let Some(target) = target {
            compile.args(["--target", target]);
        }
        assert!(compile.status().unwrap().success());
        let raw = std::fs::read(&archive).unwrap();
        let names = exported_names(&std::fs::read_to_string(&source).unwrap());
        assert_eq!(names, ["sealme_danger_start", "sealme_left_out"]);
        // The item that `cfg` left out is not exported, nor left as an undefined reference.
        assert_eq!(seal(&archive, &names, rustc).unwrap(), ["sealme_danger_start"]);
        let sealed = std::fs::read(&archive).unwrap();
        assert!(sealed.len() < raw.len());
        let sealed_members = ar::members(&sealed).unwrap();
        assert_eq!(sealed_members.len(), 1);
        if macho::is_macho64(sealed_members[0]) {
            let object = macho::symbols(sealed_members[0]).unwrap();
            let global: Vec<&str> = object.symbols.iter().filter(|s| s.defined && s.external).map(|s| macho::c_name(&s.name)).collect();
            assert_eq!(global, ["sealme_danger_start"]);
            assert!(!object.symbols.iter().any(|s| macho::c_name(&s.name) == "sealme_left_out"));
            assert!(object.symbols.iter().any(|s| macho::c_name(&s.name) == "rust_eh_personality" && !s.external && s.defined));
            assert!(object.symbols.iter().any(|s| macho::c_name(&s.name) == "_Unwind_RaiseException" && !s.defined));
        } else {
            let object = elf::symbols(sealed_members[0]).unwrap();
            let global: Vec<&str> = object.symbols.iter().filter(|s| s.defined && s.bind != elf::LOCAL).map(|s| s.name.as_str()).collect();
            assert_eq!(global, ["sealme_danger_start"]);
            assert!(!object.symbols.iter().any(|s| s.name == "sealme_left_out"));
            assert!(object.symbols.iter().any(|s| s.name == "rust_eh_personality" && s.bind == elf::LOCAL && s.defined));
            assert!(object.symbols.iter().any(|s| s.name == "_Unwind_RaiseException" && !s.defined));
            assert_eq!(object.groups, 0);
        }
        for f in std::fs::read_dir(&dir).unwrap() {
            let _ = std::fs::remove_file(f.unwrap().path());
        }
        let _ = std::fs::remove_dir(&dir);
    }

    #[test]
    fn a_staticlib_is_sealed_for_the_host() {
        seals_for(None);
    }

    #[test]
    fn a_staticlib_is_sealed_for_x86_64_and_aarch64() {
        seals_for(Some("x86_64-unknown-linux-gnu"));
        seals_for(Some("aarch64-unknown-linux-gnu"));
    }

    #[test]
    fn an_archive_of_one_object_indexes_its_symbols() {
        let a = ar::archive("danger.o", b"abc", &["f".into(), "gh".into()]);
        assert!(a.starts_with(b"!<arch>\n/               "));
        // count 2, two offsets, "f\0gh\0": 4 + 8 + 5 = 17 bytes, padded to 18.
        assert_eq!(&a[8 + 48..8 + 58], b"17        ");
        let member = 8 + 60 + 18;
        assert_eq!(u32::from_be_bytes(a[68 + 4..68 + 8].try_into().unwrap()) as usize, member);
        assert!(a[member..].starts_with(b"danger.o/       "));
        assert_eq!(&a[member + 60..member + 63], b"abc");
        assert_eq!(a.len() % 2, 0);
    }
}
