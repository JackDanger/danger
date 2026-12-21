//! Procedural macros, run on the host by rustc's own code generation. Each procedural macro crate
//! is compiled by rustc as an ordinary library, its `#[proc_macro*]` attributes taken off, against
//! a `proc_macro` that is proc-macro2's pure-Rust implementation, and linked into an expander: a
//! program that reads requests on its standard input and answers each with the macro's output as
//! text. The expander needs no unstable interface of rustc's: the token stream crosses the pipe
//! as source text, and the fork reads the output as it reads any source.

use std::collections::{BTreeSet, HashMap};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use super::metadata::{Graph, Package};
use super::scripts::Output;
use super::tokens::{Kind, Tokens};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MacroKind {
    Derive,
    Attribute,
    Bang,
}

impl MacroKind {
    pub fn word(self) -> &'static str {
        match self {
            MacroKind::Derive => "derive",
            MacroKind::Attribute => "attribute",
            MacroKind::Bang => "bang",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroDef {
    pub kind: MacroKind,
    pub name: String,
    pub function: String,
    /// A derive's helper attributes.
    pub helpers: Vec<String>,
}

/// The macros a procedural macro crate's root declares, and its root without their attributes.
pub fn read_exports(text: &str) -> Result<(String, Vec<MacroDef>), String> {
    let tokens = Tokens::lex(text)?;
    let mut definitions = Vec::new();
    let mut removed = Vec::new();
    let mut index = 0;
    while index < tokens.len() {
        if !(tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'['))) {
            index = match tokens.kind(index) {
                Some(Kind::Open(_)) => tokens.partner[index] + 1,
                _ => index + 1,
            };
            continue;
        }
        let close = tokens.partner[index + 1];
        let word = tokens.spelling(index + 2);
        let kind = match word {
            "proc_macro_derive" => Some(MacroKind::Derive),
            "proc_macro_attribute" => Some(MacroKind::Attribute),
            "proc_macro" => Some(MacroKind::Bang),
            _ => None,
        };
        if let Some(kind) = kind {
            let function = function_after(&tokens, close + 1).ok_or_else(|| format!("no function follows `#[{word}]`"))?;
            let (name, helpers) = if kind == MacroKind::Derive {
                derive_arguments(&tokens, index + 3, close)?
            } else {
                (function.clone(), Vec::new())
            };
            definitions.push(MacroDef { kind, name, function, helpers });
            removed.push((tokens.list[index].start, tokens.list[close].end));
        }
        index = close + 1;
    }
    let mut rewritten = String::with_capacity(text.len());
    let mut cursor = 0;
    for (start, end) in removed {
        rewritten.push_str(&text[cursor..start]);
        cursor = end;
    }
    rewritten.push_str(&text[cursor..]);
    Ok((rewritten, definitions))
}

/// The name of the first function at or after `index`, past other attributes and qualifiers.
fn function_after(tokens: &Tokens, mut index: usize) -> Option<String> {
    while index < tokens.len() {
        match tokens.kind(index) {
            Some(Kind::Ident) if tokens.spelling(index) == "fn" => {
                return (tokens.kind(index + 1) == Some(Kind::Ident)).then(|| tokens.spelling(index + 1).trim_start_matches("r#").to_string());
            }
            Some(Kind::Open(_)) => index = tokens.partner[index] + 1,
            Some(Kind::Punct(b';')) | Some(Kind::Close(_)) => return None,
            _ => index += 1,
        }
    }
    None
}

/// `(Name, attributes(a, b))` from the tokens after `proc_macro_derive`.
fn derive_arguments(tokens: &Tokens, open: usize, close: usize) -> Result<(String, Vec<String>), String> {
    if tokens.kind(open) != Some(Kind::Open(b'(')) {
        return Err("`#[proc_macro_derive]` names no macro".to_string());
    }
    let end = tokens.partner[open];
    if end >= close || tokens.kind(open + 1) != Some(Kind::Ident) {
        return Err("`#[proc_macro_derive]` names no macro".to_string());
    }
    let name = tokens.spelling(open + 1).trim_start_matches("r#").to_string();
    let mut helpers = Vec::new();
    let mut index = open + 2;
    while index < end {
        if tokens.is_ident(index, "attributes") && tokens.kind(index + 1) == Some(Kind::Open(b'(')) {
            let inner_end = tokens.partner[index + 1];
            for at in index + 2..inner_end {
                if tokens.kind(at) == Some(Kind::Ident) {
                    helpers.push(tokens.spelling(at).trim_start_matches("r#").to_string());
                }
            }
            index = inner_end + 1;
        } else {
            index += 1;
        }
    }
    Ok((name, helpers))
}

/// A procedural macro crate, ready to expand.
pub struct MacroCrate {
    pub package: String,
    pub definitions: Vec<MacroDef>,
    pub expander: PathBuf,
}

/// A running expander.
pub struct Expander {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Expander {
    pub fn start(program: &Path) -> Result<Expander, String> {
        let mut child = Command::new(program)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("cannot start the expander {}: {e}", program.display()))?;
        let input = child.stdin.take().ok_or("the expander has no standard input")?;
        let output = BufReader::new(child.stdout.take().ok_or("the expander has no standard output")?);
        Ok(Expander { child, input, output })
    }

    /// The macro's output, or why it gave none. A request's text crosses as `KIND NAME
    /// ATTRIBUTE-BYTES ITEM-BYTES`, a newline and the two texts; the answer as `ok BYTES` or
    /// `error BYTES`, a newline and the text.
    pub fn expand(&mut self, kind: MacroKind, name: &str, attribute: &str, item: &str) -> Result<Result<String, String>, String> {
        let broken = |e: std::io::Error| format!("the expander stopped: {e}");
        write!(self.input, "{} {name} {} {}\n{attribute}{item}", kind.word(), attribute.len(), item.len()).map_err(broken)?;
        self.input.flush().map_err(broken)?;
        let mut header = String::new();
        if self.output.read_line(&mut header).map_err(broken)? == 0 {
            return Err("the expander stopped".to_string());
        }
        let (status, length) = header.trim_end().split_once(' ').ok_or("the expander answered with no length")?;
        let length: usize = length.parse().map_err(|_| "the expander answered with no length".to_string())?;
        let mut text = vec![0; length];
        self.output.read_exact(&mut text).map_err(broken)?;
        let text = String::from_utf8(text).map_err(|_| "the expander answered with text that is not UTF-8".to_string())?;
        Ok(if status == "ok" { Ok(text) } else { Err(text) })
    }
}

impl Drop for Expander {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// A short, stable name for what a host library is built from.
pub fn digest(parts: &[&str]) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for part in parts {
        for byte in part.bytes().chain([0]) {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0100_0000_01b3);
        }
    }
    format!("{hash:016x}")
}

pub fn package_env(package: &Package, crate_name: &str, dir: &Path) -> Vec<(String, String)> {
    let mut numbers = package.version.splitn(3, '.');
    let major = numbers.next().unwrap_or("0").to_string();
    let minor = numbers.next().unwrap_or("0").to_string();
    let rest = numbers.next().unwrap_or("0");
    let (patch, pre) = match rest.split_once('-') {
        Some((patch, pre)) => (patch.to_string(), pre.split('+').next().unwrap_or("").to_string()),
        None => (rest.split('+').next().unwrap_or("0").to_string(), String::new()),
    };
    vec![
        ("CARGO_PKG_NAME".to_string(), package.name.clone()),
        ("CARGO_PKG_VERSION".to_string(), package.version.clone()),
        ("CARGO_PKG_VERSION_MAJOR".to_string(), major),
        ("CARGO_PKG_VERSION_MINOR".to_string(), minor),
        ("CARGO_PKG_VERSION_PATCH".to_string(), patch),
        ("CARGO_PKG_VERSION_PRE".to_string(), pre),
        ("CARGO_PKG_AUTHORS".to_string(), package.authors.join(":")),
        ("CARGO_PKG_DESCRIPTION".to_string(), package.description.clone()),
        ("CARGO_PKG_HOMEPAGE".to_string(), package.homepage.clone()),
        ("CARGO_PKG_REPOSITORY".to_string(), package.repository.clone()),
        ("CARGO_PKG_LICENSE".to_string(), package.license.clone()),
        ("CARGO_PKG_RUST_VERSION".to_string(), package.rust_version.clone()),
        ("CARGO_CRATE_NAME".to_string(), crate_name.to_string()),
        ("CARGO_MANIFEST_DIR".to_string(), dir.display().to_string()),
    ]
}

/// Copies a package's folder, leaving out what no build reads.
pub fn copy_package(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("cannot create {}: {e}", to.display()))?;
    let entries = std::fs::read_dir(from).map_err(|e| format!("cannot read {}: {e}", from.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", from.display()))?;
        let name = entry.file_name();
        if matches!(name.to_str(), Some("target" | ".git")) {
            continue;
        }
        let path = entry.path();
        let destination = to.join(&name);
        if path.is_dir() {
            copy_package(&path, &destination)?;
        } else if path.is_file() {
            std::fs::copy(entry.path(), &destination).map_err(|e| format!("cannot copy {}: {e}", entry.path().display()))?;
        }
    }
    Ok(())
}

const SHIM: &str = "pub use proc_macro2::{Delimiter, Group, Ident, LexError, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

pub mod token_stream {
    pub use proc_macro2::token_stream::IntoIter;
}

pub fn is_available() -> bool {
    true
}
";

const EXPANDER: &str = r#"use std::io::{BufRead, Read, Write};
use std::panic;
use std::str::FromStr;
use std::sync::Mutex;

static PANIC: Mutex<String> = Mutex::new(String::new());

fn call(kind: &str, name: &str, attribute: proc_macro::TokenStream, item: proc_macro::TokenStream) -> Option<proc_macro::TokenStream> {
    let _ = &attribute;
    match (kind, name) {
{arms}        _ => None,
    }
}

fn expand(kind: &str, name: &str, attribute: &[u8], item: &[u8]) -> Result<String, String> {
    let attribute = std::str::from_utf8(attribute).map_err(|_| "the attribute's text is not UTF-8".to_string())?;
    let item = std::str::from_utf8(item).map_err(|_| "the item's text is not UTF-8".to_string())?;
    let attribute = proc_macro::TokenStream::from_str(attribute).map_err(|e| format!("cannot read the attribute's tokens: {e}"))?;
    let item = proc_macro::TokenStream::from_str(item).map_err(|e| format!("cannot read the item's tokens: {e}"))?;
    match panic::catch_unwind(panic::AssertUnwindSafe(|| call(kind, name, attribute, item))) {
        Ok(Some(tokens)) => Ok(tokens.to_string()),
        Ok(None) => Err(format!("{{crate}} has no {kind} macro `{name}`")),
        Err(_) => Err(format!("the {kind} macro `{name}` of {{crate}} panicked: {}", PANIC.lock().map(|it| it.clone()).unwrap_or_default())),
    }
}

fn main() {
    panic::set_hook(Box::new(|info| {
        let payload = info.payload();
        let message = match (payload.downcast_ref::<&str>(), payload.downcast_ref::<String>()) {
            (Some(text), _) => text.to_string(),
            (_, Some(text)) => text.clone(),
            _ => "a panic with no message".to_string(),
        };
        let place = info.location().map(|it| format!(" at {}:{}", it.file(), it.line())).unwrap_or_default();
        if let Ok(mut last) = PANIC.lock() {
            *last = format!("{message}{place}");
        }
    }));
    let stdin = std::io::stdin();
    let mut input = stdin.lock();
    let stdout = std::io::stdout();
    let mut output = stdout.lock();
    loop {
        let mut header = String::new();
        if input.read_line(&mut header).unwrap_or(0) == 0 {
            return;
        }
        let words: Vec<String> = header.split_whitespace().map(String::from).collect();
        let [kind, name, attribute_length, item_length] = words.as_slice() else { return };
        let (Ok(attribute_length), Ok(item_length)) = (attribute_length.parse::<usize>(), item_length.parse::<usize>()) else { return };
        let mut attribute = vec![0; attribute_length];
        let mut item = vec![0; item_length];
        if input.read_exact(&mut attribute).is_err() || input.read_exact(&mut item).is_err() {
            return;
        }
        let (status, text) = match expand(kind, name, &attribute, &item) {
            Ok(text) => ("ok", text),
            Err(text) => ("error", text),
        };
        if write!(output, "{status} {}\n{text}", text.len()).is_err() || output.flush().is_err() {
            return;
        }
    }
}
"#;

/// Compiles host libraries with rustc, as Cargo would for a procedural macro's dependencies.
struct HostBuild<'a> {
    graph: &'a Graph,
    scripts: &'a HashMap<String, Output>,
    rustc: String,
    rustc_version: String,
    deps: PathBuf,
    sources: PathBuf,
    built: HashMap<String, PathBuf>,
    shim: Option<PathBuf>,
    proc_macro2: Option<String>,
    native: BTreeSet<(String, String)>,
}

impl HostBuild<'_> {
    fn rustc(&self) -> Command {
        let mut command = Command::new(&self.rustc);
        command.args(["--cap-lints", "allow", "-C", "opt-level=1", "-C", "debuginfo=0", "-L"]);
        command.arg(format!("dependency={}", self.deps.display()));
        command
    }

    fn run(mut command: Command, what: &str) -> Result<(), String> {
        let output = command.output().map_err(|e| format!("cannot run rustc for {what}: {e}"))?;
        if !output.status.success() {
            return Err(format!("rustc could not compile {what} for the host:\n{}", String::from_utf8_lossy(&output.stderr)));
        }
        Ok(())
    }

    fn is_path_package(id: &str) -> bool {
        id.starts_with("path+")
    }

    /// Compiles one package's library, its dependencies already compiled, and returns its rlib.
    fn library(&mut self, id: &str, macro_crates: &HashMap<String, Vec<MacroDef>>) -> Result<PathBuf, String> {
        if let Some(path) = self.built.get(id) {
            return Ok(path.clone());
        }
        let package = self.graph.package(id)?.clone();
        let lib = package.lib.clone().ok_or_else(|| format!("{} has no library", package.name))?;
        let is_proc_macro2 = self.proc_macro2.as_deref() == Some(id);
        let mut features: Vec<String> = self.graph.node(id).features;
        if is_proc_macro2 {
            features.retain(|feature| feature != "proc-macro" && feature != "nightly");
        }
        let output = self.scripts.get(id).cloned().unwrap_or_default();
        let cfgs = if is_proc_macro2 { Vec::new() } else { output.cfgs.clone() };
        let uses_shim = macro_crates.contains_key(id)
            || (!is_proc_macro2 && self.proc_macro2.as_ref().is_some_and(|pm2| self.graph.closure(id).iter().any(|(found, _)| found == pm2)));
        let mut externs = Vec::new();
        for dep in self.graph.normal_deps(id) {
            let rlib = self.built.get(&dep.package).cloned().ok_or_else(|| format!("{} is compiled before its dependency {}", package.name, dep.package))?;
            externs.push((dep.extern_name, rlib));
        }
        if uses_shim {
            externs.push(("proc_macro".to_string(), self.shim.clone().ok_or("no proc-macro2 is compiled to stand in for proc_macro")?));
        }
        let mut key = vec![id.to_string(), lib.edition.clone(), self.rustc_version.clone()];
        key.extend(features.iter().cloned());
        key.extend(cfgs.iter().cloned());
        key.extend(externs.iter().map(|(name, path)| format!("{name}={}", path.display())));
        let hash = digest(&key.iter().map(String::as_str).collect::<Vec<_>>());
        let rlib = self.deps.join(format!("lib{}-{hash}.rlib", lib.crate_name));
        if !rlib.exists() || Self::is_path_package(id) {
            let root = match macro_crates.get(id) {
                Some(_) => {
                    let copy = self.sources.join(format!("{}-{}", package.name, package.version));
                    copy_package(&package.dir, &copy)?;
                    let relative = lib.root.strip_prefix(&package.dir).map_err(|_| format!("{}'s root is outside its folder", package.name))?;
                    let text = std::fs::read_to_string(&lib.root).map_err(|e| format!("cannot read {}: {e}", lib.root.display()))?;
                    let (rewritten, _) = read_exports(&text).map_err(|e| format!("{}: {e}", lib.root.display()))?;
                    std::fs::write(copy.join(relative), rewritten).map_err(|e| format!("cannot write {}: {e}", copy.join(relative).display()))?;
                    copy.join(relative)
                }
                None => lib.root.clone(),
            };
            let mut command = self.rustc();
            command.args(["--crate-type", "rlib", "--crate-name", &lib.crate_name, "--edition", &lib.edition]);
            command.arg("-C").arg(format!("metadata={hash}")).arg("-C").arg(format!("extra-filename=-{hash}"));
            command.arg("--out-dir").arg(&self.deps);
            for feature in &features {
                command.arg("--cfg").arg(format!("feature=\"{feature}\""));
            }
            for cfg in &cfgs {
                command.arg("--cfg").arg(cfg);
            }
            for (name, path) in &externs {
                command.arg("--extern").arg(format!("{name}={}", path.display()));
            }
            command.envs(package_env(&package, &lib.crate_name, &package.dir));
            if let Some(out_dir) = &output.out_dir {
                command.env("OUT_DIR", out_dir);
            }
            command.envs(output.env.iter().cloned());
            command.arg(&root);
            Self::run(command, &package.name)?;
        }
        for library in &output.linked_libs {
            self.native.insert(("-l".to_string(), library.clone()));
        }
        for path in &output.linked_paths {
            self.native.insert(("-L".to_string(), path.clone()));
        }
        self.built.insert(id.to_string(), rlib.clone());
        Ok(rlib)
    }

    fn compile_shim(&mut self) -> Result<(), String> {
        let proc_macro2 = self.proc_macro2.clone().ok_or("no proc-macro2 in the lock to stand in for proc_macro")?;
        let rlib = self.built.get(&proc_macro2).cloned().ok_or("proc-macro2 is not compiled")?;
        let hash = digest(&[&rlib.display().to_string(), &self.rustc_version, SHIM]);
        let source = self.sources.join(format!("danger_proc_macro-{hash}.rs"));
        let shim = self.deps.join(format!("libdanger_proc_macro-{hash}.rlib"));
        if !shim.exists() {
            std::fs::write(&source, SHIM).map_err(|e| format!("cannot write {}: {e}", source.display()))?;
            let mut command = self.rustc();
            command.args(["--crate-type", "rlib", "--crate-name", "danger_proc_macro", "--edition", "2021"]);
            command.arg("-C").arg(format!("metadata={hash}")).arg("-C").arg(format!("extra-filename=-{hash}"));
            command.arg("--out-dir").arg(&self.deps);
            command.arg("--extern").arg(format!("proc_macro2={}", rlib.display()));
            command.arg(&source);
            Self::run(command, "Danger's proc_macro")?;
        }
        self.shim = Some(shim);
        Ok(())
    }

    fn expander(&self, id: &str, definitions: &[MacroDef], rlib: &Path) -> Result<PathBuf, String> {
        let package = self.graph.package(id)?;
        let crate_name = package.lib.as_ref().map(|lib| lib.crate_name.clone()).unwrap_or_default();
        let arms: String = definitions
            .iter()
            .map(|definition| {
                let arguments = if definition.kind == MacroKind::Attribute { "attribute, item" } else { "item" };
                format!("        ({:?}, {:?}) => Some({crate_name}::{}({arguments})),\n", definition.kind.word(), definition.name, definition.function)
            })
            .collect();
        let source = EXPANDER.replace("{arms}", &arms).replace("{{crate}}", &format!("{} {}", package.name, package.version));
        let native: Vec<String> = self.native.iter().map(|(flag, value)| format!("{flag}{value}")).collect();
        let shim = self.shim.clone().ok_or("no proc-macro2 is compiled to stand in for proc_macro")?;
        let hash = digest(&[&source, &rlib.display().to_string(), &shim.display().to_string(), &native.join(" ")]);
        let program = self.deps.join(format!("expand-{crate_name}-{hash}"));
        if program.exists() && !Self::is_path_package(id) {
            return Ok(program);
        }
        let main = self.sources.join(format!("expand-{crate_name}-{hash}.rs"));
        std::fs::write(&main, source).map_err(|e| format!("cannot write {}: {e}", main.display()))?;
        let mut command = self.rustc();
        command.args(["--crate-type", "bin", "--crate-name", "danger_expand", "--edition", "2021", "-o"]);
        command.arg(&program);
        command.arg("--extern").arg(format!("proc_macro={}", shim.display()));
        command.arg("--extern").arg(format!("{crate_name}={}", rlib.display()));
        for (flag, value) in &self.native {
            command.arg(flag).arg(value);
        }
        command.arg(&main);
        Self::run(command, &format!("the expander of {}", package.name))?;
        Ok(program)
    }
}

fn rustc_version(rustc: &str) -> Result<String, String> {
    let output = Command::new(rustc).arg("-vV").output().map_err(|e| format!("cannot run {rustc}: {e}"))?;
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Builds an expander for each procedural macro crate, in `work/host`.
pub fn build(graph: &Graph, scripts: &HashMap<String, Output>, work: &Path, macro_packages: &[String]) -> Result<HashMap<String, MacroCrate>, String> {
    if macro_packages.is_empty() {
        return Ok(HashMap::new());
    }
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let rustc_version = rustc_version(&rustc)?;
    let deps = work.join("host").join("deps");
    let sources = work.join("host").join("src");
    for dir in [&deps, &sources] {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    }
    let proc_macro2 = graph.packages.values().filter(|package| package.name == "proc-macro2").map(|package| package.id.clone()).max();
    let mut roots: Vec<String> = proc_macro2.iter().cloned().collect();
    roots.extend(macro_packages.iter().cloned());
    let order = graph.in_dependency_order(&roots);
    let mut definitions = HashMap::new();
    for id in &order {
        let package = graph.package(id)?;
        let Some(lib) = package.lib.as_ref().filter(|lib| lib.is_proc_macro) else { continue };
        let text = std::fs::read_to_string(&lib.root).map_err(|e| format!("cannot read {}: {e}", lib.root.display()))?;
        let (_, found) = read_exports(&text).map_err(|e| format!("{}: {e}", lib.root.display()))?;
        definitions.insert(id.clone(), found);
    }
    let mut host = HostBuild {
        graph,
        scripts,
        rustc,
        rustc_version,
        deps,
        sources,
        built: HashMap::new(),
        shim: None,
        proc_macro2,
        native: BTreeSet::new(),
    };
    for id in order {
        host.library(&id, &definitions)?;
        if host.proc_macro2.as_deref() == Some(id.as_str()) {
            host.compile_shim()?;
        }
    }
    let mut crates = HashMap::new();
    for id in macro_packages {
        let rlib = host.built.get(id).cloned().ok_or_else(|| format!("{id} was not compiled"))?;
        let found = definitions.remove(id).unwrap_or_default();
        let expander = host.expander(id, &found, &rlib)?;
        crates.insert(id.clone(), MacroCrate { package: id.clone(), definitions: found, expander });
    }
    Ok(crates)
}

#[cfg(test)]
mod tests {
    use super::{read_exports, MacroDef, MacroKind};

    #[test]
    fn reads_and_removes_the_macro_attributes() {
        let text = "use proc_macro::TokenStream;\n\
            /// Derives it.\n#[proc_macro_derive(Serialize, attributes(serde))]\npub fn derive_serialize(input: TokenStream) -> TokenStream { input }\n\
            #[proc_macro_attribute]\n#[allow(unused)]\npub fn main(attribute: TokenStream, item: TokenStream) -> TokenStream { item }\n\
            #[proc_macro] pub fn html(input: TokenStream) -> TokenStream { input }\n\
            mod inner { #[proc_macro] fn not_at_the_root() {} }\n";
        let (rewritten, found) = read_exports(text).unwrap();
        assert_eq!(
            found[0],
            MacroDef { kind: MacroKind::Derive, name: "Serialize".into(), function: "derive_serialize".into(), helpers: vec!["serde".into()] }
        );
        assert_eq!(found[1].kind, MacroKind::Attribute);
        assert_eq!(found[1].name, "main");
        assert_eq!(found[2].kind, MacroKind::Bang);
        assert_eq!(found.len(), 3);
        assert!(!rewritten.contains("#[proc_macro_derive"));
        assert!(rewritten.contains("#[allow(unused)]"));
        assert!(rewritten.contains("/// Derives it."));
    }
}
