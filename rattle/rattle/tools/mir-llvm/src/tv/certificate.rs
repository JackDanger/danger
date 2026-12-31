//! Per-function evidence, including the exact premises of the composition
//! theorem. AnTT checks the indexed composition instantiations. SMT evidence
//! must ALSO be replayed; a transcript hash alone never proves UNSAT.
use super::bundle::{Bundle, Inventory, put};
use super::cache::{CacheStats, CachedFunctionProof};
use super::contract::Spec;
use super::smt::{Checker, Link, Proof};
use crate::{encode, program::Program, sha256::{Hasher, hex_digest}};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

// mir-llvm can be built and installed from its own Cargo workspace.
// The bundled proof keeps both compilation and replay independent of
// the location of the original Danger checkout.
pub(super) const THEOREM: &str = include_str!("TranslationValidation.antt");

#[test]
fn packaged_theorem_matches_the_proof_library() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
    // A standalone package has no Danger proof library. Its tests still
    // submit the embedded theorem and the instantiated certificates to AnTT.
    if root.join("proofs/src/Lib.antt").is_file() || root.join("crates/dangerc").is_dir() {
        let path = root.join("proofs/src/TranslationValidation.antt");
        let canonical = fs::read_to_string(&path).expect("missing Danger TV proof");
        // Only the Danger library corollary imports Arm64Model and
        // ContractElision. The shared proof is checked in both projects.
        let (_, tail) = canonical
            .split_once("-- Begin portable TV proof\n")
            .expect("missing start of portable proof");
        let (portable, _) = tail
            .split_once("-- End portable TV proof\n")
            .expect("missing end of portable proof");
        assert_eq!(
            THEOREM,
            portable,
            "refresh the proof in mir-llvm/src/tv from {}",
            path.display()
        );
    }
}

fn digest_term(hex: &str) -> String {
    let words: Vec<_> = (0..4)
        .map(|n| {
            u64::from_str_radix(&hex[16 * n..16 * n + 16], 16)
                .unwrap()
                .to_string()
        })
        .collect();
    format!("({})", words.join(", "))
}

// scripts/release.sh can install an AnTT tree beside mir-llvm. Locate
// that exact layout from the running compiler. The build machine's
// CARGO_MANIFEST_DIR need not exist on the machine replaying the proof.
// Never discover an executable relative to a source or evidence directory.
fn packaged_antt(compiler: &Path) -> Option<PathBuf> {
    if !compiler.ends_with("toolchain/mir-llvm/target/release/mir-llvm") {
        return None;
    }
    let toolchain = compiler.ancestors().nth(4)?;
    let home = toolchain.join("antt");
    (home.join("lib/native").is_dir() && home.join("target/release/antt").is_file()).then_some(home)
}

pub(super) struct AnTTTool {
    exe: PathBuf,
    lib: String,
    lib_path: PathBuf,
}

fn find_executable(exe: &Path) -> Result<PathBuf, String> {
    if exe.components().count() > 1 {
        let meta = fs::metadata(exe)
            .map_err(|e| format!("cannot run {}: {e} (set ANTT)", exe.display()))?;
        if !meta.is_file() {
            return Err(format!("cannot run {}: not a regular file (set ANTT)", exe.display()));
        }
        return Ok(exe.to_path_buf());
    }
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            let candidate = dir.join(exe);
            if fs::metadata(&candidate).is_ok_and(|m| m.is_file()) {
                return Ok(candidate);
            }
        }
    }
    Err(format!("cannot run {}: not found in PATH (set ANTT)", exe.display()))
}

fn hash_antt_lib_dir(base: &Path, dir: &Path, files: &mut BTreeMap<String, PathBuf>) -> Result<(), String> {
    for entry in fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| e.to_string())?;
        let path = entry.path();
        let meta = fs::metadata(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if meta.is_dir() {
            hash_antt_lib_dir(base, &path, files)?;
        } else if meta.is_file() && path.extension().is_some_and(|ext| ext == "antt") {
            let rel = path
                .strip_prefix(base)
                .map_err(|e| e.to_string())?
                .to_string_lossy()
                .into_owned();
            files.insert(rel, path);
        }
    }
    Ok(())
}

impl AnTTTool {
    pub(super) fn resolve() -> Result<Self, String> {
        let home = match std::env::var_os("ANTT_HOME") {
            Some(path) if path.is_empty() => return Err("ANTT_HOME cannot be empty".into()),
            Some(path) => PathBuf::from(path),
            None => std::env::current_exe()
                .ok()
                .and_then(|compiler| packaged_antt(&compiler))
                .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../antt")),
        };
        let lib_path = home
            .join("lib")
            .canonicalize()
            .map_err(|e| format!("set ANTT_HOME to the AnTT source directory: {e}"))?;
        let exe = std::env::var_os("ANTT")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                let bundled = home.join("target/release/antt");
                if bundled.is_file() {
                    bundled
                } else {
                    #[cfg(test)]
                    if home.join("Cargo.toml").is_file() {
                        return super::test_tools::antt(&home);
                    }
                    "antt".into()
                }
            });
        let lib = lib_path
            .to_str()
            .filter(|s| !s.contains(['"', '\\']) && !s.chars().any(char::is_control))
            .ok_or("unsupported AnTT library path")?
            .to_owned();
        Ok(Self { exe, lib, lib_path })
    }

    /// Compute a content-addressed identity over the bundled composition
    /// theorem, the resolved AnTT executable bytes, and every `.antt` file
    /// under `ANTT_HOME/lib`. Any change to the checker or library changes
    /// this digest and forces a cache miss.
    pub(super) fn identity_sha256(&self) -> Result<String, String> {
        let resolved_exe = find_executable(&self.exe)?;
        let exe_bytes = fs::read(&resolved_exe)
            .map_err(|e| format!("cannot run {}: {e} (set ANTT)", self.exe.display()))?;
        let mut lib_files = BTreeMap::new();
        hash_antt_lib_dir(&self.lib_path, &self.lib_path, &mut lib_files)?;
        let mut h = Hasher::new();
        h.update(b"antt-identity-v1\0");
        h.update(&(THEOREM.len() as u64).to_le_bytes());
        h.update(THEOREM.as_bytes());
        h.update(&(exe_bytes.len() as u64).to_le_bytes());
        h.update(&exe_bytes);
        h.update(&(lib_files.len() as u64).to_le_bytes());
        for (rel, path) in lib_files {
            let bytes = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            h.update(&(rel.len() as u64).to_le_bytes());
            h.update(rel.as_bytes());
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(&bytes);
        }
        Ok(h.finish_hex())
    }

    pub(super) fn run(&self, root: &Path, jobs: usize) -> Result<(), String> {
        let jobs = jobs.to_string();
        let project = root.join("antt-project.json");
        put(
            &project,
            format!(
                r#"{{"name":"tv","mounts":{{"std":"{}","native":"{}/native"}},"native-extensions":["nat"]}}"#,
                self.lib, self.lib
            ),
        )?;
        let result = Command::new(&self.exe)
            .args(["check", "--no-cache", "-j", &jobs])
            .arg(root.join("src"))
            .output()
            .map_err(|e| format!("cannot run {}: {e} (set ANTT)", self.exe.display()))?;
        fs::remove_file(project).map_err(|e| e.to_string())?;
        let log = format!(
            "{}{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        );
        if !result.status.success() {
            let errors = log
                .lines()
                .filter(|l| !l.ends_with("0 rejected, 0 with holes"))
                .collect::<Vec<_>>()
                .join("\n");
            return Err(format!(
                "AnTT rejected translation evidence:\n{}",
                errors.chars().take(4000).collect::<String>()
            ));
        }
        let names = fs::read_dir(root.join("src"))
            .map_err(|e| e.to_string())?
            .map(|f| {
                f.map_err(|e| e.to_string())?
                    .file_name()
                    .into_string()
                    .map_err(|_| "invalid AnTT module path".to_string())
            })
            .collect::<Result<Vec<_>, _>>()?;
        verdicts(&names, &log)
    }
}

#[cfg(test)]
pub(super) fn run_antt(root: &Path) -> Result<(), String> {
    AnTTTool::resolve()?.run(root, super::Workers::read()?.antt)
}

// The checker is invoked on a private, complete project. Require one clean
// verdict for every single module and reconcile the declaration count with
// the final project summary. A partial or contradictory log is not evidence.
fn verdicts(names: &[String], log: &str) -> Result<(), String> {
    let mut modules = BTreeMap::new();
    let mut summary = None;
    for line in log.lines() {
        if let Some((_, rest)) =
            line.rsplit_once("/antt-project.json: 1 library checked together: ")
        {
            if summary.replace(rest).is_some() {
                return Err("repeated AnTT summary".into());
            }
            continue;
        }
        let Some((file, rest)) = line.rsplit_once(".antt: ") else {
            continue;
        };
        let name = format!("{}.antt", file.rsplit('/').next().unwrap());
        let count = rest
            .strip_suffix(" declaration(s) admitted, 0 rejected, 0 with holes")
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n > 0 || name == "Lib.antt")
            .ok_or_else(|| format!("invalid AnTT verdict for {name}"))?;
        if modules.insert(name.clone(), count).is_some() {
            return Err(format!("repeated AnTT verdict for {name}"));
        }
    }
    let mut total = 0usize;
    for name in names {
        let count = modules
            .remove(name)
            .ok_or_else(|| format!("missing hole-free AnTT verdict for {name}"))?;
        total = total
            .checked_add(count)
            .ok_or("invalid AnTT declaration count")?;
    }
    let prefix = format!(
        "{} module(s), {total} declaration(s) admitted, 0 not, in ",
        names.len()
    );
    if !modules.is_empty() || total == 0 || !summary.is_some_and(|s| s.starts_with(&prefix)) {
        return Err("incomplete AnTT project verdict".into());
    }
    Ok(())
}

#[test]
fn only_a_full_consistent_project_can_supply_the_verdict() {
    let names = ["Lib.antt".to_owned(), "Instances.antt".to_owned()];
    let empty = "project/src/Lib.antt: 0 declaration(s) admitted, 0 rejected, 0 with holes\n";
    let module =
        "project/src/Instances.antt: 1 declaration(s) admitted, 0 rejected, 0 with holes\n";
    let summary = "project/antt-project.json: 1 library checked together: 2 module(s), 1 declaration(s) admitted, 0 not, in 0.10 s\n";
    let log = format!("{empty}{module}{summary}");
    verdicts(&names, &log).unwrap();
    for bad in [
        format!("{empty}{module}"),
        format!("{log}{module}"),
        format!("{log}{summary}"),
        log.replace("0 rejected", "1 rejected"),
        log.replace("0 with holes", "1 with holes"),
        log.replace("1 declaration(s)", "0 declaration(s)"),
        log.replace("2 module(s)", "3 module(s)"),
        log.replace("0 not", "1 not"),
        log.replace("Instances.antt", "Other.antt"),
    ] {
        assert!(verdicts(&names, &bad).is_err(), "{bad}");
    }
}

// Form the product of the checked proofs and, in exactly the same
// order, the sum of possible counterexamples. A balanced tree keeps the
// type depth logarithmic for functions with many path obligations.
struct Cases {
    goals: String,
    proofs: String,
    violations: String,
    reject: String,
}

impl Cases {
    fn checked(names: &[String]) -> Result<Self, String> {
        match names {
            [] => Err("no refutations for translation".into()),
            [m] => Ok(Self {
                goals: format!("{m}.Refutation"),
                proofs: format!("{m}.unsat"),
                violations: format!("{m}.Violation"),
                reject: format!("{m}.refute"),
            }),
            names => {
                let (left, right) = names.split_at(names.len() / 2);
                let a = Self::checked(left)?;
                let b = Self::checked(right)?;
                Ok(Self {
                    goals: format!("({} × {})", a.goals, b.goals),
                    proofs: format!("({}, {})", a.proofs, b.proofs),
                    violations: format!("(Failure {} {})", a.violations, b.violations),
                    reject: format!("(reject_pair {} {})", a.reject, b.reject),
                })
            }
        }
    }
}

pub(super) struct Certificates<'a> {
    bundle: &'a Bundle,
    inventory: Inventory,
    imports: String,
    module: String,
    lib: String,
    fresh_imports: String,
    fresh_module: String,
    fresh_lib: String,
    fresh_controls: BTreeMap<String, String>,
    fresh_witnesses: Vec<(String, String)>,
    ir: String,
    opt: String,
    object: String,
    assembly: String,
    receipts: BTreeMap<String, (String, usize)>,
    controls: BTreeMap<String, String>,
    count: usize,
    fresh_count: usize,
    cached_count: usize,
    questions: usize,
    native: usize,
}

struct QueryView<'a> {
    label: &'a str,
    expected: &'a str,
    smt: &'a str,
    native_main: Option<&'a str>,
    native_control: Option<&'a str>,
    unsupported: Option<&'a str>,
}

impl<'a> Certificates<'a> {
    pub fn new(
        bundle: &'a Bundle,
        raw: &str,
        optimized: &str,
        obj: &[u8],
        disassembly: &str,
    ) -> Result<Self, String> {
        for dir in ["queries", "src"] {
            fs::create_dir(bundle.root.join(dir)).map_err(|e| e.to_string())?;
        }
        let mut inventory = bundle.inventory.clone();
        inventory.write(bundle.root.join("src/TranslationValidation.antt"), THEOREM)?;
        let base_lib = "pub mod TranslationValidation\npub mod Instances\n";
        let base_imports =
            "from tv.TranslationValidation use Evidence, Failure, discharge, pack, reject_pair\n";
        Ok(Self {
            bundle,
            lib: base_lib.into(),
            imports: base_imports.into(),
            module: String::new(),
            fresh_lib: base_lib.into(),
            fresh_imports: base_imports.into(),
            fresh_module: String::new(),
            fresh_controls: BTreeMap::new(),
            fresh_witnesses: Vec::new(),
            ir: inventory.bind(bundle.root.join("input.ll"), raw.as_bytes())?,
            opt: inventory.bind(bundle.root.join("optimized.ll"), optimized.as_bytes())?,
            object: inventory.bind(bundle.root.join("code.o"), obj)?,
            assembly: inventory.bind(bundle.root.join("code.asm"), disassembly.as_bytes())?,
            inventory,
            receipts: BTreeMap::new(),
            controls: BTreeMap::new(),
            count: 0,
            fresh_count: 0,
            cached_count: 0,
            questions: 0,
            native: 0,
        })
    }

    fn mir_header(&self, program: &Program, spec: &Spec) -> (String, String) {
        let function = &program.functions[&spec.id].1;
        let mir = hex_digest(&encode::packed_function(function));
        let theorem = hex_digest(THEOREM.as_bytes());
        let lines = format!(
            "tvcert 1\nsymbol {}\nitem {:016x}\nabi {:?}\ncontract {:?}\n\
            inputs {}\nmir {mir}\nllvm {}\nopt-O3 {}\nobject {}\nobjdump {}\ncomposition {theorem}\n",
            spec.path,
            spec.id,
            spec.sig,
            spec.facts,
            self.bundle.inputs,
            self.ir,
            self.opt,
            self.object,
            self.assembly
        );
        (mir, lines)
    }

    pub fn record(
        &mut self,
        program: &Program,
        spec: &Spec,
        proof: &Checker,
    ) -> Result<(), String> {
        let (mir, mut lines) = self.mir_header(program, spec);
        let views: Vec<_> = proof
            .obligations()
            .iter()
            .map(|q| QueryView {
                label: &q.label,
                expected: q.expected,
                smt: &q.smt,
                native_main: q.native.as_ref().map(|s| s.main.as_str()),
                native_control: q.native.as_ref().and_then(|s| s.control.as_deref()),
                unsupported: q.unsupported.as_deref(),
            })
            .collect();
        let links: Vec<_> = Link::ALL.into_iter().zip(proof.links()?).collect();
        self.record_queries(spec, proof.sample(), &views, &links, &mut lines, Some(&mir), true)
    }

    pub fn record_cached(
        &mut self,
        program: &Program,
        spec: &Spec,
        cached: &CachedFunctionProof,
    ) -> Result<(), String> {
        let (mir, mut lines) = self.mir_header(program, spec);
        let views: Vec<_> = cached
            .obligations
            .iter()
            .map(|q| QueryView {
                label: &q.label,
                expected: &q.expected,
                smt: &q.smt,
                native_main: Some(q.native_main.as_str()),
                native_control: q.native_control.as_deref(),
                unsupported: None,
            })
            .collect();
        let links: Vec<_> = Link::ALL
            .into_iter()
            .zip(cached.links.iter().cloned())
            .collect();
        self.record_queries(spec, &cached.sample, &views, &links, &mut lines, Some(&mir), false)
    }

    pub fn record_ir(&mut self, spec: &Spec, proof: &Checker) -> Result<(), String> {
        if self.count == 0 {
            self.imports
                .push_str("from tv.TranslationValidation use Discharged\n");
            self.fresh_imports
                .push_str("from tv.TranslationValidation use Discharged\n");
        }
        let mut lines = format!(
            "ircert 1\nsymbol {}\nabi {:?}\ncontract {:?}\ninputs {}\nllvm {}\nopt-O3 {}\nobject {}\nobjdump {}\ncomposition {}\n",
            spec.path,
            spec.sig,
            spec.facts,
            self.bundle.inputs,
            self.ir,
            self.opt,
            self.object,
            self.assembly,
            hex_digest(THEOREM.as_bytes())
        );
        let views: Vec<_> = proof
            .obligations()
            .iter()
            .map(|q| QueryView {
                label: &q.label,
                expected: q.expected,
                smt: &q.smt,
                native_main: q.native.as_ref().map(|s| s.main.as_str()),
                native_control: q.native.as_ref().and_then(|s| s.control.as_deref()),
                unsupported: q.unsupported.as_deref(),
            })
            .collect();
        let links: Vec<_> = [Link::Optimize, Link::Emit]
            .into_iter()
            .zip(proof.ir_links()?)
            .collect();
        self.record_queries(spec, proof.sample(), &views, &links, &mut lines, None, true)
    }

    #[allow(clippy::too_many_arguments)]
    fn record_queries(
        &mut self,
        spec: &Spec,
        sample_words: &[u128],
        obligations: &[QueryView<'_>],
        links: &[(Link, Vec<usize>)],
        lines: &mut String,
        mir: Option<&str>,
        is_fresh: bool,
    ) -> Result<(), String> {
        let name = &spec.sig.name;
        for clause in &spec.comparisons {
            let terms = clause.iter().map(|c| c.join(" ")).collect::<Vec<_>>();
            writeln!(lines, "requires {}", terms.join(" || ")).unwrap();
        }
        lines.push_str("sample");
        for word in sample_words {
            write!(lines, " {word}").unwrap();
        }
        lines.push('\n');
        let mut sample = None;
        let mut denials = BTreeMap::new();
        for (i, q) in obligations.iter().enumerate() {
            let path = format!("queries/{name}-{i}.smt2");
            let digest = self.inventory.write(self.bundle.root.join(&path), q.smt)?;
            writeln!(lines, "query {} {} {} {path}", q.label, q.expected, digest).unwrap();
            if let Some(reason) = q.unsupported {
                return Err(format!(
                    "TV {name} {} needs a direct AnTT proof: {reason}",
                    q.label
                ));
            }
            if let Some(main_source) = q.native_main {
                let witness = format!("Native{}_{}", self.count, i);
                let path = format!("src/{witness}.antt");
                if let Some(control) = q.native_control {
                    let module = super::native_cert::Source::control_name(control);
                    if !main_source
                        .starts_with(&format!("from tv.{module} use query, control\n"))
                    {
                        return Err("mismatched TV control dependency".into());
                    }
                    if let Some(prior) = self.controls.get(&module) {
                        if prior != control {
                            return Err("conflicting TV control proofs".into());
                        }
                    } else {
                        let file = self.bundle.root.join(format!("src/{module}.antt"));
                        self.inventory.write(file, control)?;
                        writeln!(self.lib, "pub mod {module}").unwrap();
                        self.controls.insert(module.clone(), control.to_owned());
                    }
                    if is_fresh && !self.fresh_controls.contains_key(&module) {
                        writeln!(self.fresh_lib, "pub mod {module}").unwrap();
                        self.fresh_controls.insert(module, control.to_owned());
                    }
                }
                let digest = self
                    .inventory
                    .write(self.bundle.root.join(&path), main_source)?;
                writeln!(self.lib, "pub mod {witness}").unwrap();
                writeln!(self.imports, "use tv.{witness} as {witness}").unwrap();
                if is_fresh {
                    writeln!(self.fresh_lib, "pub mod {witness}").unwrap();
                    writeln!(self.fresh_imports, "use tv.{witness} as {witness}").unwrap();
                    self.fresh_witnesses
                        .push((witness.clone(), main_source.to_owned()));
                }
                if q.expected == "sat" {
                    if i != 0 || sample.replace(witness).is_some() {
                        return Err(format!("unexpected TV domain for {name}"));
                    }
                } else {
                    denials.insert(i, witness);
                    self.native += 1;
                }
                writeln!(lines, "antt-{} {i} {} {path}", q.expected, digest).unwrap();
            }
        }
        let mut types = String::new();
        let mut evidence = String::new();
        for (link, ids) in links {
            write!(lines, "link {}", link.name()).unwrap();
            let mut names = Vec::new();
            for &i in ids {
                write!(lines, " {i}").unwrap();
                names.push(denials.get(&i).ok_or("missing TV refutation")?.clone());
            }
            lines.push('\n');
            let Cases {
                goals,
                proofs,
                violations,
                reject,
            } = Cases::checked(&names)?;
            if mir.is_some() {
                write!(types, " {goals} {violations}").unwrap();
                write!(evidence, " (discharge {proofs} {reject})").unwrap();
            } else {
                write!(types, " × Discharged {goals} {violations}").unwrap();
                write!(evidence, ", discharge {proofs} {reject}").unwrap();
            }
        }
        // Bind the instantiation to all side inputs (including the contract
        // domain), to the item itself, and to the exact checked queries.
        let binding = hex_digest(lines.as_bytes());
        let key = format!("translation_{binding}");
        let sample = sample.ok_or_else(|| format!("missing domain for {name}"))?;
        let (extension, decl) = if let Some(mir) = mir {
            let digests = [binding.as_str(), mir, &self.ir, &self.opt, &self.object]
                .map(digest_term)
                .join(" ");
            (
                "tvcert",
                format!(
                    "\npub {key} : Evidence {sample}.Inhabited{types} {digests}\n{key} = pack {sample}.sat{evidence} {digests}\n"
                ),
            )
        } else {
            (
                "ircert",
                format!(
                    "\npub {key} : {sample}.Inhabited{types}\n{key} = ({sample}.sat{evidence})\n"
                ),
            )
        };
        self.module.push_str(&decl);
        if is_fresh {
            self.fresh_module.push_str(&decl);
        }
        writeln!(lines, "instance {key}").unwrap();
        let digest = self
            .inventory
            .write(self.bundle.root.join(format!("{name}.{extension}")), lines)?;
        if self
            .receipts
            .insert(name.clone(), (digest, obligations.len()))
            .is_some()
        {
            return Err(format!("duplicate TV export {name}"));
        }
        self.questions += obligations.len();
        self.count += 1;
        if is_fresh {
            self.fresh_count += 1;
        } else {
            self.cached_count += 1;
        }
        Ok(())
    }

    pub fn check(self, jobs: usize) -> Result<Self, String> {
        let tool = AnTTTool::resolve()?;
        self.check_with_tool(&tool, jobs)
    }

    pub fn check_with_tool(mut self, tool: &AnTTTool, jobs: usize) -> Result<Self, String> {
        let root = &self.bundle.root;
        if self.native + self.count != self.questions || self.count == 0 {
            return Err("incomplete TV proof set".into());
        }
        self.inventory.write(root.join("src/Lib.antt"), &self.lib)?;
        self.imports.push_str(&self.module);
        self.inventory
            .write(root.join("src/Instances.antt"), &self.imports)?;
        if self.fresh_count == 0 {
            return Ok(self);
        }
        if self.cached_count == 0 {
            tool.run(root, jobs)?;
            return Ok(self);
        }
        // Mixed hits and misses: run AnTT only on the uncached functions in a
        // separate staging subdirectory under `bundle.temp` so `bundle.root`
        // stays untouched and complete.
        let fresh_root = self.bundle.fresh_antt_dir();
        let fresh_src = fresh_root.join("src");
        fs::create_dir_all(&fresh_src).map_err(|e| e.to_string())?;
        put(&fresh_src.join("TranslationValidation.antt"), THEOREM)?;
        for (module, control) in &self.fresh_controls {
            put(&fresh_src.join(format!("{module}.antt")), control)?;
        }
        for (witness, source) in &self.fresh_witnesses {
            put(&fresh_src.join(format!("{witness}.antt")), source)?;
        }
        put(&fresh_src.join("Lib.antt"), &self.fresh_lib)?;
        put(
            &fresh_src.join("Instances.antt"),
            format!("{}{}", self.fresh_imports, self.fresh_module),
        )?;
        let outcome = tool.run(&fresh_root, jobs);
        let _ = fs::remove_dir_all(&fresh_root);
        outcome?;
        Ok(self)
    }

    // Preserve the original JSON artifact identifiers for consumers of
    // verify-codegen. The checked proof also binds the scope and premises,
    // which the legacy overall_digest alone cannot identify.
    fn json(&self, original: Option<&str>) -> String {
        const SCHEMA: &str = "danger-tvcert/v1";
        let (scope, receipt) = if original.is_some() {
            ("llvm-to-object", "ircert")
        } else {
            ("mir-to-object", "tvcert")
        };
        let original = original.unwrap_or(&self.ir);
        let mut functions = Vec::new();
        let mut digest = format!("{SCHEMA}|{original}|{}|{}", self.opt, self.object);
        for (name, (hash, queries)) in &self.receipts {
            // The contract reader accepts ASCII identifiers only.
            digest.push_str(&format!("|{name}=proved-unsat:proved-unsat"));
            functions.push(format!(
                r#"    {{"name": "{name}", "ir_tv": "proved-unsat", "asm_tv": "proved-unsat", "z3_queries": {queries}, "{receipt}_sha256": "{hash}"}}"#
            ));
        }
        format!(
            r#"{{
  "schema": "{SCHEMA}",
  "scope": "{scope}",
  "target": "{:?}",
  "unopt_ir_sha256": "{original}",
  "validated_ir_sha256": "{}",
  "opt_ir_sha256": "{}",
  "obj_sha256": "{}",
  "inputs_sha256": "{}",
  "functions": [
{}
  ],
  "overall_digest": "{}"
}}
"#,
            self.bundle.abi.target,
            self.ir,
            self.opt,
            self.object,
            self.bundle.inputs,
            functions.join(",\n"),
            hex_digest(digest.as_bytes())
        )
    }

    pub fn publish_ir(proof: Proof<Self, 2>, original: &str) -> Result<String, String> {
        let mut done = proof.verified();
        let json = done.json(Some(original));
        let path = done.bundle.root.join("summary.json");
        done.inventory.write(path.clone(), &json)?;
        done.bundle.publish_primary(done.inventory, &path, None)?;
        Ok(json)
    }

    pub fn publish(proof: Proof<Self, 3>, stats: CacheStats) -> Result<(), String> {
        let checked = proof.verified();
        let json = checked.bundle.emits_ll().then(|| checked.json(None));
        checked.bundle.publish(checked.inventory, json.as_deref())?;
        // Only the driver requests a machine-readable completion record.
        // A successful process exit alone cannot vouch for existing files.
        if std::env::var_os("DANGER_TV_DRIVER").is_some_and(|v| v == "1") {
            println!("verified-codegen 1 {}", checked.object);
            for (name, (digest, _)) in &checked.receipts {
                println!("{name} {digest}");
            }
        }
        eprintln!(
            "TV: verified {} functions, {} SMT checks, {} direct AnTT refutations, all AnTT domain witnesses and compositions accepted, object SHA-256 {}",
            checked.count, checked.questions, checked.native, checked.object
        );
        if stats.enabled {
            eprintln!(
                "TV cache: {} hit(s), {} re-checked ({} SMT queries run, {} cached)",
                stats.hits, stats.misses, stats.rechecked_queries, stats.cached_queries
            );
        }
        Ok(())
    }
}
