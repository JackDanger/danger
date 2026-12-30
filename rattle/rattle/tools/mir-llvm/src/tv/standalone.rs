//! Compatibility with 'verify-codegen FILE.ll'. Standalone LLVM input
//! has no MIR binding. Keep a separate two-link proof type, summary and
//! replay path, so it can never satisfy the build driver's three-link gate.
use super::abi::{Abi, DARWIN_LAYOUT};
use super::bundle::Bundle;
use super::certificate::Certificates;
use super::contract::identifier;
use super::{asm_tv, ir_tv, refine, smt};
use crate::proofs::{FnProofFacts, ProofFacts};
use crate::target::Target;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const USAGE: &str = "usage: mir-llvm verify-codegen FILE.ll [--target aarch64|x86_64] [--proof-facts FILE] [--fn NAME]...";

#[derive(Default)]
struct Options<'a> {
    path: Option<&'a str>,
    target: Option<Target>,
    selected: BTreeSet<String>,
    files: Vec<&'a str>,
}

impl<'a> Options<'a> {
    fn parse(arguments: &'a [String]) -> Result<Self, String> {
        let mut out = Self::default();
        let mut words = arguments.iter().map(String::as_str);
        while let Some(arg) = words.next() {
            let mut value = || {
                words
                    .next()
                    .filter(|s| !s.is_empty() && !s.starts_with('-'))
                    .ok_or(USAGE)
            };
            let name = match arg {
                "--ll" if out.path.is_none() => {
                    out.path = Some(value()?);
                    continue;
                }
                "--target" if out.target.is_none() => {
                    out.target = Some(Target::parse(value()?).ok_or(USAGE)?);
                    continue;
                }
                "--proof-facts" => {
                    out.files.push(value()?);
                    continue;
                }
                "--fn" => value()?,
                _ if arg.starts_with('-') => return Err(USAGE.into()),
                _ if out.path.is_none() => {
                    out.path = Some(arg);
                    continue;
                }
                _ => arg,
            };
            if !identifier(name) || !out.selected.insert(name.to_owned()) {
                return Err(format!("invalid or repeated LLVM export {name}"));
            }
        }
        Ok(out)
    }
}

fn read(path: &str) -> Result<String, String> {
    fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))
}

fn facts(
    files: &[&str],
    bundle: &mut Bundle,
    manifest: &mut String,
) -> Result<BTreeMap<String, FnProofFacts>, String> {
    let mut parsed = ProofFacts::default();
    let mut seen = BTreeSet::new();
    for (n, file) in files.iter().enumerate() {
        let text = read(file)?;
        let mut lines = text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'));
        if lines.next() != Some("format 1") {
            return Err("standalone LLVM accepts format 1 premises only; use emit --verify-codegen to check MIR bindings".into());
        }
        for line in lines {
            let fields: Vec<_> = line.split_whitespace().collect();
            let key = match fields.as_slice() {
                ["ret_range", name, ..] => (*name, None),
                ["param_range" | "param_nonzero" | "param_pow2", name, i, ..] => {
                    let slot = i.parse::<usize>().map_err(|_| "bad argument slot")?;
                    (*name, Some(slot))
                }
                _ => return Err(format!("standalone LLVM requires scalar premises: {line}")),
            };
            if !identifier(key.0) || !seen.insert((key.0.to_owned(), fields[0].to_owned(), key.1)) {
                return Err(format!("invalid or repeated LLVM premise: {line}"));
            }
        }
        parsed.add(file, &text)?;
        let file = format!("{n}.pfacts");
        let digest = bundle
            .inventory
            .write(bundle.root.join("inputs").join(&file), text)?;
        manifest.push_str(&format!("{digest} {file}\n"));
    }
    // Enumerate actual keys first. Never look up a user-supplied name by
    // substring: facts for 'add' do not constrain 'add_checked'.
    let mut exact = BTreeMap::new();
    for name in parsed.target_names() {
        let facts = parsed
            .lookup_by_name_substring(&name)
            .ok_or("missing LLVM premise")?;
        exact.insert(name, facts);
    }
    if !files.is_empty() && exact.is_empty() {
        return Err("no LLVM premises in fact files".into());
    }
    Ok(exact)
}

fn directive<'a>(text: &'a str, key: &str) -> Result<Option<&'a str>, String> {
    let prefix = format!("target {key} = \"");
    let mut found = None;
    for value in text
        .lines()
        .map(str::trim)
        .filter_map(|l| l.strip_prefix(&prefix))
    {
        let value = value.strip_suffix('"').ok_or("malformed LLVM target")?;
        if found.replace(value).is_some() {
            return Err(format!("duplicate LLVM target {key}"));
        }
    }
    Ok(found)
}

fn prepare(
    text: &str,
    selected: &BTreeSet<String>,
    abi: Abi,
    triple: &str,
    layout: &str,
) -> String {
    let mut result = String::new();
    let mut target = String::new();
    if !text
        .lines()
        .any(|l| l.trim_start().starts_with("target datalayout"))
    {
        target.push_str(&format!("target datalayout = \"{layout}\"\n"));
    }
    if !text
        .lines()
        .any(|l| l.trim_start().starts_with("target triple"))
    {
        target.push_str(&format!("target triple = \"{triple}\"\n"));
    }
    for line in text.lines() {
        let l = line.trim_start();
        if !target.is_empty()
            && !l.is_empty()
            && !l.starts_with(';')
            && !l.starts_with("source_filename")
        {
            result.push_str(&target);
            target.clear();
        }
        if let Some(body) = l
            .strip_prefix("define internal ")
            .or_else(|| l.strip_prefix("define private "))
            && let Some((_, tail)) = body.split_once('@')
            && let Some((name, _)) = tail.split_once('(')
            && (selected.is_empty() || selected.contains(name))
        {
            result.push_str(if abi.darwin {
                "define "
            } else {
                "define hidden "
            });
            result.push_str(body);
        } else {
            result.push_str(line);
        }
        result.push('\n');
    }
    result
}

pub(crate) fn run(arguments: &[String]) -> Result<(), String> {
    let mut options = Options::parse(arguments)?;
    let path = options.path.ok_or(USAGE)?;
    let text = read(path)?;
    let declared = directive(&text, "triple")?;
    let target = options.target.unwrap_or_else(|| {
        if declared == Some(Target::X86_64.triple()) {
            Target::X86_64
        } else {
            Target::Aarch64
        }
    });
    let triple = declared.unwrap_or(target.triple());
    let layout = directive(&text, "datalayout")?.unwrap_or_else(|| {
        if triple.starts_with("arm64-apple-macos") {
            DARWIN_LAYOUT
        } else {
            target.datalayout()
        }
    });
    let abi = Abi::new(target, triple, layout)?;
    let output = Path::new(path).with_added_extension("tvcert.json");
    let mut bundle = Bundle::stage(output, false, abi, triple, layout)?;
    let original = bundle
        .inventory
        .write(bundle.root.join("inputs/original.ll"), &text)?;
    let mut manifest = format!("ir1\n{triple}\n{layout}\n{original} original.ll\n");
    let premises = facts(&options.files, &mut bundle, &mut manifest)?;
    if options.selected.is_empty() {
        options.selected.extend(premises.keys().cloned());
    }
    for name in &options.selected {
        manifest.push_str(&format!("select {name}\n"));
    }
    bundle.inputs = bundle
        .inventory
        .write(bundle.root.join("inputs.tv"), manifest)?;
    let raw = prepare(&text, &options.selected, abi, triple, layout);
    let (optimized, bytes, disassembly) = bundle.compile(&raw)?;
    let specs = ir_tv::scalar_exports(&raw, abi, &options.selected, &premises)?;
    let asm = asm_tv::bind_object(&disassembly, &bytes, target, abi.darwin)?;
    let code = refine::Code {
        abi,
        raw: &raw,
        optimized: &optimized,
        assembly: &asm,
    };
    let mut certificates = Certificates::new(&bundle, &raw, &optimized, &bytes, &disassembly)?;
    let mut pending = Vec::with_capacity(specs.len());
    for spec in &specs {
        let proof =
            refine::standalone(spec, &code).map_err(|e| format!("TV {}: {e}", spec.path))?;
        pending.push((spec, proof));
    }
    let proof = smt::discharge_ir(&pending, |jobs| {
        for (spec, checker) in &pending {
            certificates.record_ir(spec, checker)?;
        }
        certificates.check(jobs)
    })?;
    let json = Certificates::publish_ir(proof, &original)?;
    print!("{json}");
    Ok(())
}
