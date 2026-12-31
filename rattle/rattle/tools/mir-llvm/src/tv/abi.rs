//! Export only explicitly selected monomorphic functions, with the target C ABI.
//! Darwin requires narrow argument extension. ELF exports accept arbitrary
//! excess bits. Keep the LLVM narrow result convention on Darwin and x86.
//! The lifter checks both definitions and every modeled call site.
use super::contract::{Contracts, Spec};
use super::sym::Param;
use crate::target::Target;

pub(super) const DARWIN_LAYOUT: &str =
    "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32";

#[derive(Clone, Copy)]
pub(super) struct Abi {
    pub target: Target,
    pub darwin: bool,
}

impl Abi {
    pub fn new(target: Target, triple: &str, layout: &str) -> Result<Self, String> {
        let darwin =
            triple.starts_with("arm64-apple-macosx") || triple.starts_with("arm64-apple-macos");
        if darwin {
            let version = triple
                .trim_start_matches("arm64-apple-macos")
                .trim_start_matches('x');
            if !version.chars().all(|c| c.is_ascii_digit() || c == '.')
                || target != Target::Aarch64
                || layout != DARWIN_LAYOUT
            {
                return Err("unrecognized Darwin target or data layout".into());
            }
        } else if target == Target::Riscv64
            || triple != target.triple()
            || layout != target.datalayout()
        {
            return Err(
                "TV requires a supported ARM64 or x86-64 target and its native data layout".into(),
            );
        }
        Ok(Self { target, darwin })
    }

    fn extend(&self, bits: u32, signed: bool) -> &'static str {
        if bits == 0 || bits >= 32 || (!self.darwin && self.target != Target::X86_64) {
            ""
        } else if signed {
            "signext "
        } else {
            "zeroext "
        }
    }

    fn annotate(&self, spec: &Spec, header: &str, params: &str) -> Result<String, String> {
        let sig = &spec.sig;
        let ret = if sig.ret == 0 {
            "void ".into()
        } else {
            format!("i{} ", sig.ret)
        };
        let prefix = header
            .strip_suffix(&ret)
            .ok_or_else(|| format!("unexpected result type of {}", spec.path))?;
        let mut out = format!(
            "{prefix}{}{ret}@{}(",
            self.extend(sig.ret, sig.signed),
            sig.name
        );
        let (args, end) = params
            .split_once(')')
            .ok_or("missing end of argument list")?;
        let args: Vec<_> = if args.is_empty() {
            Vec::new()
        } else {
            args.split(", ").collect()
        };
        if args.len() != sig.params.len() {
            return Err(format!("argument count for {}", spec.path));
        }
        for (i, (p, arg)) in sig.params.iter().zip(args).enumerate() {
            if i > 0 {
                out.push_str(", ")
            }
            match p {
                Param::Ptr { .. } if arg.starts_with("ptr ") => out.push_str(arg),
                Param::Int { bits, signed } => {
                    let ty = format!("i{bits} ");
                    let value = arg
                        .strip_prefix(&ty)
                        .ok_or_else(|| format!("unexpected {} argument {arg}", spec.path))?;
                    out.push_str(&ty);
                    // A System V caller is allowed to leave excess bits
                    // unspecified, including bits 16..31 for a short.
                    // A signext/zeroext promise here would let llc omit
                    // the extension inside the callee.
                    if self.darwin {
                        out.push_str(self.extend(*bits, *signed));
                    }
                    out.push_str(value);
                }
                _ => return Err(format!("unexpected ABI {arg}")),
            }
        }
        out.push(')');
        out.push_str(end);
        Ok(out)
    }

    pub fn export(&self, mut text: String, contracts: &Contracts) -> Result<String, String> {
        for spec in contracts.specs.values() {
            let needle = format!("@\"{}#", spec.path);
            let mut definitions = 0;
            let mut result = String::new();
            for line in text.lines() {
                if let Some((before, tail)) = line.split_once(&needle) {
                    let (hash, after) = tail
                        .split_once('"')
                        .ok_or("malformed LLVM function symbol")?;
                    if hash.len() != 16
                        || !hash.bytes().all(|c| c.is_ascii_hexdigit())
                        || after.contains(&needle)
                    {
                        return Err(format!("unexpected instance name in {line}"));
                    }
                    if let Some(header) = before.strip_prefix("define internal ") {
                        definitions += 1;
                        result.push_str(if self.darwin {
                            "define "
                        } else {
                            "define hidden "
                        });
                        result.push_str(&self.annotate(
                            spec,
                            header,
                            after.strip_prefix('(').ok_or("missing LLVM parameters")?,
                        )?);
                    } else if let Some(args) = after.strip_prefix('(') {
                        if !before.contains("call ") {
                            return Err(format!("unexpected use of {}", spec.path));
                        }
                        result.push_str(&self.annotate(spec, before, args)?);
                    } else {
                        result.push_str(before);
                        result.push('@');
                        result.push_str(&spec.sig.name);
                        result.push_str(after);
                    }
                } else if self.darwin && line.starts_with("attributes #") {
                    // Custom external probes are unsupported by the ARM64
                    // Mach-O backend. The machine validator rejects unproved
                    // stack use on reachable paths.
                    result.push_str(
                        &line
                            .replace(" \"probe-stack\"=\"__chkstk_darwin\"", "")
                            .replace(" \"probe-stack\"=\"inline-asm\"", ""),
                    );
                } else {
                    result.push_str(line);
                }
                result.push('\n');
            }
            if definitions != 1 {
                return Err(format!("expected exactly one definition of {}", spec.path));
            }
            text = result;
        }
        Ok(text)
    }
}
