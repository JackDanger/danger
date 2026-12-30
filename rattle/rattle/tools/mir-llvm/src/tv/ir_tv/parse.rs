//! Reader for the LLVM-verified, line-oriented IR emitted by the two stages.
//! This is deliberately a subset. Never strip an arbitrary attribute or metadata
//! attachment: some (e.g. !range, noundef, !alias.scope) change semantics.

use super::*;

pub(super) fn tokens(mut line: &str) -> Result<Vec<&str>> {
    let mut out = Vec::new();
    while !line.is_empty() {
        line = line.trim_start();
        if line.is_empty() || line.starts_with(';') {
            break;
        }
        let q = usize::from(line.starts_with(['@', '%', '!']));
        let len = if let Some(rest) = line[q..].strip_prefix('"') {
            q + 2 + rest.find('"').ok_or("unterminated LLVM name")?
        } else if line.starts_with(['(', ')', '[', ']', '{', '}', ',', ':', '=', '<', '>']) {
            1
        } else {
            line.find(|c: char| c.is_whitespace() || "()[]{},:=<>;\"".contains(c))
                .unwrap_or(line.len())
        };
        ensure(len > 0, "invalid LLVM token")?;
        out.push(&line[..len]);
        line = &line[len..];
    }
    Ok(out)
}

#[derive(Clone, Copy)]
pub(super) struct Cur<'t, 'a>(pub &'t [&'a str]);

impl<'a> Cur<'_, 'a> {
    pub fn next(&mut self) -> Result<&'a str> {
        let (n, rest) = self.0.split_first().ok_or("incomplete LLVM instruction")?;
        self.0 = rest;
        Ok(n)
    }
    pub fn eat(&mut self, s: &str) -> bool {
        if self.0.first() == Some(&s) {
            self.0 = &self.0[1..];
            true
        } else {
            false
        }
    }
    pub fn take(&mut self, s: &str) -> Result<()> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(format!("expected {s} at {:?}", self.0))
        }
    }
    pub fn end(&self) -> Result<()> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(format!("unsupported LLVM suffix {:?}", self.0))
        }
    }
    pub fn num(&mut self) -> Result<u32> {
        self.next()?.parse().map_err(|_| "invalid LLVM size".into())
    }
    pub fn align(&mut self) -> Result<u32> {
        let a = self.num()?;
        ensure(a.is_power_of_two(), "invalid LLVM alignment")?;
        Ok(a)
    }
    pub fn ty(&mut self) -> Result<Ty> {
        if self.eat("void") {
            return Ok(Ty::Void);
        }
        if self.eat("ptr") {
            return Ok(Ty::Ptr);
        }
        if self.eat("{") {
            let bits = self.width()?;
            self.take(",")?;
            self.take("i1")?;
            self.take("}")?;
            return Ok(Ty::Overflow(bits));
        }
        if self.eat("<") {
            let count = self.num()?;
            self.take("x")?;
            let bits = self.width()?;
            self.take(">")?;
            ensure(
                matches!(count, 8 | 16 | 32) && matches!(bits, 1 | 8)
                    || count == 4 && matches!(bits, 1 | 8 | 32),
                "unsupported LLVM vector",
            )?;
            return Ok(Ty::Int(bits, count as usize));
        }
        Ok(Ty::Int(self.width()?, 1))
    }
    pub fn width(&mut self) -> Result<u32> {
        match self.next()? {
            "i1" => Ok(1),
            "i8" => Ok(8),
            "i16" => Ok(16),
            "i32" => Ok(32),
            "i64" => Ok(64),
            ty => Err(format!("unsupported LLVM type {ty}")),
        }
    }
    pub fn attrs(&mut self) -> Result<Attrs> {
        let mut a = Attrs::default();
        loop {
            if self.eat("noundef") {
                continue;
            }
            if self.eat("returned") {
                ensure(!a.returned, "duplicate LLVM returned attribute")?;
                a.returned = true;
            } else if self.eat("range") {
                self.take("(")?;
                let bits = self.width()?;
                let lo = literal(bits, self.next()?)?;
                self.take(",")?;
                let hi = literal(bits, self.next()?)?;
                self.take(")")?;
                ensure(a.range.replace((lo, hi)).is_none(), "duplicate range")?;
            } else if matches!(
                self.0.first(),
                Some(&"dereferenceable" | &"dereferenceable_or_null")
            ) {
                let or_null = self.next()? == "dereferenceable_or_null";
                self.take("(")?;
                let bytes = self
                    .next()?
                    .parse::<u64>()
                    .map_err(|_| "bad LLVM dereferenceable size")?;
                self.take(")")?;
                ensure(
                    bytes > 0 && a.dereferenceable.replace((bytes, or_null)).is_none(),
                    "invalid LLVM dereferenceable attribute",
                )?;
            } else if self.eat("align") {
                ensure(
                    a.align.replace(self.align()?).is_none(),
                    "duplicate LLVM alignment",
                )?;
            } else if self.eat("readnone") {
                // Neither permission follows this pointer through a
                // derived address, private slot, helper call or transfer.
                a.readonly = true;
                a.writeonly = true;
            } else if self.eat("readonly") {
                a.readonly = true
            } else if self.eat("writeonly") {
                a.writeonly = true
            } else if self.eat("noalias") {
                a.noalias = true
            } else if self.eat("nonnull") {
                a.nonnull = true
            } else if self.eat("nocapture") {
                // The emitter still uses the legacy spelling. This
                // subset cannot return a pointer, write it to caller storage,
                // cast it to an integer, or pass it to an opaque call.
                ensure(!a.nocapture, "duplicate LLVM capture attribute")?;
                a.nocapture = true;
            } else if self.eat("captures") {
                ensure(!a.nocapture, "duplicate LLVM capture attribute")?;
                self.take("(")?;
                self.take("none")?;
                self.take(")")?;
                a.nocapture = true;
            } else if self.eat("signext") {
                ensure(
                    a.signed.replace(true).is_none(),
                    "conflicting LLVM ABI extensions",
                )?;
            } else if self.eat("zeroext") {
                ensure(
                    a.signed.replace(false).is_none(),
                    "conflicting LLVM ABI extensions",
                )?;
            } else {
                break;
            }
        }
        Ok(a)
    }
}

pub(super) fn literal(bits: u32, text: &str) -> Result<Bv> {
    let n = match text {
        "true" if bits == 1 => 1,
        "false" if bits == 1 => 0,
        _ => text
            .parse::<i128>()
            .map_err(|_| format!("invalid LLVM i{bits} value {text}"))?,
    };
    ensure(
        n >= -(1i128 << (bits - 1)) && n < (1i128 << bits),
        "LLVM literal out of range",
    )?;
    Ok(Bv::lit(bits, n as u128))
}

#[derive(Debug, Default)]
pub(super) struct Attrs {
    pub returned: bool,
    pub range: Option<(Bv, Bv)>,
    pub signed: Option<bool>,
    pub nonnull: bool,
    pub dereferenceable: Option<(u64, bool)>,
    pub align: Option<u32>,
    pub readonly: bool,
    pub writeonly: bool,
    pub noalias: bool,
    pub nocapture: bool,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub(super) enum Ty {
    Void,
    Ptr,
    Int(u32, usize),
    Overflow(u32),
}

impl Ty {
    pub fn bytes(self) -> Result<u32> {
        match self {
            Self::Ptr => Ok(8),
            Self::Int(b, n) if b >= 8 => Ok(b / 8 * n as u32),
            _ => Err("unsupported LLVM memory type".into()),
        }
    }
}

pub(super) struct Module<'a> {
    pub(super) defs: BTreeMap<&'a str, Vec<&'a str>>,
    attrs: BTreeMap<&'a str, &'a str>,
    decls: BTreeMap<&'a str, &'a str>,
    pub globals: BTreeSet<&'a str>,
    pub metadata: BTreeMap<&'a str, &'a str>,
}
pub(super) struct Function<'a> {
    pub params: Vec<(String, Ty, Attrs)>,
    pub ret: Ty,
    pub attrs: Attrs,
    pub allow_read: bool,
    pub allow_write: bool,
    pub internal: bool,
    pub hidden: bool,
    pub willreturn: bool,
    pub blocks: BTreeMap<&'a str, Vec<Inst<'a>>>,
    pub entry: &'a str,
    pub lifetimes: BTreeSet<&'a str>,
}
pub(super) struct Inst<'a> {
    pub dest: Option<&'a str>,
    pub op: &'a str,
    pub args: Vec<&'a str>,
}
impl<'a> Module<'a> {
    pub fn new(text: &'a str, target: Target, darwin: bool) -> Result<Self> {
        ensure(target != Target::Riscv64, "unsupported LLVM ABI")?;
        ensure(
            !darwin || target == Target::Aarch64,
            "invalid Darwin target",
        )?;
        let mut have_layout = false;
        let mut have_triple = false;
        let mut m = Self {
            defs: BTreeMap::new(),
            attrs: BTreeMap::new(),
            decls: BTreeMap::new(),
            globals: BTreeSet::new(),
            metadata: BTreeMap::new(),
        };
        let mut lines = text.lines().map(str::trim);
        while let Some(line) = lines.next() {
            if line.starts_with("define ") {
                let name = tokens(line)?
                    .into_iter()
                    .find(|t| t.starts_with('@'))
                    .ok_or("missing LLVM function name")?;
                let mut body = vec![line];
                loop {
                    let l = lines.next().ok_or("unterminated LLVM function")?;
                    if l == "}" {
                        break;
                    }
                    ensure(!l.starts_with("define "), "nested LLVM definition")?;
                    body.push(l);
                }
                ensure(
                    m.defs.insert(name, body).is_none(),
                    "duplicate LLVM function",
                )?;
            } else if line.starts_with("declare ") && line.contains("@llvm.") {
                let name = tokens(line)?
                    .into_iter()
                    .find(|t| t.starts_with('@'))
                    .ok_or("missing LLVM declaration name")?;
                ensure(
                    m.decls.insert(name, line).is_none(),
                    "duplicate LLVM declaration",
                )?;
            } else if line.starts_with("attributes ") {
                let id = line
                    .split_whitespace()
                    .nth(1)
                    .ok_or("missing LLVM attribute group")?;
                ensure(
                    m.attrs.insert(id, line).is_none(),
                    "duplicate LLVM attribute group",
                )?;
            } else if line.starts_with('@') && line.contains(" = internal constant [") {
                let ts = tokens(line)?;
                if let [name, "=", "internal", "constant", "[", ..] = ts.as_slice() {
                    m.globals.insert(*name);
                }
            } else if let Some(id) = line.split_whitespace().next()
                && id
                    .strip_prefix('!')
                    .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
            {
                ensure(
                    m.metadata.insert(id, line).is_none(),
                    "duplicate LLVM metadata",
                )?;
            } else if line.starts_with("target") {
                let ts = tokens(line)?;
                let ["target", key, "=", value] = ts.as_slice() else {
                    return Err("malformed LLVM target".into());
                };
                let value = value
                    .strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .ok_or("invalid LLVM target")?;
                match *key {
                    "datalayout" if !have_layout => {
                        let expected = if darwin {
                            crate::tv::abi::DARWIN_LAYOUT
                        } else {
                            target.datalayout()
                        };
                        ensure(
                            value == expected,
                            "LLVM data layout does not match the target",
                        )?;
                        have_layout = true;
                    }
                    "triple" if !have_triple => {
                        let compatible = if darwin {
                            value.strip_prefix("arm64-apple-macos").is_some_and(|ver| {
                                ver.trim_start_matches('x')
                                    .chars()
                                    .all(|c| c.is_ascii_digit() || c == '.')
                            })
                        } else {
                            value == target.triple()
                        };
                        ensure(compatible, "LLVM target triple does not match the ABI")?;
                        have_triple = true;
                    }
                    _ => return Err("unexpected LLVM target directive".into()),
                }
            } else {
                // A continuation line could add a semantic attribute to the
                // preceding declaration. Accept canonical top-level records
                // only, and in particular no module-level inline assembly.
                ensure(
                    line.is_empty()
                        || line.starts_with([';', '@', '!'])
                        || line.starts_with("declare ")
                        || line.starts_with("source_filename = "),
                    "unsupported LLVM top-level syntax",
                )?;
            }
        }
        ensure(
            have_layout == have_triple,
            "incomplete LLVM target directives",
        )?;
        Ok(m)
    }

    // A declaration can add its own preconditions, even on an intrinsic.
    // Only use the plain declarations and the canonical forms produced by
    // opt for these intrinsics. Instructions check operand types separately.
    pub fn intrinsic(&self, name: &str, arity: usize) -> Result<()> {
        let decl = *self
            .decls
            .get(name)
            .ok_or_else(|| format!("undeclared LLVM intrinsic {name}"))?;
        let (sig, group) = if let Some((sig, group)) = decl.rsplit_once(' ')
            && group.starts_with('#')
        {
            let attrs = self
                .attrs
                .get(group)
                .ok_or("missing LLVM intrinsic attributes")?;
            (
                sig,
                Some(attrs.split_once(" = ").ok_or("bad intrinsic attributes")?.1),
            )
        } else {
            (decl, None)
        };
        if name.starts_with("@llvm.lifetime.") {
            let expected_arity = if sig.contains("(i64 immarg,") { 2 } else { 1 };
            ensure(arity == expected_arity, "mismatched lifetime declaration")?;
        }
        let pure = "{ nocallback nofree nosync nounwind speculatable willreturn memory(none) }";
        let total = "{ nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }";
        if let Some((_, _, bits)) = overflow_intrinsic(name) {
            // mir-llvm writes {i32, i1}, while opt prints { i32, i1 }.
            // Compare tokens, including both field and operand widths.
            let decl = format!("declare {{i{bits}, i1}} {name}(i{bits}, i{bits})");
            let valid = group.is_none_or(|attrs| {
                let attrs = attrs
                    .strip_prefix("{ mustprogress ")
                    .or_else(|| attrs.strip_prefix("{ "));
                attrs.is_some_and(|s| s == &pure[2..] || s == &total[2..])
            });
            return ensure(
                arity == 2 && valid && tokens(sig)? == tokens(&decl)?,
                "unexpected LLVM overflow intrinsic declaration",
            );
        }
        if let Some((op, bits)) = scalar_intrinsic(name) {
            let (n, params) = match op {
                "ctpop" | "bswap" => (1, format!("i{bits}")),
                "abs" => (2, format!("i{bits}, i1 immarg")),
                "fshl" | "fshr" => (3, format!("i{bits}, i{bits}, i{bits}")),
                _ => (2, format!("i{bits}, i{bits}")),
            };
            return ensure(
                arity == n
                    && sig == format!("declare i{bits} {name}({params})")
                    && group.is_none_or(|g| g == pure || (op != "abs" && g == total)),
                "unexpected LLVM scalar intrinsic declaration",
            );
        }
        let expected = match sig {
            "declare void @llvm.assume(i1 noundef)" | "declare void @llvm.assume(i1)" => {
                "{ mustprogress nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }"
            }
            "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)"
            | "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)"
            | "declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg)"
            | "declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg)"
            | "declare void @llvm.memmove.p0.p0.i64(ptr writeonly captures(none), ptr readonly captures(none), i64, i1 immarg)"
            | "declare void @llvm.memmove.p0.p0.i64(ptr nocapture writeonly, ptr nocapture readonly, i64, i1 immarg)" =>
            {
                return ensure(
                    arity == 4
                        && matches!(
                            group,
                            None | Some(
                                "{ mustprogress nocallback nofree nounwind willreturn memory(argmem: readwrite) }"
                            ) | Some(
                                "{ nocallback nofree nounwind willreturn memory(argmem: readwrite) }"
                            )
                        ),
                    "unsupported LLVM transfer declaration",
                );
            }
            "declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture)"
            | "declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture)"
            | "declare void @llvm.lifetime.start.p0(ptr captures(none))"
            | "declare void @llvm.lifetime.end.p0(ptr captures(none))" => {
                "{ nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }"
            }
            "declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>)" => pure,
            _ => return Err(format!("unsupported LLVM intrinsic declaration {decl}")),
        };
        ensure(
            group.is_none_or(|a| a == expected),
            "unsupported LLVM intrinsic attributes",
        )
    }

    pub fn function(&self, name: &str) -> Result<Function<'a>> {
        let body = self
            .defs
            .get(name)
            .ok_or_else(|| format!("missing LLVM definition {name}"))?;
        let header = tokens(body[0])?;
        let mut h = Cur(&header);
        h.take("define")?;
        let internal = h.eat("internal");
        let hidden = h.eat("hidden");
        let attrs = h.attrs()?;
        ensure(!attrs.returned, "LLVM returned is a parameter attribute")?;
        let ret = h.ty()?;
        h.take(name)?;
        h.take("(")?;
        let mut params = Vec::new();
        let mut names = BTreeSet::new();
        if !h.eat(")") {
            loop {
                let ty = h.ty()?;
                let attr = h.attrs()?;
                let param = h.next()?;
                ensure(
                    param.starts_with('%') && names.insert(param),
                    "bad LLVM parameter",
                )?;
                params.push((param.to_string(), ty, attr));
                if h.eat(")") {
                    break;
                }
                h.take(",")?;
            }
        }
        h.eat("local_unnamed_addr");
        h.eat("inlinehint");
        let mut allow_read = true;
        let mut allow_write = true;
        let mut willreturn = false;
        if h.0.first().is_some_and(|s| s.starts_with('#')) {
            let group = self
                .attrs
                .get(h.next()?)
                .ok_or("undefined LLVM attribute group")?;
            let ts = tokens(group)?;
            let mut a = Cur(&ts);
            a.take("attributes")?;
            a.next()?;
            a.take("=")?;
            a.take("{")?;
            while !a.eat("}") {
                match a.next()? {
                    "mustprogress" | "nofree" | "norecurse" | "nosync" | "nounwind" => {}
                    "willreturn" => willreturn = true,
                    "\"frame-pointer\"" => {
                        a.take("=")?;
                        a.take("\"non-leaf\"")?;
                    }
                    "\"probe-stack\"" => {
                        a.take("=")?;
                        a.take("\"inline-asm\"")?;
                    }
                    "memory" => {
                        a.take("(")?;
                        allow_read = false;
                        allow_write = false;
                        if a.eat("argmem") {
                            a.take(":")?;
                            let access = a.next()?;
                            allow_read = matches!(access, "read" | "readwrite");
                            allow_write = matches!(access, "write" | "readwrite");
                            a.eat(",");
                        }
                        if a.eat("inaccessiblemem") {
                            a.take(":")?;
                            a.take("write")?;
                        } else {
                            a.eat("none");
                        }
                        a.take(")")?;
                    }
                    x => return Err(format!("unsupported LLVM attribute {x}")),
                }
            }
            a.end()?;
        }
        h.take("{")?;
        h.end()?;
        let mut blocks = BTreeMap::new();
        let mut entry = "";
        let mut current = None;
        let mut lifetimes = BTreeSet::new();
        let mut lines = body[1..].iter();
        while let Some(line) = lines.next() {
            let mut t = tokens(line)?;
            if t.is_empty() {
                continue;
            }
            if let [label, ":"] = t.as_slice() {
                let label = *label;
                if entry.is_empty() {
                    entry = label;
                }
                ensure(
                    blocks.insert(label, Vec::new()).is_none(),
                    "duplicate LLVM block",
                )?;
                current = Some(label);
                continue;
            }
            if t.first() == Some(&"switch") {
                while t.last() != Some(&"]") {
                    t.extend(tokens(lines.next().ok_or("unterminated LLVM switch")?)?);
                }
            }
            let mut c = Cur(&t);
            let dest = if c.0.first().is_some_and(|t| t.starts_with('%')) {
                let id = c.next()?;
                ensure(names.insert(id), "duplicate LLVM definition")?;
                c.take("=")?;
                Some(id)
            } else {
                None
            };
            let tail = c.eat("tail");
            let op = *c.0.first().ok_or("missing LLVM opcode")?;
            c.next()?;
            // The optimizer can turn a panic into a fastcc tail call
            // followed by unreachable. Keep an unsupported operation in
            // the block. Only a proof excluding the entire path may omit it.
            ensure(!tail || op == "call", "invalid LLVM tail marker")?;
            let op = if tail {
                // A call may have a return range before its result type.
                // Inspect the actual callee after those attributes, leaving
                // the original cursor intact for the semantic checks.
                let mut probe = c;
                let name = probe
                    .attrs()
                    .and_then(|_| probe.ty())
                    .and_then(|_| probe.next());
                match name {
                    Ok(s)
                        if scalar_intrinsic(s).is_some()
                            || overflow_intrinsic(s).is_some()
                            || matches!(s, "@llvm.assume" | "@llvm.vector.reduce.add.v4i32") =>
                    {
                        op
                    }
                    _ => "unmodeled.tail",
                }
            } else {
                op
            };
            if op == "call" && c.0.get(1) == Some(&"@llvm.lifetime.start.p0") {
                let slot =
                    c.0.iter()
                        .find(|t| t.starts_with('%'))
                        .ok_or("invalid LLVM lifetime")?;
                lifetimes.insert(*slot);
            }
            // LLVM omits the label of an unnamed entry. No edge may
            // target it, and references to it in phi nodes must still
            // resolve. Use an impossible label for the straight-line case.
            if current.is_none() {
                entry = "\0entry";
                blocks.insert(entry, Vec::new());
                current = Some(entry);
            }
            let block = blocks
                .get_mut(current.ok_or("unlabelled LLVM entry")?)
                .ok_or("missing block")?;
            block.push(Inst {
                dest,
                op,
                args: c.0.to_vec(),
            });
        }
        ensure(!entry.is_empty(), "empty LLVM function")?;
        Ok(Function {
            params,
            attrs,
            ret,
            blocks,
            entry,
            internal,
            hidden,
            allow_read,
            allow_write,
            willreturn,
            lifetimes,
        })
    }
}
