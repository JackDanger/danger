//! Infer candidate register relations for counted loops. The candidates are
//! not trusted: check *all* their bindings on entry and on every incoming
//! edge. Only those bindings exist when lifting a fresh iteration. In
//! particular, reading flags or scratch registers across an edge fails closed.
use super::*;

struct Cut {
    width: u32,
    fixed: BTreeMap<String, Bv>,
    pointers: Vec<(String, usize, i64)>,
    remaining: Option<(String, bool)>,
    index: Option<String>,
    reverse: Option<(&'static str, &'static str)>,
}

pub(super) struct Cuts<'a> {
    points: BTreeMap<u64, Cut>,
    plan: &'a Plan,
}

impl Cut {
    fn new(width: u32) -> Self {
        Self {
            width,
            fixed: BTreeMap::new(),
            pointers: vec![],
            remaining: None,
            index: None,
            reverse: None,
        }
    }

    fn infer(ctx: &Context<'_>, plan: &Plan, start: u64, end: u64) -> Result<Self> {
        let code = &ctx.code.insns;
        let head = code.get(&start).ok_or("loop starts outside symbol")?;
        let body = || code.range(start..=end).map(|(_, i)| i);
        let mut cut = Self::new(1);
        if let Some(stride) = plan.reverse {
            let [sum, base, n] = ctx.args else {
                return Err("expected accumulator and slice".into());
            };
            if (sum.bits(), base.bits(), n.bits()) != (32, 64, 64) || stride == 0 {
                return Err("invalid reverse scan".into());
            }
            if ctx.target == Target::Aarch64 {
                // LLVM hoists base-stride out of the loop and uses a register
                // offset whose value is the cursor before subtraction.
                let load = body()
                    .find(|i| i.op == "ldrb")
                    .ok_or("no indexed byte load")?;
                let addr = load
                    .args
                    .get(1)
                    .and_then(|s| s.strip_prefix('['))
                    .ok_or("expected indexed load")?;
                let (ptr, _) = addr.split_once(',').ok_or("expected indexed load")?;
                cut.fixed.insert(ptr.into(), base.sub(&lit(64, stride)));
                cut.fixed.insert("x2".into(), n.clone());
                cut.reverse = Some(("x9", "x0"));
            } else {
                cut.fixed.insert("rsi".into(), base.clone());
                cut.fixed.insert("rdx".into(), n.clone());
                cut.reverse = Some(("rax", "rdi"));
            }
            return Ok(cut);
        }

        // Only propose registers defined since the preceding loop. A short
        // slice can enter a tail without executing any earlier vector code.
        // Even a read-only constant from that earlier loop need not be live.
        let preheader = code
            .range(..start)
            .rev()
            .find_map(|(_, i)| {
                let jump = i.op.starts_with('j')
                    || i.op.starts_with("b.")
                    || matches!(i.op.as_str(), "b" | "cbz" | "cbnz" | "tbz" | "tbnz");
                (jump && !i.relocated && branch(i.args.last()?).ok()? < i.pc).then_some(i.next)
            })
            .unwrap_or(ctx.code.start);
        let ptrs: Vec<_> = ctx
            .sig
            .params
            .iter()
            .enumerate()
            .filter_map(|(j, p)| match p {
                Param::Ptr { writable, .. } => Some((j, *writable)),
                _ => None,
            })
            .collect();
        if ptrs.is_empty() {
            return Err("missing slice".into());
        }
        if ctx.target == Target::Aarch64 {
            cut.width = match head.op.as_str() {
                "ldp" => 32,
                "ldr" => 8,
                "ldrb" => 1,
                _ => return Err(format!("unknown loop header at {start:#x}")),
            };
            let mut reads = ptrs.iter().filter(|(_, w)| !*w);
            let mut writes = ptrs.iter().filter(|(_, w)| *w);
            for i in body() {
                match i.op.as_str() {
                    "ldrb" | "ldr" | "ldp" | "strb" | "str" | "stp" => {
                        let is_load = i.op.starts_with("ld");
                        let (arg, _) = if is_load { reads.next() } else { writes.next() }
                            .ok_or("unexpected loop stream")?;
                        let inner = i
                            .args
                            .iter()
                            .find_map(|s| s.strip_prefix('[')?.strip_suffix(']'))
                            .ok_or("unrecognized stream base")?;
                        let (ptr, bias) = match inner.split_once(',') {
                            Some((base, off)) => {
                                let imm = number(off.trim())? as i64;
                                (base.trim(), imm.wrapping_neg())
                            }
                            None => (inner.trim(), 0),
                        };
                        cut.pointers.push((ptr.into(), *arg, bias));
                    }
                    "add" if cut.width > 1 => {
                        if let [reg, same, amount] = i.operands().as_slice()
                            && reg == same
                            && reg.starts_with('x')
                            && number(amount) == Ok(u64::from(cut.width))
                        {
                            cut.index = Some((*reg).into());
                        }
                    }
                    "subs" | "adds" if i.args.first().is_some_and(|r| r.starts_with('x')) => {
                        cut.remaining = Some((i.args[0].clone(), i.op == "adds"));
                    }
                    _ => (),
                }
            }
            if cut.width > 1 {
                // Smaller-width epilogues use the original pointers, the min
                // length, its rounded prefix, and byte broadcasts.
                for &(j, _) in &ptrs {
                    cut.fixed.insert(format!("x{j}"), ctx.args[j].clone());
                }
                let nreg = code
                    .range(..start)
                    .find_map(|(_, i)| {
                        if i.op == "csel" {
                            i.args.first().filter(|s| s.starts_with('x'))
                        } else {
                            None
                        }
                    })
                    .ok_or("no vector length register")?;
                cut.fixed.insert(nreg.clone(), plan.n.clone());
                for (_, i) in code.range(preheader..start) {
                    let args = i.operands();
                    match (i.op.as_str(), args.as_slice()) {
                        ("and", [dst, src, mask]) if *src == nreg && mask.starts_with('#') => {
                            cut.fixed
                                .insert((*dst).into(), plan.n.and(&lit(64, number(mask)?)));
                        }
                        ("movi.16b" | "movi.8b" | "movi", [dst, imm]) => {
                            let bytes = if i.op.ends_with(".8b") || dst.ends_with(".8b") {
                                8
                            } else {
                                16
                            };
                            let key = dst.split('.').next().unwrap_or("");
                            cut.fixed
                                .insert(key.into(), arm::splat(bytes, number(imm)?)?);
                        }
                        _ => (),
                    }
                }
                if let Some((r, _)) = &cut.remaining {
                    cut.fixed.remove(r);
                }
                for (r, _, _) in &cut.pointers {
                    cut.fixed.remove(r);
                }
            }
        } else if matches!(head.op.as_str(), "movdqu" | "movq") {
            // SSE2: one pair of 16-byte vectors, or a single low 8-byte
            // vector. Propose the two corresponding register allocations.
            // These assumptions are checked on every edge just as on ARM.
            let [(dst, true), (src, false)] = ptrs.as_slice() else {
                return Err("expected SIMD map".into());
            };
            let wide = head.op == "movdqu";
            cut.width = if wide { 32 } else { 8 };
            if head.args.get(1).is_some_and(|a| a.contains("[rdx + rsi]")) {
                // Some LLVM versions retain the original stream bases
                // and use a common induction index in both addresses.
                cut.index = Some("rsi".into());
            } else {
                cut.pointers.push(("rsi".into(), *src, 0));
                cut.pointers
                    .push((if wide { "r8" } else { "r9" }.into(), *dst, 0));
                cut.remaining = Some((if wide { "r9" } else { "r8" }.into(), !wide));
            }
            cut.fixed.insert("rdi".into(), ctx.args[*dst].clone());
            cut.fixed.insert("rdx".into(), ctx.args[*src].clone());
            cut.fixed.insert("rcx".into(), plan.n.clone());
            cut.fixed
                .insert("rax".into(), plan.n.and(&lit(64, !(cut.width as u64 - 1))));
            for (_, i) in code.range(preheader..start) {
                if let Some(value) = i.vector
                    && let Some(reg) = i.args.first()
                {
                    cut.fixed.insert(reg.clone(), Bv::lit(128, value));
                }
            }
        } else {
            let abi = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"];
            for &(j, _) in &ptrs {
                cut.pointers
                    .push((abi.get(j).ok_or("stack argument")?.to_string(), j, 0));
            }
            let r = body()
                .find(|i| i.op == "dec")
                .and_then(|i| i.args.first())
                .ok_or("missing decrement")?;
            cut.remaining = Some((r.clone(), false));
            // Some early-return loops keep a preloaded result in RAX.
            for (_, i) in code.range(preheader..start) {
                match (i.op.as_str(), i.operands().as_slice()) {
                    ("mov", ["eax", v]) if number(v).is_ok() => {
                        cut.fixed.insert("rax".into(), lit(32, number(v)?).zext(64));
                    }
                    ("xor", ["eax", "eax"]) => {
                        cut.fixed.insert("rax".into(), lit(64, 0));
                    }
                    _ => (),
                }
            }
        }
        if cut.index.is_none() && (cut.remaining.is_none() || cut.pointers.is_empty()) {
            return Err("unknown counted loop".into());
        }
        Ok(cut)
    }

    // This function defines the relation once. The body starts with exactly
    // this map, and every transition has to establish that same map.
    fn invariant(
        &self,
        ctx: &Context<'_>,
        plan: &Plan,
        pos: &Bv,
        acc: Option<Bv>,
    ) -> Result<Machine> {
        let mut m = Machine::new();
        m.regs = self.fixed.clone();
        if let Some((cursor, sum)) = self.reverse {
            m.write(cursor, pos.clone());
            // High bits of an accumulator are not live. A widened read fails.
            m.write(sum, acc.ok_or("missing accumulator")?);
        }
        if let Some(index) = &self.index {
            m.write(index, pos.clone());
        }
        for (reg, arg, bias) in &self.pointers {
            let base_pos = ctx.args[*arg].add(pos);
            let val = if *bias == 0 {
                base_pos
            } else {
                base_pos.add(&lit(64, *bias as u64))
            };
            m.write(reg, val);
        }
        if let Some((reg, negative)) = &self.remaining {
            let rounded = plan.n.and(&lit(64, !(self.width as u64 - 1)));
            let remaining = rounded.sub(pos);
            m.write(
                reg,
                if *negative {
                    remaining.neg()
                } else {
                    remaining
                },
            );
        }
        Ok(m)
    }
}

impl Cuts<'_> {
    pub(super) fn has(&self, pc: u64) -> bool {
        self.points.contains_key(&pc)
    }

    pub(super) fn edge(&self, pc: u64, mut m: Machine, ctx: &Context<'_>) -> Result<Edge> {
        let cut = &self.points[&pc];
        let (cursor, acc) = if let Some((pos, sum)) = cut.reverse {
            (m.read(pos, 64)?, Some(m.read(sum, 32)?))
        } else if let Some(index) = &cut.index {
            (m.read(index, 64)?, None)
        } else {
            let (reg, arg, bias) = &cut.pointers[0];
            let raw = m.read(reg, 64)?.sub(&ctx.args[*arg]);
            let pos = if *bias == 0 {
                raw
            } else {
                raw.sub(&lit(64, *bias as u64))
            };
            (pos, None)
        };
        let expected = cut.invariant(ctx, self.plan, &cursor, acc.clone())?;
        for (r, x) in expected.regs {
            let actual = m.read(&r, x.bits())?;
            m.state.require(&actual.eqv(&x));
        }
        Ok(Edge {
            state: m.state,
            end: End::Next {
                width: cut.width,
                cursor,
                acc,
            },
        })
    }
}

pub(super) fn segments(ctx: &Context<'_>, plan: &Plan) -> Result<Segments> {
    if plan.n.bits() != 64 {
        return Err("expected 64-bit length".into());
    }
    let mut cuts = Cuts {
        points: BTreeMap::new(),
        plan,
    };
    let mut widths = BTreeSet::new();
    for i in ctx.code.insns.values() {
        if i.relocated
            || !(i.op.starts_with("b.")
                || i.op.starts_with('j')
                || matches!(i.op.as_str(), "b" | "cbnz" | "cbz" | "tbz" | "tbnz"))
        {
            continue;
        }
        let to = branch(i.args.last().ok_or("missing destination")?)?;
        if to > i.pc {
            continue;
        }
        if to <= ctx.code.start {
            return Err("invalid assembly backedge".into());
        }
        let cut = Cut::infer(ctx, plan, to, i.pc)?;
        if !widths.insert(cut.width) || cuts.points.insert(to, cut).is_some() {
            return Err("ambiguous loop cutpoint".into());
        }
    }
    if cuts.points.is_empty() {
        return Err("no counted assembly loop".into());
    }
    let entry = ctx.execute(ctx.code.start, ctx.entry()?, Some(&cuts))?;
    let mut bodies = vec![];
    for (pc, cut) in &cuts.points {
        let m = cut.invariant(ctx, plan, &plan.cursor(), plan.acc())?;
        let edges = ctx.execute(*pc, m, Some(&cuts))?;
        bodies.push(Body {
            width: cut.width,
            edges,
        });
    }
    bodies.sort_by_key(|b| std::cmp::Reverse(b.width));
    Ok(Segments { entry, bodies })
}

#[test]
fn sse_tail_does_not_inherit_constants_from_a_skipped_vector_loop() {
    let len = Param::Int {
        bits: 64,
        signed: false,
    };
    let sig = Sig {
        name: "copy".into(),
        params: vec![
            Param::Ptr {
                len: 1,
                writable: true,
            },
            len.clone(),
            Param::Ptr {
                len: 3,
                writable: false,
            },
            len,
        ],
        ret: 32,
        signed: false,
    };
    let args = sig.args();
    let plan = Plan {
        n: args[1].clone(),
        reverse: None,
    };
    let insn = |pc, op: &str, args: &[&str], vector| Insn {
        pc,
        next: pc + 4,
        op: op.into(),
        args: args.iter().map(|s| s.to_string()).collect(),
        relocated: false,
        vector,
    };
    let code = Code {
        start: 0,
        insns: [
            insn(0, "movdqa", &["xmm3", "xmmword ptr [rip]"], Some(7)),
            insn(4, "movdqu", &["xmm4", "xmmword ptr [rdx + rsi]"], None),
            insn(8, "jne", &["0x4"], None),
            insn(12, "movdqa", &["xmm2", "xmmword ptr [rip]"], Some(9)),
            insn(16, "movq", &["xmm3", "qword ptr [rdx + rsi]"], None),
            insn(20, "jne", &["0x10"], None),
        ]
        .into_iter()
        .map(|i| (i.pc, i))
        .collect(),
    };
    let ctx = Context {
        target: Target::X86_64,
        darwin: false,
        sig: &sig,
        args: &args,
        code,
        backedge_limit: 1,
    };
    let wide = Cut::infer(&ctx, &plan, 4, 8).unwrap();
    assert_eq!(wide.fixed["xmm3"].constant(), Some(7));
    let tail = Cut::infer(&ctx, &plan, 16, 20).unwrap();
    assert_eq!(tail.fixed["xmm2"].constant(), Some(9));
    assert!(!tail.fixed.contains_key("xmm3"));
    let live = tail.invariant(&ctx, &plan, &plan.cursor(), None).unwrap();
    assert!(live.read("xmm3", 128).is_err());
}
