//! Inductive stream cutpoints. Shape discovery only proposes a relation.
//! Every incoming edge, including backedges and vector-to-scalar transitions,
//! must establish it. Restarting a body drops all unmodeled stack cells and
//! registers, so a later read of any such value is a hard failure.

use super::*;

type Graph = BTreeMap<String, BTreeSet<String>>;

fn reachable(graph: &Graph, start: &str, avoid: Option<&str>) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut pending = vec![start.to_owned()];
    while let Some(n) = pending.pop() {
        if Some(n.as_str()) != avoid
            && seen.insert(n.clone())
            && let Some(succ) = graph.get(&n)
        {
            pending.extend(succ.iter().cloned())
        }
    }
    seen
}

#[derive(PartialEq, Eq)]
enum Location {
    Reg(String),
    Slot(usize, u32),
}
impl Location {
    fn initialize(&self, f: &mut Frame, x: Bv) -> Result<()> {
        let v = Val::scalar(x);
        match self {
            Self::Reg(id) => {
                f.regs.insert(id.clone(), v);
            }
            Self::Slot(i, k) => {
                let slot = f.stack.get_mut(*i).ok_or("missing LLVM induction slot")?;
                slot.cells.insert(*k, v);
            }
        }
        Ok(())
    }
    fn read(&self, f: &mut Frame, bits: u32) -> Result<Bv> {
        let value = match self {
            Self::Reg(id) => f.regs.get(id),
            Self::Slot(i, k) => f.stack.get(*i).and_then(|s| s.cells.get(k)),
        }
        .ok_or("absent LLVM loop-carried value")?;
        let lane = value.lane()?;
        ensure(lane.x.bits() == bits, "invalid LLVM loop-carried width")?;
        f.state.require(&lane.ok);
        Ok(lane.x.clone())
    }
}

struct Cut {
    label: String,
    width: u32,
    cursor: Location,
    acc: Option<Location>,
    // For the unoptimized reverse loop the slot already holds cursor-stride.
    bias: u64,
    template: Frame,
    scratch: BTreeSet<usize>,
}

fn register(inst: &Inst) -> Result<Location> {
    Ok(Location::Reg(inst.dest.ok_or("unnamed LLVM phi")?.into()))
}
fn slot(frame: &Frame, name: &str) -> Result<Location> {
    let p = frame.regs.get(name).ok_or("missing LLVM slot")?.ptr()?;
    let Origin::Stack(i) = p.origin else {
        return Err("nonlocal LLVM loop counter".into());
    };
    ensure(p.offset.constant() == Some(0), "non-base LLVM loop slot")?;
    Ok(Location::Slot(i, 0))
}

impl Cut {
    fn carried(&self, loc: &Location) -> bool {
        loc == &self.cursor || self.acc.as_ref() == Some(loc)
    }
    fn restart(&self, plan: &Plan) -> Result<Frame> {
        let mut frame = self.template.clone();
        self.cursor.initialize(
            &mut frame,
            plan.cursor().sub(&Bv::lit(64, self.bias.into())),
        )?;
        if let Some(acc) = &self.acc {
            acc.initialize(&mut frame, plan.acc().ok_or("missing LLVM accumulator")?)?;
        }
        Ok(frame)
    }
    fn incoming(&self, mut frame: Frame) -> Result<Edge> {
        let index = self.cursor.read(&mut frame, 64)?;
        let cursor = index.add(&Bv::lit(64, self.bias.into()));
        frame.state.require(&index.ule(&cursor));
        let acc = self
            .acc
            .as_ref()
            .map(|loc| loc.read(&mut frame, 32))
            .transpose()?;
        let s = &mut frame.state;
        for (id, expected) in &self.template.regs {
            if !self.carried(&Location::Reg(id.clone())) {
                let actual = frame
                    .regs
                    .get(id)
                    .ok_or_else(|| format!("missing LLVM live-in {id}"))?;
                equivalent(s, actual, expected)?;
            }
        }
        ensure(
            frame.stack.len() == self.template.stack.len(),
            "inconsistent LLVM stack",
        )?;
        for (i, (actual, expected)) in frame.stack.iter().zip(&self.template.stack).enumerate() {
            ensure(
                (actual.size, actual.align, actual.active)
                    == (expected.size, expected.align, expected.active),
                "inconsistent LLVM slot or lifetime",
            )?;
            for (k, v) in &expected.cells {
                if !self.carried(&Location::Slot(i, *k)) {
                    equivalent(s, actual.cells.get(k).ok_or("missing LLVM live slot")?, v)?;
                }
            }
        }
        Ok(Edge {
            state: frame.state,
            end: End::Next {
                width: self.width,
                cursor,
                acc,
            },
        })
    }
}

fn equivalent(s: &mut State, actual: &Val, expected: &Val) -> Result<()> {
    ensure(actual.ty() == expected.ty(), "LLVM live-in type changed")?;
    actual.demand(s);
    expected.demand(s);
    match (actual, expected) {
        (Val::Ptr(a), Val::Ptr(b)) => {
            ensure(
                a.origin == b.origin && a.read == b.read && a.write == b.write,
                "LLVM loop pointer provenance changed",
            )?;
            s.require(&a.offset.eqv(&b.offset));
        }
        (Val::Int(a), Val::Int(b)) => {
            for (x, y) in a.iter().zip(b) {
                s.require(&x.x.eqv(&y.x))
            }
        }
        _ => return Err("unsupported LLVM live-in type".into()),
    }
    Ok(())
}

impl Engine<'_> {
    // Only context-free expressions over original arguments and constants
    // can survive in the restart frame. In particular the old heap cannot.
    fn template(&self, f: &Function, initial: &Frame, graph: &Graph, label: &str) -> Result<Frame> {
        let mut frame = initial.clone();
        frame.state = State::new();
        for i in &f.blocks[f.entry] {
            if i.op == "alloca" {
                self.instruction(f, &mut frame, i, true)?
            }
        }
        for (&block, ops) in &f.blocks {
            if block == label || reachable(graph, f.entry, Some(block)).contains(label) {
                continue;
            }
            for i in ops {
                if i.op == "call" && i.args.get(1) == Some(&"@llvm.umin.i64") {
                    let mut c = Cur(&i.args);
                    c.take("i64")?;
                    c.take("@llvm.umin.i64")?;
                    c.take("(")?;
                    let a = frame.typed(&self.module, &mut c)?;
                    c.take(",")?;
                    let b = frame.typed(&self.module, &mut c)?;
                    c.take(")")?;
                    c.end()?;
                    let v = intrinsic("@llvm.umin.i64", &[a, b], Ty::Int(64, 1))?;
                    frame.assign(i.dest, v)?;
                }
            }
        }
        for (&block, ops) in &f.blocks {
            if block == label || reachable(graph, f.entry, Some(block)).contains(label) {
                continue;
            }
            for i in ops {
                if i.op == "and" && i.args.first() == Some(&"i64") {
                    self.instruction(f, &mut frame, i, false)?;
                }
            }
        }
        Ok(frame)
    }

    fn cuts(&self, f: &Function, initial: &Frame, plan: &Plan) -> Result<Vec<Cut>> {
        ensure(
            !f.willreturn && f.blocks.len() <= 128,
            "unsupported LLVM loop function",
        )?;
        let mut graph = Graph::new();
        for (&name, block) in &f.blocks {
            let term = block.last().ok_or("empty LLVM block")?;
            let mut succ = BTreeSet::new();
            if matches!(term.op, "br" | "switch") {
                for pair in term.args.windows(2) {
                    if pair[0] == "label" {
                        succ.insert(pair[1].strip_prefix('%').ok_or("invalid LLVM edge")?.into());
                    }
                }
            }
            graph.insert(name.into(), succ);
        }
        let mut cuts = Vec::new();
        let live = reachable(&graph, f.entry, None);
        let mut done = BTreeSet::new();
        for name in &live {
            if done.contains(name) {
                continue;
            }
            let members: BTreeSet<_> = reachable(&graph, name, None)
                .into_iter()
                .filter(|n| reachable(&graph, n, None).contains(name))
                .collect();
            done.extend(members.iter().cloned());
            let successors = graph.get(name).ok_or("missing LLVM successor")?;
            if members.len() == 1 && !successors.contains(name) {
                continue;
            }
            let entries: BTreeSet<_> = graph
                .iter()
                .filter(|(n, _)| live.contains(*n) && !members.contains(*n))
                .flat_map(|(_, succ)| succ.intersection(&members))
                .collect();
            ensure(entries.len() == 1, "irreducible LLVM loop")?;
            let header = entries.first().ok_or("missing LLVM loop header")?.as_str();
            let ops = &f.blocks[header];
            let phis: Vec<_> = ops.iter().take_while(|i| i.op == "phi").collect();
            let reverse = plan.reverse.is_some();
            let (label, cursor, acc, bias) = if phis.is_empty() {
                // Unpromoted scalar loops have a private induction slot. Cut
                // on the in-loop successor, after the actual condition.
                let succ: Vec<_> = graph[header].intersection(&members).collect();
                ensure(succ.len() == 1, "ambiguous LLVM loop body")?;
                let label = succ[0].as_str();
                let frame = self.template(f, initial, &graph, label)?;
                let load = ops.first().ok_or("missing LLVM induction load")?;
                ensure(
                    load.op == "load" && load.args.starts_with(&["i64", ",", "ptr"]),
                    "no LLVM induction slot",
                )?;
                let cursor = slot(
                    &frame,
                    load.args.get(3).ok_or("missing LLVM induction pointer")?,
                )?;
                let acc = if reverse {
                    let a = f.blocks[label]
                        .iter()
                        .find(|i| i.op == "load" && i.args.starts_with(&["i32", ",", "ptr"]))
                        .ok_or("missing LLVM accumulator load")?;
                    Some(slot(
                        &frame,
                        a.args.get(3).ok_or("missing LLVM accumulator pointer")?,
                    )?)
                } else {
                    None
                };
                (label, cursor, acc, plan.reverse.unwrap_or(0))
            } else {
                ensure(
                    phis.len() == 1 + usize::from(reverse),
                    "unsupported LLVM carried state",
                )?;
                let find = |ty: &str| -> Result<Location> {
                    let i = phis
                        .iter()
                        .find(|i| i.args.first() == Some(&ty))
                        .ok_or("missing LLVM induction phi")?;
                    register(i)
                };
                (
                    header,
                    find("i64")?,
                    if reverse { Some(find("i32")?) } else { None },
                    0,
                )
            };
            let mut width = 0;
            for member in &members {
                for op in &f.blocks[member.as_str()] {
                    if op.op == "store" && op.args.first() == Some(&"<") {
                        width += Cur(&op.args).ty()?.bytes()?;
                    }
                }
            }
            let width = width.max(1);
            ensure(
                matches!(width, 1 | 8 | 16 | 32) && (!reverse || width == 1),
                "unsupported LLVM vector stride",
            )?;
            let template = self.template(f, initial, &graph, label)?;
            // A slot used for an earlier length calculation may be recycled
            // as scratch inside the loop. Drop those initializers. Every load
            // must then be preceded by a new definition along its own path.
            let mut scratch = BTreeSet::new();
            for member in &members {
                for op in &f.blocks[member.as_str()] {
                    if op.op == "store"
                        && let Some(pair) = op.args.windows(3).find(|w| w[..2] == [",", "ptr"])
                        && let Ok(Location::Slot(i, _)) = slot(&template, pair[2])
                    {
                        scratch.insert(i);
                    }
                }
            }
            cuts.push(Cut {
                label: label.into(),
                width,
                cursor,
                acc,
                bias,
                template,
                scratch,
            });
        }
        cuts.sort_by_key(|c| std::cmp::Reverse(c.width));
        ensure(
            !cuts.is_empty()
                && cuts.last().is_some_and(|c| c.width == 1)
                && cuts.windows(2).all(|p| p[0].width > p[1].width),
            "unsupported LLVM loop structure",
        )?;
        Ok(cuts)
    }

    fn seed_stack(&self, cut: &mut Cut, entry: &[Stop], plan: &Plan) -> Result<()> {
        if !matches!(cut.cursor, Location::Slot(..)) {
            return Ok(());
        }
        let inputs: Vec<_> = entry
            .iter()
            .filter_map(|s| match s {
                Stop::Cut(label, f) if label == &cut.label => Some(f),
                _ => None,
            })
            .collect();
        let seed = inputs.first().ok_or("unreachable LLVM stack cutpoint")?;
        ensure(
            inputs
                .iter()
                .all(|f| f.stack.len() == cut.template.stack.len()),
            "bad LLVM stack initialization",
        )?;
        for (i, slot) in seed.stack.iter().enumerate() {
            for (&k, v) in &slot.cells {
                if cut.scratch.contains(&i) || cut.carried(&Location::Slot(i, k)) {
                    continue;
                }
                let canonical = match v {
                    Val::Ptr(p) if p.offset.constant() == Some(0) => {
                        let mut q = p.clone();
                        q.ok = Bv::bool(true);
                        Val::Ptr(q)
                    }
                    Val::Int(xs) if xs.len() == 1 && xs[0].x.bits() >= 32 => {
                        let x = &xs[0].x;
                        if x.constant().is_none() && !self.args.contains(x) {
                            continue;
                        }
                        let differs = inputs.iter().any(|f| {
                            f.stack[i]
                                .cells
                                .get(&k)
                                .and_then(|v| v.lane().ok())
                                .is_none_or(|l| &l.x != x)
                        });
                        if differs && x.bits() == 64 {
                            Val::scalar(plan.n.clone())
                        } else {
                            Val::scalar(x.clone())
                        }
                    }
                    _ => continue,
                };
                cut.template.stack[i].cells.insert(k, canonical);
            }
        }
        Ok(())
    }

    fn edges(&self, stops: Vec<Stop>, cuts: &[Cut]) -> Result<Vec<Edge>> {
        stops
            .into_iter()
            .map(|stop| {
                if let Stop::Cut(label, frame) = stop {
                    let cut = cuts
                        .iter()
                        .find(|c| c.label == label)
                        .ok_or("unknown LLVM cutpoint")?;
                    return cut.incoming(frame);
                }
                let exit = stop.exit(self.sig.ret)?;
                Ok(Edge {
                    state: exit.state,
                    end: End::Ret(exit.value),
                })
            })
            .collect()
    }
}

pub fn segments(
    text: &str,
    sig: &Sig,
    args: &[Bv],
    target: Target,
    darwin: bool,
    plan: &Plan,
) -> Result<Segments> {
    let e = Engine::new(text, sig, args, target, darwin)?;
    let (f, initial) = e.root()?;
    let mut cuts = e.cuts(&f, &initial, plan)?;
    let labels = cuts.iter().map(|c| c.label.clone()).collect();
    let stops = e.run(&f, initial, None, &labels, 0)?;
    for c in &mut cuts {
        e.seed_stack(c, &stops, plan)?
    }
    let entry = e.edges(stops, &cuts)?;
    let mut bodies = Vec::new();
    for c in &cuts {
        let stops = e.run(&f, c.restart(plan)?, Some(&c.label), &labels, 0)?;
        bodies.push(Body {
            width: c.width,
            edges: e.edges(stops, &cuts)?,
        })
    }
    Ok(Segments { entry, bodies })
}
