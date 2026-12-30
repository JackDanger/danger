//! Structured MIR cutpoints. Preserve the complete initialized environment at
//! the loop header, except for the cursor and optional accumulator. All other
//! locals start uninitialized on every iteration. A use before assignment thus
//! fails, even if the first pass happened to leave a useful value in a slot.
use super::*;

// Reused compiler temporaries can be initialized in the prefix and then
// overwritten by the loop. Forget them at the cut. This is safe precisely
// because reading a forgotten slot before assignment is rejected.
fn forget_written(body: &[Statement], locals: &mut [Option<Value>]) -> Result<()> {
    for s in body {
        match s {
            Statement::Assign(i, _) | Statement::Call(i, _, _) => {
                *locals.get_mut(*i as usize).ok_or("bad loop local")? = None;
            }
            Statement::Block(b) => forget_written(b, locals)?,
            Statement::Cond(_, t, e) => {
                forget_written(t, locals)?;
                forget_written(e, locals)?;
            }
            Statement::Switch(_, arms, other) => {
                for arm in arms {
                    forget_written(&arm.body, locals)?
                }
                forget_written(other, locals)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn equal(a: &Value, b: &Value) -> Result<Bv> {
    match (a, b) {
        (Value::Word(s, x), Value::Word(t, y)) if s == t && x.bits() == y.bits() => Ok(x.eqv(y)),
        (Value::Aggregate(x, xs), Value::Aggregate(y, ys)) if x == y && xs.len() == ys.len() => xs
            .iter()
            .zip(ys)
            .try_fold(Bv::bool(true), |ok, (x, y)| Ok(ok.and(&equal(x, y)?))),
        (Value::Pointer { base: x, offset: i }, Value::Pointer { base: y, offset: j })
            if x == y =>
        {
            Ok(i.eqv(j))
        }
        (Value::Static(x), Value::Static(y)) if x == y => Ok(Bv::bool(true)),
        (Value::Unit, Value::Unit) => Ok(Bv::bool(true)),
        _ => Err("MIR live-in value changed type or provenance".into()),
    }
}

struct Cut<'a> {
    function: &'a Function,
    guard: &'a [Statement],
    test: Operand,
    iteration: &'a [Statement],
    suffix: &'a [Statement],
    index: Local,
    accumulator: Option<Local>,
    plan: Plan,
}

impl Cut<'_> {
    fn next(&self, mut f: Frame, basis: &Frame) -> Result<Edge> {
        for (i, live) in basis.locals.iter().enumerate() {
            if i == self.index as usize || self.accumulator == Some(i as u32) {
                continue;
            }
            if let Some(v) = live {
                let actual = f.locals[i].as_ref().ok_or("missing live MIR local")?;
                f.state.require(&equal(actual, v)?);
            }
        }
        let i = f.word(Operand::Copy(self.index))?;
        if i.bits() != 64 {
            return Err("MIR cursor is not usize".into());
        }
        let delta = Bv::lit(64, self.plan.reverse.unwrap_or(0).into());
        let cursor = i.add(&delta);
        f.state.require(&cursor.uge(&i));
        let acc = self
            .accumulator
            .map(|v| f.word(Operand::Copy(v)))
            .transpose()?;
        Ok(Edge {
            state: f.state,
            end: End::Next {
                width: 1,
                cursor,
                acc,
            },
        })
    }

    fn finish(&self, m: &mut Machine<'_>, f: Frame, out: &mut Vec<Edge>) -> Result<()> {
        for row in m.body(self.function, self.suffix, vec![f], 0)? {
            let exit = row.exit(m.spec.sig.ret)?;
            out.push(Edge {
                state: exit.state,
                end: End::Ret(exit.value),
            });
        }
        Ok(())
    }

    fn guard(&self, m: &mut Machine<'_>, f: Frame) -> Result<(Frame, Bv)> {
        let mut paths = m.body(self.function, self.guard, vec![f], 0)?;
        if paths.len() != 1 {
            return Err("unsupported branching MIR loop guard".into());
        }
        let f = paths.pop().unwrap();
        let c = f.word(self.test)?;
        if c.bits() != 1 {
            return Err("non-boolean MIR guard".into());
        }
        Ok((f, c))
    }

    fn transition(
        &self,
        m: &mut Machine<'_>,
        mut f: Frame,
        basis: &Frame,
        out: &mut Vec<Edge>,
    ) -> Result<()> {
        match f.flow {
            Flow::Run | Flow::Break(0) => {
                f.flow = Flow::Run;
                let (mut yes, c) = self.guard(m, f)?;
                let mut no = yes.clone();
                yes.state.assume(&c);
                no.state.assume(&c.not());
                out.push(self.next(yes, basis)?);
                self.finish(m, no, out)
            }
            Flow::Break(1) => {
                f.flow = Flow::Run;
                self.finish(m, f, out)
            }
            Flow::Break(_) => Err("MIR exit past outer loop".into()),
            _ => self.finish(m, f, out),
        }
    }

    fn run(&self, m: &mut Machine<'_>, prefix: &[Statement]) -> Result<Segments> {
        let mut entry = Vec::new();
        let mut edges = Vec::new();
        let start = m.start(self.function)?;
        for pre in m.body(self.function, prefix, vec![start], 0)? {
            if pre.accessed {
                return Err("MIR loop initializer depends on memory".into());
            }
            if !matches!(pre.flow, Flow::Run) {
                self.finish(m, pre, &mut entry)?;
                continue;
            }
            let mut basis = pre.clone();
            forget_written(self.guard, &mut basis.locals)?;
            forget_written(self.iteration, &mut basis.locals)?;
            self.transition(m, pre, &basis, &mut entry)?;
            let mut body = basis.clone();
            let pos = self
                .plan
                .cursor()
                .sub(&Bv::lit(64, self.plan.reverse.unwrap_or(0).into()));
            body.set(self.index, Value::Word(Ty::Usize, pos))?;
            if let (Some(local), Some(sum)) = (self.accumulator, self.plan.acc()) {
                let ty = *body
                    .types
                    .get(local as usize)
                    .ok_or("bad MIR accumulator")?;
                body.set(local, Value::Word(ty, sum))?;
            }
            let (mut body, enabled) = self.guard(m, body)?;
            body.state.require(&enabled);
            for f in m.body(self.function, self.iteration, vec![body], 0)? {
                self.transition(m, f, &basis, &mut edges)?;
            }
        }
        Ok(Segments {
            entry,
            bodies: vec![sym::Body { width: 1, edges }],
        })
    }
}

/// Choose a candidate cursor from the MIR guard. This is just a proposal:
/// proof obligations check entry, enabledness, all effects, the complete
/// loop-carried state and strict progress, for every valid argument.
pub(in super::super) fn segments(
    program: &Program,
    contracts: &Contracts,
    spec: &Spec,
    args: &[Bv],
) -> Result<Option<(Plan, Segments)>> {
    if !spec
        .sig
        .params
        .iter()
        .any(|p| matches!(p, Param::Ptr { .. }))
    {
        return Ok(None);
    }
    let function = &program.functions[&spec.id].1;
    let Some((slot, body)) = function.body.iter().enumerate().find_map(|(i, s)| match s {
        Statement::Block(b) if matches!(&b[..], [Statement::Loop(_)]) => {
            let Statement::Loop(loop_body) = &b[0] else {
                unreachable!()
            };
            Some((i, loop_body.as_slice()))
        }
        _ => None,
    }) else {
        return Ok(None);
    };
    let [
        Statement::Assign(cond, Rvalue::Binary(op, Ty::Usize, Operand::Copy(index), _)),
        Statement::Cond(Operand::Copy(test), iteration, otherwise),
    ] = body
    else {
        return Err("unsupported MIR loop header".into());
    };
    if test != cond || !matches!(&otherwise[..], [Statement::Exit(1)]) {
        return Err("unsupported exit from MIR header".into());
    }
    let prefix = &function.body[..slot];
    let lens = spec.sig.params.iter().filter_map(|p| match p {
        Param::Ptr { len, .. } => Some(args[*len].clone()),
        _ => None,
    });
    let n = lens
        .reduce(|x, y| x.ult(&y).ite(&x, &y))
        .ok_or("expected a bounded slice loop")?;
    let (reverse, accumulator) = match op {
        Op::Lt => (None, None),
        Op::Gt => {
            let stride = prefix
                .iter()
                .find_map(|s| match s {
                    Statement::Assign(
                        _,
                        Rvalue::Binary(Op::Sub(_), Ty::Usize, _, Operand::Constant(Ty::Usize, d)),
                    ) => u64::try_from(*d)
                        .ok()
                        .filter(|d| *d > 0 && *d <= i64::MAX as u64),
                    _ => None,
                })
                .ok_or("no positive reverse loop stride")?;
            let acc = prefix
                .iter()
                .find_map(|s| match s {
                    Statement::Assign(i, Rvalue::Operand(Operand::Copy(0))) => Some(*i),
                    _ => None,
                })
                .ok_or("missing initial checksum")?;
            if args[0].bits() != 32 {
                return Err("unsupported accumulator".into());
            }
            (Some(stride), Some(acc))
        }
        _ => return Err("unrecognized MIR guard".into()),
    };
    let cut = Cut {
        function,
        guard: &body[..1],
        test: Operand::Copy(*test),
        iteration,
        suffix: &function.body[slot + 1..],
        index: *index,
        accumulator,
        plan: Plan { n, reverse },
    };
    let result = cut.run(&mut Machine::new(program, contracts, spec, args), prefix)?;
    Ok(Some((cut.plan, result)))
}
