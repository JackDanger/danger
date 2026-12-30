//! A shared cutpoint relates implementations with different degrees of
//! vectorization. Scalar steps compare directly against a fresh MIR step.
//! A vector step must equal W disjoint instances of a byte map which MIR
//! itself first proves. No loop bound, concrete heap or function name is
//! used as evidence.
use super::*;
use crate::tv::sym::{Edge, End, Param, Plan, Segments};

fn num(n: impl Into<u128>) -> Bv {
    Bv::lit(64, n.into())
}
fn rounded(n: &Bv, w: u32) -> Bv {
    n.and(&num(w - 1).not())
}

/// One byte per lane, independent of every other lane. The domain forces
/// disjoint source and destination slices, so earlier stores cannot change a
/// later load and all W updates commute at distinct, in-bounds destinations.
struct Map {
    byte: Bv,
    result: Bv,
}

impl Map {
    fn candidate(edges: &[Edge], ret: u32, input: &Bv) -> Self {
        let mut byte = Bv::lit(8, 0);
        let mut result = Bv::lit(ret, 0);
        for e in edges {
            if let [(_, value)] = e.state.mem.writes.as_slice() {
                let guard = e.state.path.byte_candidate(input);
                byte = guard.ite(&value.byte_candidate(input), &byte);
                if let End::Ret(r) = &e.end {
                    result = guard.ite(&r.byte_candidate(input), &result);
                }
            }
        }
        Self { byte, result }
    }
}

pub(super) struct Simulation<'a> {
    spec: &'a Spec,
    plan: &'a Plan,
    mir: &'a Segments,
    domain: &'a Bv,
    args: &'a [Bv],
    map: bool,
}

impl<'a> Simulation<'a> {
    pub(super) fn new(
        spec: &'a Spec,
        plan: &'a Plan,
        mir: &'a Segments,
        domain: &'a Bv,
        args: &'a [Bv],
    ) -> Result<Self, String> {
        if mir.bodies.len() != 1 || mir.bodies[0].width != 1 {
            return Err("expected scalar MIR".into());
        }
        let map = matches!(
            &spec.sig.params[..],
            [
                Param::Ptr {
                    len: 1,
                    writable: true
                },
                _,
                Param::Ptr {
                    len: 3,
                    writable: false
                },
                _
            ]
        ) && plan.reverse.is_none();
        Ok(Self {
            spec,
            plan,
            mir,
            domain,
            args,
            map,
        })
    }

    fn header(&self, segments: &Segments, width: u32, pos: &Bv) -> Bv {
        let n = &self.plan.n;
        let Some(slot) = segments.bodies.iter().position(|b| b.width == width) else {
            return Bv::bool(false);
        };
        if let Some(stride) = self.plan.reverse {
            return pos.ugt(&num(stride)).and(&pos.ule(n));
        }
        let mut enabled = pos
            .ult(&rounded(n, width))
            .and(&pos.and(&num(width - 1)).eqv(&num(0u32)));
        if slot > 0 {
            enabled = enabled.and(&pos.uge(&rounded(n, segments.bodies[slot - 1].width)));
        }
        enabled
    }

    fn progress(&self, s: &Segments, w: u32, e: &Edge) -> Result<Bv, String> {
        let End::Next { width, cursor, acc } = &e.end else {
            let End::Ret(r) = &e.end else { unreachable!() };
            return self.spec.post(r);
        };
        if cursor.bits() != 64
            || self.plan.reverse.is_some() != acc.is_some()
            || acc.as_ref().is_some_and(|a| a.bits() != 32)
        {
            return Err("ill-typed backedge".into());
        }
        let pos = self.plan.cursor();
        let mut ok = self.header(s, *width, cursor);
        if let Some(stride) = self.plan.reverse {
            if w == 0 {
                ok = ok
                    .and(&cursor.eqv(&self.plan.n))
                    .and(&acc.as_ref().unwrap().eqv(&self.args[0]));
            } else {
                ok = ok
                    .and(&cursor.eqv(&pos.sub(&num(stride))))
                    .and(&cursor.ult(&pos));
            }
        } else if w == 0 {
            ok = ok.and(&cursor.eqv(&num(0u32)));
        } else {
            ok = ok
                .and(&cursor.eqv(&pos.add(&num(w))))
                .and(&cursor.ugt(&pos));
        }
        Ok(ok)
    }

    fn same_step(&self, entry: bool, edge: &Edge) -> Bv {
        let source = if entry {
            &self.mir.entry
        } else {
            &self.mir.bodies[0].edges
        };
        let mut ok = Bv::bool(true);
        for e in source {
            let same = match (&e.end, &edge.end) {
                (End::Ret(a), End::Ret(b)) => a.eqv(b),
                (
                    End::Next {
                        cursor: a, acc: x, ..
                    },
                    End::Next {
                        cursor: b, acc: y, ..
                    },
                ) => {
                    let same_acc = match (x, y) {
                        (Some(x), Some(y)) => x.eqv(y),
                        (None, None) => Bv::bool(true),
                        _ => Bv::bool(false),
                    };
                    a.eqv(b).and(&same_acc)
                }
                _ => Bv::bool(false),
            };
            let effects = same_memory(&e.state.mem, &edge.state.mem);
            ok = ok.and(&e.state.path.not().or(&same.and(&effects)));
        }
        ok
    }

    fn map_step(&self, w: u32) -> (Mem, Bv, Bv) {
        let pos = self.plan.cursor();
        let mut expected = Mem::input();
        let mut last = Bv::lit(self.spec.sig.observation_bits(), 0);
        for lane in 0..w {
            let i = pos.add(&num(lane));
            let x = Mem::input().load(&self.args[2].add(&i), 8);
            let step = Map::candidate(
                &self.mir.bodies[0].edges,
                self.spec.sig.observation_bits(),
                &x,
            );
            expected.store(&self.args[0].add(&i), &step.byte);
            last = step.result;
        }
        let done = pos.add(&num(w)).eqv(&self.plan.n);
        (expected, last, done)
    }

    pub(super) fn verify(
        &self,
        stage: super::Stage,
        s: &Segments,
        checker: &mut Checker,
    ) -> Result<(), String> {
        let label = stage.name();
        let mut prev = 129;
        for b in &s.bodies {
            if !b.width.is_power_of_two() || b.width >= prev || (b.width > 1 && !self.map) {
                return Err(format!("{label}: unsupported vector stride {}", b.width));
            }
            prev = b.width;
        }
        if prev != 1 {
            return Err(format!("{label}: missing scalar tail"));
        }
        for (w, edges) in
            std::iter::once((0, &s.entry)).chain(s.bodies.iter().map(|b| (b.width, &b.edges)))
        {
            let domain = if w == 0 {
                self.domain.clone()
            } else {
                self.domain.and(&self.header(s, w, &self.plan.cursor()))
            };
            let name = format!("{label}-width-{w}");
            checker.at(super::Part::Step(stage, w), |checker| {
                modeled(&name, &domain, edges.iter().map(|e| &e.state), checker)?;
                let states = edges.iter().map(|e| &e.state);
                let vector = self.map && w > 1;
                let mut bad = if vector {
                    wrong_vector_partition(states)
                } else {
                    wrong_partition(states)
                };
                let map = (w > 0 && self.map).then(|| self.map_step(w));
                for e in edges {
                    let progress = self.progress(s, w, e)?;
                    let same = if let Some((mem, result, done)) = &map {
                        let end = match &e.end {
                            End::Ret(x) => done.and(&x.eqv(result)),
                            End::Next { .. } => done.not(),
                        };
                        end.and(&same_memory(mem, &e.state.mem))
                    } else {
                        self.same_step(w == 0, e)
                    };
                    bad = bad.or(&e.state.path.and(&progress.and(&same).not()));
                }
                if vector {
                    checker.exclude_vector(&name, &domain.and(&bad))
                } else {
                    checker.result(&name, &domain.and(&bad))
                }
            })?;
        }
        Ok(())
    }
}
