//! A solver batch must cover the whole chain even when the same query
//! appears more than once. Keep roles independently of diagnostic labels.
use super::{Checker, Mode};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::tv) enum Link {
    Lower,
    Optimize,
    Emit,
}

impl Link {
    pub const ALL: [Self; 3] = [Self::Lower, Self::Optimize, Self::Emit];

    pub fn name(self) -> &'static str {
        match self {
            Self::Lower => "mir-ir",
            Self::Optimize => "ir-opt",
            Self::Emit => "opt-asm",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::tv) enum Stage {
    Mir,
    Ir,
    Opt,
    Asm,
}

impl Stage {
    pub const ALL: [Self; 4] = [Self::Mir, Self::Ir, Self::Opt, Self::Asm];
    pub fn name(self) -> &'static str {
        match self {
            Self::Mir => "mir",
            Self::Ir => "ir",
            Self::Opt => "opt",
            Self::Asm => "asm",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::tv) enum Part {
    Compare(Link),
    // Width zero checks entry. Every induction also needs the one-byte
    // tail and each additional vector stride in the lifted control flow.
    Step(Stage, u32),
}

impl Part {
    fn supports(self, link: Link) -> bool {
        use Link::*;
        use Stage::*;
        match self {
            Self::Compare(which) => which == link,
            Self::Step(stage, _) => matches!(
                (stage, link),
                (Mir | Ir, Lower) | (Ir | Opt, Optimize) | (Opt | Asm, Emit)
            ),
        }
    }
}

impl Checker {
    /// Register the required parts before constructing the queries. A
    /// forgotten body, including a vector body, then leaves an open goal.
    pub fn induction(&mut self, widths: [Vec<u32>; 4]) {
        self.required.clear();
        for (stage, steps) in Stage::ALL.into_iter().zip(widths) {
            for w in [0, 1].into_iter().chain(steps) {
                self.required.insert(Part::Step(stage, w));
            }
        }
    }

    pub fn at(
        &mut self,
        part: Part,
        check: impl FnOnce(&mut Self) -> Result<(), String>,
    ) -> Result<(), String> {
        if self.active.is_some() || !self.required.contains(&part) {
            return Err(format!("unexpected TV comparison {part:?}"));
        }
        self.active = Some(part);
        let result = check(self);
        self.active = None;
        result
    }

    pub fn links(&self) -> Result<[Vec<usize>; 3], String> {
        if self.mode != Mode::Mir {
            return Err("missing MIR translation".into());
        }
        self.map_links(Link::ALL)
    }

    /// Standalone IR has its own two-link publication gate. A result
    /// must cover both links, even if the SMT queries are identical.
    pub fn standalone() -> Self {
        Self {
            mode: Mode::Ir,
            required: [Link::Optimize, Link::Emit]
                .map(Part::Compare)
                .into_iter()
                .collect(),
            ..Self::default()
        }
    }

    pub fn ir_links(&self) -> Result<[Vec<usize>; 2], String> {
        if self.mode != Mode::Ir
            || self
                .checked
                .first()
                .is_none_or(|q| q.label != "domain" || q.expected != "sat")
            || self.checked[1..].iter().any(|q| q.expected != "unsat")
        {
            return Err("unverified standalone IR batch".into());
        }
        self.map_links([Link::Optimize, Link::Emit])
    }

    fn map_links<const N: usize>(&self, stages: [Link; N]) -> Result<[Vec<usize>; N], String> {
        let mut proved = BTreeSet::new();
        let mut links = std::array::from_fn(|_| Vec::new());
        for (i, q) in self.checked.iter().enumerate().skip(1) {
            if q.parts.is_empty() {
                return Err(format!("unassigned TV obligation {}", q.label));
            }
            for (&part, &principal) in &q.parts {
                if !self.required.contains(&part) {
                    return Err(format!("unexpected TV part {part:?}"));
                }
                if principal {
                    proved.insert(part);
                }
            }
            for (link, goals) in stages.into_iter().zip(&mut links) {
                if q.parts.keys().any(|p| p.supports(link)) {
                    goals.push(i);
                }
            }
        }
        if let Some(missing) = self.required.difference(&proved).next() {
            return Err(format!("missing TV result for {missing:?}"));
        }
        if links.iter().any(Vec::is_empty) {
            return Err("incomplete TV chain".into());
        }
        Ok(links)
    }
}
