// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two kernels behind one session, each with a client of its own. Lines that begin with KERNELS say where they differ.

use super::{Kernel, client::Client};
use antt_terms::behind::{Answer, Asked, Behind, Copies, Said};
use antt_terms::data::DataSig;
use antt_terms::globals::ItemRef;
use antt_terms::published::Showing;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DataId, DefId, TmId};
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};

pub struct Two<A: ?Sized, B: ?Sized> {
    first: Client<A>,
    second: Client<B>,
    names: [&'static str; 2],
    /// [`Behind::seconded`]; `None` if the second only compares
    agreed: Option<[AtomicU64; 2]>,
}

/// By how much the limits of steps and bytes are raised for a second opinion, since they are set for the first kernel.
const MORE: [u64; 2] = [100, 4];

impl<A: Kernel + ?Sized, B: Kernel + ?Sized> Two<A, B> {
    /// A yes of the first counts only if the second says yes too. That of an [`Asked::Written`], which admits nothing, also counts if the second meets a limit.
    pub fn seconded(first: Client<A>, second: Client<B>, names: [&'static str; 2]) -> Self {
        let agreed = Some(Default::default());
        Two {
            first,
            second,
            names,
            agreed,
        }
    }

    /// For tests: both are asked everything, and the first's word stands.
    pub fn compared(first: Client<A>, second: Client<B>, names: [&'static str; 2]) -> Self {
        let (second, agreed) = (second.trusting_the_rest(), None);
        Two {
            first,
            second,
            names,
            agreed,
        }
    }

    fn tell(&self, over: Showing<'_>, asked: Asked<'_>, both: [&Answer; 2]) {
        let items = over.items();
        let what = match asked {
            Asked::Def { name, .. } => name,
            Asked::Keep(d, ..) | Asked::Pay(d, ..) => {
                (items.name_of(ItemRef::Def(d))).map_or("a body", |it| it)
            }
            Asked::Data(..) | Asked::Record(_) => "a declaration",
            Asked::Judge(..) | Asked::Written(_) => "a judgment",
        };
        let ([a, b], [x, y]) = (self.names, both.map(word));
        let steps = both.map(|it| it.cost.steps);
        eprintln!("KERNELS {what}: {a} {x}, {b} {y}; steps {steps:?}");
    }
}

fn word(answer: &Answer) -> &'static str {
    match answer.said {
        Said::No(_) => "no",
        Said::Differ => "differ",
        Said::Limit(it) if it.resource == Resource::Body => "no body",
        Said::Limit(_) => "limit",
        Said::Yes => "yes",
    }
}

impl<A: ?Sized, B: ?Sized> std::fmt::Debug for Two<A, B> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("two kernels")
    }
}

impl<A: Kernel + ?Sized, B: Kernel + ?Sized> Copies for Two<A, B> {
    fn part(&self, over: Showing<'_>, item: (ItemRef, bool)) -> Vec<u8> {
        self.first.part(over, item)
    }

    fn gift(&self, over: Showing<'_>, d: DefId, body: TmId) -> Vec<u8> {
        self.first.gift(over, d, body)
    }

    fn copy(&self) -> &std::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>> {
        self.first.copy()
    }

    fn bindings(&self, from: usize) -> Vec<(ItemRef, Vec<u8>)> {
        self.first.bindings(from)
    }
}

impl<A: Kernel + ?Sized, B: Kernel + ?Sized> Behind for Two<A, B> {
    fn ask(&self, over: Showing<'_>, limits: Limits, asked: Asked<'_>) -> Answer {
        let first = self.first.ask(over, limits, asked);
        let Some([count, steps]) = &self.agreed else {
            let second = self.second.ask(over, limits, asked);
            if let Asked::Data(id, sig) = asked {
                self.second.trusts(id, sig);
            }
            let dear = first.cost.steps > second.cost.steps.saturating_mul(2) + 100_000;
            if dear || word(&first) != word(&second) {
                self.tell(over, asked, [&first, &second]);
            }
            return first;
        };
        if word(&first) != "yes" {
            return first;
        }
        let more = (limits.with_max_steps(limits.max_steps.saturating_mul(MORE[0])))
            .with_max_bytes(limits.max_bytes.saturating_mul(MORE[1]));
        let second = self.second.ask(over, more, asked);
        match word(&second) {
            "yes" => {
                count.fetch_add(1, SeqCst);
                steps.fetch_add(second.cost.steps, SeqCst);
                return first;
            }
            // (the caller asks again once the body has come, or refuses the item)
            "no body" => return second,
            _ => self.tell(over, asked, [&first, &second]),
        }
        match (&second.said, asked) {
            (Said::Limit(_), Asked::Written(_)) => first,
            (Said::Limit(_), _) => second,
            _ => Answer {
                said: Said::No("Internal".into()),
                ..first
            },
        }
    }

    fn seconded(&self) -> Option<[u64; 2]> {
        Some(self.agreed.as_ref()?.each_ref().map(|it| it.load(SeqCst)))
    }

    fn of_its_limit(&self, met: ResourceLimitExceeded) -> Option<String> {
        // (the limit may be the second's)
        (self.first.of_its_limit(met)).filter(|_| self.agreed.is_none())
    }

    fn trusts(&self, id: DataId, sig: &DataSig) {
        self.first.trusts(id, sig);
        self.second.trusts(id, sig);
    }

    fn given(&self, over: Showing<'_>, d: DefId) {
        self.first.given(over, d);
        self.second.given(over, d);
    }

    fn binds(&self, over: Showing<'_>, ext: &str, op: Option<usize>, to: ItemRef) -> bool {
        self.first.binds(over, ext, op, to) && self.second.binds(over, ext, op, to)
    }
}
