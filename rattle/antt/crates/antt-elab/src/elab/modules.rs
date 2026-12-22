// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Anonymous modules, `module _ {ℓ̄} (Γ) where …` (spec §4.12). A block's telescope Γ is a shared prefix of every declaration inside it, so the kernel sees
//! ordinary closed declarations. Here: which blocks a row stands in, and which of their parameters a definition uses.

use antt_terms::syntax::{Tm as K, TmId};

/// Which parameters of the `module _` blocks around it a definition uses, for `antt report`. A
/// definition takes them all, used or not (spec §4.12): this only tells.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BlockUse {
    /// the parameters' names, outermost first
    pub parameters: Vec<String>,
    /// per parameter: whether the elaborated signature uses it
    pub by_signature: Vec<bool>,
    /// per parameter: whether the elaborated signature or body does
    pub used: Vec<bool>,
    /// the definitions that the signature names and that take block parameters of their own which they do not use, in the order met
    pub carried: Vec<Carried>,
}

/// A definition that a signature names, and that takes more of its blocks' parameters than it uses ([`BlockUse::carried`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carried {
    /// ([`crate::report::definition_name`] names it)
    pub definition: antt_terms::syntax::DefId,
    /// at how many places the signature applies it
    pub mentions: u32,
    /// how many of its blocks' parameters it does not use: so many arguments ride along at each mention
    pub unused: u32,
}

/// What is known so far of the definitions that this run has admitted: [`BlockUse::used`] of each. So the analysis reads no other declaration.
pub type BlockUses = crate::hash::Map<antt_terms::syntax::DefId, Vec<bool>>;

impl ModuleTelescope {
    /// [`BlockUse`] of a definition whose signature `sig` and body `body` are terms under this telescope. `None` if there is nothing to tell: the
    /// telescope has no parameter, and the signature carries nothing.
    ///
    /// A parameter is used if the term mentions it, or if the type of a used parameter does. A mention of a definition of the same blocks, applied
    /// to the blocks' own variables, as a mention from inside its own block is, counts by what that definition uses (`known`), and not as a
    /// mention of them all. Elsewhere all that it is applied to counts: where its use is not known (a `data`, a `record`, a member of a `mutual`
    /// block, a definition of another module or one installed from the cache), and where it is applied to anything else than those variables.
    /// So where this errs on a parameter, it calls one used that is not. [`BlockUse::carried`] errs the other way: what is not known gets no row.
    pub fn block_use(
        &self,
        ts: &antt_terms::syntax::Terms,
        known: &BlockUses,
        sig: TmId,
        body: TmId,
    ) -> Option<BlockUse> {
        use antt_terms::syntax::Ix;
        let n = self.params.len();
        let mut carried: Vec<Carried> = Vec::new();
        let (mut seen, mut work) = (crate::hash::Set::<(TmId, u32)>::default(), Vec::new());
        let mut args = Vec::new();
        // the parameters that `t`, a term under the first `depth` of them, mentions; `noting`: whether [`Carried`] rows are made of it
        let mut scan = |t: TmId, depth: usize, used: &mut Vec<bool>, noting: bool| {
            // (a work list, each listed node but a leaf once under so many binders: the term may be a graph, nothing is added to the arena, and no stack is used)
            seen.clear();
            work.push((t, 0u32));
            while let Some((node, under)) = work.pop() {
                match ts.get(node) {
                    K::Var(Ix(i)) if i >= under && ((i - under) as usize) < depth => {
                        used[depth - 1 - (i - under) as usize] = true;
                        continue;
                    }
                    K::Var(_) | K::Def(..) | K::Type(_) | K::DataTy(..) | K::RecordTy(..) => {
                        continue;
                    }
                    // (a spine is walked once, from its outermost node: its inner nodes are never put on the list. Each place that holds it is a mention.)
                    K::App(..) => {
                        let new = seen.insert((node, under));
                        let mut head = node;
                        args.clear();
                        while let K::App(f, x) = ts.get(head) {
                            args.push(x);
                            head = f;
                        }
                        args.reverse();
                        // how many leading arguments stand for nothing but what the head uses of them
                        let mut settled = 0;
                        if let K::Def(d, _) = ts.get(head)
                            && let Some(set) = known.get(&d)
                            && set.len() <= args.len()
                        {
                            let unused = set.iter().filter(|takes| !**takes).count() as u32;
                            if noting && unused > 0 {
                                match carried.iter_mut().find(|c| c.definition == d) {
                                    Some(c) => c.mentions += 1,
                                    None => carried.push(Carried {
                                        definition: d,
                                        mentions: 1,
                                        unused,
                                    }),
                                }
                            }
                            let own = set.len() <= depth
                                && args.iter().take(set.len()).enumerate().all(|(p, a)| {
                                    matches!(ts.get(*a), K::Var(Ix(i)) if i >= under && (i - under) as usize == depth - 1 - p)
                                });
                            if own {
                                for (p, takes) in set.iter().enumerate() {
                                    used[p] |= takes;
                                }
                                settled = set.len();
                            }
                        }
                        // (pushed last first, so that they are met in the order written)
                        if new {
                            work.extend(args[settled..].iter().rev().map(|a| (*a, under)));
                            work.push((head, under));
                        }
                        continue;
                    }
                    _ if !seen.insert((node, under)) => continue,
                    _ => {}
                }
                // (pushed last first, so that they are met in the order written)
                let from = work.len();
                ts.push_children_under(node, under, &mut work);
                work[from..].reverse();
            }
        };
        let mut by_signature = vec![false; n];
        scan(sig, n, &mut by_signature, true);
        // (a parameter's type mentions earlier ones alone, so one pass from the end closes the set)
        for j in (0..n).rev() {
            if by_signature[j] {
                scan(self.params[j].1, j, &mut by_signature, false);
            }
        }
        let mut used = by_signature.clone();
        if n > 0 {
            scan(body, n, &mut used, false);
        }
        for j in (0..n).rev() {
            if used[j] && !by_signature[j] {
                scan(self.params[j].1, j, &mut used, false);
            }
        }
        if n == 0 && carried.is_empty() {
            return None;
        }
        Some(BlockUse {
            parameters: (self.params.iter().map(|p| ts.name_str(p.0).to_string())).collect(),
            by_signature,
            used,
            carried,
        })
    }
}

/// The enclosing blocks' telescope.
#[derive(Clone, Debug, Default)]
pub struct ModuleTelescope {
    /// per parameter, outermost first: its name, and its type as a term under the parameters before it
    pub params: Vec<(antt_terms::syntax::Name, TmId)>,
}
