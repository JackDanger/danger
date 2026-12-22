// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals in scope, innermost last (one vector), with an index
//! from each bound name to its innermost slot: resolving a name — above all one that is NOT a
//! local, which would otherwise be compared with every enclosing binder before falling through
//! to the globals — costs a hash probe, not a walk over the binders. A module of its own so that
//! the vector and the index can only change together: the rest of the scope checker reads the
//! slice (through `Deref`) and pushes, truncates and looks up through the methods.

use super::optable::{Layer, OpIndex};
use super::{LocalKind, Span, TextMap};

#[derive(Clone, Debug)]
pub(super) struct Local<'t> {
    /// `None` for binders with no usable name (`_`)
    pub(super) name: Option<String>,
    pub(super) site: Span,
    pub(super) kind: LocalKind,
    /// a parameter of an enclosing `module _`
    pub(super) module_param: bool,
    /// may carry a fixity declared in its block (module parameters, record fields); other
    /// binders (λ, patterns, `let`) never do
    pub(super) op_fixity: bool,
    /// the variable it is to the surface builder: every use of it is made from this, or from its
    /// id. (For a binder of this text the id says `site`; a variable that a host binds around
    /// a term, [`super::Scoper::guest_local`], may have a name that stands in no text)
    pub(super) var: crate::build::Var<'t>,
}

#[derive(Default)]
pub(super) struct Locals<'t> {
    slots: Vec<Local<'t>>,
    innermost: TextMap<String, usize>,
    /// per slot: the slot of the nearer-out local its name shadowed when it was pushed, so
    /// that popping it restores `innermost` without a search
    shadowed: Vec<Option<usize>>,
}

impl<'t> std::ops::Deref for Locals<'t> {
    type Target = [Local<'t>];
    fn deref(&self) -> &[Local<'t>] {
        &self.slots
    }
}

impl<'t> Locals<'t> {
    /// Bind `local` innermost; an operator-shaped name enters the operator index too.
    pub(super) fn push(&mut self, local: Local<'t>, ops: &mut OpIndex) {
        let slot = self.slots.len();
        if let Some(n) = &local.name {
            ops.bind(n, Layer::Local(slot as u32));
        }
        let shadowed = local
            .name
            .as_ref()
            .and_then(|n| self.innermost.insert(n.clone(), slot));
        self.shadowed.push(shadowed);
        self.slots.push(local);
    }

    /// Pop back to `n` locals.
    pub(super) fn truncate(&mut self, n: usize, ops: &mut OpIndex) {
        while self.slots.len() > n {
            let l = self.slots.pop().expect("nonempty");
            let shadowed = self.shadowed.pop().expect("one per slot");
            if let Some(name) = l.name {
                ops.unbind(&name, Layer::Local(self.slots.len() as u32));
                match shadowed {
                    Some(outer) => {
                        self.innermost.insert(name, outer);
                    }
                    None => {
                        self.innermost.remove(&name);
                    }
                }
            }
        }
    }

    /// The innermost local named `name` and its slot.
    pub(super) fn lookup(&self, name: &str) -> Option<(usize, &Local<'t>)> {
        let &k = self.innermost.get(name)?;
        Some((k, &self.slots[k]))
    }

    /// [`Self::lookup`] among the first `n` locals: as it answered when they were all there were.
    pub(super) fn lookup_among(&self, name: &str, n: usize) -> Option<(usize, &Local<'t>)> {
        let mut k = *self.innermost.get(name)?;
        while k >= n {
            k = self.shadowed[k]?;
        }
        Some((k, &self.slots[k]))
    }

    /// Let the local just pushed carry its block's fixity (a flag, not the name the index
    /// is keyed on, is all that changes after a push).
    pub(super) fn last_takes_fixity(&mut self) {
        self.slots.last_mut().expect("a local was pushed").op_fixity = true;
    }
}

#[cfg(test)]
mod tests {
    use super::{Local, LocalKind, Locals, OpIndex, Span};

    /// The index answers what scanning the locals from the innermost binder answers, under
    /// random pushes (named, anonymous, shadowing a few names many times over) and
    /// truncations to random depths — a wrong restore on pop would resolve an occurrence to
    /// the wrong binder, which no type check catches when the types agree.
    #[test]
    fn the_index_agrees_with_the_innermost_scan() {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut rnd = move |n: usize| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((seed >> 33) as usize) % n
        };
        let names = ["x", "y", "f", "◌+◌", "xs", "n"];
        let mut locals = Locals::default();
        let mut ops = OpIndex::default();
        for step in 0..5000 {
            if locals.is_empty() || rnd(5) != 0 {
                let name = match rnd(8) {
                    k if k < names.len() => Some(names[k].to_string()),
                    _ => None,
                };
                locals.push(
                    Local {
                        name,
                        site: Span {
                            start: step as u32,
                            end: step as u32,
                        },
                        kind: LocalKind::Term,
                        module_param: false,
                        op_fixity: false,
                        var: crate::build::Var::of_tok(
                            crate::token::TokIx(0),
                            false,
                            Span {
                                start: step as u32,
                                end: step as u32,
                            },
                        ),
                    },
                    &mut ops,
                );
            } else {
                let to = rnd(locals.len() + 1);
                locals.truncate(to, &mut ops);
            }
            for n in names {
                let scan = locals
                    .iter()
                    .enumerate()
                    .rev()
                    .find(|(_, l)| l.name.as_deref() == Some(n));
                let ix = locals.lookup(n);
                assert_eq!(
                    ix.map(|(k, l)| (k, l.site)),
                    scan.map(|(k, l)| (k, l.site)),
                    "step {step}, name {n}"
                );
            }
            assert!(locals.lookup("_").is_none());
            assert_eq!(
                ops.is_part("+", u32::MAX),
                locals.lookup("◌+◌").is_some(),
                "step {step}: the operator index tracks the locals"
            );
        }
    }
}
