// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bundles, which name the equations of variables that stay as they are from cut to cut.
//!
//! A bundle has a fixed number of equations, or of bundles that are one level lower. A cut cites those
//! whose variables are all unchanged, and takes the others apart. So what it states grows with the
//! changes since the last cut, and with the logarithm of the variables in scope.

use crate::builder::{Builder, State};
use crate::certificate::cuts::{carry, ties_record};
use crate::certificate::known::Record;
use crate::handles::Variable;
use crate::ownership::values::Typed;
use crate::terms::expr::{Braces, Expr, Exprs, Node, plus};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

const PARTS_PER_BUNDLE: usize = 8;

#[derive(Drop)]
struct Bundle<'a> {
    number: usize,
    /// A function of the ends, the models and a value of `record`.
    claim: Expr<'a>,
    record: Arc<Record<'a>>,
    /// The opening of a `dyn` that it was declared in.
    opening: Option<usize>,
    level: u32,
    /// Only the lowest level has them.
    variables: Vec<Variable<'a>>,
}

/// A bundle that the next cut cites.
#[derive(Drop)]
struct Tree<'a> {
    /// What it says under `before`, a value of the cut's record.
    claim: Expr<'a>,
    level: u32,
    /// Those inside it and itself, each after its parts.
    bundles: Vec<Arc<Bundle<'a>>>,
}

/// What a cut says of the variables, as the lemma that starts there has it.
#[derive(Drop)]
pub(crate) struct Bundled<'a> {
    /// Each comes after its parts, and has its proof.
    bundles: Vec<(Arc<Bundle<'a>>, Expr<'a>)>,
    /// Each variable's value, by its index.
    values: HashMap<u32, Typed<'a>>,
}

impl<'a> Bundled<'a> {
    pub(crate) fn none() -> Self {
        Bundled {
            bundles: Vec::new(),
            values: HashMap::new(),
        }
    }

    /// There is none for a variable that had no value.
    pub(crate) fn value_of(&self, variable: Variable<'a>) -> Option<Typed<'a>> {
        self.values.get(&variable.index()).copied()
    }

    /// The indices of those in bundles.
    fn variables(&self) -> HashSet<u32> {
        let mut all = HashSet::new();
        for (bundle, _) in &self.bundles {
            for variable in &bundle.variables {
                all.insert(variable.index());
            }
        }
        all
    }
}

/// A variable's equation, which no bundle has.
#[derive(Clone, Copy)]
struct Loose<'a> {
    variable: Variable<'a>,
    claim: Expr<'a>,
}

/// What is left of a bundle: itself, or else the parts that still hold.
#[derive(Drop)]
struct Remains<'a> {
    is_whole: bool,
    trees: Vec<Tree<'a>>,
}

fn part_name(position: usize) -> String {
    format!("tie-{position}")
}

/// The indices of the variables that are as the last cut left them.
fn unchanged(state: &State<'_>) -> HashSet<u32> {
    let mut all = HashSet::new();
    for it in &state.variables {
        if it.has_value && state.since_cut.bundled.value_of(it.variable) == Some(it.value.typed) {
            all.insert(it.variable.index());
        }
    }
    all
}

fn has_all(indices: &HashSet<u32>, variables: &[Variable<'_>]) -> bool {
    for variable in variables {
        if !indices.contains(&variable.index()) {
            return false;
        }
    }
    true
}

/// In their order.
fn last_parts<T: Drop>(all: &mut Vec<T>) -> Vec<T> {
    all.split_off(all.len().saturating_sub(PARTS_PER_BUNDLE))
}

impl<'a> Tree<'a> {
    /// `known` is the value of the bundle's record.
    fn of(x: &'a Exprs, root: Arc<Bundle<'a>>, known: Expr<'a>, parts: Vec<Tree<'a>>) -> Self {
        let claim = x.apply(root.claim, &[x.ends(), x.the("models"), known]);
        let (level, mut bundles) = (root.level, Vec::new());
        for mut part in parts {
            bundles.append(&mut part.bundles);
        }
        bundles.push(root);
        Tree {
            claim,
            level,
            bundles,
        }
    }
}

/// Gives each bundle with its proof, and adds those of its variables' equations.
fn carry_tree<'a>(
    x: &'a Exprs,
    tree: &Tree<'a>,
    ties: &mut Vec<Expr<'a>>,
    proofs: &mut HashMap<u32, Expr<'a>>,
) -> Vec<(Arc<Bundle<'a>>, Expr<'a>)> {
    let mut pending = vec![carry(x, tree.claim, ties)];
    let (mut all, mut outermost_first) = (Vec::new(), tree.bundles.iter().rev());
    while let Some(proof) = pending.pop()
        && let Some(bundle) = outermost_first.next()
    {
        for (position, variable) in bundle.variables.iter().enumerate() {
            proofs.insert(variable.index(), x.field(proof, &part_name(position)));
        }
        if bundle.level > 0 {
            for position in 0..PARTS_PER_BUNDLE {
                pending.push(x.field(proof, &part_name(position)));
            }
        }
        all.push((bundle.clone(), proof));
    }
    all.reverse();
    all
}

impl<'a> Builder<'a> {
    /// Adds the equations of the variables that have a value, and gives what the next lemma has of them.
    pub(crate) fn tie_variables(
        &mut self,
        record: &Arc<Record<'a>>,
        ties: &mut Vec<Expr<'a>>,
    ) -> Bundled<'a> {
        let (x, settled) = (self.exprs, unchanged(&self.state));
        let mut trees = self.lasting_trees(record, &settled);
        let mut bundled = HashSet::new();
        for tree in &trees {
            for bundle in &tree.bundles {
                for variable in &bundle.variables {
                    bundled.insert(variable.index());
                }
            }
        }

        let (mut claims, mut waiting) = (HashMap::new(), Vec::new());
        for it in &self.state.variables {
            let index = it.variable.index();
            if it.has_value && !bundled.contains(&index) {
                let model = x.apply(x.the("models"), &[self.local(it.variable)]);
                let (ty, decoded) = (self.value_type(&it.ty), self.decode(&it.ty, model));
                let claim = x.call("Equal", &[ty, decoded, it.value.typed.term]);
                claims.insert(index, claim);
                if settled.contains(&index) {
                    waiting.push(Loose {
                        variable: it.variable,
                        claim,
                    });
                }
            }
        }
        while waiting.len() >= PARTS_PER_BUNDLE {
            let parts = last_parts(&mut waiting);
            for part in &parts {
                claims.remove(&part.variable.index());
            }
            trees.push(self.bundle_equations(record, &parts));
        }

        let mut proofs = HashMap::new();
        for it in &self.state.variables {
            if let Some(claim) = claims.get(&it.variable.index()) {
                proofs.insert(it.variable.index(), carry(x, *claim, ties));
            }
        }
        let mut bundles = Vec::new();
        for tree in &self.bundle_trees(record, trees) {
            bundles.append(&mut carry_tree(x, tree, ties, &mut proofs));
        }

        let mut values = HashMap::new();
        for it in &self.state.variables {
            if let Some(proof) = proofs.get(&it.variable.index()) {
                let term = it.value.typed.term;
                let path = x.on(*proof);
                values.insert(it.variable.index(), Typed { term, path });
            }
        }
        Bundled { bundles, values }
    }

    /// The largest of the last cut's bundles that still hold, and can be cited here.
    fn lasting_trees(&self, record: &Record<'a>, settled: &HashSet<u32>) -> Vec<Tree<'a>> {
        let x = self.exprs;
        let mut remains: Vec<Remains<'a>> = Vec::new();
        for (bundle, _) in &self.state.since_cut.bundled.bundles {
            let (mut is_whole, mut trees) = (has_all(settled, &bundle.variables), Vec::new());
            if bundle.level > 0 {
                for mut part in last_parts(&mut remains) {
                    is_whole &= part.is_whole;
                    trees.append(&mut part.trees);
                }
            }
            if is_whole
                && bundle.opening == self.openings.here()
                && let Some(known) = record.project(x, x.the("before"), &bundle.record)
            {
                trees = vec![Tree::of(x, bundle.clone(), known, trees)];
            } else {
                is_whole = false;
            }
            remains.push(Remains { is_whole, trees });
        }

        let mut all = Vec::new();
        for mut it in remains {
            all.append(&mut it.trees);
        }
        all
    }

    fn bundle_equations(&mut self, record: &Arc<Record<'a>>, parts: &[Loose<'a>]) -> Tree<'a> {
        let (mut claims, mut variables) = (Vec::new(), Vec::new());
        for part in parts {
            claims.push(part.claim);
            variables.push(part.variable);
        }
        let bundle = self.declare_bundle(record, &claims, 0, variables);
        Tree::of(self.exprs, bundle, self.exprs.the("before"), Vec::new())
    }

    /// Leaves fewer at each level than make a bundle.
    fn bundle_trees(&mut self, record: &Arc<Record<'a>>, mut all: Vec<Tree<'a>>) -> Vec<Tree<'a>> {
        let (x, mut done, mut level) = (self.exprs, Vec::new(), 0);
        while !all.is_empty() {
            let (mut here, mut higher) = (Vec::new(), Vec::new());
            for tree in all {
                if tree.level == level {
                    here.push(tree);
                } else {
                    higher.push(tree);
                }
            }

            level = plus(level, 1);
            while here.len() >= PARTS_PER_BUNDLE {
                let (parts, mut claims) = (last_parts(&mut here), Vec::new());
                for part in &parts {
                    claims.push(part.claim);
                }
                let bundle = self.declare_bundle(record, &claims, level, Vec::new());
                higher.push(Tree::of(x, bundle, x.the("before"), parts));
            }
            done.append(&mut here);
            all = higher;
        }
        done
    }

    fn declare_bundle(
        &mut self,
        record: &Arc<Record<'a>>,
        claims: &[Expr<'a>],
        level: u32,
        variables: Vec<Variable<'a>>,
    ) -> Arc<Bundle<'a>> {
        let (x, number) = (self.exprs, self.declaration_count());
        let models = x.arrow(x.library("Natural"), x.library("Model"));
        let ty = x.arrow(record.ty, x.add(Node::Universe(0)));
        let claim = self.declare_for_cuts(
            &format!("cut-part-{number}"),
            x.arrow(x.library("Ends"), x.arrow(models, ty)),
            x.function(
                &["ends", "models", "before"],
                ties_record(x, Braces::Product, claims),
            ),
        );
        if self.future.is_none() {
            self.note_helper();
        }
        Arc::new(Bundle {
            number,
            claim,
            record: record.clone(),
            opening: self.openings.here(),
            level,
            variables,
        })
    }

    /// The proofs of what `tie_variables` added for `target`.
    pub(crate) fn arrive_with_variables(&self, target: &State<'a>, ties: &mut Vec<Expr<'a>>) {
        let (x, wanted) = (self.exprs, &target.since_cut.bundled);
        let (bundled, settled) = (wanted.variables(), unchanged(&self.state));
        for it in &target.variables {
            if it.has_value && !bundled.contains(&it.variable.index()) {
                ties.push(self.equation_of(it.variable));
            }
        }

        let mut held = HashMap::new();
        for (bundle, proof) in &self.state.since_cut.bundled.bundles {
            held.insert(bundle.number, *proof);
        }

        // Each has whether it is the proof that the lemma started with.
        let mut shown: Vec<(Expr<'a>, bool)> = Vec::new();
        for (bundle, _) in &wanted.bundles {
            let (mut is_held, mut parts) = (has_all(&settled, &bundle.variables), Vec::new());
            if bundle.level > 0 {
                for (proof, is_part_held) in last_parts(&mut shown) {
                    is_held &= is_part_held;
                    parts.push(proof);
                }
            }
            if is_held
                && let Some(proof) = held.get(&bundle.number)
            {
                shown.push((*proof, true));
                continue;
            }
            for variable in &bundle.variables {
                parts.push(self.equation_of(*variable));
            }
            shown.push((ties_record(x, Braces::Value, &parts), false));
        }
        for (proof, _) in shown {
            ties.push(proof);
        }
    }

    fn equation_of(&self, variable: Variable<'a>) -> Expr<'a> {
        self.exprs
            .along(self.value_of(&self.state, variable).typed.path)
    }
}
