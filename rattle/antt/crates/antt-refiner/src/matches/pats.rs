// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns as the compiler reads them (matches 4.1, 19.1).

use super::K;
use crate::{El, Res};
use antt_matches::text::{FieldLabel, Labels, Named, Pat, PatVar};
use antt_tree::finding::{Thing, TypeMismatch, Unsupported};
use antt_tree::rows::Kernel;
use antt_tree::syntax::{self, ArgLabel, ArgPat, List, Origin, PatHead, PatId, Var};
use antt_tree::{Item, Place, Tree};
use antt_values::{ConId, Name};
use std::rc::Rc;

type Patterns = (Vec<Pat<K>>, Vec<Named<K>>);
type Position<'p> =
    &'p mut dyn FnMut(&mut El, ArgLabel, usize, List<ArgPat>) -> Res<Vec<Option<usize>>>;

/// The patterns of a clause that a definition heads.
pub type Uses = Vec<(Item, Place)>;

pub fn pat_var(x: Var) -> PatVar {
    PatVar(x.ix() as u32)
}

/// None: no text has it, and `State::unwritten` names it.
pub fn var(tree: &Tree, x: PatVar) -> Option<Var> {
    Some(x.0 as usize)
        .filter(|&x| x < tree.vars())
        .map(Var::new)
}

pub fn label(el: &El, f: Name) -> FieldLabel<K> {
    let text = el.m.terms.bytes(f);
    let numeral = str::from_utf8(&text).ok().and_then(|it| it.parse().ok());
    let numeral = numeral.filter(|k: &usize| k.to_string().as_bytes() == text);
    numeral.map_or(FieldLabel::Word(f), FieldLabel::Place)
}

/// Whether the pattern binds the variable; the names of hypotheses are not looked at.
pub fn binds(p: &Pat<K>, x: Var) -> bool {
    let mut todo = vec![p];
    while let Some(p) = todo.pop() {
        match p {
            Pat::Variable { name, .. } if *name == pat_var(x) => return true,
            Pat::Con {
                explicit, named, ..
            } => todo.extend(explicit.iter().chain(named.iter().map(|it| &it.pat))),
            Pat::Tuple { parts, .. } => todo.extend(parts),
            Pat::WithHypothesis { field, .. } => todo.push(field),
            _ => {}
        }
    }
    false
}

impl El<'_, '_> {
    /// The admitted constructors for which a name stands.
    pub fn candidates(&mut self, items: &[Item]) -> (Vec<Item>, Vec<ConId>) {
        let each = |&item: &Item| match self.looks.row(item).kernel {
            Kernel::Con(c) => Some((item, self.m.con_id(c.data, c.con))),
            _ => None,
        };
        items.iter().filter_map(each).unzip()
    }

    pub fn pattern_name(&mut self, x: PatVar) -> Name {
        match var(self.tree, x) {
            Some(x) => self.name(self.tree[x].name),
            None => self.matches.unwritten[x.0 as usize - self.tree.vars()],
        }
    }

    pub fn unwritten(&mut self, name: Name) -> PatVar {
        self.matches.unwritten.push(name);
        PatVar((self.tree.vars() + self.matches.unwritten.len() - 1) as u32)
    }

    /// For each candidate, its implicit field of this name in these brackets.
    pub fn fields_named(&self, items: &[Item], by: ArgLabel) -> Vec<Option<usize>> {
        let name = self.tree.name(by.label.name);
        let fits = |it: &Option<antt_tree::rows::Implicit>| {
            (it.as_ref()).is_some_and(|it| it.name == name && it.instance == by.instance)
        };
        items
            .iter()
            .map(|&c| self.looks.row(c).telescope.iter().position(fits))
            .collect()
    }

    /// Of an implicit field: whether it is an instance.
    pub fn hidden_field(&self, c: ConId, k: usize) -> Option<bool> {
        let con = self.m.con_ref(c);
        let (data, con) = (self.m.outer_id(con.data.0).1, con.at);
        let row = (self.looks).row_of(Kernel::Con(antt_tree::ids::Con { data, con }))?;
        Some(self.looks.row(row).telescope.get(k)?.as_ref()?.instance)
    }

    pub fn pattern(&mut self, w: &mut Uses, p: PatId) -> Res<Pat<K>> {
        self.m.meter.probe();
        let (tree, at) = (self.tree, self.tree.pat_at(p));
        let name = |x: Var| Pat::Variable {
            name: pat_var(x),
            at: tree[x].at,
        };
        Ok(match tree[p] {
            syntax::Pat::Var(x) if tree[x].origin != Origin::Blank => name(x),
            syntax::Pat::Var(_) | syntax::Pat::Blank => Pat::blank(at),
            syntax::Pat::Hyp(x, h) => {
                let hypothesis = (tree[h].origin != Origin::Blank).then(|| pat_var(h));
                let blank = hypothesis.is_none() && tree[x].origin == Origin::Blank;
                let field = Rc::new(if blank {
                    Pat::blank(tree[x].at)
                } else {
                    name(x)
                });
                Pat::WithHypothesis {
                    field,
                    hypothesis,
                    at: tree[h].at,
                }
            }
            syntax::Pat::Tuple(parts) => {
                let parts = tree[parts].iter().map(|&p| self.pattern(w, p));
                let parts = parts.collect::<Res<_>>()?;
                Pat::Tuple {
                    parts,
                    labels: Labels::places(),
                    at,
                }
            }
            syntax::Pat::Record { parts, rest } => {
                let labels = tree[parts].iter().map(|(f, _)| {
                    let name = self.name(f.name);
                    (label(self, name), f.at)
                });
                let labels = labels.collect::<Labels<K>>().with_a_rest(rest);
                let parts = tree[parts].iter().map(|&(_, p)| self.pattern(w, p));
                let parts = parts.collect::<Res<_>>()?;
                Pat::Tuple { parts, labels, at }
            }
            syntax::Pat::Con(PatHead::Con(items), args) => {
                let (items, cons) = self.candidates(&tree[items]);
                let items = &items[..];
                let mut named = |el: &mut El, by: ArgLabel, _, _| {
                    let (found, instance) = (el.fields_named(items, by), !by.instance);
                    let others = el.fields_named(items, ArgLabel { instance, ..by });
                    if found.iter().all(Option::is_none) && others.iter().any(Option::is_some) {
                        let (binder, binds) = (Thing::Label(by.label.name, instance), true);
                        return Err(TypeMismatch::InOtherBrackets { binder, binds }.at(by.label.at));
                    }
                    Ok(found)
                };
                let (explicit, named) = self.patterns(w, args, &mut named, items)?;
                Pat::Con {
                    cons,
                    explicit: explicit.into(),
                    named: named.into(),
                    at,
                }
            }
            syntax::Pat::Con(PatHead::Own(..), _) => {
                return Err(Unsupported::PatternOnAConstructorBeingDeclared.at(at));
            }
            syntax::Pat::Con(PatHead::Def(item), args) => {
                let (spelled, mut given) = (self.spelled_for(p, item, args)?, Vec::new());
                w.push((item, at));
                for &arg in &tree[args] {
                    if let ArgPat::Explicit(p) = arg {
                        given.push(self.pattern(w, p)?);
                    }
                }
                spelled.shape.pattern(self, &given, at)
            }
        })
    }

    /// The explicit patterns and the named ones, of a constructor with these candidates or of a clause. `position`: of a name that is
    /// written after so many explicit patterns, as the first of those that are left.
    pub fn patterns(
        &mut self,
        w: &mut Uses,
        args: List<ArgPat>,
        position: Position,
        items: &[Item],
    ) -> Res<Patterns> {
        let (mut explicit, mut named, mut passed) = (Vec::new(), Vec::new(), Vec::new());
        for (k, &arg) in self.tree[args].iter().enumerate() {
            let after = explicit.len();
            match arg {
                ArgPat::Explicit(p) => explicit.push(self.pattern(w, p)?),
                ArgPat::Named(by, p) => named.push(Named {
                    positions: position(self, by, after, args.skip(k))?,
                    name_at: by.label.at,
                    pat: self.pattern(w, p)?,
                    after,
                    passed_over: false,
                }),
                ArgPat::PassedOver {
                    con, field, var, ..
                } => passed.push(Named {
                    positions: (items.iter().map(|&c| (c == con).then_some(field as usize)))
                        .collect(),
                    name_at: self.tree[var].at,
                    pat: Pat::Variable {
                        name: pat_var(var),
                        at: self.tree[var].at,
                    },
                    after,
                    passed_over: true,
                }),
            }
        }
        named.append(&mut passed);
        Ok((explicit, named))
    }
}
