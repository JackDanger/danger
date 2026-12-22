// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Binders and substitutions.

use super::tm::Bound as Binder;
use super::{Judge, K, V, X};
use crate::Called;
use antt_matches::sem::*;
use antt_tree::names::{Made, bare};
use antt_values::value::{ATOMS, Imm, OPEN};
use antt_values::{Binder as Class, Kind, Name, Node, Puts, Scope, Tm, Val};

/// From this number on a word of kind `Imm::None` is no value: it names an entry of `rests` (`binder_by_binder`).
const FIRST_REST: u32 = 1 << 8;

impl Judge<'_, '_, '_> {
    /// A value as the faces that are assumed make it.
    #[inline]
    pub fn amb(&mut self, v: Val) -> Val {
        let v = self.as_a_value(v);
        self.el.m.subst(v, self.face)
    }

    /// The text and its environment, if the word stands for what is left of a long method's type.
    pub fn rest_of_a_method(&self, v: Val) -> Option<(Scope, Tm)> {
        match v.as_imm()? {
            (Imm::None, k @ FIRST_REST..) => Some(self.el.matches.rests[(k - FIRST_REST) as usize]),
            _ => None,
        }
    }

    pub fn as_a_value(&mut self, v: Val) -> Val {
        let rest = self.rest_of_a_method(v);
        rest.map_or(v, |(at, t)| self.el.m.eval_in(at, t))
    }

    /// A type whose leading binders are gone through with no closure for each: n of them would hold n² values.
    pub fn binder_by_binder(&mut self, at: Scope, t: Tm) -> Val {
        if !matches!(self.el.m.node(t), Node::Pi(..)) {
            let v = self.el.m.eval_in(at, t);
            return self.amb(v);
        }
        let rests = &mut self.el.matches.rests;
        rests.push((at, t));
        Val::imm(Imm::None, FIRST_REST + rests.len() as u32 - 1)
    }

    pub fn binder(&mut self, ty: Val, hint: Hint<K>) -> (X, V) {
        let (name, named, like) = match hint {
            Hint::Like(x) => (self.bound(x).name, false, Some(x)),
            Hint::Pattern(..) => (self.called(hint), true, None),
            Hint::Nothing if ty == Val::INTERVAL => (self.el.m.name("i"), false, None),
            _ => (self.called(hint), false, None),
        };
        let (level, ty) = (self.cx.depth(), self.amb(ty));
        let val;
        (self.cx, val) = self.el.bind(self.cx, Called::Hint(name), ty);
        let class = match ty {
            Val::INTERVAL => Class::Dim,
            Val::COF_SORT => Class::Cof,
            _ if val == Val::STAR => Class::Proof(Tm(0)),
            _ => Class::Term,
        };
        let x = self.new_binder(Binder {
            level,
            class,
            val,
            name,
            named,
            like,
        });
        self.own.resize((level - self.base) as usize, None);
        self.own.push(Some(x));
        (x, val.into())
    }

    pub fn new_binder(&mut self, it: Binder) -> X {
        // (with its name and what substitutions keep of it)
        self.holds(size_of::<Binder>() + 128);
        let store = &mut self.el.matches.store;
        store.top = store.top.max(it.level + 1);
        store.binders.push(it);
        X(store.binders.len() as u32 - 1)
    }

    /// The match's own binder of this level.
    pub fn own_at(&self, level: u32) -> Option<X> {
        *self.own.get(level.checked_sub(self.base)? as usize)?
    }

    /// A pattern's name for the binder, and for those for which it stands, unless they have one (matches 9.3).
    pub fn name_binder(&mut self, x: X, name: Name) {
        let mut next = Some(x);
        while let Some(x) = next {
            let it = &mut self.el.matches.store.binders[x.0 as usize];
            if std::mem::replace(&mut it.named, true) {
                return;
            }
            (it.name, next) = (name, it.like);
        }
    }

    fn called(&mut self, hint: Hint<K>) -> Name {
        let word = match hint {
            Hint::Pattern(_, _, x) => return self.el.pattern_name(x),
            Hint::Like(x) => return self.bound(x).name,
            Hint::Field(c, k) => return self.con_decl(c).names[k],
            Hint::Binder(pi) => return self.el.m.terms.binder(self.el.m.text_in(pi)),
            Hint::Component(f)
                if !matches!(
                    super::pats::label(self.el, f),
                    antt_matches::text::FieldLabel::Place(_)
                ) =>
            {
                return f;
            }
            Hint::Eliminator => {
                let tree = self.el.tree;
                let of = tree[self.text.members[self.drive.member].0].name.name;
                return self.el.m.name(&Made::Eliminator.below(bare(tree.name(of))));
            }
            Hint::Hypothesis(x) => {
                let field = self.el.m.text_of(self.bound(x).name);
                return self.el.m.name(&format!("h{field}"));
            }
            Hint::Index(..) => "y",
            Hint::Equation => "q",
            Hint::Coherence => "α",
            Hint::Below => "H",
            Hint::Component(_) | Hint::Nothing => "x",
        };
        self.el.m.name(word)
    }

    pub fn numbered(&mut self, puts: Vec<(X, V)>) -> Rho<K> {
        self.el.matches.numbers += 1;
        Rho::numbered(puts, self.el.matches.numbers)
    }

    pub fn moved(&mut self, v: Val, rho: &Rho<K>) -> Val {
        if v.flags() & (OPEN | ATOMS) == 0 || rho.puts().is_empty() {
            return self.amb(v);
        }
        let (mut own, state) = (Puts::default(), &mut self.el.matches);
        let puts = match rho.number() {
            0 => &mut own,
            k => {
                (state.prepared.entry(k)).or_insert_with(|| (Puts::default(), state.used.push(k)).0)
            }
        };
        for &(x, to) in &rho.puts()[puts.len()..] {
            puts.add(self.el.m, state.store.binders[x.0 as usize].val, to.val);
        }
        let v = self.el.m.put(v, puts, &mut state.reach);
        self.amb(v)
    }

    /// The value does not name these binders, as it is spelled.
    pub fn is_free_of(&mut self, v: Val, seg: &Segment<K>) -> bool {
        let mut these = antt_values::Puts::default();
        for entry in &seg.entries {
            match entry {
                SegEntry::Variable(x) => these.add(self.el.m, x.value.val, Val::NONE),
                SegEntry::Cube(dims) => dims
                    .iter()
                    .for_each(|i| these.add(self.el.m, i.1.val, Val::NONE)),
            }
        }
        let v = self.amb(v);
        !(self.el.m).names_one_of(
            v,
            &these,
            &mut self.el.matches.reach,
            &mut Default::default(),
        )
    }

    pub fn kind(&self, v: Val) -> Option<Kind> {
        self.el.m.kind_of(v)
    }
}
