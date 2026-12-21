// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numerals and quoted texts (s4 §4.5).

use crate::{Cx, El, Goal, Out, Res, told};
use antt_tree::finding::{CannotInfer, NumeralTooLarge, TypeMismatch};
use antt_tree::syntax::{Tm as Text, TmId};
use antt_values::globals::{Extension, Field};
use antt_values::{ConId, DataId, Node, Tm, Val, View};

/// The largest numeral that is written out in constructors.
const MOST: u64 = 700_000;

/// What a quoted text in its one spelling denotes.
fn unquoted(written: &str) -> String {
    let (mut all, mut chars) = (String::new(), written[1..written.len() - 1].chars());
    while let Some(c) = chars.next() {
        all.push(match (c, chars.clone().next()) {
            ('\\', Some('u')) => {
                let (digits, rest) = chars.as_str()[2..].split_once('}').expect("an escape");
                chars = rest.chars();
                let code = u32::from_str_radix(digits, 16).ok();
                code.and_then(char::from_u32).expect("a scalar value")
            }
            ('\\', Some(escaped)) => {
                chars.next();
                match escaped {
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    '0' => '\0',
                    other => other,
                }
            }
            _ => c,
        });
    }
    all
}

impl El<'_, '_> {
    /// A literal against a type (s4 §4.5).
    pub fn check_literal(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        self.at_its_head(cx, e, goal.ty, move |el| el.literal(cx, e, goal.ty))
    }

    fn literal(&mut self, cx: Cx, e: TmId, ty: Val) -> Res<Out> {
        let (at, head) = (self.tree.at(e), self.m.former(ty));
        let (written, quoted) = match self.tree[e] {
            Text::End(one) => (if one { "1" } else { "0" }, false),
            Text::Numeral(digits) => (self.tree.name(digits), false),
            Text::Text(text) => (self.tree.name(text), true),
            _ => unreachable!(),
        };
        if let Some(undetermined) = self.m.blocker(head).map(told::blank) {
            let expected = self.show(cx, ty);
            return Err(match quoted {
                true => CannotInfer::QuotedTextAtAnOpenType {
                    expected,
                    undetermined,
                },
                false => CannotInfer::NumeralAtAnOpenType {
                    expected,
                    undetermined,
                },
            }
            .at(at));
        }
        let data = match self.m.view(head) {
            View::Data(d, ..) => Some(d),
            _ => None,
        };
        let bound = data.and_then(|d| self.extension_of(d));
        let tm = match (bound, quoted) {
            (Some(Extension::Nat), false) => Some(self.m.numeral_node(written)),
            (Some(Extension::String), true) => {
                let text = self.m.out().name(unquoted(written).as_bytes());
                Some(self.mk(Node::Str(text)))
            }
            (Some(Extension::Char), true) => match Vec::from_iter(unquoted(written).chars())[..] {
                [c] => Some(self.mk(Node::Char(c))),
                _ => None,
            },
            (None, false) => match data.and_then(|d| self.unary(d)) {
                Some(cons) => match written.parse() {
                    Ok(n @ ..=MOST) => Some(self.successors(cons, n)),
                    _ => {
                        let it = NumeralTooLarge::WrittenOutInConstructors {
                            at: self.show(cx, ty),
                        };
                        return Err(it.at(at));
                    }
                },
                None => None,
            },
            _ => None,
        };
        if let Some(tm) = tm {
            return Ok(Out::term(tm));
        }
        let expected = self.show(cx, ty);
        Err(match (quoted, bound) {
            (true, _) => TypeMismatch::QuotedTextHasNoMeaning { expected },
            (false, Some(_)) => TypeMismatch::NotALiteralOfTheExtension { expected },
            (false, None) => TypeMismatch::NumeralHasNoMeaning { expected },
        }
        .at(at))
    }

    /// The extension whose literals inhabit the declaration.
    fn extension_of(&mut self, d: DataId) -> Option<Extension> {
        let (looks, wire) = (self.looks, self.m.outer_id(d.0).1);
        let ask = |x| looks.literals(x).map(|it| it.data);
        let mut bound = self.records.bound.iter_mut().zip(["nat", "char", "string"]);
        let k = bound.position(|(it, x)| *it.get_or_insert_with(|| ask(x)) == Some(wire))?;
        Some([Extension::Nat, Extension::Char, Extension::String][k])
    }

    /// Zero and successor, if the declaration is shaped like the natural numbers.
    fn unary(&mut self, d: DataId) -> Option<[ConId; 2]> {
        let data = self.m.data(d);
        let ([sort], [a, b]) = (&*data.sorts, &*data.cons) else {
            return None;
        };
        let plain = data.levels == 0 && data.params.is_empty() && sort.indices.is_empty();
        let own = |f: &[Field]| matches!(f, [Field::Rec { doms, .. }] if doms.is_empty());
        let [first, second] = [0, 1].map(|k| ConId(data.first_con.0 + k));
        match () {
            _ if !plain || a.dims + b.dims > 0 => None,
            _ if a.fields.is_empty() && own(&b.fields) => Some([first, second]),
            _ if b.fields.is_empty() && own(&a.fields) => Some([second, first]),
            _ => None,
        }
    }

    fn successors(&mut self, [zero, suc]: [ConId; 2], n: u64) -> Tm {
        let mut all = self.records.unary.remove(&suc).unwrap_or_default();
        self.m.meter.walk(n.saturating_sub(all.len() as u64));
        while all.len() as u64 <= n {
            all.push(match all.last() {
                Some(&t) => self.mk(Node::Con(suc, &[t])),
                None => self.mk(Node::Con(zero, &[])),
            });
        }
        let it = all[n as usize];
        self.records.unary.insert(suc, all);
        it
    }
}
