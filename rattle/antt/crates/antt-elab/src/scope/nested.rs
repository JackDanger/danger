// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `==` and `Debug` of groups that hold groups, by loops.
//!
//! A clause's `where` block holds groups, whose clauses have `where` blocks of their own, and a `mutual` block
//! holds its members. The `==` and the `Debug` that the compiler derives for the three types on that road call
//! themselves at each level, on the stack of whatever thread compares or prints, as [`crate::ast::Pat`]'s would.

use super::{Clause, Scoped, ScopedKind};
use crate::deep::{
    self, Piece,
    Piece::{Field, Tree, Trees},
};
use std::fmt;

/// Two of a kind, still to be compared.
enum Pair<'a> {
    Groups(&'a Scoped, &'a Scoped),
    Kinds(&'a ScopedKind, &'a ScopedKind),
    Clauses(&'a Clause, &'a Clause),
}

fn equal(first: Pair<'_>) -> bool {
    use ScopedKind::{Data, Function, Mutual, Open, Record, Ruleset};
    let groups = |(a, b)| Pair::Groups(a, b);
    deep::equal(first, |pair, todo| match pair {
        Pair::Groups(a, b) => {
            let Scoped {
                ast,
                kind,
                private,
                sealing,
                levels,
                modules,
                fixities,
                opened,
            } = a;
            todo.push(Pair::Kinds(kind, &b.kind));
            (ast, private, sealing, levels, modules, fixities, opened)
                == (
                    &b.ast,
                    &b.private,
                    &b.sealing,
                    &b.levels,
                    &b.modules,
                    &b.fixities,
                    &b.opened,
                )
        }
        Pair::Clauses(a, b) => {
            let Clause {
                span,
                lhs,
                body,
                where_,
            } = a;
            todo.extend(where_.iter().zip(&b.where_).map(groups));
            (span, lhs, body, where_.len()) == (&b.span, &b.lhs, &b.body, b.where_.len())
        }
        Pair::Kinds(
            Function { name, ty, clauses },
            Function {
                name: name2,
                ty: ty2,
                clauses: clauses2,
            },
        ) => {
            todo.extend((clauses.iter().zip(clauses2)).map(|(a, b)| Pair::Clauses(a, b)));
            (name, ty, clauses.len()) == (name2, ty2, clauses2.len())
        }
        Pair::Kinds(Mutual(a), Mutual(b)) => {
            todo.extend(a.iter().zip(b).map(groups));
            a.len() == b.len()
        }
        Pair::Kinds(Data(a), Data(b)) => a == b,
        Pair::Kinds(Record(a), Record(b)) => a == b,
        Pair::Kinds(
            Open {
                record,
                openee,
                names,
                defines,
            },
            Open {
                record: record2,
                openee: openee2,
                names: names2,
                defines: defines2,
            },
        ) => (record, openee, names, defines) == (record2, openee2, names2, defines2),
        Pair::Kinds(
            Ruleset { name, list },
            Ruleset {
                name: name2,
                list: list2,
            },
        ) => (name, list) == (name2, list2),
        Pair::Kinds(
            Function { .. } | Data(_) | Record(_) | Mutual(_) | Open { .. } | Ruleset { .. },
            _,
        ) => false,
    })
}

impl PartialEq for Scoped {
    fn eq(&self, other: &Scoped) -> bool {
        equal(Pair::Groups(self, other))
    }
}

impl PartialEq for ScopedKind {
    fn eq(&self, other: &ScopedKind) -> bool {
        equal(Pair::Kinds(self, other))
    }
}

impl PartialEq for Clause {
    fn eq(&self, other: &Clause) -> bool {
        equal(Pair::Clauses(self, other))
    }
}

impl Eq for Scoped {}
impl Eq for ScopedKind {}
impl Eq for Clause {}

/// One of the three, still to be printed.
enum Part<'a> {
    Group(&'a Scoped),
    Kind(&'a ScopedKind),
    Clause(&'a Clause),
}

fn pieces<'a>(part: Part<'a>, out: &mut Vec<Piece<'a, Part<'a>>>) {
    let groups = |groups: &'a [Scoped]| Trees(groups.iter().map(Part::Group).collect());
    match part {
        Part::Group(Scoped {
            ast,
            kind,
            private,
            sealing,
            levels,
            modules,
            fixities,
            opened,
        }) => deep::record(
            out,
            "Scoped",
            [
                ("ast", Field(ast)),
                ("kind", Tree(Part::Kind(kind))),
                ("private", Field(private)),
                ("sealing", Field(sealing)),
                ("levels", Field(levels)),
                ("modules", Field(modules)),
                ("fixities", Field(fixities)),
                ("opened", Field(opened)),
            ],
        ),
        Part::Clause(Clause {
            span,
            lhs,
            body,
            where_,
        }) => deep::record(
            out,
            "Clause",
            [
                ("span", Field(span)),
                ("lhs", Field(lhs)),
                ("body", Field(body)),
                ("where_", groups(where_)),
            ],
        ),
        Part::Kind(ScopedKind::Function { name, ty, clauses }) => {
            let clauses = Trees(clauses.iter().map(Part::Clause).collect());
            let fields = [
                ("name", Field(name)),
                ("ty", Field(ty)),
                ("clauses", clauses),
            ];
            deep::record(out, "Function", fields);
        }
        Part::Kind(ScopedKind::Data(d)) => deep::tuple(out, "Data", [Field(d)]),
        Part::Kind(ScopedKind::Record(r)) => deep::tuple(out, "Record", [Field(r)]),
        Part::Kind(ScopedKind::Mutual(members)) => deep::tuple(out, "Mutual", [groups(members)]),
        Part::Kind(ScopedKind::Open {
            record,
            openee,
            names,
            defines,
        }) => {
            let fields = [
                ("record", Field(record)),
                ("openee", Field(openee)),
                ("names", Field(names)),
                ("defines", Field(defines)),
            ];
            deep::record(out, "Open", fields);
        }
        Part::Kind(ScopedKind::Ruleset { name, list }) => {
            deep::record(
                out,
                "Ruleset",
                [("name", Field(name)), ("list", Field(list))],
            );
        }
    }
}

impl fmt::Debug for Scoped {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        deep::write(f, Part::Group(self), pieces)
    }
}

impl fmt::Debug for ScopedKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        deep::write(f, Part::Kind(self), pieces)
    }
}

impl fmt::Debug for Clause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        deep::write(f, Part::Clause(self), pieces)
    }
}
