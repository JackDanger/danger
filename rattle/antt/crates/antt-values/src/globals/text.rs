// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms written as text: the built-in items and the right sides of the Kan rules.
//!
//! `(head kid …)`, the kids in the order of [`Node`]; `[x … t]` is t under more variables; a line's
//! dimension is shown as `x`, of `x=y` as `y`, of `x:L` as that of the line L. A head that is no former's word
//! and no [`Prim`]'s is a variable, applied to the kids.

use crate::globals::{Body, Decl, Def, DefId, Globals, Item};
use crate::kan::Prim;
use crate::term::{Builder, Name, Node, Pen, Tm};

struct Reader<'a, 'b> {
    b: Builder<'b>,
    words: Vec<&'a str>,
    scope: Vec<&'a str>,
    /// how many variables the last `[…]` bound
    bound: u32,
}

/// The term that `text` denotes under the variables `params`, the first outermost.
pub(crate) fn read(g: &Globals, pen: &mut Pen, params: &str, text: &str) -> Tm {
    let spaced = ["(", ")", "[", "]"]
        .iter()
        .fold(text.to_string(), |t, p| t.replace(p, &format!(" {p} ")));
    let words = spaced.split_whitespace().rev().collect();
    let scope = params.split_whitespace().collect();
    let b = g.terms.build(pen);
    Reader {
        b,
        words,
        scope,
        bound: 0,
    }
    .term()
}

impl Reader<'_, '_> {
    fn term(&mut self) -> Tm {
        let word = self.words.pop().expect("a term");
        let node = match word {
            "(" => return self.former(),
            "[" => {
                let outer = self.scope.len();
                while self.words[self.words.len() - 2] != "]"
                    && !matches!(self.words.last(), Some(&"("))
                {
                    self.scope
                        .extend(self.words.pop().and_then(|x| x.split([':', '=']).next()));
                }
                let (bound, body) = (self.scope.len() - outer, self.term());
                self.scope.truncate(outer);
                self.bound = bound as u32;
                self.words.pop();
                return body;
            }
            "0" => Node::Zero,
            "1" => Node::One,
            "*" => Node::Star,
            "U" => Node::Type(self.b.level_param(0)),
            _ => {
                let ix = self.scope.iter().rev().position(|&x| x == word);
                Node::Var(ix.expect("a bound name") as u32)
            }
        };
        self.b.mk(node)
    }

    fn former(&mut self) -> Tm {
        let head = self.words.pop().expect("a head");
        if head == "Path" {
            self.scope.push("");
        }
        let (mut k, mut names) = (Vec::new(), Vec::new());
        while self.words.last() != Some(&")") {
            if let [.., x, "["] = self.words[..] {
                let from = |f| {
                    format!(
                        ":{}",
                        self.scope
                            .iter()
                            .rev()
                            .position(|&x| x == f)
                            .expect("a bound name")
                    )
                };
                let x = x
                    .split_once(':')
                    .map_or_else(|| x.rsplit('=').next().unwrap_or(x).into(), |it| from(it.1));
                names.push(if x == "_" {
                    Name(0)
                } else {
                    self.b.name(x.as_bytes())
                });
            }
            k.push(self.term());
        }
        self.words.pop();
        let b = &mut self.b;
        let (zero, one) = (b.name(b"0"), b.name(b"1"));
        let pair = b.labels(&[zero, one]);
        let four = || *k.first_chunk().expect("four kids");
        let node = match head {
            "λ" => return b.lams(self.bound, k[0]),
            "⟨⟩" => Node::ExtLam(k[0]),
            "Π" => return b.pi(names[0], k[0], k[1]),
            "×" => Node::RecTy(pair, &k),
            "," => Node::Rec(pair, &k),
            ".0" => Node::Proj(k[0], zero),
            ".1" => Node::Proj(k[0], one),
            "@" => Node::ExtApp(k[0], &k[1..]),
            "=" => Node::Eq(k[0], k[1]),
            "let" => Node::Let(b.mk(Node::Star), k[0], k[1]),
            "app" => Node::App(k[0], &k[1..]),
            "coe" => Node::Coe(four()),
            "fcoe" => Node::FCoe(four()),
            "hcom" => Node::HCom(four(), k[4..].as_chunks().0),
            "cap" => Node::Cap(four(), k[4..].as_chunks().0),
            "box" => Node::Box(four(), k[4..].as_chunks().0),
            "vin" => Node::VIn(*k.first_chunk().expect("six kids")),
            "vproj" => Node::VProj(*k.first_chunk().expect("five kids")),
            "Path" => {
                self.scope.pop();
                let (i, o, l) = (b.var(0), b.mk(Node::Zero), b.mk(Node::One));
                let faces = [[b.mk(Node::Eq(i, o)), k[1]], [b.mk(Node::Eq(i, l)), k[2]]];
                return b.mk(Node::Ext(1, k[0], &faces));
            }
            "Fiber" | "IsContr" => {
                let level = b.identity(1);
                let f = b.mk(Node::Def(DefId(u32::from(head == "IsContr")), level));
                Node::App(f, &k)
            }
            _ => match Prim::WORDS.iter().position(|&p| p == head) {
                Some(op) => Node::Prim(op as u32, &k),
                None => {
                    let ix = self.scope.iter().rev().position(|&x| x == head);
                    Node::App(b.var(ix.expect("a bound name") as u32), &k)
                }
            },
        };
        match node {
            Node::Coe(_) | Node::FCoe(_) | Node::HCom(..) | Node::Cap(..) | Node::Box(..) => {
                b.named(node, &names)
            }
            _ => b.mk(node),
        }
    }
}

/// The equivalence structure (theory-universe.md, 15.1): name, type, body.
pub const BUILT_IN: [[&str; 3]; 3] = [
    [
        "Prim.Fiber",
        "(Π U [A (Π U [B (Π (Π A [_ B]) [f (Π B [b U])])])])",
        "(λ [A B f b (× A [a (Path B (f a) b)])])",
    ],
    [
        "Prim.IsContr",
        "(Π U [C U])",
        "(λ [C (× C [x (Π C [c (Path C c x)])])])",
    ],
    [
        "Prim.Equiv",
        "(Π U [A (Π U [B U])])",
        "(λ [A B (× (Π A [_ B]) [f (Π B [b (IsContr (Fiber A B f b))])])])",
    ],
];

pub(crate) fn put_built_in(g: &Globals, pen: &mut Pen) {
    for (id, [_, ty, body]) in (0u32..).zip(BUILT_IN) {
        let (ty, body) = (read(g, pen, "", ty), read(g, pen, "", body));
        let def = Def {
            levels: 1,
            ty,
            body: Body::Defined(body),
            rank: id.into(),
            gift: Default::default(),
            native: 0.into(),
            face: Default::default(),
        };
        let item = Item {
            outer: u32::MAX.into(),
            mentions: Default::default(),
            flags: g.terms.flags(ty) | g.terms.flags(body),
            decl: Decl::Def(def),
        };
        g.put(g.new_id(), item);
    }
}
