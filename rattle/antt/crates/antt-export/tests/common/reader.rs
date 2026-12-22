// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reader of the file, written from `docs/export-format.md` and sharing no code with the writer. It
//! accounts for every byte and hashes each message as it stands. Then it holds what no digest covers
//! to what one does:
//! - an item's name: a declaration's against its message; a definition's through what depends on it
//!   (an item's mentions have to be the other items that its streams name);
//! - the kernel's prelude: its seven names, first in the file;
//! - counts against each other, and every root's variables against the scope the document gives it;
//! - a data declaration's signature against the hashed types that the kernel derived from it: each
//!   parameter's type is a domain of the formation type, each field's a domain of the constructor's
//!   type, the target's indices, `sort_tm` and `fn_ty` are read off that type's end; a recursive
//!   field's kind, sort, arity and indices are read off its own type, and an external field names no
//!   sort of its own declaration.
//!
//! These are cross-checks between parts of which at least one is under no digest. They catch a slip
//! of the writer's. They do not make a file trustworthy: mentions can be rewritten to fit.
//!
//! NOT HELD, by this reader or anything else in a file: which interface digest, which body digest
//! and which name of a definition belong together; that the list of items is complete and in the
//! kernel's order; admissions and the session's byte beyond their agreeing with each other; the
//! names of level parameters, of a data declaration's parameters and fields, and of dimensions.
//! `tests/asks_the_kernel.rs` holds the first three to the kernel itself, which only a test inside
//! antt can do.

use antt_text::hash::Sha256;
use std::collections::{BTreeSet, HashMap};

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

/// What a stream names: a definition, a sort, a record, or a constructor by its sort and its name.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Named {
    Def(String),
    Sort(String),
    Record(String),
    Con(String, String),
}

/// One root, taken apart.
struct Root {
    tags: Vec<u8>,
    kids: Vec<Vec<u32>>,
    /// each node's own bytes: what its record holds besides the tag and the children's streams
    own: Vec<Vec<u8>>,
    /// a variable's index, for the nodes that are variables
    index: HashMap<u32, u32>,
    /// what a node names, for the nodes that name something
    names: HashMap<u32, Named>,
    named: Vec<Named>,
    /// one more than the greatest level parameter mentioned; 0 if none is
    level_params: u32,
    literal: bool,
}

/// How many more variables are bound around the child at `place` of a node with this tag than around
/// the node: the document's "↑" marks.
fn bound(tag: u8, place: u32) -> u32 {
    match (tag, place) {
        (3, 2) | (6, 1) | (7, 0) | (34, 1) => 1,
        (31..=33 | 35 | 36, 0) => 1,
        (9, k) => k,
        _ => 0,
    }
}

impl Root {
    /// How many variables the root needs bound around it.
    fn scope(&self) -> u32 {
        // needs[n]: how many the node n needs around it; filled children first
        let mut needs: Vec<Option<u32>> = vec![None; self.tags.len()];
        let mut todo = vec![0u32];
        while let Some(&n) = todo.last() {
            let n_us = n as usize;
            if needs[n_us].is_some() {
                todo.pop();
                continue;
            }
            let waiting: Vec<u32> = (self.kids[n_us].iter().copied())
                .filter(|&k| needs[k as usize].is_none())
                .collect();
            if !waiting.is_empty() {
                todo.extend(waiting);
                continue;
            }
            let own = self.index.get(&n).map_or(0, |i| i + 1);
            let of_kids = (self.kids[n_us].iter().zip(0u32..)).map(|(&k, place)| {
                let bound = bound(self.tags[n_us], place);
                needs[k as usize].expect("filled").saturating_sub(bound)
            });
            needs[n_us] = Some(of_kids.fold(own, u32::max));
            todo.pop();
        }
        needs[0].expect("filled")
    }

    /// The domains of the Π that stand one inside the other's codomain from the root, and the node
    /// that the last one's codomain is.
    fn pis(&self) -> (Vec<u32>, u32) {
        let (mut n, mut domains) = (0u32, Vec::new());
        while self.tags[n as usize] == 6 {
            domains.push(self.kids[n as usize][0]);
            n = self.kids[n as usize][1];
        }
        (domains, n)
    }

    fn leading_pis(&self) -> u32 {
        self.pis().0.len() as u32
    }

    /// `n` as a head applied to arguments.
    fn applied(&self, mut n: u32) -> (u32, Vec<u32>) {
        let mut args = Vec::new();
        while self.tags[n as usize] == 8 {
            args.push(self.kids[n as usize][1]);
            n = self.kids[n as usize][0];
        }
        args.reverse();
        (n, args)
    }

    /// The root as a tree, whatever it shares: each node's tag, own bytes and number of children, in
    /// pre-order.
    fn tree(&self) -> Vec<u8> {
        let (mut out, mut todo) = (Vec::new(), vec![0u32]);
        while let Some(n) = todo.pop() {
            let n = n as usize;
            out.push(self.tags[n]);
            out.extend((self.own[n].len() as u32).to_le_bytes());
            out.extend(&self.own[n]);
            out.extend((self.kids[n].len() as u32).to_le_bytes());
            todo.extend(self.kids[n].iter().rev());
        }
        out
    }

    /// Whether the term at `n` and the term at `m` of `other` are one tree, whatever they share.
    fn same_tree(&self, n: u32, other: &Root, m: u32) -> bool {
        self.same_tree_under(n, other, m, 0)
    }

    /// Whether the term at `m` of `other` is the term at `n` put under `more` further variables: one
    /// tree, but that each variable free in it has an index greater by `more`.
    fn same_tree_under(&self, n: u32, other: &Root, m: u32, more: u32) -> bool {
        let mut todo = vec![(n, m, 0u32)];
        while let Some((n, m, depth)) = todo.pop() {
            let same = match (self.index.get(&n), other.index.get(&m)) {
                (Some(&i), Some(&j)) => j == if i < depth { i } else { i + more },
                (None, None) => self.own[n as usize] == other.own[m as usize],
                _ => false,
            };
            let (n, m) = (n as usize, m as usize);
            if !same || self.tags[n] != other.tags[m] || self.kids[n].len() != other.kids[m].len() {
                return false;
            }
            let kids = self.kids[n].iter().zip(&other.kids[m]).zip(0u32..);
            todo.extend(kids.map(|((&a, &b), place)| (a, b, depth + bound(self.tags[n], place))));
        }
        true
    }
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> &'a [u8] {
        let piece = &self.bytes[self.at..self.at + n];
        self.at += n;
        piece
    }
    fn u8(&mut self) -> u8 {
        self.take(1)[0]
    }
    fn u32(&mut self) -> u32 {
        u32::from_le_bytes(self.take(4).try_into().unwrap())
    }
    /// How many of something follow: each takes a byte at least, so no more than the bytes left. (A
    /// spoiled count would otherwise have room reserved for it before a byte is read.)
    fn count(&mut self) -> u32 {
        let n = self.u32();
        assert!(
            n as usize <= self.bytes.len() - self.at,
            "a count of {n} past the end"
        );
        n
    }
    fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.take(8).try_into().unwrap())
    }
    fn bytes(&mut self) -> &'a [u8] {
        let n = self.u64() as usize;
        self.take(n)
    }
    fn str(&mut self) -> String {
        std::str::from_utf8(self.bytes()).expect("UTF-8").to_owned()
    }
    /// A saturated normal form: the parameters strictly increase, and no offset passes the
    /// constant. One more than the greatest parameter; 0 if there is none.
    fn level(&mut self) -> u32 {
        let constant = self.u64();
        let mut last = None;
        for _ in 0..self.count() {
            let (p, n) = (self.u32(), self.u64());
            assert!(last < Some(p) && n <= constant, "no normal form of a level");
            last = Some(p);
        }
        last.map_or(0, |p| p + 1)
    }
    fn levels(&mut self) -> u32 {
        (0..self.count()).map(|_| self.level()).max().unwrap_or(0)
    }

    /// One root's stream and its closing byte.
    fn root(&mut self) -> Root {
        enum Next {
            Node(Option<u32>),
            /// a field's name, which belongs to this node's record
            Name(u32),
        }
        let mut r = Root {
            tags: Vec::new(),
            kids: Vec::new(),
            own: Vec::new(),
            index: HashMap::new(),
            names: HashMap::new(),
            named: Vec::new(),
            level_params: 0,
            literal: false,
        };
        let mut parent_of: Vec<Option<u32>> = Vec::new();
        let mut next = vec![Next::Node(None)];
        while let Some(n) = next.pop() {
            let parent = match n {
                Next::Node(parent) => parent,
                Next::Name(of) => {
                    let from = self.at;
                    self.str();
                    r.own[of as usize].extend_from_slice(&self.bytes[from..self.at]);
                    continue;
                }
            };
            let tag = self.u8();
            if tag == 0 {
                let to = self.u32();
                assert!(
                    (to as usize) < r.tags.len(),
                    "a back-reference to a node not yet written"
                );
                let mut up = parent;
                while let Some(a) = up {
                    assert_ne!(a, to, "a back-reference to a node that it stands in");
                    up = parent_of[a as usize];
                }
                r.kids[parent.expect("the root is no back-reference") as usize].push(to);
                continue;
            }
            let me = r.tags.len() as u32;
            r.tags.push(tag);
            r.kids.push(Vec::new());
            parent_of.push(parent);
            if let Some(p) = parent {
                r.kids[p as usize].push(me);
            }
            let (mut levels, from) = (0, self.at);
            let names = |r: &mut Root, n: Named| {
                r.names.insert(me, n.clone());
                r.named.push(n);
            };
            let kids = match tag {
                1 => {
                    let i = self.u32();
                    r.index.insert(me, i);
                    0
                }
                2 => {
                    names(&mut r, Named::Def(self.str()));
                    levels = self.levels();
                    0
                }
                13 | 14 => {
                    names(&mut r, Named::Sort(self.str()));
                    levels = self.levels();
                    0
                }
                16 => {
                    names(&mut r, Named::Record(self.str()));
                    levels = self.levels();
                    0
                }
                3 => 3,
                4 | 6 | 8 => 2,
                5 => {
                    levels = self.level();
                    0
                }
                7 => 1,
                9 | 10 => {
                    for _ in 0..self.count() {
                        next.extend([Next::Node(Some(me)), Next::Name(me)]);
                    }
                    0
                }
                11 => {
                    next.push(Next::Name(me));
                    1
                }
                15 => {
                    names(&mut r, Named::Con(self.str(), self.str()));
                    self.count()
                }
                17 => {
                    names(&mut r, Named::Con(self.str(), self.str()));
                    levels = self.levels();
                    0
                }
                52 => {
                    self.str();
                    self.bytes();
                    r.literal = true;
                    0
                }
                53 => {
                    names(&mut r, Named::Def(self.str()));
                    0
                }
                20..=51 | 54 => {
                    let n = self.count();
                    let fits = match tag {
                        20..=23 | 27 | 28 | 30 => n == 0,
                        29 | 31..=33 | 35 | 36 | 39 | 40 => n == 1,
                        24..=26 | 34 | 51 => n == 2,
                        38 => n == 3,
                        42 | 44 | 49 => n == 4,
                        46 => n == 5,
                        45 => n == 6,
                        41 => n.is_multiple_of(2),
                        43 | 48 => n >= 4 && n.is_multiple_of(2),
                        47 => n >= 4 && (n - 4).is_multiple_of(3),
                        37 => n >= 2,
                        50 => n >= 4,
                        54 => n >= 1,
                        _ => unreachable!(),
                    };
                    assert!(fits, "form {tag} with {n} children");
                    n
                }
                12 => panic!("a metavariable in an admitted item"),
                _ => panic!("{tag} is no form"),
            };
            r.own.push(self.bytes[from..self.at].to_vec());
            r.level_params = r.level_params.max(levels);
            next.extend((0..kids).map(|_| Next::Node(Some(me))));
        }
        assert_eq!(self.u8(), 255, "a root's stream ends in 255");
        r
    }

    /// A telescope whose first entry stands under `around` variables: the entries' types.
    fn telescope(&mut self, around: u32, seen: &mut Seen) -> Vec<Root> {
        (0..self.count())
            .map(|k| {
                self.str();
                seen.root(self.root(), around + k)
            })
            .collect()
    }
    fn terms(&mut self, around: u32, seen: &mut Seen) -> Vec<Root> {
        (0..self.count())
            .map(|_| seen.root(self.root(), around))
            .collect()
    }
    fn done(&self) {
        assert_eq!(self.at, self.bytes.len(), "bytes are left over");
    }
}

/// What one item's roots have named and needed so far.
#[derive(Default)]
struct Seen {
    named: Vec<Named>,
    level_params: u32,
    literal: bool,
    nodes: u64,
    back_references: u64,
    /// how many records bind a variable that has a name
    binders: u32,
    /// the roots as trees, if they are asked for: a tree can be far larger than its stream
    trees: Option<Vec<Vec<u8>>>,
}

impl Seen {
    /// Take a root that the document says stands under `around` variables.
    fn root(&mut self, r: Root, around: u32) -> Root {
        assert!(
            r.scope() <= around,
            "a variable that nothing binds: {} > {around}",
            r.scope()
        );
        self.named.extend(r.named.iter().cloned());
        self.level_params = self.level_params.max(r.level_params);
        self.literal |= r.literal;
        self.nodes += r.tags.len() as u64;
        let binds = |tag: &&u8| matches!(tag, 3 | 6 | 7 | 31..=33 | 35 | 36);
        self.binders += r.tags.iter().filter(binds).count() as u32;
        let edges: usize = r.kids.iter().map(Vec::len).sum();
        self.back_references += (edges + 1 - r.tags.len()) as u64;
        if let Some(trees) = &mut self.trees {
            trees.push(r.tree());
        }
        r
    }
}

fn reader(bytes: &[u8]) -> Reader<'_> {
    Reader { bytes, at: 0 }
}

/// One constructor as the message gives it.
struct ConSaid {
    name: String,
    sort: u32,
    dims: u32,
    ctor_ty: Root,
    /// how many variables each face's term needs, and each side of the computation rule
    faces: Vec<u32>,
    iota: [u32; 2],
}

/// What a data declaration's message says that the fields beside it are held to.
struct DataSaid {
    arity: u32,
    /// each sort's name, number of indices, and formation type
    sorts: Vec<(String, u32, Root)>,
    cons: Vec<ConSaid>,
}

fn data_message(m: &[u8], seen: &mut Seen) -> DataSaid {
    let mut r = reader(m);
    assert_eq!(r.str(), "antt data decl");
    let arity = r.u32();
    assert!(r.level() <= arity);
    let sorts: Vec<_> = (0..r.count())
        .map(|_| {
            let (name, indices) = (r.str(), r.u32());
            let formation = seen.root(r.root(), 0);
            // κ, the motives' level, is the parameter numbered `arity`, in the eliminator's type alone
            let before = seen.level_params;
            assert!(seen.root(r.root(), 0).level_params <= arity + 1);
            seen.level_params = before;
            (name, indices, formation)
        })
        .collect();
    let cons = (0..r.count())
        .map(|_| {
            let (name, sort, dims) = (r.str(), r.u32(), r.u32());
            assert!((sort as usize) < sorts.len());
            let ctor_ty = seen.root(r.root(), 0);
            seen.root(r.root(), 0);
            // (the scopes of what follows need the numbers of parameters and fields, which stand
            // beside the message: held there)
            let mut faces = Vec::new();
            if dims > 0 {
                for _ in 0..r.u32() {
                    let (kind, a, b) = (r.u32(), r.u32(), r.u32());
                    assert!(match kind {
                        0 => a < dims && b < 2,
                        1 => a < b && b < dims,
                        _ => false,
                    });
                    faces.push(seen.root(r.root(), u32::MAX).scope());
                }
            }
            let iota = [(); 2].map(|()| seen.root(r.root(), u32::MAX).scope());
            ConSaid {
                name,
                sort,
                dims,
                ctor_ty,
                faces,
                iota,
            }
        })
        .collect();
    r.done();
    DataSaid { arity, sorts, cons }
}

/// The signature beside a data declaration's message, held to the message.
fn signature(b: &mut Reader<'_>, said: &DataSaid, seen: &mut Seen) {
    let own_sort = |n: &Named| matches!(n, Named::Sort(s) if said.sorts.iter().any(|x| x.0 == *s));
    let params = b.telescope(0, seen);
    let np = params.len() as u32;
    for (s, indices, formation) in &said.sorts {
        let (domains, _) = formation.pis();
        assert_eq!(
            np + indices,
            domains.len() as u32,
            "{s}: parameters and indices"
        );
        for (p, &d) in params.iter().zip(&domains) {
            assert!(p.same_tree(0, formation, d), "{s}: a parameter's type");
        }
    }
    assert_eq!(b.u32() as usize, said.cons.len());
    for c in &said.cons {
        let what = &c.name;
        let fields = b.telescope(np, seen);
        let nf = fields.len() as u32;
        let (domains, target) = c.ctor_ty.pis();
        assert_eq!(
            domains.len() as u32,
            np + nf,
            "{what}: its type's parameters and fields"
        );
        for (f, &d) in fields.iter().zip(&domains[np as usize..]) {
            assert!(f.same_tree(0, &c.ctor_ty, d), "{what}: a field's type");
        }
        for (field, ty) in fields.iter().enumerate() {
            let (binders, end) = ty.pis();
            let (head, args) = ty.applied(end);
            let recursive = ty.names.get(&head).filter(|n| own_sort(n));
            match b.u8() {
                0 => assert!(!ty.named.iter().any(own_sort), "{what}: an external field"),
                1 => {
                    let (of, arity) = (&said.sorts[b.u32() as usize], b.u32());
                    assert_eq!(
                        recursive,
                        Some(&Named::Sort(of.0.clone())),
                        "{what}: its sort"
                    );
                    assert_eq!(
                        arity,
                        binders.len() as u32,
                        "{what}: a recursive field's arity"
                    );
                    let indices = b.terms(np + field as u32 + arity, seen);
                    assert_eq!(
                        args.len() as u32,
                        np + of.1,
                        "{what}: the instance's arguments"
                    );
                    assert_eq!(
                        indices.len() as u32,
                        of.1,
                        "{what}: a recursive field's indices"
                    );
                    for (i, &a) in indices.iter().zip(&args[np as usize..]) {
                        assert!(i.same_tree(0, ty, a), "{what}: an instance's index");
                    }
                }
                other => panic!("{other} is no kind of field"),
            }
        }
        let of = &said.sorts[c.sort as usize];
        let indices = b.terms(np + nf, seen);
        assert_eq!(indices.len() as u32, of.1, "{what}: the target's indices");
        // the eliminator's shared telescope: parameters, a motive a sort, a method a constructor
        let shared = np + (said.sorts.len() + said.cons.len()) as u32;
        let open = shared + said.sorts.len() as u32 + nf + c.dims;
        assert!(
            c.iota.iter().all(|&s| s <= open),
            "{what}: its computation rule's variables"
        );
        assert!(
            c.faces.iter().all(|&s| s <= np + nf + c.dims),
            "{what}: a face's variables"
        );
        let is_the_sort = |r: &Root, n: u32| {
            let (head, args) = r.applied(n);
            assert_eq!(
                r.names.get(&head),
                Some(&Named::Sort(of.0.clone())),
                "{what}: its sort"
            );
            assert_eq!(args.len() as u32, np + of.1, "{what}: the sort's arguments");
            args
        };
        if c.dims == 0 {
            let args = is_the_sort(&c.ctor_ty, target);
            for (i, &a) in indices.iter().zip(&args[np as usize..]) {
                assert!(i.same_tree(0, &c.ctor_ty, a), "{what}: a target's index");
            }
        } else {
            assert_eq!(b.u32(), c.dims, "{what}: as many names as dimensions");
            for _ in 0..c.dims {
                b.str();
            }
            let sort_tm = seen.root(b.root(), np + nf);
            let args = is_the_sort(&sort_tm, 0);
            for (i, &a) in indices.iter().zip(&args[np as usize..]) {
                assert!(i.same_tree(0, &sort_tm, a), "{what}: a target's index");
            }
            // the constructor's type, which is hashed, ends in one Ext for each dimension over an
            // ExtBody whose family is the target under the dimensions
            let mut family = target;
            for _ in 0..c.dims {
                assert_eq!(
                    c.ctor_ty.tags[family as usize], 35,
                    "{what}: an Ext for each dimension"
                );
                family = c.ctor_ty.kids[family as usize][0];
            }
            assert_eq!(
                c.ctor_ty.tags[family as usize], 51,
                "{what}: then the ExtBody"
            );
            let family = c.ctor_ty.kids[family as usize][0];
            assert!(
                sort_tm.same_tree_under(0, &c.ctor_ty, family, c.dims),
                "{what}: sort_tm"
            );
            // fn_ty: the same parameters and fields, then the dimensions, then that family
            let fn_ty = seen.root(b.root(), 0);
            let (fn_domains, fn_target) = fn_ty.pis();
            assert_eq!(fn_domains.len() as u32, np + nf + c.dims, "{what}: fn_ty");
            let (terms, dimensions) = fn_domains.split_at((np + nf) as usize);
            for (&d, &e) in terms.iter().zip(&domains) {
                assert!(
                    fn_ty.same_tree(d, &c.ctor_ty, e),
                    "{what}: fn_ty's parameters and fields"
                );
            }
            assert!(
                dimensions.iter().all(|&d| fn_ty.tags[d as usize] == 20),
                "{what}: fn_ty's 𝕀"
            );
            assert!(
                fn_ty.same_tree(fn_target, &c.ctor_ty, family),
                "{what}: fn_ty's target"
            );
        }
    }
}

/// What was read, for a test to ask that it was not nothing.
#[derive(Default, Debug)]
pub struct Read {
    pub clean: bool,
    pub kinds: Vec<u8>,
    pub admissions: Vec<u8>,
    pub names: Vec<String>,
    /// each item's digests, in the file's order
    pub digests: Vec<Vec<[u8; 32]>>,
    /// the numbers of the items that each item mentions
    pub mentions: Vec<BTreeSet<u32>>,
    /// by [`read_as_trees`] alone: each item's roots as trees, whatever they share, in the order read:
    /// those under a digest, then a data declaration's signature
    pub trees: Vec<Vec<Vec<u8>>>,
    /// of a part's whole items, by name: the binders' names, and the caller's bytes
    pub said: HashMap<String, (Vec<String>, Vec<u8>)>,
    pub nodes: u64,
    pub back_references: u64,
}

/// The header's two strings, for a caller who does not know them beforehand.
pub fn header(file: &[u8]) -> (String, String) {
    let mut r = reader(file);
    r.str();
    (r.str(), r.str())
}

/// Whether the second stream is the first's term put under `more` further variables. Each is one
/// root's stream with its closing byte.
pub fn is_put_under(term: &[u8], shifted: &[u8], more: u32) -> bool {
    let (a, b) = (reader(term).root(), reader(shifted).root());
    a.same_tree_under(0, &b, 0, more)
}

/// Take a whole file to pieces. Panics on the first thing that is not as the document says.
pub fn read(file: &[u8], build: &str, made_by: &str) -> Read {
    take(file, build, made_by, false, false)
}

/// [`read`], of a part of a session.
pub fn read_a_part(file: &[u8], build: &str, made_by: &str) -> Read {
    take(file, build, made_by, false, true)
}

/// [`read`], and every root written out as a tree.
pub fn read_as_trees(file: &[u8], build: &str, made_by: &str) -> Read {
    take(file, build, made_by, true, false)
}

fn take(file: &[u8], build: &str, made_by: &str, trees: bool, part: bool) -> Read {
    let mut r = reader(file);
    let more = if part { ", a part" } else { "" };
    assert_eq!(r.str(), format!("antt stored items 2{more}"));
    assert_eq!((r.str().as_str(), r.str().as_str()), (build, made_by));
    let clean = match r.u8() {
        0 => false,
        1 => true,
        other => panic!("{other} is no answer of the trust report's"),
    };
    let mut read = Read {
        clean,
        ..Read::default()
    };
    // what each name refers to, from the items read so far
    let mut refers: HashMap<Named, u32> = HashMap::new();
    let mut taken: BTreeSet<String> = BTreeSet::new();
    let mut declare = |n: Named, number: u32| {
        if let Named::Def(s) | Named::Sort(s) | Named::Record(s) = &n {
            assert!(
                taken.insert(s.clone()),
                "{s} names two of the session's items or sorts"
            );
        }
        assert!(
            refers.insert(n.clone(), number).is_none(),
            "{n:?} is declared twice"
        );
    };
    let mut resolved: Vec<(u32, Vec<Named>, BTreeSet<u32>, bool)> = Vec::new();
    let items = r.u32();
    for number in 0..items {
        let (kind, name) = (r.u8(), r.str());
        assert_eq!(r.u32(), number, "an item's number is its place");
        let admission = r.u8();
        let admissions = if part { 2..=4 } else { 1..=3 };
        assert!(
            admissions.contains(&admission),
            "{admission} is no admission"
        );
        if admission == 4 {
            read.digests.push(vec![r.take(32).try_into().unwrap()]);
            assert!(r.bytes().is_empty(), "nothing stands beside a name");
            let named = [Named::Def, Named::Sort, Named::Record][usize::from(kind) - 1];
            declare(named(name.clone()), number);
            read.kinds.push(kind);
            read.admissions.push(admission);
            read.names.push(name);
            read.mentions.push(BTreeSet::new());
            continue;
        }
        assert!(
            kind == 1 || admission != 2,
            "only a definition can be assumed"
        );
        assert!(
            !clean || admission == 1,
            "a clean session holds checked items alone"
        );
        let mut digests: Vec<[u8; 32]> = Vec::new();
        let mut message = || {
            let (digest, m) = (r.take(32), r.bytes());
            let mut h = Sha256::new();
            h.update(m);
            assert_eq!(h.finish().0, digest, "item {number}, {name}: the digest");
            digests.push(digest.try_into().unwrap());
            m
        };
        let mut seen = Seen {
            trees: trees.then(Vec::new),
            ..Seen::default()
        };
        let (arity, mut said) = match kind {
            1 => {
                let mut m = reader(message());
                let interface = m.str();
                let arity = m.u32();
                seen.root(m.root(), 0);
                // (a proposition symbol's bound follows its sort)
                if interface == "antt symbol iface" {
                    seen.root(m.root(), 0);
                }
                m.done();
                let mut m = reader(message());
                let body = m.str();
                // (a sealed constant says so in both messages, and so does a symbol)
                let expected = match body.as_str() {
                    "antt def sealed" => "antt sealed iface",
                    "antt def symbol" => "antt symbol iface",
                    _ => "antt def iface",
                };
                assert_eq!(interface, expected);
                match body.as_str() {
                    "antt def body" => {
                        assert_ne!(admission, 2, "an assumed definition has no body");
                        seen.root(m.root(), 0);
                    }
                    "antt def assumed" => assert_ne!(admission, 1, "a checked one has a body"),
                    "antt def sealed" => {
                        assert_ne!(admission, 2, "a sealed constant is no assumption")
                    }
                    "antt def symbol" => assert_ne!(admission, 2, "a symbol is no assumption"),
                    other => panic!("{other}: no message of a definition's body"),
                }
                m.done();
                declare(Named::Def(name.clone()), number);
                (arity, None)
            }
            2 => {
                let said = data_message(message(), &mut seen);
                assert_eq!(
                    name, said.sorts[0].0,
                    "a data declaration bears its first sort's name"
                );
                for (s, ..) in &said.sorts {
                    declare(Named::Sort(s.clone()), number);
                }
                let names: BTreeSet<&str> = said.cons.iter().map(|c| c.name.as_str()).collect();
                assert_eq!(
                    names.len(),
                    said.cons.len(),
                    "{name}: two constructors of one name"
                );
                for c in &said.cons {
                    let sort = said.sorts[c.sort as usize].0.clone();
                    declare(Named::Con(sort, c.name.clone()), number);
                }
                (said.arity, Some(said))
            }
            3 => {
                let mut m = reader(message());
                assert_eq!(m.str(), "antt record decl");
                assert_eq!(m.str(), name, "a record declaration bears its own name");
                let arity = m.u32();
                assert!(m.level() <= arity);
                seen.root(m.root(), 0);
                let params = m.telescope(0, &mut seen).len() as u32;
                m.telescope(params, &mut seen);
                m.done();
                declare(Named::Record(name.clone()), number);
                (arity, None)
            }
            _ => panic!("{kind} is no kind of item"),
        };
        let mut b = reader(r.bytes());
        assert_eq!(b.u32(), arity, "as many level names as the arity");
        for _ in 0..arity {
            b.str();
        }
        let mentions: Vec<u32> = (0..b.count()).map(|_| b.u32()).collect();
        let set: BTreeSet<u32> = mentions.iter().copied().collect();
        assert_eq!(set.len(), mentions.len(), "an item is mentioned twice");
        assert!(
            set.iter().all(|&m| m < number),
            "an item mentions a later one, or itself"
        );
        let binders = seen.binders;
        if let Some(said) = said.take() {
            signature(&mut b, &said, &mut seen);
        }
        if part {
            assert_eq!(b.u32(), binders, "a name for each record that binds");
            let names = (0..binders).map(|_| b.str()).collect();
            read.said.insert(name.clone(), (names, b.bytes().to_vec()));
        }
        b.done();
        assert!(
            seen.level_params <= arity,
            "{name}: a level parameter past the arity"
        );
        read.nodes += seen.nodes;
        read.back_references += seen.back_references;
        read.kinds.push(kind);
        read.admissions.push(admission);
        read.names.push(name);
        read.digests.push(digests);
        read.mentions.push(set.clone());
        read.trees.extend(seen.trees.take());
        resolved.push((number, seen.named, set, seen.literal));
    }
    r.done();
    let prelude = [
        "Prim.Fiber",
        "Prim.IsContr",
        "Prim.Equiv",
        "hcom:V",
        "coe:V/along",
        "coe:V/across",
        "hcom:composite",
    ];
    assert!(
        part || read.names.iter().map(String::as_str).take(7).eq(prelude),
        "the kernel's prelude"
    );
    assert!(
        part || read.kinds.iter().take(7).all(|&k| k == 1),
        "the kernel's prelude: definitions"
    );
    // the mentions are the OTHER items that the streams name (a cross-check that catches some slips
    // in a definition's name; both sides of it can be rewritten)
    for (number, named, mentions, literal) in resolved {
        // (of a data declaration that is only named, a part shows no constructor and no later sort)
        let shown = |n: &&Named| !part || matches!(n, Named::Def(_)) || refers.contains_key(n);
        let literal = literal || !named.iter().all(|n| shown(&n));
        let by_name: BTreeSet<u32> = (named.iter().filter(shown))
            .map(|n| {
                *refers
                    .get(n)
                    .unwrap_or_else(|| panic!("{n:?} is declared nowhere"))
            })
            .filter(|&m| m != number)
            .collect();
        // (a literal also mentions the declaration its extension is bound to, which nothing names)
        let agree = if literal {
            by_name.is_subset(&mentions)
        } else {
            by_name == mentions
        };
        assert!(
            agree,
            "item {number}: it names {by_name:?} and mentions {mentions:?}"
        );
    }
    read
}
