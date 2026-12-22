// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items of a checked file ([`crate::items`]) as parts of the wire ([`crate::wire`]), byte to byte.

use crate::items::{MAGIC, itag, rtag, tag::*};
use crate::wire::{Bytes, put};
use std::collections::BTreeMap;
use std::ops::Range;

/// What a walk over an item meets. Names, levels, references and nodes come by their numbers in the file.
enum Met<'a> {
    Tag(u8),
    Number(u128),
    /// how far back it stands
    Child(u32),
    Binder(u32),
    Label(u32),
    Level(u32),
    /// with the tag of its node
    Reference(u8, u32),
    /// the name of its extension
    Literal(u32, &'a [u8]),
    Term(u32),
    Text(u32),
    Universe(u32),
    Declares(u32, Declared),
}
use Met::*;

trait Meets {
    fn met(&mut self, it: Met) -> Option<()>;
}

/// Reads a count, tells it to `m`, and calls `one` so many times.
#[inline(always)]
fn list<M: Meets>(
    b: &mut Bytes,
    m: &mut M,
    mut one: impl FnMut(&mut Bytes, &mut M) -> Option<()>,
) -> Option<()> {
    let n = b.small()?;
    m.met(Number(n.into()))?;
    (0..n).try_for_each(|_| one(b, m))
}

#[inline(always)]
fn node<M: Meets>(b: &mut Bytes, m: &mut M) -> Option<()> {
    let tag = b.byte()? & !OWN;
    m.met(Tag(tag))?;
    let child = |b: &mut Bytes, m: &mut M| m.met(Child(b.small()?));
    let field = |b: &mut Bytes, m: &mut M| m.met(Label(b.small()?)).and(child(b, m));
    let children = match tag {
        APP | THE | COFEQ | COFAND | COFOR | LAMP | EXTBODY => 2,
        VAR => return m.met(Number(b.small()?.into())),
        TYPE => return m.met(Level(b.small()?)),
        COFSYM => return m.met(Reference(tag, b.small()?)),
        DEF | DATATY | ELIM | PATHCON | RECORDTY => {
            m.met(Reference(tag, b.small()?))?;
            return list(b, m, |b, m| m.met(Level(b.small()?)));
        }
        CON => return m.met(Reference(tag, b.small()?)).and(list(b, m, child)),
        RECTY | REC => return list(b, m, field),
        PROJ => return child(b, m).and(m.met(Label(b.small()?))),
        LIT => return m.met(Literal(b.small()?, b.bytes()?)),
        LET | PI | LAM | BIND | ILAM | CLAM | EXT | EXTLAM => {
            m.met(Binder(b.small()?))?;
            1 + u8::from(tag == PI) + 2 * u8::from(tag == LET)
        }
        ITYPE | I0 | I1 | COFTYPE | COFTOP | COFBOT | PRF => 0,
        PRFTYPE | INS | OUTS => 1,
        SUBTY => 3,
        COE | FCOE | V => 4,
        EXTAPP | SYS | TCOE | SPEC | HCOM | VIN | VPROJ | BOX | CAP => return list(b, m, child),
        _ => return None,
    };
    (0..children).try_for_each(|_| child(b, m))
}

/// What follows the nodes of a data or record declaration.
fn signature<M: Meets>(b: &mut Bytes, m: &mut M, kind: u8) -> Option<()> {
    let term = |b: &mut Bytes, m: &mut M| m.met(Term(b.small()?));
    let text = |b: &mut Bytes, m: &mut M| m.met(Text(b.small()?));
    let tele = |b: &mut Bytes, m: &mut M| list(b, m, |b, m| text(b, m).and(term(b, m)));
    if kind == itag::RECORD {
        m.met(Declares(b.small()?, Declared::Item))?;
    }
    list(b, m, text)?;
    m.met(Universe(b.small()?))?;
    tele(b, m)?;
    if kind == itag::RECORD {
        return tele(b, m);
    }
    let (mut sorts, mut cons) = (0.., 0..);
    list(b, m, |b, m| {
        m.met(Declares(b.small()?, Declared::Sort(sorts.next()?)))?;
        tele(b, m)
    })?;
    list(b, m, |b, m| {
        let name = b.small()?;
        list(b, m, |b, m| {
            let kind = b.byte().filter(|it| *it <= itag::FIELD_REC)?;
            m.met(Tag(kind)).and(text(b, m))?;
            if kind == itag::FIELD_EXT {
                return term(b, m);
            }
            tele(b, m)?;
            m.met(Number(b.small()?.into()))?;
            list(b, m, term)
        })?;
        let sort = b.small()?;
        m.met(Declares(name, Declared::Con(sort, cons.next()?)))?;
        m.met(Number(sort.into()))?;
        list(b, m, term).and(list(b, m, text))?;
        let faces = b.small()?;
        m.met(Number(2 * u128::from(faces)))?;
        (0..faces).try_for_each(|_| term(b, m).and(term(b, m)))
    })
}

#[derive(Clone, Copy, PartialEq)]
pub enum Declared {
    /// a definition or a record
    Item,
    Sort(u32),
    /// its sort, and its place among the declaration's constructors
    Con(u32, u32),
}

pub struct Item {
    pub kind: u8,
    /// its first node is a symbol, as in a type `[Υ s] → A`
    pub supposes: bool,
    /// where its level names begin, and its nodes, at their count
    levels: usize,
    nodes: usize,
    /// of a definition: the nodes of its type and of its body or bound
    roots: [u32; 2],
    /// in [`File::named`] and [`File::names`]
    pub named: Range<usize>,
    pub names: Range<usize>,
}

pub struct File<'a> {
    bytes: &'a [u8],
    pub strings: Vec<&'a str>,
    levels: Vec<&'a [u8]>,
    /// tag and operands
    pub refs: Vec<(u8, u32, u32)>,
    pub items: Vec<Item>,
    /// The references that the items' nodes hold, once an item. From the number of references on: the strings that name extensions of literals.
    pub named: Vec<u32>,
    /// what they declare; the first is the item's name
    pub names: Vec<(&'a str, Declared)>,
}

/// The file so far, and for each entry that [`File::named`] may hold the last item that named it, plus one.
struct Skim<'a>(File<'a>, Vec<u32>);

impl Meets for Skim<'_> {
    #[inline(always)]
    fn met(&mut self, it: Met) -> Option<()> {
        let (refs, file) = (self.0.refs.len(), &mut self.0);
        let named = match it {
            Reference(_, it) => Some(it as usize).filter(|it| *it < refs)?,
            Literal(extension, _) => refs + extension as usize,
            Declares(name, what) => {
                (file.names).push((file.strings.get(name as usize)?, what));
                return Some(());
            }
            _ => return Some(()),
        };
        let item = file.items.len() as u32 + 1;
        if std::mem::replace(self.1.get_mut(named)?, item) != item {
            file.named.push(named as u32);
        }
        Some(())
    }
}

/// An item by its table and id on the wire, with a place in it.
pub type Target = (u8, u32, u32);

/// What a door has been told.
#[derive(Default)]
pub struct Told<'a> {
    /// names and levels, with their places
    lists: [BTreeMap<&'a [u8], u32>; 2],
    /// those of the file in hand, for a kernel: their places plus one
    near: [Vec<u32>; 2],
    file: usize,
    /// of the item in hand: where each node begins, where its children begin among all, and these
    begins: Vec<(usize, usize)>,
    children: Vec<u32>,
    /// the nodes that are sent, and each node's place among them plus one
    order: Vec<u32>,
    places: Vec<u32>,
    /// what the parts with names of variables have named, as in [`File::named`]
    pub named: Vec<u32>,
}

/// The children of the node of this number, or the nodes that a signature names.
struct Below<'t>(&'t mut Vec<u32>, u32);

impl Meets for Below<'_> {
    #[inline(always)]
    fn met(&mut self, it: Met) -> Option<()> {
        match it {
            Child(back) => self.0.push(self.1.checked_sub(back).filter(|_| back > 0)?),
            Term(it) => self.0.push(it),
            _ => {}
        }
        Some(())
    }
}

/// `ALL`: every node is written, in the file's order.
struct Writes<'a, 'w, const ALL: bool> {
    file: &'w File<'a>,
    targets: &'w [Target],
    told: &'w mut Told<'a>,
    out: &'w mut Vec<u8>,
    here: u32,
    nameless: bool,
}

impl<const ALL: bool> Meets for Writes<'_, '_, ALL> {
    #[inline(always)]
    fn met(&mut self, it: Met) -> Option<()> {
        let (file, told, out) = (self.file, &mut *self.told, &mut *self.out);
        let text = |out: &mut Vec<u8>, it: &[u8]| {
            put(out, it.len() as u64);
            out.extend(it);
        };
        match it {
            Tag(tag) => out.push(tag),
            Number(n) => put(out, n),
            Child(it) | Term(it) if ALL => put(out, it),
            Child(back) => {
                let place = |k: u32| told.places[k as usize];
                put(out, place(self.here) - place(self.here - back));
            }
            Term(it) => put(out, told.places[it as usize] - 1),
            Binder(at) if self.nameless && !told.lists[0].is_empty() => {
                out.push(file.strings.get(at as usize).map(|_| 0)?)
            }
            Binder(at) | Label(at) | Level(at) => {
                let of = usize::from(matches!(it, Level(_)));
                let (all, unknown) = (&mut told.lists[of], &mut 0);
                let near = told.near[of].get_mut(at as usize).unwrap_or(unknown);
                let written = || match of {
                    0 => Some(file.strings.get(at as usize)?.as_bytes()),
                    _ => file.levels.get(at as usize).copied(),
                };
                let next = all.len() as u32;
                if *near == 0 {
                    *near = *all.entry(written()?).or_insert(next) + 1;
                }
                put(out, *near - 1);
                match of {
                    _ if all.len() as u32 == next => {}
                    0 => text(out, written()?),
                    _ => out.extend(written()?),
                }
            }
            Reference(tag, it) => {
                let (kind, id, place) = *self.targets.get(it as usize)?;
                let asked = match tag {
                    DEF | COFSYM => rtag::EXT_DEF,
                    DATATY | ELIM => rtag::EXT_SORT,
                    CON | PATHCON => rtag::EXT_CON,
                    _ => rtag::EXT_RECORD,
                };
                (kind == asked).then_some(())?;
                told.named.extend((!self.nameless).then_some(it));
                put(out, id);
                if matches!(kind, rtag::EXT_SORT | rtag::EXT_CON) {
                    put(out, place);
                }
            }
            Literal(extension, payload) => {
                text(out, file.strings.get(extension as usize)?.as_bytes());
                text(out, payload);
                let named = file.refs.len() as u32 + extension;
                told.named.extend((!self.nameless).then_some(named));
            }
            Text(it) => text(out, file.strings.get(it as usize)?.as_bytes()),
            Universe(it) => out.extend(*file.levels.get(it as usize)?),
            Declares(..) => {}
        }
        Some(())
    }
}

/// What is sent of a definition.
#[derive(Clone, Copy)]
pub enum Sends {
    /// all of it, with its rank
    Whole(u128),
    /// its type, as a definition of this kind
    Type(u128, u8),
    Body,
    /// the type of a reference to it, as an axiom
    Statement,
}

impl<'a> File<'a> {
    /// `None`: these are not the items of a whole file.
    pub fn read(bytes: &'a [u8]) -> Option<File<'a>> {
        let b = &mut Bytes(bytes.strip_prefix(MAGIC)?);
        let strings = (0..b.small()?).map(|_| str::from_utf8(b.bytes()?).ok());
        let strings = strings.collect::<Option<Vec<_>>>()?;
        // (it is passed on as it stands, so each number must be written in the one way that all read alike)
        let level = |b: &mut Bytes<'a>| {
            let (from, mut again) = (b.0, Vec::new());
            let mut number = || b.number::<u64>().inspect(|&it| put(&mut again, it));
            (0..number().and(number())?).try_for_each(|_| number().and(number()).map(drop))?;
            from.get(..again.len()).filter(|it| *it == again)
        };
        let levels = (0..b.small()?).map(|_| level(b)).collect::<Option<_>>()?;
        let reference = |b: &mut Bytes| {
            let (tag, first) = (b.byte().filter(|it| *it <= rtag::LOCAL_RECORD)?, b.small()?);
            let two = matches!(tag, rtag::EXT_CON | rtag::LOCAL_SORT | rtag::LOCAL_CON);
            Some((tag, first, if two { b.small()? } else { 0 }))
        };
        let refs = (0..b.small()?).map(|_| reference(b));
        let refs = refs.collect::<Option<Vec<_>>>()?;
        let met = vec![0; refs.len() + strings.len()];
        let (items, named, names) = Default::default();
        let file = File {
            bytes,
            strings,
            levels,
            refs,
            items,
            named,
            names,
        };
        let (mut m, at) = (Skim(file, met), |b: &Bytes| bytes.len() - b.0.len());
        for _ in 0..b.small()? {
            let kind = b.byte().filter(|it| *it < itag::STATED)?;
            let (named, names) = (m.0.named.len(), m.0.names.len());
            let is_def = !matches!(kind, itag::DATA | itag::RECORD);
            let (mut levels, mut of_the_type, mut roots) = (0, 0, [0; 2]);
            if is_def {
                m.met(Declares(b.small()?, Declared::Item))?;
                levels = at(b);
                list(b, &mut m, |b, _| b.small().map(drop))?;
                of_the_type = b.small()?;
            }
            let (nodes, count, first) = (at(b), b.small()?, *b.0.first()?);
            (0..count).try_for_each(|_| node(b, &mut m))?;
            if is_def {
                roots = [b.small()?; 2];
                if matches!(kind, itag::DEF | itag::SYMBOL) {
                    roots[1] = b.small()?;
                }
                (roots[0].max(roots[1]) < count && roots[0] + 1 == of_the_type).then_some(())?;
                (kind != itag::SYMBOL || roots[0] == 0 && first & !OWN == COFTYPE).then_some(())?;
            } else {
                levels = at(b);
                signature(b, &mut m, kind)?;
            }
            let (named, names) = (named..m.0.named.len(), names..m.0.names.len());
            (!names.is_empty()).then_some(())?;
            (m.0.items).push(Item {
                kind,
                supposes: first & !OWN == COFSYM,
                levels,
                nodes,
                roots,
                named,
                names,
            });
        }
        b.0.is_empty().then_some(m.0)
    }

    pub fn level_names(&self, k: usize) -> Option<Vec<&'a str>> {
        let b = &mut Bytes(&self.bytes[self.items[k].levels..]);
        if self.items[k].kind == itag::RECORD {
            b.small()?;
        }
        let name = |b: &mut Bytes| self.strings.get(b.small()? as usize).copied();
        (0..b.small()?).map(|_| name(b)).collect()
    }

    /// Finds where the nodes begin, and their children.
    fn lay_out(&self, it: &Item, told: &mut Told) -> Option<()> {
        let b = &mut Bytes(&self.bytes[it.nodes..]);
        told.begins.clear();
        told.children.clear();
        for k in 0..b.small()? {
            let at = self.bytes.len() - b.0.len();
            told.begins.push((at, told.children.len()));
            node(b, &mut Below(&mut told.children, k))?;
        }
        let end = self.bytes.len() - b.0.len();
        told.begins.push((end, told.children.len()));
        Some(())
    }

    /// How many nodes the type and the body of definition `k` have when they are written out.
    pub fn as_a_tree(&self, k: usize, told: &mut Told) -> Option<u64> {
        self.lay_out(&self.items[k], told)?;
        let mut sizes = Vec::<u64>::new();
        for it in told.begins.windows(2) {
            let below = told.children[it[0].1..it[1].1].iter();
            sizes.push(below.fold(1, |n, &it| n.saturating_add(sizes[it as usize])));
        }
        let [ty, body] = self.items[k].roots.map(|it| sizes[it as usize]);
        Some(ty.saturating_add(body))
    }

    /// Writes item `k` after its tag and id. `told` serves one door, and `file` tells this file from the others.
    /// With the names of variables it is what the session's writer makes of the same item.
    pub fn write(
        &self,
        (file, k): (usize, usize),
        sends: Sends,
        targets: &[Target],
        (told, nameless): (&mut Told<'a>, bool),
        out: &mut Vec<u8>,
    ) -> Option<()> {
        if nameless && std::mem::replace(&mut told.file, file + 1) != file + 1 {
            let lens = [self.strings.len(), self.levels.len()];
            for (near, len) in told.near.iter_mut().zip(lens) {
                near.clear();
                near.resize(len, 0);
            }
        }
        let (it, here) = (&self.items[k], 0);
        let all = nameless && matches!(sends, Sends::Whole(_) | Sends::Type(..));
        if !all {
            self.lay_out(it, told)?;
        }
        let [ty, body] = it.roots;
        let (head, roots) = match (sends, it.kind) {
            (_, itag::DATA | itag::RECORD) => {
                let (b, mut roots) = (&mut Bytes(&self.bytes[it.levels..]), Vec::new());
                signature(b, &mut Below(&mut roots, 0), it.kind)?;
                (None, roots)
            }
            (Sends::Body, _) => (None, vec![body]),
            // (of a sealed `A [ψ ↦ u]`: `A`)
            (Sends::Statement, itag::SEALED) => {
                let (at, children) = told.begins[ty as usize];
                (self.bytes[at] & !OWN == SUBTY).then_some(())?;
                (Some((0, 1)), vec![told.children[children]])
            }
            (Sends::Statement, _) => (Some((0, 1)), vec![ty]),
            (Sends::Type(rank, kind), _) => (Some((rank, kind)), vec![ty]),
            (Sends::Whole(rank), itag::DEF) => (Some((rank, 0)), vec![ty, body]),
            (Sends::Whole(rank), kind) => (Some((rank, kind - 2)), vec![body]),
        };
        if all {
            let m = &mut Writes::<true> {
                file: self,
                targets,
                told,
                out,
                here,
                nameless,
            };
            let b = &mut Bytes(&self.bytes[it.nodes..]);
            let count = b.small()?;
            let count = if let Sends::Type(..) = sends {
                ty + 1
            } else {
                count
            };
            m.met(Number(count.into()))?;
            (0..count).try_for_each(|_| node(b, m))?;
            return self.ends(it, head, &roots, m);
        }
        // each node after its children, the last first
        told.order.clear();
        told.places.clear();
        told.places.resize(told.begins.len() - 1, 0);
        let mut work = Vec::from_iter(roots.iter().map(|&it| (it, false)));
        while let Some((k, below_it_done)) = work.pop() {
            if below_it_done {
                told.order.push(k);
                told.places[k as usize] = told.order.len() as u32;
            } else if *told.places.get(k as usize)? == 0 {
                work.push((k, true));
                let its = told.begins[k as usize].1..told.begins[k as usize + 1].1;
                work.extend(told.children[its].iter().map(|&it| (it, false)));
            }
        }
        let m = &mut Writes::<false> {
            file: self,
            targets,
            told,
            out,
            here,
            nameless,
        };
        put(m.out, m.told.order.len() as u64);
        for at in 0..m.told.order.len() {
            m.here = m.told.order[at];
            let at = m.told.begins[m.here as usize].0;
            node(&mut Bytes(&self.bytes[at..]), m)?;
        }
        self.ends(it, head, &roots, m)
    }

    /// What follows the nodes. `head`: of a definition, its rank and kind.
    fn ends<M: Meets>(
        &self,
        it: &Item,
        head: Option<(u128, u8)>,
        roots: &[u32],
        m: &mut M,
    ) -> Option<()> {
        let b = &mut Bytes(&self.bytes[it.levels..]);
        if matches!(it.kind, itag::DATA | itag::RECORD) {
            return signature(b, m, it.kind);
        }
        if let Some((rank, kind)) = head {
            list(b, m, |b, m| m.met(Text(b.small()?)))?;
            m.met(Number(rank)).and(m.met(Tag(kind)))?;
        }
        roots.iter().try_for_each(|&it| m.met(Term(it)))
    }
}
