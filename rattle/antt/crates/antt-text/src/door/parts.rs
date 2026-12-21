// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A part that stands alone, read into the session's own terms: its ids are the session's.

pub use super::read::Shares;
use super::read::{Reader, Told};
use super::{Bytes, part};
use antt_terms::Globals;
use antt_terms::data::DataSig;
use antt_terms::globals::Statement;
use antt_terms::record::RecordSig;
use antt_terms::syntax::{DataId, DefId, TmId};

pub enum Part<'a> {
    Def {
        id: u32,
        levels: Vec<&'a str>,
        rank: u128,
        /// as on the wire
        kind: u8,
        ty: TmId,
        body: Option<TmId>,
    },
    Data(u32, DataSig),
    Record(u32, RecordSig),
    Judge(Vec<DefId>, Vec<&'a str>, Statement),
}

/// None: the bytes are not one part of tag 1, 2, 3 or 5. If the session's arena has no room for its nodes, it unwinds with that limit.
/// `shares`: for a definition, with whether it holds the body of the next, and whether it is that one.
pub fn read<'a>(
    g: &Globals,
    bytes: &'a [u8],
    name: &str,
    shares: Option<(&mut Shares, [bool; 2])>,
    nodes: &mut Vec<TmId>,
) -> Option<Part<'a>> {
    let (shares, how) = shares.unzip();
    let mut r = Reader {
        bytes: Bytes(bytes),
        told: &mut Told::default(),
        ours: &Some,
        own: None,
        open: None,
        shares,
        nodes: Vec::new(),
    };
    let tag = r.bytes.byte()?;
    r.shares.take_if(|_| tag != 1);
    if tag == part::JUDGE {
        r.nodes(g)?;
        let (first, levels) = (r.list(Reader::def)?, r.list(Reader::text)?);
        let statement = match (r.bytes.byte()?, r.term()?, r.term()?) {
            (0, ty, tm) => Statement::Holds { ty, tm },
            (1, a, b) => Statement::EqualTypes { a, b },
            (2, a, b) => Statement::Equal {
                ty: r.term()?,
                a,
                b,
            },
            _ => return None,
        };
        *nodes = r.nodes;
        return (r.bytes.0.is_empty()).then_some(Part::Judge(first, levels, statement));
    }
    let id = r.bytes.number()?;
    let part = match tag {
        1 => {
            match how {
                Some(how) => r.shared_nodes(g, how)?,
                None => r.nodes(g)?,
            }
            let (levels, rank) = (r.list(Reader::text)?, r.bytes.number()?);
            let (kind, ty) = (r.bytes.byte().filter(|it| *it <= 4)?, r.term()?);
            let body = if kind == 0 { Some(r.term()?) } else { None };
            Part::Def {
                id,
                levels,
                rank,
                kind,
                ty,
                body,
            }
        }
        2 => {
            r.own = Some((id, DataId(id)));
            Part::Data(id, r.data_sig(g, name)?)
        }
        3 => Part::Record(id, r.record_sig(g, name)?),
        _ => return None,
    };
    *nodes = r.nodes;
    r.bytes.0.is_empty().then_some(part)
}
