// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Record declarations (`docs/kernel/signatures.md`, "record declarations as negative
//! signatures"): the negative counterpart of a data declaration. A declared record is
//! **nominal** — its type former `R{ᾱ} ps` has its own identity and is equal only to itself at
//! convertible parameters; two declarations with the same fields are different types — and
//! **non-recursive by rule** ("`data` should be recursive, `record` should not be"): every field type
//! is an ambient type over the parameters and the earlier fields, checked before the record's
//! name exists, so a field cannot mention the record.
//!
//! What is derived is small: the formation type `(ps : Γ_P) → Type ℓ` and the field
//! telescope over `Γ_P`. Introduction is the core's record literal `record {f₁ = t₁; …}` checked
//! against `R ps`, elimination the core's projection `t.f`, both through the same telescope
//! machinery the structural record former of `core.md` uses — so β, η and the Kan
//! operations are that former's.

use crate::data::{Typing, Walk, sig_err, within};
use crate::error::Error;
use crate::level::Level;
use crate::published::View;
use crate::store::FixedState;
use crate::syntax::{Fields, Name, RecordId, Terms, Tm, TmId};
use crate::value::Store;
use std::collections::HashSet;
use std::sync::Arc;

/// A record declaration as handed to [`crate::Globals::add_record`].
#[derive(Clone, Debug)]
pub struct RecordSig {
    pub name: String,
    pub level_names: Vec<String>,
    /// The universe `Type ℓ` the record lives in; every field type must fit in it.
    pub level: Level,
    /// `Γ_P`: each type scoped in the previous parameters.
    pub params: Vec<(String, TmId)>,
    /// The fields, possibly none: each type scoped in `Γ_P` + the earlier fields.
    pub fields: Vec<(String, TmId)>,
}

/// An installed record declaration.
#[derive(Debug)]
pub struct RecordDecl {
    pub id: RecordId,
    pub name: Arc<str>,
    pub level_names: Arc<[Arc<str>]>,
    pub level_params: u32,
    pub level: Level,
    /// `Γ_P` as a field list.
    pub params: Fields,
    /// The field telescope, each type scoped in `Γ_P` + earlier fields.
    pub fields: Fields,
    /// The fields' names in rising order, each with its place.
    places: Box<[(Name, u32)]>,
    /// `(ps : Γ_P) → Type ℓ`, closed.
    pub formation_ty: TmId,
    pub block: crate::syntax::Block,
    pub trace: crate::trace::Trace,
    /// Every other item the declaration's terms mention (set at installation, like `trace`).
    pub mentions: Vec<crate::globals::ItemRef>,
    /// Whether this session's kernel checked it, or took it on trust (`crate::trust`): set when
    /// the declaration is admitted (`Checked` from derivation until then).
    pub admission: crate::trust::Admission,
    /// [`crate::Globals::set_home`]
    pub home: u32,
}

impl RecordDecl {
    pub fn nparams(&self) -> usize {
        self.params.len()
    }

    /// The place of the first field that is called `f`.
    pub fn place_of(&self, f: Name) -> Option<usize> {
        let at = self.places.partition_point(|it| it.0 < f);
        (self.places.get(at)).and_then(|it| (it.0 == f).then_some(it.1 as usize))
    }
}

/// What a record declaration states.
pub(crate) struct Stated<'a> {
    pub(crate) name: &'a str,
    pub(crate) levels: &'a [Arc<str>],
    pub(crate) level: &'a Level,
    pub(crate) params: Vec<(Name, TmId)>,
    pub(crate) fields: Vec<(Name, TmId)>,
}

/// The shape and the scope of a declaration, with nothing typed.
pub(crate) fn in_shape<'v>(
    view: View<'_>,
    st: &mut Store<'v>,
    decl: &RecordDecl,
) -> Result<(), Error> {
    let all = |run: Fields| Vec::from_iter((0..run.len()).map(|k| view.terms.field(run, k)));
    let stated = Stated {
        name: &decl.name,
        levels: &decl.level_names,
        level: &decl.level,
        params: all(decl.params),
        fields: all(decl.fields),
    };
    stated_ok(view, st, &stated, &mut ())
}

/// The parameter telescope; the fields (possibly none — a zero-field record is a unit type with η), names pairwise distinct; each field
/// type a type over `Γ_P` + earlier fields whose universe fits the record's.
pub(crate) fn stated_ok<'v, T: Typing>(
    view: View<'_>,
    st: &mut Store<'v>,
    sig: &Stated<'_>,
    typing: &mut T,
) -> Result<(), Error> {
    let ts = view.terms;
    let w = &mut Walk::new(&view, st, sig.levels, typing);
    let mut cx = w.empty();
    for &(x, a) in &sig.params {
        let here = |e| within(&format!("parameter `{}`", ts.name_str(x)), e);
        cx = w.bind_stated(&cx, (x, a), &here, None)?;
    }
    w.level_ok(sig.level)
        .map_err(|e| within("the record's universe", e))?;
    let mut params = HashSet::with_hasher(FixedState::default());
    if let Some(&(x, _)) = sig.params.iter().find(|it| !params.insert(it.0)) {
        return Err(sig_err(format!(
            "record `{}`: parameter `{}` appears twice",
            sig.name,
            ts.name_str(x)
        )));
    }
    let mut earlier = HashSet::with_hasher(FixedState::default());
    for &(f, a) in &sig.fields {
        if !earlier.insert(f) {
            return Err(sig_err(format!(
                "record `{}`: field `{}` appears twice",
                sig.name,
                ts.name_str(f)
            )));
        }
        // a field named like a parameter would make the declaration's printed form (and its
        // later field types) ambiguous; names are cheap, so the kernel asks for distinct ones
        if params.contains(&f) {
            return Err(sig_err(format!(
                "record `{}`: field `{}` has the name of a parameter",
                sig.name,
                ts.name_str(f)
            )));
        }
        let here = |e| within(&format!("field `{}`", ts.name_str(f)), e);
        let too_large = |l, most| {
            format!(
                "record `{}`: field `{}` lives in `Type {l}`, which does not fit in the record's `Type {most}`",
                sig.name,
                ts.name_str(f)
            )
        };
        cx = w.bind_stated(&cx, (f, a), &here, Some((sig.level, &too_large)))?;
    }
    Ok(())
}

/// The terms that a declaration states: its parameter types, field types and formation type — what
/// its mentions are read from.
pub(crate) fn decl_roots(ts: &Terms, d: &RecordDecl) -> Vec<TmId> {
    let mut roots: Vec<TmId> = (0..d.params.len())
        .map(|k| ts.field(d.params, k).1)
        .collect();
    roots.extend((0..d.fields.len()).map(|k| ts.field(d.fields, k).1));
    roots.push(d.formation_ty);
    roots
}

/// The derived declaration (terms only; nothing evaluated), its block closed.
pub(crate) fn derive(ts: &Terms, id: RecordId, sig: &RecordSig) -> RecordDecl {
    let params: Vec<(Name, TmId)> = sig.params.iter().map(|(x, a)| (ts.name(x), *a)).collect();
    let fields: Vec<(Name, TmId)> = sig.fields.iter().map(|(f, a)| (ts.name(f), *a)).collect();
    let lvl = ts.level(sig.level.clone());
    let formation_ty = crate::data::pis(ts, &params, ts.add(Tm::Type(lvl)));
    // the roots are the parameter types, the field types and the formation type
    let mut roots: Vec<TmId> = params.iter().map(|p| p.1).collect();
    roots.extend(fields.iter().map(|f| f.1));
    roots.push(formation_ty);
    let mut places = Box::from_iter(fields.iter().map(|it| it.0).zip(0..));
    places.sort();
    let block = ts.close_block(&roots);
    RecordDecl {
        id,
        name: sig.name.as_str().into(),
        level_names: sig
            .level_names
            .iter()
            .map(|s| Arc::from(s.as_str()))
            .collect(),
        level_params: sig.level_names.len() as u32,
        level: sig.level.clone(),
        params: ts.fields(&params),
        fields: ts.fields(&fields),
        places,
        formation_ty,
        block,
        trace: crate::trace::Trace::default(),
        mentions: Vec::new(),
        admission: crate::trust::Admission::Checked,
        home: 0,
    }
}
