// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types at the places of a print, and the colors of its names. The types are those that the elaborator recorded while it checked the
//! groups that were printed: each record says which node or name of the tree it is about ([`About`]), the printer says the same of
//! each place, and the two are joined by that. The print's text is not read.
//!
//! All this is worked out when the session is over ([`crate::session::print_modules`]), from its tables. It is for a display, like the
//! print itself: nothing in antt goes by it.

use super::{DeclaredAt, PlaceId, Printed, Stands};
use crate::ast::GlobalId;
use crate::elab::{About, Info, InfoKind, KernelRef, Named, Run, Table};
use crate::hash::{Map, Set, TextMap};
use crate::report::CutBy;
use crate::scope::{FileId, GlobalKind};
use crate::session::PRIM_FILE;
use antt_ide::TokenKind;
use antt_terms::Globals;
use std::ops::Range;
use std::sync::Arc;

/// The types at one place of a print: each is a number in [`Printed::shown`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Typed {
    pub place: PlaceId,
    /// What is declared of the name. For an item: `(Module) name : T`, from the item as the kernel admitted it, so under a `module _`
    /// block `T` begins with the block's parameters; one line for each candidate of a constructor's name that several share. For a
    /// use of a variable: the type at its binder. For the label of a record term's field: what is declared of the field.
    pub declared: Option<u32>,
    /// The type at this place, as it was elaborated there. For the label of a record term's field: the type that its value is checked
    /// against, computed to its head. For the label of a named argument: the type that its value was checked against.
    pub here: Option<u32>,
    /// The computed forms of a variable's `declared` and of `here`, where they read otherwise ([`crate::session::CheckOptions::computed_types`]). No names are placed in them.
    pub declared_computed: Option<u32>,
    pub here_computed: Option<u32>,
}

/// A text that a hover shows. It names variables as a goal does at the place of the tree where it was recorded: as they were built, a hidden one primed; in a term that antt read
/// for the host, by the names that the host lent. The print may spell them otherwise.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shown {
    pub text: String,
    /// where the text names an item, in its order: the bytes, and the item by its whole name ([`Stands::Global`])
    pub names: Vec<(Range<u32>, Stands)>,
    /// if `text` is only a beginning: the bound at which it stops
    pub cut: Option<CutBy>,
}

/// What a session that is over knows of its items, for the prints that it made.
pub(crate) struct Items<'s> {
    globals: &'s Globals,
    table: &'s Table,
    /// each module's name, by the file id that its sites carry
    modules: Map<FileId, &'s str>,
    /// those, and the built-in modules' names
    declaring: Map<FileId, Arc<str>>,
    by_name: TextMap<Arc<str>, GlobalId>,
    by_kernel: Map<KernelRef, GlobalId>,
    stack: antt_terms::StackBudget,
    /// [`crate::session::CheckOptions::whole_types`]
    whole: Option<crate::report::WholeTypes>,
}

/// How an editor colors a name of an item of this kind.
pub(crate) fn color_of(kind: GlobalKind) -> TokenKind {
    match kind {
        GlobalKind::Def | GlobalKind::Lifted => TokenKind::Definition,
        GlobalKind::Sort => TokenKind::DataType,
        GlobalKind::Con { .. } => TokenKind::Constructor,
        GlobalKind::Record => TokenKind::Record,
        GlobalKind::Field { .. } => TokenKind::Field,
        GlobalKind::Set | GlobalKind::Bundle => TokenKind::Ruleset,
        GlobalKind::Tactic(..) => TokenKind::Keyword,
    }
}

impl<'s> Items<'s> {
    #[expect(
        clippy::disallowed_methods,
        reason = "read when the session is over, for a display: nothing that is saved goes by it"
    )]
    pub(crate) fn new(
        globals: &'s Globals,
        table: &'s Table,
        modules: impl Iterator<Item = (FileId, &'s str)>,
        stack: antt_terms::StackBudget,
        whole: Option<crate::report::WholeTypes>,
    ) -> Items<'s> {
        let (mut by_name, mut by_kernel) = (TextMap::default(), Map::default());
        for (g, row) in table.rows() {
            let name = crate::session::whole_name_of(globals, table, g);
            // (a declaration that was refused may share its name with one that was admitted, which is the one that is meant)
            if row.kernel != KernelRef::Unadmitted || !by_name.contains_key(&name) {
                by_name.insert(name, g);
            }
            by_kernel.insert(row.kernel, g);
        }
        let modules: Vec<_> = modules.collect();
        let built_in = crate::session::built_in_modules(globals.natives());
        let named = |(file, name): (FileId, &str)| (file, Arc::from(name));
        Items {
            globals,
            table,
            declaring: (modules.iter().copied().map(named))
                .chain(built_in.map(named))
                .collect(),
            modules: modules.into_iter().collect(),
            by_name,
            by_kernel,
            stack,
            whole,
        }
    }

    /// How an editor colors a name of the item `g`.
    fn color(&self, g: GlobalId) -> TokenKind {
        color_of(self.table.whether_it_waits_or_not(g).kind)
    }

    /// The item that a printed type names.
    fn named(&self, item: KernelRef) -> Option<GlobalId> {
        match item {
            // (a record's field and a sealed constant are definitions to the kernel, and have rows of their own kinds)
            KernelRef::Def(d) => (self.by_kernel.get(&KernelRef::Def(d)))
                .or_else(|| self.by_kernel.get(&KernelRef::Field(d)))
                .or_else(|| self.by_kernel.get(&KernelRef::Sealed(d)))
                .copied(),
            item => self.by_kernel.get(&item).copied(),
        }
    }

    /// [`Typed::declared`] of the item `g`, and the bound that stopped the text, if one did.
    fn declared(&self, g: GlobalId) -> Option<(String, Option<CutBy>)> {
        let (globals, table) = (self.globals, self.table);
        let (declared, cut) =
            crate::session::declared_as_admitted(globals, table, g, self.stack, self.whole)?;
        let declared = match self.modules.get(&table.get(g).site.file) {
            Some(module) => format!("({module}) {declared}"),
            None => format!("(prelude) {declared}"),
        };
        Some((declared, cut))
    }

    fn declared_at(&self, g: GlobalId) -> Option<DeclaredAt> {
        let site = self.table.whether_it_waits_or_not(g).site;
        // (what the kernel, the elaborator or a core text declares is placed past the end of its module's text)
        let past = (site.file == PRIM_FILE && crate::session::builtin_text(site).is_none())
            || (crate::session::may_be_a_native_childs(site.file)
                && site.span.start == site.span.end);
        Some(DeclaredAt {
            module: Arc::clone(self.declaring.get(&site.file).filter(|_| !past)?),
            at: site.span,
        })
    }

    /// Gives each place of `print` its color and the place of what it uses, and lays `recorded`, the types that were recorded of the printed groups, over the places.
    pub(crate) fn lay_over(&self, print: &mut Printed, recorded: &[Info]) {
        let item = |name: &Arc<str>| self.by_name.get(name).copied();
        // (what the printer has colored stays: a level parameter, a projection's label, a part of an operator)
        for p in print.places.iter_mut().filter(|p| p.kind.is_none()) {
            p.kind = match &p.stands {
                Stands::Declared(Some(name)) | Stands::Global(name) => {
                    item(name).map(|g| self.color(g))
                }
                Stands::Declared(None) => Some(TokenKind::Definition),
                Stands::Bound => Some(TokenKind::Binder),
                Stands::OneOf(_) => Some(TokenKind::Constructor),
                Stands::Module(_) => Some(TokenKind::Module),
                Stands::Label => Some(TokenKind::Field),
                Stands::Local(_) | Stands::Written => None,
            };
        }
        // (A use of what the print itself declares is colored as the declaration is, and a use of a binder as a variable. It may
        // stand before it: a fixity line, a `where` function in its clause, a later member of a `mutual` block.)
        for k in 0..print.places.len() {
            if let (Stands::Local(to), None) = (&print.places[k].stands, print.places[k].kind) {
                print.places[k].kind = match print.places[to.0 as usize].kind {
                    Some(TokenKind::Binder) => Some(TokenKind::Variable),
                    declared => declared,
                };
            }
        }
        for p in &mut print.places {
            if let Stands::Global(name) = &p.stands {
                p.declared_at = item(name).and_then(|g| self.declared_at(g));
            }
        }
        if recorded.is_empty() {
            return;
        }
        // What was recorded, by what it is about. A node that was recorded more than once keeps its last reading in each branch
        // ([`Info::add_reading`]). A name keeps each distinct reading, in the order met, and so does a name that heads an
        // application, of its type at that use. (An editor keeps the same of a text: `ide.rs`.)
        let mut nodes: Map<About, Vec<(Option<Run>, &Info)>> = Map::default();
        let mut names: Map<About, Vec<&Info>> = Map::default();
        let mut at_their_use: Map<About, Vec<&Info>> = Map::default();
        let mut computed: Map<(About, &str), &str> = Map::default();
        let mut fields: Map<About, GlobalId> = Map::default();
        // (under a split of a face a label may name another field in each branch)
        let mut of_two_fields: Set<About> = Set::default();
        for i in recorded {
            match i.kind {
                InfoKind::Checked | InfoKind::Synthesized => {
                    i.add_reading(nodes.entry(i.about).or_default(), i);
                }
                InfoKind::Name | InfoKind::HeadAtItsUse => {
                    let readings = match i.kind {
                        InfoKind::Name => &mut names,
                        _ => &mut at_their_use,
                    };
                    let readings = readings.entry(i.about).or_default();
                    if !readings.iter().any(|r| r.ty == i.ty && r.cut == i.cut) {
                        readings.push(i);
                    }
                }
                InfoKind::Computed => {
                    computed.extend(i.ty.split_once('\n').map(|(of, it)| ((i.about, of), it)));
                }
                InfoKind::NormalForm
                | InfoKind::NormalFormButForProofs
                | InfoKind::NoNormalForm => {}
                // (which field a label names: it has no type)
                InfoKind::Projection | InfoKind::Label => {
                    if let Some(Named::Item(field)) = i.names.first().map(|n| n.of)
                        && let Some(field) = self.named(field)
                        && fields
                            .insert(i.about, field)
                            .is_some_and(|other| other != field)
                    {
                        of_two_fields.insert(i.about);
                    }
                }
            }
        }
        for p in print
            .places
            .iter_mut()
            .filter(|p| p.stands == Stands::Label)
        {
            let label = (p.label.map(About::Name)).filter(|label| !of_two_fields.contains(label));
            if let Some(&field) = label.and_then(|label| fields.get(&label)) {
                p.field = Some(crate::session::whole_name_of(
                    self.globals,
                    self.table,
                    field,
                ));
                p.declared_at = self.declared_at(field);
            }
        }
        let mut texts = Texts {
            items: self,
            shown: Vec::new(),
            known: TextMap::default(),
        };
        // (in the editor's order: the node that the name is, the name's type at the use that it heads, the name's own entry)
        let both = |all: &[&Info], texts: &mut Texts<'_, '_>| {
            let its = |i: &&Info| computed.get(&(i.about, &*i.ty)).copied();
            let each = || Vec::from_iter(all.iter().map(|i| its(i).unwrap_or(&i.ty))).join(" ∣ ");
            let any = all.iter().any(|i| its(i).is_some());
            (
                texts.readings(all),
                any.then(|| texts.as_it_stands(each(), None)),
            )
        };
        let here_of = |about: About, texts: &mut Texts<'_, '_>| -> Option<(u32, Option<u32>)> {
            let of_the_name = |about: About| {
                (at_their_use.get(&about).or_else(|| names.get(&about))).map(Vec::as_slice)
            };
            let head = match about {
                About::Node(tree, node) => About::Head(tree, node),
                other => other,
            };
            if about == About::Place {
                return None;
            }
            // (a tactic's account of its call is recorded as a node's type is, at the tactic's name)
            if let Some(whole) = nodes.get(&head).or_else(|| nodes.get(&about)) {
                let mut distinct: Vec<&Info> = Vec::new();
                for (_, i) in whole {
                    if !distinct.iter().any(|r| r.ty == i.ty && r.cut == i.cut) {
                        distinct.push(i);
                    }
                }
                return Some(both(&distinct, texts));
            }
            (of_the_name(head).or_else(|| of_the_name(about))).map(|all| both(all, texts))
        };
        let (here, computed): (Vec<_>, Vec<_>) = (print.places.iter())
            .map(|p| p.about.and_then(|about| here_of(about, &mut texts)).unzip())
            .unzip();
        let mut declared_of: Map<GlobalId, Option<u32>> = Map::default();
        let mut declared = |g: GlobalId, texts: &mut Texts<'_, '_>| {
            *declared_of.entry(g).or_insert_with(|| {
                self.declared(g)
                    .map(|(text, cut)| texts.as_it_stands(text, cut))
            })
        };
        for (k, p) in print.places.iter().enumerate() {
            let declared = match &p.stands {
                Stands::Declared(Some(name)) | Stands::Global(name) => {
                    item(name).and_then(|g| declared(g, &mut texts))
                }
                Stands::OneOf(candidates) => {
                    // (`cut` speaks of a text's end: a line that is cut says so in words)
                    let lines: Vec<String> = (candidates.iter())
                        .filter_map(|name| self.declared(item(name)?))
                        .map(|(line, cut)| match cut {
                            Some(_) => line + antt_text::print::CUT_MARKER,
                            None => line,
                        })
                        .collect();
                    (!lines.is_empty()).then(|| texts.as_it_stands(lines.join("\n"), None))
                }
                // (a use of what the print itself binds or declares)
                Stands::Local(to) => match &print.places[to.0 as usize].stands {
                    Stands::Declared(Some(name)) => {
                        item(name).and_then(|g| declared(g, &mut texts))
                    }
                    _ => here[to.0 as usize],
                },
                // (of a record term's label the elaborator has recorded which field it names)
                Stands::Label => (p.about.and_then(|about| fields.get(&about).copied()))
                    .and_then(|field| declared(field, &mut texts)),
                Stands::Declared(None) | Stands::Bound | Stands::Module(_) | Stands::Written => {
                    None
                }
            };
            let binder = match p.stands {
                Stands::Local(to) if print.places[to.0 as usize].stands == Stands::Bound => {
                    Some(to)
                }
                _ => None,
            };
            if declared.is_some() || here[k].is_some() {
                print.types.push(Typed {
                    place: PlaceId(k as u32),
                    declared,
                    here: here[k],
                    declared_computed: binder.and_then(|to| computed[to.0 as usize].flatten()),
                    here_computed: computed[k].flatten(),
                });
            }
        }
        print.shown = texts.shown;
    }
}

/// The texts of one print's types in the making, each kept once.
struct Texts<'i, 's> {
    items: &'i Items<'s>,
    shown: Vec<Shown>,
    /// by its text, each of `shown` that has that text: two equal texts may name other items
    known: TextMap<String, Vec<u32>>,
}

impl Texts<'_, '_> {
    fn keep(&mut self, shown: Shown) -> u32 {
        let alike = self.known.entry(shown.text.clone()).or_default();
        if let Some(&no) = alike.iter().find(|no| self.shown[**no as usize] == shown) {
            return no;
        }
        alike.push(self.shown.len() as u32);
        self.shown.push(shown);
        self.shown.len() as u32 - 1
    }

    /// `text`, in which no name is placed.
    fn as_it_stands(&mut self, text: String, cut: Option<CutBy>) -> u32 {
        let names = Vec::new();
        self.keep(Shown { text, names, cut })
    }

    /// The readings `all` of one place, of which there is at least one, as one text: several are set apart by ` ∣ `.
    fn readings(&mut self, all: &[&Info]) -> u32 {
        let marker = antt_text::print::CUT_MARKER;
        let (mut text, mut names, mut cut) = (String::new(), Vec::new(), None);
        for (k, i) in all.iter().enumerate() {
            if k > 0 {
                // (`cut` speaks of the text's end: a reading that is cut and is not the last says so in words)
                if cut.is_some() {
                    text.push_str(marker);
                }
                text.push_str(" ∣ ");
            }
            let by = text.len() as u32;
            text.push_str(i.ty.strip_suffix(marker).unwrap_or(&i.ty));
            names.extend(i.names.iter().filter_map(|n| {
                let Named::Item(item) = n.of else { return None };
                let g = self.items.named(item)?;
                let whole = crate::session::whole_name_of(self.items.globals, self.items.table, g);
                Some((n.at.start + by..n.at.end + by, Stands::Global(whole)))
            }));
            cut = i.cut;
        }
        self.keep(Shown { text, names, cut })
    }
}
