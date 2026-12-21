// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Passing the lifetimes and levels of a written type down to the variables of a pattern.

ghost { from Rattle.typeck.specs.Ids use Grows, HasAnyTy, HasItem, HasPattern, HasTy };
ghost { from Rattle.typeck.specs.Patterns use HasShare };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };

use super::Checker;
use crate::{Pattern, PatternKind};
use base::SmallVec;
use types::{Head, Item, Lifetime, Ty, levels_at};
use walk::{Postorder, Preorder, Step};

/// Which part of a written type a subpattern gets.
#[derive(Clone, Copy)]
enum Share {
    Whole,
    FieldOf { variant: u32 },
    Element { rest: Option<u32> },
}

impl<'src> Checker<'src> {
    /// Gives each variable of the pattern its part of `written`.
    pub(super) fn annotate_variables(&mut self, pattern: Pattern, written: Ty)
        requires { HasPattern self.old.cx pattern × HasTy self.old.cx written }
        ensures { Grows self.old.cx self.new.cx }
    {
        let mut walk = Preorder::new(((0, pattern), (Share::Whole, written)));
        'walk: while let Some(((position, part), (share, whole))) = walk.next() {
            if let Some(ty) = self.written_part(whole, share, position)
                && self.cx.names_lifetime_or_level(ty)
            {
                self.annotate_part(part, ty, &mut walk);
            }
        }
    }

    /// Adds the subpatterns to the walk.
    fn annotate_part(
        &mut self,
        pattern: Pattern,
        written: Ty,
        walk: &mut Preorder<((u32, Pattern), (Share, Ty))>,
    )
        requires {
            HasPattern self.old.cx pattern
            × HasTy self.old.cx written
            × All (HasShare self.old.cx) walk.old
        }
        ensures { Grows self.old.cx self.new.cx × All (HasShare self.new.cx) walk.new }
    {
        let (run, share) = match self.cx.pattern_kind(pattern) {
            PatternKind::Binding(variable, by, inner) => {
                if let Some(inner) = inner {
                    walk.push(((0, inner), (Share::Whole, written)));
                }
                let ty = match by {
                    Some(access) if self.as_pin_ref(self.cx.declaration(variable).ty).is_some() => {
                        let reference = self.cx.reference(access, written);
                        self.pin_ref(self.cx.pattern_span(pattern), reference)
                    }
                    Some(access) => self.cx.reference(access, written),
                    None => written,
                };
                return self.cx.add_annotation(variable, ty);
            }
            PatternKind::Deref(inner) if let Some((_, pointee)) = self.cx.as_reference(written) => {
                return walk.push(((0, inner), (Share::Whole, pointee)));
            }
            PatternKind::Construct(variant, fields) => (fields, Share::FieldOf { variant }),
            PatternKind::Slice(parts, rest, _) => (parts, Share::Element { rest }),
            PatternKind::Or(alternatives) => (alternatives, Share::Whole),
            _ => return,
        };
        walk.enter_with(self.cx.subpatterns(run), (share, written));
    }

    fn written_part(&mut self, whole: Ty, share: Share, position: u32) -> Option<Ty>
        requires { HasTy self.old.cx whole }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        match share {
            Share::Whole => Some(whole),
            Share::FieldOf { variant } => self.written_field(whole, variant, position),
            Share::Element { rest } if rest == Some(position) => None,
            Share::Element { .. } => self.cx.children(whole).first().copied(),
        }
    }

    fn written_field(&mut self, whole: Ty, variant: u32, field: u32) -> Option<Ty>
        requires { HasTy self.old.cx whole }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        if let Some((element, _)) = self.cx.as_array(whole) {
            return Some(element);
        }
        let Head::Named(id) = self.cx.head(whole) else {
            return self.cx.children(whole).get(field as usize).copied();
        };
        let (item, definition) = self.cx.definition(id);
        if let Some(it) = definition.variants().get(variant as usize)
            && let Some(declared) = it.fields().get(field as usize)
        {
            return self.substitute(item, declared.ty(), whole);
        }

        // The pattern is of another type.
        if !self.cx.has_reported() {
            self.cx.note_flaw();
        }
        None
    }

    /// A field's type at the arguments of `whole`, unless it has an associated type.
    fn substitute(&mut self, item: &Item, declared: Ty, whole: Ty) -> Option<Ty>
        requires {
            HasItem self.old.cx item.now × Has item.now.table declared × HasTy self.old.cx whole
        }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        let (table, mut walk) = (item.table(), Postorder::new(declared));
        'parts: loop {
            match walk.step() {
                Step::Enter(part) => match table.head_at(part) {
                    Head::Parameter(index) => walk.finish(self.cx.child(whole, index as usize)),
                    Head::Part(_) => return None,
                    _ => walk.open(part, table.children_at(part)),
                },
                Step::Leave(part) => {
                    let (head, mut lifetimes) = (
                        self.cx.declared_head(item, part, walk.results()),
                        SmallVec::new(),
                    );
                    for &lifetime in table.lifetimes_at(part) {
                        lifetimes.push(self.lifetime_in(whole, lifetime));
                    }
                    let levels = levels_at(table.levels(part), self.cx.levels(whole), None);
                    let made = self.cx.make_with_levels(
                        head,
                        lifetimes.as_slice(),
                        levels.as_slice(),
                        walk.results(),
                    );
                    walk.finish(made);
                }
                Step::Done => return Some(walk.result()),
            }
        }
    }

    fn lifetime_in(&self, whole: Ty, lifetime: Lifetime) -> Lifetime
        requires { HasTy self.now.cx whole }
    {
        let Lifetime::Declared(index) = lifetime else {
            return lifetime;
        };
        let Some(&given) = self.cx.lifetimes(whole).get(index as usize) else {
            self.cx.note_flaw();
            return lifetime;
        };
        given
    }
}
