// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Storage that starts where the value that fills it lies, and so has a row as a large local has,
//! and storage that is laid out as its spare local is.

ghost { from Rattle.o3_homes.specs.Bounds use IsRow, IsSurvey, Keeps };

use super::{Survey, size_of};
use crate::rows::{Form, Mention};
use mir::{Local, Operand, Place};

impl<'a> Survey<'a> {
    fn storage(&self, pointer: Operand) -> Option<usize>
        ensures { IsRow self.now result }
    {
        let Operand::Copy(local) = pointer else {
            return None;
        };
        let (row, rows) = (local as usize, &self.found.rows);
        if row < rows.len() && rows[row].is_storage {
            Some(row)
        } else {
            None
        }
    }

    pub(super) fn spare(&self, pointer: Operand) -> Option<usize>
        ensures { IsRow self.now result }
    {
        let Operand::Copy(local) = pointer else {
            return None;
        };
        self.row_of((*self.roots.get(local as usize)?)?)
    }

    /// It has no value yet, so nothing is written.
    pub(super) fn open(&mut self, pointer: Local)
        requires { IsSurvey self.old }
        ensures { Keeps self.old self.new }
    {
        if let Some(row) = self.spare(Operand::Copy(pointer)) {
            let point = self.point.saturating_add(1);
            let own = &mut self.found.rows[row];
            own.is_spare = true;
            own.form = Form::Memory;
            own.opens.push(Mention {
                point,
                relative: None,
            });
        }
    }

    fn is_whole(&self, place: &Place<'_>, size: u64) -> bool {
        place.projections.len() == 0 && size_of(self.layouts, place.ty) == size
    }

    fn is_narrow(&self, value: Operand) -> bool {
        match value {
            Operand::Copy(local) => match self.found.rows.get(local as usize) {
                Some(row) => row.cut.size < 8,
                None => false,
            },
            Operand::Constant(ty, _) => size_of(self.layouts, ty) < 8,
            _ => false,
        }
    }

    fn stored_in(&mut self, spare: usize, place: &Place<'_>, value: Operand)
        requires { IsSurvey self.old × (spare < length self.old.found.rows) }
        ensures { Keeps self.old self.new }
    {
        self.want(value);
        let is_whole = self.is_whole(place, self.found.rows[spare].cut.size);
        if let (true, Some(source)) = (is_whole, self.row(value)) {
            return self.copy(spare, source, Some(0));
        }
        self.stored(value);
        if !is_whole {
            self.peek(spare, 0);
            self.found.rows[spare].uses.is_built = true;
            self.found.rows[spare].is_narrow |= self.is_narrow(value);
        }
        self.write(spare, None);
    }

    pub(super) fn loaded_from(&mut self, local: Local, place: &Place<'_>)
        requires { IsSurvey self.old }
        ensures { Keeps self.old self.new }
    {
        let Some(spare) = self.spare(place.pointer) else {
            return self.loaded(local);
        };
        self.want(Operand::Copy(local));
        let is_whole = self.is_whole(place, self.found.rows[spare].cut.size);
        if let (true, Some(target)) = (is_whole, self.row_of(local)) {
            return self.copy(target, spare, Some(0));
        }
        self.peek(spare, 1);
        self.loaded(local)
    }

    /// Anything may write it until here.
    pub(super) fn close(&mut self, pointer: Local)
        requires { IsSurvey self.old }
        ensures { Keeps self.old self.new }
    {
        if let Some(row) = self.storage(Operand::Copy(pointer)) {
            self.found.rows[row].live.push(self.point.saturating_add(2));
        }
    }

    /// The first store fills it.
    pub(super) fn stored_at(&mut self, place: &Place<'_>, value: Operand)
        requires { IsSurvey self.old }
        ensures { Keeps self.old self.new }
    {
        if let Some(spare) = self.spare(place.pointer) {
            return self.stored_in(spare, place, value);
        }
        if let (Some(storage), Some(source)) = (self.storage(place.pointer), self.row(value))
            && self.found.rows[storage].live.is_empty()
        {
            let filled = self.point.saturating_add(1);
            self.found.rows[storage].live.push(filled);
            self.want(value);
            return self.copy(storage, source, Some(0));
        }
        self.stored(value)
    }
}
