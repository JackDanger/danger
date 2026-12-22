// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Turns a draft into a function, with only the locals and terms that its body uses, and spares.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir.types use item-Entry as Entry_variants_ };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    AreTyped, HasItsTerms, IsTyped, IsTypedDraft, reads_in
};
ghost {
  from Rattle.mir_optimizer.specs.Copies use
    AreWrittenAs, Finishes, IsFinished, IsWrittenAs, context_in, drafted, finished, finishes,
    maps_by, rewrites_by
};
ghost { from Rattle.mir_optimizer.specs.Numbering use number_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use HasItsLocals, IsScoped, below, up_to
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsPlain, IsTame };
ghost {
  from Rattle.mir_optimizer.specs.Terms use
    AreLaidOut, AreWritten, Fits, IsTypeBelow, KeepsItems, count_of
};
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleMirOptimizer.Copying use Copies, Host, names };
ghost { from RattleMirOptimizer.Renaming use SameTerm };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.Option use some };

use crate::draft::Draft;
use crate::mapping::{Mapping, map_leaf};
use crate::numbering::Numbering;
use crate::table::Table;
use crate::terms::{Mentioned, TermId, Terms};
use crate::walk::{Nesting, Rewriter, TOP, rewrite};
use crate::writer::Writer;
use mir::{
    Body, BodyBuf, Entry, Function, Generics, List, Local, Operand, PackedFunction, Place,
    Statement, TermBuf, TermIndex, Ty,
};
use std::mem::swap;

/// In bytes. Storage between these sizes may get a spare variable.
const LARGEST_PAIR: u64 = 16;

const LARGEST_SPARE: u64 = 1 << 20;

/// A thread reuses one, since its tables are as long as the table of terms.
#[derive(Drop)]
pub struct Finisher<'a> {
    /// The draft's, while it works.
    table: Terms<'a>,
    terms: Mentioned,
    locals: Numbering,
    /// How many locals the draft has.
    local_count: u32,
    /// How many of them keep their numbers.
    kept: u32,
    ghost has_kept: { kept ≤ length locals.items },
    ghost has_written: { AreWritten table terms.numbering.items terms.written },
}

impl<'a> Finisher<'a> {
    pub fn new(draft: &Draft<'a>) -> Self {
        Finisher {
            table: draft.terms.blank(),
            terms: Mentioned::new(),
            locals: Numbering::new(),
            local_count: 0,
            kept: 0,
        }
    }

    /// It adds a variable of each type that is wanted.
    pub fn finish(
        &mut self,
        body: Body<'_>,
        wanted: &[TermId],
        draft: &mut Draft<'a>,
        out: &mut Writer,
    ) -> PackedFunction
        requires parameters { draft.old.parameter_count ≤ length draft.old.locals }
        requires body { IsScoped (length draft.old.locals) (body_of body) }
        requires tame { IsTame 0 (body_of body) }
        requires typed { IsTypedDraft draft.old (body_of body) }
        requires wanted { All (below (count_of draft.old.terms)) wanted.now }
        ensures scoped { HasItsLocals result }
        ensures tame { IsTame 0 (body_of result.body) }
        ensures learns {
            (host : Host)
            → Fits (context_in host) draft.new.terms
            → Fits (context_in host) draft.old.terms
              × (AreLaidOut (context_in host) (draft.old.result ∷ draft.old.locals)
                  → IsFinished host.program host.instances host.terms draft.old
                      (body_of body)
                      (function_of result))
        }
        ensures items { KeepsItems draft.old.terms draft.new.terms }
        ensures terms { HasItsTerms result }
        ensures plain { IsPlain result }
    {
        self.kept = 0;
        self.terms.clear();
        self.locals.clear();
        self.local_count = draft.locals.len();
        swap(&mut self.table, &mut draft.terms);

        keep_first(draft.parameter_count, &mut self.locals);
        self.kept = draft.parameter_count;
        let returned = self.number_type(draft.result);
        let copy = self.copy(body, out);
        let kept = self.kept;
        let used = self.locals.items().as_slice().to_vec();
        let types = self.write_types(used.as_slice(), &draft.locals);
        let spares = self.write_spares(wanted);
        let all = joined(&types, &spares);
        let function = pack(self.terms.written(), all.as_slice(), kept, returned, &copy);

        self.terms.clear();
        swap(&mut self.table, &mut draft.terms);
        function
    }

    fn copy(&mut self, body: Body<'_>, out: &mut Writer) -> BodyBuf
        requires listed { All (below self.old.local_count) self.old.locals.items }
        requires body { IsScoped self.old.local_count (body_of body) }
        requires tame { IsTame 0 (body_of body) }
        requires typed { IsTyped (count_of self.old.table) (body_of body) }
        ensures listed { All (below self.old.local_count) self.new.locals.items }
        ensures scoped { IsScoped (length self.new.locals.items) (body_of result) }
        ensures tame { IsTame 0 (body_of result) }
        ensures learns {
            Finishes
              (self.old.table, self.old.terms.numbering, self.old.locals, self.old.kept)
              (self.new.table, self.new.terms.numbering, self.new.locals, self.new.kept)
              λ w. Copies (finished w) (drafted w) 0 (body_of body) (body_of result)
        }
        ensures items { KeepsItems self.old.table self.new.table }
        ensures grows {
            length self.old.terms.numbering.items ≤ length self.new.terms.numbering.items
        }
        ensures typed { IsTyped (length self.new.terms.numbering.items) (body_of result) }
    {
        let outer = out.open();
        rewrite(body, TOP, self, out);
        out.close(outer)
    }

    fn write_types(&mut self, locals: &[Local], tys: &Table<Ty>) -> Table<Ty>
        requires listed { All (below (length tys.now)) locals.now }
        requires typed { AreTyped (count_of self.old.table) tys.now }
        ensures locals { self.new.locals ≡ self.old.locals }
        ensures count { length result ≡ length locals.now }
        ensures types {
            Finishes
              (self.old.table, self.old.terms.numbering, self.old.locals, self.old.kept)
              (self.new.table, self.new.terms.numbering, self.new.locals, self.new.kept)
              λ w. AreWrittenAs w tys.now locals.now result
        }
        ensures items { KeepsItems self.old.table self.new.table }
        ensures grows {
            length self.old.terms.numbering.items ≤ length self.new.terms.numbering.items
        }
        ensures typed { AreTyped (length self.new.terms.numbering.items) result }
    {
        let mut written = Table::new();
        for local in locals {
            let ty = self.write_local(*local, tys);
            written.push(ty);
        }
        written
    }

    /// The types of variables that nothing names.
    fn write_spares(&mut self, wanted: &[TermId]) -> Table<Ty>
        requires { All (below (count_of self.old.table)) wanted.now }
        ensures locals { self.new.locals ≡ self.old.locals }
        ensures types {
            Finishes
              (self.old.table, self.old.terms.numbering, self.old.locals, self.old.kept)
              (self.new.table, self.new.terms.numbering, self.new.locals, self.new.kept)
              λ w. AreLaidOut (context_in (finished w)) result
        }
        ensures items { KeepsItems self.old.table self.new.table }
        ensures grows {
            length self.old.terms.numbering.items ≤ length self.new.terms.numbering.items
        }
        ensures typed { AreTyped (length self.new.terms.numbering.items) result }
    {
        let mut written = Table::new();
        for &term in wanted {
            self.write_spare(term, &mut written);
        }
        written
    }

    fn write_spare(&mut self, term: TermId, written: &mut Table<Ty>)
        requires written { AreTyped (length self.old.terms.numbering.items) written.old }
        requires term { term < count_of self.old.table }
        ensures locals { self.new.locals ≡ self.old.locals }
        ensures types {
            Finishes
              (self.old.table, self.old.terms.numbering, self.old.locals, self.old.kept)
              (self.new.table, self.new.terms.numbering, self.new.locals, self.new.kept)
              λ w.
                AreLaidOut (context_in (finished w)) written.old
                → AreLaidOut (context_in (finished w)) written.new
        }
        ensures items { KeepsItems self.old.table self.new.table }
        ensures grows {
            length self.old.terms.numbering.items ≤ length self.new.terms.numbering.items
        }
        ensures typed { AreTyped (length self.new.terms.numbering.items) written.new }
    {
        let Some(size) = self.table.size(Ty::Term(term)) else {
            return;
        };
        if !is_spared(size.bytes) {
            return;
        }
        if !self.table.has_layout(Ty::Term(term)) {
            return;
        }
        let ty = self.number_type(Ty::Term(term));
        written.push(ty);
    }

    fn write_local(&mut self, local: Local, tys: &Table<Ty>) -> Ty
        requires listed { local < length tys.now }
        requires typed { AreTyped (count_of self.old.table) tys.now }
        ensures locals { self.new.locals ≡ self.old.locals }
        ensures ty {
            Finishes
              (self.old.table, self.old.terms.numbering, self.old.locals, self.old.kept)
              (self.new.table, self.new.terms.numbering, self.new.locals, self.new.kept)
              λ w. (old : _) × (slice_get tys.now local ≡ Some old) × IsWrittenAs w old result
        }
        ensures items { KeepsItems self.old.table self.new.table }
        ensures grows {
            length self.old.terms.numbering.items ≤ length self.new.terms.numbering.items
        }
        ensures typed { IsTypeBelow (length self.new.terms.numbering.items) result }
    {
        self.number_type(tys.item(local))
    }

    fn number_type(&mut self, ty: Ty) -> Ty
        requires { IsTypeBelow (count_of self.old.table) ty }
        ensures count { self.new.local_count ≡ self.old.local_count }
        ensures locals { self.new.locals ≡ self.old.locals }
        ensures ty {
            Finishes
              (self.old.table, self.old.terms.numbering, self.old.locals, self.old.kept)
              (self.new.table, self.new.terms.numbering, self.new.locals, self.new.kept)
              λ w. IsWrittenAs w ty result
        }
        ensures items { KeepsItems self.old.table self.new.table }
        ensures grows {
            length self.old.terms.numbering.items ≤ length self.new.terms.numbering.items
        }
        ensures typed { IsTypeBelow (length self.new.terms.numbering.items) result }
    {
        match ty {
            Ty::Term(index) => Ty::Term(self.number_term(index)),
            _ => ty,
        }
    }

    fn number_term(&mut self, term: TermId) -> TermIndex
        requires { term < count_of self.old.table }
        ensures count { self.new.local_count ≡ self.old.local_count }
        ensures locals { self.new.locals ≡ self.old.locals }
        ensures term {
            Finishes
              (self.old.table, self.old.terms.numbering, self.old.locals, self.old.kept)
              (self.new.table, self.new.terms.numbering, self.new.locals, self.new.kept)
              λ w. SameTerm (names (finished w) (drafted w)) term result
        }
        ensures items { KeepsItems self.old.table self.new.table }
        ensures grows {
            length self.old.terms.numbering.items ≤ length self.new.terms.numbering.items
        }
        ensures typed { result < length self.new.terms.numbering.items }
    {
        self.table.mention(term, &mut self.terms)
    }
}

impl<'a> Mapping for Finisher<'a> {
    ghost maps = {
        maps_by
          (finishes λ (it : Self). (it.table, it.terms.numbering, it.locals, it.kept))
          finished drafted
    };

    ghost table = { λ (it : Self). it.table };

    ghost scoping = {
        record {
          IsSound = λ (it : Self). All (below it.local_count) it.locals.items;
          Kept = ℕ;
          kept = λ (it : Self). it.local_count;
          given = up_to;
          Suffices = λ count (it : Self). length it.locals.items ≤ count;
        }
    };

    ghost reading = { reads_in λ (it : Self). it.table };

    ghost typing = { λ _ to (it : Self). length it.terms.numbering.items ≤ to };

    fn operand(&mut self, operand: Operand) -> Operand {
        match operand {
            Operand::Copy(local) => Operand::Copy(self.local(local)),
            Operand::Constant(ty, bits) => Operand::Constant(self.ty(ty), bits),
            Operand::WideConstant(ty, bits) => Operand::WideConstant(self.ty(ty), bits),
        }
    }

    fn local(&mut self, local: Local) -> Local {
        self.locals.number(local)
    }

    fn ty(&mut self, ty: Ty) -> Ty {
        self.number_type(ty)
    }

    fn term(&mut self, index: TermIndex) -> TermIndex {
        self.number_term(index)
    }

    /// `Layouts` finds a field only if the function mentions its type. This refuses a step whose type
    /// has no value: it is past a limit (a vector's lanes, a type's depth), or the step or the
    /// declaration is ill typed.
    fn notice(&mut self, place: &Place<'_>) {
        let (mut ty, mut projections) = (place.ty, place.projections.clone());
        while let Some(projection) = projections.next() {
            let Some(part) = self.table.project(ty, projection) else {
                return self.table.refuse();
            };
            ty = part;
            self.ty(ty);
        }
    }
}

impl<'a> Rewriter for Finisher<'a> {
    ghost rewriting = {
        rewrites_by
          (finishes λ (it : Self). (it.table, it.terms.numbering, it.locals, it.kept))
          finished drafted
          λ _. ⊤
    };

    ghost table = { λ (it : Self). it.table };

    ghost scoping = {
        record {
          IsSound = λ (it : Self). All (below it.local_count) it.locals.items;
          Kept = ℕ;
          kept = λ (it : Self). it.local_count;
          given = up_to;
          Suffices = λ count (it : Self). length it.locals.items ≤ count;
        }
    };

    ghost reading = { reads_in λ (it : Self). it.table };

    ghost typing = { λ _ to (it : Self). length it.terms.numbering.items ≤ to };

    fn leaf(&mut self, leaf: Statement<'_>, _nesting: Nesting, out: &mut Writer) {
        map_leaf(leaf, self, out);
    }

    fn test(&mut self, test: Operand) -> Operand {
        self.operand(test)
    }

    fn storage(&mut self, pointer: Local, ty: Ty, _out: &mut Writer) -> (Local, Ty) {
        (self.local(pointer), self.ty(ty))
    }

    fn refuse(&mut self) {
        self.table.refuse();
    }
}

pub(crate) fn is_spared(bytes: u64) -> bool {
    LARGEST_PAIR < bytes && bytes <= LARGEST_SPARE
}

fn joined(first: &Table<Ty>, second: &Table<Ty>) -> Vec<Ty>
    ensures { result ≡ first.now ++ second.now }
{
    let mut all = first.as_slice().to_vec();
    all.extend_from_slice(second.as_slice());
    all
}

/// Gives the parameters their own numbers.
fn keep_first(count: u32, locals: &mut Numbering)
    requires { locals.old.items ≡ [] }
    ensures numbers { (x : ℕ) → x < count → number_of locals.new x ≡ some x }
    ensures count { length locals.new.items ≡ count }
    ensures listed { All (below count) locals.new.items }
{
    for parameter in 0..count {
        locals.add(parameter);
    }
}

fn pack<'b>(
    terms: &'b TermBuf,
    tys: &'b [Ty],
    parameter_count: u32,
    returned: Ty,
    body: &'b BodyBuf,
) -> PackedFunction
    requires { parameter_count ≤ length tys.now }
    ensures header {
        (result.generics ≡ record { parameter_count = 0; terms = terms.now })
        × (result.result ≡ returned)
    }
    ensures locals {
        (length result.parameters ≡ parameter_count)
        × (result.parameters ++ result.variables ≡ tys.now)
    }
    ensures body { (result.entry ≡ Entry_variants_.Start) × (result.body ≡ body.now) }
{
    let count = parameter_count as usize;
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&tys[..count]),
        result: returned,
        variables: List::new(&tys[count..]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
