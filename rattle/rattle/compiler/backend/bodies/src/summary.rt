// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the plan needs to know of a function, without its body.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.mir_library.specs.Formats.Summary use format as format_of_Summary };
ghost { from Rattle.mir_library.specs.Formats.SummaryHint use format as format_of_Hint };

use crate::left_alone::LeftAlone;
use crate::reader::as_reader;
use encoding::{DecodeError, Decoder, Encode, Encoder};
use limits::{
    MAX_OPTIMIZED_LABELS, MAX_OPTIMIZED_NESTING, MAX_OPTIMIZED_STATEMENTS, MAX_ORDINARY_STATEMENTS,
};
use mir::{
    Body, BodyBuf, Entry, Function, FunctionRef, Generics, List, PackedFunction, Preorder, Rvalue,
    Statement, Ty,
};

/// What the function's `inline` and `cold` attributes ask for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Hint {
    pub is_inline: bool,
    pub(crate) is_insistent: bool,
    pub is_cold: bool,
}

impl Hint {
    pub const UNMARKED: Hint = Hint {
        is_inline: false,
        is_insistent: false,
        is_cold: false,
    };

    pub const INLINE: Hint = Hint {
        is_inline: true,
        is_insistent: false,
        is_cold: false,
    };

    pub const ALWAYS: Hint = Hint {
        is_inline: true,
        is_insistent: true,
        is_cold: false,
    };

    pub const NEVER: Hint = Hint {
        is_inline: false,
        is_insistent: true,
        is_cold: false,
    };

    pub fn with_cold(self, is_cold: bool) -> Hint {
        Hint { is_cold, ..self }
    }

    pub fn is_always(self) -> bool {
        self.is_inline && self.is_insistent
    }

    pub fn is_never(self) -> bool {
        !self.is_inline && self.is_insistent
    }
}

impl Encode for Hint {
    ghost format = { format_of_Hint };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.is_inline.encode(out);
        self.is_insistent.encode(out);
        self.is_cold.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let is_inline = bool::decode(input)?;
        let is_insistent = bool::decode(input)?;
        let is_cold = bool::decode(input)?;
        Ok(Hint {
            is_inline,
            is_insistent,
            is_cold,
        })
    }
}

#[derive(Clone, Drop)]
pub struct Summary {
    pub hint: Hint,
    /// Its statements, or `None` if the optimizer leaves it alone.
    pub size: Option<u32>,
    /// How deeply its loops nest.
    pub loop_depth: u32,
    /// Its terms, and the statements that name another item. Those have no operands, and in place of
    /// a target each has the number of loops around it. A `WithWitness` is here for its terms.
    pub references: PackedFunction,
}

/// What `Summary::size` has, or why it has nothing.
pub(crate) fn optimized_size(function: &Function<'_>) -> Result<u32, LeftAlone> {
    Counter::of(function).optimized_size()
}

impl Summary {
    pub(crate) fn of(function: &Function<'_>, hint: Hint) -> Summary {
        let counter = Counter::of(function);
        let references = PackedFunction::new(&Function {
            generics: Generics {
                parameter_count: function.generics.parameter_count,
                terms: function.generics.terms.clone(),
            },
            parameters: List::empty(),
            result: Ty::Unit,
            variables: List::empty(),
            entry: Entry::Start,
            body: counter.references.as_body(),
        });

        Summary {
            hint,
            size: counter.optimized_size().ok(),
            loop_depth: counter.loop_depth,
            references,
        }
    }

    /// It has only the hint and the size, of a function with this many statements.
    pub(crate) fn of_count(function: &Function<'_>, hint: Hint, count: Option<u32>) -> Summary {
        // Each statement of a plain function counts once.
        let size = match (count, &function.entry) {
            (Some(count), Entry::Start) if count <= MAX_ORDINARY_STATEMENTS => Some(count),
            _ => optimized_size(function).ok(),
        };
        let references = PackedFunction::new(&Function {
            generics: Generics {
                parameter_count: function.generics.parameter_count,
                terms: List::empty(),
            },
            parameters: List::empty(),
            result: Ty::Unit,
            variables: List::empty(),
            entry: Entry::Start,
            body: Body::empty(),
        });
        Summary {
            hint,
            size,
            loop_depth: 0,
            references,
        }
    }
}

impl Encode for Summary {
    ghost format = { format_of_Summary };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.hint.encode(out);
        self.size.encode(out);
        self.loop_depth.encode(out);
        self.references.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let hint = Hint::decode(input)?;
        let size = <Option<u32>>::decode(input)?;
        let loop_depth = u32::decode(input)?;
        let references = PackedFunction::decode(input)?;
        Ok(Summary {
            hint,
            size,
            loop_depth,
            references,
        })
    }
}

#[derive(Drop)]
struct Counter {
    size: u32,
    loop_depth: u32,
    labels: u32,
    /// The sum of the statements' depths.
    nesting: u64,
    unsupported: Option<LeftAlone>,
    references: BodyBuf,
}

/// What is known of a body when the walk enters it.
#[derive(Clone, Copy)]
struct Around {
    loops: u32,
    /// The blocks, loops and branches.
    depth: u32,
    /// How many times the statement that holds it is written.
    copies: u32,
    /// The labels before it.
    labels: u32,
}

impl Counter {
    fn of(function: &Function<'_>) -> Counter {
        let mut counter = Counter {
            size: 0,
            loop_depth: 0,
            labels: 0,
            nesting: 0,
            unsupported: None,
            references: BodyBuf::new(),
        };
        let is_plain = matches!(&function.entry, Entry::Start);
        counter.body(function.body.clone(), is_plain);
        if as_reader(function).is_some() {
            counter.unsupported = None;
        }
        counter
    }

    fn optimized_size(&self) -> Result<u32, LeftAlone> {
        if let Some(reason) = self.unsupported {
            return Err(reason);
        }
        if self.fits() {
            Ok(self.size)
        } else {
            Err(LeftAlone::TooLarge)
        }
    }

    /// A coroutine's plain form repeats what follows a label at most once for each body around it.
    fn body(&mut self, body: Body<'_>, is_plain: bool) {
        let top = Around {
            loops: 0,
            depth: 0,
            copies: is_plain as u32,
            labels: 0,
        };
        let mut walk = Preorder::new(body, top);
        while let Some(statement) = &walk.next_untagged() {
            let around = walk.tag();
            let is_loop = matches!(statement, Statement::Loop(_));
            let is_storage = matches!(statement, Statement::WithStorage(..));
            let is_label = !is_plain && matches!(statement, Statement::Label(_));
            self.labels = self.labels.saturating_add(is_label as u32);
            let inside = Around {
                loops: around.loops.saturating_add(is_loop as u32),
                depth: around.depth.saturating_add(!is_storage as u32),
                copies: around
                    .copies
                    .saturating_add((self.labels > around.labels) as u32),
                labels: self.labels,
            };
            self.loop_depth = self.loop_depth.max(inside.loops);
            self.size = self.size.saturating_add(inside.copies);
            let depths = inside.copies as u64 * around.depth as u64;
            self.nesting = self.nesting.saturating_add(depths);
            self.statement(statement, around.loops);
            walk.enter(statement, inside);
        }
    }

    fn fits(&self) -> bool {
        // On average, a statement is inside the blocks of half the labels.
        let resuming = self.size as u64 * self.labels as u64 / 2;
        let nesting = self.nesting.saturating_add(resuming);
        self.size <= MAX_OPTIMIZED_STATEMENTS
            && self.labels <= MAX_OPTIMIZED_LABELS
            && (self.size <= MAX_ORDINARY_STATEMENTS || nesting <= MAX_OPTIMIZED_NESTING)
    }

    fn statement(&mut self, statement: &Statement<'_>, loops: u32) {
        match statement {
            Statement::Call(_, callee, _) => {
                self.references
                    .push(&Statement::Call(loops, copy(callee), List::empty()));
            }
            Statement::Assign(_, rvalue) => {
                if let Some(pointer) = pointer_to_item(rvalue) {
                    self.references.push(&Statement::Assign(loops, pointer));
                }
            }
            Statement::ReadConstant(..) => self.unsupported = Some(LeftAlone::ReadConstant),
            Statement::WithWitness(table, trait_id, terms, _, _) => {
                self.unsupported = Some(LeftAlone::WithWitness);
                let own = terms.clone();
                self.references.push(&Statement::WithWitness(
                    *table,
                    *trait_id,
                    own,
                    List::empty(),
                    Body::empty(),
                ));
            }
            _ => {}
        }
    }
}

fn pointer_to_item<'b>(rvalue: &Rvalue<'b>) -> Option<Rvalue<'b>> {
    match rvalue {
        Rvalue::FunctionPointer(callee) => Some(Rvalue::FunctionPointer(copy(callee))),
        Rvalue::CFunctionPointer(id) => Some(Rvalue::CFunctionPointer(*id)),
        Rvalue::TablePointer(witness) => Some(Rvalue::TablePointer(*witness)),
        Rvalue::StaticPointer(id) => Some(Rvalue::StaticPointer(*id)),
        Rvalue::ThreadLocalPointer(id) => Some(Rvalue::ThreadLocalPointer(*id)),
        _ => None,
    }
}

fn copy<'b>(callee: &FunctionRef<'b>) -> FunctionRef<'b> {
    match callee {
        FunctionRef::Function(id, arguments) => FunctionRef::Function(*id, arguments.clone()),
        FunctionRef::Method(witness, trait_id, index, arguments) => {
            FunctionRef::Method(*witness, *trait_id, *index, arguments.clone())
        }
        FunctionRef::Indirect(pointer) => FunctionRef::Indirect(*pointer),
        FunctionRef::IndirectC(pointer) => FunctionRef::IndirectC(*pointer),
    }
}
