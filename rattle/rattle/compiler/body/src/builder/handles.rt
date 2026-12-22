// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Stores what statements mention, and gives a handle to each.

ghost { from Rattle.body.specs.Ranges use IsInside };
ghost { from RattleLemmas.Quantifiers use All };

use crate::builder::Builder;
use crate::handle::Extent;
use crate::{Arguments, Callee, CalleeId, Operand, Operands, Site, Types, Variable, Variables};
use base::Span;
use base::checked::to_u32;
use types::{Lifetime, Ty};

impl Builder {
    ghost { from Rattle.body.specs.Internal.Progress use handle_of, listing, progress };
    ghost { from Rattle.body.specs.Writer.Fitting use Fits, Keeps, Nothing };
    ghost { from Rattle.body.specs.Writer.Leading use IsLed };
    ghost { use Rattle.body.specs.Ranges as Ranges };
    ghost {
      from Rattle.body.specs.Ranges use
        CalleeIn, HasArguments, HasCallee, HasType, IsInside, OperandIn
    };
    ghost { from Rattle.body.specs.Storage use within };
    ghost { from Rattle.body.specs.Writer.Seeing use Extends, KeepsPoints, Stands };
    ghost { from Rattle.body.specs.Writer.Writing use viewed };
    ghost { from RattleLemmas.Quantifiers use All };
    ghost { from native.List use get_elem? as slice_get };

    pub fn named(&mut self, span: Span, name: &str) -> Site
        ensures progress { progress self.new ≡ progress self.old }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) Nothing }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
    {
        let start = to_u32(self.tables.names.len());
        self.tables.names.push_str(name);
        Site {
            span,
            name: Extent {
                start,
                end: to_u32(self.tables.names.len()),
            },
        }
    }

    pub fn operands(&mut self, operands: &[Operand]) -> Operands
        ensures progress { progress self.new ≡ progress self.old }
        ensures ranged {
            Keeps (viewed self.old) (viewed self.new) λ it. All (OperandIn it) operands.now
        }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures made {
            (count : ℕ)
            → Fits (viewed self.new) count λ it. IsInside it.tables.operands result.field-0
        }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
        ensures holds {
            (parameters : ℕ)
            → Stands
                (viewed self.new)
                parameters
                λ world it. within it.tables.operands result.field-0 ≡ operands.now
        }
        ensures inside { IsInside self.new.tables.operands result.field-0 }
    {
        Operands(Extent::append(&mut self.tables.operands, operands))
    }

    pub fn variables(&mut self, variables: &[Variable]) -> Variables
        ensures tables {
            self.new.tables ≡ record self.old.tables { variables = self.new.tables.variables }
        }
        ensures open { self.new.open ≡ self.old.open }
        ensures arm_starts { self.new.arm_starts ≡ self.old.arm_starts }
        ensures body_end { self.new.body_end ≡ self.old.body_end }
        ensures handle { result ≡ handle_of (progress self.old) variables.now }
        ensures progress { progress self.new ≡ listing (progress self.old) variables.now }
        ensures ranged {
            Keeps
              (viewed self.old)
              (viewed self.new)
              λ it. All (Ranges.HasVariable it) variables.now
        }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures made {
            (count : ℕ)
            → Fits (viewed self.new) count λ it. IsInside it.tables.variables result.field-0
        }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
        ensures holds {
            (parameters : ℕ)
            → Stands
                (viewed self.new)
                parameters
                λ world it. within it.tables.variables result.field-0 ≡ variables.now
        }
    {
        Variables(Extent::append(&mut self.tables.variables, variables))
    }

    pub fn types(&mut self, types: &[Ty]) -> Types
        ensures progress { progress self.new ≡ progress self.old }
        ensures ranged {
            Keeps (viewed self.old) (viewed self.new) λ it. All (HasType it) types.now
        }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures made {
            (count : ℕ) → Fits (viewed self.new) count λ it. IsInside it.tables.types result.field-0
        }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
        ensures inside { IsInside self.new.tables.types result.field-0 }
    {
        Types(Extent::append(&mut self.tables.types, types))
    }

    pub fn arguments(&mut self, lifetimes: &[Lifetime], terms: &[Ty]) -> Arguments
        ensures progress { progress self.new ≡ progress self.old }
        ensures ranged {
            Keeps (viewed self.old) (viewed self.new) λ it. All (HasType it) terms.now
        }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures made { (count : ℕ) → Fits (viewed self.new) count λ it. HasArguments it result }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
        ensures inside {
            IsInside self.new.tables.lifetimes result.lifetimes
            × IsInside self.new.tables.types result.terms
        }
    {
        Arguments {
            lifetimes: Extent::append(&mut self.tables.lifetimes, lifetimes),
            terms: Extent::append(&mut self.tables.types, terms),
        }
    }

    /// The same, with each lifetime left to the borrow checker.
    pub fn inferred_arguments(&mut self, lifetime_count: usize, terms: &[Ty]) -> Arguments
        ensures progress { progress self.new ≡ progress self.old }
        ensures ranged {
            Keeps (viewed self.old) (viewed self.new) λ it. All (HasType it) terms.now
        }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures made { (count : ℕ) → Fits (viewed self.new) count λ it. HasArguments it result }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
        ensures inside {
            IsInside self.new.tables.lifetimes result.lifetimes
            × IsInside self.new.tables.types result.terms
        }
    {
        let start = to_u32(self.tables.lifetimes.len());
        for _ in 0..lifetime_count {
            self.tables.lifetimes.push(Lifetime::Inferred);
        }
        let end = to_u32(self.tables.lifetimes.len());
        Arguments {
            lifetimes: Extent { start, end },
            terms: Extent::append(&mut self.tables.types, terms),
        }
    }

    pub fn callee(&mut self, callee: Callee) -> CalleeId
        ensures progress { progress self.new ≡ progress self.old }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) λ it. CalleeIn it callee }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures made { (count : ℕ) → Fits (viewed self.new) count λ it. HasCallee it result }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
        ensures holds {
            (parameters : ℕ)
            → Stands
                (viewed self.new)
                parameters
                λ world it. slice_get it.tables.callees result.field-0 ≡ Some callee
        }
        ensures inside { result.field-0 < length self.new.tables.callees }
    {
        let id = CalleeId(to_u32(self.tables.callees.len()));
        self.tables.callees.push(callee);
        id
    }

    /// Those that the path of the next callee wrote.
    pub fn levels_of_next(&mut self, levels: &[Option<types::Level>])
        ensures progress { progress self.new ≡ progress self.old }
        ensures view { viewed self.new ≡ viewed self.old }
    {
        let index = to_u32(self.tables.callees.len());
        self.tables.written_levels.add(index, levels);
    }
}
