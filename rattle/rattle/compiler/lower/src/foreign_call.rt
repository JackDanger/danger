// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lowers a function that calls foreign code.

ghost { from Rattle.base.specs.Item use child_id };
ghost { from Rattle.foreign.specs.Crossing use is_needed };
ghost { from Rattle.lower.specs.BuiltIn use root_id };
ghost { use Rattle.lower.specs.Foreign as spec };
ghost { from Rattle.lower.specs.Foreign use crossing_id, forwarder };
ghost { from Rattle.lower.specs.Internal.Providing use Adds };
ghost { from Rattle.lower.specs.Lowers use OnlyGrows };
ghost { from Rattle.mir.specs.Items use written_function_of };
ghost {
  from Rattle.types.types use item-ItemKind as ItemKind, item-signature-Signature as Signature
};
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use List as prelude_List_ };

use crate::Lowered;
use crate::checked::to_u32;
use crate::constants::string;
use base::ItemId;
use foreign::Crossing;
use mir::{BodyBuf, Function, FunctionRef, Generics, List, Operand, PackedFunction, Statement};
use types::{Item, Items};

/// It passes its arguments to its adapter, which has no MIR. So it is an ordinary function to its callers.
pub(crate) fn define(id: ItemId, header: &Function<'_>, adapter: &str, out: &mut Lowered)
    ensures grows { OnlyGrows out.old out.new }
    ensures adds {
        let called = child_id (root_id "extern") adapter.now in
        Adds out.old out.new [ (id, forwarder (written_function_of header.now) called) ] []
    }
{
    let returned = to_u32(header.parameters.len());
    let mut arguments = Vec::new();
    for parameter in 0..returned {
        arguments.push(Operand::Copy(parameter));
    }

    let callee = FunctionRef::Function(object::foreign_id(adapter), List::empty());
    let mut body = BodyBuf::new();
    body.push(&Statement::Call(returned, callee, List::new(&arguments)));
    body.push(&Statement::Return(Operand::Copy(returned)));

    let variables = [header.result];
    out.define(
        id,
        &Function {
            generics: Generics {
                parameter_count: header.generics.parameter_count,
                terms: header.generics.terms.clone(),
            },
            parameters: header.parameters.clone(),
            result: header.result,
            variables: List::new(&variables),
            entry: mir::Entry::Start,
            body: body.as_body(),
        },
    );
}

pub(crate) fn declare_crossing(
    items: &Items,
    item: &Item,
    header: PackedFunction,
    out: &mut Lowered,
)
    ensures grows { OnlyGrows out.old out.new }
    ensures adds {
        (it : Signature)
        → item.now.kind ≡ ItemKind.Function it
        → IsTrue (is_needed item.now)
        → (bytes : prelude_List_ ℕ) × All (λ byte. byte < 256) bytes
          × Adds out.old out.new [] [ spec.string (crossing_id item.now.path.id) bytes ]
    }
{
    if let Some(crossing) = Crossing::new(items, item, header) {
        string(
            Crossing::constant_of(item.id()),
            &crossing.into_bytes(),
            out,
        );
    }
}
