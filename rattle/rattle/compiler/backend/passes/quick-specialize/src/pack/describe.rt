// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Says which instance an id stands for.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir.specs.Meaning use generic_arg_of };
ghost {
  from Rattle.specializer.specs.Internal.Describing use AreKnown, CanDescribe, Ends, IsBound
};
ghost { from Rattle.specializer.specs.Internal.Terms.Steps use HasOutput, Steps, Writes };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Types use Concrete };
ghost { from RattleSpecializer.Meaning use described };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::pack::writer::Writer;
use crate::terms::{TermId, Terms, output};
use base::ItemId;
use mir::{BodyBuf, Entry, Function, FunctionRef, GenericArg, List, PackedFunction, Statement, Ty};

/// A call of `generic` at the term's arguments, after one of the buyer.
#[never_panics]
pub(crate) fn description(
    terms: &mut Terms<'_>,
    writer: &mut Writer,
    term: TermId,
    generic: ItemId,
    buyer: Option<ItemId>,
) -> PackedFunction
    requires { (term < length terms.old.nodes) × CanDescribe terms.old term }
    ensures {
        Steps terms.old terms.new λ declarations. (values : List Concrete)
          → IsBound terms.old term values
          → described declarations (function_of result)
            ≡ some (record { id = generic; generic_args = values })
    }
{
    output::clear_output(terms);
    write_known(terms, term, &mut writer.arguments);
    write_calls(
        &mut writer.body,
        generic,
        List::new(&writer.arguments),
        buyer,
    );
    let description = PackedFunction::new(&Function {
        generics: output::generics(terms),
        parameters: List::empty(),
        result: Ty::Unit,
        variables: List::empty(),
        entry: Entry::Start,
        body: writer.body.as_body(),
    });
    writer.body.clear();
    description
}

/// Writes the arguments of a closed term, as a call names them.
#[never_panics]
pub(crate) fn write_known(terms: &mut Terms<'_>, term: TermId, out: &mut Vec<GenericArg>)
    requires { (term < length terms.old.nodes) × CanDescribe terms.old term }
    ensures steps {
        (values : List Concrete)
        → Steps terms.old terms.new λ declarations.
          HasOutput declarations terms.old
          → IsBound terms.old term values
          → HasOutput declarations terms.new
            × AreKnown declarations terms.new.output out.new values
    }
    ensures writes { Writes terms.old terms.new }
{
    out.clear();
    let node = terms.known(term);
    for index in 0..node.arguments.len {
        let argument = terms.known_argument(term, index);
        let written = output::write(terms, argument);
        out.push(GenericArg::Known(written));
    }
}

#[never_panics]
fn write_calls(
    body: &mut BodyBuf,
    generic: ItemId,
    arguments: List<'_, GenericArg>,
    buyer: Option<ItemId>,
)
    ensures {
        Ends (body_of body.new) (Syntax.function generic (map generic_arg_of arguments))
    }
{
    body.clear();
    if let Some(buyer) = buyer {
        let callee = FunctionRef::Function(buyer, List::empty());
        body.push(&Statement::Call(0, callee, List::empty()));
    }
    let callee = FunctionRef::Function(generic, arguments);
    body.push(&Statement::Call(0, callee, List::empty()));
}
