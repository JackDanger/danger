// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading function pointers. A function that borrows the static shows that each function there keeps the
//! pointer's contract, as if it had made the pointer.

use super::first_pointers::Part;
use super::named::{NOT_NAMED, all_of};
use super::values::Claims;
use super::{NOT_PLAIN, Reading};
use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::Variable;
use crate::items::Callable;
use crate::terms::expr::{Expr, Node};
use crate::terms::instances::Type;
use base::ItemId;
use goals::{Declared, ReadOnly};
use mir::{Constant, PackedDeclaration};
use types::{Head, KindRef};

/// A function at its generic arguments.
#[derive(Drop)]
struct Code<'a> {
    function: Callable<'a>,
    arguments: Vec<Type<'a>>,
    /// The checker's `Pointed`.
    pointed: Expr<'a>,
}

impl<'a> Builder<'a> {
    pub(super) fn read_code(
        &mut self,
        claims: &mut Claims<'a>,
        within: &'a ReadOnly,
        ty: &Type<'a>,
        constants: &[Constant<'a>],
    ) -> Result<Reading<'a>, Unsupported> {
        let (x, mut keys, mut proofs) = (self.exprs, Vec::new(), Vec::new());
        let (mir, named) = (
            self.import(&within.declared().mir(), &[]),
            self.named_in(within.mir()),
        );
        for constant in constants {
            let code = self.instance_in(constant, (mir, &named))?;
            if !keys.contains(&code.pointed) {
                keys.push(code.pointed);
                let finds = self.show_code(claims, (code.function, &code.arguments), ty)?;
                proofs.push(x.pair(x.refl(), finds));
            }
        }

        let (all, each) = (x.list(&keys), x.nested(&proofs, x.unit()));
        Ok(Reading {
            reader: x.call("code_reader", &[all]),
            law: x.call(
                "reads_code",
                &[
                    self.own_givens(),
                    mir,
                    x.refl(),
                    self.type_name(ty),
                    all,
                    each,
                ],
            ),
        })
    }

    /// The logic's `IsOwnedCode` for each pointer in a static that holds a cell.
    pub(super) fn own_first_code(
        &mut self,
        claims: &mut Claims<'a>,
        (declared, mir): (&Declared, &'a PackedDeclaration),
        pointers: &[Part<'a>],
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let within = self.import(&declared.mir(), &[]);
        let named = self.named_in(mir);

        let mut proofs = Vec::new();
        for pointer in pointers {
            let code = self.instance_in(&pointer.value, (within, &named))?;
            let ty = self.pointer_to(&code, &pointer.types)?;
            let finds = self.show_code(claims, (code.function, &code.arguments), &ty)?;
            let rule = x.call("owns_code", &[self.own_givens(), x.refl()]);
            proofs.push(x.apply(rule, &[self.type_name(&ty), code.pointed, finds]));
        }
        Ok(x.nested(&proofs, x.unit()))
    }

    fn id_mark(&self, function: Callable<'a>) -> Expr<'a> {
        let x = self.exprs;
        x.call("number", &[x.add(Node::Number(function.id().to_bits()))])
    }

    /// The checker's `IsCallee`.
    fn show_code(
        &mut self,
        claims: &mut Claims<'a>,
        code: (Callable<'a>, &[Type<'a>]),
        ty: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mark) = (self.exprs, self.id_mark(code.0));
        let (rule, keeps) = self.point_statically(code, ty, mark)?;
        let kept = match &keeps.goal {
            Some((name, claim)) => x.call(
                "with_answer",
                &[claims.add(x, name, *claim), keeps.follows],
            ),
            None => keeps.follows,
        };
        Ok(x.apply(rule, &[kept]))
    }

    /// A function picks the contracts of the pointers in its promoted values, as it does for those that it
    /// makes. A static that is an item has the default ones.
    pub(crate) fn choose_for_promoted(
        &mut self,
        id: ItemId,
        borrow: Variable<'a>,
    ) -> Result<(), Unsupported> {
        if self.plan.items().find(id).is_some() {
            return Ok(());
        }

        let mut pending = vec![self.plain_type(self.function.declaration(borrow).ty)];
        while let Some(ty) = pending.pop() {
            if let Head::Function { .. } = ty.head {
                self.choose_contract(&ty)?;
            } else {
                pending.extend_from_slice(&ty.parts);
            }
        }
        Ok(())
    }

    /// The first of these that has the function's signature.
    fn pointer_to(&mut self, code: &Code<'a>, types: &[Type<'a>]) -> Result<Type<'a>, Unsupported> {
        for ty in types {
            if self.has_signature((code.function, &code.arguments), ty)? {
                return Ok(ty.clone());
            }
        }
        if !types.is_empty() && !code.arguments.is_empty() {
            return self.unsupported(NOT_NAMED);
        }
        self.unsupported(
            "a static with a cell, and a function pointer whose type only a private field shows",
        )
    }

    fn instance_in(
        &mut self,
        pointer: &Constant<'a>,
        (within, named): (Expr<'a>, &[Option<Type<'a>>]),
    ) -> Result<Code<'a>, Unsupported> {
        let Constant::Function(id, terms) = pointer else {
            return self.unsupported(NOT_PLAIN);
        };
        let Some(KindRef::Function(it)) = self.plan.closed().find(*id).map(|it| it.kind()) else {
            return self.unsupported(NOT_NAMED);
        };
        let Some(passed) = all_of(terms.clone(), named) else {
            return self.unsupported(NOT_NAMED);
        };
        let Some(arguments) = self.with_markers(it.item(), passed) else {
            return self.unsupported(NOT_NAMED);
        };

        let (x, mut numbers) = (self.exprs, Vec::new());
        for term in terms.clone() {
            numbers.push(x.number(term));
        }
        Ok(Code {
            function: self.callable(it)?,
            arguments,
            pointed: x.call(
                "pointed",
                &[within, x.add(Node::Number(id.to_bits())), x.list(&numbers)],
            ),
        })
    }
}
