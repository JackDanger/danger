// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A borrowing destructor, `fn drop(&mut self) { body }`, is sugar for this:
//!
//! ```text
//! fn drop(mut value) {
//!     do {
//!         let self = &mut value;
//!         body
//!     } finally {
//!         unpack value, so that its fields are then dropped where they are
//!     }
//! }
//! ```

ghost {
  from Rattle.typeck.specs.Ids use Builds, Column, Grows, HasExpr, HasRun, HasStatement, HasTy
};

use crate::checker::Checker;
use crate::{Error, Expr, ExprKind, Run, Statement};
use syntax::Ident;
use types::{Access, Head, Ty};

impl<'src> Checker<'src> {
    /// Binds `self`, and gives the method's parameters and the statement that lends its value.
    pub(crate) fn lend_self(&mut self, name: Ident<'src>, ty: Ty, is_pinned: bool) -> (Run, Lender)
        requires { HasTy self.old.cx ty }
        ensures {
            Grows self.old.cx self.new.cx
            × HasRun self.new.cx Column.subpatterns result.0
            × HasExpr self.new.cx result.1.value
            × HasStatement self.new.cx result.1.statement
        }
    {
        let (parameter, value) = self.unnamed(name.span(), ty, true);
        let access = if is_pinned {
            Access::Pinned
        } else {
            Access::Unique
        };
        let reference = self.borrow(access, value);
        let statement = Statement::Let {
            pattern: self.bind_name(name, self.cx.ty(reference)),
            written: None,
            value: Some(reference),
            otherwise: None,
        };
        (
            self.cx.add_subpatterns(&[(0, parameter)]),
            Lender { value, statement },
        )
    }

    /// Runs the body, and then drops each field. With no body, nothing is borrowed.
    pub(crate) fn then_drop_fields(&mut self, lender: Lender, body: Expr, has_no_body: bool) -> Expr
        requires {
            HasExpr self.old.cx lender.value
            × HasStatement self.old.cx lender.statement
            × HasExpr self.old.cx body
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let (ty, span, unit) = (
            self.cx.ty(lender.value),
            self.cx.span(lender.value),
            self.cx.unit(),
        );

        // An array of unknown length has no fields, so core's impl drops its elements.
        if !matches!(self.cx.head(ty), Head::Named(_) | Head::Tuple | Head::Array) {
            if has_no_body {
                return body;
            }
            return self.reject_type(span, ty, Error::NoSuchField(ty));
        }

        let cleanup = self.cx.add(ExprKind::Unpack(lender.value), unit, span);
        if has_no_body {
            return cleanup;
        }

        let ended = self.ending_temporaries(body);
        let statements = self.cx.add_statements(&[lender.statement]);
        let lent = self.cx.add(ExprKind::Block(statements, ended), unit, self.cx.span(body));
        self.cx
            .add(ExprKind::Finally(lent, cleanup), unit, self.cx.span(body))
    }
}

/// The value that is being dropped, and `let self = &mut value;`.
#[derive(Clone, Copy)]
pub(crate) struct Lender {
    value: Expr,
    statement: Statement,
}
