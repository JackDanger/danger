// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A body whose ranges, exits and scopes are proved as it is written.

ghost { from Rattle.body.specs.Ranges use CanStart, IsInRange };
ghost { from Rattle.body.specs.Typing use IsScoped };
ghost { from Rattle.types.specs.Checks.Kinds use World };
ghost { from Rattle.types.specs.Table use Has };

use base::ItemId;
use body::{Callee, Declaration, Function, Operand, Site, Statement, Writer};
use types::{Generics, Table};

/// A block that calls a function with the parameter, and leaves.
pub fn one_call(
    table: Table,
    generics: Generics,
    declaration: Declaration,
    called: ItemId,
    site: Site,
) -> Function
    requires { Has table declaration.ty }
    ensures in_range { IsInRange result }
    ensures starts { CanStart result }
    ensures scoped { (world : World) → IsScoped world result }
{
    let mut writer = Writer::new();
    let parameter = writer.declare(declaration);
    let returned = writer.declare(declaration);
    writer.begin_scope(site);
    writer.begin_block(site);

    let arguments = writer.arguments(&[], &[]);
    let callee = writer.callee(Callee::Function(called, arguments));
    let operands = writer.operands(&[Operand::Move(parameter)]);
    writer.push(site, Statement::Call(returned, callee, operands));
    writer.push(site, Statement::Exit(0));

    writer.end();
    writer.end_scope(&[returned]);
    writer.finish(table, generics, 1, declaration.ty)
}

/// A loop that awaits the parameter, and leaves if it is canceled. Canceling it unstarted returns.
pub fn one_await(table: Table, generics: Generics, declaration: Declaration, site: Site) -> Function
    requires { Has table declaration.ty }
    ensures in_range { IsInRange result }
    ensures starts { CanStart result }
    ensures scoped { (world : World) → IsScoped world result }
{
    let mut writer = Writer::new();
    let future = writer.declare(declaration);
    writer.begin_loop(site);
    writer.begin_await(site, future, future, future, declaration.ty, &[future]);
    writer.push(site, Statement::Exit(0));
    writer.end();
    writer.end();

    writer.begin_cancel();
    writer.push(site, Statement::Return(Operand::Move(future)));
    writer.finish(table, generics, 1, declaration.ty)
}
