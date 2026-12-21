// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.body.specs.Writer.Planning use HasItsAwaits };
ghost { from Rattle.body.specs.Ranges use variables_of };
ghost { from Rattle.body.specs.Storage use stored };
ghost { from Rattle.body.specs.Writer.Writing use Becomes, HasVariable, declaring };

use base::Span;
use body::{
    Coroutine, Declaration, Function, Home, Level, Operand, Point, Ranged, Site, Statement, Step,
    Variable, Writer,
};
use types::{Generics, Interner, Ty};

fn site() -> Site {
    Site::at(Span::new(0, 0))
}

fn declare(writer: &mut Writer) -> Variable
    ensures has { HasVariable writer.new result }
    ensures view { Becomes (declaring writer.old) writer.new }
{
    writer.declare(Declaration {
        site: site(),
        ty: Ty::from_index(0),
        is_mutable: true,
        is_pinned: false,
        home: Home::OnStack,
    })
}

fn finish(writer: &mut Writer, parameter_count: u32) -> Function
    requires { writer.old.opened ≡ [] }
    ensures parameter_count { result.parameter_count ≡ parameter_count }
    ensures variables { variables_of result ≡ writer.old.variables }
    ensures awaits { HasItsAwaits (stored result.tables) result.body }
{
    let generics = Generics::new(Vec::new(), Vec::new(), Vec::new(), Vec::new(), 0);
    writer.finish(
        Interner::new(1).finish(),
        generics,
        parameter_count,
        Ty::from_index(0),
    )
}

#[test]
fn equal_places_share_a_handle() {
    let (mut writer, ty) = (Writer::new(), Ty::from_index(0));
    let variable = declare(&mut writer);
    let whole = writer.place_of(variable);
    let first = writer.step(whole, Step::Field(0), ty);
    let second = writer.step(whole, Step::Field(1), ty);

    assert!(first != second);
    assert!(writer.step(whole, Step::Field(0), ty) == first);
    assert!(writer.root_of(second) == variable);
}

#[test]
fn a_branch_inside_an_arm_keeps_the_arms_apart() {
    let mut writer = Writer::new();
    let variable = declare(&mut writer);
    let tested = writer.place_of(variable);
    let keys: [u64; 2] = [3, 4];

    writer.begin_switch(site(), tested, &keys);
    writer.begin_branch(site(), Operand::Constant(Ty::from_index(0), 1));
    writer.begin_otherwise();
    writer.push(site(), Statement::Unreachable);
    writer.end();
    assert!(
        writer.innermost()
            == Some(Level::Switch {
                has_otherwise: false
            })
    );
    writer.begin_otherwise();
    assert!(
        writer.innermost()
            == Some(Level::Switch {
                has_otherwise: true
            })
    );
    writer.push(site(), Statement::Unreachable);
    writer.end();

    let written = finish(&mut writer, 1);
    let function = Ranged::new(&written).expect("it is in range");
    let Statement::Switch(_, arms, otherwise) = *function.statement(Point::from_index(0)) else {
        panic!("the switch comes first");
    };
    let arm = *function.arms(arms).first().expect("it has an arm");

    assert!(function.arms(arms).len() == 1 && function.keys(arm).len() == 2);
    assert!(arm.body().start().index() == 1 && arm.body().end().index() == 3);
    assert!(otherwise.start().index() == 3 && otherwise.end().index() == 4);
}

#[test]
fn awaits_are_numbered_in_written_order() {
    let (mut writer, ty) = (Writer::new(), Ty::from_index(0));
    let parameter = declare(&mut writer);
    let held = declare(&mut writer);
    let kept = [held];

    writer.begin_scope(site());
    writer.begin_await(site(), held, held, held, ty, &kept);
    writer.begin_await(site(), held, held, held, ty, &kept);
    writer.end();
    writer.end();
    writer.end_scope(&kept);
    writer.begin_cancel();
    writer.push(site(), Statement::Unreachable);

    let coroutine = Coroutine::planned(finish(&mut writer, 1), ty, ty, Vec::new(), false);
    let awaits = coroutine.awaits();
    assert!(awaits.len() == 2 && awaits[0].0.state == 1 && awaits[1].0.state == 2);
    assert!(coroutine.fields() == &[parameter, held]);
}
