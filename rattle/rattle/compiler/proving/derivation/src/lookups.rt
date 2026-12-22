// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the body's types and callees are among the items. It is found once, so no rule or name looks
//! an item up.

ghost {
  from Rattle.body.specs.Ranges use
    HasCallee, HasKeys, HasPlace, HasType, HasVariable, IsInside, OperandIn, StatementIn
};
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.derivation.specs.Handles.Arms use ArmFits };
ghost { from Rattle.derivation.specs.Handles.Lookups use AreFor };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::operators::points_inside_operators;
use crate::set::Set;
use crate::source::Source;
use body::{
    Arm, Callee, CalleeId, Operand, Operands, Place, Point, Ranged, Rvalue, Statement, Variable,
};
use types::{Access, Head, Item, ItemKind, LangItem, Ty};

/// What is read of a type.
#[derive(Clone, Copy)]
pub(crate) struct Kind<'a> {
    /// A struct's, an enum's or a closure's.
    pub(crate) item: Option<&'a Item>,
    /// A slice or a `dyn` pointer is a struct, but it borrows as a reference does.
    pub(crate) access: Option<Access>,
    pub(crate) variants: Option<u32>,
}

#[derive(Clone, Copy)]
struct Called<'a> {
    name: &'a str,
    is_closure: bool,
    gives_place: bool,
}

/// What a call is named after.
#[derive(Clone, Copy)]
pub(crate) struct Call<'a> {
    pub(crate) name: &'a str,
    /// The closure or pointer that is called.
    pub(crate) called: Option<Operand>,
    /// The `boxed` of `*boxed`, or the `list` of `list[i]`.
    pub(crate) lender: Option<Operand>,
}

#[derive(Drop)]
pub(crate) struct Lookups<'a> {
    kinds: Vec<Kind<'a>>,
    called: Vec<Called<'a>>,
    inside_operators: Set<Point>,
}

impl<'a> Lookups<'a> {
    ghost {
      from Rattle.derivation.specs.Handles.Lookups use
        AllFit, AreFor, AreLong, Fits, HasReceiver, Lends, ValueFits, kind_at
    };

    /// It fails if the body names an item that isn't there, or has a statement that no typed body has.
    pub(crate) fn new(source: &Source<'a>, function: Ranged<'_>) -> Option<Self>
        ensures { IfSome result (AreFor (read function)) }
    {
        let all = Lookups {
            kinds: kinds_of(source, function)?,
            called: called_by(source, function)?,
            inside_operators: points_inside_operators(function),
        };
        if all.all_fit(function) {
            Some(all)
        } else {
            None
        }
    }

    #[inline]
    pub(crate) fn is_inside_operator(&self, point: Point) -> bool {
        self.inside_operators.contains(point)
    }

    #[inline]
    pub(crate) fn of_type(&self, _function: Ranged<'_>, ty: Ty) -> Kind<'a>
        requires long { AreLong (read _function) self.now }
        requires ty { HasType (read _function) ty }
    {
        self.kinds[ty.index() as usize]
    }

    #[inline]
    pub(crate) fn of_place(&self, function: Ranged<'_>, place: Place) -> Kind<'a>
        requires long { AreLong (read function) self.now }
        requires place { HasPlace (read function) place }
        ensures { kind_at (read function) self.now place ≡ Some result }
    {
        self.kinds[function.places().ty(place).index() as usize]
    }

    /// How a variable that is set by a reborrow borrows.
    pub(crate) fn lent_by(&self, function: Ranged<'_>, variable: Variable) -> Access
        requires long { AreLong (read function) self.now }
        requires variable { HasVariable (read function) variable }
        requires lends { Lends (read function) self.now variable }
    {
        let whole = function.places().of(variable);
        self.of_place(function, whole).access.unwrap()
    }

    pub(crate) fn call(
        &self,
        function: Ranged<'_>,
        callee: CalleeId,
        operands: Operands,
    ) -> Call<'a>
        requires long { AreLong (read function) self.now }
        requires callee { HasCallee (read function) callee }
        requires operands { IsInside (read function).tables.operands operands.field-0 }
        requires receiver { HasReceiver (read function) self.now callee operands }
        ensures called { IfSome result.called (OperandIn (read function)) }
        ensures lender { IfSome result.lender (OperandIn (read function)) }
    {
        let it = self.called[callee.index() as usize];
        let receiver = if it.is_closure | it.gives_place {
            Some(function.operands(operands)[0])
        } else {
            None
        };
        Call {
            name: it.name,
            called: match function.callee(callee) {
                Callee::Indirect(pointer) => Some(Operand::Copy(pointer)),
                _ if it.is_closure => receiver,
                _ => None,
            },
            lender: if it.gives_place { receiver } else { None },
        }
    }

    fn all_fit(&self, function: Ranged<'_>) -> bool
        requires { AreLong (read function) self.now }
        ensures { IsTrue result → AllFit (read function) self.now }
    {
        for index in 0..function.on_cancel().end().index() {
            if !self.fits(function, function.statement(Point::from_index(index))) {
                return false;
            }
        }
        true
    }

    fn fits(&self, function: Ranged<'_>, statement: &Statement) -> bool
        requires long { AreLong (read function) self.now }
        requires statement { StatementIn (read function) statement.now }
        ensures { IsTrue result → Fits (read function) self.now statement.now }
    {
        match *statement {
            Statement::Call(_, callee, operands) => {
                let it = self.called[callee.index() as usize];
                !(it.is_closure | it.gives_place) | !function.operands(operands).is_empty()
            }
            Statement::Assign(variable, value) => self.value_fits(function, variable, value),
            Statement::Switch(place, arms, _) => {
                let variants = self.of_place(function, place).variants;
                arms_fit(function, variants, function.arms(arms))
            }
            _ => true,
        }
    }

    fn value_fits(&self, function: Ranged<'_>, variable: Variable, value: Rvalue) -> bool
        requires long { AreLong (read function) self.now }
        requires variable { HasVariable (read function) variable }
        ensures { IsTrue result → ValueFits (read function) self.now variable value }
    {
        match value {
            Rvalue::Reborrow(_) => {
                let whole = function.places().of(variable);
                self.of_place(function, whole).access.is_some()
            }
            _ => true,
        }
    }
}

fn kinds_of<'a>(source: &Source<'a>, function: Ranged<'_>) -> Option<Vec<Kind<'a>>>
    ensures { IfSome result λ it. length it ≡ length (read function).table.entries }
{
    let table = function.table();
    let mut kinds = Vec::with_capacity(table.len() as usize);
    for index in 0..table.len() {
        kinds.push(kind_of(source, table.head_at(Ty::from_index(index)))?);
    }
    Some(kinds)
}

fn kind_of<'a>(source: &Source<'a>, head: Head) -> Option<Kind<'a>> {
    let access = match head {
        Head::Named(id) => return named(source.find(id)?),
        Head::Reference(access) => Some(access),
        _ => None,
    };
    Some(Kind {
        item: None,
        access,
        variants: None,
    })
}

fn named<'a>(item: &'a Item) -> Option<Kind<'a>> {
    let ItemKind::Type(definition) = item.kind() else {
        return None;
    };
    Some(Kind {
        item: Some(item),
        access: match item.lang() {
            Some(LangItem::RefSlice | LangItem::RefDyn) => Some(Access::Shared),
            Some(LangItem::MutSlice | LangItem::MutDyn | LangItem::PinDyn) => Some(Access::Unique),
            Some(LangItem::BoxDyn) => Some(Access::Owning),
            _ => None,
        },
        variants: Some(u32::try_from(definition.variants().len()).ok()?),
    })
}

fn called_by<'a>(source: &Source<'a>, function: Ranged<'_>) -> Option<Vec<Called<'a>>>
    ensures {
        IfSome result λ it. length it ≡ length (read function).tables.callees
    }
{
    let mut called = Vec::with_capacity(function.callees().len());
    for callee in function.callees() {
        called.push(look_up(source, *callee)?);
    }
    Some(called)
}

fn look_up<'a>(source: &Source<'a>, callee: Callee) -> Option<Called<'a>> {
    let (trait_id, index, is_static) = match callee {
        Callee::Function(id, _) => return Some(by_name(source.find(id)?.name())),
        Callee::Indirect(_) => return Some(by_name("call")),
        Callee::Method {
            trait_id,
            index,
            ..
        } => (trait_id, index, true),
        Callee::DynMethod {
            trait_id,
            index,
            ..
        } => (trait_id, index, false),
    };

    let item = source.find(trait_id)?;
    let ItemKind::Trait(declared) = item.kind() else {
        return None;
    };
    let method = source.find(*declared.methods().get(index as usize)?)?;
    Some(Called {
        name: method.name(),
        is_closure: matches!(
            item.lang(),
            Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce | LangItem::DynFnOnce)
        ),
        gives_place: is_static
            && matches!(
                item.lang(),
                Some(
                    LangItem::Deref
                        | LangItem::DerefMut
                        | LangItem::DerefMove
                        | LangItem::Index
                        | LangItem::IndexMut
                )
            ),
    })
}

fn by_name<'a>(name: &'a str) -> Called<'a> {
    Called {
        name,
        is_closure: false,
        gives_place: false,
    }
}

fn arms_fit(function: Ranged<'_>, variants: Option<u32>, arms: &[Arm]) -> bool
    requires { All (HasKeys (read function)) arms.now }
    ensures { IsTrue result → All (ArmFits (read function) variants) arms.now }
{
    for arm in arms {
        if !arm_fits(function, variants, *arm) {
            return false;
        }
    }
    true
}

fn arm_fits(function: Ranged<'_>, variants: Option<u32>, arm: Arm) -> bool
    requires { HasKeys (read function) arm }
    ensures { IsTrue result → ArmFits (read function) variants arm }
{
    let keys = function.keys(arm);
    match variants {
        _ if keys.is_empty() => false,
        Some(count) => are_below(keys, count),
        None => true,
    }
}

fn are_below(keys: &[u64], count: u32) -> bool
    ensures { IsTrue result → All (λ key. key < count) keys.now }
{
    for key in keys {
        if *key >= count as u64 {
            return false;
        }
    }
    true
}
