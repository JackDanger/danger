// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// A trait's bound under a `for<..>` serves other lifetimes only if it ranges over all that can be named.

trait For<'a, W>: 'a {}
fn lasts<A: 'static>(_: &A) {}

trait Free where for<'j, 'k> Self::Of<'k, 'j>: For<'j, Self::Other<'k>> { type Of<'a, 'b>; type Other<'a>; }
fn free<T: Free>(it: &T::Of<'_, 'static>) { lasts(it) }
fn bad_free<T: Free>(it: &T::Of<'static, '_>) { lasts(it) }

trait Repeats where for<'k> Self::Of<'k, 'k>: For<'k, u8> { type Of<'a, 'b>; }
fn bad_repeated<T: Repeats>(it: &T::Of<'_, 'static>) { lasts(it) }

trait InType where for<'k> Self::Of<&'k u8>: For<'k, u8> { type Of<U>; }
fn in_a_type<T: InType>(it: &T::Of<&'static u8>) { lasts(it) }
fn bad_by_position<T: InType>(it: &T::Of<(&'static u8, &u8)>) { lasts(it) }
fn bad_no_position<T: InType>(it: &T::Of<u8>) { lasts(it) }

trait Implies where for<'j, 'k> Self::Of<'k, 'j>: For<'j, &'j &'k u8> { type Of<'a, 'b>; }
fn bad_out_of_range<T: Implies>(it: &T::Of<'_, 'static>) { lasts(it) }

trait OwnClause where for<'j, 'k> Self::Of<'j, 'k>: For<'j, u8> { type Of<'a, 'b> where 'a: 'b; }
fn with_its_clause<T: OwnClause>(it: &T::Of<'static, '_>) { lasts(it) }

trait Ordered { type Pair<'a, 'b> where 'b: 'a; }
trait OtherClause: Ordered where for<'j, 'k> Self::Of<'k, 'j>: For<'j, <Self as Ordered>::Pair<'j, 'k>> { type Of<'a, 'b>; }
fn bad_without_a_clause<T: OtherClause>(it: &T::Of<'_, 'static>) { lasts(it) }

trait Narrow<'a, W>: For<'a, u8> {}
trait Inherits where for<'j, 'k> Self::Of<'k, 'j>: Narrow<'j, &'j &'k u8> { type Of<'a, 'b>; }
fn bad_by_a_supertrait<T: Inherits>(it: &T::Of<'_, 'static>) { lasts(it) }

trait Apart where for<'j, 'k> Self::Of<'k>: Narrow<'static, (&'j Self, &'k &'k u8)> { type Of<'a>; }
fn narrowing_another<T: Apart>(it: &T::Of<'_>) { lasts(it) }

trait Empty where for<'j, 'k> Self::Of<'k>: For<'k, (&'j Self, &'static &'j u8)> { type Of<'a>; }
fn bad_with_no_range<T: Empty>(it: &T::Of<'static>) { lasts(it) }

trait Tied where for<'k> Self::Of<'k>: For<'static, (Self::Other<'k>, &'static &'k u8)> { type Of<'a>; type Other<'a>; type Plain; }
fn bad_by_a_binding<'a, T: Tied<Other<'a> = u8>>(it: &T::Of<'a>) { lasts(it) }
fn bad_as_a_value<'a, T: Tied<Of<'a> = <T as Tied>::Plain>>(it: &T::Plain) { lasts(it) }

trait Lend { type Item<'a>; }
trait Asks<'t>: Lend<Item<'t> = u8> + Sized where for<'k> Self::Of<'k>: For<'static, (Self::By<'k, Self>, &'static &'k u8)> { type Of<'a>; type By<'a, U: Lend<Item<'a> = u8>>; }
fn bad_by_a_parameter<'a, T: Asks<'a>>(it: &T::Of<'a>) { lasts(it) }

trait Base<'a> { type Part: For<'a, u8>; fn part(it: &'a u8) -> &'a Self::Part; }
trait Above<'a, W>: Base<'a> {}
fn part_of_the_bound<U: 'static, T: for<'a> Above<'a, &'a U>>(it: &'static u8) { lasts(T::part(it)) }
fn bad_part_out_of_range<U, T: for<'a> Above<'a, &'a U>>(it: &'static u8) { lasts(T::part(it)) }
