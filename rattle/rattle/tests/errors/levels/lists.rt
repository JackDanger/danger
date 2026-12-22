// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Owes<level l> logic l {}

trait Above<level m> {
    fn own<level n>(&self);
}

trait Both<level l, level m> logic l {}

struct Held<level m, T>(T);

struct Sized<level m, const N: usize>([u8; N]);

struct Rising<level m, level n> where n >= m + 1;

trait Has {
    type Out;
}

impl Has for Held<3, u8> {
    type Out = u8;
}

fn many<level l, level m, level n>() where n >= { m + 1 }, l >= max(n, 2) + 1, logic l {}

fn arguments<level m, level n, A: Above<{ m + 1 }>, B: Both<_, 2>>(_a: Held<m, A>, _b: Held<B>)
where
    n >= m + 1,
{}

fn pointers<level m>(_at: fn<m>(u8), _bare: fn(u8), _object: &dyn Above<m>) {}

fn numbers(_level: Held<3, u8>, _both: Sized<1, 2>, _length: Sized<2>) {}

fn later<level m, level n>() where m >= n {}

fn above_the_logic<level l, level m>() where m >= l, logic l {}

fn not_the_logic<level m, T: Owes<m>>() {}

fn left_out(_it: Held<_, u8>) {}

fn too_few<level l, T: Both<l>>() logic l {}

fn after_a_type<level m>(_it: Held<u8, m>) {}

fn two<level m>(_it: fn<m, m>()) {}

fn subtracts<level m>(_it: Held<{ m - 1 }, u8>) {}

fn breaks_a_bound(_it: Rising<3, 0>) {}

fn bare_breaks_a_bound(_it: Rising) {}

fn too_high<level m>(_it: Held<{ m + 1 }, u8>) {}

fn no_impl(_it: <Held<5, u8> as Has>::Out) {}

struct Two<level a, level b>;

impl<level a, level b> Has for Two<a, b> where b >= a + 1 {
    type Out = Rising<a, b>;
}

fn breaks_an_impls_bound(_it: <Two<3, 0> as Has>::Out) {}

struct Low<level m>;

impl<level l, level m> Has for Low<m>
where
    l >= m + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16,
    logic l
{
    type Out = Low<{ m + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 }>;
}

fn past_the_limit(_it: <Low<16> as Has>::Out) {}

fn misplaced<T, level m>() {}

fn nine<level a, level b, level c, level d, level e, level f, level g, level h, level i>() {}

extern "C" fn entry<level m>() {}

fn main<level m>() -> u8 {
    0
}
