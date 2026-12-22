// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Owes<level l> logic l {}

fn unbound() logic l {}

fn may_leave_it_out<level l, T: Owes, F: Fn<l>(u8) -> u8>(_it: T, _step: F) logic l {}

fn after_a_bound<level l>() -> impl Copy logic l {
    0u8
}

#[derive(Debug)]
struct Shown<level l> logic l;

fn not_a_level<T, F: Fn<T>(u8)>(_step: F) {}

fn logic_first<level l, T>() where logic l, T: Owes {}

fn fraction<level l>() where l >= 1.0, logic l {}

fn too_high<level l>() where l >= 17, logic l {}

struct Byte(u8);

impl<level l> Byte logic l {
    fn sees_its_block<F: Fn<l>(u8)>(_step: F) {}

    fn another<level m>() logic m {}
}

#[derive(Clone, Debug)]
struct Tuple<level l, T>(T) where T: Owes<l>, logic l;

fn main() -> u8 {
    0
}
