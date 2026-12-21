// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types and values that repeat a part at each depth. Each reaches antt's limits if its proof doubles there.

#[derive(Drop)]
pub enum Either<T> {
    Left(T),
    Right(T),
}

type Two<T> = Either<Either<T>>;

type Twelve<T> = Two<Two<Two<Two<Two<Two<T>>>>>>;

#[derive(Drop)]
pub struct Mixed<'a, T> {
    pub tuple: (Two<Two<&'a mut T>>, Two<Two<&'a mut T>>),
    pub array: [Two<Two<&'a mut T>>; 2],
    pub first: &'a mut T,
}

fn two<T>(inner: T) -> Two<T> {
    Either::Left(Either::Right(inner))
}

fn twelve(x: &mut u8) -> Twelve<&mut u8> {
    two(two(two(two(two(two(x))))))
}

pub fn given_up<T>(_deep: Twelve<&mut T>) {}

pub fn ended(x: &mut u8) {
    let _deep = twelve(x);
    *x = 1;
}

pub fn beside_others<T: Drop>(mixed: Mixed<'_, T>)
    ensures { mixed.first.new ≡ mixed.first.old }
{}

pub fn in_a_closure(x: &mut u8) {
    let end = |y: &mut u8| {
        let _deep = twelve(y);
    };
    end(x)
}

fn is_left<T>(either: &Either<T>) -> bool {
    matches!(either, Either::Left(_))
}

pub fn returned_on_one_way(x: &mut u8) -> Twelve<&mut u8> {
    let deep = twelve(x);
    if is_left(&deep) {
        return deep;
    }
    twelve(x)
}

#[derive(Drop)]
pub enum Tree<'a> {
    Leaf,
    Node(&'a Tree<'a>, &'a Tree<'a>),
}

fn is_leaf(tree: &Tree<'_>) -> bool {
    matches!(tree, Tree::Leaf)
}

pub fn shared() -> bool {
    let t0 = Tree::Leaf;
    let t1 = Tree::Node(&t0, &t0);
    let t2 = Tree::Node(&t1, &t1);
    let t3 = Tree::Node(&t2, &t2);
    let t4 = Tree::Node(&t3, &t3);
    let t5 = Tree::Node(&t4, &t4);
    let t6 = Tree::Node(&t5, &t5);
    let t7 = Tree::Node(&t6, &t6);
    let t8 = Tree::Node(&t7, &t7);
    let t9 = Tree::Node(&t8, &t8);
    let t10 = Tree::Node(&t9, &t9);
    let t11 = Tree::Node(&t10, &t10);
    let t12 = Tree::Node(&t11, &t11);
    let t13 = Tree::Node(&t12, &t12);
    let t14 = Tree::Node(&t13, &t13);
    let t15 = Tree::Node(&t14, &t14);
    let t16 = Tree::Node(&t15, &t15);
    let t17 = Tree::Node(&t16, &t16);
    let t18 = Tree::Node(&t17, &t17);
    let t19 = Tree::Node(&t18, &t18);
    let t20 = Tree::Node(&t19, &t19);
    is_leaf(&t20)
}
