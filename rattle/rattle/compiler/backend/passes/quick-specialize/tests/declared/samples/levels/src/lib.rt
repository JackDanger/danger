// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type of level `n` has two of level `n - 1`, with other arguments. So its parts double.

use core::marker::PhantomData;

pub struct Left<T>(PhantomData<T>);

pub struct Right<T>(PhantomData<T>);

pub struct Level0<T>(PhantomData<T>);

pub struct Level1<T>(Level0<Left<T>>, Level0<Right<T>>);

pub struct Level2<T>(Level1<Left<T>>, Level1<Right<T>>);

pub struct Level3<T>(Level2<Left<T>>, Level2<Right<T>>);

pub struct Level4<T>(Level3<Left<T>>, Level3<Right<T>>);

pub struct Level5<T>(Level4<Left<T>>, Level4<Right<T>>);

pub struct Level6<T>(Level5<Left<T>>, Level5<Right<T>>);

pub struct Level7<T>(Level6<Left<T>>, Level6<Right<T>>);

pub struct Level8<T>(Level7<Left<T>>, Level7<Right<T>>);

pub struct Level9<T>(Level8<Left<T>>, Level8<Right<T>>);

pub struct Level10<T>(Level9<Left<T>>, Level9<Right<T>>);

pub struct Level11<T>(Level10<Left<T>>, Level10<Right<T>>);

pub struct Level12<T>(Level11<Left<T>>, Level11<Right<T>>);

pub struct Level13<T>(Level12<Left<T>>, Level12<Right<T>>);

pub struct Level14<T>(Level13<Left<T>>, Level13<Right<T>>);

pub struct Level15<T>(Level14<Left<T>>, Level14<Right<T>>);

pub struct Level16<T>(Level15<Left<T>>, Level15<Right<T>>);

pub struct Level17<T>(Level16<Left<T>>, Level16<Right<T>>);

pub struct Level18<T>(Level17<Left<T>>, Level17<Right<T>>);
