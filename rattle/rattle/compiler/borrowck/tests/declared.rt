// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

trait At<'a> {}
trait Both<'a, 'b> {}

trait Same { fn m<T: for<'a> At<'a>, F: Fn(&T) -> &T>(); type Of<T: for<'a> At<'a>>; }
impl Same for u8 { fn m<T: for<'z> At<'z>, F: Fn(&T) -> &T>() {} type Of<T: for<'z> At<'z>> = T; }
trait Reordered { fn m<T: for<'a, 'b> Both<'a, 'b>>(); }
impl Reordered for u8 { fn m<T: for<'b, 'a> Both<'a, 'b>>() {} }

trait Lends<'a> { type Item; }
trait Projected { fn m<T: for<'a> Lends<'a>>() where for<'a> <T as Lends<'a>>::Item: At<'a>; }
impl Projected for u8 { fn m<T: for<'z> Lends<'z>>() where for<'z> <T as Lends<'z>>::Item: At<'z> {} }

trait BadStatic { fn m<T: At<'static>>(); } impl BadStatic for u8 { fn m<T: for<'a> At<'a>>() {} }
trait BadNamed<'x> { fn m<F: Fn(&'x u8)>(); } impl<'x> BadNamed<'x> for u8 { fn m<F: Fn(&u8)>() {} }
trait BadSplit { fn m<T: for<'a> Both<'a, 'a>>(); } impl BadSplit for u8 { fn m<T: for<'a, 'b> Both<'a, 'b>>() {} }
trait BadUnused { fn m<T: for<'z> At<'static>>(); } impl BadUnused for u8 { fn m<T: for<'a> At<'a>>() {} }
trait BadSecond { fn m<T: for<'a> At<'a>, U: At<'static>>(); } impl<V> BadSecond for (V,) { fn m<T: for<'a> At<'a>, U: for<'a> At<'a>>() {} }
trait BadItem { fn m<T: for<'a> Lends<'a>>() where <T as Lends<'static>>::Item: At<'static>; } impl BadItem for u8 { fn m<T: for<'a> Lends<'a>>() where for<'a> <T as Lends<'a>>::Item: At<'static> {} }
