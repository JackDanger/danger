// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each impl's type is finite. Only this call's is too large, and nothing names it.

trait Tree {
    type Shape: Tree;
}

struct Twice<T>(T);
struct Once<T>(T);

impl Tree for u8 {
    type Shape = Once<u8>;
}

impl<T: Tree> Tree for Once<T> {
    type Shape = Twice<T::Shape>;
}

impl<T: Tree> Tree for Twice<T> {
    type Shape = <<T::Shape as Tree>::Shape as Tree>::Shape;
}

fn needs<'a, T: Tree>(byte: &'a u8) -> &'a u8 {
    byte
}

fn calls(byte: &u8) -> &u8 {
    needs::<Twice<Twice<Twice<u8>>>>(byte)
}
