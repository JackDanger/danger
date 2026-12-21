// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Nothing names this `Shape`, which never ends, but an impl stores its witness.

trait Step {
    type Next: Tree;
}

trait Tree {
    type Shape;
}

struct Node<S>(S);
struct Grow<T>(T);

impl<S: Step> Tree for Node<S> {
    type Shape = Option<<S::Next as Tree>::Shape>;
}

impl<T> Step for Grow<T> {
    type Next = Node<Grow<Option<T>>>;
}
