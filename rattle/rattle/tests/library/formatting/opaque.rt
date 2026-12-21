// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::any::Any;
use std::rc::Rc;
use std::sync::Arc;

fn main() {
    let boxed: Box<dyn Any + Send> = Box::new(3u8);
    let counted: Rc<dyn Any> = Rc::new(4u8);
    let shared: Arc<dyn Any + Send + Sync> = Arc::new(5u8);
    println!("{boxed:?}");
    println!("{}", boxed.downcast::<u8>().unwrap());
    println!("{} {}", counted.downcast::<u8>().unwrap(), shared.downcast::<u8>().unwrap());
    println!("{}", std::panic::catch_unwind(|| 6).unwrap());
}
