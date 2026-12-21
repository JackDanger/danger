// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles programs written for one feature each by the flat backend, into the folder that the
//! argument names. `runs` says what each has to print.

mod casts;
mod choices;
mod loops;
mod specialized;
mod stops;
mod writer;

use base::ItemId;
use layout::Layouts;
use mir::{Format, Function, IntTy};
use object::Code;
use std::collections::HashMap;
use tables::Slots;
use test_programs::{Backend, executable, is_tested, save};
use x64_backend::{Compiled, Signatures};

const CASTS: [(&str, IntTy, Format); 4] = [
    ("u128-f32", IntTy::U128, Format::Binary32),
    ("u128-f64", IntTy::U128, Format::Binary64),
    ("i128-f32", IntTy::I128, Format::Binary32),
    ("i128-f64", IntTy::I128, Format::Binary64),
];

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    /// What has been compiled from the specializer's code.
    done: HashMap<ItemId, Code>,
    declined: u64,
    uses_frame: bool,
}

impl Backend for Flat {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        if let Some(code) = self.done.remove(&id) {
            return Some(Compiled {
                code,
                slots: Slots::new(),
            });
        }
        if !is_tested(id) || function.generics.parameter_count > 0 {
            return None;
        }
        let compiled = self.backend.compile(id, function, layouts, signatures);
        if let Some(found) = &compiled
            && id.to_bits() == stops::SUBJECT
        {
            self.uses_frame = stops::uses_frame(found.code.bytes());
        }
        self.declined += compiled.is_none() as u64;
        compiled
    }
}

fn main() {
    let mut flat = Flat {
        backend: flat::Backend::new(),
        done: HashMap::new(),
        declined: 0,
        uses_frame: true,
    };
    save("choices", executable(&choices::program(), true, &mut flat));
    println!("choices declined: {}", flat.declined);
    save("stops", executable(&stops::program(), true, &mut flat));
    println!("stops keeps floats in the frame: {}", flat.uses_frame);

    flat.declined = 0;
    for (name, integer, format) in CASTS {
        let (program, checked) = casts::program(integer, format);
        println!("{} checks {} results", name, checked);
        save(
            &format!("mir-{}", name),
            executable(&program, true, &mut flat),
        );
        let headers = specialized::program(&program, &mut flat.done);
        println!("{} has {} functions from code", name, flat.done.len());
        save(
            &format!("code-{}", name),
            executable(&headers, true, &mut flat),
        );
    }
    println!("casts declined: {}", flat.declined);

    let headers = specialized::program(&loops::program(), &mut flat.done);
    let code = |id| flat.done[&ItemId::from_bits(id)].bytes();
    println!("loads in repeated: {}", loops::loads(code(loops::REPEATED)));
    println!("products in sixteen: {}", loops::products(code(loops::SIXTEEN)));
    println!("products in stored: {}", loops::products(code(loops::STORED)));
    save("loops", executable(&headers, true, &mut flat));
}
