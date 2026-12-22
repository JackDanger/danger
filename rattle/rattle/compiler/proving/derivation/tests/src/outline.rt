// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Derives a function `test` with a given body, and describes its steps.

use base::Name;
use body::Function;
use derivation::Rule;
use pipeline::Crate;

const CORE: &str = "
    #[lang = \"prelude\"]
    pub mod prelude {
        pub use crate::{Copy, Drop};
        pub use crate::Option::{self, None, Some};
    }

    #[lang = \"copy\"] pub trait Copy {}
    #[lang = \"unpin\"] pub trait Unpin {}
    #[lang = \"drop\"] pub trait Drop { fn drop(&mut self); }
    #[lang = \"option\"] pub enum Option<T> { None, Some(T) }

    impl<T: Copy> Copy for Option<T> {}
";

const ITEMS: &str = "
    struct Pair { left: u8, right: u8 }
    struct Sorted { low: u8, high: u8, ghost in_order: { low ≤ high } }
    struct Token(u8);

    impl Drop for Token { fn drop(&mut self) {} }

    fn get(n: u8) -> u8 { n }
    fn bump(n: &mut u8) {}
    fn find(n: u8) -> Option<u8> { None }
    fn poll<T>(future: &pin mut T) {}
    fn look(sorted: &Sorted) {}

    fn test<'a, T: Copy>(
        flag: bool, n: u8, i: usize, items: [u8; 4], raw: *mut u8,
        pair: &'a mut Pair, sorted: &mut Sorted, opaque: T,
        pairs: &mut [Pair; 2], ranges: &mut [Sorted; 2],
    ) -> Option<&'a u8>
";

/// The names of all steps, but for the ends of the parameters.
#[unconfined]
pub(crate) fn names(body: &str) -> String {
    describe(body, false)
}

/// The same, with the ghost steps and proofs by hand in brackets.
#[unconfined]
pub(crate) fn outline(body: &str) -> String {
    describe(body, true)
}

#[unconfined]
fn describe(body: &str, with_ghost_steps: bool) -> String {
    let mut dependencies = Vec::new();
    let core = Crate::from_text("core", CORE, &dependencies);
    dependencies.push(core.interface());

    let checked = Crate::from_text("test", &format!("{ITEMS} {{ {body} None }}"), &dependencies);
    assert!(checked.rejected().is_empty(), "the source has an error");

    let function = checked.bodies().last().expect("the crate has a function");
    let mut by_hand = Vec::new();
    by_hand.push(Name::new("unusual"));

    let derivation = match checked.derive(function, &by_hand) {
        Ok(derivation) => derivation,
        Err(cause) => {
            return format!(
                "[{:?}] {}",
                cause.reason(),
                cause.obstacle().unwrap_or("all by hand")
            );
        }
    };
    let parameter_count = checked.typed_body(function).function().parameter_count();

    let mut text = String::new();
    for step in derivation.steps() {
        if matches!(step.rule(), Rule::Discard(variable) if variable.index() < parameter_count) {
            continue;
        }
        if with_ghost_steps {
            text.push_str(&ghost_step(checked.typed_body(function).function(), step.rule()));
        }
        if let Some(name) = step.name() {
            text.push_str(&format!("{name} "));
        }
    }
    String::from(text.trim_end())
}

#[unconfined]
fn ghost_step(function: &Function, rule: &Rule) -> String {
    match rule {
        Rule::BeginLifetime(local) => format!("[begin {}] ", local.index()),
        Rule::EndLifetime(local) => format!("[end {}] ", local.index()),
        Rule::GiveToCaller(local) => format!("[give {}] ", local.index()),
        Rule::Pin(_) => String::from("[pin] "),
        Rule::ByHand(cause, _) => format!("[{:?}] ", cause.reason()),
        Rule::Borrow {
            is_like_move: true,
            ..
        } => String::from("[like a move] "),
        Rule::Loop(head, begun) => {
            let ranged = body::Ranged::new(function).expect("it is in range");
            assert!(ranged.has_names());

            let mut text = String::new();
            for part in head.changed() {
                assert!(part.variable.index() < ranged.variable_count());
                let name = ranged.name(ranged.declared_at(part.variable));
                text.push_str(&format!("[changes {name}] "));
            }
            for local in begun {
                text.push_str(&format!("[begins {}] ", local.index()));
            }
            text
        }
        _ => String::new(),
    }
}
