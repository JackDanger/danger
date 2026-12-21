// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that depend on where the walk is.

ghost { from Rattle.typeck.specs.Ids use Grows, HasFrame, HasHidden, HasLabel, HasTarget, HasTy };
ghost { from RattleLemmas.Options use IfSome };

use super::Context;
use crate::Label;
use crate::tree::count;
use base::Span;
use types::Ty;

/// The function, closure or `async` block that is being checked.
#[derive(Clone, Copy)]
pub(crate) struct Frame {
    pub(crate) result: Ty,
    pub(crate) is_async: bool,
    pub(crate) may_return: bool,
    /// A closure's result as it was written, if that names a lifetime.
    pub(crate) written_result: Option<Ty>,
    /// The block that a `return` leaves, in a `main` whose result isn't its exit status.
    pub(crate) returns_to: Option<Label>,
    pub(crate) hidden: Option<Hidden>,
    /// The loop or labeled block that the walk is in, if a jump can reach one.
    pub(crate) innermost: Option<Label>,
    /// Variables below this one are outside it.
    pub(crate) first_variable: usize,
}

impl Frame {
    pub(crate) fn new(output: Ty, is_async: bool, first_variable: usize) -> Self
        ensures {
            (result.result ≡ output)
            × (result.written_result ≡ None)
            × (result.hidden ≡ None)
            × (result.innermost ≡ None)
        }
    {
        Frame {
            result: output,
            is_async,
            may_return: true,
            written_result: None,
            returns_to: None,
            hidden: None,
            innermost: None,
            first_variable,
        }
    }
}

/// The types that the function's result hides.
#[derive(Clone, Copy)]
pub(crate) struct Hidden {
    /// A tuple of the real types, in the order of `Items::returned_types`.
    pub(crate) real: Ty,
    /// A tuple of their witnesses, in the order of `Items::returned_impls`.
    pub(crate) witnesses: Ty,
}

/// A loop or a labeled block.
#[derive(Clone, Copy)]
pub(crate) struct Target {
    /// The next one out in the same frame.
    pub(crate) outer: Option<Label>,
    pub(crate) is_loop: bool,
    /// A block does, and so does a `while` in its own condition.
    pub(crate) needs_label: bool,
    /// `None` for a `while`, whose `break` has no value.
    pub(crate) ty: Option<Ty>,
    pub(crate) is_reached: bool,
}

#[derive(Drop)]
pub(super) struct Walk {
    pub(super) frame: Frame,
    /// A closure that is about to be checked, and the `dyn` that it will become.
    pub(super) becomes_dyn: Option<(Span, Ty)>,
}

impl Context<'_> {
    #[inline]
    pub(crate) fn frame(&self) -> Frame
        ensures { HasFrame self.now result }
    {
        self.walk.frame
    }

    #[inline]
    pub(crate) fn set_frame(&mut self, frame: Frame)
        requires { HasFrame self.old frame }
        ensures { self.new ≡ self.old }
    {
        self.walk.frame = frame;
    }

    pub(crate) fn target(&self, label: Label) -> Target
        requires { HasLabel self.now label }
        ensures { HasTarget self.now result }
    {
        self.tree.targets[label.id() as usize]
    }

    pub(crate) fn add_target(&mut self, name: Span, target: Target) -> Label
        requires { HasTarget self.old target }
        ensures { Grows self.old self.new × HasLabel self.new result }
    {
        let id = count(&self.tree.targets);
        self.tree.targets.push(target);
        Label::new(id, name)
    }

    pub(crate) fn set_target(&mut self, label: Label, target: Target)
        requires { HasLabel self.old label × HasTarget self.old target }
        ensures { self.new ≡ self.old }
    {
        self.tree.targets[label.id() as usize] = target;
    }

    pub(crate) fn set_own_result(&mut self, span: Span, hidden: Hidden)
        requires { HasHidden self.old hidden }
        ensures { self.new ≡ self.old }
    {
        self.tree.hidden = Some((span, hidden.real));
    }

    pub(crate) fn becomes_dyn(&self) -> Option<(Span, Ty)>
        ensures { IfSome result (λ it. HasTy self.now it.1) }
    {
        self.walk.becomes_dyn
    }

    pub(crate) fn set_becomes_dyn(&mut self, foreseen: Option<(Span, Ty)>)
        requires { IfSome foreseen (λ it. HasTy self.old it.1) }
        ensures { self.new ≡ self.old }
    {
        self.walk.becomes_dyn = foreseen;
    }
}
