// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Starred clauses, and blocks that `proofs/Invariants.antt` asks to prove by hand.

// Limit: A call of a function whose starred clauses read a raw pointer, such as `ptr::write`.
// Error: has goals
pub mod raw_argument {
    pub unsafe fn case<T>(target: *mut T, value: T)
        requires* { specs.room_at T-name target }
    {
        unsafe { core::ptr::write(target, value) }
    }
}

// Limit: A statement by hand that uses a variable which is moved on only some paths.
// Error: uses a variable with a drop flag
pub mod flagged {
    pub fn case<T: Drop>(item: T, is_early: bool) {
        if is_early {
            'block: {
                drop(item);
            }
        }
    }
}

// Limit: A statement by hand that calls a function with clauses about IO.
// Error: a statement that does IO
pub mod with_io {
    pub fn case()
        ensures io { io.new ≡ io.old }
    {
        'block: {
            case();
        }
    }
}

// Limit: A statement by hand that never ends.
// Error: a statement that never ends
pub mod endless {
    pub fn case() {
        'block: {
            loop {}
        }
    }
}

// Limit: A statement by hand that uses a pinned variable or a `pin self`.
// Error: a variable that it uses is lent, pinned
pub mod pinned {
    pub fn case<T: Drop>(item: T) {
        let pin mut kept = item;
        let _first = &pin mut kept;
        'block: {
            let _second = &pin mut kept;
        }
    }
}

// Limit: A statement by hand that uses a pinned variable or a `pin self`.
// Error: uses a pinned variable, or a receiver in place
pub mod receiver {
    #[derive(Drop)]
    pub struct Task;

    impl Task {
        pub fn case(pin self) {
            'block: {
                let _it = &self;
            }
        }
    }
}

// Limit: A call of a `pin self` method that has a `requires*`.
// Error: an owning reference, with starred clauses
pub mod starred_receiver {
    #[derive(Drop)]
    pub struct Task;

    impl Task {
        pub fn case(pin self)
            requires* { specs.ftrue }
        {
            let pin mut next = Task;
            next.case();
        }
    }
}

// Limit: A `pin self` method with clauses about IO.
// Error: a `pin self` method with clauses about IO
pub mod io_receiver {
    #[derive(Drop)]
    pub struct Task;

    impl Task {
        pub fn finish(pin self)
            always io { ⊤ }
        {}
    }

    pub fn case()
        always io { ⊤ }
    {
        let pin mut task = Task;
        task.finish();
    }
}

// Limit: Calling a `pin self` method by a triple that changes the thread's account.
// Error: a `pin self` method that changes the account
pub mod account_receiver {
    #[derive(Drop)]
    pub struct Task;

    impl Task {
        pub fn finish(pin self)
            spec { λ run. total_triple (λ _ _ _. any_effects) (λ _ _ _. ⊤) run λ old _ _ _ new. old ≡ new }
        {}
    }

    pub fn case()
        spec { λ run. total_triple (λ _ _. any_effects) (λ _ _. ⊤) run λ old _ _ new. old ≡ new }
    {
        let pin mut task = Task;
        task.finish();
    }
}
