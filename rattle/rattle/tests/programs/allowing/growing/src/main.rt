// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It adds to vectors and text, and never aborts for lack of memory.

#![total]

use std::alloc::AllocError;

fn numbers() -> Result<Vec<u8>, AllocError>
    spec { λ run. limited_to (λ _. all_but runs_out_of_heap) this-clauses run }
{
    let mut numbers = Vec::new();
    numbers.try_extend_from_copies(&[1, 2])?;
    numbers.try_extend_from_copies(&[])?;
    numbers.try_extend_from_slice(&[4])?;
    let Ok(()) = numbers.try_insert(2, 3) else {
        return Err(AllocError);
    };
    numbers.try_resize(6, 5)?;
    numbers.try_resize(5, 0)?;
    Ok(numbers)
}

fn text() -> Result<String, AllocError>
    spec { λ run. limited_to (λ _. all_but runs_out_of_heap) this-clauses run }
{
    let mut text = String::new();
    text.try_push_str("ab")?;
    text.try_push('é')?;
    Ok(text)
}

fn is_refused(numbers: &mut Vec<u8>) -> bool
    ensures { result ≡ true → numbers.new ≡ numbers.old }
    spec { λ run. limited_to (λ _ _. all_but runs_out_of_heap) this-clauses run }
{
    match numbers.try_resize(usize::MAX / 2, 0) {
        Ok(()) => false,
        Err(_) => true,
    }
}

fn main() -> u8
    spec { λ run. limited_to (λ _. all_but runs_out_of_heap) this-clauses run }
{
    let (Ok(mut numbers), Ok(text)) = (numbers(), text()) else {
        return 1;
    };
    let holds = is_refused(&mut numbers) && numbers.as_slice() == &[1, 2, 3, 4, 5] && text.as_str() == "abé";
    if holds { 0 } else { 2 }
}
