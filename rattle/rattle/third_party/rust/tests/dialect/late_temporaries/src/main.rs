// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//! Code for the editions before 2024, in which some temporaries end later.

use std::cell::RefCell;
use std::sync::Mutex;

struct Loud(&'static str);

impl Loud {
    fn get(&self) -> u8 {
        1
    }

    fn some(&self) -> Option<u8> {
        Some(1)
    }

    fn none(&self) -> Option<u8> {
        None
    }
}

impl Drop for Loud {
    fn drop(&mut self) {
        print!("{} ", self.0);
    }
}

fn tail(_parameter: Loud) -> u8 {
    let _variable = Loud("variable");
    Loud("temporary").get()
}

fn nested_tails() -> u8 {
    let _outer = Loud("outer");
    {
        let _inner = Loud("inner");
        {
            Loud("temporary").get()
        }
    }
}

fn in_a_let() -> u8 {
    let value = {
        let _variable = Loud("variable");
        Loud("temporary").get()
    };
    print!("after ");
    value
}

fn in_an_argument() -> u8 {
    let add = |a: u8, b: u8| {
        print!("call ");
        a + b
    };
    let sum = add({ Loud("first").get() }, { Loud("second").get() });
    sum
}

fn in_a_statement() {
    {
        let _variable = Loud("variable");
        Loud("temporary").get()
    };
    print!("after ");
}

fn in_branches(take: bool) -> u8 {
    let _variable = Loud("variable");
    if take {
        let _inner = Loud("inner");
        Loud("taken").get()
    } else {
        Loud("left").get()
    }
}

fn in_arms(number: u8) -> u8 {
    let _variable = Loud("variable");
    match Loud("subject").get() + number {
        1 => {
            let _inner = Loud("inner");
            Loud("one").get()
        }
        other => Loud("other").get() + other,
    }
}

fn in_loops() {
    for _ in 0..2 {
        let _variable = Loud("variable");
        drop(Loud("temporary").get())
    }
    let mut turns = 0;
    while let Some(step) = Loud("test").some() {
        turns += step;
        if turns == 2 {
            break;
        }
        print!("turn ");
    }
    while let Some(_) = Loud("last").none() {}
    print!("after ");
}

fn through_else() {
    if let Some(_) = Loud("subject").none() {
        print!("then ");
    } else {
        print!("else ");
    }
    print!("after ");
}

fn through_else_if() {
    if let Some(_) = Loud("first").none() {
    } else if let Some(_) = Loud("second").none() {
    } else {
        print!("else ");
    }
    print!("after ");
}

fn through_a_statement() -> u8 {
    let value = if let Some(it) = Loud("subject").some() { it } else { 0 } + Loud("right").get();
    print!("after ");
    value
}

fn last_if_let() -> u8 {
    let _variable = Loud("variable");
    if let Some(it) = Loud("subject").none() { it } else { 2 }
}

fn early_exits(leave: bool) -> Option<u8> {
    let _variable = Loud("variable");
    if let Some(it) = Loud("subject").some() {
        if leave {
            return None;
        }
        Some(it + Loud("inner").none()?)
    } else {
        None
    }
}

fn labeled() -> u8 {
    let value = 'found: {
        let _variable = Loud("variable");
        if Loud("test").get() == 1 {
            break 'found Loud("early").get();
        }
        Loud("late").get()
    };
    value
}

fn boxes() -> u8 {
    let _variable = Loud("variable");
    if let Some(_) = *Box::new(Some(Loud("boxed"))) {
        print!("then ");
    }
    let mut pair = Box::new((Loud("left"), 1));
    pair.1 += Box::new(Loud("temporary")).get();
    pair.1 + Box::new(Loud("last")).get()
}

fn closures() -> u8 {
    let call = |_parameter: Loud| {
        let _variable = Loud("variable");
        Loud("temporary").get()
    };
    call(Loud("argument"))
}

fn guards() {
    let lock = Mutex::new(None::<u8>);
    if let Some(_) = *lock.lock().unwrap() {
    } else {
        print!("{} ", lock.try_lock().is_err());
    }
    let cell = RefCell::new(vec![1]);
    let is_lent = { cell.borrow().len() } == 1 && cell.try_borrow_mut().is_err();
    let still = ({ cell.borrow().len() }, cell.try_borrow_mut().is_err());
    print!("{is_lent} {still:?} ");
}

fn macros() -> String {
    let name = Loud("name");
    assert_eq!(Loud("left").get(), name.get());
    let list = vec![Loud("item").get(); 2];
    format!("{} {:?}", Loud("argument").get(), list)
}

fn last_assertion() {
    let cell = RefCell::new(1);
    assert_ne!(*cell.borrow(), 2, "{}", Loud("unused").get())
}

struct Lent<'a, T>(&'a T);

impl<T> Lent<'_, T> {
    fn look(&self) {}
}

impl<T> Drop for Lent<'_, T> {
    fn drop(&mut self) {
        print!("lent ");
    }
}

struct LendsItself(Loud);

impl Drop for LendsItself {
    fn drop(&mut self) {
        Lent(&self).look()
    }
}

/// A loop's variable and `self` aren't the block's own, so they outlast its temporaries.
fn bound_outside() {
    for index in 0..2u8 {
        Lent(&index).look()
    }
    let _dropped = LendsItself(Loud("field"));
}

macro_rules! show {
    ($($call:expr),*) => {$(
        println!("= {:?}", $call);
    )*};
}

fn main() {
    show!(tail(Loud("parameter")), nested_tails(), in_a_let(), in_an_argument(), in_a_statement());
    show!(in_branches(true), in_branches(false), in_arms(0), in_arms(1), in_loops());
    show!(through_else(), through_else_if(), through_a_statement(), last_if_let());
    show!(early_exits(true), early_exits(false), labeled(), boxes(), closures(), guards(), macros());
    show!(last_assertion(), bound_outside());
}
