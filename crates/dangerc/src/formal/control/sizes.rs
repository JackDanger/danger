//! From a proof at one size to every size.
//!
//! With a param held at a number, the search sees `% 2` where the program says `% CAP`, and one
//! less than the size where the program means what is below it. So each fact is offered again with
//! its numbers read as the param. Only an attempt that leaves the param free says which hold.

use super::facts::{Arith, Atom, Fact, Order, Word};

/// `facts`, and what they may say of every value of the params that were held at these.
pub fn every(facts: &[Fact], held: &[(String, u64)]) -> Vec<Fact> {
    let mut out = facts.to_vec();
    for (name, value) in held {
        let more: Vec<Fact> = out
            .iter()
            .flat_map(|fact| {
                [false, true].map(|sums| {
                    Fact::new(
                        fact.who.clone(),
                        fact.cells.clone(),
                        fact.any
                            .iter()
                            .map(|a| atom(a, name, *value, sums))
                            .collect(),
                    )
                })
            })
            .collect();
        for fact in more {
            if !out.contains(&fact) {
                out.push(fact);
            }
        }
    }
    out
}

fn atom(atom: &Atom, name: &str, value: u64, sums: bool) -> Atom {
    let Atom::Compare(order, a, b) = atom else {
        return atom.clone();
    };
    let (a, b) = (word(a, name, value, sums), word(b, name, value, sums));
    if sums {
        let (left, right) = (next(&a, name, value), next(&b, name, value));
        match (order, left, right) {
            (Order::Ge, Some(a), _) => return Atom::Compare(Order::Gt, a, b),
            (Order::Lt, Some(a), _) => return Atom::Compare(Order::Le, a, b),
            (Order::Le, _, Some(b)) => return Atom::Compare(Order::Lt, a, b),
            (Order::Gt, _, Some(b)) => return Atom::Compare(Order::Ge, a, b),
            _ => {}
        }
    }
    Atom::Compare(*order, a, b)
}

/// The word with each divisor that is `value` as the param, and with `sums` each such number.
fn word(w: &Word, name: &str, value: u64, sums: bool) -> Word {
    let param = |w: &Word, always: bool| {
        if (always || sums) && *w == Word::Number(value) {
            Word::Param(name.to_owned())
        } else {
            word(w, name, value, sums)
        }
    };
    match w {
        Word::Op(op, a, b) => Word::Op(
            *op,
            Box::new(word(a, name, value, sums)),
            Box::new(param(b, *op == Arith::Rem)),
        ),
        Word::At(path, index) => Word::At(path.clone(), Box::new(word(index, name, value, sums))),
        Word::Number(n) if sums && *n == value => Word::Param(name.to_owned()),
        _ => w.clone(),
    }
}

/// One more than the word, if that is the param or a sum that ends in it.
fn next(w: &Word, name: &str, value: u64) -> Option<Word> {
    let below = Word::Number(value.checked_sub(1)?);
    let param = Word::Param(name.to_owned());
    match w {
        Word::Op(Arith::Plus, a, b) if **b == below => {
            Some(Word::Op(Arith::Plus, a.clone(), Box::new(param)))
        }
        _ if *w == below => Some(param),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::super::{alone, prove, Job, BUDGET, REDUCING};
    use super::*;

    #[test]
    fn numbers_of_a_size_are_read_as_the_param() {
        let global = |n: &str| Word::Global(n.to_owned());
        let sum = |a, b| Word::Op(Arith::Plus, Box::new(a), Box::new(b));
        let rest = |a, b| Word::Op(Arith::Rem, Box::new(a), Box::new(b));
        let cap = || Word::Param("CAP".to_owned());
        let fact = |any| Fact::new(Vec::new(), Vec::new(), any);
        let given = fact(vec![
            Atom::Compare(Order::Ne, global("k"), rest(global("x"), Word::Number(2))),
            Atom::Compare(Order::Ge, sum(global("y"), Word::Number(1)), global("x")),
        ]);
        let wide = fact(vec![
            Atom::Compare(Order::Ne, global("k"), rest(global("x"), cap())),
            Atom::Compare(Order::Gt, sum(global("y"), cap()), global("x")),
        ]);
        let all = every(std::slice::from_ref(&given), &[("CAP".to_owned(), 2)]);
        assert!(
            all.len() == 3 && all[0] == given && all.contains(&wide),
            "{all:?}"
        );
        assert_eq!(
            every(std::slice::from_ref(&given), &[("CAP".to_owned(), 7)]),
            [given]
        );
    }

    /// The claim is true of the model's size alone, so the proof has to keep to it.
    #[test]
    fn a_claim_about_one_size_is_not_carried_to_others() {
        if !super::super::super::live_z3() {
            return;
        }
        let _alone = alone();
        let source = "param CAP: usize = 2;\nshared slot: [u64; CAP] = |_| 0;\nshared x: u64 = 0;\n\
            proc p[i in 0..2] {\n    loop {\n        let v = load x;\n        store slot[(v % CAP as u64) as usize] = v % CAP as u64;\n        store x = (v + 1) % CAP as u64;\n    }\n}\ninvariant low: x < 2;\n";
        let program = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
        super::super::BLIND.store(true, std::sync::atomic::Ordering::Relaxed);
        let report = prove(&Job {
            reduce: Some(REDUCING),
            ..Job::new("test", &program, &[], BUDGET)
        });
        super::super::BLIND.store(false, std::sync::atomic::Ordering::Relaxed);
        let report = report.unwrap();
        assert!(
            report.proved && report.held == ["CAP"],
            "{}, {:?}",
            report.proved,
            report.held
        );
    }
}
