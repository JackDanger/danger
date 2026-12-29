//! Keeps what z3 says to a question that has a process of its own.

use danger_rt::engines::smt_induction::{keep_answers, Kept};

use super::answers::{self, Shelf, Use};

/// From now on this process keeps such answers, and asks nothing whose answer it has.
pub fn remember() {
    if answers::wanted() != Use::Off {
        keep_answers(Kept { find, keep });
    }
}

fn key(question: &str) -> Option<String> {
    let z3 = answers::name(&crate::formal::z3::program()?, &["once".to_owned()])?;
    Some(answers::key(&z3, question))
}

fn known(question: &str) -> Option<String> {
    Some(answers::find(&key(question)?, &[Shelf::Usual])?.join("\n"))
}

fn find(question: &str) -> Option<String> {
    if answers::wanted() == Use::On { known(question) } else { None }
}

fn keep(question: &str, reply: &str) {
    if answers::wanted() == Use::Verify {
        assert!(known(question).is_none_or(|before| before == reply), "z3 answered {reply:?} to a question that it answered otherwise before");
    }
    if let Some(key) = key(question) {
        let lines: Vec<String> = reply.split('\n').map(str::to_owned).collect();
        answers::keep(&key, Shelf::Usual, &lines);
    }
}
