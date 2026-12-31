//! Which attempts at a proof spent all of their work before, so that nobody waits for that twice.
//!
//! Work is counted and not timed, so such an attempt ends the same way every time. A wrong entry
//! could only lose a proof, never make one.

use super::answers::{self, Shelf, Use, OF_Z3};

/// Names an attempt by everything that its outcome depends on.
pub struct Tiring(String);

const SPENT: &str = "spent";

impl Tiring {
    /// Nothing if no outcome may be taken from here. `about` says what is asked, of whom, and with
    /// how much work.
    pub fn of(about: impl FnOnce() -> String) -> Option<Self> {
        #[cfg(test)]
        if crate::formal::control::is_blind() {
            return None;
        }
        // Someone who wants the hard queries wants them asked.
        if answers::wanted() == Use::Off || super::dumps().is_some() {
            return None;
        }
        let danger = crate::daemon::current_exe_stamp();
        let z3 = answers::name(&crate::formal::z3::program()?, &[])?;
        (danger != "-").then(|| Tiring(answers::key(&z3, &format!("{danger}\n{}\n{}", super::claim_work(), about()))))
    }

    fn kept(&self) -> bool {
        answers::find(&self.0, &OF_Z3).is_some_and(|lines| lines == [SPENT])
    }

    pub fn is_known(&self) -> bool {
        answers::wanted() == Use::On && self.kept()
    }

    /// Whether this run uses again what an attempt came to. Otherwise nothing is gained by making one ahead of its turn.
    pub fn is_kept_for_later() -> bool {
        answers::wanted() == Use::On && super::dumps().is_none()
    }

    /// The name of the attempt, if this run may use again what it came to.
    pub fn name(&self) -> Option<&str> {
        (answers::wanted() == Use::On).then_some(&self.0)
    }

    /// Takes note of how the attempt ended, which `about` describes.
    pub fn learn(&self, spent: bool, about: impl FnOnce() -> String) {
        if answers::wanted() == Use::Verify {
            assert!(spent || !self.kept(), "an attempt ended that spent all of its work before: {}", about());
        } else if spent {
            answers::keep(&self.0, Shelf::Slow, &[SPENT.to_owned()]);
        }
    }
}
