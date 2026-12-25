//! What a run established about each claim of a model. A run succeeds only when every claim is
//! settled, so a claim nobody checked can never look like a pass.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Invariant,
    Transition,
    LeadsTo,
    Refinement,
    /// Every `assert!` and explicit panic.
    Panic,
    Overflow,
    Deadlock,
    /// Leaked resources and abandoned barriers.
    Leak,
}

impl Kind {
    pub fn slug(self) -> &'static str {
        match self {
            Self::Invariant => "invariant",
            Self::Transition => "transition",
            Self::LeadsTo => "leads_to",
            Self::Refinement => "refinement",
            Self::Panic => "panic",
            Self::Overflow => "overflow",
            Self::Deadlock => "deadlock",
            Self::Leak => "leak",
        }
    }
}

/// The runs a settled claim speaks of, narrowest first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Scope {
    /// The states that the model's `constraint`s allow, at its values.
    Constrained,
    /// Every run at the model's values.
    Model,
    /// Every run for every value of the params.
    Every,
}

impl Scope {
    pub fn slug(self) -> &'static str {
        match self {
            Self::Constrained => "constrained",
            Self::Model => "model",
            Self::Every => "every",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    /// Proved by induction, provided the claims named in `given` hold.
    Proved { scope: Scope, given: BTreeSet<String> },
    /// Every state was explored.
    Checked { scope: Scope },
    /// A real run breaks it.
    Broken { trace: Option<String> },
    /// A proof was tried and failed, and no run is known to break it. `stuck` is the step it could
    /// not get past, which the program may never take.
    Unproved { stuck: Option<String> },
    /// Nothing decided it.
    Unchecked,
}

impl Status {
    pub fn slug(&self) -> &'static str {
        match self {
            Self::Proved { .. } => "proved",
            Self::Checked { .. } => "checked",
            Self::Broken { .. } => "broken",
            Self::Unproved { .. } => "unproved",
            Self::Unchecked => "unchecked",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub kind: Kind,
    /// Unique within a model: the declared name, or the kind's slug for a built-in claim.
    pub id: String,
    pub line: Option<u32>,
    pub status: Status,
    /// Why it has this status, in one sentence.
    pub reason: String,
    /// The one thing to do next. Empty once settled.
    pub next: String,
    /// The source's reason for living without an answer.
    pub accepted: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Outcome {
    Settled,
    /// Undecided, and the source accepts that.
    Accepted,
    Undecided,
    Broken,
}

impl Outcome {
    pub fn slug(self) -> &'static str {
        match self {
            Self::Settled => "settled",
            Self::Accepted => "accepted",
            Self::Undecided => "undecided",
            Self::Broken => "broken",
        }
    }

    pub fn exit_code(self) -> u8 {
        match self {
            Self::Settled | Self::Accepted => 0,
            Self::Broken => 1,
            Self::Undecided => 2,
        }
    }
}

fn rank(status: &Status) -> u8 {
    match status {
        Status::Unchecked => 0,
        Status::Unproved { .. } => 1,
        Status::Checked { .. } => 2,
        Status::Proved { .. } => 3,
        Status::Broken { .. } => 4,
    }
}

/// The claims of one model, each with the answers its engines gave.
#[derive(Clone, Debug, Default)]
pub struct Claims {
    answers: BTreeMap<String, Vec<Claim>>,
}

impl Claims {
    /// Adds what one engine says of a claim. Engines add up: none can retract another's answer.
    pub fn add(&mut self, claim: Claim) {
        self.answers.entry(claim.id.clone()).or_default().push(claim);
    }

    /// The runs for which some answer settles `id`. A proof is worth no more than what it rests on,
    /// and one that rests on itself is worth nothing.
    fn scope(&self, id: &str, above: &mut Vec<String>) -> Option<Scope> {
        if above.iter().any(|a| a == id) {
            return None;
        }
        let answers = self.answers.get(id)?;
        if answers.iter().any(|c| matches!(c.status, Status::Broken { .. })) {
            return None;
        }
        above.push(id.to_owned());
        let best = answers
            .iter()
            .filter_map(|c| match &c.status {
                Status::Checked { scope } => Some(*scope),
                Status::Proved { scope, given } => {
                    given.iter().try_fold(*scope, |least, g| Some(least.min(self.scope(g, above)?)))
                }
                _ => None,
            })
            .max();
        above.pop();
        best
    }

    /// The runs for which `id` is settled, if it is.
    pub fn settled(&self, id: &str) -> Option<Scope> {
        self.scope(id, &mut Vec::new())
    }

    pub fn outcome(&self, id: &str) -> Outcome {
        let Some(answers) = self.answers.get(id) else { return Outcome::Undecided };
        if answers.iter().any(|c| matches!(c.status, Status::Broken { .. })) {
            Outcome::Broken
        } else if self.settled(id).is_some() {
            Outcome::Settled
        } else if answers.iter().any(|c| c.accepted.is_some()) {
            Outcome::Accepted
        } else {
            Outcome::Undecided
        }
    }

    /// The worst outcome of any claim. A model without claims settles nothing.
    pub fn verdict(&self) -> Outcome {
        self.answers.keys().map(|id| self.outcome(id)).max().unwrap_or(Outcome::Undecided)
    }

    /// Each claim with its most telling answer, in the order of their ids.
    pub fn iter(&self) -> impl Iterator<Item = (&Claim, Outcome)> {
        self.answers.iter().map(|(id, answers)| {
            let strongest = answers.iter().max_by_key(|c| rank(&c.status)).expect("a claim has an answer");
            (strongest, self.outcome(id))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn claim(id: &str, status: Status) -> Claim {
        Claim { kind: Kind::Invariant, id: id.into(), line: None, status, reason: String::new(), next: String::new(), accepted: None }
    }

    fn proved(scope: Scope, given: &[&str]) -> Status {
        Status::Proved { scope, given: given.iter().map(|g| (*g).to_owned()).collect() }
    }

    fn all(list: &[(&str, Status)]) -> Claims {
        let mut claims = Claims::default();
        for (id, status) in list {
            claims.add(claim(id, status.clone()));
        }
        claims
    }

    #[test]
    fn a_model_without_claims_and_a_claim_without_an_answer_are_undecided() {
        assert_eq!(Claims::default().verdict(), Outcome::Undecided);
        assert_eq!(all(&[("a", proved(Scope::Every, &[])), ("deadlock", Status::Unchecked)]).verdict(), Outcome::Undecided);
        assert_eq!(all(&[("a", proved(Scope::Every, &["overflow"]))]).verdict(), Outcome::Undecided);
    }

    #[test]
    fn a_real_failing_run_outranks_every_proof_and_acceptance() {
        let mut claims = all(&[("a", proved(Scope::Every, &[])), ("a", Status::Broken { trace: None })]);
        claims.add(Claim { accepted: Some("known".into()), ..claim("a", Status::Unchecked) });
        assert_eq!(claims.verdict(), Outcome::Broken);
        assert_eq!(claims.settled("a"), None);
    }

    #[test]
    fn a_proof_reaches_no_further_than_what_it_rests_on() {
        let on = |status| all(&[("a", proved(Scope::Every, &["overflow"])), ("overflow", status)]);
        assert_eq!(on(proved(Scope::Every, &[])).settled("a"), Some(Scope::Every));
        assert_eq!(on(Status::Checked { scope: Scope::Model }).settled("a"), Some(Scope::Model));
        assert_eq!(on(Status::Checked { scope: Scope::Constrained }).settled("a"), Some(Scope::Constrained));
        assert_eq!(on(Status::Unchecked).settled("a"), None);
        assert_eq!(on(Status::Broken { trace: None }).outcome("a"), Outcome::Undecided);
    }

    #[test]
    fn an_accepted_gap_settles_nothing_that_rests_on_it() {
        let mut claims = all(&[("a", proved(Scope::Every, &["overflow"]))]);
        claims.add(Claim { accepted: Some("2^32 tickets".into()), ..claim("overflow", Status::Unchecked) });
        assert_eq!(claims.outcome("overflow"), Outcome::Accepted);
        assert_eq!(claims.outcome("a"), Outcome::Undecided);
    }

    #[test]
    fn proofs_that_rest_on_each_other_settle_nothing_until_one_is_checked() {
        let mut claims = all(&[("a", proved(Scope::Every, &["b"])), ("b", proved(Scope::Every, &["a"]))]);
        assert_eq!(claims.verdict(), Outcome::Undecided);
        claims.add(claim("b", Status::Checked { scope: Scope::Model }));
        assert_eq!((claims.verdict(), claims.settled("a")), (Outcome::Settled, Some(Scope::Model)));
    }

    #[test]
    fn the_widest_answer_wins_and_a_failed_proof_retracts_nothing() {
        let claims = all(&[
            ("a", Status::Checked { scope: Scope::Model }),
            ("a", Status::Unproved { stuck: None }),
            ("a", proved(Scope::Every, &[])),
        ]);
        assert_eq!((claims.verdict(), claims.settled("a")), (Outcome::Settled, Some(Scope::Every)));
        assert_eq!(claims.iter().next().unwrap().0.status.slug(), "proved");
    }
}
