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
    Proved {
        scope: Scope,
        given: BTreeSet<String>,
    },
    /// Every state was explored.
    Checked { scope: Scope },
    /// A real run breaks it.
    Broken { trace: Option<String> },
    /// A proof was tried and failed, and no run is known to break it. `stuck` is the step it could
    /// not get past, which the program may never take. With `elsewhere`, the prover came to `stuck`
    /// by a run of its own, at values of the params that no search of the model's covers. A search
    /// of the model's values then settles nothing: the claim may be false for the others.
    Unproved {
        stuck: Option<String>,
        elsewhere: bool,
    },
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
        self.answers
            .entry(claim.id.clone())
            .or_default()
            .push(claim);
    }

    /// The runs for which some answer settles `id`. A proof is worth no more than what it rests on,
    /// and one that rests on itself is worth nothing.
    fn scope(&self, id: &str, above: &mut Vec<String>) -> Option<Scope> {
        if above.iter().any(|a| a == id) {
            return None;
        }
        let answers = self.answers.get(id)?;
        if answers.iter().any(|c| {
            matches!(
                c.status,
                Status::Broken { .. }
                    | Status::Unproved {
                        elsewhere: true,
                        ..
                    }
            )
        }) {
            return None;
        }
        above.push(id.to_owned());
        let best = answers.iter().filter_map(|c| self.reach(c, above)).max();
        above.pop();
        best
    }

    /// The runs for which this one answer settles its claim.
    fn reach(&self, answer: &Claim, above: &mut Vec<String>) -> Option<Scope> {
        match &answer.status {
            Status::Checked { scope } => Some(*scope),
            Status::Proved { scope, given } => given
                .iter()
                .try_fold(*scope, |least, g| Some(least.min(self.scope(g, above)?))),
            _ => None,
        }
    }

    /// The runs for which `id` is settled, if it is.
    pub fn settled(&self, id: &str) -> Option<Scope> {
        self.scope(id, &mut Vec::new())
    }

    pub fn outcome(&self, id: &str) -> Outcome {
        let Some(answers) = self.answers.get(id) else {
            return Outcome::Undecided;
        };
        if answers
            .iter()
            .any(|c| matches!(c.status, Status::Broken { .. }))
        {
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
        self.answers
            .keys()
            .map(|id| self.outcome(id))
            .max()
            .unwrap_or(Outcome::Undecided)
    }

    /// Everything the engines said of `id`.
    pub fn answers(&self, id: &str) -> &[Claim] {
        self.answers.get(id).map_or(&[], Vec::as_slice)
    }

    /// The answer that settles `id`, or failing that the most telling one.
    pub fn telling(&self, id: &str) -> Option<&Claim> {
        let settled = self.settled(id);
        let settles =
            |c: &Claim| settled.is_some() && self.reach(c, &mut vec![id.to_owned()]) == settled;
        self.answers(id)
            .iter()
            .max_by_key(|c| (settles(c), rank(&c.status)))
    }

    /// Each claim with its most telling answer, in the order of their ids.
    pub fn iter(&self) -> impl Iterator<Item = (&Claim, Outcome)> {
        self.answers
            .keys()
            .filter_map(|id| Some((self.telling(id)?, self.outcome(id))))
    }
}

/// What one search says of every claim it knows, as a checker process hands it to `danger`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Answers {
    pub claims: Vec<Claim>,
    /// Why the search may have missed behaviors of the program, if it may.
    pub refused: Option<String>,
    pub states: Option<u64>,
    /// How many of the states broke a `constraint`, so the search did not go past them.
    pub cut: u64,
    /// The search ended at a bound on its states, so a longer one could say more.
    pub stopped: bool,
    /// Why a longer search may never end either.
    pub growing: Option<Growing>,
}

/// A word of the state that kept growing for as long as the search ran.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Growing {
    pub word: String,
    /// How far it came, for a number.
    pub to: String,
    /// What a `constraint` can say to stop it.
    pub constraint: Option<String>,
}

/// The variable that names the file in which a checker process leaves its [`Answers`].
pub const ANSWERS: &str = "DANGER_CLAIMS";
const ELSEWHERE: &str = "elsewhere";
const HEADER: &str = "danger claims 2";

impl Kind {
    pub const ALL: [Kind; 8] = [
        Kind::Invariant,
        Kind::Transition,
        Kind::LeadsTo,
        Kind::Refinement,
        Kind::Panic,
        Kind::Overflow,
        Kind::Deadlock,
        Kind::Leak,
    ];
}

impl Scope {
    const ALL: [Scope; 3] = [Scope::Constrained, Scope::Model, Scope::Every];
}

fn escape(text: &str) -> String {
    text.replace('\\', "\\\\")
        .replace('\n', "\\n")
        .replace('\r', "\\r")
        .replace('\t', "\\t")
}

fn unescape(text: &str) -> Option<String> {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        out.push(match c {
            '\\' => match chars.next()? {
                '\\' => '\\',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                _ => return None,
            },
            c => c,
        });
    }
    Some(out)
}

/// An absent text and an empty one stay apart.
fn optional(text: Option<&str>) -> String {
    text.map_or_else(|| "-".to_owned(), |t| format!("+{}", escape(t)))
}

fn read_optional(field: &str) -> Option<Option<String>> {
    match field.strip_prefix('+') {
        Some(text) => unescape(text).map(Some),
        None => (field == "-").then_some(None),
    }
}

impl Answers {
    /// One line per answer between a header and a count, so a file cut short is not mistaken for a
    /// whole one.
    pub fn encode(&self) -> String {
        let states = self
            .states
            .map_or_else(|| "-".to_owned(), |n| n.to_string());
        let growing = self.growing.as_ref();
        let run = [
            states,
            self.cut.to_string(),
            self.stopped.to_string(),
            optional(self.refused.as_deref()),
            optional(growing.map(|g| g.word.as_str())),
            escape(growing.map_or("", |g| &g.to)),
            optional(growing.and_then(|g| g.constraint.as_deref())),
        ];
        let mut out = format!("{HEADER}\n{}\n", run.join("\t"));
        for c in &self.claims {
            let (scope, given, evidence) = match &c.status {
                Status::Proved { scope, given } => (
                    scope.slug(),
                    given
                        .iter()
                        .map(|g| escape(g))
                        .collect::<Vec<_>>()
                        .join(","),
                    None,
                ),
                Status::Checked { scope } => (scope.slug(), String::new(), None),
                Status::Broken { trace } => ("", String::new(), trace.as_deref()),
                Status::Unproved { stuck, elsewhere } => (
                    if *elsewhere { ELSEWHERE } else { "" },
                    String::new(),
                    stuck.as_deref(),
                ),
                Status::Unchecked => ("", String::new(), None),
            };
            let line = c.line.map_or_else(|| "-".to_owned(), |n| n.to_string());
            let fields = [
                c.kind.slug().to_owned(),
                escape(&c.id),
                line,
                c.status.slug().to_owned(),
                scope.to_owned(),
                given,
                optional(evidence),
                escape(&c.reason),
                escape(&c.next),
                optional(c.accepted.as_deref()),
            ];
            out.push_str(&fields.join("\t"));
            out.push('\n');
        }
        out.push_str(&format!("end {}\n", self.claims.len()));
        out
    }

    /// `None` for anything but the whole output of [`Answers::encode`].
    pub fn decode(text: &str) -> Option<Self> {
        let mut lines = text.strip_suffix('\n')?.split('\n');
        if lines.next()? != HEADER {
            return None;
        }
        let run: Vec<&str> = lines.next()?.split('\t').collect();
        let [states, cut, stopped, refused, word, to, constraint] = run[..] else {
            return None;
        };
        let (to, constraint) = (unescape(to)?, read_optional(constraint)?);
        let mut out = Answers {
            claims: Vec::new(),
            refused: read_optional(refused)?,
            states: if states == "-" {
                None
            } else {
                Some(states.parse().ok()?)
            },
            cut: cut.parse().ok()?,
            stopped: stopped.parse().ok()?,
            growing: read_optional(word)?.map(|word| Growing {
                word,
                to,
                constraint,
            }),
        };
        for line in lines.by_ref() {
            if let Some(count) = line.strip_prefix("end ") {
                let whole = count.parse() == Ok(out.claims.len()) && lines.next().is_none();
                return whole.then_some(out);
            }
            let fields: Vec<&str> = line.split('\t').collect();
            let [kind, id, at, status, scope, given, evidence, reason, next, accepted] = fields[..]
            else {
                return None;
            };
            let elsewhere = scope == ELSEWHERE;
            let scope = Scope::ALL.into_iter().find(|s| s.slug() == scope);
            let evidence = read_optional(evidence)?;
            let status = match status {
                "proved" => {
                    let given = given
                        .split(',')
                        .filter(|g| !g.is_empty())
                        .map(unescape)
                        .collect::<Option<_>>()?;
                    Status::Proved {
                        scope: scope?,
                        given,
                    }
                }
                "checked" => Status::Checked { scope: scope? },
                "broken" => Status::Broken { trace: evidence },
                "unproved" => Status::Unproved {
                    stuck: evidence,
                    elsewhere,
                },
                "unchecked" => Status::Unchecked,
                _ => return None,
            };
            out.claims.push(Claim {
                kind: Kind::ALL.into_iter().find(|k| k.slug() == kind)?,
                id: unescape(id)?,
                line: if at == "-" {
                    None
                } else {
                    Some(at.parse().ok()?)
                },
                status,
                reason: unescape(reason)?,
                next: unescape(next)?,
                accepted: read_optional(accepted)?,
            });
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn answers_survive_the_trip_and_a_file_cut_short_is_refused() {
        let mut broken = claim(
            "a",
            Status::Broken {
                trace: Some("1. p\tline 2\n  \\n".into()),
            },
        );
        broken.line = Some(7);
        broken.accepted = Some(String::new());
        let whole = Answers {
            claims: vec![
                broken,
                claim("b", proved(Scope::Every, &["overflow", "panic"])),
                claim(
                    "c",
                    Status::Unproved {
                        stuck: None,
                        elsewhere: false,
                    },
                ),
                claim(
                    "d",
                    Status::Unproved {
                        stuck: None,
                        elsewhere: true,
                    },
                ),
                claim(
                    "d",
                    Status::Checked {
                        scope: Scope::Constrained,
                    },
                ),
            ],
            refused: Some("a race\n".into()),
            states: Some(12),
            cut: 3,
            stopped: true,
            growing: Some(Growing {
                word: "a\tb".into(),
                to: "7".into(),
                constraint: Some("x < 7".into()),
            }),
        };
        let text = whole.encode();
        assert_eq!(Answers::decode(&text), Some(whole));
        for (end, _) in text.char_indices() {
            assert_eq!(Answers::decode(&text[..end]), None, "{end}");
        }
        assert_eq!(
            Answers::decode(&text.replace("checked\tconstrained", "checked\t")),
            None,
            "a scope is never guessed"
        );
        assert_eq!(Answers::decode(&format!("{text}{text}")), None);
    }

    fn claim(id: &str, status: Status) -> Claim {
        Claim {
            kind: Kind::Invariant,
            id: id.into(),
            line: None,
            status,
            reason: String::new(),
            next: String::new(),
            accepted: None,
        }
    }

    fn proved(scope: Scope, given: &[&str]) -> Status {
        Status::Proved {
            scope,
            given: given.iter().map(|g| (*g).to_owned()).collect(),
        }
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
        assert_eq!(
            all(&[
                ("a", proved(Scope::Every, &[])),
                ("deadlock", Status::Unchecked)
            ])
            .verdict(),
            Outcome::Undecided
        );
        assert_eq!(
            all(&[("a", proved(Scope::Every, &["overflow"]))]).verdict(),
            Outcome::Undecided
        );
    }

    #[test]
    fn a_real_failing_run_outranks_every_proof_and_acceptance() {
        let mut claims = all(&[
            ("a", proved(Scope::Every, &[])),
            ("a", Status::Broken { trace: None }),
        ]);
        claims.add(Claim {
            accepted: Some("known".into()),
            ..claim("a", Status::Unchecked)
        });
        assert_eq!(claims.verdict(), Outcome::Broken);
        assert_eq!(claims.settled("a"), None);
    }

    #[test]
    fn a_proof_reaches_no_further_than_what_it_rests_on() {
        let on = |status| {
            all(&[
                ("a", proved(Scope::Every, &["overflow"])),
                ("overflow", status),
            ])
        };
        assert_eq!(
            on(proved(Scope::Every, &[])).settled("a"),
            Some(Scope::Every)
        );
        assert_eq!(
            on(Status::Checked {
                scope: Scope::Model
            })
            .settled("a"),
            Some(Scope::Model)
        );
        assert_eq!(
            on(Status::Checked {
                scope: Scope::Constrained
            })
            .settled("a"),
            Some(Scope::Constrained)
        );
        assert_eq!(on(Status::Unchecked).settled("a"), None);
        assert_eq!(
            on(Status::Broken { trace: None }).outcome("a"),
            Outcome::Undecided
        );
    }

    #[test]
    fn an_accepted_gap_settles_nothing_that_rests_on_it() {
        let mut claims = all(&[("a", proved(Scope::Every, &["overflow"]))]);
        claims.add(Claim {
            accepted: Some("2^32 tickets".into()),
            ..claim("overflow", Status::Unchecked)
        });
        assert_eq!(claims.outcome("overflow"), Outcome::Accepted);
        assert_eq!(claims.outcome("a"), Outcome::Undecided);
    }

    #[test]
    fn proofs_that_rest_on_each_other_settle_nothing_until_one_is_checked() {
        let mut claims = all(&[
            ("a", proved(Scope::Every, &["b"])),
            ("b", proved(Scope::Every, &["a"])),
        ]);
        assert_eq!(claims.verdict(), Outcome::Undecided);
        claims.add(claim(
            "b",
            Status::Checked {
                scope: Scope::Model,
            },
        ));
        assert_eq!(
            (claims.verdict(), claims.settled("a")),
            (Outcome::Settled, Some(Scope::Model))
        );
    }

    #[test]
    fn the_widest_answer_wins_and_a_failed_proof_retracts_nothing() {
        let claims = all(&[
            (
                "a",
                Status::Checked {
                    scope: Scope::Model,
                },
            ),
            (
                "a",
                Status::Unproved {
                    stuck: None,
                    elsewhere: false,
                },
            ),
            ("a", proved(Scope::Every, &[])),
        ]);
        assert_eq!(
            (claims.verdict(), claims.settled("a")),
            (Outcome::Settled, Some(Scope::Every))
        );
        assert_eq!(claims.iter().next().unwrap().0.status.slug(), "proved");
    }

    #[test]
    fn a_run_at_other_params_reopens_what_the_model_settled() {
        let away = Status::Unproved {
            stuck: None,
            elsewhere: true,
        };
        let claims = all(&[
            (
                "a",
                Status::Checked {
                    scope: Scope::Model,
                },
            ),
            ("a", away),
            ("b", proved(Scope::Every, &["a"])),
        ]);
        assert_eq!(
            (claims.outcome("a"), claims.outcome("b")),
            (Outcome::Undecided, Outcome::Undecided)
        );
    }

    #[test]
    fn the_answer_shown_is_the_one_that_settles() {
        let claims = all(&[
            ("a", proved(Scope::Every, &["b"])),
            (
                "a",
                Status::Checked {
                    scope: Scope::Model,
                },
            ),
            ("b", Status::Unchecked),
        ]);
        assert_eq!(claims.telling("a").unwrap().status.slug(), "checked");
        let open = all(&[
            ("a", proved(Scope::Every, &["b"])),
            (
                "a",
                Status::Unproved {
                    stuck: None,
                    elsewhere: false,
                },
            ),
            ("b", Status::Unchecked),
        ]);
        assert_eq!(open.telling("a").unwrap().status.slug(), "proved");
    }
}
