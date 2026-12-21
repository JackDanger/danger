// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `grw` finds, as data and in words.

use super::*;

antt_elab::shaped! {
/// What `grw`'s own code finds.
pub enum Finding of a tactic {
    /// The kernel infers no type for an entry that is a term, and `grw` applies its entries.
    EntryHasNoInferredType = "grw-entry-has-no-inferred-type" in TacticRefused, EntryUnusable { entry: Quoted },
    /// An entry is a rule, a congruence, a transitivity or a reflexivity by the shape of its type, and this one's has none of those shapes.
    EntryIsOfNoKind = "grw-entry-is-of-no-kind" in TacticRefused, EntryUnusable { entry: Quoted, why: NoKind },
    /// Something that `grw` goes by is not determined yet. The elaborator's own refusal says what.
    GoesByWhatIsNotDetermined = "grw-goes-by-what-is-not-determined" in RewriteUndetermined, NotDeterminedYet {
        refusal: HeldMessage,
        needs: Needs,
    },
    /// No entry of the list is a rule.
    ListHasNoRule = "grw-list-has-no-rule" in TacticRefused, CallIllFormed,
    /// The mark `←` stands on an entry that is no rule.
    MarkOnNoRule = "grw-mark-on-no-rule" in TacticRefused, EntryUnusable {
        entry: Quoted,
        /// what it is instead, by the shape of its type
        is: NoRule,
    },
    /// After the last rule no listed reflexivity proves what is left, and the call has no last argument.
    NoReflexivityClosesWhatIsLeft = "grw-no-reflexivity-closes-what-is-left" in TacticRefused, NothingFound { left: ShownTerm },
    /// No listed transitivity reads the goal's two sides. `listed`: the list's first transitivity, if it has one.
    NoTransitivityFits = "grw-no-transitivity-fits" in TacticRefused, NothingFound { goal: ShownTerm, listed: Option<Box<Quoted>> },
    /// A rule has no instance at any place of the goal that a listed congruence reaches. The error's place is the rule.
    RuleRewritesNothing = "grw-rule-rewrites-nothing" in RewriteNoOccurrence, NothingFound {
        goal: ShownTerm,
        rule: Quoted,
        /// the rule is marked `←`: an instance of its right side is looked for
        back: bool,
        /// an instance stands there that does not show all of the rule's arguments
        an_instance_leaves_arguments_open: bool,
        /// an instance stands where only a lemma that runs the other way would be sound
        an_instance_runs_the_other_way: bool,
        unfinished: Option<Box<Unfinished>>,
        /// the first few places into which no listed congruence goes
        stopped_at: Vec<ShownTerm>,
        /// there are more such places than those
        and_more_stopped: bool,
    },
}
}

antt_elab::shaped! {
/// What an entry that is no rule is, by the shape of its type.
pub enum NoRule {
    /// it carries a relation from arguments to a whole
    Congruence,
    /// it ends in `R a c`, from `R a b` and `R b c`
    Transitivity,
    /// it ends in `R a a`
    Reflexivity,
}
}

antt_elab::shaped! {
/// Why an entry's type has the shape of no kind of entry.
pub enum NoKind {
    /// it ends in no relation applied to two sides
    EndsInNoRelation,
    /// both its sides are bare variables, and it is no transitivity
    FitsEverything,
    /// it carries a proof under an argument of its own
    CarriesAProofUnderItsOwnArgument,
}
}

antt_elab::shaped! {
/// What `grw` needs determined, and for what.
pub enum Needs {
    /// what is left of the goal after the last rule, to close it by a reflexivity
    WhatIsLeft,
    /// a side of the goal, to walk it
    ASideOfTheGoal,
    /// the goal, to read its two sides by a listed transitivity
    TheGoalsTwoSides,
}
}

antt_elab::shaped! {
/// A congruence that fitted a place, and could not be used there.
pub struct Unfinished {
    pub congruence: Quoted,
    /// its right side is the one that was tried, and it fitted: only the side that the wanted proof starts from is tried
    pub back: bool,
    pub place: ShownTerm,
    pub fell_at: WhereItFell,
}
}

antt_elab::shaped! {
/// Where the use of a congruence fell.
pub enum WhereItFell {
    /// the place does not show this argument of the congruence
    ArgumentNotShown { argument: NamedItem },
    /// what the place gives for this argument is not of the argument's type
    ArgumentOfAnotherType { argument: NamedItem },
    /// a part was rewritten, and this premise, which relates no part, was left
    APremiseIsLeft { premise: ShownTerm },
    /// not known
    Elsewhere,
}
}

impl NoKind {
    pub(crate) fn words(&self) -> &'static str {
        match self {
            NoKind::EndsInNoRelation => {
                "its type ends in no relation applied to two sides, as `R a b` is"
            }
            NoKind::FitsEverything => {
                "both its sides are bare variables, so it would fit everything, and it is no transitivity `R a b → R b c → R a c`"
            }
            NoKind::CarriesAProofUnderItsOwnArgument => {
                "it carries a proof under an argument of its own, as `R (G a) (G b)` does, and an argument applied or eliminated fits no place"
            }
        }
    }
}

impl Needs {
    /// how the message ends
    pub(crate) fn then(&self) -> &'static str {
        match self {
            Needs::WhatIsLeft => {
                ". `grw L` closes it by a reflexivity only once it is fully determined: give a proof of it as a last argument, `grw L t`"
            }
            Needs::ASideOfTheGoal => {
                ". `grw` walks a side of the goal only once that side is fully determined, and this rule rewrites nothing in the other"
            }
            Needs::TheGoalsTwoSides => {
                ". `grw` reads the goal's two sides by a listed transitivity, and none fits the goal as far as it is determined"
            }
        }
    }
}

pub(crate) fn side(back: bool) -> &'static str {
    match back {
        false => "left",
        true => "right",
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::EntryHasNoInferredType { entry } => {
                to.words("`grw` cannot use `").quoted(entry).words("` as it stands: the kernel infers no type for it (a constructor, a λ, a record value and the like are only checked), and `grw` applies its entries to what it finds. Declare a lemma for it, with a signature, and list that");
            }
            Finding::EntryIsOfNoKind { entry, why } => {
                to.words("`grw` cannot use `")
                    .quoted(entry)
                    .words("`: ")
                    .words(why.words());
            }
            Finding::GoesByWhatIsNotDetermined { refusal, needs } => {
                to.words("`grw`: ").held(refusal).words(needs.then());
            }
            Finding::ListHasNoRule => {
                to.words("`grw` needs a rule in its list: a lemma that ends in `R a b` and is no congruence, transitivity or reflexivity");
            }
            Finding::MarkOnNoRule { entry, .. } => {
                to.words("`grw`: `←` turns a rule round, and `")
                    .quoted(entry)
                    .words(
                        "` is no rule: drop the `←`. It is used whichever way the walk needs it",
                    );
            }
            Finding::NoReflexivityClosesWhatIsLeft { left } => {
                to.words("`grw`: after the last rule the goal is `")
                    .term(left)
                    .words("`, which no reflexivity of the list proves. Give a proof of it as a last argument, `grw L t`");
            }
            Finding::NoTransitivityFits { goal, listed } => {
                to.words("`grw`: no transitivity of the list fits the goal `")
                    .term(goal)
                    .words("`. ");
                if let Some(listed) = listed {
                    to.words("If `").quoted(listed).words("` is meant, write the arguments that the goal does not show, such as the structure that its relation comes from. Otherwise list");
                } else {
                    to.words("List");
                }
                to.words(" a lemma of the form `R a b → R b c → R a c` for the goal's relation");
            }
            Finding::RuleRewritesNothing {
                goal,
                rule,
                back,
                an_instance_leaves_arguments_open,
                an_instance_runs_the_other_way,
                unfinished,
                stopped_at,
                and_more_stopped: _,
            } => {
                to.words("`grw`: this rule rewrites nothing in the goal `")
                    .term(goal)
                    .words("`. It looks for an instance of the ")
                    .words(side(*back))
                    .words(" side of `")
                    .quoted(rule)
                    .words("`, and only where a listed congruence reaches");
                if *an_instance_leaves_arguments_open {
                    to.words(". An instance stands there that does not show all of the rule's arguments: write them");
                }
                if *an_instance_runs_the_other_way {
                    to.words(". An instance stands where only a lemma that runs the other way would be sound: `grw` uses no symmetry");
                }
                if let Some(unfinished) = unfinished {
                    let Unfinished {
                        congruence,
                        back,
                        place,
                        fell_at,
                    } = &**unfinished;
                    to.words(". The ")
                        .words(side(*back))
                        .words(" side of `")
                        .quoted(congruence)
                        .words("` fits `")
                        .term(place)
                        .words("`, but ");
                    match fell_at {
                        WhereItFell::ArgumentNotShown { argument } => {
                            to.words("does not show its argument `")
                                .name(argument)
                                .words("`, so `grw` did not look inside `")
                                .term(place)
                                .words("`: give that argument in the list");
                        }
                        WhereItFell::ArgumentOfAnotherType { argument } => {
                            to.words("what that gives for its argument `")
                                .name(argument)
                                .words("` is not of the argument's type, so `grw` did not look inside `")
                                .term(place)
                                .words("`");
                        }
                        WhereItFell::APremiseIsLeft { premise } => {
                            to.words("`grw` does not prove its premise `")
                                .term(premise)
                                .words("`: list that congruence applied to a proof of it, with `_` for each explicit argument before the proof");
                        }
                        WhereItFell::Elsewhere => {
                            to.words("`grw` could not use it there, and did not look inside `")
                                .term(place)
                                .words("`");
                        }
                    }
                }
                if !stopped_at.is_empty() {
                    to.words(". No listed congruence goes into ").list(
                        stopped_at,
                        ", ",
                        |to, place| {
                            to.words("`").term(place).words("`");
                        },
                    );
                }
            }
        }
    }
}
