// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why a name is not made, or not minted at a place (`crate::names`): what [`crate::names::NotAName`] and [`crate::names::NameRefused`] hold. It is no kind's home: where such a refusal becomes an
//! error it is the datum of [`super::scope::Finding::NameRefused`]. Most of these are told to the author of a front end, who handed antt a string or a place; the sentences say so.

use super::parse::Token;
use super::{HeldMessage, Quoted, Worded, Wording};
use crate::token::Rw;

shaped! {
/// Why a string is no name, or why a name is not minted at a place.
pub enum WhyNoName {
    /// The anchor of a name that stands in no text is no place of the table's.
    AnchorIsNoPlace {
        /// the name, in its canonical spelling
        name: Quoted,
        anchor: GivenAsAnAnchor,
        fault: FaultOfAnAnchor,
    },
    /// An atom of an operator that is made of pieces is read, by itself, as something else than a name.
    AtomOfAnOperatorIsNoName {
        atom: Quoted,
        /// what the pieces spell
        operator: Quoted,
        read_alone_as: ReadAlone,
    },
    /// The string is held to be a canonical spelling. As an operator's it would hold an atom that is read, by itself, as something else than a name.
    CanonicalSpellingWouldHoldNoName {
        spelling: Quoted,
        atom: Quoted,
        read_alone_as: ReadAlone,
    },
    /// The string is empty.
    Empty,
    /// The string is a name as a text writes it, escaped, where the name itself was to be handed over.
    HandedOverEscaped { text: Quoted },
    /// The characters that were handed over as one atom hold a `«`, a `»` or a `◌`.
    HoldsAMarkOfTheEscape { characters: Quoted },
    /// In a word that is to bind an operator's name, holes and parts do not alternate.
    HolesAndPartsDoNotAlternate { name: Quoted },
    /// A name was made at this place before, and it was another.
    MadeOtherwiseBefore { before: Quoted, now: Quoted },
    /// antt reads more than one word in the string.
    MoreThanOneWord { text: Quoted },
    /// The string is held to be a canonical spelling, and what its pieces would make is no name.
    NoCanonicalSpelling {
        spelling: Quoted,
        /// The refusal of what the pieces would make: a message whose matter is `name-refused` in its turn; or its words alone, where that refusal holds the lexer's ([`HeldMessage`] goes two levels deep
        /// and no more). (Held as a message, and not as a `WhyNoName`, so that the type does not hold itself.)
        why: HeldMessage,
    },
    /// antt's lexer refuses the string.
    NotLexed {
        text: Quoted,
        /// The lexer's refusal. In words alone where it names a place: that is a place of the string that was handed over, which nobody is to look up in a module's text.
        refused: HeldMessage,
    },
    /// antt reads nothing in the string but space or a comment.
    NothingButSpaceOrAComment { text: Quoted },
    /// The place lies outside the use of syntax that the plug-in was called for.
    OutsideTheUseInHand {
        start: u32,
        end: u32,
        /// where the use begins
        use_start: u32,
        /// where it ends
        use_end: u32,
    },
    /// A part of a word that is to bind an operator's name is read, by itself, as something else than a name.
    PartIsNoName {
        name: Quoted,
        part: Quoted,
        read_alone_as: ReadAlone,
    },
    /// The pieces that were handed over do not alternate between holes and atoms, or have none of the one or of the other.
    PiecesDoNotAlternate {
        /// what the pieces spell
        spelled: Quoted,
    },
    /// The text at the place that was given for a name is not the name's characters.
    PlaceHoldsOtherText {
        /// the name, in its canonical spelling
        name: Quoted,
        there: Quoted,
    },
    /// The place that was given for a name is no piece of the text.
    PlaceIsNoPieceOfTheText {
        /// the name, in its canonical spelling
        name: Quoted,
        start: u32,
        end: u32,
    },
    /// antt reads the string as one token that is no name.
    ReadAs { text: Quoted, token: Token },
    /// antt reads the string as one reserved word: one that no escape makes a name of (`deriving`), or any, with space or a comment around it.
    ReservedWord { text: Quoted, word: Rw },
    /// There is a space or a comment around the name.
    SpaceOrACommentAround { text: Quoted },
    /// The string is `_`.
    Underscore,
    /// The string is a name only as an atom's characters: a text writes that name otherwise.
    WrittenOtherwiseInAText {
        text: Quoted,
        /// how a text writes the atom of these characters
        written: Quoted,
    },
}
}

shaped! {
/// What a word is read as where it stands by itself, if not as a name.
pub enum ReadAlone {
    /// A hole: it begins with `?`.
    Hole,
    /// A numeral that is ill made.
    MalformedNumeral,
    /// A numeral.
    Numeral,
    /// A reserved word.
    ReservedWord { word: Rw },
    /// The start of a comment: it begins with `--`.
    StartOfAComment,
}
}

shaped! {
/// What was given as the anchor of a name that stands in no text. (In numbers, and not as a place: it is refused because it is none, so nobody is to look it up in the text.)
pub enum GivenAsAnAnchor {
    /// A range of the text, in bytes.
    Bytes { start: u32, end: u32 },
    /// A ticket, by its number.
    Ticket { number: u32 },
}
}

shaped! {
/// What is wrong with the anchor of a name that stands in no text.
pub enum FaultOfAnAnchor {
    /// It is a range that does not start and end between characters.
    NotBetweenCharacters,
    /// It is a ticket, and the table has given out no such one.
    NoTicketOfTheTable,
    /// It is a range that lies outside the text.
    OutsideTheText {
        /// so many bytes the text has
        bytes: usize,
    },
}
}

fn ticked(to: &mut Wording, text: &Quoted) {
    to.words("`").quoted(text).words("`");
}

impl Worded for ReadAlone {
    fn word(&self, to: &mut Wording) {
        to.words(match self {
            ReadAlone::Hole => "a hole",
            ReadAlone::MalformedNumeral => "a malformed numeral",
            ReadAlone::Numeral => "a numeral",
            ReadAlone::StartOfAComment => "the start of a comment",
            ReadAlone::ReservedWord { word } => match word {
                Rw::Do => "a reserved word (it opens a `do` block)",
                Rw::Unfold => "a reserved word (it opens the form `unfold f in e`)",
                Rw::Ruleset => "a reserved word (it declares a named list of lemmas)",
                Rw::Package => "a reserved word (it stands only before a module's whole path, `package.lib.M.x`, and there it stands for the libraries themselves)",
                _ => "a reserved word",
            },
        });
    }
}

impl Worded for WhyNoName {
    fn word(&self, to: &mut Wording) {
        match self {
            WhyNoName::AnchorIsNoPlace {
                name,
                anchor,
                fault,
            } => {
                to.words("the anchor of the name ");
                ticked(to, name);
                match anchor {
                    GivenAsAnAnchor::Ticket { number } => {
                        to.words(", ticket ").number(u64::from(*number))
                    }
                    GivenAsAnAnchor::Bytes { start, end } => to
                        .words(", bytes ")
                        .number(u64::from(*start))
                        .words("..")
                        .number(u64::from(*end)),
                };
                match fault {
                    FaultOfAnAnchor::NoTicketOfTheTable => {
                        to.words(", is none that the table has given out");
                    }
                    FaultOfAnAnchor::NotBetweenCharacters => {
                        to.words(", does not start and end between characters");
                    }
                    FaultOfAnAnchor::OutsideTheText { bytes } => {
                        to.words(", lies outside the source text of ")
                            .number(*bytes as u64)
                            .words(" bytes");
                    }
                }
                to.words(": a bug in the front end");
            }
            WhyNoName::AtomOfAnOperatorIsNoName {
                atom,
                operator,
                read_alone_as,
            } => {
                ticked(to, atom);
                to.words(" cannot be an atom of the operator ");
                ticked(to, operator);
                to.words(": it is ")
                    .clause(read_alone_as)
                    .words("; choose another atom");
            }
            WhyNoName::CanonicalSpellingWouldHoldNoName {
                spelling,
                atom,
                read_alone_as,
            } => {
                ticked(to, spelling);
                to.words(" is no name: it would hold ");
                ticked(to, atom);
                match read_alone_as {
                    ReadAlone::ReservedWord { word } if !word.is_wordlike() => {
                        to.words(", which is built in and needs no import")
                    }
                    _ => to.words(", which is ").clause(read_alone_as),
                };
            }
            WhyNoName::Empty => {
                to.words("a name cannot be empty");
            }
            WhyNoName::HandedOverEscaped { text } => {
                ticked(to, text);
                to.words(" is a name as antt's text writes it, escaped: hand over the name itself, without the `«` and `»`");
            }
            WhyNoName::HoldsAMarkOfTheEscape { characters } => {
                ticked(to, characters);
                to.words(" holds a `«`, a `»` or a `◌`: an atom is handed over as its characters, and no atom holds one of those");
            }
            WhyNoName::HolesAndPartsDoNotAlternate { name } => {
                ticked(to, name);
                to.words(
                    " is not a usable name: in an operator name holes `◌` and name parts alternate",
                );
            }
            WhyNoName::MadeOtherwiseBefore { before, now } => {
                to.words("the name at this place was made as ");
                ticked(to, before);
                to.words(" before, and now as ");
                ticked(to, now);
                to.words(": one place has one name");
            }
            WhyNoName::MoreThanOneWord { text } => {
                ticked(to, text);
                to.words(" is not exactly one name in antt: antt reads more than one word there");
            }
            WhyNoName::NoCanonicalSpelling { spelling, why } => {
                ticked(to, spelling);
                to.words(" is no name's canonical spelling: ")
                    .what_it_found(why);
            }
            WhyNoName::NotLexed { text, refused } => {
                ticked(to, text);
                to.words(" is not a name in antt: ").what_it_found(refused);
            }
            WhyNoName::NothingButSpaceOrAComment { text } => {
                ticked(to, text);
                to.words(" is not a name in antt: antt reads nothing there but space or a comment (`--` begins one)");
            }
            WhyNoName::OutsideTheUseInHand {
                start,
                end,
                use_start,
                use_end,
            } => {
                to.words("bytes ")
                    .number(u64::from(*start))
                    .words("..")
                    .number(u64::from(*end))
                    .words(" lie outside the use of syntax that the plug-in was called for, bytes ")
                    .number(u64::from(*use_start))
                    .words("..")
                    .number(u64::from(*use_end))
                    .words(", and a plug-in reads and names nothing there");
            }
            WhyNoName::PartIsNoName {
                name,
                part,
                read_alone_as,
            } => {
                to.words("the name ");
                ticked(to, name);
                to.words(" has the part ");
                ticked(to, part);
                to.words(", which is ")
                    .clause(read_alone_as)
                    .words("; in a name `◌` marks an argument place and each part between those places must itself be a name: rename it");
            }
            WhyNoName::PiecesDoNotAlternate { spelled } => {
                to.words("the pieces spell ");
                ticked(to, spelled);
                to.words(": in a name that is made of pieces, holes and atoms alternate, with at least one of each; a name with no hole is one atom (`Name::atom`)");
            }
            WhyNoName::PlaceHoldsOtherText { name, there } => {
                to.words("the source text at the place given for ");
                ticked(to, name);
                to.words(" reads ");
                ticked(to, there);
                to.words(": a name's place must hold the name's characters, with or without `«` and `»` around an atom (a bug in the front end)");
            }
            WhyNoName::PlaceIsNoPieceOfTheText { name, start, end } => {
                to.words("the place given for ");
                ticked(to, name);
                to.words(", bytes ")
                    .number(u64::from(*start))
                    .words("..")
                    .number(u64::from(*end))
                    .words(", is not a piece of the source text that starts and ends between characters (a bug in the front end)");
            }
            WhyNoName::ReadAs { text, token } => {
                ticked(to, text);
                to.words(" cannot be a name in antt: antt reads it as ")
                    .clause(token);
            }
            WhyNoName::ReservedWord { text, word } => {
                ticked(to, text);
                to.words(" cannot be a name in antt: it is ")
                    .clause(&ReadAlone::ReservedWord { word: *word });
            }
            WhyNoName::SpaceOrACommentAround { text } => {
                ticked(to, text);
                to.words(" is not exactly one name in antt: there is a space or a comment around the name");
            }
            WhyNoName::Underscore => {
                to.words("`_` is not a name in antt: it marks a binder that has no name");
            }
            WhyNoName::WrittenOtherwiseInAText { text, written } => {
                ticked(to, text);
                to.words(" is not a name as antt's text writes one: there it is written ");
                ticked(to, written);
                to.words("; for the atom of these characters, `Name::atom`");
            }
        }
    }
}
