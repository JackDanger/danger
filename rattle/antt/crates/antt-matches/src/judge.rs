// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A yes is a value (19.3); "lives before" (section 6).
//!
//! A judgment's yes is a token that holds what was asked. A token's fields are private to this
//! module, so only a yes can make one; a step of a derivation ([`crate::deriv`]) has one
//! constructor, which takes the tokens of its premises and takes its data out of them. So a step
//! whose premise was not asked does not compile, and a step cannot be made at other values than
//! those asked about. A conversion's no is a value too: [`Differs`] holds what was compared, and
//! every refusal that comes of a failed conversion takes one (18.2).
//!
//! The implementation lies in another crate and cannot fill a private field, so the trait's own
//! operations answer plainly (`converts_plainly` and its like); this module wraps them. Deciding
//! code can call a plain operation, and gets nothing by it that a step's constructor takes.
//!
//! It is evidence in the small: no proof term, and the kernel never sees it. Nor does a token know
//! its state: one made at one state can be spent at a later one (19.9, 6).
//!
//! [`depend`] is a child of this module, so that 6.3's "lives before w but for Σ°" can make a
//! [`LivesBefore`], and so is [`map`], which carries a refusal's [`Differs`] and [`NotBefore`] to other
//! types. No other module can make a token.

use crate::sem::{
    Ask, Asked, At, Bound, Client, Cof, Copied, Dom, ExtAt, Hint, Neutral, SegEntry, Segment, Sem,
    Subject, Tele, TypeHead, Typed, Types, V, ValueHead, Var, Waited,
};
use crate::state::{Entry, Label, State};
use crate::stop::Stop;
use crate::why::{FailedOf, Fault, WhyEntry};

pub mod depend;
pub mod map;

/// "Lives before" said yes (6.2, or 6.3's "but for Σ°"): of this subject, relative to this
/// variable, under the copy of this segment.
pub struct LivesBefore<T: Types> {
    subject: Subject<T::V>,
    before: T::Var,
    from: Segment<T>,
}

clone_struct!(LivesBefore {
    subject,
    before,
    from
});

/// 15.2's premise said yes of EVERY variable that stays after the variable in hand, under the copy of this
/// segment. Made by [`what_stays`], which walks Δ itself, so that the list cannot be too short; and by
/// [`whole_from`], of a whole final segment, which skips nothing. It can be cloned.
///
/// **It is what "lives before" is asked under** ([`lives_before`], [`type_lives_before`], [`holds_before`]): the
/// copy's segment comes out of this token. A copy that skips what stays is a well-typed substitution only
/// if this premise has said yes (6.1: "asked first"); so the order of the two questions is a type.
pub struct AllStay<T: Types> {
    before: T::Var,
    yeses: Vec<LivesBefore<T>>,
    from: Segment<T>,
}
clone_struct!(AllStay {
    before,
    yeses,
    from
});

/// What [`Sem::surely_free_of`], [`Sem::type_head_plainly`], [`Sem::value_head_plainly`] and
/// [`Sem::ext_at_plainly`] want, and only this module can make. So 6.4's fast yes, whose `false` hangs on a spelling, is out of the deciding code's
/// reach (2.1, 6.5; [`depend::spelled_among`] decides nothing); so is the head form of a value at a type with one element, which hangs on one too (2.3's
/// last line); and a type's head form is had only by a function that refuses at *none*, or by one whose name
/// says that it does not (2.2).
pub struct Key(());

/// `a ≡ b` holds: at `at`, or as types where there is none.
pub struct Converts<T: Types> {
    a: T::V,
    b: T::V,
    at: Option<T::V>,
}

/// A conversion's no: it holds what was compared.
pub struct Differs<T: Types> {
    a: T::V,
    b: T::V,
    at: Option<T::V>,
}

/// `ty` has one element (2.6).
pub struct OneElement<T: Types> {
    ty: T::V,
}

/// `ty` has more than one element, as far as conversion can tell: two fresh variables of it do not convert
/// (2.6), or it is a data type or a universe. What [`value_head`] wants.
pub struct MoreThanOne<T: Types> {
    ty: T::V,
}
clone_struct!(MoreThanOne { ty });

impl<T: Types> MoreThanOne<T> {
    /// The type.
    pub fn ty(&self) -> T::V {
        self.ty
    }
}

/// `ty` is **firm** (2.3a): it has more than one element AT EVERY INSTANCE, as conversion counts. Made by [`firm`], and of
/// a [`NoEta`]. What [`value_head_for_hanging`] wants: so 2.3c's reading cannot skip its second row, and 2.3's last line
/// ("above one element") is met there by construction.
pub struct Firm<T: Types> {
    ty: T::V,
}

/// `ty` **has no η at any instance** (2.3d): its head form is a data type or a universe, or it has none and is an inert
/// neutral (2.3b). Made by [`no_eta`]. What [`depend::hung_on`] wants of an equation's type.
pub struct NoEta<T: Types> {
    ty: T::V,
    universe: bool,
}

impl<T: Types> NoEta<T> {
    /// The type.
    pub fn ty(&self) -> T::V {
        self.ty
    }

    /// Each of 2.3d's three forms is a yes of 2.3a's table.
    fn firm(&self) -> Firm<T> {
        Firm { ty: self.ty }
    }
}

/// `t` is **shut** (2.3e): at no instance at which the type of each of its parts keeps more than one element does it answer
/// `var` or `comp` (Lemma S). Made by [`depend::shut`]. What Record wants of each side of an equation that it takes apart
/// by the sides (7.2b), and of the other side where Field or Binder passes on to it (7.5, 7.6).
pub struct Shut<T: Types> {
    t: Typed<T::V>,
}

impl<T: Types> Shut<T> {
    /// What is shut, at its type.
    pub fn of(&self) -> Typed<T::V> {
        self.t
    }
}

/// `x` **hangs past** `w` (7.5 and 7.6 at a record type): the no of "x lives before w" holds at every instance (Lemma H; for
/// a part of a value at a type that is not firm: at every instance at which that type keeps more than one element). Made by
/// [`depend::hangs_past`].
pub struct HangsPast<T: Types> {
    x: Subject<T::V>,
    w: T::Var,
}

impl<T: Types> HangsPast<T> {
    /// x, a type or a value at its type, and w.
    pub fn parts(&self) -> (Subject<T::V>, T::Var) {
        (self.x, self.w)
    }
}

/// The head form of `ty` has been asked, and is neither a data type nor a universe; whether it has one
/// element has not been asked. What [`one_element`] wants.
pub struct NotAsked<T: Types> {
    ty: T::V,
}
clone_struct!(NotAsked { ty });

/// A yes of "lives before" with its witness (17.1). Made by [`witness`] alone.
pub struct Witnessed<T: Types> {
    of: LivesBefore<T>,
    witness: T::V,
}

/// Whether 6.2's first premise or its second was asked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeOrValue {
    /// `A ≡ A[ρ_w]`.
    Type,
    /// `t ≡ t[ρ_w] : A`.
    Value,
}

/// What a no of "lives before" carries (section 6, "What a 'no' carries"; 18.3).
pub struct NotBefore<T: Types> {
    asked_of: TypeOrValue,
    differs: Differs<T>,
    w: T::Var,
    by: Asked,
    last: Option<T::Var>,
    copies: Segment<T>,
    told: Option<(WhyEntry<T>, Option<WhyEntry<T>>)>,
}

/// The parts of a [`NotBefore`], for 18.2's `owned`.
pub struct NotBeforeParts<T: Types> {
    /// Whether the type or the value was asked.
    pub asked_of: TypeOrValue,
    /// The value and its copy, with their type.
    pub differs: Differs<T>,
    /// w.
    pub w: T::Var,
    /// The rule that asked.
    pub by: Asked,
    /// The LAST entry that matters, which [`lives_before`] found in the second run, for the words
    /// only: the subject lives before whatever follows it, and not before it. (Section 6 and 18.3
    /// call the field `first`.) A cube is named by its first dimension.
    pub last: Option<T::Var>,
    /// w and `last` as entries of the state, with their kinds, if [`NotBefore::told`] was called where
    /// the no was mapped to a refusal.
    pub told: Option<(WhyEntry<T>, Option<WhyEntry<T>>)>,
    /// The fresh copies over which the second of the two values stands. They have ended by the time
    /// that the refusal is made, so its own context lacks them: `owned` binds them anew to read it.
    pub copies: Segment<T>,
}

impl<T: Types> LivesBefore<T> {
    /// What was asked about.
    pub fn subject(&self) -> Subject<T::V> {
        self.subject
    }

    /// The variable that it lives before.
    pub fn before(&self) -> T::Var {
        self.before
    }

    /// What the copy took: section 17's C.
    pub fn from(&self) -> &Segment<T> {
        &self.from
    }
}

impl<T: Types> AllStay<T> {
    /// The variable in hand.
    pub fn before(&self) -> T::Var {
        self.before
    }

    /// The yes for each variable that stays, in Δ's order: the witness's third client takes a clone
    /// of each (17.3).
    pub fn yeses(&self) -> &[LivesBefore<T>] {
        &self.yeses
    }

    /// What the copy takes.
    pub fn from(&self) -> &Segment<T> {
        &self.from
    }
}

#[cfg(test)]
impl<T: Types> AllStay<T> {
    /// For a test that has binders and no state: they are a whole telescope.
    pub(crate) fn of_all(before: T::Var, from: Segment<T>) -> AllStay<T> {
        AllStay {
            before,
            yeses: Vec::new(),
            from,
        }
    }
}

/// The copy that takes every entry from x on, including those that would stay. A whole final segment of a telescope
/// always has a well-typed copy (6.1), so no premise is wanted: nothing is skipped. It is the copy of a guard's
/// search (7.4), of 11.5's step 1 and 11.9.3's, and 6.3's wider one.
pub fn whole_from<T: Types>(st: &State<T>, x: T::Var) -> AllStay<T> {
    let position = st.position(x).expect("the variable is live (3.4)");
    let keys: Vec<T::Var> = st.delta[position..].iter().map(Entry::key).collect();
    AllStay {
        before: x,
        yeses: Vec::new(),
        from: st.segment(&keys),
    }
}

/// The copy that takes every entry of Δ but `columns`. It is well typed if their types hang on columns alone, which is the caller's to have asked (11.9.4).
pub fn all_but<T: Types>(st: &State<T>, columns: &[T::Var]) -> AllStay<T> {
    let keys = st.delta.iter().map(Entry::key);
    let rest: Vec<T::Var> = keys.filter(|x| !columns.contains(x)).collect();
    AllStay {
        before: st.delta[0].key(),
        yeses: Vec::new(),
        from: st.segment(&rest),
    }
}

impl<T: Types> Converts<T> {
    /// The two values, and the type at which they convert; none if they convert as types.
    pub fn parts(&self) -> (T::V, T::V, Option<T::V>) {
        (self.a, self.b, self.at)
    }
}

impl<T: Types> Differs<T> {
    /// The two values, the text's side first (19.3), and the type at which they were compared;
    /// none if they were compared as types. For `owned` (18.2).
    pub fn into_parts(self) -> (T::V, T::V, Option<T::V>) {
        (self.a, self.b, self.at)
    }

    /// The same, for whoever asks whether the no lasts (11.2a).
    pub fn parts(&self) -> (T::V, T::V, Option<T::V>) {
        (self.a, self.b, self.at)
    }
}

impl<T: Types> OneElement<T> {
    /// The type that has one element.
    pub fn ty(&self) -> T::V {
        self.ty
    }
}

impl<T: Types> Witnessed<T> {
    /// The yes that it is the witness of.
    pub fn of(&self) -> &LivesBefore<T> {
        &self.of
    }

    /// a' (7.9, 17.1).
    pub fn witness(&self) -> T::V {
        self.witness
    }
}

impl<T: Types> NotBefore<T> {
    /// The no with w, and the entry that was sought, told as entries of the state (18.3 has them as
    /// `Entry`, with a kind, which the implementation cannot tell from a binder). To be called where
    /// the no is mapped to a refusal, at the state at which it was asked.
    pub fn told(mut self, st: &State<T>) -> NotBefore<T> {
        let tell = |x: T::Var| st.position(x).map(|i| st.tell(&st.delta[i]));
        self.told = tell(self.w).map(|w| (w, self.last.and_then(tell)));
        self
    }

    /// For `owned` (18.2).
    pub fn into_parts(self) -> NotBeforeParts<T> {
        let NotBefore {
            asked_of,
            differs,
            w,
            by,
            last,
            copies,
            told,
        } = self;
        NotBeforeParts {
            asked_of,
            differs,
            w,
            by,
            last,
            copies,
            told,
        }
    }
}

/// 19.9, 2: **in a debug build every value that is handed to a judgment of this module is type-checked
/// first** ([`Sem::debug_check`]): the two sides with the type at a conversion; the two types; a type whose head
/// form is asked, and so the type at One element; a value whose head form is asked, at its type; the subject of
/// "lives before", and, since they go through the conversions, its copy under each ρ and a witness that was found. A breach is a stop with an internal fault
/// (`IllTypedToAJudgment`). [`State::check`] does the like for a state after each step; this sees what
/// stands between two states. What it does not see: a value that is handed to [`Sem::under`] by the deciding
/// code itself, which comes with no type, and a dimension, which has none.
fn handed_over<S: Sem>(s: &mut S, subject: Subject<V<S>>) -> Ask<()> {
    if cfg!(debug_assertions) {
        s.debug_check(subject, &Segment::empty())?;
    }
    Ok(())
}

/// `a ≡ b : ty` (2.4). **The text's side comes first:** where a premise compares what the text gives
/// with what is demanded of it, the text's is `a` (19.3).
pub fn converts<S: Sem>(
    s: &mut S,
    a: V<S>,
    b: V<S>,
    ty: V<S>,
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
    handed_over(s, Subject::Type(ty))?;
    handed_over(s, Subject::Value(Typed { value: a, ty }))?;
    handed_over(s, Subject::Value(Typed { value: b, ty }))?;
    let at = Some(ty);
    Ok(if s.converts_plainly(a, b, ty)? {
        Ok(Converts { a, b, at })
    } else {
        Err(Differs { a, b, at })
    })
}

/// `A ≡ B type` (2.4).
pub fn types_convert<S: Sem>(
    s: &mut S,
    a: V<S>,
    b: V<S>,
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
    handed_over(s, Subject::Type(a))?;
    handed_over(s, Subject::Type(b))?;
    Ok(if s.types_convert_plainly(a, b)? {
        Ok(Converts { a, b, at: None })
    } else {
        Err(Differs { a, b, at: None })
    })
}

/// Two dimensions are equal ([`Sem::dims_equal`]): 11.8, 3 at a dimension's column. The tokens are a
/// conversion's, with no type; the text's side comes first here too.
pub fn dims_equal<S: Sem>(
    s: &mut S,
    a: V<S>,
    b: V<S>,
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
    Ok(if s.dims_equal(a, b)? {
        Ok(Converts { a, b, at: None })
    } else {
        Err(Differs { a, b, at: None })
    })
}

/// 16.6 (b): `found ≡ demanded : goal`, the conversion of a face check (14.5), has stopped, and this is
/// what becomes of the stop ([`Sem::a_face_check_waits`]): it stands; or the check is owed, and nothing is
/// found against it; or the two differ whatever fills the hole, which is a conversion's no like any other,
/// with what was compared. Asked under the face, in the scope in which the conversion was asked.
pub fn a_face_check_stopped<S: Sem>(
    s: &mut S,
    stop: Stop,
    face: Cof<S>,
    found: V<S>,
    demanded: V<S>,
    goal: V<S>,
    at: At<S>,
) -> Ask<Option<Differs<S::T>>> {
    match s.a_face_check_waits(face, found, demanded, goal, at) {
        Waited::Stands => Err(stop),
        Waited::Owed => Ok(None),
        Waited::Differs => Ok(Some(Differs {
            a: found,
            b: demanded,
            at: Some(goal),
        })),
    }
}

/// What is known of how many elements a type has, once its head form has been asked.
pub enum Elements<T: Types> {
    /// A data type, which has no η, or a universe, which holds two types: more than one (2.6; 7.1: "never
    /// at a data type or a universe").
    MoreThanOne(MoreThanOne<T>),
    /// Any other head form, or none: [`one_element`] may be asked.
    NotAsked(NotAsked<T>),
}

/// A type's head form where it HAS one: [`TypeHead`] without `Stuck`. What [`formed`] gives.
pub enum Formed<T: Types> {
    /// `data X {ℓ̄} ps ē`.
    Data {
        /// X.
        sort: T::Sort,
        /// ℓ̄.
        levels: Vec<T::Lv>,
        /// The parameters, each with its type.
        ps: Vec<Typed<T::V>>,
        /// The indices ē, each with its type.
        indices: Vec<Typed<T::V>>,
    },
    /// A record type.
    Record {
        /// Its fields, in order.
        fields: Vec<T::Field>,
        /// Their types, as a telescope.
        tele: Tele<T>,
        /// Which declared record, with its parameters; none at a record type with no declaration.
        declared: Option<(T::Record, Vec<Typed<T::V>>)>,
    },
    /// A Π.
    Pi {
        /// What it binds.
        dom: Dom<T>,
        /// The codomain.
        cod: T::Clo,
    },
    /// A path or extension type.
    Ext {
        /// How many dimensions it binds.
        dims: usize,
    },
    /// `Type ℓ`.
    Universe,
    /// A cubical subtype.
    Subtype,
    /// Any other former.
    Former,
}

impl<T: Types> Formed<T> {
    /// `None` at *none*.
    pub fn of(head: TypeHead<T>) -> Option<Formed<T>> {
        Some(match head {
            TypeHead::Data {
                sort,
                levels,
                ps,
                indices,
            } => Formed::Data {
                sort,
                levels,
                ps,
                indices,
            },
            TypeHead::Record {
                fields,
                tele,
                declared,
            } => Formed::Record {
                fields,
                tele,
                declared,
            },
            TypeHead::Pi { dom, cod } => Formed::Pi { dom, cod },
            TypeHead::Ext { dims } => Formed::Ext { dims },
            TypeHead::Universe => Formed::Universe,
            TypeHead::Subtype => Formed::Subtype,
            TypeHead::Former => Formed::Former,
            TypeHead::Stuck => return None,
        })
    }
}

/// **THE NAMED EXCEPTION to 2.2's rule:** the head form of a type, *none* among the answers. It is for the
/// places that ask a head form for another end than to split, open or recurse at the type, and that 2.2
/// names: section 7's steps at an equation's type; the reading down of 11.5 and 6.3. Every other place
/// asks by [`formed`]. A search for this function's name gives the list of the exceptions.
///
/// With the head form comes what it says of the type's elements: no token of a type can be had but from
/// the question about that very type.
pub fn type_head_or_none<S: Sem>(s: &mut S, ty: V<S>) -> Ask<(TypeHead<S::T>, Elements<S::T>)> {
    handed_over(s, Subject::Type(ty))?;
    let head = s.type_head_plainly(ty, Key(()))?;
    let elements = match head {
        TypeHead::Data { .. } | TypeHead::Universe => Elements::MoreThanOne(MoreThanOne { ty }),
        _ => Elements::NotAsked(NotAsked { ty }),
    };
    Ok((head, elements))
}

/// **2.2's rule:** the head form of a type that is asked in order to split, open or recurse there. A stop is
/// settled, as by [`Label::asked`]; **at *none* it refuses by itself,** with the refusal that `at_none`
/// makes. So no arm for *none* can be written, and no rule can pass on at it.
pub fn formed<S: Sem>(
    s: &mut S,
    label: &Label<S::T>,
    ty: V<S>,
    by: Asked,
    at: At<S>,
    at_none: impl FnOnce(&mut S) -> FailedOf<S>,
) -> Result<(Formed<S::T>, Elements<S::T>), FailedOf<S>> {
    let answer = formed_unsettled(s, ty, at_none);
    label.asked(answer, s, by, &[Typed { value: ty, ty }], at)?
}

/// [`formed`], for whoever may not settle a stop (11.8's last paragraph: a call that waits is served again at the
/// leaf's end): the stop goes up as it came; **at *none* it refuses by itself** all the same.
pub fn formed_unsettled<S: Sem>(
    s: &mut S,
    ty: V<S>,
    at_none: impl FnOnce(&mut S) -> FailedOf<S>,
) -> Ask<Result<(Formed<S::T>, Elements<S::T>), FailedOf<S>>> {
    let (head, elements) = type_head_or_none(s, ty)?;
    Ok(match Formed::of(head) {
        Some(formed) => Ok((formed, elements)),
        None => Err(at_none(s)),
    })
}

/// An extension type opened AT FRESH DIMENSIONS, which this function makes: one for each hint (14.1 (b), 14.2).
/// `hints.len()` is the `dims` of the type's head form. That is the one way to open such a type: at dimensions of
/// Γ's, or at an end, how many faces "can hold here" would be a question about Γ, which σ turns.
pub fn opened<S: Sem>(
    s: &mut S,
    ty: V<S>,
    hints: &[Hint<S::T>],
) -> Ask<(Vec<(Var<S>, V<S>)>, ExtAt<S::T>)> {
    handed_over(s, Subject::Type(ty))?;
    let dims = s.fresh_dims(hints);
    let values: Vec<V<S>> = dims.iter().map(|dim| dim.1).collect();
    let at = s.ext_at_plainly(ty, &values, Key(()))?;
    Ok((dims, at))
}

/// Whether a type has one element (2.6): each answer is a token that holds the type. **It takes a
/// [`NotAsked`]:** so it cannot be asked at a data type or a universe (7.1, on which 7.11 leans), nor of a
/// type whose head form nobody has asked.
pub fn one_element<S: Sem>(
    s: &mut S,
    of: NotAsked<S::T>,
) -> Ask<Result<OneElement<S::T>, MoreThanOne<S::T>>> {
    let ty = of.ty;
    Ok(if s.one_element_plainly(ty)? {
        Ok(OneElement { ty })
    } else {
        Err(MoreThanOne { ty })
    })
}

/// Both questions in turn, for whoever has a type and wants nothing of its head form.
pub fn elements<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Result<OneElement<S::T>, MoreThanOne<S::T>>> {
    match type_head_or_none(s, ty)?.1 {
        Elements::MoreThanOne(more) => Ok(Err(more)),
        Elements::NotAsked(of) => one_element(s, of),
    }
}

/// The head form of an element (2.3) as sections 4, 6, 7 and 11.5 see it: [`ValueHead`] without `PathCon`.
pub enum Head<T: Types> {
    /// A point constructor applied to fields.
    Con {
        /// c.
        con: T::Con,
        /// ā, each with its type.
        fields: Vec<Typed<T::V>>,
    },
    /// v IS that live variable of Δ.
    Variable(T::Var),
    /// v IS a projection path on a live variable of Δ.
    Component {
        /// The variable.
        of: T::Var,
        /// The path, outermost projection last.
        path: Vec<T::Field>,
    },
    /// Anything else: a variable of Γ, a stuck call, **a path constructor applied** (2.3: `pathcon` "is asked
    /// by 11.8 alone").
    Other,
}

/// 2.3, with its last line held by construction: "`var` and `comp` are asked only at a type with more than one
/// element". **The type comes out of the token,** so a value's head form at a type of which nobody has asked
/// does not compile. (At a type with one element all spellings convert, and "it IS the variable w" would be
/// said of one and not of another: `g`, `h n` and `λ _. record {}` at `F n → ⊤`.)
pub fn value_head<S: Sem>(s: &mut S, value: V<S>, at: &MoreThanOne<S::T>) -> Ask<Head<S::T>> {
    Ok(match value_head_for_a_call(s, value, at)? {
        ValueHead::Con { con, fields } => Head::Con { con, fields },
        ValueHead::Variable(x) => Head::Variable(x),
        ValueHead::Component { of, path } => Head::Component { of, path },
        ValueHead::PathCon { .. } | ValueHead::Other => Head::Other,
    })
}

/// **2.3a: whether a type is firm,** asked by head forms alone; with the yes comes the type's head form. Every yes is kept
/// by conversion and by σ: a head form that is not *none* is (2.9), and so is "inert" (2.3b). A no is not kept, and only stops
/// a reading.
///
/// | `ty` ⇓ | firm? |
/// |---|---|
/// | a data type, a universe | yes: no η, so two fresh variables never convert (2.6) |
/// | Π from a Kan type | if the codomain is, under a fresh variable |
/// | Π from 𝕀, 𝔽, a proof or another pretype | no |
/// | a record type | if some field's type is, under fresh earlier fields |
/// | *none*, and the neutral is inert | yes |
/// | *none* otherwise; an extension type, a subtype, another former | no |
///
/// (It asks head forms in order to know how many elements a type keeps, and neither splits, opens nor recurses at the
/// type: so it asks by 2.2's named exception, and at *none* it goes by 2.3b.)
pub fn firm<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Option<(Firm<S::T>, TypeHead<S::T>)>> {
    let head = type_head_or_none(s, ty)?.0;
    Ok(is_firm(s, ty, &head)?.then_some((Firm { ty }, head)))
}

/// [`firm`]'s table, at a type whose head form is `head`.
fn is_firm<S: Sem>(s: &mut S, ty: V<S>, head: &TypeHead<S::T>) -> Ask<bool> {
    // It goes as deep as a type does.
    s.probe_stack();
    match head {
        TypeHead::Data { .. } | TypeHead::Universe => Ok(true),
        TypeHead::Pi {
            dom: Dom::Term(dom),
            cod,
        } => {
            if s.sort(*dom)?.is_pretype() {
                return Ok(false);
            }
            s.scope(|s| {
                let (_, x) = s.fresh(*dom, Hint::Binder(*cod));
                let cod = s.inst(*cod, x)?;
                let head = type_head_or_none(s, cod)?.0;
                is_firm(s, cod, &head)
            })
        }
        TypeHead::Record { fields, tele, .. } => s.scope(|s| {
            let mut earlier = Vec::new();
            for f in fields {
                let ty = s.tele_type(tele, &earlier)?;
                let head = type_head_or_none(s, ty)?.0;
                if is_firm(s, ty, &head)? {
                    return Ok(true);
                }
                earlier.push(s.fresh(ty, Hint::Component(*f)).1);
            }
            Ok(false)
        }),
        TypeHead::Stuck => s.type_is_inert_plainly(ty, Key(())),
        TypeHead::Pi { .. } | TypeHead::Ext { .. } | TypeHead::Subtype | TypeHead::Former => {
            Ok(false)
        }
    }
}

/// **2.3d: whether a type has no η at any instance.** The yes is kept by conversion and by σ, as [`firm`]'s is; the no only
/// leaves a refusal standing.
pub fn no_eta<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Option<NoEta<S::T>>> {
    let universe = match type_head_or_none(s, ty)?.0 {
        TypeHead::Universe => true,
        TypeHead::Data { .. } => false,
        TypeHead::Stuck if s.type_is_inert_plainly(ty, Key(()))? => false,
        _ => return Ok(None),
    };
    Ok(Some(NoEta { ty, universe }))
}

/// The head form of an element as 2.3c's reading sees it.
pub enum Hanging<T: Types> {
    /// A point constructor applied: its fields ā, each with its type.
    Con(Vec<Typed<T::V>>),
    /// v IS that live variable of Δ, or a projection path on it.
    Is(T::Var),
    /// `ne x s̄` (2.3b).
    Neutral(Neutral<T>),
    /// Anything else: a head of Γ, an extension application, an unstable head, a composition, a path constructor applied.
    Other,
}

/// [`value_head`], with 2.3b's `ne x s̄` among the answers: **for 2.3c's reading alone.** A search for this function's name
/// gives the places that see a neutral's parts. **The type comes out of the token of "firm".**
pub fn value_head_for_hanging<S: Sem>(
    s: &mut S,
    value: V<S>,
    at: &Firm<S::T>,
) -> Ask<Hanging<S::T>> {
    let v = Typed { value, ty: at.ty };
    handed_over(s, Subject::Value(v))?;
    Ok(match s.value_head_plainly(v, Key(()))? {
        ValueHead::Con { fields, .. } => Hanging::Con(fields),
        ValueHead::Variable(x) | ValueHead::Component { of: x, .. } => Hanging::Is(x),
        ValueHead::PathCon { .. } => Hanging::Other,
        ValueHead::Other => match s.neutral_plainly(v, Key(()))? {
            Some(neutral) => Hanging::Neutral(neutral),
            None => Hanging::Other,
        },
    })
}

/// 2.3b's `ne x s̄`, asked of a value of which [`value_head`] has just said [`Head::Other`], at a type with more than one
/// element AT THE BASE, firm or not: **for 2.3e's parts alone** ([`depend`]'s `each_part`). The operation is the one that
/// [`value_head_for_hanging`] asks, and its yes is kept by conversion and by σ whatever the type (2.9). What an instance
/// that gives the type one element does to the part is 1.4's.
fn neutral_of_a_part<S: Sem>(
    s: &mut S,
    value: V<S>,
    at: &MoreThanOne<S::T>,
) -> Ask<Option<Neutral<S::T>>> {
    let v = Typed { value, ty: at.ty };
    handed_over(s, Subject::Value(v))?;
    s.neutral_plainly(v, Key(()))
}

/// 2.3c's third row alone: the live variable of Δ that v IS, or is a projection path on; none if it is neither. It is
/// [`value_head_for_hanging`] without the neutral's parts, for a type with η, where the reading wants no other answer.
pub fn variable_for_hanging<S: Sem>(
    s: &mut S,
    value: V<S>,
    at: &Firm<S::T>,
) -> Ask<Option<Var<S>>> {
    let v = Typed { value, ty: at.ty };
    handed_over(s, Subject::Value(v))?;
    Ok(match s.value_head_plainly(v, Key(()))? {
        ValueHead::Variable(x) | ValueHead::Component { of: x, .. } => Some(x),
        _ => None,
    })
}

/// [`value_head`], with `pathcon` among the answers: **for 11.8 alone** (2.3). A search for this function's
/// name gives the places that see a path constructor as a head.
pub fn value_head_for_a_call<S: Sem>(
    s: &mut S,
    value: V<S>,
    at: &MoreThanOne<S::T>,
) -> Ask<ValueHead<S::T>> {
    let v = Typed { value, ty: at.ty };
    handed_over(s, Subject::Value(v))?;
    s.value_head_plainly(v, Key(()))
}

/// The witness of a yes (17.2). It takes the token, so it cannot be asked before "lives before" has
/// said yes. None found is a stop. In a debug build the witness found is checked to convert with what the
/// yes was said of (W2); a no is antt's own fault (18.4, `WitnessDiffers`), which the caller puts into `Why::Internal`.
pub fn witness<S: Sem>(
    s: &mut S,
    of: LivesBefore<S::T>,
    client: Client,
) -> Ask<Result<Witnessed<S::T>, Fault<S::T>>> {
    let witness = s.witness_plainly(of.subject, of.before, &of.from, client)?;
    if cfg!(debug_assertions) && s.checks_what_computes() {
        let w2 = match of.subject {
            Subject::Type(ty) => types_convert(s, witness, ty)?,
            Subject::Value(t) => converts(s, witness, t.value, t.ty)?,
        };
        if let Err(differs) = w2 {
            return Ok(Err(Fault::WitnessDiffers(differs)));
        }
    }
    Ok(Ok(Witnessed { of, witness }))
}

/// In the statement of a clause there is no witness (13.4, 8): nothing leaves Λ, so every name that a value can
/// spell is bound there, and what a yes was said of stands for itself. **The state is asked that it is such a
/// one, in every build:** anywhere else a value as it stands can name what has left Δ (3.9, (ii)).
pub fn as_it_stands<T: Types>(st: &State<T>, of: LivesBefore<T>) -> Witnessed<T> {
    assert!(
        st.nothing_leaves(),
        "a value stands for its own witness in a statement alone (13.4, 8)"
    );
    let witness = match of.subject {
        Subject::Type(ty) => ty,
        Subject::Value(t) => t.value,
    };
    Witnessed { of, witness }
}

/// `Γ ; Δ ⊢ t : A lives before w` (6.2).
///
/// What ρ_w copies comes out of `under`: w, the equation in hand and Ξ, and nothing else (6.3). The caller
/// has left out of it what stays and what its step leaves out; that 6.1's premise on what stays was asked
/// first (15.2), and of that very segment, is what the token says.
pub fn lives_before<S: Sem>(
    s: &mut S,
    t: Typed<V<S>>,
    w: Var<S>,
    by: Asked,
    under: &AllStay<S::T>,
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
    ask(s, Subject::Value(t), w, by, &under.from)
}

/// "A type A lives before w" (6.2): `A ≡ A[ρ_w]`.
pub fn type_lives_before<S: Sem>(
    s: &mut S,
    ty: V<S>,
    w: Var<S>,
    by: Asked,
    under: &AllStay<S::T>,
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
    ask(s, Subject::Type(ty), w, by, &under.from)
}

/// 15.2's one premise: the type of every variable that stays after the variable in hand lives before
/// it. It is asked before a rule's own premises (6.1, 7.0). `in_hand` is 15.2's table's: x, q, the
/// solved variable, p, e₀ or the first cube, by its key. The no names the entry that stays.
pub fn what_stays<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    in_hand: Var<S>,
    by: Asked,
    from: &Segment<S::T>,
) -> Ask<Result<AllStay<S::T>, (Bound<S::T>, NotBefore<S::T>)>> {
    let position = st
        .position(in_hand)
        .expect("the variable in hand is live (3.4)");
    let mut yeses = Vec::new();
    for entry in st.variables_that_stay_after(position) {
        match ask(s, Subject::Type(entry.ty), in_hand, by, from)? {
            Ok(yes) => yeses.push(yes),
            Err(no) => return Ok(Err((entry, no))),
        }
    }
    Ok(Ok(AllStay {
        before: in_hand,
        yeses,
        from: from.clone(),
    }))
}

/// "Lives before", asked by a GUARD: in 7.4's search and in 11.5's reading of an index a no refuses
/// nothing, and only lets the guard say no (section 6's head; 2.10). So this form makes no
/// [`NotBefore`] and does not ask [`Sem::seeking`], which is for a refusal's sake alone (19.4).
pub fn holds_before<S: Sem>(
    s: &mut S,
    t: Typed<V<S>>,
    w: Var<S>,
    under: &AllStay<S::T>,
) -> Ask<Option<LivesBefore<S::T>>> {
    holds(s, Subject::Value(t), w, &under.from)
}

/// 6.2's two premises, of a node's record, where no state is at hand: `from` is what the node binds again. For 11.8's choice among refusals alone.
pub fn converts_with_its_copy<S: Sem>(
    s: &mut S,
    t: Typed<V<S>>,
    from: &Segment<S::T>,
) -> Ask<bool> {
    Ok(compare_with_the_copy(s, Subject::Value(t), from)?.is_none())
}

/// [`holds_before`], of a type too, and of a segment as it comes: for this module and [`depend`] alone.
fn holds<S: Sem>(
    s: &mut S,
    subject: Subject<V<S>>,
    w: Var<S>,
    from: &Segment<S::T>,
) -> Ask<Option<LivesBefore<S::T>>> {
    let yes = compare_with_the_copy(s, subject, from)?.is_none();
    s.lives_before_answered(subject, w, from, yes)?;
    Ok(yes.then(|| LivesBefore {
        subject,
        before: w,
        from: from.clone(),
    }))
}

fn ask<S: Sem>(
    s: &mut S,
    subject: Subject<V<S>>,
    w: Var<S>,
    by: Asked,
    from: &Segment<S::T>,
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
    let answer = compare_with_the_copy(s, subject, from)?;
    s.lives_before_answered(subject, w, from, answer.is_none())?;
    let Some((asked_of, differs, copies)) = answer else {
        return Ok(Ok(LivesBefore {
            subject,
            before: w,
            from: from.clone(),
        }));
    };
    // The refusal is certain. What follows is for its words, and is sought in the second run alone
    // (18.2); the question to `seeking` is what brings that run about (19.4).
    let last = if s.seeking() {
        last_that_matters(s, subject, from)?
    } else {
        None
    };
    Ok(Err(NotBefore {
        asked_of,
        differs,
        w,
        by,
        last,
        copies,
        told: None,
    }))
}

/// 6.2's two premises, the type's first; if it says no, the second is not well typed and is not
/// asked. `None` is a yes. The copies end with the question.
fn compare_with_the_copy<S: Sem>(
    s: &mut S,
    subject: Subject<V<S>>,
    from: &Segment<S::T>,
) -> Ask<Option<(TypeOrValue, Differs<S::T>, Segment<S::T>)>> {
    handed_over(s, subject)?;
    // 6.4: each premise may be answered yes at once, of its own value.
    let ty = subject.ty();
    let ty_is_free = s.surely_free_of(ty, from, Key(()));
    let value = match subject {
        Subject::Value(t) if !s.surely_free_of(t.value, from, Key(())) => Some(t),
        _ => None,
    };
    if ty_is_free && value.is_none() {
        return Ok(None);
    }
    s.compares_with_a_copy(true);
    let found = s.scope(|s| {
        let Copied { rho, copies } = s.copy(from)?;
        if !ty_is_free {
            let copy = s.under_type(ty, &rho)?;
            if let Err(differs) = types_convert(s, ty, copy)? {
                return Ok(Some((TypeOrValue::Type, differs, copies)));
            }
        }
        if let Some(t) = value {
            let copy = s.under(t.value, &rho)?;
            if let Err(differs) = converts(s, t.value, copy, t.ty)? {
                return Ok(Some((TypeOrValue::Value, differs, copies)));
            }
        }
        Ok(None)
    });
    s.compares_with_a_copy(false);
    found
}

/// For a refusal's words: the entry e of `from` such that the subject does not convert with its copy
/// from e on, and does with its copy from the next entry on. So the subject lives before whatever
/// follows e, and not before e.
///
/// Only a final part of a segment is sure to have a well-typed copy (6.1), so an entry is never
/// replaced alone.
fn last_that_matters<S: Sem>(
    s: &mut S,
    subject: Subject<V<S>>,
    from: &Segment<S::T>,
) -> Ask<Option<Var<S>>> {
    for k in 1..=from.entries.len() {
        let rest = Segment {
            entries: from.entries[k..].to_vec(),
        };
        if compare_with_the_copy(s, subject, &rest)?.is_none() {
            return Ok(match &from.entries[k - 1] {
                SegEntry::Variable(b) => Some(b.var),
                SegEntry::Cube(dims) => dims.first().map(|d| d.0),
            });
        }
    }
    Ok(None)
}
