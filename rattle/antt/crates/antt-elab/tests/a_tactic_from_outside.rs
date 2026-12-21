// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tactic from outside this crate gets what antt's own tactics get. This file is a crate of its own, so
//! that it compiles shows that what it names is public: the task's handle, its machine, and refusals as data.

use std::sync::Arc;

use antt_elab::elab::error::ElabError;
use antt_elab::hash::Map;
use antt_elab::matter::clauses::Undetermined;
use antt_elab::matter::reason::Reason;
use antt_elab::matter::{Class, Data, HeldMessage, Matter, Quoted, ShownTerm, Worded, Wording};
use antt_elab::plugin::{Bracket, NamedTactic, Plugin, PluginModule, Plugins, Scope, WithPlugins};
use antt_elab::session::{CheckOptions, Checked, MemoryModules, Status, check_with};
use antt_elab::tactic::on_values::{self as v, Made, No, Part};
use antt_elab::tactic::{At, Draft, Mode, Place, Shape, Tactic};
use antt_elab::tactic::{Kind, Reads, Runs};

antt_elab::shaped! {
/// What `first` finds: its failures as data. After each code stand the kind of the error that is made of it, and what sort of failure it is.
pub enum Failure of a tactic {
    /// No entry of the list can be tried: each is the name of something that is no plain constant.
    NothingToTry = "first-nothing-to-try" in TacticRefused, CallIllFormed,
    /// No entry has the goal's type.
    NoEntryFits = "first-no-entry-fits" in TacticRefused, NothingFound {
        goal: ShownTerm,
        tried: Vec<Tried>,
    },
    /// An entry is not determined yet, so no kernel can be asked for its type. The elaborator's own refusal says which unknown is open.
    EntryNotDetermined = "first-entry-not-determined" in TacticRefused, NotDeterminedYet {
        entry: Quoted,
        refusal: HeldMessage,
    },
}
}

antt_elab::shaped! {
/// An entry that was tried, with the type that the kernel found for it. (A row of a list is a struct: no tuple is a datum.)
pub struct Tried {
    pub written: Quoted,
    pub read_as: ReadAs,
    pub its_type: ShownTerm,
}
}

antt_elab::shaped! {
/// How `first` read an entry. (One of a few things is a small enum.)
pub enum ReadAs {
    /// the bare name of a definition
    AName,
    /// a term, which it elaborated
    ATerm,
}
}

impl Worded for Failure {
    fn word(&self, to: &mut Wording) {
        match self {
            Failure::NothingToTry => {
                to.words("`first`: no entry of the list can be tried")
                    .advice()
                    .words("list a term, or the name of a definition with no level parameter");
            }
            Failure::EntryNotDetermined { entry, refusal } => {
                to.words("`first` cannot try `")
                    .quoted(entry)
                    .words("` yet: ")
                    .held(refusal);
            }
            Failure::NoEntryFits { goal, .. } => {
                to.words("`first`: no entry has the type `")
                    .term(goal)
                    .words("`");
            }
        }
    }
}

/// `first L`: the first entry of `L` whose type the kernel finds equal to the goal. An entry is a term, the bare name of a
/// definition with no level parameter. (It knows nothing of sets: where a set's name is written it is given the members.)
struct First;

impl Tactic for First {
    fn runs(&self) -> Option<Runs> {
        Some(Runs::Code {
            subjects: &[],
            reads: Reads::Applied,
            matches: true,
            leaves_unread: true,
        })
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let (cx, goal, at) = (tc.cx, tc.goal, tc.at);
        let says = [
            (
                "what",
                Part::Word("which entry of `first`'s list has the goal's type"),
            ),
            (
                "about",
                Part::Word("`first` asks the kernel for the type of each entry in turn"),
            ),
        ];
        tc.doing = Part::Form("in-words", says.into());
        let mut candidates = Vec::new();
        for entry in given.list.iter().flatten() {
            let quoted = Part::Clipped(Part::Text(entry.text).into(), 60);
            match &entry.is {
                v::Is::Name(heads) => {
                    let plain = heads.first().filter(|it| {
                        tc.own_levels(it) == 0 && it.args.is_empty() && it.levels.is_empty()
                    });
                    let constant = plain.and_then(|it| Some((tc.definition(it)?.0, it.item)));
                    candidates.extend(constant.map(|(d, item)| {
                        (
                            tc.def(d, &[]),
                            Part::Item(item),
                            quoted,
                            Draft::<ReadAs>::AName,
                        )
                    }));
                }
                v::Is::Term(it) | v::Is::Where(it, _) => {
                    let it = tc.opened(it);
                    if let Some(open) = tc.m.first_in_term(it.term) {
                        let refusal = Part::Open(Part::Tm(cx, it.term).into(), "this entry");
                        let no = Draft::<Failure>::EntryNotDetermined {
                            entry: quoted,
                            refusal,
                        };
                        return Err(no.at(entry.at).about(open));
                    }
                    tc.dropped(entry.text, it.term, it.ty);
                    candidates.push((
                        it.term,
                        Part::Text(entry.text),
                        quoted,
                        Draft::<ReadAs>::ATerm,
                    ));
                }
            }
        }
        if candidates.is_empty() {
            return Err(Draft::<Failure>::NothingToTry.at(at));
        }
        let mut tried = Vec::new();
        for (tm, name, written, read_as) in candidates {
            let ty = tc.infer(cx, tm).expect("it was read");
            if tc.m.conv_ty(cx.depth as usize, ty, goal) {
                tc.note(at, "`first` took `{name}`", vec![("name", name)]);
                tc.hover("`first`: {it}", |_| vec![("it", Part::Tm(cx, tm))]);
                return Ok(Made::of(tm));
            }
            let its_type = Part::Clipped(Part::Val(cx, ty).into(), 60);
            tried.push(
                Draft::<Tried> {
                    written,
                    read_as: read_as.part(),
                    its_type,
                }
                .part(),
            );
        }
        Err(Draft::<Failure>::NoEntryFits {
            goal: Part::Val(cx, goal),
            tried: Part::List(tried),
        }
        .at(at))
    }
    fn finding(
        &self,
        code: &str,
        fields: &[(String, antt_elab::matter::Part)],
        by: &mut dyn antt_elab::matter::Makes,
        at: At,
    ) -> Option<ElabError> {
        assert_eq!(
            (by.can_write("M.yes").as_deref(), by.can_write("N.yes")),
            (Some("yes"), None)
        );
        Some(at.found(antt_elab::matter::of_code::<Failure>(
            Failure::VARIANTS,
            code,
            fields,
            by,
        )?))
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::List],
            mode: Mode::Check,
            shown: "L",
        }]
    }
    fn summary(&self) -> &'static str {
        "the first entry of `L` that has the goal's type"
    }
}

/// `via e`: an unknown of the goal's type, solved by `e`.
struct Via;

impl Tactic for Via {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let (blank, unknown, value) = tc.blank(tc.goal, tc.at);
        assert!(tc.m.solution(blank).is_none());
        let e = tc.checked(given.rests[0], tc.goal)?;
        let e = tc.m.eval_in(tc.cx.env, e);
        // (it does not hold while it waits for what is open outside the call, and then the call gives no term)
        _ = tc.unify(Some(tc.goal), value, e);
        Ok(Made::of(unknown))
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::Term],
            mode: Mode::Check,
            shown: "e",
        }]
    }
    fn summary(&self) -> &'static str {
        "`e`, by way of an unknown"
    }
}

/// `assumption`: the innermost variable of the context whose type the kernel finds equal to the goal.
struct Assumption;

impl Tactic for Assumption {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let (cx, _) = (tc.cx, given);
        let (first, second) = (tc.rigid(tc.goal).0, tc.rigid(tc.goal).0);
        assert!(cx.depth < first && first < second);
        let fits = |&l: &u32| {
            let ty = tc.m.type_at(cx, l);
            tc.m.first_open(ty).is_none() && tc.m.conv_ty(cx.depth as usize, ty, tc.goal)
        };
        match (0..cx.depth).rev().find(fits) {
            Some(l) => Ok(Made::of(tc.var(cx, l))),
            None => Err(No::in_words(tc.at, "no variable has the goal's type")),
        }
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[],
            mode: Mode::Check,
            shown: "",
        }]
    }
    fn summary(&self) -> &'static str {
        "the innermost variable that has the goal's type"
    }
}

/// `then`: antt's `cc`, and after its no another of antt's tactics.
struct Then(fn(&mut v::Tc<'_, '_>, v::Given) -> v::Res<Made>);

impl Tactic for Then {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, _: v::Given) -> v::Res<Made> {
        tc.options = v::ours::OF_SEARCH.into();
        v::ours::cc(tc, v::Given::default()).or_else(|_| self.0(tc, v::Given::default()))
    }
    fn shapes(&self) -> &'static [Shape] {
        Assumption.shapes()
    }
    fn summary(&self) -> &'static str {
        "`cc`, or else another"
    }
}

/// `same e`: `e`, with the type that it states.
struct Same;

impl Tactic for Same {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[&[true]])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
        Ok(Made {
            term: given.subjects[0].term,
            ty: Some(ty),
        })
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::Term],
            mode: Mode::Synth,
            shown: "e",
        }]
    }
    fn summary(&self) -> &'static str {
        "`e`"
    }
}

antt_elab::shaped! {
/// What `function` finds.
pub enum NoFunction of a tactic {
    /// The term's type is no function type.
    OfAnotherType = "function-of-another-type" in TacticRefused, CallIllFormed { its_type: ShownTerm, whose: Reason },
    /// The term's type is an open unknown.
    OfAnUnknownType = "function-of-an-unknown-type" in TacticRefused, NotDeterminedYet { its_type: Box<Undetermined> },
}
}

impl Worded for NoFunction {
    fn word(&self, to: &mut Wording) {
        match self {
            NoFunction::OfAnotherType { its_type, whose } => {
                to.words("`function`: this has the type `").term(its_type);
                to.words("`").clause(whose);
            }
            NoFunction::OfAnUnknownType { its_type } => {
                to.words("`function`: the type of this is not known yet");
                its_type.which_it_is(to);
                its_type.or_else(to);
                to.words("state it");
            }
        }
    }
}

/// `function e`: `e`, if its type is a function type.
struct Function;

impl Tactic for Function {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[&[true]])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
        let head = tc.m.force(ty);
        let its_type = Part::Val(tc.cx, ty);
        match (tc.m.view(head), tc.m.blocker(head)) {
            (v::values::View::Pi(..), _) => Ok(Made {
                term: given.subjects[0].term,
                ty: Some(ty),
            }),
            (_, Some(open)) => Err(Draft::<NoFunction>::OfAnUnknownType { its_type }
                .at(tc.at)
                .about(Ok(open))),
            _ => Err(Draft::<NoFunction>::OfAnotherType {
                whose: its_type.clone(),
                its_type,
            }
            .at(tc.at)),
        }
    }
    fn finding(
        &self,
        code: &str,
        fields: &[(String, antt_elab::matter::Part)],
        by: &mut dyn antt_elab::matter::Makes,
        at: At,
    ) -> Option<ElabError> {
        Some(at.found(antt_elab::matter::of_code::<NoFunction>(
            NoFunction::VARIANTS,
            code,
            fields,
            by,
        )?))
    }
    fn shapes(&self) -> &'static [Shape] {
        Same.shapes()
    }
    fn summary(&self) -> &'static str {
        "`e`, which must be a function"
    }
}

/// `pick L`: the first entry of `L`, checked against the goal; `never L` looks at nothing and finds nothing.
struct Pick(bool);

impl Tactic for Pick {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        if !self.0 {
            return Err(No::new(
                Kind::TacticRefused,
                v::Class::NothingFound,
                "never",
                tc.at,
            ));
        }
        let text = given.list.iter().flatten().next().expect("an entry").text;
        Ok(Made::of(tc.checked(text, tc.goal)?))
    }
    fn shapes(&self) -> &'static [Shape] {
        First.shapes()
    }
    fn summary(&self) -> &'static str {
        "the first entry of `L`"
    }
}

/// `leave L`: as `pick L`, and the other entries are not read.
struct Leave;

impl Tactic for Leave {
    fn runs(&self) -> Option<Runs> {
        let (reads, matches, leaves_unread) = (antt_elab::tactic::Reads::OnDemand, false, true);
        Some(Runs::Code {
            subjects: &[],
            reads,
            matches,
            leaves_unread,
        })
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        Pick(true).answer(tc, given)
    }
    fn shapes(&self) -> &'static [Shape] {
        First.shapes()
    }
    fn summary(&self) -> &'static str {
        "the first entry of `L`"
    }
}

/// `orelse a b`: `a`, or `b` if a call in `a` finds nothing.
struct OrElse;

impl Tactic for OrElse {
    fn runs(&self) -> Option<Runs> {
        Some(Runs::OrElse)
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::Term, Place::Term],
            mode: Mode::Check,
            shown: "a b",
        }]
    }
    fn summary(&self) -> &'static str {
        "`a`, or else `b`"
    }
}

/// `like e`: `e` is checked at the type of the last variable but one, and the last is the term.
struct Like;

impl Tactic for Like {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let (cx, last) = (tc.cx, tc.cx.depth - 1);
        let ty = tc.m.type_at(cx, last - 1);
        tc.checked(given.rests[0], ty)?;
        Ok(Made::of(tc.var(cx, last)))
    }
    fn shapes(&self) -> &'static [Shape] {
        Via.shapes()
    }
    fn summary(&self) -> &'static str {
        "the innermost variable"
    }
}

/// What is made of a last term `e` that is asked at the type of `a`: `stated a e` is `e` with that type, `bare a e` is `e` at the
/// goal, and `twice a e` is its first part twice.
enum Last {
    Stated,
    Bare,
    Twice,
}

impl Tactic for Last {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[&[true, false]])
    }
    fn sees_all(&self) -> bool {
        false
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
        let term = tc.rest(given.rests[0], Some(ty));
        Ok(match self {
            Last::Stated => Made { term, ty: Some(ty) },
            Last::Bare => Made::of(term),
            Last::Twice => {
                let head = tc.m.former(ty);
                let (labels, zero) = (tc.m.labels(head), tc.m.out().position(0));
                let first = tc.mk(v::values::Node::Proj(term, zero));
                Made::of(tc.mk(v::values::Node::Rec(labels, &[first, first])))
            }
        })
    }
    fn shapes(&self) -> &'static [Shape] {
        const PLACES: &[Place] = &[Place::Term, Place::Term];
        match self {
            Last::Stated => &[Shape {
                places: PLACES,
                mode: Mode::Synth,
                shown: "a e",
            }],
            _ => &[Shape {
                places: PLACES,
                mode: Mode::Check,
                shown: "a e",
            }],
        }
    }
    fn summary(&self) -> &'static str {
        "`e`, or a part of it"
    }
}

/// `value e`: the value of `e`, read back, with the type that `e` states.
struct Value;

impl Tactic for Value {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[&[true]])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let [it, ty] =
            [given.subjects[0].term, given.subjects[0].ty].map(|t| tc.m.eval_in(tc.cx.env, t));
        Ok(Made {
            term: tc.m.quote_at(tc.cx, it, ty),
            ty: Some(ty),
        })
    }
    fn shapes(&self) -> &'static [Shape] {
        Same.shapes()
    }
    fn summary(&self) -> &'static str {
        "the value of `e`"
    }
}

/// `fits L`: the first entry of `L` that `tc.check` takes at the goal; `spelled L` asks by spelling, after `fits` was broken off and has then asked;
/// `cut L` is `fits L` after work by spelling that was broken off.
enum Fits {
    Plain,
    Spelled,
    Cut,
}

impl Tactic for Fits {
    fn runs(&self) -> Option<Runs> {
        First.runs()
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let mut all = Vec::new();
        for entry in given.list.iter().flatten() {
            if let v::Is::Term(it) = &entry.is {
                let it = tc.opened(it);
                tc.dropped(entry.text, it.term, it.ty);
                all.push(it.term);
            }
        }
        let first =
            |tc: &mut v::Tc| (all.iter()).position(|&t| tc.check(tc.cx, t, tc.goal).is_ok());
        let endless = |tc: &mut v::Tc| loop {
            tc.m.meter.tick(1);
        };
        let found = match self {
            Fits::Plain => first(tc),
            Fits::Spelled => match tc.within(0, first) {
                None => first(tc).and(tc.by_spelling(first)),
                Some(_) => None,
            },
            Fits::Cut => (tc.within(10, |tc| tc.by_spelling(endless))).or_else(|| first(tc)),
        };
        let k = found.ok_or_else(|| No::in_words(tc.at, "no entry fits"))?;
        tc.note(tc.at, "entry {k}", vec![("k", Part::Number(k as i128))]);
        Ok(Made::of(all[k]))
    }
    fn shapes(&self) -> &'static [Shape] {
        First.shapes()
    }
    fn summary(&self) -> &'static str {
        "the first entry of `L` that checks"
    }
}

struct Host;

impl Plugin for Host {
    fn root(&self) -> &str {
        "Host"
    }
    fn describe(&self) -> String {
        "a plug-in whose tactics take the handle apart".into()
    }
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
        Some(antt_elab::session::Child::among(["Host.Tactics"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Host.Tactics" => Ok(PluginModule {
                built: None,
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("no module {name}")),
        }
    }
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
        let named = |name: &str, code: Arc<dyn Tactic>| NamedTactic {
            name: name.into(),
            code,
        };
        match name {
            "Host.Tactics" => vec![
                named("first", Arc::new(First)),
                named("via", Arc::new(Via)),
                named("assumption", Arc::new(Assumption)),
                named("same", Arc::new(Same)),
                named("function", Arc::new(Function)),
                named("like", Arc::new(Like)),
                named("orelse", Arc::new(OrElse)),
                named("pick", Arc::new(Pick(true))),
                named("never", Arc::new(Pick(false))),
                named("leave", Arc::new(Leave)),
                named("stated", Arc::new(Last::Stated)),
                named("bare", Arc::new(Last::Bare)),
                named("twice", Arc::new(Last::Twice)),
                named("value", Arc::new(Value)),
                named("fits", Arc::new(Fits::Plain)),
                named("spelled", Arc::new(Fits::Spelled)),
                named("cut", Arc::new(Fits::Cut)),
                named("then_assumption", Arc::new(Then(v::ours::assumption))),
                named("then_search", Arc::new(Then(v::ours::search))),
            ],
            _ => Vec::new(),
        }
    }
    fn build(
        &self,
        _: &Bracket<'_>,
        _: &mut Scope<'_, '_, '_>,
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
        unreachable!("it exports no syntax")
    }
    fn format(
        &self,
        _: &Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
    ) -> Result<String, antt_elab::plugin::Refusal> {
        unreachable!("it exports no syntax")
    }
}

const PRE: &str = "\
from Host.Tactics use first, via, assumption, same, function, pick, never, orelse, like, leave, stated, bare, twice, value

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

one : ℕ
one = suc zero

yes : Bool
yes = true

";

fn check(decls: &str) -> Checked {
    let entry = format!("{PRE}{decls}");
    antt_terms::with_large_stack(move |stack| {
        let plugins = Plugins::new(vec![Arc::new(Host)]).expect("one plug-in");
        // (the plug-in's one module is an empty text, which it does not build)
        let texts = Map::from_iter([("Host.Tactics".to_string(), String::new())]);
        let mut resolve = WithPlugins::new(Box::new(MemoryModules(texts)), plugins)
            .expect("each root is a library");
        check_with(&entry, "M", &mut resolve, CheckOptions::on(stack))
    })
}

/// The first error; empty if all is admitted.
fn said(c: &Checked) -> String {
    if let Some(e) = &c.stopped {
        return e.message.finding();
    }
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
        .find_map(|d| d.errors.first())
        .map_or(String::new(), |e| e.message.finding())
}

fn first_error(c: &Checked) -> &ElabError {
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
        .find_map(|d| d.errors.first())
        .expect("something is refused")
}

/// What a HOST does with a tactic's failure: whose it is; what sort, without knowing the tactic; the typed enum, if it knows the tactic; the fields by name, if it does not.
fn explained(c: &Checked) {
    let error = first_error(c);
    // (first: the matter still says what the error means, and the words say no more than the data)
    assert!(!error.reclassed());
    assert_eq!(error.message.since(), antt_elab::message::Since::Whole);
    assert!(error.message.added().is_empty());
    let by = (error.message.matter())
        .and_then(Matter::by_a_tactic)
        .expect("a tactic's own finding");
    assert_eq!(by.tactic().map(|t| t.spelled()), Some("first"));
    assert_eq!(by.class(), Class::NothingFound);
    assert_eq!(by.finding().code(), "first-no-entry-fits");
    let Some(Failure::NoEntryFits { goal, tried }) = by.as_a::<Failure>() else {
        panic!("{by:?}")
    };
    assert_eq!(&*goal.print(), "ℕ → ℕ");
    let rows: Vec<(Option<&str>, String)> = (tried.iter())
        .map(|t| (t.written.text(), t.its_type.print().into_text()))
        .collect();
    assert_eq!(
        rows,
        [
            (Some("yes"), "Bool".to_string()),
            (Some("one"), "ℕ".to_string())
        ]
    );
    // a stranger's: each field by its name
    let mut fields = Vec::new();
    by.finding().fields(&mut |name, datum| {
        fields.push((
            name,
            match datum.data() {
                Data::Term(term) => term.print().into_text(),
                // (a row is a struct: its own fields by name, in their turn)
                Data::Many(rows) => (rows.iter())
                    .map(|row| match row.data() {
                        Data::Shaped(row) => {
                            let mut names = Vec::new();
                            row.fields(&mut |name, _| names.push(name));
                            names.join("+")
                        }
                        _ => "no struct".to_string(),
                    })
                    .collect::<Vec<_>>()
                    .join(", "),
                _ => "something else".to_string(),
            },
        ));
    });
    assert_eq!(
        fields,
        [
            ("goal", "ℕ → ℕ".to_string()),
            (
                "tried",
                "written+read_as+its_type, written+read_as+its_type".to_string()
            )
        ]
    );
}

#[test]
fn it_reads_declarations_asks_the_kernel_and_tells() {
    let c = check("x : ℕ\nx = first (yes, one)\n");
    assert_eq!(said(&c), "");
    let notes: Vec<&str> = (c.decls.iter())
        .flat_map(|d| d.notes.iter().map(|n| n.1.as_str()))
        .collect();
    assert_eq!(notes[0], "`first` took `one`");
    assert!(
        notes[1].starts_with("`first` has chosen a term"),
        "{notes:?}"
    );
    // an entry that is a term
    assert_eq!(said(&check("f : ℕ → ℕ\nf n = first (yes, n)\n")), "");
    // its own refusal shows a term
    assert_eq!(
        said(&check("x : ℕ → ℕ\nx = first (yes, one)\n")),
        "`first`: no entry has the type `ℕ → ℕ`"
    );
    // …and a host reads it as data
    explained(&check("x : ℕ → ℕ\nx = first (yes, one)\n"));
    // its other refusal, which has no field: a list of which nothing can be tried (`idl` has a level parameter)
    let nothing = check("idl {ℓ} : (A : Type ℓ) → A → A\nidl A a = a\n\nx : ℕ\nx = first idl\n");
    let by = (first_error(&nothing).message.matter())
        .and_then(Matter::by_a_tactic)
        .expect("a tactic's own finding");
    assert_eq!(by.class(), Class::CallIllFormed);
    assert!(matches!(by.as_a(), Some(Failure::NothingToTry)), "{by:?}");
    assert_eq!(said(&nothing), "`first`: no entry of the list can be tried");
    // an entry whose type holds an unknown that nothing decides
    let open = check("idn : (A : Type 0) → A → A\nidn A a = a\n\nx : ℕ\nx = first (idn _, one)\n");
    let unnumbered = |said: String| said.replace(|c: char| c.is_ascii_digit(), "");
    assert_eq!(
        unnumbered(said(&open)),
        "`first` cannot try `idn _` yet: this entry is not yet determined — it mentions ? (`_`)"
    );
    let error = first_error(&open);
    // (the error still names the unknown that it waits for: that is what lets such a call wait)
    assert!(error.undetermined().is_some());
    let by = (error.message.matter())
        .and_then(Matter::by_a_tactic)
        .expect("a tactic's own finding");
    assert_eq!(
        (by.tactic().map(|t| t.spelled()), by.class()),
        (Some("first"), Class::NotDeterminedYet)
    );
    let Some(Failure::EntryNotDetermined { entry, refusal }) = by.as_a() else {
        panic!("{by:?}")
    };
    assert_eq!(entry.text(), Some("idn _"));
    assert_eq!(
        unnumbered(refusal.message().finding()),
        "this entry is not yet determined — it mentions ? (`_`)"
    );
    // the elaborator's refusal of an entry comes through
    assert!(!said(&check("x : ℕ\nx = first (suc true, one)\n")).is_empty());
}

#[test]
fn it_is_given_the_members_of_a_set() {
    let set = "ruleset Mine = (yes, one)\n\n";
    assert_eq!(said(&check(&format!("{set}x : ℕ\nx = first Mine\n"))), "");
}

#[test]
fn it_walks_the_context() {
    assert_eq!(said(&check("f : ℕ → Bool → ℕ\nf n b = assumption\n")), "");
    assert_eq!(
        said(&check("g : Bool → ℕ\ng b = assumption\n")),
        "`assumption`: no variable has the goal's type"
    );
}

const EMPTY: &str = "of : (F : ¬ ℕ → Type 0) (h : ¬ ℕ) → F h → ℕ → ℕ → ℕ\nof F h x m n = m\n\n";

fn notes(c: &Checked) -> Vec<&str> {
    Vec::from_iter((c.decls.iter()).flat_map(|d| d.notes.iter().map(|n| n.1.as_str())))
}

/// What is typed because any two proofs of a negation are equal is typed to `check`, `infer` and `sort`, but in `by_spelling`.
#[test]
fn it_types_by_the_kernels_rule_unless_it_asks_by_spelling() {
    for (tactic, took) in [
        ("first", "`first` took `of F k x one one`"),
        ("Host.Tactics.fits", "entry 0"),
        ("Host.Tactics.spelled", "entry 1"),
        ("Host.Tactics.cut", "entry 0"),
    ] {
        let c = check(&format!(
            "{EMPTY}t : (F : ¬ ℕ → Type 0) (h k : ¬ ℕ) → F h → ℕ\nt F h k x = {tactic} (of F k x one one, suc one)\n"
        ));
        assert_eq!((&*said(&c), notes(&c)[0]), ("", took));
    }
}

/// antt's own tactics type by spelling, also in a row, and say so; `assumption` tries that equation last.
#[test]
fn antts_tactics_type_by_spelling() {
    for (body, told) in [
        ("simp e", true),
        ("cc", true),
        ("first_of (cc, simp e)", true),
        ("Prim.assumption", false),
    ] {
        let c = check(&format!(
            "{EMPTY}t : (F : ¬ ℕ → Type 0) (h k : ¬ ℕ) (x : F h) (g : ℕ → ℕ → ℕ) (a b : ℕ) → Path ℕ a b → Path ℕ (g a (of F k x one one)) (g b (of F k x one one))\nt F h k x g a b e = {body}\n"
        ));
        let no = said(&c);
        let tells = no.contains("are equal (also in the law fields of a record), which");
        assert_eq!((c.accepted(), tells), (false, told), "{body}: {no}");
    }
}

/// The binders that `cc` has entered are no hypotheses of what is called after it.
#[test]
fn it_goes_on_after_a_no_of_cc() {
    for then in ["then_assumption", "then_search"] {
        let text = format!("t : (A : Type 0) → A → A\nt = Host.Tactics.{then}\n");
        assert_eq!(said(&check(&text)), "", "{then}");
    }
}

#[test]
fn it_makes_an_unknown_and_solves_it() {
    assert_eq!(said(&check("x : ℕ\nx = via (suc zero)\n")), "");
}

/// A finding may hold the clause on the unknowns that a shown value has, or the unknown that a type is. The error then names where each was introduced, and it is about an unknown that is open.
#[test]
fn it_tells_of_unknowns_as_data() {
    const ANY: &str = "any : (A : Type 0) → ℕ → A → A\nany A n a = a\n\n";
    let told = |term: &str| {
        let c = check(&format!(
            "{ANY}x : (f : (A : Type 0) → A) → ℕ\nx f = let y = function {term} in zero\n"
        ));
        let e = (c.decls.iter().flat_map(|d| &d.errors)).next()?;
        let by = e.message.matter().and_then(Matter::by_a_tactic);
        let code = by.map(|by| by.finding().code());
        let about = e.undetermined().is_some();
        Some((code, e.message.to_string(), e.related.len(), about))
    };
    assert_eq!(told("(any ℕ)"), None);
    assert_eq!(
        told("(f (ℕ × _))"),
        Some((
            Some("function-of-another-type"),
            "write the `_` at 20:32, which no tactic chooses; `function`: this has the type `(x : ℕ) × ?0 f x` — here `?0` is the `_` written at 20:32".into(),
            1,
            true
        ))
    );
    assert_eq!(
        told("(f _)"),
        Some((
            Some("function-of-an-unknown-type"),
            "`function`: the type of this is not known yet — it depends on ?0 (`_`); replace the `_` at 20:27 with the term it stands for, or state it".into(),
            1,
            true
        ))
    );
}

/// A call whose shape states its own type may stand where a type is read: in a signature, and at a binder.
#[test]
fn a_call_that_states_its_type_may_stand_where_a_type_is_read() {
    assert_eq!(said(&check("x : same ℕ\nx = suc zero\n")), "");
    assert_eq!(
        said(&check("f : (n : same ℕ) → same Bool\nf n = true\n")),
        ""
    );
    assert!(!said(&check("x : same zero\nx = zero\n")).is_empty());
}

/// The list of a call that reads on demand is read also where `first_of` does not make the call, or goes past it.
#[test]
fn a_list_that_is_read_on_demand_is_read_in_any_case() {
    for (call, accepted) in [
        ("pick (suc n)", true),
        ("first_of (assumption, pick (suc n))", true),
        ("first_of (assumption, pick (suc ?))", false),
        ("first_of (assumption, pick (suc true))", false),
        ("first_of (never (suc n), assumption)", true),
        ("first_of (never (suc ?), assumption)", false),
        ("first_of (never (suc true), assumption)", false),
        (
            "first_of (assumption, first (suc (never (suc true))))",
            false,
        ),
        ("first_of (assumption, first (suc (never (suc ?))))", false),
        ("pick (suc n, suc true)", false),
        ("pick (suc n, suc ?)", false),
    ] {
        let c = check(&format!("f : ℕ → ℕ\nf n = {call}\n"));
        assert_eq!(c.accepted(), accepted, "{call}: {}", said(&c));
    }
}

/// A call that has its text checked, or tries it, waits for what later text decides.
#[test]
fn it_waits_for_what_later_text_decides() {
    for text in [
        "f : ℕ → ℕ\nf n = via (let y : ℕ = _ in let q : Id ℕ y n = refl in y)",
        "f : ℕ → ℕ\nf n = pick (let y : ℕ = _ in let q : Id ℕ y n = refl in y)",
        "f : ℕ → ℕ\nf n = let g : _ → ℕ = λ x. via x in g n",
        "f : ℕ → ℕ\nf n = let g : _ → ℕ = λ x. pick (suc x) in g n",
        "f : ℕ → ℕ\nf n = let y : ℕ = _ in let w : ℕ = via (suc y) in let q : Id ℕ y n = refl in w",
        "f : (b : _) → Id ℕ (orelse Prim.assumption zero) zero → Id Bool b b → ℕ\nf b q e = zero",
        "abbrev f : Bool → ℕ\nf n = let y : _ = orelse Prim.assumption zero in suc y",
        "f : Bool → ℕ\nf n = let g : _ → ℕ = λ x. orelse Prim.assumption zero in g n",
        "f : Bool → ℕ\nf n = let g : _ → ℕ = λ x. orelse (suc Prim.assumption) zero in g n",
    ] {
        let c = check(&format!("{text}\n"));
        assert!(c.accepted(), "{text}: {}", said(&c));
    }
}

/// Where nothing but its own text would decide what it goes by, it is refused.
#[test]
fn it_gives_no_term_while_what_it_goes_by_is_open() {
    for text in [
        "f : ℕ → ℕ\nf n = let m : ℕ = _ in via ((λ (q : Id ℕ m n). m) refl)",
        "f : ℕ → ℕ\nf n = let m : ℕ = _ in let k : ℕ = suc m in via ((λ (q : Id ℕ m n). k) refl)",
        "f : ℕ → ℕ\nf n = let m : ℕ = _ in pick ((λ (q : Id ℕ m n). suc m) refl)",
        "data D (n : ℕ) : Type 0 where\n  d : D n\n\ndn : (n : ℕ) → D n\ndn n = d\n\nf : D zero\nf = let n : ℕ = _ in via (dn n)",
        "ap : (A : Type 0) → Id (Type 0) A (ℕ → ℕ) → A → ℕ\nap A e g = zero\n\nf : ℕ\nf = let A : Type 0 = _ in via (ap A refl (λ x. x))",
        "at {ℓ} : Type ℓ → ℕ\nat A = zero\n\nf : ℕ\nf = at (via ℕ)",
        "at {ℓ} : Type ℓ → ℕ\nat A = zero\n\nf : ℕ\nf = at (pick (ℕ → ℕ))",
        "at {ℓ} : (A : Type ℓ) → A → ℕ\nat A a = zero\n\nf : ℕ\nf = at _ (via (suc zero))",
    ] {
        let c = check(&format!("{text}\n"));
        assert!(
            said(&c).contains("not yet determined"),
            "{text}: {}",
            said(&c)
        );
    }
}

/// A last term has the type at which it was asked, whatever the call makes of it.
#[test]
fn a_last_term_is_compared_with_what_was_asked() {
    for (ty, term, accepted) in [
        ("ℕ", "stated n n", true),
        ("ℕ", "bare n n", true),
        ("ℕ × ℕ", "twice p (n, one)", true),
        ("ℕ", "(stated p p).0", true),
        ("Bool", "stated n b", false),
        ("Bool", "bare n b", false),
        ("Bool", "bare n yes", false),
        ("ℕ × ℕ", "twice p (n, b)", false),
        ("ℕ × ℕ", "twice p q", false),
        ("ℕ", "(stated p q).0", false),
        ("ℕ", "(stated p (n, b)).0", false),
    ] {
        let c = check(&format!(
            "f : ℕ → Bool → ℕ × ℕ → ℕ × Bool → {ty}\nf n b p q = {term}\n"
        ));
        assert_eq!(c.accepted(), accepted, "{term}: {}", said(&c));
        assert_eq!(
            said(&c).contains("expected type"),
            !accepted,
            "{term}: {}",
            said(&c)
        );
    }
}

/// What is applied to a term that a call gives with its type is compared with that type.
#[test]
fn a_term_that_is_given_with_its_type_stands_under_it() {
    for head in [
        "(value (let w : (ℕ → ℕ) × ℕ = (λ _. zero, zero) in w)).0",
        "(value (let w : ℕ → ℕ = λ _. zero in w))",
        "(value (let w : (i : 𝕀) → ℕ → ℕ = λ i _. zero in w)) 0",
        "(value (value (let w : (ℕ → ℕ) × ℕ = (λ _. zero, zero) in w)).0)",
    ] {
        for around in ["◌", "unfold one in ◌", "h\n  where\n    h : ℕ\n    h = ◌"] {
            for (arg, accepted) in [("n", true), ("b", false)] {
                let body = around.replace('◌', &format!("{head} {arg}"));
                let c = check(&format!("f : ℕ → Bool → ℕ\nf n b = {body}\n"));
                assert_eq!(c.accepted(), accepted, "{body}: {}", said(&c));
            }
        }
    }
}

/// A row goes past a call that is refused in the text of a call that reads on demand, and all that text is read.
#[test]
fn a_row_goes_past_a_refusal_in_what_is_read_on_demand() {
    let pre = "k : ℕ → ℕ\nk n = n\n\nby : Path ℕ zero (suc zero) → ℕ\nby p = zero\n\nat : (m : ℕ) → Path ℕ m m → ℕ\nat m p = m\n\n";
    for (call, accepted) in [
        (
            "first_of (search only (k (via Prim.assumption)), first one)",
            true,
        ),
        (
            "first_of (search only (k (via (k Prim.assumption))), first one)",
            true,
        ),
        (
            "first_of (search only (k (pick (k Prim.assumption))), first one)",
            true,
        ),
        (
            "first_of (search only (k (via (at Prim.assumption true))), first one)",
            false,
        ),
        (
            "first_of (search only (k (pick (k Prim.assumption, suc true))), first one)",
            false,
        ),
        ("first_of (never (by cc), first one)", true),
        ("first_of (never (at _), first one)", true),
        ("first_of (never (by cc, suc true), first one)", false),
        ("first_of (pick (by cc), first one)", true),
        ("first_of (pick (by cc, suc true), first one)", false),
        ("first_of (pick (at (by cc) true), first one)", false),
        ("first_of (first one, never (by cc))", true),
        (
            "first_of (first one, search only (first_of (never (suc true), cc)))",
            false,
        ),
        (
            "first_of (search only (by cc, k (first_of (never (suc true), first one))), first one)",
            false,
        ),
        (
            "first_of (search only (by cc, k (first_of (never (suc one), first one))), first one)",
            true,
        ),
        ("first_of (pick (by cc), cc)", false),
    ] {
        let c = check(&format!("{pre}x : ℕ\nx = {call}\n"));
        assert_eq!(c.accepted(), accepted, "{call}: {}", said(&c));
        assert!(!said(&c).contains("internal"), "{call}: {}", said(&c));
    }
}

/// In a signature the term that is tried decides nothing around it.
#[test]
fn a_try_in_a_signature_waits_for_its_goal() {
    let pre = "data V : ℕ → Type 0 where\n  v : (n : ℕ) → V n\n\nk : ⊥ → V zero\nk e = v zero\n\nabbrev ix : {n : ℕ} → V n → ℕ\nix {n} x = n\n\n";
    for (text, accepted) in [
        (
            "st : Id ℕ (ix (orelse (k Prim.assumption) (v one))) one\nst = refl",
            false,
        ),
        (
            "st : (e : ⊥) → Id ℕ (ix (orelse (k Prim.assumption) (v one))) zero\nst e = refl",
            false,
        ),
        (
            "abbrev st : ⊥ → ℕ\nst e = ix (orelse (k Prim.assumption) (v one))",
            false,
        ),
        (
            "st : (e : ⊥) → Id ℕ (ix {n = zero} (orelse (k Prim.assumption) (v zero))) zero\nst e = refl",
            true,
        ),
        (
            "st : Id ℕ (ix {n = zero} (orelse (k Prim.assumption) (v zero))) zero\nst = refl",
            true,
        ),
    ] {
        let c = check(&format!("{pre}{text}\n"));
        assert_eq!(c.accepted(), accepted, "{text}: {}", said(&c));
    }
}

/// A text that is checked at a type of the tactic's choosing decides nothing outside the call.
#[test]
fn a_type_of_its_choosing_decides_nothing_outside() {
    let pre = "data P (n : ℕ) : Type 0 where\n  p : P n\n\nabbrev ix : {n : ℕ} → (P n → ℕ) → ℕ\nix {n} k = n\n\nthe_n : ℕ → ℕ\nthe_n n = n\n\n";
    for (text, accepted) in [
        (
            "f : P one → ℕ → ℕ\nf a b = ix (λ v. (λ (c : P one) (d : ℕ). the_n (like v)) a b)",
            false,
        ),
        (
            "f : P one → ℕ → ℕ\nf a b = ix {n = one} (λ v. (λ (c : P one) (d : ℕ). the_n (like v)) a b)",
            true,
        ),
        ("f : P one → ℕ → ℕ\nf a b = like p", true),
        (
            "f : P one → ℕ\nf a = ix (λ v. let w : P one = via v in zero)",
            false,
        ),
    ] {
        let c = check(&format!("{pre}{text}\n"));
        assert_eq!(c.accepted(), accepted, "{text}: {}", said(&c));
    }
}

/// A hole in a text that it has checked is shown at the type that it was checked against.
#[test]
fn a_hole_in_what_it_has_checked_is_a_hole() {
    for (call, status) in [
        ("via ?", Status::HasHoles),
        ("via (suc ?)", Status::HasHoles),
        ("pick (suc ?, suc n)", Status::HasHoles),
        ("pick (suc ?, suc true)", Status::Rejected),
        ("first_of (pick (suc ?), assumption)", Status::HasHoles),
        ("suc (via (via ?))", Status::HasHoles),
        ("let m : ℕ = via ? in via m", Status::HasHoles),
        ("via (suc (true ?))", Status::Rejected),
    ] {
        let c = check(&format!("f : ℕ → ℕ\nf n = {call}\n"));
        let f = c.decls.last().expect("f");
        assert_eq!(f.status, status, "{call}: {}", said(&c));
        assert!(
            !c.accepted() && !said(&c).contains("internal"),
            "{call}: {}",
            said(&c)
        );
    }
}

/// A block whose one hole is in reserve, and is not read, is a finished block.
#[test]
fn a_hole_in_reserve_makes_no_sketch_of_a_block() {
    for call in ["od n", "ev n"] {
        let block = |body: &str| {
            let text = format!(
                "mutual\n  ev : ℕ → ℕ\n  ev zero = one\n  ev (suc n) = {call}\n\n  od : ℕ → ℕ\n  od n = {body}\n"
            );
            said(&check(&text))
        };
        assert_eq!(block("orelse one ?"), block("one"), "{call}");
    }
}

/// A hole in a term in reserve that is never read is spared in a body, but in no type there and in no entry.
#[test]
fn a_hole_in_reserve_is_shown_in_a_type_and_in_an_entry() {
    let (spared, shown) = (Status::Admitted, Status::HasHoles);
    for (ty, body, status) in [
        ("ℕ", "orelse one ?", spared),
        ("ℕ", "let k = suc (orelse one ?) in k", spared),
        (
            "ℕ",
            "let T = Id ℕ one one in let x : T = refl in orelse one ?",
            spared,
        ),
        ("(ℕ → ℕ) → ℕ", "λ g. let k = g (orelse one ?) in k", spared),
        ("ℕ", "leave (zero, suc true)", spared),
        ("ℕ", "orelse (leave (zero, one)) ?", spared),
        ("ℕ", "leave (zero, suc ?)", shown),
        ("ℕ", "orelse (leave (zero, suc ?)) one", shown),
        ("ℕ", "first_of (leave (zero), leave (zero, suc ?))", shown),
        ("ℕ", "let x : Id ℕ (orelse one ?) one = refl in one", shown),
        (
            "ℕ",
            "let g = λ (x : Id ℕ (orelse one ?) one). one in g refl",
            shown,
        ),
        (
            "ℕ",
            "(elim yes as (λ _. Id ℕ (orelse one ?) one → ℕ) [ true ↦ λ _. one | false ↦ λ _. one ]) refl",
            shown,
        ),
        (
            "ℕ",
            "let T = Id ℕ (orelse one ?) one in let x : T = refl in one",
            shown,
        ),
        (
            "ℕ",
            "let F = Id ℕ (orelse one ?) in let x : F one = refl in one",
            shown,
        ),
        (
            "(ℕ → Type 0) → ℕ",
            "λ F. let T = F (orelse one ?) in one",
            shown,
        ),
        ("Type 0", "Id ℕ (orelse one ?) one", shown),
        ("Type 0", "orelse ℕ ?", shown),
        ("ℕ → Type 0", "Id ℕ (orelse one ?)", shown),
        ("ℕ → Type 0", "λ n. Id ℕ (orelse one ?) n", shown),
    ] {
        let c = check(&format!("abbrev f : {ty}\nf = {body}\n"));
        assert_eq!(
            c.decls.last().map(|d| d.status),
            Some(status),
            "{body}: {}",
            said(&c)
        );
    }
}

/// A fault that stands past a refused call of an entry is no reason to go on.
#[test]
fn a_fault_past_a_refused_call_stands() {
    let pre = "k : ℕ → ℕ → ℕ\nk _ _ = zero\n\n";
    for (goal, call) in [
        (
            "ℕ",
            "first_of (pick (k (never (one)) (f B)), pick (f zero))",
        ),
        (
            "ℕ → ℕ",
            "first_of (pick (λ x. let q : ℕ = never (one) in f B), pick (f))",
        ),
        (
            "ℕ × ℕ",
            "first_of (pick (let q = one in (never (one), f B)), pick (let q = one in (zero, zero)))",
        ),
    ] {
        for (argument, accepted) in [("b", false), ("one", true)] {
            let call = call.replace('B', argument);
            let c = check(&format!(
                "{pre}t : (f : ℕ → ℕ) (b : Bool) → {goal}\nt f b = {call}\n"
            ));
            assert_eq!(c.accepted(), accepted, "{call}: {}", said(&c));
        }
    }
}

/// A term that is tried and undone is read as far as the call that found nothing; the lists of a call that is tried are read whole.
#[test]
fn a_term_that_is_undone_is_read_up_to_the_call_that_found_nothing() {
    let pre = "k : (a b : ℕ) → Id ℕ a b → ℕ\nk a b e = a\n\nkp : (a b : ℕ) → Id ℕ a b → Path ℕ a a\nkp a b e = λ i. a\n\ntwo : ℕ → ℕ → ℕ\ntwo a b = a\n\nsnd : {A B : Type 0} → A → B → B\nsnd a b = b\n\nabbrev T : Bool → Type 0\nT true = ℕ → ℕ\nT false = ℕ\n\nby : (b : Bool) → T b → ℕ\nby b t = zero\n\ndata V : ℕ → Type 0 where\n  v : (n : ℕ) → V n\n\nw : ⊥ → V zero\nw e = v zero\n\nabbrev ix : {n : ℕ} → V n → ℕ\nix {n} x = n\n\n";
    let mut wrong = Vec::new();
    for (call, accepted) in [
        (
            "orelse (search only (k n zero (search only yes), suc true)) n",
            false,
        ),
        (
            "orelse (search only (k n zero (search only yes), suc n)) n",
            true,
        ),
        (
            "orelse (suc (search only (k n zero (search only yes), suc true))) n",
            true,
        ),
        (
            "orelse (suc (search only (k n zero (search only yes), suc n))) n",
            true,
        ),
        ("orelse (two (search only yes) (suc true)) n", true),
        ("orelse (two (search only yes) (suc n)) n", true),
        ("orelse (two (suc true) (search only yes)) n", false),
        ("orelse (let a : ℕ = search only yes in suc true) n", true),
        ("orelse (let a : ℕ = search only yes in suc a) n", true),
        (
            "orelse (elim n [ zero ↦ search only yes | suc m ↦ true ]) n",
            true,
        ),
        (
            "orelse (elim n [ zero ↦ search only yes | suc m ↦ m ]) n",
            true,
        ),
        ("orelse (by (search only one) (λ x. x)) n", true),
        ("orelse (two (search only yes) _) n", true),
        ("orelse (two (search only yes) (search only yes)) n", true),
        (
            "orelse (two (search only yes) (orelse (two (search only yes) (suc true)) n)) n",
            true,
        ),
        ("orelse (two (search only yes) (via (suc true))) n", true),
        ("orelse (rw (k n) (suc true)) n", false),
        ("orelse (two (by _ n) (search only yes)) n", false),
        (
            "orelse (two (let y : Type (_ ⊔ 1) = ℕ in n) (search only yes)) n",
            false,
        ),
        (
            "first_of (assumption, search only (by _ (orelse (hlevel only) ?)))",
            false,
        ),
        (
            "first_of (assumption, search only (by _ (orelse (hlevel only) (n n))))",
            false,
        ),
        (
            "first_of (assumption, cc only (by _ (orelse (first_of (hlevel, cc)) (suc true))))",
            false,
        ),
        (
            "first_of (search only (by _ (orelse (hlevel only) ?)), assumption)",
            false,
        ),
        ("orelse (snd (via (suc true)) (search only yes)) n", false),
        ("orelse (snd (via true) (search only yes)) n", false),
        ("orelse (snd (same (suc true)) (search only yes)) n", false),
        (
            "orelse (snd (snd (via one) (suc true)) (search only yes)) n",
            false,
        ),
        ("orelse (snd (suc (via true)) (search only yes)) n", false),
        ("orelse (snd (suc (via one)) (search only yes)) n", true),
        (
            "orelse (let a : Id ℕ n zero = search only yes in let b : ℕ = search in b) n",
            true,
        ),
        (
            "orelse (let a : Id ℕ n zero = search only yes in let b : ℕ = search in suc true) n",
            true,
        ),
        (
            "orelse (two (unfold one in one) (search only yes)) n",
            false,
        ),
        (
            "orelse (two (unfold one in true) (search only yes)) n",
            false,
        ),
        (
            "orelse (two (search only yes) (unfold one in true)) n",
            true,
        ),
        (
            "let m : ℕ = _ in let y : ℕ = orelse (two (unfold one in one) (search only yes)) n in let e : Id ℕ m n = refl in y",
            false,
        ),
        (
            "let m : ℕ = _ in let y : ℕ = orelse (two (search only yes) (via (k m n refl))) n in m",
            false,
        ),
        (
            "orelse (two zero (search only (k n zero (search only yes), suc true))) n",
            true,
        ),
        (
            "orelse (two n (rw (kp n zero (search only yes), suc true) n)) n",
            true,
        ),
        (
            "orelse (two n (rw (kp n zero (search only yes), suc n) n)) n",
            true,
        ),
        ("suc (ix (orelse (w Prim.assumption) (v one)))", false),
        (
            "first_of (search only (suc (orelse (two (search only yes) (suc true)) n)), assumption)",
            true,
        ),
        (
            "first_of (assumption, search only (suc (orelse (two (search only yes) (suc true)) n)))",
            true,
        ),
        (
            "first_of (assumption, search only (suc (orelse (two (search only yes) (suc n)) n)))",
            true,
        ),
    ] {
        let c = check(&format!("{pre}f : ℕ → ℕ\nf n = {call}\n"));
        if c.accepted() != accepted || said(&c).contains("internal") {
            wrong.push(format!("{call}: {}", said(&c)));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Which term stands does not turn on when a blank is told.
#[test]
fn a_blank_that_is_told_later_does_not_move_the_branch() {
    let pre = "l2 : Path ℕ zero one → Path ℕ zero zero\nl2 a = λ i. zero\n\nat : {A : Type 0} → (A → ℕ) → A → ℕ\nat g a = g a\n\n";
    let row = "first_of (cc (l2 cc), Prim.assumption only x)";
    let mut wrong = Vec::new();
    for body in [
        format!("orelse (let g : _ → ℕ = λ y. {row} in g true) zero"),
        format!("orelse (let g : Bool → ℕ = λ y. {row} in g true) zero"),
        "orelse ((λ (y : _). suc zero) true) zero".to_string(),
        format!("orelse (at (λ y. {row}) true) zero"),
        format!(
            "orelse (let y : Bool = _ in let r : ℕ = {row} in let q : Id Bool y true = refl in r) zero"
        ),
        format!(
            "let y : Bool = _ in let r : ℕ = orelse ({row}) zero in let q : Id Bool y true = refl in r"
        ),
        format!(
            "let y : Bool = _ in let r : ℕ = orelse (let s : ℕ = {row} in s) zero in let q : Id Bool y true = refl in r"
        ),
        format!("at (λ y. orelse (let s : ℕ = {row} in s) zero) true"),
        "orelse (let g : _ → ℕ = λ y. Prim.assumption in g true) zero".into(),
        "orelse (let g : _ → ℕ = λ y. search in g true) zero".into(),
        "orelse (at (λ y. first_of (search only (l2 cc), Prim.assumption)) true) zero".into(),
        format!("orelse (orelse (let g : _ → ℕ = λ y. {row} in g true) zero) zero"),
    ] {
        let t = format!("{pre}t : ℕ → ℕ\nt x = {body}\n\n");
        let zero = check(&format!(
            "{t}p : (x : ℕ) → Id ℕ (t x) zero\nunfolding t at\np x = refl\n"
        ));
        let alone = check(&t);
        if zero.accepted() || !alone.accepted() {
            wrong.push(format!("{body}: {} {}", zero.accepted(), said(&alone)));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// What has stopped a row or a term with a reserve stops what is around it.
#[test]
fn what_has_stopped_inside_is_not_gone_past_outside() {
    let pre = "two : ℕ → ℕ → ℕ\ntwo a b = a\n\ntell : (x : ℕ) → Id ℕ x zero → ℕ\ntell x e = zero\n\nkz : ℕ → (a : ℕ) → Id ℕ a zero → Bool\nkz n a e = true\n\ndata P (n : ℕ) : Type 0 where\n  mkP : P n\n\n";
    for inner in [
        "let r : ℕ = first_of (search only (kz (search only yes) x refl), search only one) in let e : Id ℕ x zero = refl in r",
        "orelse (two (tell x refl) (search only yes)) one",
        "let h : P x = mkP in orelse (two (tell x refl) (Prim.assumption only h)) one",
    ] {
        let text = |x| format!("{pre}t : ℕ → ℕ\nt n = orelse (let x : ℕ = {x} in {inner}) n\n");
        assert!(check(&text("zero")).accepted(), "{inner}");
        assert!(!check(&text("_")).accepted(), "{inner}");
    }
}

/// A hole in reserve is not spared beside a call that gave no term in a row's lists, nor in a recursive call however it is written.
#[test]
fn a_hole_in_reserve_is_not_spared_past_a_refused_entry() {
    let pre = "data Void : Type 0 where\n\napp : (ℕ → ℕ) → ℕ\napp f = f zero\n\n";
    let row = |ty| {
        format!("first_of (search only zero, search only (let y : {ty} = Prim.assumption in zero))")
    };
    let plus = "infixl 6 ◌⊕◌\n◌⊕◌ : ℕ × ℕ → ℕ → ℕ\n(k , zero) ⊕ m = m\n(k , suc n) ⊕ m = app ((orelse k ELSE , n) ⊕◌)";
    for text in [
        format!("t : ℕ\nt = orelse ({}) ELSE", row("Void")),
        format!("t : ℕ\nt = orelse (suc ({})) ELSE", row("Void")),
        format!("t : ℕ\nt = orelse (suc ({})) ELSE", row("_")),
        "g : ℕ → ℕ → ℕ\ng zero m = m\ng (suc n) m = (g n) (orelse m ELSE)".to_string(),
        plus.to_string(),
    ] {
        let c = |it| check(&format!("{pre}{}\n", text.replace("ELSE", it)));
        assert!(c("zero").accepted(), "{text}");
        let holed = c("?");
        assert!(
            !holed.accepted() && !said(&holed).contains("internal"),
            "{text}: {}",
            said(&holed)
        );
    }
}

/// An entry that goes into no term is put to the kernel over the levels that it leaves open.
#[test]
fn an_entry_is_asked_about_over_its_levels() {
    let pre = "data L {ℓ} : Type ℓ where\n  c : L\n\nhl {ℓ} : L {ℓ} → ℕ\nhl a = zero\n\nup {a (b ≥ a + 1)} : L {a} → L {b} → ℕ\nup x y = zero\n\nidl {ℓ} : (A : Type ℓ) → A → A\nidl A x = x\n\n";
    for (text, accepted) in [
        (
            "f : ℕ → ℕ\nf n = first_of (assumption, search (hl c))",
            true,
        ),
        (
            "f : ℕ → ℕ\nf n = first_of (assumption, search (up c c))",
            true,
        ),
        (
            "f {κ} : L {κ} → ℕ → ℕ\nf x n = first_of (assumption, search (up x c, hl c))",
            true,
        ),
        ("f : ℕ → ℕ\nf n = Prim.assumption (idl L)", true),
        ("f : ℕ → ℕ\nf n = first_of (never (hl c), assumption)", true),
        (
            "f : ℕ → ℕ\nf n = orelse (suc (search only (idl L))) n",
            true,
        ),
        (
            "f : ℕ → ℕ\nf n = first_of (assumption, search (hl true))",
            false,
        ),
        ("f : ℕ → ℕ\nf n = search only (hl c)", false),
    ] {
        let c = check(&format!("{pre}{text}\n"));
        assert_eq!(c.accepted(), accepted, "{text}: {}", said(&c));
        assert!(!said(&c).contains("internal"), "{text}: {}", said(&c));
    }
}
