// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call of a tactic: its options and the list that it takes.

use super::*;

/// The items of a sequence read so far.
pub(super) struct ReadSoFar {
    pub(super) items: Vec<SeqItem>,
    /// [`fixity::closing_parts`] of the sequence, or of the Σ body being read; computed once. `None`: that reading lacked a fixity
    pub(super) closing: std::cell::OnceCell<Option<Box<[u32]>>>,
    /// What `closing` said of a part before a tactic's name that could take the next item: where the part begins, whether it closes a bracket, and the name's place. The resolved sequence must agree
    pub(super) taken: std::cell::RefCell<Vec<(u32, Option<bool>, Span)>>,
}

impl ReadSoFar {
    pub(super) fn with_room(items: usize) -> ReadSoFar {
        ReadSoFar {
            items: Vec::with_capacity(items),
            closing: Default::default(),
            taken: Default::default(),
        }
    }
}

impl<'a, 't> Scoper<'a, 't> {
    /// A call of a tactic (spec §4.13): its name, written `written`, stands at `head`, and takes the next items of its
    /// sequence, `rest`, by the first of the tactic's shapes that fits ([`crate::tactic::ill_shaped`] says how), place by place. Each
    /// place takes one item, an atom, as the arguments of `coe` are atoms, and what ends the sequence (`rw L λ x. e`) is its last item.
    /// As an argument ([`Self::is_an_argument`]) the name takes nothing.
    /// Never inlined, as [`Self::item_qname`] is not.
    #[inline(never)]
    pub(super) fn tactic_call(
        &mut self,
        tactic: TacticAt,
        written: &str,
        head: Span,
        before: (Option<&ReadSoFar>, usize),
        rest: &mut std::slice::Iter<'a, Item>,
    ) -> SResult<SeqItem> {
        use crate::tactic::{Former, Place, Shape};
        self.calls_read += 1;
        if self.pattern_mode {
            return self.err(head, Plain::NotAPattern);
        }
        self.probe(head)?;
        match Former::of(tactic.shapes) {
            Some(Former::And) => return Ok(SeqItem::Joins(true, head)),
            Some(Former::Or) => return Ok(SeqItem::Joins(false, head)),
            Some(Former::Forall) => return self.no_face_here("∀", head),
            _ => {}
        }
        let mut nothing = [].iter();
        let at_stake = self.could_take(&tactic, rest.as_slice()).then_some(head);
        let rest = match self.is_an_argument(before, rest.as_slice(), at_stake)? {
            // (Where a `*` may lend names, what stands before may be an operator's part. The items after the name are then read by themselves, so that none is left unread.)
            true if let Some(why) = self.names_may_be_lent.clone() => {
                // (the check reads the set's path, so a reading ahead has to)
                _ = self.its_own_set(&tactic, head);
                let unknown = grp!(self).refused(why);
                return Ok(self.operand(unknown, head));
            }
            true => {
                self.among_arguments(&tactic, written, head, rest.as_slice())?;
                &mut nothing
            }
            false => rest,
        };
        let mut words = 0;
        let after = rest.as_slice();
        // The shapes that fit what has been read so far, each with its number, in their order. One is always left, by what
        // held of the shapes when the tactic's row was entered ([`crate::tactic::ill_shaped`], which says how a call is read).
        let mut fitting: Vec<(usize, &Shape)> = tactic.shapes.iter().enumerate().collect();
        let mut args = Vec::new();
        let shape = loop {
            let (k, ahead) = (args.len() + words, rest.as_slice());
            // A word is known once the places before it have been read: by its spelling, bare, and by there being an item
            // for each place of its shape that is still to come. What else is so spelled has no say.
            let is_here = |(_, s): &(usize, &Shape)| match s.places.get(k) {
                Some(Place::Word(w)) => {
                    matches!(ahead.get(..s.places.len() - k), Some([Item::Name(t), then @ ..])
                        if !self.toks.is_escaped(*t) && self.text(*t) == *w && !then.iter().any(|it| self.ends_a_call(it)))
                }
                _ => false,
            };
            match fitting.iter().any(is_here) {
                true => fitting.retain(is_here),
                false => fitting.retain(|(_, s)| !matches!(s.places.get(k), Some(Place::Word(_)))),
            }
            // (of the shapes left, those that go on agree on this place, and at most one ends here)
            let ends_here = (fitting.iter().find(|(_, s)| s.places.len() == k)).map(|(n, _)| *n);
            // (where a shape can end and an option stands, the places end: `search depth 7` has no list)
            if let Some(number) = ends_here
                && self.option_ahead(tactic.options, ahead).is_some()
            {
                break number;
            }
            let goes_on = fitting.iter().find_map(|(_, s)| s.places.get(k));
            let a_word = matches!(goes_on, Some(Place::Word(_)));
            let taken = (ahead.first()).filter(|it| a_word || !self.ends_a_call(it));
            let (Some(place), Some(it)) = (goes_on, taken) else {
                match ends_here {
                    Some(number) => break number,
                    None => {
                        let wants = Self::tactic_wants(written, tactic.shapes, args.len());
                        return self.err(head, wants);
                    }
                }
            };
            rest.next();
            fitting.retain(|(_, s)| s.places.len() > k);
            let next = (it, rest.as_slice().first());
            self.note_an_options_word(&tactic, written, next, ends_here.is_some());
            match place {
                Place::Word(_) => {
                    let to = LeadsTo {
                        site: tactic.site,
                        item: Some(tactic.row),
                    };
                    self.record(self.item_span(it), to, ResKind::Tactic);
                    words += 1;
                }
                Place::Term => args.push(self.tactic_atom(it, rest)?),
                Place::List => args.push(self.tactic_list(it, rest)?),
            }
        };
        // The options: a word and a numeral each, in any order ([`crate::tactic::Opt`]).
        let mut options: Vec<(usize, u64)> = Vec::new();
        // (not one that a bare call before it has too: that is refused as a name)
        while let Some((which, digits)) = self.option_ahead(tactic.options, rest.as_slice())
            && (self.a_word_left_behind.as_ref())
                .is_none_or(|it| it.0 != self.item_span(&rest.as_slice()[0]))
        {
            let (word, numeral) = (rest.next().expect("ahead"), rest.next().expect("ahead"));
            let spelled = tactic.options[which].word;
            // (the word could go on from the call: as a part of an operator, or as an argument of a call that states its type)
            if self.ops_at(before.1).is_part(spelled)
                || tactic.shapes[shape].mode == crate::tactic::Mode::Synth
                    && (self.lookup_local(spelled).is_some()
                        || self.is_refused_here(spelled)
                        || self.lookup_pending(spelled).is_some()
                        || self.lookup_frames(spelled).is_some())
            {
                return self.finds_cold(self.item_span(word), |_| {
                    crate::matter::scope::Finding::OptionOrArgument {
                        tactic: Self::tactic_as_called(written),
                        option: Self::word_of_a_tactic(spelled),
                    }
                });
            }
            if options.iter().any(|(earlier, _)| *earlier == which) {
                return self.finds_cold(self.item_span(word), |_| {
                    crate::matter::scope::Finding::OptionOfATacticTwice {
                        tactic: Self::tactic_as_called(written),
                        option: Self::word_of_a_tactic(spelled),
                    }
                });
            }
            let Ok(n) = digits.parse() else {
                return self.finds_cold(self.item_span(numeral), |_| {
                    crate::matter::scope::Finding::NumberOfAnOptionTooLarge {
                        option: Self::word_of_a_tactic(spelled),
                        most: u64::MAX,
                    }
                });
            };
            let to = LeadsTo {
                site: tactic.site,
                item: Some(tactic.row),
            };
            self.record(self.item_span(word), to, ResKind::Tactic);
            options.push((which, n));
        }
        if let [next, after @ ..] = rest.as_slice() {
            self.note_an_options_word(&tactic, written, (next, after.first()), true);
        }
        // (the call reaches to the last item taken)
        let span = match after.len() - rest.as_slice().len() {
            0 => head,
            taken => head.join(self.item_span(&after[taken - 1])),
        };
        let (g, all) = (grp!(self), "one for each place of its shape");
        let n = match Former::of(tactic.shapes) {
            Some(Former::V) => g.v(args.try_into().expect(all), span),
            Some(Former::Vin) => g.vin(args.try_into().expect(all), span),
            Some(Former::Vproj) => g.vproj(args.try_into().expect(all), span),
            Some(Former::InS) => g.in_s(args.pop().expect(all), span),
            Some(Former::OutS) => g.out_s(args.pop().expect(all), span),
            Some(Former::And | Former::Or | Former::Forall) => unreachable!("read above"),
            None => g.tactic_with(tactic.row, shape, head, args, options, span),
        };
        let n = self.with_its_own_set(n, &tactic, head);
        Ok(self.operand(n, span))
    }

    /// `call`, with [`Self::its_own_set`].
    pub(super) fn with_its_own_set(&mut self, call: Node, tactic: &TacticAt, at: Span) -> Node {
        match self.its_own_set(tactic, at) {
            Some(set) => grp!(self).with_its_own_set(call, set, at),
            None => call,
        }
    }

    /// The set that `tactic` names ([`crate::tactic::Tactic::its_own_set`]), read as a whole path at `at`, or, in a term that a front end hands over, taken from an import that the front end states, if there is one. It is not read in the set's own library.
    fn its_own_set(&mut self, tactic: &TacticAt, at: Span) -> Option<GlobalId> {
        use antt_text::show::first_name;
        let (module, name) = tactic.set?.rsplit_once('.')?;
        let here = self.module_name.as_deref().map(first_name);
        if here == Some(first_name(module)) {
            return None;
        }
        let whole = format!("{module}.{name}");
        let asked = crate::session::tree::asked_to_write(&self.mounts, &whole);
        self.asked_outside.borrow_mut().extend(asked);
        let (names, rooted) = (&*self.mounts.written(&whole).into_owned(), true);
        let stated = (self.available.get(module)).filter(|_| self.mentioned.is_none());
        let stated = stated.and_then(|it| Some((std::sync::Arc::clone(it.as_ref().ok()?), name)));
        let found = stated.or_else(|| self.module_path_read(Dotted { names, rooted }, at));
        // (another library may be mounted at that path)
        let covered = !self.mounts.readings(names).any(|it| it == whole);
        let found = found.filter(|_| !covered);
        let rows = (found.as_ref()).map(|(table, rest)| self.asked.named(table, rest));
        let Some([row]) = rows.as_deref() else {
            self.lacks_its_own_set(module, names, covered);
            return None;
        };
        self.notes_the_home_of(row.global, at);
        Some(row.global)
    }

    /// A call goes on without a set of `module`, whose path this text writes `written`; `covered`: that leads into another library. That stops the module, unless the call stands in a probe, or in a term
    /// whose front end states nothing of the set's library, or, if `module` is built in, does not state that.
    #[cold]
    fn lacks_its_own_set(&self, module: &str, written: &str, covered: bool) {
        let from = match crate::session::is_builtin_module(module) {
            true => module,
            false => antt_text::show::first_name(module),
        };
        let stated = |path: &String, _: &Loaded| ModuleExports::seen_whole_from(from, path);
        let wanted = covered
            || self.mentioned.is_some()
            || self.held(from).is_some()
            || self.available.any(stated);
        // (a stop that is noted already is kept)
        if !wanted || self.in_a_probe || self.asked.went_on_in_vain() {
            return;
        }
        let above =
            |path| std::iter::successors(Some(path), |it: &&str| Some(it.rsplit_once('.')?.0));
        match (above(module).chain(above(written))).find_map(|it| self.available.get(it)) {
            Some(Err(why)) => self.asked.cannot_use(module, why),
            _ => {
                let set = crate::names::shown(&written);
                let why = format!(
                    "a tactic called here needs the set `{set}`, which cannot be named from here"
                );
                self.asked.cannot_use(module, &WhyNot::whole(why))
            }
        }
    }

    /// Notes `it`, an item that a call of `tactic` takes for a place or that follows the call, if it is a bare option's word: `tactic`'s own with no numeral in `after`
    /// ([`Self::a_word_with_no_numeral`]), or another tactic's with a numeral in `after`, if the call `may_end` before it ([`Self::anothers_option`]).
    fn note_an_options_word(
        &mut self,
        tactic: &TacticAt,
        written: &str,
        (it, after): (&Item, Option<&Item>),
        may_end: bool,
    ) {
        let Item::Name(name) = it else { return };
        if self.toks.is_escaped(*name) {
            return;
        }
        let (at, word) = (self.span(*name), self.text(*name));
        let own = tactic.options.iter().find(|o| o.word == word);
        match (own, matches!(after, Some(Item::Numeral(_)))) {
            (Some(o), false) => self.a_word_with_no_numeral = Some((at, written.into(), o.word)),
            (None, true)
                if may_end
                    && crate::tactic::Former::of(tactic.shapes).is_none()
                    && crate::elab::forms::is_an_options_word(word) =>
            {
                self.anothers_option = Some((at, written.into(), tactic.options));
            }
            _ => {}
        }
    }

    /// The option that stands at the head of `ahead`, if one does: one of `options`' words, written bare, and then a numeral. Which option it is, and the numeral's
    /// digits. It goes by the spelling alone; the caller refuses a word that has another meaning there.
    fn option_ahead(
        &self,
        options: &'static [crate::tactic::Opt],
        ahead: &[Item],
    ) -> Option<(usize, String)> {
        let [Item::Name(word), Item::Numeral(numeral), ..] = ahead else {
            return None;
        };
        if self.toks.is_escaped(*word) {
            return None;
        }
        let which = (options.iter()).position(|o| o.word == self.text(*word))?;
        let written = self.toks.text(self.src, *numeral);
        let read = crate::token::Numeral::read(written).and_then(Result::ok);
        let digits = read.expect("the lexer read it").decimal().into_owned();
        Some((which, digits))
    }

    /// Whether `it` ends a call: `×`, or a name part that comes after the start of some operator in scope, as the `∙` of `◌∙◌` or the `⌉` of `⌈◌⌉`.
    fn ends_a_call(&self, it: &Item) -> bool {
        use fixity::{Operators, PatElem};
        let Item::Name(name) = it else {
            return matches!(it, Item::Times(_));
        };
        let (text, here) = (self.text(*name), self.ops_at(self.locals.len()));
        let is_it = |part: &PatElem| matches!(part, PatElem::Part(p) if p == text);
        (here.with_part(text).into_iter()).any(|op| here.pattern(op)[1..].iter().any(is_it))
    }

    /// Whether a call of `tactic` could take the first of the items `after`. It takes a word of its own also if that is an operator's part.
    fn could_take(&self, tactic: &TacticAt, after: &[Item]) -> bool {
        use crate::tactic::Place::Word;
        let its_word = |t| {
            (tactic.shapes.iter()).any(|s| matches!(s.places, [Word(w), ..] if *w == self.text(t)))
                || self.option_ahead(tactic.options, after).is_some()
        };
        (after.first())
            .is_some_and(|it| !self.ends_a_call(it) || matches!(it, Item::Name(t) if its_word(*t)))
    }

    /// Whether a name is an argument of an application or (`before` is `None`) of a call. `before` and `after` are the other items of its sequence, which is read with the operators in scope at `start`.
    /// `at_stake`: its place, if a call could take the next item.
    #[inline(never)]
    fn is_an_argument(
        &mut self,
        (before, start): (Option<&ReadSoFar>, usize),
        after: &[Item],
        at_stake: Option<Span>,
    ) -> SResult<bool> {
        use fixity::{Operators, PatElem::Part};
        let Some(ReadSoFar {
            items: before,
            closing,
            taken,
        }) = before
        else {
            return Ok(true);
        };
        let (part, place) = match before.last() {
            Some(SeqItem::Operand(_) | SeqItem::Named(..) | SeqItem::Levels(..)) => {
                return Ok(true);
            }
            Some(SeqItem::Part { text, span }) => (text, span),
            _ => return Ok(false),
        };
        let here = self.ops_at(start);
        let closes = |op| matches!(here.pattern(op), [Part(_), .., Part(last)] if last == part);
        let of_the_part = here.with_part(part);
        if !of_the_part.iter().copied().any(closes) {
            return Ok(false);
        }
        let it = Part(part.clone());
        let only_closes =
            |op| matches!(here.pattern(op), [rest @ .., _] if closes(op) && !rest.contains(&it));
        // (an operator that a `*` may lend could decide it)
        if self.names_may_be_lent.is_some() || of_the_part.into_iter().all(only_closes) {
            return Ok(true);
        }
        let answer = |all: &Option<Box<[u32]>>| {
            let closes = (all.as_ref()).map(|all| all.binary_search(&place.start).is_ok());
            (taken.borrow_mut()).extend(at_stake.map(|name| (place.start, closes, name)));
            Ok(closes == Some(true))
        };
        if let Some(all) = closing.get() {
            return answer(all);
        }
        // (The part can close a bracket, as the `⌉` of `⌈◌⌉`. It may also begin one or stand inside an operator, so the parts of the whole sequence decide. A Σ binder's body is read by itself. A call's word that is also a part counts as the part.)
        let of_this_body = (before.rsplit(|it| matches!(it, SeqItem::SigmaBinder(..)))).next();
        let before = of_this_body
            .into_iter()
            .flatten()
            .filter_map(|it| match it {
                SeqItem::Operand(_) => Some(None),
                SeqItem::Part { .. } | SeqItem::Section { .. } | SeqItem::Times(_) => {
                    Some(Some(it.clone()))
                }
                _ => None,
            });
        let mut items = Vec::from_iter(before.chain([None]));
        for it in after {
            let span = self.item_span(it);
            items.push(match it {
                Item::Name(t) if here.is_part(self.text(*t)) => {
                    let text = self.text(*t).to_string();
                    Some(SeqItem::Part { text, span })
                }
                Item::Name(t) if !self.binds_operator(self.text(*t)) => {
                    let section = here.sections_of(self.text(*t)).pop();
                    section.map(|(op, kept)| SeqItem::Section { op, kept, span })
                }
                Item::Times(_) => Some(SeqItem::Times(span)),
                Item::SigmaBinder { .. } => {
                    items.push(None);
                    break;
                }
                _ if matches!(it, Item::Sys(_)) || self.is_no_atom(it) => continue,
                _ => None,
            });
        }
        let refusal = match fixity::closing_parts(&here, items, *place, self.stack) {
            Ok(all) => return answer(closing.get_or_init(|| Some(all))),
            Err(refusal) if refusal.kind == ScopeErrorKind::ResourceLimit => {
                return Err(refusal.into());
            }
            Err(refusal) => refusal,
        };
        let all = closing.get_or_init(|| (!refusal.wants_a_fixity()).then(Default::default));
        let refusal = refusal.into();
        // (A reading that lacks the fixities of opened operators reads the rest of the sequence as under a `*`.)
        if self.wants_a_type_to_be_read(&refusal) {
            self.names_may_be_lent = Some(refusal);
            return Ok(true);
        }
        answer(all)
    }

    /// Whether the part before the tactic's name at `name` closes a bracket was not known ahead, or was misjudged.
    #[cold]
    #[inline(never)]
    pub(super) fn argument_or_call<T>(&self, name: Span) -> SResult<T> {
        let written = name.text(self.src);
        self.err(name, format!("antt can't tell whether `{written}` is an argument or begins a call: put it in parentheses, alone or with the items that it takes"))
    }

    /// The name of `tactic`, written `written`, stands at `head` among arguments, before the items `after`. Refuses it if every call of the tactic takes items and one follows.
    /// Else notes a word of the tactic among the next two items ([`Self::a_word_left_behind`]).
    #[inline(never)]
    fn among_arguments(
        &mut self,
        tactic: &TacticAt,
        written: &str,
        head: Span,
        after: &[Item],
    ) -> SResult<()> {
        use crate::tactic::Place::Word;
        let written = crate::names::shown(&written);
        let places = || tactic.shapes.iter().map(|s| s.places);
        if !places().any(<[_]>::is_empty) && (after.first()).is_some_and(|it| !self.ends_a_call(it))
        {
            let shapes = crate::tactic::shapes_shown(tactic.shapes, written.as_ref());
            return self.err(head, format!(
                "`{written}` is an argument here, so it takes none of the items after it: put the call in parentheses. A call is written {shapes}; to pass it as a function write a λ whose body uses it"
            ));
        }
        let atoms = after.iter().take(2).take_while(|it| !self.is_no_atom(it));
        let left = (0..atoms.count()).find_map(|k| {
            let list = if k == 1 { "L " } else { "" };
            let at = self.item_span(&after[k]);
            match self.option_ahead(tactic.options, &after[k..]) {
                Some((_, digits)) => Some((at, format!("{list}{} {digits}", at.text(self.src)))),
                None => (places()
                    .any(|p| matches!(p.get(k), Some(Word(w)) if *w == at.text(self.src))))
                .then(|| (at, format!("{list}{} …", at.text(self.src)))),
            }
        });
        if let Some((at, call)) = left {
            let why = format!(
                "`{0}` is not in scope. As an argument `{written}` takes nothing after it, so if `{0}` belongs to its call, write `({written} {call})`",
                at.text(self.src)
            );
            self.a_word_left_behind = Some((at, why));
        }
        Ok(())
    }

    /// Whether `it` cannot be an argument by itself: a part of an operator in scope, or an item that only goes with what stands beside it.
    pub(super) fn is_no_atom(&self, it: &Item) -> bool {
        match it {
            Item::Name(name) => self.ops_at(self.locals.len()).is_part(self.text(*name)),
            Item::Proj(_)
            | Item::Times(_)
            | Item::SigmaBinder { .. }
            | Item::NamedArg { .. }
            | Item::Levels { .. }
            | Item::InstancePun { .. } => true,
            _ => false,
        }
    }

    /// One atom of a tactic's call: the item `it`, read as a sequence of its own.
    fn tactic_atom(
        &mut self,
        it: &'a Item,
        rest: &mut std::slice::Iter<'a, Item>,
    ) -> SResult<Node> {
        if self.is_no_atom(it) {
            let at = self.item_span(it);
            return self.finds_cold(at, |_| {
                crate::matter::scope::Finding::AtomicExpressionExpected
            });
        }
        self.scoped(|s| {
            let start = s.locals.len();
            s.check_ops(1);
            let mut item = s.seq_item(it, rest, None, start)?;
            s.takes_its_projections(&mut item, rest);
            let span = item.span(grp!(s).raw_ast_ref());
            let mut alone = ReadSoFar::with_room(1);
            alone.items.push(item);
            s.resolve_term(start, alone, span)
        })
    }

    /// The list of a tactic's call, or of a `ruleset`: an atom. Between the parentheses of one each entry may begin with
    /// the mark `←`, which is a name everywhere else.
    pub(super) fn tactic_list(
        &mut self,
        it: &'a Item,
        rest: &mut std::slice::Iter<'a, Item>,
    ) -> SResult<Node> {
        match it {
            _ if matches!(rest.as_slice(), [Item::Proj(_), ..]) => self.tactic_atom(it, rest),
            Item::Tuple { elems, .. } => {
                let mut entries = Vec::with_capacity(elems.len());
                for &e in elems {
                    entries.push(self.tactic_entry(e)?);
                }
                let span = self.item_span(it);
                Ok(grp!(self).tuple(entries, span))
            }
            Item::List { .. } => self.err(self.item_span(it), Plain::ListOfATacticInSquareBrackets),
            // (one entry, with the mark: here `(← e)` is no nested action)
            Item::Action { arrow, inner, .. } => {
                let taken = self.scoped(|s| s.term(*inner))?;
                let whole = self
                    .span(*arrow)
                    .join(self.cst.expr_span(self.toks, *inner));
                Ok(grp!(self).back(taken, whole))
            }
            _ => self.tactic_atom(it, rest),
        }
    }

    /// The items after the mark, if `e` is `← e'`.
    fn marked_back(&self, e: ExprId) -> Option<&'a [Item]> {
        match self.cst.expr(e) {
            cst::Expr::Seq(items) => match items.as_slice() {
                [Item::Name(t), after @ ..]
                    if !after.is_empty()
                        && !self.toks.is_escaped(*t)
                        && self.text(*t) == crate::tactic::BACK_MARK =>
                {
                    Some(after)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// One entry of a parenthesized list: an expression, or `← e`.
    fn tactic_entry(&mut self, e: ExprId) -> SResult<Node> {
        let whole = self.cst.expr_span(self.toks, e);
        self.probe(whole)?;
        let Some(after) = self.marked_back(e) else {
            return self.scoped(|s| s.term(e));
        };
        let span = self
            .item_span(&after[0])
            .join(self.item_span(&after[after.len() - 1]));
        let taken = self.seq(after, span)?;
        Ok(grp!(self).back(taken, whole))
    }

    fn a_tactic_or_a_form(shapes: &'static [crate::tactic::Shape]) -> &'static str {
        crate::tactic::Former::of(shapes).map_or("tactic", |_| "form")
    }

    /// The refusal of a tactic's name, written `written`, with only `given` of its arguments after it.
    pub(super) fn tactic_wants(
        written: &str,
        shapes: &'static [crate::tactic::Shape],
        given: usize,
    ) -> String {
        let written = crate::names::shown(&written);
        let what = Self::a_tactic_or_a_form(shapes);
        let shapes = crate::tactic::shapes_shown(shapes, written.as_ref());
        match given {
            0 => format!(
                "`{written}` is a {what}, not a term: it cannot be named by itself, passed or applied in part. A call is written {shapes}, and stands in parentheses wherever it is an argument; to pass it as a function write a λ whose body uses it"
            ),
            _ => format!(
                "`{written}` is a {what}, and a call is written {shapes}: this one has too few arguments. Each argument is an atom: parenthesize a compound one"
            ),
        }
    }
}
