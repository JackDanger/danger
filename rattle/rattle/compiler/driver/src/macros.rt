// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What macros add to a session. `resolve` expands the calls among items, and each expansion counts
//! as one more file. A call in a body is expanded when that body is checked.

ghost { from Rattle.syntax.specs.Parsing use HasItem };
ghost { from Rattle.syntax.specs.Views use file_in };
ghost { from RattleLemmas.Results use IfOk };

use crate::Session;
use crate::batch::Member;
use crate::checked::Output;
use crate::error::{Diagnostic, Error, Failure};
use crate::modules::Module;
use crate::passes::locations::Unexpanded;
use crate::passes::locations::asking::whereabouts;
use crate::scope::Scope;
use base::{ItemId, Name, Span};
use expansion::{Home, Origins};
use resolve::{Definitions, Expansion, Location};
use std::collections::HashMap;
use std::sync::Arc;
use syntax::{Call, Input, ItemKind, KeptItem, Kind, ParsedFile, Walk};

/// A function with the calls in its body replaced.
#[derive(Drop)]
pub struct ExpandedBody {
    file: Arc<ParsedFile>,
    origins: Origins,
}

impl ExpandedBody {
    pub fn new(function: &Member, origins: Origins) -> Arc<Self> {
        let file = function.file().clone();
        Arc::new(ExpandedBody { file, origins })
    }
}

/// Whether its body has a `!` between a name and a bracket. That is nearly always a call.
pub fn seems_to_call(member: &Member) -> bool {
    let ItemKind::Function(function) = member.written.item().kind() else {
        return false;
    };
    let Some(body) = function.body() else {
        return false;
    };

    let mut rest = body.as_str();
    while let Some((before, after)) = rest.split_once('!') {
        if matches!(before.as_bytes().last(), Some(&byte) if syntax::is_word(byte))
            && matches!(after.trim_start().bytes().next(), Some(b'(' | b'[' | b'{'))
        {
            return true;
        }
        rest = after;
    }
    false
}

/// Gives the member as it is found in a file with only the expanded function.
pub fn expand_body(
    scope: &Scope,
    member: &Member,
    scratch: &mut syntax::Scratch,
    reads: &mut Option<Vec<ItemId>>,
) -> Result<(Member, Origins), Failure> {
    let (expanded, origins) = expand_anywhere(scope, member, scratch, reads).map_err(|(
        span,
        error,
    )| Failure::new(member.id, span, Error::Resolve(error)))?;

    let written = KeptItem::first(Arc::new(expanded));
    let mut expanded = Member::new(member.id, member.source, written);
    expanded.unexpanded = Unexpanded::of(scope, member, &origins);
    Ok((expanded, origins))
}

/// Few calls ask where they are, so that is worked out only once one has.
fn expand_anywhere(
    scope: &Scope,
    member: &Member,
    scratch: &mut syntax::Scratch,
    reads: &mut Option<Vec<ItemId>>,
) -> Result<(ParsedFile, Origins), (Span, resolve::Error)>
    ensures { IfOk result λ it. HasItem (file_in it.0) }
{
    let (span, error) = match expand_written(
        scope,
        member.file(),
        member.id,
        member.written.item(),
        None,
        scratch,
        reads,
    ) {
        Ok(expanded) => return Ok(expanded),
        Err(failure) => failure,
    };
    if error != resolve::Error::Macro(expansion::Error::NeedsSource) {
        return Err((span, error));
    }

    expand_written(
        scope,
        member.file(),
        member.id,
        member.written.item(),
        whereabouts(scope, member),
        scratch,
        reads,
    )
}

fn expand_written(
    scope: &Scope,
    file: &ParsedFile,
    id: ItemId,
    item: syntax::Item<'_>,
    whereabouts: Option<resolve::Whereabouts<'_>>,
    scratch: &mut syntax::Scratch,
    reads: &mut Option<Vec<ItemId>>,
) -> Result<(ParsedFile, Origins), (Span, resolve::Error)>
    ensures { IfOk result λ it. HasItem (file_in it.0) }
{
    let unavailable = (Span::new(0, 0), resolve::Error::Unavailable);
    let (header, written) = item.header_and_body().ok_or(unavailable)?;
    let body = syntax::parse_body_text(written, scratch)
        .ok()
        .ok_or(unavailable)?;

    let offset = written.span().start().saturating_sub(item.span().start());
    let expanded = scope.definitions.expand_body(
        id,
        item.written(),
        header,
        &shifted_calls(&body.calls(), offset),
        shifted_all(&body.block().all_with_items(), offset),
        whereabouts,
        reads,
    );
    body.recycle(scratch);
    expanded
}

fn shifted_calls<'a>(calls: &[Call<'a>], offset: u32) -> Vec<Call<'a>> {
    let mut all = Vec::new();
    for index in 0..calls.len() {
        let Call {
            position,
            span,
            path,
            arguments,
            before,
            written,
            after,
        } = calls[index];
        all.push(Call {
            position,
            span: shifted(span, offset),
            path,
            arguments,
            before,
            written,
            after,
        });
    }
    all
}

fn shifted_all(spans: &[Span], offset: u32) -> Vec<Span> {
    let mut all = Vec::new();
    for &span in spans {
        all.push(shifted(span, offset));
    }
    all
}

fn shifted(span: Span, offset: u32) -> Span {
    Span::new(span.start().saturating_add(offset), span.len())
}

/// Notes that the failures from index `first` on were found in this body.
pub fn note_body(mut out: Output, first: usize, body: &Arc<ExpandedBody>) -> Output {
    let count = out.failures.len();
    for failure in out.failures.split_off(first.min(count)) {
        out.failures.push(found_in(failure, body.clone()));
    }
    out
}

pub fn found_in(mut failure: Failure, body: Arc<ExpandedBody>) -> Failure {
    failure.bodies.push(body);
    failure
}

/// Moves errors out of expansions, to where their tokens were written.
#[derive(Clone, Copy)]
pub struct Placer<'a> {
    modules: &'a [Module],
    expansions: &'a [Expansion],
    definitions: &'a Definitions,
}

impl<'a> Placer<'a> {
    pub fn new(
        session: &'a Session,
        expansions: &'a [Expansion],
        definitions: &'a Definitions,
    ) -> Self {
        Placer {
            modules: &session.modules,
            expansions,
            definitions,
        }
    }

    pub fn place_all(self, errors: &[Diagnostic]) -> Vec<Diagnostic> {
        let mut all = Vec::new();
        for error in errors {
            self.add(named(error.clone(), self.file(error.module)), &mut all);
        }
        all
    }

    /// Adds the errors of an item, which begins at `start` in this file.
    pub fn add_failure(
        self,
        file: ItemId,
        start: u32,
        failure: &Failure,
        out: &mut Vec<Diagnostic>,
    ) {
        for (span, error) in &failure.errors {
            let found = Diagnostic::new(file, *span, error.clone());
            self.add(self.in_file(found, start, &failure.bodies), out);
        }
    }

    /// Imports are found only now, so that a failure which an edit keeps never has stale ones.
    fn add(self, mut found: Diagnostic, out: &mut Vec<Diagnostic>) {
        if matches!(found.error, Error::Resolve(resolve::Error::UnknownName))
            && out.len() < limits::MAX_PRINTED_ERRORS
            && let Some(name) = &found.name
        {
            found.imports = self.definitions.paths_to(name.as_str());
        }
        out.push(self.out_of_expansions(found));
    }

    fn in_file(self, found: Diagnostic, start: u32, bodies: &[Arc<ExpandedBody>]) -> Diagnostic {
        let file = found.module;
        let Some(innermost) = bodies.first() else {
            return named(moved_to(found, file, start), self.file(file));
        };
        let mut error = named(found, Some(&*innermost.file));
        for body in bodies {
            error = self.traced(error, &body.file, &body.origins);
        }
        moved_to(error, file, start)
    }

    fn out_of_expansions(self, mut error: Diagnostic) -> Diagnostic {
        for it in self.expansions.iter().rev() {
            if it.id == error.module {
                error = moved_to(
                    self.traced(error, &it.file, &it.origins),
                    it.parent,
                    it.span.start(),
                );
            }
        }
        error
    }

    /// Moves an error from an expansion to its item.
    fn traced(self, mut found: Diagnostic, file: &ParsedFile, origins: &Origins) -> Diagnostic {
        let input = file.file().input();
        let traced = origins.trace(input, found.span);
        for &(home, span) in &traced.in_rules {
            found.in_macros.extend(self.in_rules(home, span));
        }
        found.span = traced.in_item;
        found.error = found
            .error
            .with_span(origins.trace(input, found.error.span()).in_item);
        found
    }

    /// Where a module has this span of a macro's rules, which another macro may have written.
    fn in_rules(self, home: Home, span: Span) -> Option<(ItemId, Span)> {
        let mut place = self.in_home(home, span)?;
        for it in self.expansions.iter().rev() {
            if it.id == place.0 {
                let traced = it.origins.trace(it.file.file().input(), place.1);
                place = match traced.in_rules.first() {
                    Some(&(outer, within)) => self.in_home(outer, within)?,
                    None => (it.parent, shifted(traced.in_item, it.span.start())),
                };
            }
        }
        Some(place)
    }

    /// It is `None` if two of the file's modules have the same macro, since either could be meant.
    fn in_home(self, home: Home, span: Span) -> Option<(ItemId, Span)> {
        let file = self.file(home.file())?.file();
        let (mut items, mut starts) = (Walk::new(file.items(), ()), Vec::new());
        while let Some(item) = items.next() {
            match item.kind() {
                ItemKind::MacroRules { name, rules } if home.is_of(name.as_str(), rules.input()) =>
                    { starts.push(rules.span().start()) }
                ItemKind::Module {
                    items: Some(inner),
                    ..
                } => items.enter(inner, ()),
                _ => {}
            }
        }
        match starts.as_slice() {
            &[start] => Some((home.file(), shifted(span, start))),
            _ => None,
        }
    }

    fn file(self, id: ItemId) -> Option<&'a ParsedFile> {
        match self.modules.iter().find(|it| it.id() == id) {
            Some(module) => Some(&**module.file()),
            None => Some(&*self.expansions.iter().find(|it| it.id == id)?.file),
        }
    }
}

/// For an error that counts from the start of its item.
fn moved_to(mut found: Diagnostic, file: ItemId, start: u32) -> Diagnostic {
    found.module = file;
    found.span = shifted(found.span, start);
    found.error = found.error.moved(0, start);
    found
}

/// Only the file that an error was found in is sure to have its name.
fn named(mut found: Diagnostic, file: Option<&ParsedFile>) -> Diagnostic {
    if let Some(parsed) = file {
        found.name = match &found.error {
            Error::Resolve(resolve::Error::Macro(_)) => called_at(
                parsed.file().input(),
                found.span,
            ),
            _ => name_at(parsed.file().input(), found.span),
        };
    }
    found
}

/// The spelling of a span's only token.
pub fn name_at(input: Input<'_>, span: Span) -> Option<Name> {
    let part = input.part(span)?;
    let text = part.as_str().trim();

    // Nothing separates the tokens of an expansion, so two can read as one.
    if syntax::first_token(text.as_bytes()).1 == text.len() && spellings(part).len() == 1 {
        return Some(Name::new(text));
    }
    None
}

/// The name of the macro that a span calls.
fn called_at(input: Input<'_>, span: Span) -> Option<Name> {
    let all = spellings(input.part(span)?);
    let bang = all.iter().position(|it| it.as_str() == "!")?;
    Some(all.get(bang.checked_sub(1)?)?.clone())
}

fn spellings(input: Input<'_>) -> Vec<Name> {
    let mut all = Vec::new();
    for (_, token) in &input.tokens().unwrap_or(Vec::new()) {
        if matches!(token.kind(), Kind::Plain(_)) {
            all.push(Name::new(token.spelling()));
        }
    }
    all
}

/// Adds the calls and derives of one file to `located`, and gives the index of each one's expansion.
pub fn locate_sites(
    expansions: &[Expansion],
    file: ItemId,
    located: &mut Vec<(ItemId, Span)>,
) -> HashMap<ItemId, usize> {
    let mut sites = HashMap::new();
    for index in 0..expansions.len() {
        let expansion = &expansions[index];
        if expansion.parent == file {
            located.push((expansion.id, expansion.span));
            sites.insert(expansion.id, index);
        }
    }
    sites
}

/// Notes where an edit has moved the sites, and gives the file's items.
pub fn move_sites(
    expansions: &mut Vec<Expansion>,
    sites: &HashMap<ItemId, usize>,
    locations: &[Location<'_>],
) -> Vec<Member> {
    let mut members = Vec::new();
    for location in locations {
        let id = location.id;
        if let Some(index) = sites.get(&id).copied()
            && let Some(expansion) = expansions.get_mut(index)
        {
            expansion.span = location.item.span();
        } else {
            members.push(Member::at(location));
        }
    }
    members
}
