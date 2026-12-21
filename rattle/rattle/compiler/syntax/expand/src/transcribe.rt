// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes out a rule's body.

ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::antt_text::{AnttText, span_at};
use crate::bindings::{Event, Matched, Tree};
use crate::contracts::{Binding, Constant, Written, is_clause_keyword};
use crate::fragment::Value;
use crate::rules::{Repetition, Rule, Variable};
use crate::token::{Group, Tokens};
use crate::trace::{Stamp, Traces};
use crate::{Error, Fuel};
use base::Name;
use syntax::TokenKind::{
    Crate, Ensures, Ghost, Identifier, Lifetime, OpenParen, Quoted, Requires, SelfValue,
};
use syntax::{Fragment, Input, Kind, Origin, Token};

#[derive(Drop)]
pub(crate) struct Transcriber<'a> {
    pub(crate) tokens: &'a Tokens,
    pub(crate) texts: &'a [AnttText],
    pub(crate) rule: &'a Rule,
    /// The rules have marks of their own if a macro wrote them. Each gets a different new one.
    pub(crate) marks: Vec<(Origin, u32)>,
    pub(crate) last_mark: u32,
    /// Where the macro is in the expanded item, if that defines it.
    pub(crate) defined_at: Option<u32>,
    pub(crate) stamp: Stamp,
    pub(crate) out: Written,
}

impl<'a> Transcriber<'a> {
    pub(crate) fn write(
        &mut self,
        matched: &Matched<'_>,
        fuel: &mut Fuel,
        traces: &mut Traces,
    ) -> Result<(), Error> {
        let (body, outermost) = (self.rule.body, matched.outermost().to_vec());
        let mut open: Vec<Repeating<'_, '_>> = Vec::new();
        let mut index = body.open + 1;
        loop {
            let started = match open.last() {
                Some(it) => self.write_from(
                    index,
                    it.repetition.group.open,
                    &it.bindings,
                    fuel,
                    traces,
                )?,
                None => self.write_from(index, body.open, &outermost, fuel, traces)?,
            };
            open.extend(started);

            // The innermost repetition has just started, or has finished an iteration.
            let Some(innermost) = open.last_mut() else {
                if self.out.input().runs_on_after_statement() {
                    return Err(Error::UnsupportedInput);
                }
                return Ok(());
            };
            let repetition = innermost.repetition;
            match innermost.start_iteration() {
                Some(iteration) => {
                    if iteration > 0
                        && let Some((at, separator)) = repetition.separator
                    {
                        self.copy(at, separator)?;
                    }
                    index = repetition.group.open + 1;
                }
                None => {
                    open.pop();
                    index = repetition.after();
                }
            }
        }
    }

    /// Writes the group that opens at `open`, from `index` to its end or to the next repetition, which
    /// it returns unwritten. `bindings` are those of the iterations that the group is in.
    fn write_from<'m>(
        &mut self,
        mut index: usize,
        open: usize,
        bindings: &[Tree<'m>],
        fuel: &mut Fuel,
        traces: &mut Traces,
    ) -> Result<Option<Repeating<'a, 'm>>, Error> {
        let tokens = self.tokens;
        let group = tokens.at(open).group();
        while index < group.close {
            fuel.check(self.out.tokens.weight())?;
            if tokens.is_dollar(index) && tokens.is(index + 1, OpenParen) {
                let repetition = Repetition::read(tokens, index + 1)?;
                fuel.spend(repetition.after() - repetition.group.open)?;

                // `$($word)ensures* { .. }` reads as a clause, but its caller would say of what kind.
                if let Some((_, separator)) = repetition.separator
                    && is_clause_keyword(separator.spelling())
                    && !self.texts.is_empty()
                {
                    return Err(Error::WritesContract);
                }
                let variables = self.variables_in(repetition.group);
                return Ok(Some(Repeating::new(repetition, &variables, bindings)?));
            }

            if tokens.is_dollar(index)
                && let Some(variable) = self.rule.variable(tokens, index + 1)
            {
                let value = value_of(variable, bindings)?;
                let (first, last) = (
                    tokens.at(index).start,
                    tokens.at(index + 1).end.saturating_sub(1),
                );
                let ends = (self.stamp.at(first), self.stamp.at(last));
                match variable.fragment {
                    Fragment::Ident => value.substitute_name(ends.0, traces, &mut self.out.tokens),
                    other => value.substitute(other, ends, &mut self.out.tokens)?,
                }
                index += 2;
            } else if let Some(text) = self.text_at(index) {
                self.copy_text(text, bindings)?;
                index += 2;
            } else {
                self.copy(index, tokens.get(index).unwrap())?;
                index += 1;
            }
        }
        Ok(None)
    }

    fn variables_in(&self, group: Group) -> Vec<Variable> {
        let mut variables = Vec::new();
        for index in group.open..group.close {
            if self.tokens.is_dollar(index) {
                variables.extend(self.rule.variable(self.tokens, index + 1));
            } else if let Some(text) = self.text_at(index) {
                for (variable, _) in self.rule.variables_of(self.tokens, text) {
                    variables.push(variable);
                }
            }
        }
        variables
    }

    /// The antt text that starts at this token.
    fn text_at(&self, index: usize) -> Option<&'a AnttText> {
        let start = self.tokens.at(index).start;
        for text in self.texts {
            if text.start == start {
                return Some(text);
            }
        }
        None
    }

    fn copy_text(&mut self, text: &AnttText, bindings: &[Tree<'_>]) -> Result<(), Error> {
        let span = span_at(self.out.input().as_str().len(), text.text.len())?;
        for (variable, name) in self.rule.variables_of(self.tokens, text) {
            let value = Constant::of(value_of(variable, bindings)?)?;
            self.out.bindings.push(Binding {
                span,
                name: Name::new(&name),
                value,
            });
        }
        self.out.tokens.append(Input::source(&text.text));
        self.out.texts.push(span);
        Ok(())
    }

    fn copy(&mut self, index: usize, token: &Token) -> Result<(), Error> {
        // A `$crate` that is put together here would get the wrong crate.
        if token.kind() == Kind::Plain(Crate) && self.out.input().as_str().ends_with("$") {
            return Err(Error::UnsupportedInput);
        }

        let origin = match token.origin() {
            old if !takes_mark(token.kind()) => old,
            old @ Origin::Rooted(_, root) => Origin::Rooted(self.mark_for(old)?, root),
            old => {
                let (mark, outer) = (self.mark_for(old)?, old.mark());
                match self.defined_at {
                    Some(defined_at) => Origin::Local {
                        mark,
                        outer,
                        defined_at,
                    },
                    None => Origin::Mark(mark),
                }
            }
        };
        let word = token.spelling();
        let is_mark = syntax::is_contract_attribute(word)
            && self.tokens.spelling(index.saturating_sub(2)) == "#"
            && self.tokens.spelling(index.saturating_sub(1)) == "[";
        if (is_mark || is_clause_keyword(word)) && !self.out.has_own_word(word, origin) {
            self.out.own_words.push((Name::new(word), origin));
        }

        let is_joint = (token.is_joint() && keeps_spacing(token)) || self.tokens.starts_pair(index);
        self.tokens.keep_apart(index, &mut self.out.tokens);
        let trace = self.stamp.at(self.tokens.at(index).start);
        self.out.tokens.push_traced(token, origin, is_joint, trace);
        Ok(())
    }

    #[inline(always)]
    fn mark_for(&mut self, origin: Origin) -> Result<u32, Error> {
        for &(old, new) in &self.marks {
            if old == origin {
                return Ok(new);
            }
        }

        self.last_mark = self.last_mark.checked_add(1).ok_or(Error::TooLarge)?;
        self.marks.push((origin, self.last_mark));
        Ok(self.last_mark)
    }
}

/// Whether `stringify!` sees that the rules have no space after this token.
fn keeps_spacing(token: &Token) -> bool {
    token.kind() == Kind::Close || matches!(token.spelling(), "{" | "}" | ")")
}

/// A format string may have names in it, and so may a clause.
pub(crate) fn takes_mark(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Plain(Identifier | Lifetime | SelfValue | Quoted | Ensures | Ghost | Requires)
    )
}

/// A repetition in the body, while its iterations are being written.
#[derive(Drop)]
struct Repeating<'r, 'a> {
    repetition: Repetition<'r>,
    started: usize,
    count: usize,
    /// The iterations of each repetition of the matcher whose variables this one uses.
    followed: Vec<Vec<Tree<'a>>>,
    /// The bindings of the current iteration. The first `fixed` are the same in every iteration.
    bindings: Vec<Tree<'a>>,
    fixed: usize,
    ghost agree: { All (λ list. length list ≡ count) followed },
}

impl<'r, 'a> Repeating<'r, 'a> {
    /// `variables` are those in the repetition, and `outer` are the bindings around it. It fails unless
    /// some of them repeat, and all as often.
    fn new(
        repetition: Repetition<'r>,
        variables: &[Variable],
        outer: &[Tree<'a>],
    ) -> Result<Self, Error> {
        let (mut bindings, mut followed) = (Vec::new(), Vec::new());
        for &binding in outer {
            if variables.iter().any(|variable| binding.binds(*variable)) {
                match binding.event {
                    Event::Bind(..) => bindings.push(binding),
                    _ => followed.push(binding.children.to_vec()),
                }
            }
        }

        let Some(count) = common_len(&followed) else {
            return Err(Error::MismatchedRepetition);
        };
        Ok(Repeating {
            repetition,
            started: 0,
            count,
            followed,
            fixed: bindings.len(),
            bindings,
        })
    }

    /// Gives the number of the iteration that it starts, if any is left.
    fn start_iteration(&mut self) -> Option<usize> {
        let number = self.started;
        if number >= self.count {
            return None;
        }
        self.started = number + 1;
        self.bindings.truncate(self.fixed);
        for iterations in &self.followed {
            iterations[number].children.add_to(&mut self.bindings);
        }
        Some(number)
    }
}

/// It fails if the variable is in more repetitions than are open.
fn value_of<'v>(variable: Variable, bindings: &[Tree<'v>]) -> Result<Value<'v>, Error> {
    for binding in bindings {
        if let Event::Bind(bound, value) = binding.event
            && *bound == variable
        {
            return Ok(*value);
        }
    }
    Err(Error::MismatchedRepetition)
}

/// It is `None` if there are no lists, or if they disagree.
fn common_len<T>(lists: &[Vec<T>]) -> Option<usize>
    ensures { IfSome result (λ len. All (λ list. length list ≡ len) lists.now) }
{
    let len = lists.first()?.len();
    for list in lists {
        if list.len() != len {
            return None;
        }
    }
    Some(len)
}
