// Modified by Anthropic, 2026-12-14

//! Universe levels: those in scope, and those that a path writes.

ghost { from Rattle.types.specs.Table use Has };

use super::path::{last_segment, next_term};
use crate::error::Outcome;
use crate::names::{Namespace, Target};
use crate::scope::Scope;
use crate::terms::Arguments;
use crate::{Error, LevelError};
use base::{ItemId, Name, SmallVec, Span, checked};
use std::marker::Model;
use syntax::{
    ArithmeticOp, BinaryOp, Expr, ExprKind, Generic, GenericArgument, GenericKind, Ident, List,
    Literal, Path, Predicate, Segment, SegmentArguments, StatementKind, TypeKind,
};
use types::proved::Inference;
use types::{
    Generics, Head, Item, ItemKind, Level, LevelParameter, LevelParameters, Parameter, Ty,
};
use walk::Preorder;

#[derive(Drop)]
pub(crate) struct Levels<'a> {
    logic: Option<&'a str>,
    /// Which of the levels that are yet to be declared is the logic's.
    logic_to_declare: Option<&'a str>,
    least: Level,
    further: Vec<Further<'a>>,
    inherited: u32,
    logic_position: Option<u32>,
    /// Whether a path has to write them, as in the head of a type, a trait or an impl that names the logic's.
    are_written: bool,
    /// But not this trait's, in an impl that `std` derives.
    derived_trait: Option<ItemId>,
    /// Those that a body's latest path wrote for a function or for its trait.
    latest: SmallVec<Option<Level>>,
}

/// No contract reads them.
impl<'a> Model for Levels<'a> {
    ghost Value = { Unit {0} };

    ghost Levels = {
        λ logic logic_to_declare least further inherited logic_position are_written derived_trait latest. tt
    };
}

#[derive(Clone, Copy)]
struct Further<'a> {
    name: &'a str,
    binder: ItemId,
    least: Level,
}

impl<'a> Levels<'a> {
    pub(super) fn new() -> Self {
        Levels {
            logic: None,
            logic_to_declare: None,
            least: Level::ZERO,
            further: Vec::new(),
            inherited: 0,
            logic_position: None,
            are_written: false,
            derived_trait: None,
            latest: SmallVec::new(),
        }
    }

    pub(super) fn inherited(generics: &'a Generics) -> Self {
        let mut levels = Levels::new();
        levels.logic = generics.level().map(|it| it.as_str());
        levels.least = generics.least_level();
        for parameter in generics.levels() {
            levels.further.push(Further {
                name: parameter.name().as_str(),
                binder: parameter.binder(),
                least: parameter.least(),
            });
        }
        levels.inherited = checked::to_u32(levels.count());
        levels
    }

    fn for_member(&self) -> Self {
        Levels {
            logic: self.logic,
            logic_to_declare: None,
            least: self.least,
            further: self.further.to_vec(),
            inherited: checked::to_u32(self.count()),
            logic_position: None,
            are_written: false,
            derived_trait: None,
            latest: SmallVec::new(),
        }
    }

    fn are_written_for(&self, item: ItemId) -> bool {
        self.are_written && self.derived_trait != Some(item)
    }

    /// How many further levels there are.
    pub(super) fn count(&self) -> usize {
        self.further.len()
    }

    pub(super) fn export(&self) -> LevelParameters {
        self.export_with(self.inherited)
    }

    /// For an item that isn't a member.
    pub(super) fn export_alone(&self) -> LevelParameters {
        self.export_with(0)
    }

    fn export_with(&self, inherited: u32) -> LevelParameters {
        let mut further = Vec::with_capacity(self.count());
        for it in &self.further {
            further.push(LevelParameter::new(Name::new(it.name), it.binder, it.least));
        }
        LevelParameters::new(
            self.logic.map(|it| Name::new(it)),
            self.least,
            further,
            inherited,
            self.logic_position,
        )
    }

    fn declare(
        &mut self,
        generics: List<'a, Generic<'a>>,
        predicates: List<'a, Predicate<'a>>,
        binder: Option<ItemId>,
    ) -> Outcome<()> {
        if let Some(name) = logic_in(predicates) {
            self.take_logic(generics, name)?;
        }
        for index in 0..generics.len() {
            if let GenericKind::Level = generics.element(index).kind() {
                self.add(generics.element(index).name(), binder)?;
            }
        }
        for index in 0..predicates.len() {
            if let Predicate::LevelBound { name, least } = predicates.element(index) {
                self.bound(name, least)?;
            }
        }
        Ok(())
    }

    fn take_logic(&mut self, generics: List<'a, Generic<'a>>, name: Ident<'a>) -> Outcome<()> {
        if !binds_level(generics, Some(name.as_str())) {
            return Err((name.span(), Error::Level(LevelError::UnboundLogic)));
        } else if self.logic.is_some() {
            return Err((name.span(), Error::Level(LevelError::SecondLogic)));
        }
        self.logic_to_declare = Some(name.as_str());
        Ok(())
    }

    fn add(&mut self, written: Ident<'a>, binder: Option<ItemId>) -> Outcome<()> {
        let (name, count) = (written.as_str(), checked::to_u32(self.count()));
        if self.named(name).is_some() {
            return Err((written.span(), Error::DuplicateName));
        } else if self.logic_to_declare == Some(name) {
            self.logic = self.logic_to_declare.take();
            self.logic_position = Some(count.saturating_sub(self.inherited));
            self.are_written = true;
            return Ok(());
        }

        let level = Level::declared(count).ok_or((
            written.span(),
            Error::Level(LevelError::TooManyLevels),
        ))?;
        self.further.push(Further {
            name,
            binder: binder.ok_or((written.span(), Error::Internal))?,
            least: Level::ZERO,
        });
        self.least = self.least.max(level);
        Ok(())
    }

    /// `name >= least`
    fn bound(&mut self, name: Ident<'a>, least: Expr<'a>) -> Outcome<()> {
        if self.named(name.as_str()).is_none() {
            return Err((name.span(), Error::Level(LevelError::UnknownLevel)));
        }
        let bound = self
            .evaluate(only_value(least).unwrap_or(least))
            .ok_or((name.span(), Error::Level(LevelError::ExpectedLevel)))?;
        let index = self.index_of(name.as_str());
        if !names_only_first(bound, index.unwrap_or(limits::MAX_LEVELS)) {
            return Err((name.span(), Error::Level(LevelError::LaterLevelInBound)));
        }

        match index.and_then(|it| self.further.get_mut(it as usize)) {
            Some(level) => level.least = level.least.max(bound),
            None => self.least = self.least.max(bound),
        }
        Ok(())
    }

    /// Whether these meet an item's bounds. A number may be above the logic's level, since a
    /// contract takes the bounds of what it names.
    fn are_allowed(&self, generics: &Generics, given: &[Option<Level>]) -> Option<bool> {
        let bare = Some(Level::LOGIC);
        let mut below_logic = generics.least_level().at(given, bare)?;
        for (index, parameter) in generics.levels().iter().enumerate() {
            let level = given.get(index).copied().unwrap_or(bare)?;
            let least = parameter.least().at(given, bare)?;
            if !least.is_at_most(self.with_all_below(level)?) {
                return Some(false);
            }
            below_logic = below_logic.max(level);
        }
        let logic = self.with_all_below(Level::LOGIC)?;
        Some(below_logic.without_constant().is_at_most(logic))
    }

    /// The same level, with all that the bounds put below it.
    fn with_all_below(&self, level: Level) -> Option<Level> {
        let mut all = level;
        if let Some(added) = level.above_logic() {
            all = all.max(self.least.plus(added)?);
        }
        // A bound names only earlier levels.
        for index in (0..self.count()).rev() {
            if let Some(added) = all.above_declared(checked::to_u32(index)) {
                all = all.max(self.further.get(index)?.least.plus(added)?);
            }
        }
        Some(all)
    }

    fn named(&self, name: &str) -> Option<Level> {
        if self.logic == Some(name) {
            return Some(Level::LOGIC);
        }
        Level::declared(self.index_of(name)?)
    }

    fn index_of(&self, name: &str) -> Option<u32> {
        let index = self.further.iter().position(|it| it.name == name)?;
        Some(checked::to_u32(index))
    }

    /// A name, a number or a block.
    fn read(&self, written: GenericArgument<'_>) -> Option<Level> {
        match written {
            GenericArgument::Type(_) => self.named(name_in(written)?.as_str()),
            GenericArgument::Literal(value) => Level::number(number_in(value)?),
            GenericArgument::Const(value) => self.evaluate(only_value(value)?),
            _ => None,
        }
    }

    fn evaluate(&self, whole: Expr<'_>) -> Option<Level> {
        // Adding to the greatest of some levels adds to each.
        let (mut greatest, mut left) = (Level::ZERO, vec![(whole, 0u32)]);
        while let Some((part, more)) = left.pop() {
            let level = match part.kind() {
                ExprKind::Path(path) => self.named(path.as_ident()?.as_str())?,
                ExprKind::Binary {
                    op: BinaryOp::Arithmetic(ArithmeticOp::Add),
                    left: base,
                    right,
                } => {
                    left.push((base, more.checked_add(number_in(right)?)?));
                    continue;
                }
                ExprKind::Call { callee, arguments } if is_max(callee) && arguments.len() > 1 => {
                    for index in 0..arguments.len() {
                        left.push((arguments.element(index), more));
                    }
                    continue;
                }
                _ => Level::number(number_in(part)?)?,
            };
            greatest = greatest.max(level.plus(more)?);
        }
        Some(greatest)
    }
}

impl<'a> Scope<'a> {
    ghost { from Rattle.resolve.specs.Scopes use Stays };
    ghost { from Rattle.types.specs.Table use Has };

    pub(super) fn is_level(&self, name: &str) -> bool {
        self.levels.named(name).is_some()
    }

    pub(super) fn inherit_levels(&mut self, owner: &Scope<'a>)
        ensures { Stays self.old self.new }
    {
        self.levels = owner.levels.for_member();
    }

    /// Declares the levels with their bounds, which the item's types are then held to.
    pub(super) fn declare_levels(
        &mut self,
        generics: List<'a, Generic<'a>>,
        predicates: List<'a, Predicate<'a>>,
    ) -> Outcome<()>
        ensures { Stays self.old self.new }
    {
        let binder = self.site.map(|it| it.0);
        self.levels.declare(generics, predicates, binder)
    }

    /// An impl that passes one of its levels as its trait's logic level gives that its name.
    pub(crate) fn take_logic_of_trait(
        &mut self,
        path: Path<'a>,
        generics: List<'a, Generic<'a>>,
        predicates: List<'a, Predicate<'a>>,
    ) -> Outcome<()>
        ensures { Stays self.old self.new }
    {
        if !binds_level(generics, None) {
            return Ok(());
        }
        // Resolving the bound reports what is wrong with the path.
        let Ok(Target::Item(id)) = self.whole_path(path, Namespace::Types) else {
            return Ok(());
        };
        let Some(position) = self
            .items()
            .find(id)
            .and_then(|it| it.generics().logic_position())
        else {
            return Ok(());
        };

        if let Some(name) = logic_in(predicates) {
            // A derive is expanded before any trait is known, so it can't tell whether to pass the level.
            if is_from_std_macro(path) {
                self.levels.derived_trait = Some(id);
                return Ok(());
            }
            return Err((name.span(), Error::Level(LevelError::MisplacedLogic)));
        }
        match argument_at(last_segment(path), position as usize).and_then(name_in) {
            Some(name) if binds_level(generics, Some(name.as_str())) => self
                .levels
                .take_logic(generics, name),
            _ => Ok(()),
        }
    }

    pub(crate) fn refuse_further_levels(&self, generics: List<'a, Generic<'a>>) -> Outcome<()> {
        for index in 0..generics.len() {
            let (kind, name) = (
                generics.element(index).kind(),
                generics.element(index).name(),
            );
            if matches!(kind, GenericKind::Level) && self.levels.logic != Some(name.as_str()) {
                return Err((name.span(), Error::Level(LevelError::MisplacedFurtherLevel)));
            }
        }
        Ok(())
    }

    /// How many of a segment's first arguments, after the lifetimes, are meant as levels. A path
    /// writes all of the item's own or none.
    pub(super) fn level_argument_count(&self, item: &Item, segment: Segment<'a>) -> usize {
        let count = item.generics().written_level_count();
        if count == 0 {
            return 0;
        }
        let mut position = 0;
        let Some(first) = next_term(item, segment, &mut position) else {
            return 0;
        };

        let mut written = 1usize;
        while next_term(item, segment, &mut position).is_some() {
            written = written.saturating_add(1);
        }
        let (terms, has_const) = own_terms(item);
        let is_certain = match (first, self.levels.read(first)) {
            (GenericArgument::Type(_), level) => level.is_some(),
            (_, Some(level)) if !level.is_number() => true,
            _ => !has_const,
        };
        if is_certain || written == count.saturating_add(terms) {
            count
        } else {
            0
        }
    }

    /// Sets the levels that the segment writes for the item's further levels, and gives how many
    /// of its arguments are levels.
    pub(crate) fn set_levels(
        &self,
        types: &Inference,
        item: &Item,
        segment: Segment<'a>,
        arguments: &mut Arguments,
    ) -> Outcome<usize>
        ensures { arguments.new.terms ≡ arguments.old.terms }
    {
        let (span, generics) = (segment.name().span(), item.generics());
        let count = match segment.arguments() {
            SegmentArguments::LevelFn { levels, .. } => levels.len(),
            _ => self.level_argument_count(item, segment),
        };
        self.refuse_levels_from(segment, count)?;
        if count == 0
            && self.levels.are_written_for(item.id())
            && generics.written_level_count() > 0
        {
            return Err((span, Error::Level(LevelError::MissingLevel)));
        } else if count > 0 && count != generics.written_level_count() {
            return Err((span, Error::Level(LevelError::WrongLevelCount)));
        } else if count > 0 {
            arguments.levels = self.level_arguments(types, generics, segment)?;
        }

        self.check_levels(generics, arguments.levels.as_slice(), span)?;
        Ok(count)
    }

    /// The prover does this for a body, once it has inferred the rest.
    fn check_levels(&self, of: &Generics, given: &[Option<Level>], span: Span) -> Outcome<()> {
        if self.is_body || of.levels().is_empty() {
            return Ok(());
        }
        match self.levels.are_allowed(of, given) {
            Some(true) => Ok(()),
            Some(false) => Err((span, Error::Level(LevelError::UnmetLevelBound))),
            None => Err((span, Error::Level(LevelError::LevelTooHigh))),
        }
    }

    /// The same, for an impl that a header uses. No level in it is above what it asks of the logic's,
    /// so this also finds each that would be too high.
    pub(super) fn allows_levels(
        &self,
        types: &Inference,
        of: &Generics,
        given: &[Option<Level>],
    ) -> bool {
        let checked = self.check_levels(of, given, Span::new(0, 0));
        if let Err((_, Error::Level(LevelError::LevelTooHigh))) = checked {
            types.give_up_at(limits::Limit::LevelOffset);
        }
        checked.is_ok()
    }

    /// Those of the item's block are bare.
    fn level_arguments(
        &self,
        types: &Inference,
        generics: &Generics,
        segment: Segment<'a>,
    ) -> Outcome<SmallVec<Option<Level>>> {
        let (mut levels, span) = (SmallVec::new(), segment.name().span());
        for _ in 0..generics.inherited_levels() {
            levels.push(types.bare_level());
        }
        for position in 0..generics.written_level_count() {
            let written = argument_at(segment, position).ok_or((
                span,
                Error::Level(LevelError::WrongLevelCount),
            ))?;
            if generics.logic_position() != Some(checked::to_u32(position)) {
                levels.push(self.level_argument(written, span)?);
            } else if !is_inferred(written)
                && self.level_argument(written, span)? != Some(Level::LOGIC)
            {
                return Err((span, Error::Level(LevelError::ExpectedLogic)));
            }
        }
        Ok(levels)
    }

    fn refuse_levels_from(&self, segment: Segment<'a>, first: usize) -> Outcome<()> {
        let mut position = first;
        while let Some(written) = argument_at(segment, position) {
            if let Some(name) = name_in(written)
                && self.is_level(name.as_str())
            {
                return Err((
                    segment.name().span(),
                    Error::Level(LevelError::WrongLevelCount),
                ));
            }
            position = position.saturating_add(1);
        }
        Ok(())
    }

    /// The `m` of `fn<m>(A)`.
    pub(super) fn pointer_level(
        &self,
        types: &Inference,
        written: List<'a, GenericArgument<'a>>,
        span: Span,
    ) -> Outcome<Option<Level>> {
        match written.len() {
            0 => Ok(types.bare_level()),
            1 => self.at_most_logic(self.level_argument(written.element(0), span)?, span),
            _ => Err((span, Error::Level(LevelError::WrongLevelCount))),
        }
    }

    fn at_most_logic(&self, given: Option<Level>, span: Span) -> Outcome<Option<Level>> {
        if let (Some(level), Some(logic)) = (given, self.levels.with_all_below(Level::LOGIC))
            && !level.without_constant().is_at_most(logic)
        {
            return Err((span, Error::Level(LevelError::UnmetLevelBound)));
        }
        Ok(given)
    }

    /// Whether the structs and enums in the type are at the item's own levels, each once and in order,
    /// with no bound added.
    pub(crate) fn is_at_any_levels(&self, types: &Inference, ty: Ty) -> bool
        requires { Has types.now.table ty }
    {
        let (mut walk, mut any) = (Preorder::new(ty), AnyLevels::new(&self.levels));
        while let Some(part) = walk.next() {
            if let Head::Named(id) = types.head(part)
                && let Some(item) = self.items().find(id)
                && !any.add(item.generics(), types.levels(part))
            {
                return false;
            }
            walk.enter(types.children(part));
        }
        any.adds_nothing()
    }

    fn level_argument(&self, written: GenericArgument<'a>, span: Span) -> Outcome<Option<Level>> {
        if !is_inferred(written) {
            let level = self.levels.read(written);
            Ok(Some(level.ok_or((span, Error::Level(LevelError::ExpectedLevel)))?))
        } else if self.is_body {
            Ok(None)
        } else {
            Err((span, Error::InferredInHeader))
        }
    }

    /// Keeps those that a body's path wrote.
    pub(crate) fn note_levels(&mut self, written: &[Option<Level>])
        ensures { Stays self.old self.new }
    {
        if written.iter().any(|it| it.is_some()) {
            self.levels.latest = either(written, self.levels.latest.as_slice());
        }
    }

    /// Forgets the levels and the lifetimes that the latest path wrote.
    pub(crate) fn forget_written(&mut self)
        ensures { Stays self.old self.new }
    {
        self.levels.latest.truncate(0);
        self.latest_lifetimes.clear();
    }

    pub(crate) fn latest_levels(&self) -> &[Option<Level>] {
        self.levels.latest.as_slice()
    }

    /// From here on, a path may leave them out, as in a function's signature.
    pub(crate) fn allow_bare_levels(&mut self)
        ensures { Stays self.old self.new }
    {
        self.levels.are_written = false;
    }
}

/// An item's own further levels.
#[inline(always)]
pub(crate) fn declared_levels(count: usize) -> SmallVec<Option<Level>> {
    let mut levels = SmallVec::new();
    for index in 0..checked::to_u32(count) {
        levels.push(Level::declared(index));
    }
    levels
}

/// Each of the first, or else the second's.
pub(super) fn either(first: &[Option<Level>], second: &[Option<Level>]) -> SmallVec<Option<Level>> {
    let mut levels = SmallVec::new();
    for index in 0..first.len().max(second.len()) {
        let other = second.get(index).copied().flatten();
        levels.push(first.get(index).copied().flatten().or(other));
    }
    levels
}

/// Whether it starts with `std`'s own `$crate`.
fn is_from_std_macro(path: Path<'_>) -> bool {
    match path.segments().get(0) {
        Some(first) => first.name().origin() == syntax::Origin::Crate(ItemId::root("std")),
        None => false,
    }
}

fn logic_in<'a>(predicates: List<'a, Predicate<'a>>) -> Option<Ident<'a>> {
    for index in 0..predicates.len() {
        if let Predicate::Logic { name } = predicates.element(index) {
            return Some(name);
        }
    }
    None
}

/// What the types in an impl's header ask of its levels.
#[derive(Drop)]
struct AnyLevels {
    /// What each further level is at least, until a type has used it.
    unused: Vec<Option<Level>>,
    next: u32,
    written: Level,
    /// What the logic's level has to be at least in any case.
    needed: Level,
}

impl AnyLevels {
    fn new(levels: &Levels<'_>) -> Self {
        let (mut unused, mut needed) = (Vec::new(), Level::ZERO);
        for it in &levels.further {
            needed = needed.max(Level::declared(checked::to_u32(unused.len())).unwrap_or(needed));
            unused.push(Some(it.least));
        }
        AnyLevels {
            unused,
            next: 0,
            written: levels.least.without_constant(),
            needed,
        }
    }

    fn add(&mut self, of_type: &Generics, given: &[Option<Level>]) -> bool {
        if given.len() != of_type.levels().len() {
            return false;
        }
        for (parameter, &level) in of_type.levels().iter().zip(given) {
            let index = level.and_then(|it| it.as_declared()).unwrap_or(u32::MAX);
            let Some(least) = self.unused.get_mut(index as usize) else {
                return false;
            };
            if index != self.next || least.take() != parameter.least().at(given, None) {
                return false;
            }
            self.next = index.saturating_add(1);
        }
        let least = of_type.least_level().at(given, None);
        self.needed = self.needed.max(least.unwrap_or(Level::ZERO));
        true
    }

    fn adds_nothing(&self) -> bool {
        self.next as usize == self.unused.len() && self.written.is_at_most(self.needed)
    }
}

/// Whether it binds a level, and one with this name if one is given.
fn binds_level(generics: List<'_, Generic<'_>>, name: Option<&str>) -> bool {
    for index in 0..generics.len() {
        let generic = generics.element(index);
        if matches!(generic.kind(), GenericKind::Level)
            && name.is_none_or(|it| it == generic.name().as_str())
        {
            return true;
        }
    }
    false
}

/// Counting after the lifetimes.
fn argument_at(segment: Segment<'_>, position: usize) -> Option<GenericArgument<'_>> {
    let (SegmentArguments::Angle(written)
    | SegmentArguments::LevelFn {
        levels: written,
        ..
    }) = segment.arguments()
    else {
        return None;
    };
    let mut first = 0;
    while let Some(GenericArgument::Lifetime(_)) = written.get(first) {
        first = first.saturating_add(1);
    }
    written.get(first.saturating_add(position))
}

/// How many types and constants a path may write for the item, and whether any is a constant.
fn own_terms(item: &Item) -> (usize, bool) {
    let generics = item.generics();
    let first = match item.kind() {
        ItemKind::Trait(_) => 1,
        _ => generics.inherited() as usize,
    };
    let (mut count, mut has_const) = (0usize, false);
    for parameter in generics.parameters().iter().skip(first) {
        if !matches!(parameter, Parameter::Witness(_)) && !parameter.is_impl_trait() {
            count = count.saturating_add(1);
            has_const |= matches!(parameter, Parameter::Const(_));
        }
    }
    (count, has_const)
}

fn names_only_first(level: Level, count: u32) -> bool {
    for index in count..limits::MAX_LEVELS {
        if level.above_declared(index).is_some() {
            return false;
        }
    }
    level.above_logic().is_none()
}

fn name_in(written: GenericArgument<'_>) -> Option<Ident<'_>> {
    if let GenericArgument::Type(ty) = written
        && let TypeKind::Path(path) = ty.kind()
    {
        return path.as_ident();
    }
    None
}

fn is_inferred(written: GenericArgument<'_>) -> bool {
    matches!(written, GenericArgument::Type(ty) if matches!(ty.kind(), TypeKind::Inferred))
}

fn number_in(value: Expr<'_>) -> Option<u32> {
    let ExprKind::Literal(token) = value.kind() else {
        return None;
    };
    match token.value() {
        Ok(Literal::Integer { value, suffix: "" }) if value <= limits::MAX_LEVEL_BOUND =>
            u32::try_from(value).ok(),
        _ => None,
    }
}

fn is_max(callee: Expr<'_>) -> bool {
    matches!(callee.kind(), ExprKind::Path(path) if path.as_ident().is_some_and(|it| it.as_str() == "max"))
}

/// The `e` of `{ e }`.
fn only_value(written: Expr<'_>) -> Option<Expr<'_>> {
    if let ExprKind::Block { label: None, block } = written.kind()
        && block.statements().len() == 1
        && let StatementKind::Expr {
            value,
            has_semicolon: false,
        } = block.statements().element(0).kind()
    {
        return Some(value);
    }
    None
}
