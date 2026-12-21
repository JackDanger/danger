// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the instances of items with further levels that a crate or a program uses.
//!
//! An antt definition can take levels, but no term can range over them, so a theorem lists instances. A
//! crate's theorem has those that its own items use, and the verdict adds those that the crates above ask
//! for. Nothing here is trusted.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.prover.specs.Formats.InstancesLeveled use format as format_of_Leveled };
ghost { from Rattle.prover.specs.Formats.InstancesScheme use format as format_of_Scheme };

use crate::{Error, Theorem};
use antt::Term;
use base::{IdVec, ItemId, ItemPath, Name, checked};
use codegen::Unit;
use encoding::{DecodeError, Decoder, Encode, Encoder};
use goals::{Asked, Instance, Plan, at_levels, linking, names_a_parameter};
use quote::quote_id;
use statements::list;
use std::collections::{BTreeMap, BTreeSet};
use types::Level;

/// An item, and the number of one of its instances.
type Numbered = (ItemId, u64);

/// What the verdict needs for those items.
#[derive(Drop)]
pub struct Leveled {
    schemes: IdVec<(), Scheme>,
    proved: IdVec<(), Numbered>,
    /// Those of the crates below, except any at the logic's level, which those crates' theorems have.
    imported: IdVec<(), Numbered>,
}

/// What `Library::Gathered` defines for an item, at any levels.
#[derive(Drop)]
pub struct Scheme {
    id: ItemId,
    name: Name,
    level_count: u32,
    /// A function's `RankedFunction`s.
    proofs: IdVec<(), Name>,
    /// A type's `Meaning`.
    meaning: Option<Name>,
    /// An opaque type's hidden parts, which come after this many types that the theorem hides.
    pick: Option<(u32, Name)>,
    asked: IdVec<(), (ItemId, IdVec<(), Level>)>,
}

/// What the verdict has of a crate's instances.
#[derive(Drop)]
pub struct Added {
    /// The `RankedFunction`s that the crate's theorem lacks.
    pub proofs: Vec<Term>,
    /// The same for `Meaning`s.
    pub meanings: Vec<Term>,
    picks: Vec<(u32, Name, Vec<Level>)>,
}

/// The instances in a crate's own theorem.
#[derive(Drop)]
pub struct Own {
    /// Where the schemes are defined.
    library: ItemPath,
    leveled: Leveled,
    instances: BTreeMap<ItemId, Vec<Instance>>,
}

impl Leveled {
    #[never_panics]
    pub fn none() -> Self {
        Leveled {
            schemes: IdVec::new(),
            proved: IdVec::new(),
            imported: IdVec::new(),
        }
    }

    /// The names that the verdict may cite.
    #[never_panics]
    pub fn definitions(&self) -> Vec<&Name> {
        let mut names = Vec::new();
        for scheme in self.schemes.as_slice() {
            names.extend(scheme.proofs.as_slice());
            names.extend(scheme.meaning.as_ref());
            names.extend(scheme.pick.as_ref().map(|it| &it.1));
        }
        names
    }

    /// Stops asking the crates below for instances of any other items.
    #[never_panics]
    pub fn ask_only_for(&mut self, items: &BTreeSet<ItemId>) {
        let mut asked = self.imported.as_slice().to_vec();
        asked.retain(|it| items.contains(&it.0));
        self.imported = IdVec::from_vec(asked);
    }
}

impl Encode for Leveled {
    ghost format = { format_of_Leveled };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.schemes.encode(out);
        self.proved.encode(out);
        self.imported.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let schemes = IdVec::decode(input)?;
        let proved = IdVec::decode(input)?;
        let imported = IdVec::decode(input)?;
        Ok(Leveled {
            schemes,
            proved,
            imported,
        })
    }
}

impl Scheme {
    #[never_panics]
    pub fn new(plan: &Plan<'_>, id: ItemId, name: &str) -> Self {
        Scheme {
            id,
            name: Name::new(name),
            level_count: checked::to_u32(plan.level_count(id)),
            proofs: IdVec::new(),
            meaning: None,
            pick: None,
            asked: IdVec::new(),
        }
    }

    #[never_panics]
    pub fn add_proof(&mut self, name: &str) {
        self.proofs.push(Name::new(name));
    }

    #[never_panics]
    pub fn set_meaning(&mut self, name: &str) {
        self.meaning = Some(Name::new(name));
    }

    #[never_panics]
    pub fn set_pick(&mut self, position: u32, name: &str) {
        self.pick = Some((position, Name::new(name)));
    }

    #[never_panics]
    pub fn ask(&mut self, all: &[Asked]) {
        for it in all {
            self.asked
                .push((it.item, IdVec::from_vec(it.levels.clone())));
        }
    }

    #[never_panics]
    fn asked(&self) -> Vec<Asked> {
        let mut all = Vec::new();
        for (item, levels) in self.asked.as_slice() {
            let (item, levels) = (*item, levels.as_slice().to_vec());
            all.push(Asked { item, levels });
        }
        all
    }

    #[never_panics]
    fn proofs_at(&self, library: &ItemPath, instance: Instance) -> Vec<Term> {
        let (asked, levels) = (self.asked(), instance.levels(self.level_count as usize));
        let mut all = Vec::new();
        for name in self.proofs.as_slice() {
            let proof = at_levels(Term::global(library, name.as_str()), &levels);
            all.push(as_linked(proof, &asked, instance));
        }
        all
    }

    #[never_panics]
    fn meaning_at(&self, library: &ItemPath, instance: Instance) -> Option<Term> {
        let meaning = Term::global(library, self.meaning.as_ref()?.as_str());
        Some(at_levels(meaning, &instance.levels(self.level_count as usize)))
    }
}

impl Encode for Scheme {
    ghost format = { format_of_Scheme };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.id.encode(out);
        self.name.encode(out);
        self.level_count.encode(out);
        self.proofs.encode(out);
        self.meaning.encode(out);
        self.pick.encode(out);
        self.asked.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let id = ItemId::decode(input)?;
        let name = Name::decode(input)?;
        let level_count = u32::decode(input)?;
        let proofs = IdVec::decode(input)?;
        let meaning = Option::decode(input)?;
        let pick = Option::decode(input)?;
        let asked = IdVec::decode(input)?;
        Ok(Scheme {
            id,
            name,
            level_count,
            proofs,
            meaning,
            pick,
            asked,
        })
    }
}

impl Own {
    /// `plain` has what each of the crate's other items uses with levels.
    #[never_panics]
    pub fn find(
        plan: &Plan<'_>,
        library: ItemPath,
        schemes: Vec<Scheme>,
        plain: &[(String, Vec<Asked>)],
    ) -> Result<Own, Error> {
        let mut wanted = Vec::new();
        for (name, asked) in plain {
            add_callees(name, asked, Instance::LOGIC, &mut wanted)?;
        }
        for scheme in &schemes {
            match plan.first_instance(scheme.id) {
                Some(instance) => wanted.push((scheme.id, instance)),
                None => return Err(Error::LevelTooHigh(scheme.name.clone())),
            }
        }

        let mut instances = BTreeMap::new();
        let (found, mut others) = close(&schemes, wanted, Known::default())?;
        others.retain(|it| it.1 != Instance::LOGIC);
        let mut proved = Vec::new();
        for (scheme, instance) in found {
            proved.push((scheme.id, instance));
            instances
                .entry(scheme.id)
                .or_insert(Vec::new())
                .push(instance);
        }

        let leveled = Leveled {
            proved: numbers_of(proved),
            imported: numbers_of(others),
            schemes: IdVec::from_vec(schemes),
        };
        Ok(Own {
            library,
            leveled,
            instances,
        })
    }

    /// An item with no further levels has just one.
    #[never_panics]
    pub fn of(&self, plan: &Plan<'_>, item: ItemId) -> Vec<Instance> {
        match self.instances.get(&item) {
            _ if plan.level_count(item) == 0 => vec![Instance::LOGIC],
            Some(all) => all.clone(),
            None => Vec::new(),
        }
    }

    /// Those of the types in `mir`, each with its type.
    #[never_panics]
    pub fn meanings(&self, mir: &Unit) -> Vec<(ItemId, Term)> {
        let mut all = Vec::new();
        for scheme in self.leveled.schemes.as_slice() {
            if scheme.meaning.is_none() || mir.declaration(scheme.id).is_none() {
                continue;
            }
            for instance in self.instances.get(&scheme.id).into_iter().flatten() {
                if let Some(meaning) = scheme.meaning_at(&self.library, *instance) {
                    all.push((scheme.id, meaning));
                }
            }
        }
        all
    }

    /// Those of a function with further levels, as `RankedFunction`s.
    #[never_panics]
    pub fn proofs(&self, function: ItemId) -> Vec<Term> {
        let mut all = Vec::new();
        for scheme in self.leveled.schemes.as_slice() {
            if scheme.id == function {
                for instance in self.instances.get(&function).into_iter().flatten() {
                    all.append(&mut scheme.proofs_at(&self.library, *instance));
                }
            }
        }
        all
    }

    #[never_panics]
    pub fn into_leveled(self) -> Leveled {
        let Own { leveled, .. } = self;
        leveled
    }
}

impl Added {
    /// The picks that come after this many hidden types.
    #[never_panics]
    pub fn picks(&self, library: &ItemPath, position: u32) -> Vec<Term> {
        let mut all = Vec::new();
        for (after, name, levels) in &self.picks {
            if *after == position {
                all.push(at_levels(Term::global(library, name.as_str()), levels));
            }
        }
        all
    }
}

/// One for each theorem, by position. Each comes after those that it imports from.
#[never_panics]
pub fn find_added(stacked: &[(usize, &Theorem)]) -> Result<Vec<Added>, Error> {
    let (mut added, mut wanted) = (BTreeMap::new(), Vec::new());
    for (position, theorem) in stacked.iter().rev() {
        let leveled = &theorem.leveled;
        let known = Known {
            has_logic: true,
            others: BTreeSet::from_iter(instances_of(&leveled.proved)),
        };
        let (found, mut others) = close(leveled.schemes.as_slice(), wanted, known)?;

        let (mut proofs, mut meanings) = (Vec::new(), Vec::new());
        let library = theorem.exported();
        let mut all = instances_of(&leveled.proved);
        for (scheme, instance) in found {
            proofs.append(&mut scheme.proofs_at(&library, instance));
            meanings.extend(scheme.meaning_at(&library, instance));
            all.push((scheme.id, instance));
        }
        let picks = picks_among(leveled.schemes.as_slice(), &all);
        let more = Added {
            proofs,
            meanings,
            picks,
        };
        added.insert(*position, more);

        others.append(&mut instances_of(&leveled.imported));
        wanted = others;
    }
    Ok(added.into_values().collect())
}

/// In the order of the schemes.
#[never_panics]
fn picks_among(schemes: &[Scheme], instances: &Wanted) -> Vec<(u32, Name, Vec<Level>)> {
    let mut picks = Vec::new();
    for scheme in schemes {
        if let Some((position, name)) = &scheme.pick {
            for (_, instance) in instances.iter().filter(|it| it.0 == scheme.id) {
                let levels = instance.levels(scheme.level_count as usize);
                picks.push((*position, name.clone(), levels));
            }
        }
    }
    picks
}

/// A `RankedFunction` at this instance's levels, with the link's keys for its uses in place of its goal's.
#[never_panics]
pub fn as_linked(proof: Term, asked: &[Asked], instance: Instance) -> Term {
    let mut numbers = BTreeMap::<ItemId, Vec<u64>>::new();
    for it in asked {
        let number = instance.of_callee(&it.levels).map_or(0, |it| it.number());
        numbers.entry(it.item).or_insert(Vec::new()).push(number);
    }

    let mut changed = Vec::new();
    for (callee, all) in numbers {
        if all.as_slice() != [0] {
            let all = all.into_iter().map(|it| Term::Number(it)).collect();
            changed.push(Term::pair(quote_id(callee), list(all)));
        }
    }
    let leveled = if !changed.is_empty() || asked.iter().any(|it| names_a_parameter(&it.levels)) {
        linking("with_levels").apply(list(changed)).apply(proof)
    } else {
        proof
    };

    if instance == Instance::LOGIC {
        leveled
    } else {
        linking("ranked_at")
            .apply(Term::Number(instance.number()))
            .apply(leveled)
    }
}

type Wanted = Vec<(ItemId, Instance)>;

#[derive(Default, Drop)]
struct Known {
    /// Whether every instance at the logic's level is.
    has_logic: bool,
    others: BTreeSet<(ItemId, Instance)>,
}

/// The instances of these items that `pending` leads to, other than those that are `known`, and then
/// those of any other item. It ends, since levels have a limit.
#[never_panics]
fn close<'s>(
    schemes: &'s [Scheme],
    mut pending: Wanted,
    mut known: Known,
) -> Result<(Vec<(&'s Scheme, Instance)>, Wanted), Error> {
    let by_id: BTreeMap<ItemId, &Scheme> = BTreeMap::from_iter(
        schemes.iter().map(|it| (it.id, it)),
    );
    let (mut found, mut others) = (Vec::new(), Vec::new());

    while let Some((id, instance)) = pending.pop() {
        if known.has_logic && instance == Instance::LOGIC || !known.others.insert((id, instance)) {
            continue;
        }
        match by_id.get(&id) {
            Some(scheme) => {
                add_callees(
                    scheme.name.as_str(),
                    &scheme.asked(),
                    instance,
                    &mut pending,
                )?;
                found.push((*scheme, instance));
            }
            None => others.push((id, instance)),
        }
    }
    Ok((found, others))
}

#[never_panics]
fn add_callees(
    function: &str,
    asked: &[Asked],
    instance: Instance,
    wanted: &mut Wanted,
) -> Result<(), Error> {
    for it in asked {
        match instance.of_callee(&it.levels) {
            Some(callee) => wanted.push((it.item, callee)),
            None => return Err(Error::LevelTooHigh(Name::new(function))),
        }
    }
    Ok(())
}

#[never_panics]
fn numbers_of(instances: Wanted) -> IdVec<(), Numbered> {
    IdVec::from_vec(
        instances
            .into_iter()
            .map(|(id, instance)| (id, instance.number()))
            .collect(),
    )
}

#[never_panics]
fn instances_of(numbers: &IdVec<(), Numbered>) -> Wanted {
    numbers
        .as_slice()
        .iter()
        .map(|(id, number)| (*id, Instance::from_number(*number)))
        .collect()
}
