// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Says which marks would close the goals that need a guarantee which some function doesn't give.

use crate::Crate;
use crate::headers::crate_attribute;
use base::{ItemId, checked};
use goals::Plan;
use proof_terms::Unpromised;
use std::collections::BTreeMap;
use types::{Head, ImplRef, Item, ItemRef, KindRef, LangItem, Origin, OwnerRef};

#[derive(Clone, Copy)]
struct Marks {
    is_total: bool,
    is_partial: bool,
    never_panics: bool,
}

const UNMARKED: Marks = Marks {
    is_total: false,
    is_partial: false,
    never_panics: false,
};

/// The marks that an author can edit.
#[derive(Drop)]
pub struct WrittenMarks {
    of_crate: Marks,
    derives_are_total: bool,
    /// These two leave out what a macro wrote, and a function whose `spec` replaces its marks.
    of_functions: BTreeMap<ItemId, Marks>,
    of_others: BTreeMap<ItemId, Marks>,
}

/// The goals that one function or macro leads to.
#[derive(Clone, Copy)]
struct Group<'a> {
    first: &'a Unpromised,
    others: usize,
    needs: Needs,
}

#[derive(Clone, Copy)]
struct Needs {
    ending: bool,
    no_panic: bool,
}

impl WrittenMarks {
    pub fn none() -> Self {
        WrittenMarks {
            of_crate: UNMARKED,
            derives_are_total: false,
            of_functions: BTreeMap::new(),
            of_others: BTreeMap::new(),
        }
    }

    pub fn of(source: &Crate<'_>) -> Self {
        let mut written = WrittenMarks::none();
        let Some(root) = source.file(0) else {
            return written;
        };
        let root = root.parsed().file();
        written.of_crate.never_panics = crate_attribute(root, "never_panics").is_some();
        if let Some(total) = crate_attribute(root, "total") {
            written.of_crate.is_total = total.arguments().is_empty();
            written.derives_are_total = true;
        }

        for it in &source.items() {
            let table = match it.item.kind() {
                _ if source.origin_of(checked::to_u32(it.file)).is_some() => continue,
                syntax::ItemKind::Function(function) if has_spec(function) => continue,
                syntax::ItemKind::Function(_) => &mut written.of_functions,
                _ => &mut written.of_others,
            };
            table.insert(it.id, marks_on(it.item));
        }
        written
    }

    /// `marked` is the function whose marks ask for these goals.
    pub fn advice(&self, plan: &Plan<'_>, marked: &Item, goals: &[&Unpromised]) -> String {
        let (mut text, mut is_for_lock) = (String::new(), false);
        let mut needs = Needs {
            ending: false,
            no_panic: false,
        };
        for goal in goals {
            needs = needs.with(goal);
            is_for_lock |= goal.is_for_lock;
        }

        for group in &grouped(goals) {
            let Some(function) = plan.closed().find(group.first.function) else {
                continue;
            };
            text.push_str(&group.reason(function));
            if let Some(edit) = self.edit_to_promise(plan, function, group.needs) {
                text.push_str(&format!("  to rule that out, {edit}\n"));
            }
        }
        if !is_for_lock
            && let Some(edits) = self.edits_to_allow(marked, needs)
        {
            text.push_str(&format!("to let `{}` do that too, {edits}\n", marked.name()));
        }
        text
    }

    fn edit_to_promise(
        &self,
        plan: &Plan<'_>,
        function: ItemRef<'_>,
        needs: Needs,
    ) -> Option<String> {
        if let Some((ty, Origin::Derived)) = type_of(function) {
            let (marks, name) = (self.of_others.get(&ty.id())?, ty.name());
            return match (marks.is_total, self.derives_are_total, marks.is_partial) {
                _ if needs_no_mark(function) => None,
                (false, true, true) => Some(format!("remove `#[partial]` from `{name}`")),
                (false, false, false) => Some(format!(
                    "mark `{name}` `#[total]`, or start the crate with `#![total(derives)]`"
                )),
                _ => None,
            };
        }

        let (marks, name) = (self.of_functions.get(&function.id())?, name_of(function));
        if !plan.is_own(function.id()) || plan.summary(function.id())?.has_guarantees {
            return None;
        }
        Some(if !needs.ending {
            format!("mark {name} `#[never_panics]`")
        } else if marks.is_partial && self.of_crate.is_total {
            format!("remove `#[partial]` from {name}")
        } else {
            format!("mark {name} `#[total]`")
        })
    }

    fn edits_to_allow(&self, marked: &Item, needs: Needs) -> Option<String> {
        let (own, mut edits) = (self.of_functions.get(&marked.id())?, Vec::new());
        if own.is_total {
            edits.push("remove its `#[total]`");
        }
        if needs.no_panic && own.never_panics {
            edits.push("remove its `#[never_panics]`");
        }
        if self.of_crate.is_total && !own.is_partial {
            edits.push("mark it `#[partial]`, which cancels `#![total]`");
        }
        if needs.no_panic && self.of_crate.never_panics {
            edits.push(if statements::is_main(marked) {
                "remove the crate's `#![never_panics]`"
            } else {
                "give it `panics_only_if { ⊤ }`, which replaces `#![never_panics]`"
            });
        }

        let mut text = String::from(edits.pop()?);
        while let Some(earlier) = edits.pop() {
            text = format!("{earlier}, and {text}");
        }
        Some(text)
    }
}

impl Needs {
    fn with(self, goal: &Unpromised) -> Self {
        Needs {
            ending: self.ending || goal.is_about_ending,
            no_panic: self.no_panic || !goal.is_about_ending,
        }
    }
}

impl Group<'_> {
    fn reason(&self, function: ItemRef<'_>) -> String {
        let (first, name) = (self.first, name_of(function));
        let may = match (self.needs.ending, self.needs.no_panic) {
            (true, true) => "run forever or panic",
            (true, false) => "run forever",
            (false, _) => "panic",
        };
        let cause = match &first.in_macro {
            Some(it) => format!("`{}!` uses {name}, whose contract lets it {may}", it.as_str()),
            None => format!("the contract of {name} lets it {may}"),
        };

        let goals = match self.others {
            0 => format!("goal {} is", first.goal),
            others => format!("goal {} and {others} more like it are", first.goal),
        };
        if first.is_callee {
            format!("{cause}\n  so {goals} false, unless that code is never reached\n")
        } else {
            format!("{cause}\n  {goals} about that, as a generic function promises only what its bounds' methods do\n")
        }
    }
}

fn grouped<'a>(goals: &[&'a Unpromised]) -> Vec<Group<'a>> {
    let mut groups = Vec::new();
    for &goal in goals {
        if !add_to_its_group(&mut groups, goal) {
            let needs = Needs {
                ending: goal.is_about_ending,
                no_panic: !goal.is_about_ending,
            };
            groups.push(Group {
                first: goal,
                others: 0,
                needs,
            });
        }
    }
    groups
}

fn add_to_its_group(groups: &mut [Group<'_>], goal: &Unpromised) -> bool {
    for group in groups {
        let first = group.first;
        let is_same_macro = goal.is_callee
            && goal.in_macro.is_some()
            && goal.in_macro == first.in_macro;
        if goal.is_callee == first.is_callee && (goal.function == first.function || is_same_macro) {
            group.others = group.others.saturating_add(1);
            group.needs = group.needs.with(goal);
            return true;
        }
    }
    false
}

fn name_of(function: ItemRef<'_>) -> String {
    let name = function.name();
    match type_of(function) {
        Some((ty, Origin::Derived)) => format!("the derived `{}::{name}`", ty.name()),
        Some((ty, _)) => format!("`{}::{name}`", ty.name()),
        None => format!("`{name}`"),
    }
}

/// For a method of a trait's impl for a named type, that type and how the impl came about.
fn type_of<'a>(function: ItemRef<'a>) -> Option<(&'a Item, Origin)> {
    let owner = impl_of(function)?;
    let Head::Named(ty) = owner.item().get().self_head()? else {
        return None;
    };
    Some((function.items().find(ty)?.get(), owner.get().origin()))
}

/// A derived drop or clone is total with no mark, if its fields allow that.
fn needs_no_mark(derived: ItemRef<'_>) -> bool {
    match impl_of(derived).and_then(|it| it.with_trait()) {
        Some(it) => matches!(it.bound.of.item().lang(), Some(LangItem::Drop | LangItem::Clone)),
        None => false,
    }
}

fn impl_of<'a>(function: ItemRef<'a>) -> Option<ImplRef<'a>> {
    match function.kind() {
        KindRef::Function(it) if let OwnerRef::Impl(owner) = it.owner() => Some(owner),
        _ => None,
    }
}

fn marks_on(item: syntax::Item<'_>) -> Marks {
    let (attributes, mut marks) = (item.attributes(), UNMARKED);
    for index in 0..attributes.len() {
        match attributes.get(index).map_or("", |it| it.name().as_str()) {
            "total" => marks.is_total = true,
            "partial" => marks.is_partial = true,
            "never_panics" => marks.never_panics = true,
            _ => {}
        }
    }
    marks
}

fn has_spec(function: syntax::Function<'_>) -> bool {
    let clauses = function.clauses();
    for index in 0..clauses.len() {
        if matches!(clauses.get(index), Some(it) if it.keyword().as_str() == "spec") {
            return true;
        }
    }
    false
}
