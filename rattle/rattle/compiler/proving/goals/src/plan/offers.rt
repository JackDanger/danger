// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the items that a proof reaches offer it.

use crate::plan::Caller;
use crate::plan::levels::Numbered;
use crate::{
    Callee, Group, Instance, Offer, Plan, Planned, Reach, Use, Uses, linking, with_number,
};
use antt::Term;
use base::ItemId;
use types::{ItemKind, Level};

impl<'a> Plan<'a> {
    /// As its goals list them.
    pub fn uses_with_terms(&self, function: &Planned) -> Uses {
        self.numbered_uses(function, None)
    }

    /// The offer of the default body that a method is, if it has no code of its own.
    pub fn default_offer(&self, function: &Planned) -> Option<Term> {
        self.items.shared_default(function.id)?;
        Some(match self.use_of_default(function, None) {
            Some((_, term)) => term,
            // This says nothing of any body, so the goal has no proof.
            None => linking("type_depth").apply(Term::Number(0)),
        })
    }

    /// What the link needs for that, at this instance of the method.
    pub fn inherited_body(&self, function: &Planned, instance: Instance) -> Option<(Group, Term)> {
        let (offer, term) = self.use_of_default(function, Some(instance))?;
        let one = linking("with_body").apply(term);
        Some((Group::Body(offer), quote::cons(one, quote::nil())))
    }

    fn use_of_default(&self, function: &Planned, linked: Option<Instance>) -> Option<(Use, Term)> {
        let default = self.items.shared_default(function.id)?;
        let lists = self.numbered(function, default, linked);
        for (it, term) in self.offered_by(default, function.caller, &lists) {
            if let Use::Calls(_, Offer::Plain, _, _) = it {
                return Some((it, term));
            }
        }
        None
    }

    /// As the link finds them, for this instance of the function.
    pub fn linked_uses(&self, function: &Planned, instance: Instance) -> Uses {
        self.numbered_uses(function, Some(instance))
    }

    fn numbered_uses(&self, function: &Planned, linked: Option<Instance>) -> Uses {
        let mut uses = Vec::new();
        for id in &function.reached {
            let lists = self.numbered(function, *id, linked);
            uses.append(&mut self.for_a_proof(*id, self.offered_by(*id, function.caller, &lists)));
        }
        uses.append(&mut self.first_uses(&function.reached));
        uses.append(&mut self.private_uses(&function.reached));

        // Only an opaque type's own functions see its layout.
        let own = self.opaque_id_of(function.id);
        uses.retain(|(it, _)| {
            !matches!(it, Use::Layout(_))
                || !statements::is_opaque(self.items, it.id())
                || own == Some(it.id())
        });

        // So it is in no cycle, even if its future's body is.
        if statements::runs_no_code(self.closed, function.id) {
            uses.retain(|(it, _)| !matches!(it, Use::Calls(..)));
        }
        uses
    }

    /// What a proof may take, of all that an item offers.
    ///
    /// Every foreign type owns the same `RustBox`, which any thread may hold. A proof that knew this could turn one
    /// such type into another, or send it. So it gets only the type's rule.
    pub(crate) fn for_a_proof(&self, id: ItemId, mut offered: Uses) -> Uses {
        if self.is_foreign_type(id) {
            offered.retain(|it| it.0 != Use::Ownership(id));
            if let Some(rule) = self.rule_use(id) {
                offered.push((Use::Rule(id), rule));
            }
        }
        offered
    }

    pub fn is_foreign_type(&self, id: ItemId) -> bool {
        let Some(item) = self.items.find(id) else {
            return false;
        };
        matches!(item.kind(), ItemKind::Type(it) if it.rust_path().is_some())
    }

    /// What an item offers to a caller with this reach.
    pub fn uses_of(&self, id: ItemId, reach: Reach) -> Uses {
        let caller = Caller {
            reach,
            has_lock: false,
            cycle: None,
            below_inherited: None,
        };
        self.offered_by(id, caller, &self.at_logic(id))
    }

    /// The same for an instance of one of the crate's functions. `Reach::Cycle` is for its own cycle.
    pub fn uses_of_instance(&self, function: &Planned, instance: Instance, reach: Reach) -> Uses {
        let is_within = reach == Reach::Cycle;
        let caller = Caller {
            reach: if is_within { Reach::Lower } else { reach },
            has_lock: false,
            cycle: function.caller.cycle.filter(|_| is_within),
            below_inherited: None,
        };
        self.offered_by(function.id, caller, &self.only(function.id, instance))
    }

    fn offered_by(&self, id: ItemId, caller: Caller, lists: &Numbered) -> Uses {
        let mut uses = match self.declared.get(&id) {
            Some(entry) => self.uses_of_declaration(&entry.declared, entry.kind),
            None => Vec::new(),
        };
        if self.level_count(id) == 0
            && let Some(ownership) = self.ownership(id)
        {
            uses.push((Use::Ownership(id), ownership));
        }
        if self.level_count(id) == 0
            && let Some(rule) = self.hidden_rule(id)
        {
            uses.push((Use::Rule(id), rule));
        }
        if let Some(facts) = self.facts_use(id) {
            uses.push((Use::Facts(id), facts));
        }

        if let Some(callee) = self.callee(id) {
            for (number, levels) in lists {
                for offer in callee.offers() {
                    let unlocked = Caller {
                        has_lock: false,
                        ..caller
                    };
                    let (locked, unlocked) = (
                        self.call(caller, &callee, offer, *number, levels),
                        self.call(unlocked, &callee, offer, *number, levels),
                    );

                    // Taking a lock only adds to what a proof by hand may use.
                    let differs = locked.0 != unlocked.0;
                    uses.push(locked);
                    if differs {
                        uses.push(unlocked);
                    }
                }
            }
        }
        if let Some(method) = self.pointer_method(id) {
            let reach = caller.reach;
            uses.push((
                Use::Calls(id, Offer::Plain, reach, 0),
                method.use_term(reach),
            ));
        }
        uses
    }

    fn call(
        &self,
        caller: Caller,
        callee: &Callee<'_>,
        offer: Offer,
        number: u64,
        levels: &[Level],
    ) -> (Use, Term) {
        let (id, mut reach, mut size) = (callee.item().id(), caller.reach, quote::none());

        // What it calls under the lock has to end, even if it doesn't.
        if caller.has_lock
            && (offer == Offer::Locking || offer == Offer::Releasing || callee.may_be_total())
        {
            reach = Reach::Lower;
        }
        if self.is_below_inherited(caller, id) {
            reach = Reach::Partial;
        }
        if reach == Reach::Lower
            && let Some(own) = self.in_cycle(caller, id)
        {
            reach = Reach::Cycle;
            size = own.size_at(offer, levels);
        }
        (
            Use::Calls(id, offer, reach, number),
            with_number(number, callee.use_term(offer, reach, size, levels)),
        )
    }

    /// Whether it is the code of a closure whose spec binds the thread's account.
    pub fn is_changing_closure(&self, id: ItemId) -> bool {
        matches!(self.callee(id), Some(callee) if callee.summary.binds_account())
            && self.summaries().conjuncts(id).is_none()
    }

    pub fn changing_closures(&self, uses: &[Use]) -> Vec<ItemId> {
        let mut found = Vec::new();
        for it in uses {
            if let Use::Calls(id, Offer::Locking, _, _) = *it
                && self.is_changing_closure(id)
            {
                found.push(id);
            }
        }
        found
    }

    fn in_cycle(&self, caller: Caller, id: ItemId) -> Option<&Planned> {
        let own = self.functions.get(&id)?;
        if own.is_recursive() && own.caller.cycle == caller.cycle {
            Some(own)
        } else {
            None
        }
    }

    /// The callee, if it is in the caller's cycle.
    pub fn in_cycle_of(&self, caller: &Planned, callee: ItemId) -> Option<&Planned> {
        self.in_cycle(caller.caller, callee)
    }
}
