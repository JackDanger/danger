// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions that track their thread's account. It is a ghost variable, which only the calls in
//! `accounts.rt` change.
//!
//! Each point holds a known list of debts, so an author never states them in an invariant. Where it
//! isn't empty, calls and loops have to end if one is owed, whatever the function itself claims.

use super::held::{Held, debt_list};
use super::opened::Described;
use crate::builder::Builder;
use crate::certificate::cuts::{carry, tie};
use crate::certificate::tables::CalleeRow;
use crate::handles::Variable;
use crate::items::Callable;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Exprs, Hole, count, plus};
use crate::terms::instances::Type;
use crate::{Role, Unsupported};

#[derive(Clone, Drop)]
pub(crate) struct Debts<'a> {
    /// As goals have them. The newest is last.
    pub(super) held: Vec<Held<'a>>,
    /// The ghost variable's.
    pub(crate) model: Expr<'a>,
    /// That its account is the function's first one with those debts.
    pub(super) taken: Expr<'a>,
    /// In a function whose own triple binds the account, this takes that proof's place.
    pub(super) own: Option<OwnAccount<'a>>,
    /// That the model is the simplest for its account. An `await` has none, since it sets the variable aside.
    pub(super) is_plain: Option<Expr<'a>>,
}

/// The first is the goals' `account`.
#[derive(Clone, Copy)]
pub(super) struct OwnAccount<'a> {
    pub(super) first: Typed<'a>,
    pub(super) now: Typed<'a>,
}

/// Its rows come last in their tables, so their numbers are holes until the end.
#[derive(Drop)]
pub(crate) struct LockTables<'a> {
    pub(super) debts_type: Hole,
    pub(crate) callees: Vec<(Hole, CalleeRow<'a>)>,
    /// Dropping a guard that it took is reason enough for the function to track its account.
    pub(crate) counts_drops: bool,
    /// What the author could give, for the loops that are under a lock.
    pub(crate) missing_measures: Vec<String>,
    /// The calls that took a lock whose guard has two debts after a join.
    pub(crate) reordered: Vec<String>,
    /// The callee that is being described has no triple that a thread in debt could use.
    pub(super) needs_no_debt: bool,
    /// What that callee's clauses get for `this-call`, if it isn't the function's own.
    pub(super) this_call: Option<Typed<'a>>,
    /// The same for an ordinary callee, which may take only locks below those that are held.
    pub(super) call_in_debt: Option<(base::ItemId, Typed<'a>)>,
    /// Why that callee has to end, for `ask_if_ending`.
    pub(crate) why: Option<Expr<'a>>,
    /// What that callee's result decodes to, if its model is `model`.
    pub(super) returned: Option<Expr<'a>>,
}

impl<'a> Debts<'a> {
    pub(crate) fn none(x: &'a Exprs) -> Self {
        Debts {
            held: Vec::new(),
            model: x.library("nil"),
            taken: x.pair(x.unit(), x.refl()),
            own: None,
            is_plain: Some(x.constantly(x.refl())),
        }
    }
}

impl<'a> LockTables<'a> {
    pub(crate) fn new(debts_type: Hole) -> Self {
        LockTables {
            debts_type,
            callees: Vec::new(),
            counts_drops: false,
            missing_measures: Vec::new(),
            reordered: Vec::new(),
            needs_no_debt: false,
            this_call: None,
            call_in_debt: None,
            why: None,
            returned: None,
        }
    }
}

impl<'a> Builder<'a> {
    /// Any other function has to show that each of its calls leaves the account alone.
    pub(crate) fn takes_locks(&self) -> bool {
        let counts_drops = self.resources.lock_tables.counts_drops;
        (self.binds_account() || counts_drops || self.calls_a_release()) && self.has_the_body()
    }

    pub(crate) fn binds_account(&self) -> bool {
        let summary = self.own.summary();
        summary.binds_account() || summary.releases() && !summary.is_plain
    }

    pub(crate) fn holds_a_lock(&self) -> bool {
        !self.state.debts.held.is_empty() || self.binds_account()
    }

    /// The checker's `OwnTriple`.
    pub(crate) fn own_triple(&self) -> Expr<'a> {
        let x = self.exprs;
        if self.binds_account() {
            x.call("own_change", &[x.the("settling")])
        } else {
            x.call("giving_back", &[x.the("entry")])
        }
    }

    pub(super) fn base_account(&self) -> Expr<'a> {
        self.exprs.field(self.own_triple(), "base")
    }

    pub(super) fn account_in(&self, model: Expr<'a>) -> Expr<'a> {
        self.exprs.call("account_in", &[self.base_account(), model])
    }

    pub(super) fn has_taken(&self, held: &[Held<'a>]) -> Expr<'a> {
        let (x, account) = (self.exprs, self.account_in(self.state.debts.model));
        x.call(
            "HasTaken",
            &[self.base_account(), debt_list(x, held), account],
        )
    }

    /// Applies a lemma about the debts that are held now.
    pub(crate) fn by_held(&self, lemma: &str, last: Expr<'a>) -> Expr<'a> {
        let (x, debts) = (self.exprs, &self.state.debts);
        x.call(
            lemma,
            &[
                self.base_account(),
                debt_list(x, &debts.held),
                debts.model,
                debts.taken,
                last,
            ],
        )
    }

    pub(crate) fn check_lock_taking(&self) -> Result<(), Unsupported> {
        if self.takes_locks() && (self.does_io() || self.is_async() && self.is_total()) {
            return self.unsupported(
                "a call like `unlock()` in a total async function, or in one with clauses about IO; drop a plain `Mutex`'s guard instead",
            );
        }
        Ok(())
    }

    /// It is past every local. A future has one more, for its result.
    pub(crate) fn debts_variable(&self) -> Expr<'a> {
        self.exprs
            .number(plus(self.first_ghost(), self.is_async() as u32))
    }

    // Calls that leave the debts as they are

    pub(crate) fn begin_callee(&mut self) {
        self.resources.lock_tables.needs_no_debt = false;
        self.resources.lock_tables.this_call = None;
        self.resources.lock_tables.call_in_debt = None;
        self.resources.lock_tables.why = None;
        self.calling.assumed = None;
    }

    /// The callee doesn't claim to end, is in the function's cycle, or uses one of its bounds.
    pub(crate) fn rule_out_debts(&mut self) {
        self.resources.lock_tables.needs_no_debt = true;
    }

    /// This holds of any call that uses the function's own bounds.
    pub(crate) fn needs_no_debt(&self) -> bool {
        self.resources.lock_tables.needs_no_debt
    }

    /// The call has to end if a debt is owed, whatever the function's own `total_if` says.
    pub(crate) fn must_end(&self) -> bool {
        self.holds_a_lock() && !self.resources.lock_tables.needs_no_debt
    }

    /// `relies` gives the function's own `total_if` where nothing is owed.
    pub(super) fn note_why_it_ends(&mut self, relies: Expr<'a>) {
        let own = self.own_if_free(relies);
        self.resources.lock_tables.why = Some(self.by_held("why_it_ends", own));
    }

    pub(super) fn own_if_free(&self, relies: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        x.function(&["free"], x.field(x.apply(relies, &[x.the("free")]), "0"))
    }

    /// Makes an ordinary callee's clauses and goals speak of the locks that are held.
    pub(crate) fn enter_under_locks(&mut self, callee: Callable<'a>) {
        if !self.must_end() {
            return;
        }

        let (x, own, debts) = (self.exprs, self.guaranteed_call(), self.state.debts.clone());
        let first = [
            self.own_givens(),
            debts.model,
            x.ends(),
            own.term,
            x.along(own.path),
        ];
        let (term, is_it) = match debts.own {
            Some(account) => (
                x.call("while_owing", &[own.term, account.now.term]),
                x.apply(
                    x.call("is_while_owing", &first),
                    &[account.now.term, x.along(account.now.path), x.refl()],
                ),
            ),
            None => {
                let held = debt_list(x, &debts.held);
                self.note_why_it_ends(x.field(x.the("total"), "0"));
                (
                    x.call("while_holding", &[own.term, held]),
                    x.apply(x.call("is_while_holding", &first), &[held, debts.taken]),
                )
            }
        };
        self.resources.lock_tables.call_in_debt = Some((
            callee.id(),
            Typed {
                term,
                path: x.on(is_it),
            },
        ));
    }

    /// The `this-call` of a callee's guarantees, as the checker has it. In a future, that is the poll.
    pub(crate) fn decoded_call(&self) -> Expr<'a> {
        let x = self.exprs;
        match self.resources.lock_tables.call_in_debt {
            Some(_) => x.call(
                "call_as_owed",
                &[self.own_givens(), self.state.debts.model, x.ends()],
            ),
            None if let Some(poll) = self.state.this_poll => poll.term,
            None => self.state.this_call.decoded,
        }
    }

    /// As the checker has it.
    pub(super) fn own_total_if(&self) -> Expr<'a> {
        let x = self.exprs;
        x.apply(x.field(self.own_givens(), "IsTotal"), &[x.ends()])
    }

    /// The same as goals have it, and a function from the checker's to that.
    pub(super) fn total_if_as_written(&self) -> (Expr<'a>, Expr<'a>) {
        let x = self.exprs;
        let (claim, proof) = if self.is_total() {
            let own = self.own_clause("total_if", None);
            let proof = x.convert(own.term, own.forward(x, x.the("own")), false);
            (x.as_written(own.term), proof)
        } else {
            (x.library("Empty"), x.call("from_never", &[x.the("own")]))
        };
        (claim, x.function(&["own"], proof))
    }

    /// `why` says that the function's own `total_if` holds, or else that a debt is owed.
    pub(crate) fn ask_if_ending(
        &mut self,
        name: &str,
        claim: Typed<'a>,
        why: Expr<'a>,
    ) -> Expr<'a> {
        if self.is_total_by_default(self.own) {
            return self.ask(name, claim);
        }

        let x = self.exprs;
        let owes = Typed::fixed(match self.state.debts.own {
            Some(own) => x.call("IsInDebt", &[own.now.term]),
            None => x.call("IsOwing", &[debt_list(x, &self.state.debts.held)]),
        });
        let (reason, given) = if self.is_total() {
            let (own, from_own) = self.total_if_as_written();
            (
                Typed::fixed(x.call("Either", &[own, owes.term])),
                x.call("own_or_owing", &[why, from_own]),
            )
        } else {
            (owes, x.call("only_owing", &[why]))
        };
        x.apply(
            self.ask(
                name,
                Typed::apply(x, x.library("Entails"), &[reason, claim]),
            ),
            &[given],
        )
    }

    /// Turns a `CalleeMeaning` into what the certificate lists.
    pub(crate) fn listed_meaning(&self, meaning: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        if self.must_end() {
            x.call("ending_in_debt", &[self.at_any_account("as_owed", meaning)])
        } else if self.takes_locks() {
            x.call(
                "while_unowing",
                &[self.at_any_account("while_free", meaning)],
            )
        } else {
            self.at_givens(meaning, self.own_givens())
        }
    }

    /// A function of the account's model, with these givens in place of the function's own.
    pub(super) fn at_any_account(&self, givens: &str, term: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let others = x.call(givens, &[self.own_givens(), x.the("owed")]);
        x.function(&["owed"], self.at_givens(term, others))
    }

    /// Proves a call's goals, and that it may be made with these debts.
    pub(crate) fn show_with_debts(&mut self, name: &str, goals: Expr<'a>) {
        let x = self.exprs;
        let all = if self.takes_locks() && !self.must_end() {
            x.pair(self.ask_unowed(name), goals)
        } else {
            goals
        };
        self.show(all);
    }

    /// That no lock that is held has a level.
    pub(crate) fn ask_unowed(&mut self, name: &str) -> Expr<'a> {
        let (x, held, goal) = (
            self.exprs,
            self.state.debts.held.clone(),
            format!("{name}-owes_nothing"),
        );
        if let Some(own) = self.state.debts.own {
            let is_free = self.ask(&goal, Typed::apply(x, x.library("IsFree"), &[own.now]));
            return x.call(
                "owes_only_base",
                &[self.base_account(), self.state.debts.model, is_free],
            );
        }

        let mut each = x.unit();
        for debt in &held {
            let claim = Typed::fixed(x.call("IsUnowed", &[debt.term(x)]));
            each = x.pair(self.ask(&goal, claim), each);
        }
        self.by_held("none_is_owed", each)
    }

    // Calls that change them, and returns

    /// Gives the number of a callee that takes the ghost variable.
    pub(crate) fn changing_number(&mut self, row: CalleeRow<'a>) -> Expr<'a> {
        let number = self.exprs.hole();
        self.resources.lock_tables.callees.push((number, row));
        self.exprs.at(number)
    }

    /// The step of a call, but for its regions and arguments.
    pub(super) fn owing_step(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        row: CalleeRow<'a>,
    ) -> Expr<'a> {
        let (x, kind, number) = (self.exprs, self.kind(ty), self.changing_number(row));
        if self.is_mut(self.function.places().of(variable)) {
            self.discard(variable);
        }
        x.call(
            "call_with",
            &[self.debts_variable(), self.local(variable), kind, number],
        )
    }

    /// A lock that is still held has to have no level.
    pub(crate) fn with_debts_paid(&mut self, ensured: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let ends_with = |as_stated: Expr<'a>| {
            x.value(&[
                ("same", x.library("same_account")),
                ("as_stated", as_stated),
            ])
        };
        if self.binds_account() {
            x.pair(ends_with(ensured), x.unit())
        } else if self.takes_locks() {
            let each = self.ask_if_any_is_owed();
            let debts = &self.state.debts;
            let facts = [
                self.base_account(),
                debt_list(x, &debts.held),
                self.account_in(debts.model),
                debts.taken,
                each,
            ];
            x.pair(ends_with(x.lifted(x.call("back_at_base", &facts))), ensured)
        } else {
            ensured
        }
    }

    pub(super) fn ask_if_any_is_owed(&mut self) -> Expr<'a> {
        let (x, mut each) = (self.exprs, self.exprs.unit());
        for it in &self.state.debts.held.clone() {
            each = x.pair(self.ask_if_owed(it), each);
        }
        each
    }

    // Cuts, joins and loops

    pub(crate) fn restate_debts(&mut self, ties: &mut Vec<Expr<'a>>) {
        if !self.takes_locks() {
            return;
        }

        let (x, ty) = (self.exprs, self.exprs.library("Account"));
        let model = x.apply(x.the("models"), &[self.debts_variable()]);
        let account = self.account_in(model);
        self.state.debts.model = model;
        if let Some(own) = self.state.debts.own {
            let first = Typed {
                term: own.first.term,
                path: x.on(tie(x, ty, self.first_account(), own.first.term, ties)),
            };
            let now = Typed {
                term: own.now.term,
                path: x.on(tie(x, ty, account, own.now.term, ties)),
            };
            self.state.debts.own = Some(OwnAccount { first, now });
        } else if self.is_async() {
            self.restate_poll_debts(ties);
        } else {
            self.state.debts.taken = carry(x, self.has_taken(&self.state.debts.held), ties);
        }
    }

    pub(crate) fn arrive_with_debts(&self, ties: &mut Vec<Expr<'a>>) {
        if let Some(own) = self.state.debts.own {
            ties.push(self.exprs.along(own.first.path));
            ties.push(self.exprs.along(own.now.path));
        } else if self.takes_locks() && self.is_async() {
            self.arrive_with_poll_debts(ties);
        } else if self.takes_locks() {
            ties.push(self.state.debts.taken);
        }
    }

    /// For a loop's head.
    pub(crate) fn debts_binding(&self) -> Expr<'a> {
        self.exprs.call(
            "whole_ghost",
            &[
                self.debts_variable(),
                self.exprs.at(self.resources.lock_tables.debts_type),
            ],
        )
    }

    // The certificate

    /// Gives the tables' `starring`.
    pub(crate) fn add_lock_rows(
        &self,
        infos: &mut Vec<Expr<'a>>,
        types: &mut Vec<Expr<'a>>,
        laws: &mut Vec<Expr<'a>>,
        callees: &mut Vec<Expr<'a>>,
    ) -> Expr<'a> {
        let (x, debts_type) = (self.exprs, self.exprs.number(count(infos.len())));
        x.fill(self.resources.lock_tables.debts_type, debts_type);
        infos.push(x.call("unnamed_type", &[x.list(&[])]));
        if self.is_async() {
            types.push(x.library("untracked"));
            laws.push(x.the("account_laws"));
        } else {
            types.push(x.call("account_meaning", &[x.the("tracker")]));
            laws.push(x.call("account_laws", &[x.the("tracker")]));
        }

        for (number, row) in &self.resources.lock_tables.callees {
            x.fill(*number, x.number(count(callees.len())));
            callees.push(x.call("with_ghost", &[debts_type, row.info]));
        }
        x.call(
            "some",
            &[x.call("debts_ghost", &[self.debts_variable(), debts_type])],
        )
    }

    pub(super) fn declare_changing(&mut self) -> Described<'a> {
        let (x, mut listed, mut described) = (self.exprs, Vec::new(), Vec::new());
        for (number, row) in &self.resources.lock_tables.callees {
            listed.push(x.pair(x.at(*number), row.meaning));
            described.push(x.pair(x.refl(), x.constantly(x.constantly(x.constantly(x.refl())))));
        }

        let list = self.declare_inner(
            "changing",
            Role::Abbreviation,
            x.call("ChangingCallees", &[self.own_givens()]),
            x.list(&listed),
        );
        Described {
            list,
            proof: x.nested(&described, x.unit()),
        }
    }

    /// Declares the claims. It also gives the fields that only a `LockingCertificate` has.
    pub(crate) fn locking_scene(
        &mut self,
        tables: Expr<'a>,
        types: Expr<'a>,
        callees: Expr<'a>,
    ) -> (Expr<'a>, Vec<(&'static str, Expr<'a>)>) {
        let (x, own, changing) = (self.exprs, self.own_triple(), self.declare_changing());
        let restated = x.call("account_in", &[self.base_account()]);
        let scene = x.call(
            "locking_scene",
            &[
                own,
                x.the("tracker"),
                tables,
                types,
                callees,
                x.list(&[]),
                changing.list,
                restated,
            ],
        );
        self.declare_inner(
            "claims",
            Role::Abbreviation,
            x.library("Claims"),
            x.field(scene, "claims"),
        );

        let fields = vec![
            ("changing", changing.list),
            ("changing_described", changing.proof),
            ("restated", restated),
            ("account_variable", self.debts_variable()),
            ("account_type", x.at(self.resources.lock_tables.debts_type)),
        ];
        (scene, fields)
    }
}
