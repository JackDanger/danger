// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Splits the walk among the threads, and puts together what they made.

ghost { from Rattle.specializer.specs.Internal.Core use core_of };
ghost { from Rattle.specializer.specs.Lending use IsLender };
ghost { from Rattle.specializer.specs.Session use lender_of, specializer_of };
ghost { from Rattle.specializing.specs.Internal.Finished use IsWorkedOut };
ghost { from Rattle.specializing.specs.Internal.Lending use AreLentBy, ListsRead };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use crate::claims::Claims;
use crate::lending::{self, Declarations};
use crate::reach::{Reach, Scope};
use crate::share::Entry;
use crate::walker::Walker;
use crate::worker::{Made, Worker};
use base::ItemId;
use codegen::{BuildError, Refusal};
use evidence::{Claim, Proved};
use pool::Pool;
use specializer::{Library, Queue, take_tasks};

#[derive(Drop)]
pub(crate) struct Work {
    pub(crate) sources: Vec<Entry>,
    pub(crate) declarations: Declarations,
    pub(crate) made: Vec<Made>,
    pub(crate) called: Vec<Entry>,
    pub(crate) reached: Vec<ItemId>,
}

/// One thread's work, with the library that it read.
#[derive(Drop)]
pub(crate) struct Portion<'l, 's, 'a> {
    library: &'l Library<'s, 'a>,
    work: Work,
}

#[derive(Drop)]
struct IsSound;

impl<'l, 's, 'a> Claim<Portion<'l, 's, 'a>> for IsSound {
    ghost holds = { λ it. IsWorkedOut it.library.now it.work };
}

type Outcome<'l, 's, 'a> = Proved<Portion<'l, 's, 'a>, IsSound>;

pub(crate) fn work<level l>(
    library: &Library<'_, '_>,
    scope: &Scope,
    roots: &[ItemId],
    pool: &Pool,
) -> Result<Work, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (IsWorkedOut library.now) }
{
    let claims = Claims::new(pool.threads());
    let roots = claims.reach_all(roots);
    let queue = Queue::new(roots.clone(), pool.threads());

    let mut all = no_work(library, roots);
    add_portions(library, scope, &claims, &queue, pool, &mut all)?;
    Ok(all)
}

fn add_portions<level l>(
    library: &Library<'_, '_>,
    scope: &Scope,
    claims: &Claims,
    queue: &Queue<ItemId>,
    pool: &Pool,
    all: &mut Work,
) -> Result<(), BuildError>
where
    l >= 1,
    logic l
    requires { IsWorkedOut library.now all.old }
    ensures { IsWorkedOut library.now all.new }
{
    let threads = vec![(); pool.threads()];
    let outcomes = pool.map(
        &threads,
        |_thread: &()|
            ensures { IfOk result λ it. it.value.library.now ≡ library.now }
        { portion(library, scope, claims, queue) },
    );
    join(library, outcomes, all)
}

fn portion<'l, 's, 'a>(
    library: &'l Library<'s, 'a>,
    scope: &Scope,
    claims: &Claims,
    queue: &Queue<ItemId>,
) -> Result<Outcome<'l, 's, 'a>, BuildError>
    ensures { IfOk result λ it. it.value.library.now ≡ library.now }
{
    let Some(first) = queue.enter() else {
        let work = no_work(library, Vec::new());
        return Ok(Proved::new(Portion { library, work }));
    };
    let walker = Walker::new(scope.crate_id, &*library, scope.policy, &scope.offers);
    let mut reach = Reach::new(walker, library, scope, claims);
    take_tasks(&mut reach, first, queue);
    if let Some(name) = &reach.walker.too_large {
        return Err(BuildError::Refused(name.clone(), Refusal::LargeCode));
    }

    reach.finish();
    let Reach {
        walker,
        reached,
        ..
    } = reach;
    let work = finish(walker, reached);
    Ok(Proved::new(Portion { library, work }))
}

fn finish(walker: Walker<'_>, reached: Vec<ItemId>) -> Work
    ensures read {
        ListsRead
          (core_of (specializer_of walker.session)).read
          result.sources result.declarations
    }
    ensures declarations {
        IsLender (lender_of walker.session)
        → AreLentBy (lender_of walker.session) result.declarations
    }
    ensures made { result.made ≡ walker.worker.made }
    ensures called { result.called ≡ walker.worker.called }
{
    let mut declarations = lending::lent_by(walker.session.lender());
    let sources = lending::copy_read(walker.session.read(), &mut declarations);
    let Walker { worker, .. } = walker;
    let Worker { made, called, .. } = worker;
    Work {
        sources,
        declarations,
        made,
        called,
        reached,
    }
}

fn no_work<level l>(library: &Library<'_, '_>, roots: Vec<ItemId>) -> Work
where
    l >= 1,
    logic l
    ensures { IsWorkedOut library.now result }
{
    Work {
        sources: Vec::new(),
        declarations: Vec::new(),
        made: Vec::new(),
        called: Vec::new(),
        reached: roots,
    }
}

fn join<level l>(
    library: &Library<'_, '_>,
    outcomes: Vec<Result<Outcome<'_, '_, '_>, BuildError>>,
    all: &mut Work,
) -> Result<(), BuildError>
where
    l >= 1,
    logic l
    requires same { All (λ it. IfOk it λ own. own.value.library.now ≡ library.now) outcomes }
    requires so_far { IsWorkedOut library.now all.old }
    ensures { IsWorkedOut library.now all.new }
{
    for outcome in outcomes {
        add(library, all, outcome?);
    }
    Ok(())
}

fn add<level l>(library: &Library<'_, '_>, all: &mut Work, portion: Outcome<'_, '_, '_>)
where
    l >= 1,
    logic l
    requires same { portion.value.library.now ≡ library.now }
    requires so_far { IsWorkedOut library.now all.old }
    ensures { IsWorkedOut library.now all.new }
{
    let Portion { work, .. } = portion.into_inner();
    let Work {
        mut sources,
        mut declarations,
        mut made,
        mut called,
        mut reached,
    } = work;
    all.sources.append(&mut sources);
    all.declarations.append(&mut declarations);
    all.made.append(&mut made);
    all.called.append(&mut called);
    all.reached.append(&mut reached);
}
