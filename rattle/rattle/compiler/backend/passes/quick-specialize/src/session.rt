// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A specializer with the library that it reads.

ghost {
  from Rattle.specializer.types use instances-Instance as Instance, session-Reason as Reason
};

pub mod causes;
mod run;
pub mod schedule;
mod written;

use crate::Specializer;
use crate::code::Code;
use crate::graph::Read;
use crate::graph::reads::Use;
use crate::instances::{Instance, Origins};
use crate::lender::Lender;
use crate::library::Library;
use crate::policy::Policy;
use crate::policy::exposed::{Exposed, Home};
use crate::table::Table;
use base::ItemId;

ghost { from Rattle.specializer.specs.Internal.Aside use AreAside, AreKept };
ghost { from Rattle.specializer.specs.Internal.Core use core_of };
ghost { from Rattle.specializer.specs.Internal.Ready use IsServed };
ghost { from Rattle.std_lemmas.specs.Maps use get };
ghost { from native.Bool use eqb as nat_eq };

use limits::FEWEST_KEPT_CALLEES;
use mir::PackedFunction;
use run::Kept;
use std::collections::HashMap;
pub use written::Written;

#[derive(Drop)]
pub struct Session<'a, level l>
where
    l >= 1,
    logic l
{
    parts: Parts<'a>,
    ghost is_served: {
          IsServed parts.lender parts.specializer parts.latest parts.handed parts.bought parts.exposed
          × AreAside (core_of parts.specializer) (get nat_eq parts.aside)
          × AreKept parts.lender (core_of parts.specializer) parts.kept
    },
}

/// In place of code.
#[derive(Drop)]
pub struct Idle<'w, 'a> {
    session: &'w mut Session<'a>,
    reason: Reason,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reason {
    /// The function stays as it is, or the instance would be too large.
    Declined,
    /// No instance has been handed out.
    NoneWaits,
}

impl<'w, 'a> Idle<'w, 'a> {
    #[never_panics]
    fn new<level l>(session: &'w mut Session<'a>) -> Self
    where
        l >= 1,
        logic l
        ensures same_reference { result.session.new ≡ session.new }
        ensures is { result.session.old ≡ session.old }
        ensures reason { ¬ (result.reason ≡ Reason.NoneWaits) }
    {
        Idle {
            session,
            reason: Reason::Declined,
        }
    }

    #[total]
    pub fn reason<level l>(&self) -> Reason
    where
        l >= 1,
        logic l
        ensures { result ≡ self.now.reason }
    {
        self.reason
    }
}

#[derive(Drop)]
struct Parts<'a> {
    specializer: Specializer<'a>,
    lender: Lender<'a, 'a, 'a>,
    /// What was written last. Only proofs read it.
    latest: Option<Code>,
    /// What `next_instance` gave, until something is written.
    handed: Option<Instance>,
    origins: Option<Origins<'a>>,
    home: Home,
    /// The copies that `next_exposed` is yet to give, and the one that it gave.
    bought: Vec<Exposed>,
    exposed: Option<Exposed>,
    /// The instances that were handed out and left for another session to write.
    aside: HashMap<ItemId, Exposed>,
    /// The code of the latest run that is yet to be given.
    kept: Kept,
    ghost has_origins: { origins ≡ None → handed ≡ None },
}

impl<'a> Parts<'a> {
    ghost { from Rattle.specializer.specs.Internal.Aside use AreAside, AreKept };
    ghost { from Rattle.specializer.specs.Internal.Core use core_of };
    ghost { from Rattle.specializer.specs.Internal.Ready use IsServed };
    ghost { from Rattle.std_lemmas.specs.Maps use get };
    ghost { from native.Bool use eqb as nat_eq };

    #[never_panics]
    fn seal<level l>(&mut self)
    where
        l >= 1,
        logic l
        requires served {
            IsServed self.old.lender self.old.specializer self.old.latest self.old.handed
              self.old.bought self.old.exposed
        }
        requires aside {
            AreAside (core_of self.old.specializer) (get nat_eq self.old.aside)
            × AreKept self.old.lender (core_of self.old.specializer) self.old.kept
        }
        ensures {
          (self.new ≡ self.old) × (IsServed self.new.lender self.new.specializer self.new.latest self.new.handed self.new.bought self.new.exposed
          × AreAside (core_of self.new.specializer) (get nat_eq self.new.aside)
          × AreKept self.new.lender (core_of self.new.specializer) self.new.kept)
        }
    {}
}

impl<'a> Session<'a> {
    ghost { from Rattle.specializer.specs.Handles use session_after };
    ghost { from Rattle.specializer.specs.Internal.Core use core_of };
    ghost { from Rattle.specializer.specs.Internal.Ready use WaitsLast };
    ghost { from Rattle.specializer.specs.Lending use IsLender };
    ghost { from Rattle.specializer.specs.Library use IsLibrary };
    ghost {
      from Rattle.specializer.specs.Session use
        Advances, Describes, GivesVersion, HandsOut, IsServing, Queues, StandsFor, Stays,
        exposed_by, handed_by, lender_of, specializer_of
    };
    // TODO(reexported-levels): import these from `Session`, once an import handles an item passed on with its level.
    ghost { from Rattle.specializer.specs.Internal.Ready use IsReady };
    ghost { from Rattle.specializer.specs.Internal.View use is_owed, waiting };
    ghost { from RattleLemmas.Results use IfErr, IfOk };
    ghost { from RattleLemmas.Options use IfSome };
    ghost { from RattleLemmas.Tests use IsTrue };
    ghost { from RattleDenotation.Program use Program };
    ghost { from RattleLanguage.Target use x86_64 };
    ghost { from RattleLanguage.Value use Callee };
    ghost { from RattleMirOptimizer.Inlined use plain_callee };

    #[never_panics]
    pub fn new<level l>(crate_id: ItemId, library: &'a Library<'a, 'a>, policy: Policy) -> Self
    where
        l >= 1,
        logic l
        ensures ready {
            (program : Program)
            → program.declarations.target ≡ x86_64
            → program.declarations.limits ≡ library.now.limits
            → IsReady (specializer_of result) program
        }
        ensures owes_nothing {
            (waiting (specializer_of result) ≡ [])
            × ((term : ℕ) → is_owed (specializer_of result) term ≡ false)
        }
        ensures is_lender { IsLibrary library.now → IsLender (lender_of result) }
        ensures library { (lender_of result).library.now ≡ library.now }
    {
        let parts = Parts {
            specializer: Specializer::new(crate_id, policy, library.limits()),
            lender: Lender::new(library),
            latest: None,
            handed: None,
            origins: None,
            home: Home::new(),
            bought: Vec::new(),
            exposed: None,
            aside: HashMap::new(),
            kept: Table::new(),
        };
        Session { parts }
    }

    #[never_panics]
    fn show_served<level l>(&self)
    where
        l >= 1,
        logic l
        ensures holds {
          IsServed self.now.parts.lender self.now.parts.specializer self.now.parts.latest self.now.parts.handed self.now.parts.bought self.now.parts.exposed
          × AreAside (core_of self.now.parts.specializer) (get nat_eq self.now.parts.aside)
          × AreKept self.now.parts.lender (core_of self.now.parts.specializer) self.now.parts.kept
    }
    {}

    /// An `Err` leaves the function as it is.
    #[never_panics]
    pub fn function<level l>(&mut self, id: ItemId) -> Result<Written<'_, 'a>, Idle<'_, 'a>>
    where
        l >= 1,
        logic l
        ensures same_reference { (session_after result).new ≡ self.new }
        ensures advances { Advances self.old (session_after result).old }
        ensures gives {
            IfOk result λ it. (program : Program)
              → GivesVersion self.old (session_after result).old it.code program (plain_callee id)
        }
    {
        self.show_served();
        let found = self.parts.specializer.function(&mut self.parts.lender, id);
        self.parts.kept.clear();
        self.parts.latest = found;
        self.parts.handed = None;
        self.parts.seal();
        match found {
            Some(code) => Ok(Written::new(self, code)),
            None => Err(Idle::new(self)),
        }
    }

    /// Makes the code of instances that were set aside and of functions, to be given in that
    /// order.
    #[never_panics]
    pub fn write_run<level l>(&mut self, instances: &[ItemId], functions: &[ItemId])
    where
        l >= 1,
        logic l
        ensures { Advances self.old self.new }
    {
        self.show_served();
        self.parts.kept = run::write(
            &mut self.parts.specializer,
            &mut self.parts.lender,
            &self.parts.aside,
            instances,
            functions,
        );
        self.parts.latest = None;
        self.parts.handed = None;
        self.parts.seal();
    }

    /// What `function` would give, if it comes next in the run.
    #[never_panics]
    pub fn kept_function<level l>(&mut self, id: ItemId) -> Result<Written<'_, 'a>, Idle<'_, 'a>>
    where
        l >= 1,
        logic l
        ensures same_reference { (session_after result).new ≡ self.new }
        ensures advances { Advances self.old (session_after result).old }
        ensures gives {
            IfOk result λ it. (program : Program)
              → program.declarations.target ≡ x86_64
              → GivesVersion self.old (session_after result).old it.code program (plain_callee id)
        }
    {
        self.show_served();
        let found = run::take(&mut self.parts.kept, id, None);
        self.parts.latest = found;
        self.parts.handed = None;
        self.parts.seal();
        match found {
            Some(code) => Ok(Written::new(self, code)),
            None => Err(Idle::new(self)),
        }
    }

    /// What `write` would give, if it comes next in the run.
    #[never_panics]
    pub fn kept_instance<level l>(&mut self) -> Result<Written<'_, 'a>, Idle<'_, 'a>>
    where
        l >= 1,
        logic l
        ensures same_reference { (session_after result).new ≡ self.new }
        ensures advances { Advances self.old (session_after result).old }
        ensures gives {
            IfOk result λ it. (instance : Instance) (program : Program) (callee : Callee)
              → program.declarations.target ≡ x86_64
              → handed_by self.old ≡ Some instance
              → StandsFor self.old instance callee
              → GivesVersion self.old (session_after result).old it.code program callee
        }
        ensures reason {
            IfErr result λ it. it.reason ≡ Reason.NoneWaits → handed_by self.old ≡ None
        }
    {
        let Some(instance) = self.parts.handed else {
            return Err(Idle {
                session: self,
                reason: Reason::NoneWaits,
            });
        };
        self.show_served();
        let found = run::take(&mut self.parts.kept, instance.id, Some(instance.record));
        self.parts.latest = found;
        self.parts.handed = None;
        self.parts.seal();
        match found {
            Some(code) => Ok(Written::new(self, code)),
            None => Err(Idle::new(self)),
        }
    }

    /// A function or instance of the run whose code hasn't been given.
    #[never_panics]
    pub fn left_in_run(&self) -> Option<ItemId> {
        Some(self.parts.kept.find(0)?.0.id)
    }

    /// An instance that a function so far calls. `describe` and `write` are about it.
    #[never_panics]
    pub fn next_instance<level l>(&mut self) -> Option<Instance>
    where
        l >= 1,
        logic l
        ensures handed { handed_by self.new ≡ result }
        ensures hands_out { HandsOut self.old self.new result }
    {
        self.show_served();
        let found = self.parts.specializer.next_instance();
        self.parts.handed = None;
        self.parts.origins = self.parts.specializer.origins(found);
        self.parts.handed = found;
        self.parts.seal();
        found
    }

    /// A copy to declare, for a function so far. `queue` is about it.
    #[never_panics]
    pub fn next_exposed<level l>(&mut self) -> Option<Exposed>
    where
        l >= 1,
        logic l
        ensures advances { Advances self.old self.new }
        ensures gave { exposed_by self.new ≡ result }
    {
        self.show_served();
        let found = self.parts.specializer.next_exposed(
            &mut self.parts.lender,
            &mut self.parts.home,
            &mut self.parts.bought,
        );
        self.parts.kept.clear();
        self.parts.latest = None;
        self.parts.handed = None;
        self.parts.exposed = found;
        self.parts.seal();
        found
    }

    /// Makes it the next instance, even if it has been handed out before. It does nothing if
    /// `next_exposed` gave none.
    #[never_panics]
    pub fn queue<level l>(&mut self)
    where
        l >= 1,
        logic l
        ensures stays { Stays self.old self.new }
        ensures queues { Queues self.old self.new }
    {
        let Some(copy) = self.parts.exposed else {
            return;
        };
        self.show_served();
        self.parts.specializer.queue(copy);
        self.parts.seal();
    }

    /// How many instances `next_instance` is yet to give. The latest to be named comes first.
    #[total]
    pub fn waiting<level l>(&self) -> u32
    where
        l >= 1,
        logic l
        ensures { result ≡ length (waiting (specializer_of self.now)) }
    {
        self.parts.specializer.waiting()
    }

    /// How many callees it has met, whether or not they were bought.
    #[total]
    pub fn explored(&self) -> u32 {
        self.parts.specializer.explored()
    }

    /// Whether another session would have to meet many of those again to make this function.
    #[never_panics]
    pub fn has_met_many_below(&self, id: ItemId) -> bool {
        self.explored() >= FEWEST_KEPT_CALLEES
            && self.parts.specializer.leads_to(id, FEWEST_KEPT_CALLEES)
    }

    /// Keeps the latest instance for `recall`.
    #[never_panics]
    pub fn set_aside<level l>(&mut self)
    where
        l >= 1,
        logic l
        ensures { Stays self.old self.new }
    {
        let Some(instance) = self.parts.handed else {
            return;
        };
        self.show_served();
        let copy = Exposed {
            id: instance.id,
            record: instance.record,
        };
        self.parts.aside.insert(instance.id, copy);
        self.parts.seal();
    }

    /// Makes an instance that was set aside the next one. Says whether there was one.
    #[never_panics]
    pub fn recall<level l>(&mut self, id: ItemId) -> bool
    where
        l >= 1,
        logic l
        ensures stays { Stays self.old self.new }
        ensures queues {
            IsTrue result
            → WaitsLast (core_of (specializer_of self.old)) (core_of (specializer_of self.new)) id
        }
    {
        let Some(&copy) = self.parts.aside.get(&id) else {
            return false;
        };
        self.show_served();
        self.parts.specializer.queue(copy);
        self.parts.seal();
        true
    }

    /// Ids are hashes, so two instances are only the same if these are. `None` if none waits.
    #[never_panics]
    pub fn describe<level l>(&mut self) -> Option<PackedFunction>
    where
        l >= 1,
        logic l
        ensures handed { handed_by self.new ≡ handed_by self.old }
        ensures stays { Stays self.old self.new }
        ensures describes {
            (instance : Instance)
            → handed_by self.old ≡ Some instance
            → IfSome result (Describes self.old instance)
        }
        ensures waits { result ≡ None → handed_by self.old ≡ None }
    {
        let instance = self.parts.handed?;
        self.show_served();
        let found = self.parts.specializer.describe(instance);
        self.parts.seal();
        Some(found)
    }

    /// The functions that the latest instance comes from. There are some while it waits.
    #[never_panics]
    pub fn origins<level l>(&self) -> Option<Origins<'a>>
    where
        l >= 1,
        logic l
        ensures { result ≡ None → handed_by self.now ≡ None }
    {
        self.parts.origins
    }

    /// An `Err` says whether no instance waits, or it would be too large.
    #[never_panics]
    pub fn write<level l>(&mut self) -> Result<Written<'_, 'a>, Idle<'_, 'a>>
    where
        l >= 1,
        logic l
        ensures same_reference { (session_after result).new ≡ self.new }
        ensures advances { Advances self.old (session_after result).old }
        ensures gives {
            IfOk result λ it. (instance : Instance) (program : Program) (callee : Callee)
              → handed_by self.old ≡ Some instance
              → StandsFor self.old instance callee
              → GivesVersion self.old (session_after result).old it.code program callee
        }
        ensures reason {
            IfErr result λ it. it.reason ≡ Reason.NoneWaits → handed_by self.old ≡ None
        }
    {
        let Some(instance) = self.parts.handed else {
            return Err(Idle {
                session: self,
                reason: Reason::NoneWaits,
            });
        };
        self.show_served();
        let found = self
            .parts
            .specializer
            .instance(&mut self.parts.lender, instance);
        self.parts.kept.clear();
        self.parts.latest = found;
        self.parts.handed = None;
        self.parts.seal();
        match found {
            Some(code) => Ok(Written::new(self, code)),
            None => Err(Idle::new(self)),
        }
    }

    /// Only proofs need this.
    #[never_panics]
    pub fn show<level l>(&mut self)
    where
        l >= 1,
        logic l
        ensures same { self.new.parts ≡ self.old.parts }
        ensures serves { IsServing self.old }
    {
        self.show_served();
    }

    /// The functions and statics that the code so far relies on.
    #[never_panics]
    pub fn read<level l>(&self) -> &[(ItemId, Read<'a>)]
    where
        l >= 1,
        logic l
        ensures { result.now ≡ (specializer_of self.now).graph.read }
    {
        self.parts.specializer.read()
    }

    /// It lists the declarations that the code so far relies on.
    #[total]
    pub fn lender<level l>(&self) -> &Lender<'a, 'a, 'a>
    where
        l >= 1,
        logic l
        ensures { result.now ≡ lender_of self.now }
    {
        &self.parts.lender
    }

    /// Adds each function so far that isn't copied, and whose callers look into it all the same.
    #[never_panics]
    pub fn add_small_functions<level l>(&self, out: &mut Vec<ItemId>)
    where
        l >= 1,
        logic l
    {
        self.show_served();
        self.parts.specializer.add_small_templates(out);
    }

    /// Adds all that has been looked into so far. A static's trip looks into what it points to.
    #[never_panics]
    pub fn add_uses_so_far<level l>(&mut self, out: &mut Vec<Use>, by_statics: &mut Vec<Use>)
    where
        l >= 1,
        logic l
    {
        self.show_served();
        self.parts.specializer.add_uses(out);
        self.parts.home.add_wanted(out, by_statics);
    }

    /// Adds each struct and enum that has been looked into, and each impl that a layout rests on.
    #[never_panics]
    pub fn add_known_types(&self, out: &mut Vec<ItemId>) {
        self.parts.specializer.add_known_types(out);
    }
}
