// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The context's record of the scoped tree's binders in scope: a persistent map from a binder's id to
//! what the context knows of it. Two pointers, the second `None`
//! unless the names are noted ([`Surface::noting_names`]).

use super::idmap::IdMap;
use crate::ast::BinderId;
use antt_terms::syntax::Name;
use std::rc::Rc;

pub(super) struct Surface<T> {
    /// each binder with a number that orders them: of two, the one bound later has the larger
    by_id: IdMap<(u32, BinderId, T)>,
    /// `None` unless this surface descends from [`Surface::noting_names`] with no id bound twice
    noted: Option<Rc<Noted>>,
}

/// What a slot says of the variable that it names, if it names one.
pub(super) trait Slot: Copy {
    fn level_and_name(self) -> Option<(u32, Name)>;
}

/// A slot that a text can name ([`BinderId::nameable`]), with its number among the binders.
#[derive(Clone, Copy)]
struct NotedSlot {
    nth: u32,
    level: u32,
    id: BinderId,
    name: Name,
}

/// For each name and for each level the innermost slot that a text can name, kept as the slots come into scope, so that a blank's names
/// can be told without going through every binder in scope.
#[derive(Default)]
struct Noted {
    /// by [`key`]
    by_name: IdMap<NotedSlot>,
    /// with each: whether an outer noted slot stands at the same level
    by_level: IdMap<(NotedSlot, bool)>,
}

/// One-to-one on `Name`s with today's hasher. [`Surface::named_at`] does not rely on that.
fn key(name: Name) -> u64 {
    use std::hash::BuildHasher;
    antt_terms::store::FixedState::default().hash_one(name)
}

impl Noted {
    fn with(&self, slot: NotedSlot) -> Noted {
        let level = u64::from(slot.level);
        let outer = self.by_level.get(level).is_some();
        Noted {
            by_name: self.by_name.insert(key(slot.name), slot),
            by_level: self.by_level.insert(level, (slot, outer)),
        }
    }
}

impl<T> Clone for Surface<T> {
    fn clone(&self) -> Self {
        Surface {
            by_id: self.by_id.clone(),
            noted: self.noted.clone(),
        }
    }
}

impl<T: Copy> Default for Surface<T> {
    fn default() -> Self {
        Surface {
            by_id: IdMap::default(),
            noted: None,
        }
    }
}

impl<T: Slot> Surface<T> {
    /// An empty surface that notes the names of the slots that come into scope, so that [`Surface::named_at`] can answer.
    pub(super) fn noting_names() -> Self {
        Surface {
            by_id: IdMap::default(),
            noted: Some(Rc::default()),
        }
    }

    /// What `Cx::writable_in` gives at `level` in a context of `n` levels, but that the caller looks whether the level is hidden.
    /// `Some(None)`: the level has no slot that a text can name, or it has one, which is a `_` (`blank`) or whose name an inner slot at a
    /// level below `n` has. `None`: what is noted cannot tell, and the caller goes through every binder. That is so if nothing is
    /// noted; if the level's innermost slot does not count and an outer one might; or if what has its name stands at no level below `n`.
    pub(super) fn named_at(
        &self,
        level: u32,
        n: u32,
        blank: Name,
    ) -> Option<Option<(Name, BinderId)>> {
        let noted = self.noted.as_ref()?;
        let Some((slot, outer)) = noted.by_level.get(u64::from(level)) else {
            return Some(None);
        };
        if slot.name == blank {
            return (!outer).then_some(None);
        }
        // (the filter is a guard: it lets nothing through that another name with the same key has overwritten)
        let innermost = (noted.by_name.get(key(slot.name))).filter(|s| s.name == slot.name)?;
        if innermost.nth == slot.nth {
            return Some(Some((slot.name, slot.id)));
        }
        (innermost.level < n && !outer).then_some(None)
    }

    /// The binder `id` comes into scope as `value`. A slot bound under [`BinderId::NONE`] is a slot no
    /// variable of the scoped tree can name: nothing is kept of it.
    /// `id` must not be in scope already: a binder left over from a scope that
    /// has ended would silently answer uses of `id`. A debug build panics; others replace the old one.
    pub(super) fn cons(&self, id: BinderId, value: T) -> Self {
        if id == BinderId::NONE {
            return self.clone();
        }
        debug_assert!(
            self.by_id.get(id.key()).is_none(),
            "a binder {id} comes into scope while an earlier binding of it is still in scope: a bug in antt, please report it with the text being checked"
        );
        let nth = self.by_id.inserts();
        let noted = match (&self.noted, value.level_and_name()) {
            // (an id bound again replaces its old slot in `by_id`, and what is noted of that slot would be stale: nothing is noted from
            // here on, and `Cx::writable_in` answers. A debug build has panicked above.)
            (Some(_), _) if self.by_id.get(id.key()).is_some() => None,
            (Some(noted), Some((level, name))) if id.nameable() => {
                let slot = NotedSlot {
                    nth,
                    level,
                    id,
                    name,
                };
                Some(Rc::new(noted.with(slot)))
            }
            (noted, _) => noted.clone(),
        };
        Surface {
            by_id: self.by_id.insert(id.key(), (nth, id, value)),
            noted,
        }
    }

    /// What binder `id` is bound to here.
    pub(super) fn by_id(&self, id: BinderId) -> Option<T> {
        self.by_id.get(id.key()).map(|(_, _, v)| v)
    }

    /// Every binder in scope, INNERMOST FIRST: the last bound first, wherever their names are
    /// written. (Read when a goal is shown, a name is checked
    /// for reach, a slot is re-bound by a split or a restarted context's binders are named; not at
    /// every variable: it sorts.)
    pub(super) fn innermost_first(&self) -> Vec<T> {
        (self.innermost_first_by_id().into_iter())
            .map(|(_, v)| v)
            .collect()
    }

    /// [`Self::innermost_first`], each with its id.
    pub(super) fn innermost_first_by_id(&self) -> Vec<(BinderId, T)> {
        let mut all = self.by_id.values();
        all.sort_by_key(|(nth, ..)| std::cmp::Reverse(*nth));
        all.into_iter().map(|(_, id, v)| (id, v)).collect()
    }

    /// Every binder in scope, in no order, each after the number that orders them: of two, the inner has the
    /// larger.
    pub(super) fn numbered(&self) -> Vec<(u32, BinderId, T)> {
        self.by_id.values()
    }
}

#[cfg(test)]
mod tests {
    use super::Surface;
    use crate::ast::BinderId;

    impl super::Slot for u32 {
        fn level_and_name(self) -> Option<(u32, super::Name)> {
            None
        }
    }

    /// A binder is found by its id, before and after every slot is mapped; a slot bound under no id is
    /// not kept; an older version still answers what it answered; and the binders come innermost
    /// first, which is last bound first.
    #[test]
    fn a_binder_is_found_by_its_id() {
        let (a, b, c) = (
            BinderId::at_byte(10),
            BinderId::at_byte(400),
            BinderId::at_byte(30),
        );
        let s0: Surface<u32> = Surface::default();
        let s1 = s0.cons(a, 1);
        let s2 = s1.cons(BinderId::NONE, 2);
        let s3 = s2.cons(b, 3);
        let s4 = s3.cons(c, 4);
        assert_eq!(
            (
                s4.by_id(a),
                s4.by_id(b),
                s4.by_id(c),
                s4.by_id(BinderId::at_byte(11))
            ),
            (Some(1), Some(3), Some(4), None)
        );
        assert_eq!(
            s4.by_id(BinderId::NONE),
            None,
            "no id finds the slot bound under none"
        );
        assert_eq!(
            (s3.by_id(c), s1.by_id(b)),
            (None, None),
            "older versions stand"
        );
        assert_eq!(s4.innermost_first(), [4, 3, 1], "written at 30, 400 and 10");
        let later = s4.cons(BinderId::at_byte(20), 6);
        assert_eq!(later.innermost_first(), [6, 4, 3, 1]);
    }

    impl super::Slot for (u32, super::Name) {
        fn level_and_name(self) -> Option<(u32, super::Name)> {
            Some(self)
        }
    }

    /// What is told from the names noted, and each case in which it is not ([`Surface::named_at`]).
    #[test]
    fn the_names_noted_tell_the_innermost_slot_or_that_they_cannot() {
        let g = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
        let [x, y, blank] = ["x", "y", "_"].map(|s| g.terms().name(s));
        let id = BinderId::at_byte;
        let noting = || Surface::<(u32, super::Name)>::noting_names();
        // (in a context of two levels)
        let at = |s: &Surface<_>, level| s.named_at(level, 2, blank);
        let told = |name, byte| Some(Some((name, id(byte))));
        let two = noting().cons(id(1), (0, x)).cons(id(2), (1, y));
        assert_eq!((at(&two, 0), at(&two, 1)), (told(x, 1), told(y, 2)));
        assert_eq!(at(&noting().cons(id(1), (0, x)), 1), Some(None), "no slot");
        // an inner binder of the same name hides it; of two slots of a level the inner one counts
        let hidden = noting().cons(id(1), (0, x)).cons(id(2), (1, x));
        assert_eq!((at(&hidden, 0), at(&hidden, 1)), (Some(None), told(x, 2)));
        let alias = hidden.cons(id(3), (0, y));
        assert_eq!(at(&alias, 0), told(y, 3));
        assert_eq!(at(&noting().cons(id(1), (0, blank)), 0), Some(None), "`_`");
        let unnameable = noting().cons(BinderId::generated(1), (0, x));
        assert_eq!(at(&unnameable, 0), Some(None), "no text names it");
        // not told: nothing is noted; the level's inner slot is hidden, or is a `_`, and it has another; what hides it is out of the context
        assert_eq!(at(&Surface::default().cons(id(1), (0, x)), 0), None);
        let outer_may_do = noting().cons(id(1), (0, y)).cons(id(2), (0, x));
        assert_eq!(at(&outer_may_do.cons(id(3), (1, x)), 0), None);
        assert_eq!(
            at(&noting().cons(id(1), (0, y)).cons(id(2), (0, blank)), 0),
            None
        );
        assert_eq!(
            at(&noting().cons(id(1), (0, x)).cons(id(2), (5, x)), 0),
            None
        );
    }

    /// A generated binder and a written one are two binders, whatever their numbers.
    #[test]
    fn a_generated_id_is_no_place() {
        let (written, generated) = (BinderId::at_byte(10), BinderId::generated(10));
        let s = Surface::default().cons(written, 1).cons(generated, 2);
        assert_eq!((s.by_id(written), s.by_id(generated)), (Some(1), Some(2)));
        assert_eq!(s.by_id(BinderId::generated(5)), None);
        assert_eq!(s.by_id(BinderId::at_byte(5)), None);
    }

    /// A debug build panics where an id that is still bound is bound again.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "an earlier binding of it is still in scope")]
    fn an_id_bound_again_while_it_is_bound_is_caught() {
        let a = BinderId::at_byte(10);
        let _ = Surface::default().cons(a, 1).cons(a, 2);
    }
}
