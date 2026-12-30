//! Named values. A run that takes both ways of a branch copies all that it has, writes a few of them on each way
//! and puts the two together, so copies share one map until one of them is written.

use super::eval::Val;
use std::collections::{btree_map, BTreeMap};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

#[derive(Clone, Debug, Default)]
pub struct Vals(Arc<BTreeMap<String, Val>>);

impl Vals {
    pub fn new() -> Self {
        Self::default()
    }

    /// Whether the two are still one map, and so equal.
    pub fn shares(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl PartialEq for Vals {
    fn eq(&self, other: &Self) -> bool {
        self.shares(other) || self.0 == other.0
    }
}

impl Deref for Vals {
    type Target = BTreeMap<String, Val>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for Vals {
    fn deref_mut(&mut self) -> &mut Self::Target {
        Arc::make_mut(&mut self.0)
    }
}

impl FromIterator<(String, Val)> for Vals {
    fn from_iter<I: IntoIterator<Item = (String, Val)>>(all: I) -> Self {
        Vals(Arc::new(all.into_iter().collect()))
    }
}

impl<const N: usize> From<[(String, Val); N]> for Vals {
    fn from(all: [(String, Val); N]) -> Self {
        all.into_iter().collect()
    }
}

impl IntoIterator for Vals {
    type Item = (String, Val);
    type IntoIter = btree_map::IntoIter<String, Val>;
    fn into_iter(self) -> Self::IntoIter {
        Arc::unwrap_or_clone(self.0).into_iter()
    }
}

impl<'a> IntoIterator for &'a Vals {
    type Item = (&'a String, &'a Val);
    type IntoIter = btree_map::Iter<'a, String, Val>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<'a> IntoIterator for &'a mut Vals {
    type Item = (&'a String, &'a mut Val);
    type IntoIter = btree_map::IterMut<'a, String, Val>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

#[cfg(test)]
mod tests {
    use super::super::eval::{vague, Eval, Need, State, World};
    use super::super::term::{Terms, BOOL, T};
    use super::*;

    /// What `Eval::merge_map` did while each copy was a map of its own.
    fn one_by_one(e: &mut Eval<'_>, c: T, a: Vals, mut b: Vals) -> Option<Vals> {
        let mut out = Vals::new();
        for (name, v) in a {
            let v = match b.remove(&name) {
                Some(w) => {
                    let v = e.merge(c, v, w, 1).ok()?;
                    if vague(&v) {
                        return None;
                    }
                    v
                }
                None => v,
            };
            out.insert(name, v);
        }
        out.extend(b);
        Some(out)
    }

    #[test]
    fn what_two_ways_share_merges_as_two_copies_do() {
        let world = World::default();
        let mut seed = 5u64;
        let mut below = |n: u64| {
            seed = seed.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(11);
            (seed >> 33) % n
        };
        let (mut merged, mut refused) = (0, 0);
        for _ in 0..3000 {
            let mut terms = Terms::default();
            let conditions: Vec<T> = (0..3).map(|k| terms.fresh(&format!("c{k}"), BOOL)).collect();
            let c = if below(9) == 0 { terms.bool(below(2) == 0) } else { conditions[0] };
            let mut value = |terms: &mut Terms| {
                let t = terms.bv(8, below(3));
                let int = Val::Int { signed: false, t };
                let flag = Val::Bool(conditions[below(3) as usize]);
                match below(60) {
                    0 => Val::Lits(vec![(conditions[0], 1), (conditions[1], 2)], Need::default()),
                    1 => Val::Range(Box::new(int.clone()), Box::new(int), false),
                    2 => Val::Procs(0),
                    3 => Val::Lit(below(2) as i128, Need::default()),
                    4..=14 => Val::Struct("S".into(), Vals::from([("f".into(), int), ("g".into(), flag)])),
                    15..=24 => Val::Tuple(vec![int, flag]),
                    25..=34 => Val::Option { some: conditions[1], inner: Box::new(int) },
                    35..=44 => flag,
                    45..=48 => Val::Opaque("it".into()),
                    _ => int,
                }
            };
            let names = ["a", "b", "c", "d", "e", "f"];
            let before: Vals = names[..4].iter().map(|n| (n.to_string(), value(&mut terms))).collect();
            let (mut a, mut b) = (before.clone(), before.clone());
            for (way, writes) in [(&mut a, below(3)), (&mut b, below(3))] {
                for _ in 0..writes {
                    let name = names[below(6) as usize].to_owned();
                    let kept = below(3) == 0;
                    let v = way.get(&name).filter(|_| kept).cloned().unwrap_or_else(|| Val::Int { signed: false, t: terms.bv(8, below(3)) });
                    way.insert(name, v);
                }
            }
            let mut other = terms.clone();
            let apart = |v: &Vals| v.iter().map(|(n, v)| (n.clone(), v.clone())).collect::<Vals>();
            let wanted = one_by_one(&mut Eval::new(&world, &mut other, State::default()), c, apart(&a), apart(&b));
            let got = Eval::new(&world, &mut terms, State::default()).merge_map(c, a, b, 1).ok();
            assert_eq!(got.is_some(), wanted.is_some(), "{before:?}");
            if let (Some(got), Some(wanted)) = (got, wanted) {
                assert_eq!(got, wanted);
                assert_eq!(terms.len(), other.len());
                merged += 1;
            } else {
                refused += 1;
            }
        }
        assert!(merged > 1000 && refused > 100, "{merged} {refused}");
    }
}
