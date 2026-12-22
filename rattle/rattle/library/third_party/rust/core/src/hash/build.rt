// Modified by Anthropic, 2026-12-14

//! What makes a hasher for each key of a map.

use crate::hash::{FoldHasher, Hash, Hasher};
use crate::marker::PhantomData;

#[default_in_dyn]
pub trait BuildHasher {
    type Hasher: Hasher + Drop;

    /// What holds of every hasher that a value of this type builds.
    ghost starts: { specs.hash.Digest → specs.hash.State → Type 0 } = { λ _. λ _. ⊤ };

    fn build_hasher(&self) -> Self::Hasher
        ensures { starts Self-Hasher-Hasher.digest (Self-Hasher-Hasher.state result) };

    /// Whether every hasher that this type builds is known to give a key the same number.
    fn is_fixed(&self) -> bool
        ensures { result ≡ true → specs.hash.IsFixed starts }
    {
        false
    }

    final fn hash_one<T: Hash + Drop>(&self, value: T) -> u64 {
        hash_with(self, &value)
    }
}

#[inline]
pub fn hash_with<S: BuildHasher, T: Hash>(builder: &S, value: &T) -> u64
    ensures { specs.hash.Hashes S-BuildHasher.starts T-Hash.hash value.now result }
{
    let mut hasher = builder.build_hasher();
    T::hash(value, &mut hasher);
    hasher.finish()
}

/// A map's default builder.
#[derive(Clone, Copy, Default)]
pub struct FoldState;

impl BuildHasher for FoldState {
    type Hasher = FoldHasher;

    ghost starts = { specs.hash.ByDefault specs.hash.IsSeed specs.hash.folding specs.hash.its_word };

    #[inline]
    fn build_hasher(&self) -> FoldHasher {
        BuildHasherDefault::<FoldHasher>::new().build_hasher()
    }

    #[inline]
    fn is_fixed(&self) -> bool {
        true
    }
}

/// Each hasher is `H`'s default.
pub struct BuildHasherDefault<H>(PhantomData<fn() -> H>);

impl<H> Copy for BuildHasherDefault<H> {}

impl<H> BuildHasherDefault<H> {
    pub const fn new() -> Self {
        BuildHasherDefault(PhantomData)
    }
}

impl<H> Default for BuildHasherDefault<H> {
    fn default() -> Self {
        BuildHasherDefault::new()
    }
}

impl<H: Default + Hasher + Drop> BuildHasher for BuildHasherDefault<H> {
    type Hasher = H;

    ghost starts = { specs.hash.ByDefault H-Default.is_default H-Hasher.state H-Hasher.digest };

    #[inline]
    fn build_hasher(&self) -> H {
        H::default()
    }
}
