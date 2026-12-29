use super::*;

#[test]
fn rewrites_serde_borrowed_and_serde_json_reference_wrappers() {
    let input = r#"
pub struct Borrowed<'de, T: 'de + ?Sized>(pub &'de T);

pub enum Reference<'b, 'c, T>
where
    T: ?Sized + 'static,
{
    Borrowed(&'b T),
    Copied(&'c T),
}

impl<'b, 'c, T> Deref for Reference<'b, 'c, T>
where
    T: ?Sized + 'static,
{
    type Target = T;

    fn deref(&self) -> &Self::Target {
        match *self {
            Reference::Borrowed(b) => b,
            Reference::Copied(c) => c,
        }
    }
}

pub struct Untouched<T: ?Sized + Display>(pub Box<T>);
"#;
    let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
    assert!(out.contains("#[str_form(__DgStr_Borrowed)]"), "{out}");
    assert!(out.contains("pub struct Borrowed<__DgP0>(pub __DgP0);"), "{out}");
    assert!(out.contains("pub type __DgStr_Borrowed<'de> = Borrowed<&'de str>;"), "{out}");
    assert!(out.contains("pub type __DgSlice_Borrowed<'de, __DgE: 'de> = Borrowed<&'de [__DgE]>;"), "{out}");
    assert!(out.contains("pub type __DgSized_Borrowed<'de, T: 'de> = Borrowed<&'de T>;"), "{out}");

    assert!(out.contains("#[str_form(__DgStr_Reference)]"), "{out}");
    assert!(out.contains("pub enum Reference<__DgP0, __DgP1>"), "{out}");
    assert!(out.contains("Borrowed(__DgP0),"), "{out}");
    assert!(out.contains("Copied(__DgP1),"), "{out}");
    assert!(out.contains("pub type __DgStr_Reference<'b, 'c> = Reference<&'b str, &'c str>;"), "{out}");
    assert!(out.contains("impl<'b, 'c> Deref for Reference<'b, 'c, str>"), "{out}");
    assert!(out.contains("type Target = str;"), "{out}");
    assert!(out.contains("impl<'b, 'c, __DgE: 'static> Deref for Reference<'b, 'c, [__DgE]>"), "{out}");
    assert!(out.contains("type Target = [__DgE];"), "{out}");
    assert!(out.contains("pub struct Untouched<T: ?Sized + Display>(pub Box<T>);"), "{out}");
}

#[test]
fn preserves_transparent_str_dst_for_native_rattle_lowering() {
    let input = r#"
use alloc::boxed::Box;

#[cfg_attr(docsrs, doc(cfg(feature = "raw_value")))]
#[repr(transparent)]
pub struct RawValue {
    json: str,
}
"#;
    assert_eq!(rewrite_unsized_ref_wrappers(input.to_string()).unwrap(), input);
}

#[test]
fn rewrites_borrow_query_methods_and_wrapper_helpers() {
    let input = r#"
impl Map {
    #[inline]
    pub fn get<Q>(&self, key: &Q) -> Option<&Value>
    where
        String: Borrow<Q>,
        Q: ?Sized + Ord + Eq + Hash,
    {
        self.map.get(key)
    }
}

impl<Q> ops::Index<&Q> for Map
where
    String: Borrow<Q>,
    Q: ?Sized + Ord + Eq + Hash,
{
    type Output = Value;
    fn index(&self, index: &Q) -> &Value {
        self.map.index(index)
    }
}

pub enum Reference<'b, 'c, T>
where
    T: ?Sized + 'static,
{
    Borrowed(&'b T),
    Copied(&'c T),
}

impl<'a> SliceRead<'a> {
    fn parse_str_bytes<'s, T, F>(&'s mut self, scratch: &'s mut Vec<u8>, result: F) -> Result<Reference<'a, 's, T>>
    where
        T: ?Sized + 's,
        F: for<'f> FnOnce(&'s Self, &'f [u8]) -> Result<&'f T>,
    {
        result(self, scratch).map(Reference::Copied)
    }
    fn parse_str<'s>(&'s mut self, scratch: &'s mut Vec<u8>) -> Result<Reference<'a, 's, str>> {
        self.parse_str_bytes(scratch, as_str)
    }
    fn parse_str_raw<'s>(&'s mut self, scratch: &'s mut Vec<u8>) -> Result<Reference<'a, 's, [u8]>> {
        self.parse_str_bytes(scratch, |_, b| Ok(b))
    }
}
"#;
    let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
    assert!(out.contains("pub fn get<Q>(&self, key: Q) -> Option<&Value>"), "{out}");
    assert!(out.contains("Q: std::lang::rust::collections::LooseComparable<String>"), "{out}");
    assert!(out.contains("impl<Q> ops::Index<Q> for Map"), "{out}");
    assert!(out.contains("fn index(&self, index: Q) -> &Value"), "{out}");
    assert!(out.contains("fn parse_str_bytes__str<'s, F>"), "{out}");
    assert!(out.contains("fn parse_str_bytes__slice<'s, __DgE, F>"), "{out}");
    assert!(out.contains("self.parse_str_bytes__str(scratch, as_str)"), "{out}");
    assert!(out.contains("self.parse_str_bytes__slice(scratch, |_, b| Ok(b))"), "{out}");
}

#[test]
fn rewrites_nonnull_dyn_wrappers_like_anyhow_ref_and_mut() {
    let input = r#"
#[repr(transparent)]
pub struct Ref<'a, T>
where
    T: ?Sized,
{
    pub ptr: NonNull<T>,
    lifetime: PhantomData<&'a T>,
}

impl<'a, T> Copy for Ref<'a, T> where T: ?Sized {}

impl<'a, T> Ref<'a, T>
where
    T: ?Sized,
{
    pub fn from_raw(ptr: NonNull<T>) -> Self {
        Ref { ptr, lifetime: PhantomData }
    }
    pub unsafe fn deref(self) -> &'a T {
        unsafe { &*self.ptr.as_ptr() }
    }
}
"#;
    let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
    assert!(out.contains("#[dyn_form(__DgDyn_Ref)]"), "{out}");
    assert!(out.contains("pub struct __DgDyn_Ref<'a, __DgD>"), "{out}");
    assert!(out.contains("pub ptr: core::ptr::NonNullDyn<__DgD>"), "{out}");
    assert!(out.contains("impl<'a, __DgD> Copy for __DgDyn_Ref<'a, __DgD>"), "{out}");
    assert!(out.contains("pub fn from_raw(ptr: core::ptr::NonNullDyn<__DgD>) -> Self"), "{out}");
    assert!(out.contains("pub unsafe fn deref(self) -> core::object::RefDyn<'a, __DgD>"), "{out}");
}

#[test]
fn rewrites_arc_tail_dyn_wrapper_like_flume_hook() {
    let input = r#"
struct Hook<T, S: ?Sized>(Option<Mutex<Option<T>>>, S);

impl<T, S: ?Sized + Signal> Hook<T, S> {
    pub fn slot(msg: Option<T>, signal: S) -> Arc<Self>
    where
        S: Sized,
    {
        Arc::new(Self(Some(Mutex::new(msg)), signal))
    }
    fn lock(&self) -> Option<MutexGuard<'_, Option<T>>> { None }
    pub fn fire_recv(&self) -> (T, &S) { todo!() }
    pub fn fire_send(&self, msg: T) -> (Option<T>, &S) { todo!() }
    pub fn signal(&self) -> &S { &self.1 }
    pub fn fire_nothing(&self) -> bool { self.signal().fire() }
}

type SignalVec<T> = VecDeque<Arc<Hook<T, dyn signal::Signal>>>;
"#;
    let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
    assert!(out.contains("struct Hook<T, S>(Arc<Option<Mutex<Option<T>>>>, Arc<S>);"), "{out}");
    assert!(out.contains("__DgTail_Hook<T>"), "{out}");
    assert!(out.contains("pub(crate) struct __DgTail_Hook<T>"), "{out}");
    assert!(out.contains("pub fn fire_recv(&self) -> (T, &dyn Signal)"), "{out}");
    assert!(out.contains("pub fn signal(&self) -> &dyn Signal"), "{out}");
    assert!(out.contains("self.0.as_ref().as_ref().map("), "{out}");
}

#[test]
fn rewrites_hash_eq_borrow_query_and_box_self_disjoint_borrows() {
    let input = r#"
impl<K, V> LimitedCache<K, V> {
    pub(crate) fn get<Q: Hash + Eq + ?Sized>(&self, k: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.map.get(k)
    }

    pub(crate) fn remove<Q: Hash + Eq + ?Sized>(&mut self, k: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        let value = self.map.remove(k)?;
        if let Some(index) = self.oldest.iter().position(|item| item.borrow() == k) {
            self.oldest.remove(index);
        }
        Some(value)
    }
}

impl State for ExpectFinished {
    fn handle<'m>(mut self: Box<Self>, cx: &mut Ctx) {
        emit_finished(&self.secrets, &mut self.transcript, cx.common);
    }
}
"#;
    let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
    assert!(out.contains("pub(crate) fn get<Q>(&self, k: Q) -> Option<&V>"), "{out}");
    assert!(out.contains("Q: std::lang::rust::collections::LooseEquivalent<K>"), "{out}");
    assert!(out.contains("std::lang::rust::collections::LooseEquivalent::equivalent(&k, item)"), "{out}");
    assert!(out.contains("{ let __dg_self = &mut *self; emit_finished(&__dg_self.secrets, &mut __dg_self.transcript, cx.common) }"), "{out}");
}

#[test]
fn emits_box_dyn_subtrait_companion_impls() {
    let input = r#"
pub struct Upgraded {
    io: Rewind<Box<dyn Io + Send>>,
}

impl Read for Upgraded {
    fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, buf: ReadBufCursor<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.io).poll_read(cx, buf)
    }
}

impl Write for Upgraded {
    fn is_write_vectored(&self) -> bool {
        self.io.is_write_vectored()
    }
}

pub(super) trait Io: Read + Write + Unpin + 'static {}
"#;
    let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
    assert!(out.contains("impl Read for Box<dyn Io + Send>"), "{out}");
    assert!(out.contains("Pin::new((&mut *self).as_mut()).poll_read(cx, buf)"), "{out}");
    assert!(out.contains("impl Write for Box<dyn Io + Send>"), "{out}");
    assert!(out.contains("self.as_ref().is_write_vectored()"), "{out}");
}

#[test]
fn skips_multi_type_param_traits_in_unsized_param_scan() {
    let input = r#"
pub unsafe trait Cast<Src: ?Sized, Dst: ?Sized>: Project<Src, Dst> {}
unsafe impl<T: ?Sized> Cast<T, [u8]> for AsBytesCast {}
"#;
    let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
    assert!(!out.contains("__DgSlice_Cast"), "multi-type-param trait should be skipped:\n{out}");
}

#[test]
fn emits_box_dyn_forwarding_and_cow_unsized_from_companions() {
    let box_input = r#"
impl<T: ?Sized + ImageDecoder> ImageDecoder for Box<T> {
    fn dimensions(&self) -> (u32, u32) {
        (**self).dimensions()
    }
    fn read_image(self, buf: &mut [u8]) -> Result<(), ()> where Self: Sized {
        T::read_image_boxed(self, buf)
    }
}
"#;
    let box_out = rewrite_unsized_ref_wrappers(box_input.to_string()).unwrap();
    assert!(box_out.contains("impl<'__dg> ImageDecoder for Box<dyn ImageDecoder + '__dg>"), "{box_out}");
    assert!(box_out.contains("self.read_image_boxed(buf)"), "{box_out}");

    let cow_input = r#"
impl<D, B> From<Cow<'static, B>> for Full<D>
where
    D: Buf + From<&'static B> + From<B::Owned>,
    B: ToOwned + ?Sized,
{
    fn from(cow: Cow<'static, B>) -> Self {
        match cow {
            Cow::Borrowed(b) => Full::new(D::from(b)),
            Cow::Owned(o) => Full::new(D::from(o)),
        }
    }
}
"#;
    let cow_out = rewrite_unsized_ref_wrappers(cow_input.to_string()).unwrap();
    assert!(cow_out.contains("impl<D> From<Cow<'static, str>> for Full<D>"), "{cow_out}");
    assert!(cow_out.contains("D: Buf + From<&'static str> + From<String>"), "{cow_out}");
    assert!(cow_out.contains("impl<D> From<Cow<'static, [u8]>> for Full<D>"), "{cow_out}");
    assert!(cow_out.contains("D: Buf + From<&'static [u8]> + From<Vec<u8>>"), "{cow_out}");

    let pin_input = r#"
impl<P> AsyncRead for Pin<P>
where
    P: DerefMut + Unpin,
    P::Target: AsyncRead,
{
    fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize>> {
        self.get_mut().as_mut().poll_read(cx, buf)
    }
}
"#;
    let pin_out = rewrite_unsized_ref_wrappers(pin_input.to_string()).unwrap();
    assert!(
        pin_out.contains("impl<'__dg_ref, '__dg> AsyncRead for Pin<&'__dg_ref mut (dyn AsyncRead + '__dg)>"),
        "{pin_out}"
    );
    assert!(
        pin_out.contains("impl<'__dg_ref, '__dg> AsyncRead for Pin<&'__dg_ref mut (dyn AsyncRead + Send + '__dg)>"),
        "{pin_out}"
    );

    let hashlink_input = r#"
impl<'a, K, V, S> RawEntryBuilder<'a, K, V, S> {
    pub fn from_key<Q>(self, k: &Q) -> Option<(&'a K, &'a V)>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let hash = hash_key(&self.map.hash_builder, k);
        self.from_key_hashed_nocheck(hash, k)
    }

    pub fn from_key_hashed_nocheck<Q>(self, hash: u64, k: &Q) -> Option<(&'a K, &'a V)>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.from_hash(hash, move |o| k.eq(o.borrow()))
    }
}
"#;
    let hl_out = rewrite_unsized_ref_wrappers(hashlink_input.to_string()).unwrap();
    assert!(hl_out.contains("pub fn from_key<Q>(self, k: Q)"), "{hl_out}");
    assert!(hl_out.contains("Q: std::lang::rust::collections::LooseEquivalent<K> + core::hash::Hash"), "{hl_out}");
    assert!(hl_out.contains("hash_key(&self.map.hash_builder, &k)"), "{hl_out}");
    assert!(hl_out.contains("pub fn from_key_hashed_nocheck<Q>(self, hash: u64, k: Q)"), "{hl_out}");
    assert!(hl_out.contains("std::lang::rust::collections::LooseEquivalent::equivalent(&k, o)"), "{hl_out}");

    let phf_input = r#"
impl<'a, K, V, T: ?Sized> Index<&'a T> for Map<K, V>
where
    T: Eq + PhfHash,
    K: PhfBorrow<T>,
{
    type Output = V;
    fn index(&self, k: &'a T) -> &V {
        self.get(k).expect("invalid key")
    }
}

impl<K, V> Map<K, V> {
    pub fn get<T: ?Sized>(&self, key: &T) -> Option<&V>
    where
        T: Eq + PhfHash,
        K: PhfBorrow<T>,
    {
        self.get_entry(key).map(|e| e.1)
    }

    pub fn get_entry<T: ?Sized>(&self, key: &T) -> Option<(&K, &V)>
    where
        T: Eq + PhfHash,
        K: PhfBorrow<T>,
    {
        let hashes = phf_shared::hash(key, &self.key);
        let entry = &self.entries[0];
        let b: &T = entry.0.borrow();
        if b == key { Some((&entry.0, &entry.1)) } else { None }
    }
}
"#;
    let phf_out = rewrite_unsized_ref_wrappers(phf_input.to_string()).unwrap();
    assert!(phf_out.contains("impl<K, V, T> Index<T> for Map<K, V>"), "{phf_out}");
    assert!(phf_out.contains("T: std::lang::rust::collections::LooseEqKey<K> + phf_shared::PhfHash"), "{phf_out}");
    assert!(phf_out.contains("pub fn get<T>(&self, key: T)"), "{phf_out}");
    assert!(phf_out.contains("phf_shared::hash(&key, &self.key)"), "{phf_out}");
    assert!(phf_out.contains("if std::lang::rust::collections::LooseEqKey::equivalent(&key, &entry.0)"), "{phf_out}");

    let indexmap_input = r#"
fn equivalent<'a, K, V, Q: ?Sized + Equivalent<K>>(
    key: &'a Q,
    entries: &'a [Bucket<K, V>],
) -> impl Fn(&usize) -> bool + use<'a, K, V, Q> {
    move |&i| Q::equivalent(key, &entries[i].key)
}

pub trait MutableKeys {
    type Key;
    fn get_full_mut2<Q>(&mut self, key: &Q) -> Option<usize>
    where
        Q: ?Sized + Hash + Equivalent<Self::Key>;
}

impl<K, V, S> IndexMap<K, V, S>
where
    S: BuildHasher,
{
    pub fn get_index_of<Q>(&self, key: &Q) -> Option<usize>
    where
        Q: ?Sized + Hash + Equivalent<K>,
    {
        let hash = self.hash(key);
        self.core.get_index_of(hash, key)
    }
}

impl<K, V, Q: ?Sized, S> Index<&Q> for IndexMap<K, V, S>
where
    Q: Hash + Equivalent<K>,
    S: BuildHasher,
{
    type Output = V;
    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("no entry found for key")
    }
}
"#;
    let im_out = rewrite_unsized_ref_wrappers(indexmap_input.to_string()).unwrap();
    assert!(im_out.contains("fn equivalent<'a, K, V, Q: std::lang::rust::collections::LooseEqKey<K>>(\n    key: Q,"), "{im_out}");
    assert!(im_out.contains("std::lang::rust::collections::LooseEqKey::equivalent(&key, &entries[i].key)"), "{im_out}");
    assert!(im_out.contains("fn get_full_mut2<Q>(&mut self, key: Q) -> Option<usize>"), "{im_out}");
    assert!(im_out.contains("Q: std::lang::rust::collections::LooseEqKey<Self::Key> + core::hash::Hash;"), "{im_out}");
    assert!(im_out.contains("let hash = self.hash(&key);"), "{im_out}");
    assert!(im_out.contains("impl<K, V, Q, S> Index<&Q> for IndexMap<K, V, S>"), "{im_out}");
    assert!(im_out.contains("Q: core::cmp::Eq + core::hash::Hash, K: core::borrow::Borrow<Q>,"), "{im_out}");
    assert!(im_out.contains("impl<'__dg_str, K, V, S> Index<&'__dg_str str> for IndexMap<K, V, S>"), "{im_out}");
    assert!(im_out.contains("fn index(&self, key: &'__dg_str str) -> &V"), "{im_out}");

    let hashbrown_set_input = r#"
use map::make_hash;
impl<T, S> HashSet<T, S> {
    pub fn contains<Q>(&self, value: &Q) -> bool
    where
        Q: Hash + Equivalent<T> + ?Sized,
    {
        self.map.contains_key(value)
    }
    pub fn get_or_insert_with<Q, F>(&mut self, value: &Q, f: F) -> &T
    where
        Q: Hash + Equivalent<T> + ?Sized,
        F: FnOnce(&Q) -> T,
    {
        let _ = make_hash(&self.map.hash_builder, value);
        let _ = f(value);
        unimplemented!()
    }
}
"#;
    let hb_out = rewrite_unsized_ref_wrappers(hashbrown_set_input.to_string()).unwrap();
    assert_eq!(hb_out, hashbrown_set_input);
}

#[test]
fn rewrites_multi_param_unsized_wrappers_and_inherent_impls() {
    let input = r#"
pub struct PasswordMasked<'a, T: ?Sized> {
    iri_ref: &'a T,
}

impl<'a, T: ?Sized> PasswordMasked<'a, T> {
    pub(crate) fn new(iri_ref: &'a T) -> Self {
        Self { iri_ref }
    }
}

pub struct PasswordReplaced<'a, T: ?Sized, D> {
    iri_ref: &'a T,
    password: Option<(Range<usize>, D)>,
}

impl<'a, T, D> PasswordReplaced<'a, T, D>
where
    T: ?Sized,
    D: fmt::Display,
{
    pub(crate) fn with_replacer<S, F>(iri_ref: &'a T, replace: F) -> Self
    where
        S: Spec,
        T: AsRef<RiReferenceStr<S>>,
        F: FnOnce(&str) -> D,
    {
        let iri_ref_asref = iri_ref.as_ref();
        Self { iri_ref, password: None }
    }
}
"#;
    let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
    assert!(out.contains("pub struct PasswordMasked<__DgP0>"), "{out}");
    assert!(out.contains("impl<__DgP0> PasswordMasked<__DgP0>"), "{out}");
    assert!(out.contains("pub(crate) fn new(iri_ref: __DgP0) -> Self"), "{out}");
    assert!(out.contains("pub struct PasswordReplaced<__DgP0, D>"), "{out}");
    assert!(out.contains("pub type __DgDst_PasswordReplaced<'a, __DgDst, __DgE, D> = PasswordReplaced<core::slice::CustomDstRef<'a, __DgDst, __DgE>, D>;"), "{out}");
    assert!(out.contains("impl<__DgP0, D> PasswordReplaced<__DgP0, D>"), "{out}");
    assert!(out.contains("__DgP0: AsRef<RiReferenceStr<S>>"), "{out}");
}

#[test]
fn box_dyn_forwarding_binds_associated_types_and_skips_supertraits() {
    let input = r#"
pub trait FallibleIterator {
    type Item;
    type Error;
    fn next(&mut self) -> Result<Option<Self::Item>, Self::Error>;
}

#[cfg(feature = "alloc")]
impl<I: FallibleIterator + ?Sized> FallibleIterator for Box<I> {
    type Item = I::Item;
    type Error = I::Error;

    #[inline]
    fn next(&mut self) -> Result<Option<I::Item>, I::Error> {
        (**self).next()
    }
}

pub trait DoubleEndedFallibleIterator: FallibleIterator {
    fn next_back(&mut self) -> Result<Option<Self::Item>, Self::Error>;
}

#[cfg(feature = "alloc")]
impl<I: DoubleEndedFallibleIterator + ?Sized> DoubleEndedFallibleIterator for Box<I> {
    #[inline]
    fn next_back(&mut self) -> Result<Option<I::Item>, I::Error> {
        (**self).next_back()
    }
}
"#;
    let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
    assert!(
        out.contains(
            "#[cfg(feature = \"alloc\")]\nimpl<'__dg, __DgItem, __DgError> FallibleIterator for Box<dyn FallibleIterator<Item = __DgItem, Error = __DgError> + '__dg>"
        ),
        "{out}"
    );
    assert!(out.contains("type Item = __DgItem;"), "{out}");
    assert!(out.contains("type Error = __DgError;"), "{out}");
    assert!(out.contains("fn next(&mut self) -> Result<Option<__DgItem>, __DgError>"), "{out}");
    assert!(!out.contains("FallibleIterator::Item"), "{out}");
    assert!(!out.contains("DoubleEndedFallibleIterator::Item"), "{out}");
    assert!(!out.contains("for Box<dyn DoubleEndedFallibleIterator"), "{out}");
}

#[test]
fn strips_dropped_lifetime_bounds_on_extra_wrapper_type_params() {
    let input = r#"
#[cfg(feature = "alloc")]
#[derive(Debug)]
pub struct IndexedSamples<'a, S: ?Sized + 'a, T: 'a> {
    slice: &'a S,
    _phantom: core::marker::PhantomData<T>,
    indices: index::IndexVecIntoIter,
}

pub struct BoundExtra<'a, S: ?Sized + 'a, T: 'a + Clone> {
    slice: &'a S,
    extra: T,
}

pub struct TraitLifetimeExtra<'a, S: ?Sized + 'a, T: Foo<'a>> {
    slice: &'a S,
    extra: T,
}
"#;
    let out = rewrite_unsized_ref_wrappers(input.to_string()).unwrap();
    assert!(out.contains("pub struct IndexedSamples<__DgP0, T>"), "{out}");
    assert!(
        out.contains("pub type __DgStr_IndexedSamples<'a, T: 'a> = IndexedSamples<&'a str, T>;"),
        "{out}"
    );
    assert!(
        out.contains(
            "pub type __DgSlice_IndexedSamples<'a, __DgE: 'a, T: 'a> = IndexedSamples<&'a [__DgE], T>;"
        ),
        "{out}"
    );
    assert!(
        out.contains(
            "pub type __DgSized_IndexedSamples<'a, S: 'a, T: 'a> = IndexedSamples<&'a S, T>;"
        ),
        "{out}"
    );
    assert!(out.contains("pub struct BoundExtra<__DgP0, T: Clone>"), "{out}");
    assert!(
        out.contains("pub type __DgStr_BoundExtra<'a, T: 'a + Clone> = BoundExtra<&'a str, T>;"),
        "{out}"
    );
    assert!(
        out.contains("pub struct TraitLifetimeExtra<'a, S: ?Sized + 'a, T: Foo<'a>>"),
        "{out}"
    );
    assert!(!out.contains("__DgStr_TraitLifetimeExtra"), "{out}");
}
