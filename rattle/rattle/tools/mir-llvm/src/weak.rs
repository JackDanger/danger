use crate::mir::ItemId;

/// How `Weak` (`logic/semantics/machine/src/Weak.antt`) runs a call to one of core's relaxing functions:
/// the access in its body is relaxed, or the call takes a fence of that ordering on entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relaxing {
    Access,
    Fence(&'static str),
}

/// `core_relaxing_ids` in `Weak.antt`, each id with the path whose FNV-1a hash it is.
pub const CORE_RELAXING: &[(&str, ItemId, Relaxing)] = &[
    ("core::sync::atomic::plain::impl-Atomic-u8::relaxed_load", 11970962774007419444, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u8::relaxed_store", 18091710467685892729, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u8::relaxed_swap", 6600947339282134225, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u8::relaxed_exchange", 7147594677001719119, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u8-2::relaxed_fetch_add", 10026126167530786743, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u16::relaxed_load", 14214417075953133639, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u16::relaxed_store", 10147678025762875900, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u16::relaxed_swap", 12833553045203591558, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u16::relaxed_exchange", 11351814137965021356, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u16-2::relaxed_fetch_add", 9394277295916681854, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u32::relaxed_load", 16531360328084487529, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u32::relaxed_store", 12989251653341076842, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u32::relaxed_swap", 18061924769544222564, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u32::relaxed_exchange", 9579150756561320086, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u32-2::relaxed_fetch_add", 631643525270636520, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u64::relaxed_load", 15334043528760800578, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u64::relaxed_store", 16724525155208534371, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u64::relaxed_swap", 11946140622698580067, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u64::relaxed_exchange", 8868094353868930061, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-u64-2::relaxed_fetch_add", 2764484542295414701, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-usize::relaxed_load", 124697158693738761, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-usize::relaxed_store", 14609851027773320842, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-usize::relaxed_swap", 13868179385724445700, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-usize::relaxed_exchange", 918183105533820470, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-usize-2::relaxed_fetch_add", 10364047136687624008, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i8::relaxed_load", 3653036727987183856, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i8::relaxed_store", 5523497753130952189, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i8::relaxed_swap", 4416820541586246557, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i8::relaxed_exchange", 10079507054047073139, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i8-2::relaxed_fetch_add", 1336365844674633755, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i16::relaxed_load", 11693515299548134819, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i16::relaxed_store", 16318770597415242560, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i16::relaxed_swap", 2639502615305227266, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i16::relaxed_exchange", 219079364368120688, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i16-2::relaxed_fetch_add", 17829213088298042850, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i32::relaxed_load", 1773197597885057933, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i32::relaxed_store", 13328706587972578774, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i32::relaxed_swap", 15698371511071518376, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i32::relaxed_exchange", 17919960783814930194, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i32-2::relaxed_fetch_add", 16406367196586451620, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i64::relaxed_load", 809222871365650294, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i64::relaxed_store", 1680710079155432495, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i64::relaxed_swap", 16098997588748484839, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i64::relaxed_exchange", 11639743983527925977, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-i64-2::relaxed_fetch_add", 1253748885190309945, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-isize::relaxed_load", 16719078632365642341, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-isize::relaxed_store", 1080274913168980942, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-isize::relaxed_swap", 3604659075987361120, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-isize::relaxed_exchange", 8282812503868354298, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-isize-2::relaxed_fetch_add", 9031649874601332860, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-bool::relaxed_load", 5567815569928204645, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-bool::relaxed_store", 10664358327948306638, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-bool::relaxed_swap", 10900140087259475040, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-bool::relaxed_exchange", 11291536136807218682, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-mut-T::relaxed_load", 302669293565637248, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-mut-T::relaxed_store", 2359333471169705037, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-mut-T::relaxed_swap", 11847760941253627277, Relaxing::Access),
    ("core::sync::atomic::plain::impl-Atomic-mut-T::relaxed_exchange", 11607159398569870819, Relaxing::Access),
    ("core::sync::atomic::acquire_fence", 15050576832588726890, Relaxing::Fence("acquire")),
    ("core::sync::atomic::release_fence", 10055350435330464061, Relaxing::Fence("release")),
    ("core::sync::atomic::acquire_release_fence", 6300572470317766008, Relaxing::Fence("acq_rel")),
    ("core::sync::atomic::seq_cst_fence", 4648371948979908776, Relaxing::Fence("seq_cst")),
];

pub fn relaxing(id: ItemId) -> Option<Relaxing> {
    CORE_RELAXING.iter().find(|(_, listed, _)| *listed == id).map(|&(_, _, relaxing)| relaxing)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_id_is_its_paths_hash() {
        for &(path, id, _) in CORE_RELAXING {
            let segments: Vec<&str> = path.split("::").collect();
            assert_eq!(crate::program::item_id(&segments), id, "{path}");
        }
    }
}
