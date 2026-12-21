// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How to implement `Encode`, and tests of what the contracts don't say.

#![targets("x86_64-linux")]
#![dialect(Rust)]

pub mod example;

use encoding::{DecodeError, Encode, from_bytes, to_bytes};

/// The round trip, proved for every type from the two contracts alone.
pub fn round_trip<T: Encode>(value: &T) -> Result<T, DecodeError>
    ensures { result ≡ Ok value.now }
{
    from_bytes(&to_bytes(value))
}

#[cfg(test)]
mod tests {
    use crate::example::{Drawing, Shape};
    use base::{IdVec, Name};
    use encoding::DecodeErrorKind::{
        BadChecksum, InvalidUtf8, InvalidValue, TrailingBytes, UnexpectedEnd,
    };
    use encoding::paged::{Finder, Lookup, Pages, Writer};
    use encoding::{DecodeError, Encode, Keys, Numbers, Splicer, from_bytes, to_bytes, unsplice};

    fn drawing() -> Drawing {
        let shapes = vec![Shape::Point, Shape::Circle(0x0102)];
        Drawing {
            title: Name::new("hi"),
            shapes: IdVec::from_vec(shapes),
        }
    }

    fn error_of<T: Encode>(file: &[u8]) -> DecodeError {
        from_bytes::<T>(file).err().expect("decoding fails")
    }

    #[test]
    fn a_round_trip_does_not_abort() {
        assert!(crate::round_trip(&drawing()).is_ok());
    }

    #[test]
    fn the_checksum_catches_a_changed_byte() {
        let file = to_bytes(&drawing());
        for i in 0..file.len() {
            let mut damaged = file.clone();
            damaged[i] ^= 1;
            assert_eq!(error_of::<Drawing>(&damaged).kind(), BadChecksum);
        }
    }

    #[test]
    fn a_file_that_is_cut_short_is_refused() {
        let file = to_bytes(&drawing());
        for len in 0..file.len() {
            assert_eq!(error_of::<Drawing>(&file[..len]).kind(), BadChecksum);
        }
    }

    #[test]
    fn another_type_is_refused_without_aborting() {
        let not_utf8: IdVec<(), u8> = IdVec::from_vec(vec![0xff]);
        assert_eq!(error_of::<Name>(&to_bytes(&not_utf8)).kind(), InvalidUtf8);
        assert_eq!(error_of::<bool>(&to_bytes(&2u8)).kind(), InvalidValue);
        assert_eq!(error_of::<u8>(&to_bytes(&1u32)).kind(), TrailingBytes);
    }

    #[test]
    fn a_huge_length_is_refused() {
        assert_eq!(
            error_of::<IdVec<(), Drawing>>(&to_bytes(&(u8::MAX, u32::MAX))).kind(),
            UnexpectedEnd
        );
    }

    #[test]
    fn a_length_has_one_form() {
        let long = encoding::with_checksum(vec![255, 1, 0, 0, 0, 7]);
        assert!(error_of::<IdVec<(), u8>>(&long).kind() == InvalidValue);
    }

    #[test]
    fn an_error_says_where_it_was_found() {
        let bytes: IdVec<(), u8> = IdVec::from_vec(vec![1, 2, 0]);
        let error = error_of::<IdVec<(), bool>>(&to_bytes(&bytes));
        assert_eq!(error.offset(), 3);
        assert_eq!(format!("{error}"), "invalid value at offset 3");
    }

    fn noise(mut state: u32, len: u32) -> Vec<u8> {
        let mut bytes = Vec::new();
        for _index in 0..len {
            state = state.wrapping_mul(69069).wrapping_add(1);
            bytes.push((state / 0x100_0000) as u8);
        }
        bytes
    }

    #[test]
    fn spliced_texts_read_back() {
        let mut mixed = noise(2, 20);
        mixed.append(&mut noise(1, 131));
        let texts = [
            noise(1, 400),
            noise(1, 400),
            Vec::new(),
            noise(3, 128),
            noise(4, 129),
            mixed,
        ];

        let (mut splicer, mut spans) = (Splicer::new(), Vec::new());
        'writing: for text in &texts {
            let start = splicer.len();
            splicer.add(text);
            spans.push((start, splicer.len()));
        }
        let bytes = splicer.into_bytes();

        let mut sizes = Vec::new();
        'reading: for (text, &(start, end)) in texts.iter().zip(spans.iter()) {
            assert!(unsplice(Vec::new(), &bytes, start, end).as_ref() == Some(text));
            sizes.push(end.saturating_sub(start));
        }
        assert!(matches!(sizes.as_slice(), [404, ..=30, 0, 129, 131, ..=40]));
        assert!(unsplice(Vec::new(), &[255, 9, 0, 0], 0, 4).is_none());
        assert!(unsplice(Vec::new(), &[223, 9, 0, 0], 0, 4).is_none());
    }

    #[test]
    fn small_numbers_read_back_in_both_widths() {
        for last in [0xffffu32, 0x1_0000] {
            let all = [3, 0, 7, 1, last];
            let numbers = Numbers::new(Numbers::columns(&all));
            assert!((0..5).all(|at| numbers.at(at) == Some(all[at] as usize)));
            assert!(numbers.at(5).is_none());
            assert!(numbers.are_below(last as usize + 1) && !numbers.are_below(last as usize));
        }
    }

    #[test]
    fn keys_in_order_pass_the_tests_that_a_reader_makes() {
        let of = |all: &[u64]| Keys::new(Keys::columns(all, 2));
        let (low, high) = (of(&[1, 1 << 62, 3 << 62]), of(&[2, 2 << 62]));
        assert!(low.finds_all() && high.finds_all() && low.lacks_all(&high));
        assert!(!low.lacks_all(&of(&[5, 3 << 62])));
        assert!(!of(&[4, 4]).finds_all() && !of(&[3 << 62, 1]).finds_all());
    }

    #[test]
    fn phrases_shorten_texts_that_still_read_back() {
        let texts: Vec<Vec<u8>> = (0..40u8)
            .map(|it| [
                b"a shared start, ".as_slice(),
                &[it; 3],
                b" and a shared end",
            ]
            .concat())
            .collect();
        let mut out = Splicer::for_texts(&texts);
        let mut ends = vec![out.len()];
        for text in &texts {
            out.add(text);
            ends.push(out.len());
        }
        let bytes = out.into_bytes();
        for (number, text) in texts.iter().enumerate() {
            assert!(ends[number + 1] - ends[number] < 12);
            let read = unsplice(Vec::new(), &bytes, ends[number], ends[number + 1]);
            assert_eq!(read.as_ref(), Some(text));
        }
    }

    #[test]
    fn keys_are_found_with_their_repeats() {
        let mut all: Vec<u64> = (1..200u64)
            .map(|it| it.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .collect();
        all.extend([0, u64::MAX, u64::MAX]);
        all.sort_unstable();
        let keys = Keys::new(Keys::columns(&all, 2));
        for (position, key) in all.iter().enumerate() {
            let (first, end) = keys.find(*key);
            assert!(first <= position && position < end);
        }
        assert_eq!(keys.find(u64::MAX), (200, 202));
        let (first, end) = keys.find(7);
        assert_eq!(first, end);
        assert_eq!(Keys::new(Keys::columns(&[], 2)).find(7), (0, 0));
    }

    #[test]
    fn only_pages_that_are_read_and_whole_give_records() {
        let mut writer = Writer::new();
        for key in 0..100u64 {
            let place = writer.add(&[key; 9]).unwrap();
            writer.name(key << 57, place, 0, 0);
        }
        let (mut bytes, stored) = writer.finish(false);
        let finder = Finder::new(stored).unwrap();
        let (row, end) = finder.find(99 << 57);
        assert!(row < end);
        let place = finder.place(row);

        let mut pages = Pages::new(&finder);
        let Lookup::Unread(page) = pages.record(place) else {
            panic!("nothing was read");
        };
        let rest = &bytes[finder.start_of(page).unwrap() as usize..];
        pages.room(rest.len()).unwrap().copy_from_slice(rest);
        assert!(pages.add(&finder, page, page + 1).is_some());
        assert!(matches!(pages.record(place), Lookup::Found(it) if it == [99u64.to_le_bytes(); 9]));

        bytes[3] ^= 1;
        pages.room(bytes.len()).unwrap().copy_from_slice(&bytes);
        assert!(pages.add(&finder, 0, 1).is_none());
    }
}
