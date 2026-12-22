// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the contracts don't say: that the specs mean what we intend.

#![targets("x86_64-linux")]
#![total(derives)]
#![dialect(Rust)]

#[cfg(test)]
mod tests {
    use base::{FileTooLarge, ItemId, ItemIndex, ItemPath, Occurrences, SourceFile, Span};

    #[test]
    fn an_id_depends_on_where_names_end() {
        assert_ne!(ItemId::root("ab").child("c"), ItemId::root("a").child("bc"));
    }

    #[test]
    fn each_id_is_claimed_once_with_its_whole_name() {
        let (root, text) = (ItemId::root("app"), [0xffu8, 0, 0, 1, 2, 3, 4, 5, 6, 0]);
        base::start_claims();
        for round in 0..2 * text.len() {
            root.child_by_bytes(&text[..round % text.len()]);
        }

        let claims = base::claims().ok().expect("the log has room");
        assert_eq!(claims.len(), text.len());
        for (len, (id, (parent, name))) in claims.iter().enumerate() {
            assert_eq!(name.as_slice(), &text[..len]);
            assert_eq!((*id, *parent), (root.child_by_bytes(&text[..len]), root));
        }
    }

    #[test]
    fn a_full_log_gives_no_claims() {
        base::start_claims();
        ItemId::root("app").child_by_bytes(&vec![1u8; 8 * limits::MAX_ID_LOG_WORDS]);
        assert!(matches!(base::claims(), Err(base::NoClaims::LogIsFull)));
    }

    #[test]
    fn an_index_survives_growing_and_removing() {
        let mut index = ItemIndex::new();
        for number in 0..1000u16 {
            index.insert(ItemId::from_bits(number as u64), number as usize);
            index.remove(ItemId::from_bits(number as u64 / 2));
        }

        for number in 0..1000u16 {
            let expected = if number < 500 {
                None
            } else {
                Some(number as usize)
            };
            assert_eq!(index.get(ItemId::from_bits(number as u64)), expected);
        }
    }

    #[test]
    fn occurrences_come_in_order() {
        let (a, b) = (ItemId::root("a"), ItemId::root("b"));
        let occurrences = Occurrences::new(vec![a, b, a, a]);

        assert_eq!(occurrences.first(a), Some(0));
        assert_eq!(occurrences.first(b), Some(1));
        assert_eq!(occurrences.first(ItemId::root("c")), None);
        assert_eq!(occurrences.after(0), Some(2));
        assert_eq!(occurrences.after(1), None);
        assert_eq!(occurrences.after(2), Some(3));
        assert_eq!(occurrences.after(3), None);
    }

    #[test]
    fn a_path_prints_as_in_source() {
        let path = ItemPath::root("geometry").child("area");
        assert_eq!(format!("{path}"), "geometry::area");
    }

    #[test]
    #[unconfined]
    fn columns_count_characters() -> Result<(), FileTooLarge> {
        let file = SourceFile::new(String::from("first\nλ → end"))?;
        let (origin, span) = (6, Span::new(7, 3));

        assert_eq!(file.find_snippet(origin, span), Some("end"));
        assert_eq!(file.line(origin, span), 2);
        assert_eq!(file.column(origin, span), 5);
        Ok(())
    }
}
