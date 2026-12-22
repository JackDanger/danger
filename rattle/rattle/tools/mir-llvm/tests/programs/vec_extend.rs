use std::hint::black_box;

#[inline(never)]
fn append_words(bytes: &mut Vec<u8>, words: &[u64]) {
    for &word in words {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
}

fn main() {
    let words = black_box([0x0807_0605_0403_0201, 0x100f_0e0d_0c0b_0a09]);
    for capacity in [0, 9, 32] {
        let mut bytes = Vec::with_capacity(black_box(capacity));
        bytes.push(0);
        append_words(&mut bytes, &words);
        bytes.extend_from_slice(black_box(&[]));
        bytes.extend_from_slice(&[17, 18, 19][..black_box(2)]);
        assert_eq!(bytes.len(), 19);
        for (i, &byte) in bytes.iter().enumerate() {
            assert_eq!(byte as usize, i);
        }
        println!("{bytes:?}");
    }

    // Elements with destructors must still be cloned.
    let mut words = [String::from("first"), String::from("second")];
    let mut copies = Vec::new();
    copies.extend_from_slice(&words);
    words[0].push('!');
    assert_eq!(copies[0], "first");
    println!("{copies:?} {words:?}");
}
