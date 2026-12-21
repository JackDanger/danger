// Modified by Anthropic, 2026-12-14

use crate::intrinsics::truncating_cast;

macro_rules! bytes {
    ($number:ident: $($shift:literal)*) => { &[truncating_cast($number) $(, truncating_cast($number >> $shift))*] };
}

/// A number is written as its bytes, the lowest first. An impl that gives no `state` may do otherwise.
pub trait Hasher {
    /// The default ignores every write, and so promises nothing.
    ghost state: { Self → specs.hash.State } = { λ _. specs.hash.unchanging };

    ghost digest: { specs.hash.Digest } = { λ _. None };

    fn finish(&self) -> u64
        ensures { specs.hash.Admits (digest (state self.now)) result };

    fn write(&mut self, bytes: &[u8])
        ensures { state self.new ≡ specs.hash.bytes bytes.now (state self.old) };

    #[inline]
    fn write_u8(&mut self, number: u8)
        ensures { state self.new ≡ specs.hash.unsigned 1 number (state self.old) }
    {
        self.write(&[number]);
    }

    #[inline]
    fn write_u16(&mut self, number: u16)
        ensures { state self.new ≡ specs.hash.unsigned 2 number (state self.old) }
    {
        self.write(bytes!(number: 8));
    }

    #[inline]
    fn write_u32(&mut self, number: u32)
        ensures { state self.new ≡ specs.hash.unsigned 4 number (state self.old) }
    {
        self.write(bytes!(number: 8 16 24));
    }

    #[inline]
    fn write_u64(&mut self, number: u64)
        ensures { state self.new ≡ specs.hash.unsigned 8 number (state self.old) }
    {
        self.write(bytes!(number: 8 16 24 32 40 48 56));
    }

    fn write_u128(&mut self, number: u128)
        ensures { state self.new ≡ specs.hash.unsigned 16 number (state self.old) }
    {
        self.write(bytes!(number: 8 16 24 32 40 48 56 64 72 80 88 96 104 112 120));
    }

    #[inline]
    fn write_usize(&mut self, number: usize)
        ensures { state self.new ≡ specs.hash.unsigned 8 number (state self.old) }
    {
        let wide = number as u64;
        self.write(bytes!(wide: 8 16 24 32 40 48 56));
    }

    #[inline]
    fn write_i8(&mut self, number: i8)
        ensures { state self.new ≡ specs.hash.signed 1 number (state self.old) }
    {
        self.write_u8(truncating_cast(number));
    }

    #[inline]
    fn write_i16(&mut self, number: i16)
        ensures { state self.new ≡ specs.hash.signed 2 number (state self.old) }
    {
        self.write_u16(truncating_cast(number));
    }

    #[inline]
    fn write_i32(&mut self, number: i32)
        ensures { state self.new ≡ specs.hash.signed 4 number (state self.old) }
    {
        self.write_u32(truncating_cast(number));
    }

    #[inline]
    fn write_i64(&mut self, number: i64)
        ensures { state self.new ≡ specs.hash.signed 8 number (state self.old) }
    {
        self.write_u64(truncating_cast(number));
    }

    fn write_i128(&mut self, number: i128)
        ensures { state self.new ≡ specs.hash.signed 16 number (state self.old) }
    {
        self.write_u128(truncating_cast(number));
    }

    fn write_isize(&mut self, number: isize)
        ensures { state self.new ≡ specs.hash.signed 8 number (state self.old) }
    {
        // A narrower `usize` can't hold a negative number's eight bytes.
        let wide: u64 = truncating_cast(number);
        let word: usize = truncating_cast(wide);
        let widened: u64 = truncating_cast(word);
        if widened == wide { self.write_usize(word) } else { self.write_u64(wide) }
    }
}

macro_rules! behind_a_reference {
    ($($method:ident($number:ty))*) => {
        impl<H: Hasher> Hasher for &mut H {
            ghost state = { λ it. H-Hasher.state it.old };

            ghost digest = { H-Hasher.digest };

            #[inline]
            fn finish(&self) -> u64 {
                H::finish(&**self)
            }

            #[inline]
            fn write(&mut self, bytes: &[u8]) {
                H::write(&mut **self, bytes);
            }

            $(#[inline]
            fn $method(&mut self, number: $number) {
                H::$method(&mut **self, number);
            })*
        }
    };
}

behind_a_reference! {
    write_u8(u8) write_u16(u16) write_u32(u32) write_u64(u64) write_u128(u128) write_usize(usize)
    write_i8(i8) write_i16(i16) write_i32(i32) write_i64(i64) write_i128(i128) write_isize(isize)
}
