// Modified by Anthropic, 2026-12-14

//! Between an array and a tuple of one type.

macro_rules! same {
    ($name:ident, $T:ty) => {
        $T
    };
}

macro_rules! conversions {
    ($($len:literal $fields:path: $($name:ident)*;)*) => {$(
        impl<T> From<[T; $len]> for ($(same!($name, T),)*) {
            ghost from_gives = { λ array tuple. array ≡ $fields tuple };

            #[inline]
            fn from(array: [T; $len]) -> Self {
                let [$($name),*] = array;
                ($($name,)*)
            }
        }

        impl<T> From<($(same!($name, T),)*)> for [T; $len] {
            ghost from_gives = { λ tuple array. array ≡ $fields tuple };

            #[inline]
            fn from(tuple: ($(same!($name, T),)*)) -> Self {
                let ($($name,)*) = tuple;
                [$($name),*]
            }
        }
    )*};
}

conversions! {
    1 specs::Sequences::Tuples::of_1: a;
    2 specs::Sequences::Tuples::of_2: a b;
    3 specs::Sequences::Tuples::of_3: a b c;
    4 specs::Sequences::Tuples::of_4: a b c d;
    5 specs::Sequences::Tuples::of_5: a b c d e;
    6 specs::Sequences::Tuples::of_6: a b c d e f;
    7 specs::Sequences::Tuples::of_7: a b c d e f g;
    8 specs::Sequences::Tuples::of_8: a b c d e f g h;
    9 specs::Sequences::Tuples::of_9: a b c d e f g h i;
    10 specs::Sequences::Tuples::of_10: a b c d e f g h i j;
    11 specs::Sequences::Tuples::of_11: a b c d e f g h i j k;
    12 specs::Sequences::Tuples::of_12: a b c d e f g h i j k l;
}
