// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items with 300 generic parameters and as many bounds. Each result depends on the arguments' order.

trait Weight {
    fn weight() -> u32;
}

macro_rules! weights {
    ($($ty:ty = $weight:literal),*) => {
        $(impl Weight for $ty {
            fn weight() -> u32 {
                $weight
            }
        })*
    };
}

weights!(u8 = 1, u16 = 2, u32 = 3, u64 = 4);

fn mix(so_far: u32, next: u32) -> u32 {
    so_far.wrapping_mul(31).wrapping_add(next)
}

trait Sum {
    fn sum(&self) -> u32;
}

macro_rules! many {
    ($($name:ident $ty:ty,)*) => {
        fn expected() -> u32 {
            let mut sum = 0;
            $(sum = mix(sum, <$ty as Weight>::weight());)*
            sum
        }

        #[inline(never)]
        fn sum_of<$($name: Weight),*>() -> u32 {
            let mut sum = 0;
            $(sum = mix(sum, $name::weight());)*
            sum
        }

        #[derive(Drop)]
        struct Many<$($name),*>($($name),*);

        impl<$($name: Weight),*> Sum for Many<$($name),*> {
            fn sum(&self) -> u32 {
                sum_of::<$($name),*>()
            }
        }

        trait Summer {
            fn sum_for<$($name: Weight),*>(&self) -> u32;
        }

        impl Summer for u8 {
            fn sum_for<$($name: Weight),*>(&self) -> u32 {
                sum_of::<$($name),*>()
            }
        }

        #[inline(never)]
        fn last<$($name),*>(many: &Many<$($name),*>) -> &T299 {
            &many.299
        }

        #[inline(never)]
        fn through_dyns(many: &dyn Sum, summer: &dyn Summer) -> (u32, u32) {
            (many.sum(), summer.sum_for::<$($ty),*>())
        }

        fn main() -> u8 {
            let many = Many($(<$ty>::MAX),*);
            let (by_impl, by_method) = through_dyns(&many, &0u8);
            let pointer: fn() -> u32 = sum_of::<$($ty),*>;

            let sum = expected();
            if sum_of::<$($ty),*>() == sum
                && by_impl == sum
                && by_method == sum
                && pointer() == sum
                && *last(&many) == u64::MAX
            {
                42
            } else {
                0
            }
        }
    };
}

many! {
    T0 u8, T1 u16, T2 u64, T3 u32, T4 u8, T5 u64, T6 u16, T7 u8, T8 u16, T9 u64, T10 u32, T11 u8,
    T12 u64, T13 u16, T14 u8, T15 u16, T16 u64, T17 u32, T18 u8, T19 u64, T20 u16, T21 u8, T22 u16,
    T23 u64, T24 u32, T25 u8, T26 u64, T27 u16, T28 u8, T29 u16, T30 u64, T31 u32, T32 u8, T33 u64,
    T34 u16, T35 u8, T36 u16, T37 u64, T38 u32, T39 u8, T40 u64, T41 u16, T42 u8, T43 u16, T44 u64,
    T45 u32, T46 u8, T47 u64, T48 u16, T49 u8, T50 u16, T51 u64, T52 u32, T53 u8, T54 u64, T55 u16,
    T56 u8, T57 u16, T58 u64, T59 u32, T60 u8, T61 u64, T62 u16, T63 u8, T64 u16, T65 u64, T66 u32,
    T67 u8, T68 u64, T69 u16, T70 u8, T71 u16, T72 u64, T73 u32, T74 u8, T75 u64, T76 u16, T77 u8,
    T78 u16, T79 u64, T80 u32, T81 u8, T82 u64, T83 u16, T84 u8, T85 u16, T86 u64, T87 u32, T88 u8,
    T89 u64, T90 u16, T91 u8, T92 u16, T93 u64, T94 u32, T95 u8, T96 u64, T97 u16, T98 u8, T99 u16,
    T100 u64, T101 u32, T102 u8, T103 u64, T104 u16, T105 u8, T106 u16, T107 u64, T108 u32, T109 u8,
    T110 u64, T111 u16, T112 u8, T113 u16, T114 u64, T115 u32, T116 u8, T117 u64, T118 u16, T119 u8,
    T120 u16, T121 u64, T122 u32, T123 u8, T124 u64, T125 u16, T126 u8, T127 u16, T128 u64,
    T129 u32, T130 u8, T131 u64, T132 u16, T133 u8, T134 u16, T135 u64, T136 u32, T137 u8, T138 u64,
    T139 u16, T140 u8, T141 u16, T142 u64, T143 u32, T144 u8, T145 u64, T146 u16, T147 u8, T148 u16,
    T149 u64, T150 u32, T151 u8, T152 u64, T153 u16, T154 u8, T155 u16, T156 u64, T157 u32, T158 u8,
    T159 u64, T160 u16, T161 u8, T162 u16, T163 u64, T164 u32, T165 u8, T166 u64, T167 u16, T168 u8,
    T169 u16, T170 u64, T171 u32, T172 u8, T173 u64, T174 u16, T175 u8, T176 u16, T177 u64,
    T178 u32, T179 u8, T180 u64, T181 u16, T182 u8, T183 u16, T184 u64, T185 u32, T186 u8, T187 u64,
    T188 u16, T189 u8, T190 u16, T191 u64, T192 u32, T193 u8, T194 u64, T195 u16, T196 u8, T197 u16,
    T198 u64, T199 u32, T200 u8, T201 u64, T202 u16, T203 u8, T204 u16, T205 u64, T206 u32, T207 u8,
    T208 u64, T209 u16, T210 u8, T211 u16, T212 u64, T213 u32, T214 u8, T215 u64, T216 u16, T217 u8,
    T218 u16, T219 u64, T220 u32, T221 u8, T222 u64, T223 u16, T224 u8, T225 u16, T226 u64,
    T227 u32, T228 u8, T229 u64, T230 u16, T231 u8, T232 u16, T233 u64, T234 u32, T235 u8, T236 u64,
    T237 u16, T238 u8, T239 u16, T240 u64, T241 u32, T242 u8, T243 u64, T244 u16, T245 u8, T246 u16,
    T247 u64, T248 u32, T249 u8, T250 u64, T251 u16, T252 u8, T253 u16, T254 u64, T255 u32, T256 u8,
    T257 u64, T258 u16, T259 u8, T260 u16, T261 u64, T262 u32, T263 u8, T264 u64, T265 u16, T266 u8,
    T267 u16, T268 u64, T269 u32, T270 u8, T271 u64, T272 u16, T273 u8, T274 u16, T275 u64,
    T276 u32, T277 u8, T278 u64, T279 u16, T280 u8, T281 u16, T282 u64, T283 u32, T284 u8, T285 u64,
    T286 u16, T287 u8, T288 u16, T289 u64, T290 u32, T291 u8, T292 u64, T293 u16, T294 u8, T295 u16,
    T296 u64, T297 u32, T298 u8, T299 u64,
}
