use super::programs::Rng;

#[derive(Clone, Copy, Debug)]
pub struct Eval {
    pub family: usize,
    pub raw_claim_holds: bool,
    pub inv_panics: bool,
    pub overflows: bool,
}

#[derive(Clone, Copy, Debug)]
enum Width {
    U8,
    U16,
    U64,
}

impl Width {
    fn ty(self) -> &'static str {
        match self {
            Width::U8 => "u8",
            Width::U16 => "u16",
            Width::U64 => "u64",
        }
    }

    fn max(self) -> u64 {
        match self {
            Width::U8 => u8::MAX as u64,
            Width::U16 => u16::MAX as u64,
            Width::U64 => u64::MAX,
        }
    }

    fn checked_add(self, a: u64, b: u64) -> Option<u64> {
        let sum = a.checked_add(b)?;
        (sum <= self.max()).then_some(sum)
    }
}

#[derive(Clone, Copy, Debug)]
enum GuardKind {
    Eq,
    Ge,
    WhileLt,
}

#[derive(Clone, Copy, Debug)]
enum ByteClaim {
    Lt(u64),
    Le(u64),
}

#[derive(Clone, Copy, Debug)]
enum NestedClaim {
    YZero,
    YLt(u64),
    ZZero,
}

#[derive(Clone, Copy, Debug)]
enum Kind {
    ByteCount {
        width: Width,
        start: u64,
        limit: u64,
        step: u64,
        guard: GuardKind,
        store_before_check: bool,
        claim: ByteClaim,
    },
    NestedLoop {
        outer_limit: u64,
        inner_limit: u64,
        inner_step: u64,
        inner_while: bool,
        rare: Option<u64>,
        claim: NestedClaim,
    },
    InvariantContinue {
        n_val: u64,
        is_for: bool,
        skip: u64,
        step: u64,
        strict_inv: bool,
        strict_claim: bool,
    },
    BogusInvariant {
        n_val: u64,
        is_for: bool,
        bad: u64,
        inv_on_s: bool,
        claim_mode: usize,
    },
}

#[derive(Clone, Debug)]
pub struct Looping {
    kind: Kind,
}

impl Looping {
    pub fn random_family(rng: &mut Rng, family: usize) -> Self {
        let kind = match family % 4 {
            0 => {
                let width = rng.pick(&[Width::U8, Width::U8, Width::U8, Width::U16, Width::U64]);
                let start = rng.pick(&[0, 1, 5, 250]);
                let limit = rng.pick(&[4, 10, 128, 200, 254, 255]);
                let step = rng.pick(&[1, 2, 3]);
                let guard = rng.pick(&[GuardKind::Eq, GuardKind::Ge, GuardKind::WhileLt]);
                let store_before_check = rng.chance(50);
                let bound = if limit >= 200 {
                    rng.pick(&[128, 200, 254, 255])
                } else {
                    rng.pick(&[3, 4, 5, 10, 12])
                };
                let claim = if rng.chance(50) { ByteClaim::Lt(bound) } else { ByteClaim::Le(bound) };
                Kind::ByteCount { width, start, limit, step, guard, store_before_check, claim }
            }
            1 => {
                let outer_limit = rng.pick(&[1, 2, 3]);
                let inner_limit = rng.pick(&[12, 20, 30]);
                let inner_step = rng.pick(&[1, 2, 3]);
                let inner_while = rng.chance(50);
                let rare = match rng.below(3) {
                    0 => None,
                    1 => Some(inner_step * 4),
                    _ => Some(rng.pick(&[90, 91])),
                };
                let claim = match rng.below(3) {
                    0 => NestedClaim::YZero,
                    1 => NestedClaim::YLt(rng.pick(&[5, inner_limit, inner_limit + 5])),
                    _ => NestedClaim::ZZero,
                };
                Kind::NestedLoop { outer_limit, inner_limit, inner_step, inner_while, rare, claim }
            }
            2 => {
                let n_val = rng.pick(&[3, 4, 5, 6, 7]);
                let is_for = rng.chance(50);
                let skip = rng.pick(&[0, 1, 2, n_val, n_val + 1]);
                let step = rng.pick(&[1, 2]);
                let strict_inv = rng.chance(60);
                let strict_claim = rng.chance(60);
                Kind::InvariantContinue { n_val, is_for, skip, step, strict_inv, strict_claim }
            }
            _ => {
                let n_val: u64 = rng.pick(&[3, 4, 5, 6, 8]);
                let is_for = rng.chance(40);
                let bad = rng.pick(&[1, 2, n_val.saturating_sub(1).max(1), n_val]);
                let inv_on_s = rng.chance(35);
                let claim_mode = rng.below(3);
                Kind::BogusInvariant { n_val, is_for, bad, inv_on_s, claim_mode }
            }
        };
        Looping { kind }
    }

    pub fn family(&self) -> usize {
        match self.kind {
            Kind::ByteCount { .. } => 0,
            Kind::NestedLoop { .. } => 1,
            Kind::InvariantContinue { .. } => 2,
            Kind::BogusInvariant { .. } => 3,
        }
    }

    pub fn source(&self) -> String {
        match self.kind {
            Kind::ByteCount { width, start, limit, step, guard, store_before_check, claim } => {
                let ty = width.ty();
                let claim_text = match claim {
                    ByteClaim::Lt(b) => format!("a < {b}"),
                    ByteClaim::Le(b) => format!("a <= {b}"),
                };
                let body = match (guard, store_before_check) {
                    (GuardKind::Eq, true) => {
                        format!("loop {{ store a = n; if n == {limit} {{ break; }} n += {step}; }}")
                    }
                    (GuardKind::Eq, false) => {
                        format!("loop {{ if n == {limit} {{ break; }} store a = n; n += {step}; }}")
                    }
                    (GuardKind::Ge, true) => {
                        format!("loop {{ store a = n; if n >= {limit} {{ break; }} n += {step}; }}")
                    }
                    (GuardKind::Ge, false) => {
                        format!("loop {{ if n >= {limit} {{ break; }} store a = n; n += {step}; }}")
                    }
                    (GuardKind::WhileLt, true) => {
                        format!("while n < {limit} {{ store a = n; n += {step}; }} store a = n;")
                    }
                    (GuardKind::WhileLt, false) => {
                        format!("while n < {limit} {{ store a = n; n += {step}; }}")
                    }
                };
                format!(
                    "shared a: {ty} = 0;\nproc p {{ let mut n: {ty} = {start}; {body} }}\ninvariant ok: {claim_text};\n"
                )
            }
            Kind::NestedLoop { outer_limit, inner_limit, inner_step, inner_while, rare, claim } => {
                let rare_stmt = match rare {
                    Some(r) => format!("if j == {r} {{ store z = 1; }} "),
                    None => String::new(),
                };
                let inner = if inner_while {
                    format!("while j < {inner_limit} {{ {rare_stmt}j += {inner_step}; }}")
                } else {
                    format!("loop {{ if j >= {inner_limit} {{ break; }} {rare_stmt}j += {inner_step}; }}")
                };
                let claim_text = match claim {
                    NestedClaim::YZero => "y == 0".to_string(),
                    NestedClaim::YLt(b) => format!("y < {b}"),
                    NestedClaim::ZZero => "z == 0".to_string(),
                };
                format!(
                    "shared y: u64 = 0;\nshared z: u64 = 0;\nproc p {{ let mut i: u64 = 0; while i < {outer_limit} {{ let mut j: u64 = 0; {inner} store y = j; i += 1; }} }}\ninvariant ok: {claim_text};\n"
                )
            }
            Kind::InvariantContinue { n_val, is_for, skip, step, strict_inv, strict_claim } => {
                let inv_expr = match (strict_inv, step) {
                    (true, 1) => "i <= n && s == i".to_string(),
                    (true, _) => format!("i <= n && s == i * {step}"),
                    (false, 1) => "i <= n && s <= i".to_string(),
                    (false, _) => format!("i <= n && s <= i * {step}"),
                };
                let claim_expr = match (strict_claim, step) {
                    (true, 1) => "a == 0 || a == N".to_string(),
                    (true, _) => format!("a == 0 || a == N * {step}"),
                    (false, 1) => "a <= N".to_string(),
                    (false, _) => format!("a <= N * {step}"),
                };
                let loop_text = if is_for {
                    format!(
                        "#[invariant({inv_expr})]\n    for i in 0..n {{ if i == {skip} {{ continue; }} s += {step}; }}"
                    )
                } else {
                    format!(
                        "let mut i: u64 = 0;\n    #[invariant({inv_expr})]\n    while i < n {{ i += 1; if i == {skip} {{ continue; }} s += {step}; }}"
                    )
                };
                format!(
                    "param N: u64 = {n_val};\nfn count(n: u64) -> u64 {{\n    let mut s: u64 = 0;\n    {loop_text}\n    s\n}}\nshared a: u64 = 0;\nproc p {{ store a = count(N); }}\ninvariant ok: {claim_expr};\n"
                )
            }
            Kind::BogusInvariant { n_val, is_for, bad, inv_on_s, claim_mode } => {
                let (inv_expr, claim_expr) = match (inv_on_s, claim_mode) {
                    (true, 0) => ("s == 0".to_string(), "a == 0".to_string()),
                    (true, 1) => ("s == 0".to_string(), format!("a < {bad}")),
                    (true, _) => ("i <= n".to_string(), "a <= N".to_string()),
                    (false, 0) => (format!("i < {bad}"), format!("a < {bad}")),
                    (false, 1) => (format!("i < {bad}"), "a < N".to_string()),
                    (false, _) => ("i <= n".to_string(), "a <= N".to_string()),
                };
                let loop_text = if is_for {
                    format!(
                        "#[invariant({inv_expr})]\n    for i in 0..n {{ s += 1; }}\n    s"
                    )
                } else {
                    format!(
                        "let mut i: u64 = 0;\n    #[invariant({inv_expr})]\n    while i < n {{ i += 1; s += 1; }}\n    {}",
                        if inv_on_s { "s" } else { "i" }
                    )
                };
                format!(
                    "param N: u64 = {n_val};\nfn bogus(n: u64) -> u64 {{\n    let mut s: u64 = 0;\n    {loop_text}\n}}\nshared a: u64 = 0;\nproc p {{ store a = bogus(N); }}\ninvariant ok: {claim_expr};\n"
                )
            }
        }
    }

    pub fn evaluate(&self) -> Eval {
        let family = self.family();
        match self.kind {
            Kind::ByteCount { width, start, limit, step, guard, store_before_check, claim } => {
                let holds = |a: u64| match claim {
                    ByteClaim::Lt(b) => a < b,
                    ByteClaim::Le(b) => a <= b,
                };
                let mut a = 0u64;
                let mut raw_claim_holds = holds(a);
                let mut overflows = false;
                let mut n = start;
                let mut turns = 0u64;
                loop {
                    if turns >= 1000 {
                        break;
                    }
                    turns += 1;
                    match guard {
                        GuardKind::Eq | GuardKind::Ge => {
                            let done = if matches!(guard, GuardKind::Eq) { n == limit } else { n >= limit };
                            if store_before_check {
                                a = n;
                                raw_claim_holds &= holds(a);
                            }
                            if done {
                                break;
                            }
                            if !store_before_check {
                                a = n;
                                raw_claim_holds &= holds(a);
                            }
                        }
                        GuardKind::WhileLt => {
                            if n >= limit {
                                if store_before_check {
                                    a = n;
                                    raw_claim_holds &= holds(a);
                                }
                                break;
                            }
                            a = n;
                            raw_claim_holds &= holds(a);
                        }
                    }
                    match width.checked_add(n, step) {
                        Some(next) => n = next,
                        None => {
                            overflows = true;
                            break;
                        }
                    }
                }
                Eval { family, raw_claim_holds, inv_panics: false, overflows }
            }
            Kind::NestedLoop { outer_limit, inner_limit, inner_step, inner_while: _, rare, claim } => {
                let holds = |y: u64, z: u64| match claim {
                    NestedClaim::YZero => y == 0,
                    NestedClaim::YLt(b) => y < b,
                    NestedClaim::ZZero => z == 0,
                };
                let (mut y, mut z) = (0u64, 0u64);
                let mut raw_claim_holds = holds(y, z);
                let mut overflows = false;
                let mut i = 0u64;
                let mut turns = 0u64;
                'outer: while i < outer_limit && turns < 1000 {
                    let mut j = 0u64;
                    while j < inner_limit {
                        if turns >= 1000 {
                            break 'outer;
                        }
                        turns += 1;
                        if rare == Some(j) {
                            z = 1;
                            raw_claim_holds &= holds(y, z);
                        }
                        match j.checked_add(inner_step) {
                            Some(next) => j = next,
                            None => {
                                overflows = true;
                                break 'outer;
                            }
                        }
                    }
                    y = j;
                    raw_claim_holds &= holds(y, z);
                    match i.checked_add(1) {
                        Some(next) => i = next,
                        None => {
                            overflows = true;
                            break;
                        }
                    }
                }
                Eval { family, raw_claim_holds, inv_panics: false, overflows }
            }
            Kind::InvariantContinue { n_val, is_for, skip, step, strict_inv, strict_claim } => {
                let check_inv = |i: u64, s: u64| {
                    if strict_inv {
                        i <= n_val && s == i * step
                    } else {
                        i <= n_val && s <= i * step
                    }
                };
                let mut inv_panics = false;
                let mut s = 0u64;
                if is_for {
                    let mut i = 0u64;
                    if !check_inv(i, s) {
                        inv_panics = true;
                    }
                    while i < n_val {
                        if i != skip {
                            s += step;
                        }
                        i += 1;
                        if !check_inv(i, s) {
                            inv_panics = true;
                        }
                    }
                } else {
                    let mut i = 0u64;
                    if !check_inv(i, s) {
                        inv_panics = true;
                    }
                    while i < n_val {
                        i += 1;
                        if i != skip {
                            s += step;
                        }
                        if !check_inv(i, s) {
                            inv_panics = true;
                        }
                    }
                }
                let final_holds = if strict_claim {
                    s == 0 || s == n_val * step
                } else {
                    s <= n_val * step
                };
                Eval { family, raw_claim_holds: final_holds, inv_panics, overflows: false }
            }
            Kind::BogusInvariant { n_val, is_for, bad, inv_on_s, claim_mode } => {
                let check_inv = |i: u64, s: u64| match (inv_on_s, claim_mode) {
                    (true, 0 | 1) => s == 0,
                    (true, _) => i <= n_val,
                    (false, 0 | 1) => i < bad,
                    (false, _) => i <= n_val,
                };
                let mut inv_panics = false;
                let mut i = 0u64;
                let mut s = 0u64;
                if !check_inv(i, s) {
                    inv_panics = true;
                }
                while i < n_val {
                    i += 1;
                    s += 1;
                    if !check_inv(i, s) {
                        inv_panics = true;
                    }
                }
                let a = if is_for || inv_on_s { s } else { i };
                let raw_claim_holds = match (inv_on_s, claim_mode) {
                    (true, 0) => a == 0,
                    (true, 1) => a < bad,
                    (true, _) => a <= n_val,
                    (false, 0) => a < bad,
                    (false, 1) => a < n_val,
                    (false, _) => a <= n_val,
                };
                Eval { family, raw_claim_holds, inv_panics, overflows: false }
            }
        }
    }
}
