//! Structural induction on family order. Supports shared resources,
//! non-negative affine counts/depths/widths, and smallest counterexamples.
use super::arithmetic::Expr;
use super::parse::{Claim, Plan, Selection};
use super::runtime::{Listing, Mode, Result};
use std::collections::{BTreeMap, BTreeSet};

const MAX_SEARCH_SUM: u64 = 48;
const MAX_SEARCH_PROBES: usize = 25_000;
const MAX_ZEROABLE_PARAMS: usize = 12;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Affine {
    constant: i128,
    coeffs: BTreeMap<String, i128>,
}

/// An all-n depth bound: an exact affine part and the `ceil_div(n, d)` leaves it sums
/// (each as `coefficient * ceil(numerator, ..)` — the divisor is exact affine and never
/// enters the floor, because any divisor the plan accepts a binding with is >= 1). A
/// numerator at least 1 for every binding gives its leaf the floor 1, an
/// identically-zero one the exact 0; a bound that needs the ceiling above 1 to hold
/// refuses, and `--prove` decides it.
#[derive(Clone, Debug)]
struct DepthBound {
    base: Affine,
    ceils: Vec<(i128, Affine)>,
}

impl DepthBound {
    fn build(e: &Expr, vars: &BTreeMap<String, i128>) -> Result<Self> {
        if let Expr::Binary(op, a, b) = e {
            if op == "ceil_div" {
                return Self::ceil(a, b, vars);
            }
        }
        if let Ok(base) = Affine::from_expr(e, vars) {
            return Ok(Self { base, ceils: Vec::new() });
        }
        let Expr::Binary(op, a, b) = e else {
            return Ok(Self { base: Affine::from_expr(e, vars)?, ceils: Vec::new() });
        };
        match op.as_str() {
            "+" => Self::build(a, vars)?.add(Self::build(b, vars)?, 1, vars),
            "-" => Self::build(a, vars)?.add(Self::build(b, vars)?, -1, vars),
            "*" => {
                let l = Self::build(a, vars)?;
                let r = Self::build(b, vars)?;
                if let (true, Some(c)) = (l.ceils.is_empty(), l.base.as_const()) {
                    return r.scale(c);
                }
                if let (true, Some(c)) = (r.ceils.is_empty(), r.base.as_const()) {
                    return l.scale(c);
                }
                Err("nonlinear multiplication is not supported in all-n proof".into())
            }
            other => Err(format!("nonlinear `{other}` is not supported in all-n proof")),
        }
    }

    /// One `ceil_div(n, d)` leaf: exact where both sides are constants, 0 where the
    /// numerator is identically 0, and a floor-carrying leaf otherwise — the floor's
    /// decision per zero-set belongs to `resolve`.
    fn ceil(a: &Expr, b: &Expr, vars: &BTreeMap<String, i128>) -> Result<Self> {
        let p = Affine::from_expr(a, vars)?;
        let d = Affine::from_expr(b, vars)?;
        if let (Some(pc), Some(dc)) = (p.as_const(), d.as_const()) {
            let pcu = u64::try_from(pc).map_err(|_| "constant out of u64 range in all-n proof")?;
            let dcu = u64::try_from(dc).map_err(|_| "constant out of u64 range in all-n proof")?;
            let folded = Expr::Binary("ceil_div".into(), Box::new(Expr::Num(pcu)), Box::new(Expr::Num(dcu)));
            let value = folded.eval(&BTreeMap::new()).map_err(|e| format!("{e} in all-n proof"))?;
            return Ok(Self { base: Affine::constant(i128::from(value)), ceils: Vec::new() });
        }
        if p.coeffs.values().any(|&c| c < 0) {
            return Err("a `ceil_div` bound needs a non-negative numerator; try `--prove`".into());
        }
        if p.as_const() == Some(0) {
            return Ok(Self { base: Affine::zero(), ceils: Vec::new() });
        }
        Ok(Self { base: Affine::zero(), ceils: vec![(1, p)] })
    }

    fn add(mut self, other: Self, sign: i128, vars: &BTreeMap<String, i128>) -> Result<Self> {
        if sign < 0 && !other.ceils.is_empty() {
            return Err("a subtracted `ceil_div` term needs its exact value in all-n proof; try `--prove`".into());
        }
        self.base.add_assign(&other.base, sign)?;
        for (coef, num) in other.ceils {
            let next = coef.checked_mul(sign).ok_or("integer overflow in symbolic expression")?;
            if next <= 0 {
                return Err("a `ceil_div` bound needs a positive coefficient; try `--prove`".into());
            }
            self.ceils.push((next, num));
        }
        if sign < 0 && !self.base.is_non_negative(vars) {
            return Err("subtraction may underflow u64 in all-n proof".into());
        }
        Ok(self)
    }

    fn scale(self, factor: i128) -> Result<Self> {
        if factor == 0 {
            return Ok(Self { base: Affine::zero(), ceils: Vec::new() });
        }
        if factor < 0 {
            return Err("a `ceil_div` bound needs a positive coefficient; try `--prove`".into());
        }
        let mut ceils = Vec::with_capacity(self.ceils.len());
        for (coef, num) in self.ceils {
            ceils.push((coef.checked_mul(factor).ok_or("integer overflow in symbolic expression")?, num));
        }
        Ok(Self { base: self.base.scale(factor)?, ceils })
    }

    /// The bound on `zeros`' subdomain: the base part restricted, and each ceil leaf at
    /// its floor on the restricted minimum — exactly 0 where its numerator is
    /// identically 0, 1 where that minimum is at least 1.
    fn resolve(&self, zeros: &BTreeSet<&str>, vars: &BTreeMap<String, i128>) -> Result<Affine> {
        let mut out = self.base.restrict_zero(zeros);
        for (coef, num) in &self.ceils {
            let num_z = num.restrict_zero(zeros);
            let Some(min) = num_z.min_value(vars) else {
                return Err("the bound's `ceil_div` numerator is not known positive; try `--prove`".into());
            };
            let floor = if num_z.is_zero() {
                0
            } else if min >= 1 {
                1
            } else {
                return Err("the bound needs the exact value of `ceil_div` here, not its floor; try `--prove`".into());
            };
            let step = coef.checked_mul(floor).ok_or("integer overflow in symbolic expression")?;
            out.add_assign(&Affine::constant(step), 1)?;
        }
        Ok(out)
    }
}

impl Affine {
    fn zero() -> Self {
        Self {
            constant: 0,
            coeffs: BTreeMap::new(),
        }
    }

    fn constant(c: i128) -> Self {
        Self {
            constant: c,
            coeffs: BTreeMap::new(),
        }
    }

    fn var(name: &str) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(name.to_owned(), 1);
        Self {
            constant: 0,
            coeffs,
        }
    }

    fn is_zero(&self) -> bool {
        self.constant == 0 && self.coeffs.is_empty()
    }

    fn as_const(&self) -> Option<i128> {
        self.coeffs.is_empty().then_some(self.constant)
    }

    fn add_assign(&mut self, other: &Self, sign: i128) -> Result<()> {
        let term_c = other
            .constant
            .checked_mul(sign)
            .ok_or("integer overflow in symbolic expression")?;
        self.constant = self
            .constant
            .checked_add(term_c)
            .ok_or("integer overflow in symbolic expression")?;
        for (name, &coeff) in &other.coeffs {
            let delta = coeff
                .checked_mul(sign)
                .ok_or("integer overflow in symbolic expression")?;
            let next = self
                .coeffs
                .get(name)
                .copied()
                .unwrap_or(0)
                .checked_add(delta)
                .ok_or("integer overflow in symbolic expression")?;
            if next == 0 {
                self.coeffs.remove(name);
            } else {
                self.coeffs.insert(name.clone(), next);
            }
        }
        Ok(())
    }

    fn scale(&self, factor: i128) -> Result<Self> {
        if factor == 0 {
            return Ok(Self::zero());
        }
        let constant = self
            .constant
            .checked_mul(factor)
            .ok_or("integer overflow in symbolic expression")?;
        let mut coeffs = BTreeMap::new();
        for (name, &coeff) in &self.coeffs {
            let next = coeff
                .checked_mul(factor)
                .ok_or("integer overflow in symbolic expression")?;
            if next != 0 {
                coeffs.insert(name.clone(), next);
            }
        }
        Ok(Self { constant, coeffs })
    }

    fn min_value(&self, vars: &BTreeMap<String, i128>) -> Option<i128> {
        let mut total = self.constant;
        for (name, &coeff) in &self.coeffs {
            if coeff < 0 {
                return None;
            }
            let min_v = *vars.get(name)?;
            total = total.checked_add(coeff.checked_mul(min_v)?)?;
        }
        Some(total)
    }

    fn is_non_negative(&self, vars: &BTreeMap<String, i128>) -> bool {
        self.min_value(vars).is_some_and(|m| m >= 0)
    }

    fn is_strictly_positive(&self, vars: &BTreeMap<String, i128>) -> bool {
        self.min_value(vars).is_some_and(|m| m >= 1)
    }

    fn restrict_zero(&self, zeros: &BTreeSet<&str>) -> Self {
        let mut coeffs = BTreeMap::new();
        for (name, &coeff) in &self.coeffs {
            if !zeros.contains(name.as_str()) {
                coeffs.insert(name.clone(), coeff);
            }
        }
        Self {
            constant: self.constant,
            coeffs,
        }
    }

    fn from_expr(e: &Expr, vars: &BTreeMap<String, i128>) -> Result<Self> {
        match e {
            Expr::Num(n) => Ok(Self::constant(i128::from(*n))),
            Expr::Name(s) => {
                if vars.contains_key(s) {
                    Ok(Self::var(s))
                } else {
                    Err(format!("unknown parameter `{s}`"))
                }
            }
            Expr::Binary(op, a, b) => {
                let mut lhs = Self::from_expr(a, vars)?;
                let rhs = Self::from_expr(b, vars)?;
                match op.as_str() {
                    "+" => {
                        lhs.add_assign(&rhs, 1)?;
                        Ok(lhs)
                    }
                    "-" => {
                        lhs.add_assign(&rhs, -1)?;
                        if !lhs.is_non_negative(vars) {
                            return Err("subtraction may underflow u64 in all-n proof".into());
                        }
                        Ok(lhs)
                    }
                    "*" => {
                        if let Some(c) = lhs.as_const() {
                            rhs.scale(c)
                        } else if let Some(c) = rhs.as_const() {
                            lhs.scale(c)
                        } else {
                            Err("nonlinear multiplication is not supported in all-n proof".into())
                        }
                    }
                    "/" | "%" | "ceil_div" | "min" | "max" => {
                        if let (Some(ac), Some(bc)) = (lhs.as_const(), rhs.as_const()) {
                            let au = u64::try_from(ac)
                                .map_err(|_| "constant out of u64 range in all-n proof")?;
                            let bu = u64::try_from(bc)
                                .map_err(|_| "constant out of u64 range in all-n proof")?;
                            let folded = Expr::Binary(
                                op.clone(),
                                Box::new(Expr::Num(au)),
                                Box::new(Expr::Num(bu)),
                            )
                            .eval(&BTreeMap::new())?;
                            Ok(Self::constant(i128::from(folded)))
                        } else {
                            Err(format!(
                                "nonlinear `{op}` is not supported in all-n proof"
                            ))
                        }
                    }
                    other => Err(format!("unsupported operator `{other}` in all-n proof")),
                }
            }
        }
    }

    fn fmt_human(&self) -> String {
        let mut parts = Vec::new();
        if self.constant != 0 || self.coeffs.is_empty() {
            parts.push(self.constant.to_string());
        }
        for (name, &coeff) in &self.coeffs {
            let abs = coeff.unsigned_abs();
            let term = if abs == 1 {
                name.clone()
            } else {
                format!("{abs} * {name}")
            };
            if parts.is_empty() {
                if coeff < 0 {
                    parts.push(format!("-{term}"));
                } else {
                    parts.push(term);
                }
            } else if coeff < 0 {
                parts.push(format!("- {term}"));
            } else {
                parts.push(format!("+ {term}"));
            }
        }
        parts.join(" ")
    }
}

fn format_ce(env: &BTreeMap<String, u64>) -> String {
    env.iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn with_ce(msg: String, ce: Option<BTreeMap<String, u64>>) -> String {
    match ce {
        Some(env) => format!("{msg} (counterexample: {})", format_ce(&env)),
        None => msg,
    }
}

fn extract_constants(e: &Expr, out: &mut BTreeSet<u64>) {
    match e {
        Expr::Num(c) => {
            out.insert(c.saturating_sub(1));
            out.insert(*c);
            out.insert(c.saturating_add(1));
        }
        Expr::Name(_) => {}
        Expr::Binary(_, a, b) => {
            extract_constants(a, out);
            extract_constants(b, out);
        }
    }
}

fn collect_constants(plan: &Plan, claim: &Claim) -> BTreeSet<u64> {
    let mut out = BTreeSet::new();
    extract_constants(&plan.width, &mut out);
    for f in &plan.effects {
        extract_constants(&f.count, &mut out);
    }
    extract_constants(&claim.width, &mut out);
    extract_constants(&claim.depth, &mut out);
    for e in claim.work.values() {
        extract_constants(e, &mut out);
    }
    for e in claim.resource_depth.values() {
        extract_constants(e, &mut out);
    }
    out
}

fn enum_excess(
    params: &[(String, bool)],
    idx: usize,
    rem: u64,
    env: &mut BTreeMap<String, u64>,
    probes: &mut usize,
    pred: &dyn Fn(&BTreeMap<String, u64>) -> bool,
) -> Option<BTreeMap<String, u64>> {
    if *probes >= MAX_SEARCH_PROBES {
        return None;
    }
    let (name, positive) = &params[idx];
    let min_v = u64::from(*positive);
    if idx + 1 == params.len() {
        let val = min_v.checked_add(rem)?;
        env.insert(name.clone(), val);
        *probes += 1;
        return pred(env).then(|| env.clone());
    }
    for take in 0..=rem {
        let Some(val) = min_v.checked_add(take) else {
            break;
        };
        env.insert(name.clone(), val);
        if let Some(found) = enum_excess(params, idx + 1, rem - take, env, probes, pred) {
            return Some(found);
        }
        if *probes >= MAX_SEARCH_PROBES {
            return None;
        }
    }
    None
}

fn enum_choices(
    params: &[(String, bool)],
    choices: &[Vec<u64>],
    idx: usize,
    env: &mut BTreeMap<String, u64>,
    probes: &mut usize,
    pred: &dyn Fn(&BTreeMap<String, u64>) -> bool,
) -> Option<BTreeMap<String, u64>> {
    if *probes >= MAX_SEARCH_PROBES {
        return None;
    }
    if idx == params.len() {
        *probes += 1;
        return pred(env).then(|| env.clone());
    }
    let name = &params[idx].0;
    for &val in &choices[idx] {
        env.insert(name.clone(), val);
        if let Some(found) = enum_choices(params, choices, idx + 1, env, probes, pred) {
            return Some(found);
        }
        if *probes >= MAX_SEARCH_PROBES {
            return None;
        }
    }
    None
}

fn search_smallest_static(
    params: &[(String, bool)],
    extra_vals: &BTreeSet<u64>,
    pred: &dyn Fn(&BTreeMap<String, u64>) -> bool,
) -> Option<BTreeMap<String, u64>> {
    if params.is_empty() {
        let empty = BTreeMap::new();
        return pred(&empty).then_some(empty);
    }
    let mut env = BTreeMap::new();
    let mut probes = 0usize;
    for sum in 0..=MAX_SEARCH_SUM {
        if let Some(found) = enum_excess(params, 0, sum, &mut env, &mut probes, pred) {
            return Some(found);
        }
        if probes >= MAX_SEARCH_PROBES {
            break;
        }
    }
    let base_env: BTreeMap<String, u64> = params
        .iter()
        .map(|(n, pos)| (n.clone(), u64::from(*pos)))
        .collect();
    for (name, positive) in params {
        let min_v = u64::from(*positive);
        for &val in extra_vals {
            if val < min_v {
                continue;
            }
            let mut spike = base_env.clone();
            spike.insert(name.clone(), val);
            if pred(&spike) {
                return Some(spike);
            }
        }
    }
    let choices: Vec<Vec<u64>> = params
        .iter()
        .map(|(_, pos)| {
            let min_v = u64::from(*pos);
            let mut set = BTreeSet::new();
            set.insert(min_v);
            set.insert(min_v.saturating_add(1));
            for &v in extra_vals {
                if v >= min_v && set.len() < 12 {
                    set.insert(v);
                }
            }
            set.into_iter().collect()
        })
        .collect();
    let mut probes = 0usize;
    enum_choices(params, &choices, 0, &mut env, &mut probes, pred)
}

fn pack_stats(mut count: u64, fan_in: u64) -> (u64, u64) {
    let mut groups = 0u64;
    let mut levels = 0u64;
    while count > 1 {
        groups += count / fan_in + u64::from(count % fan_in > 1);
        count = count.div_ceil(fan_in);
        levels += 1;
    }
    (groups, levels)
}

fn listing_env(
    param_vals: &BTreeMap<String, u64>,
    mode: Mode,
    p: u64,
    n: u64,
    unit: u64,
    levels: Option<u64>,
) -> BTreeMap<String, u64> {
    let mut env = param_vals.clone();
    env.insert("p".into(), p);
    env.insert("n".into(), n);
    match mode {
        Mode::Items | Mode::Fold => {}
        Mode::Pages(_) | Mode::ItemPages(_, _) => {
            env.insert("pages".into(), unit);
        }
        Mode::Segments | Mode::ItemSegments(_) => {
            env.insert("segments".into(), unit);
        }
        Mode::Packed(_) => {
            env.insert("groups".into(), unit);
            env.insert("levels".into(), levels.unwrap_or(0));
        }
    }
    env
}

fn search_smallest_listing(
    params: &[(String, bool)],
    listing: &Listing,
    extra_vals: &BTreeSet<u64>,
    pred: &dyn Fn(&BTreeMap<String, u64>) -> bool,
) -> Option<BTreeMap<String, u64>> {
    let base_params: BTreeMap<String, u64> = params
        .iter()
        .map(|(n, pos)| (n.clone(), u64::from(*pos)))
        .collect();
    let zero_env = listing_env(&base_params, listing.mode, 0, 0, 0, Some(0));
    if pred(&zero_env) {
        return Some(zero_env);
    }

    let mut param_samples = vec![base_params.clone()];
    for (name, positive) in params {
        let min_v = u64::from(*positive);
        for &val in extra_vals {
            if val > min_v {
                let mut e = base_params.clone();
                e.insert(name.clone(), val);
                param_samples.push(e);
            }
        }
    }

    match listing.mode {
        Mode::Items | Mode::Fold => {
            for total in 1..=MAX_SEARCH_SUM {
                for p in 1..=total {
                    let n = total - p;
                    let env = listing_env(&base_params, listing.mode, p, n, n, None);
                    if pred(&env) {
                        return Some(env);
                    }
                }
            }
            for &v in extra_vals {
                for (p, n) in [(1, v), (v.max(1), v), (v, 0)] {
                    let env = listing_env(&base_params, listing.mode, p, n, n, None);
                    if pred(&env) {
                        return Some(env);
                    }
                }
            }
        }
        Mode::Pages(k) | Mode::ItemPages(k, _) => {
            let k = k as u64;
            for n in 0..=MAX_SEARCH_SUM {
                for p in 1..=3u64 {
                    if n == 0 && p > 1 {
                        continue;
                    }
                    let max_r = (p - 1).min(n);
                    for r in 0..=max_r {
                        let pages = r + (n - r).div_ceil(k);
                        let env = listing_env(&base_params, listing.mode, p, n, pages, None);
                        if pred(&env) {
                            return Some(env);
                        }
                    }
                }
            }
            for &v in extra_vals {
                let pages = v.div_ceil(k);
                for (p, n, u) in [(1, v, pages), (v.max(1), v, v), (v, 0, 0)] {
                    let env = listing_env(&base_params, listing.mode, p, n, u, None);
                    if pred(&env) {
                        return Some(env);
                    }
                }
            }
        }
        Mode::Segments | Mode::ItemSegments(_) => {
            for total in 1..=MAX_SEARCH_SUM {
                for p in 1..=total {
                    let n = total - p;
                    let min_segs = u64::from(n > 0);
                    for segs in min_segs..=n {
                        let env = listing_env(&base_params, listing.mode, p, n, segs, None);
                        if pred(&env) {
                            return Some(env);
                        }
                    }
                }
            }
            for &v in extra_vals {
                let one_seg = u64::from(v > 0);
                for (p, n, u) in [(1, v, one_seg), (1, v, v), (v.max(1), v, v), (v, 0, 0)] {
                    let env = listing_env(&base_params, listing.mode, p, n, u, None);
                    if pred(&env) {
                        return Some(env);
                    }
                }
            }
        }
        Mode::Packed(k) => {
            let k = k as u64;
            for n in 0..=32u64 {
                let (g, lv) = pack_stats(n, k);
                let env = listing_env(&base_params, listing.mode, 1, n, g, Some(lv));
                if pred(&env) {
                    return Some(env);
                }
            }
            for p in 2..=3u64 {
                for n in 0..=16u64 {
                    let (g1, lv1) = pack_stats(n, k);
                    let env = listing_env(&base_params, listing.mode, p, n, g1, Some(lv1));
                    if pred(&env) {
                        return Some(env);
                    }
                    if n >= p {
                        let base = n / p;
                        let rem = n % p;
                        let (gb, lb) = pack_stats(base, k);
                        let (gp, lp) = pack_stats(base + 1, k);
                        let groups = rem * gp + (p - rem) * gb;
                        let levels = if rem > 0 { lp } else { lb };
                        let env = listing_env(&base_params, listing.mode, p, n, groups, Some(levels));
                        if pred(&env) {
                            return Some(env);
                        }
                    }
                }
            }
            for level in 1..=63u32 {
                let Some(n) = k.checked_pow(level - 1).and_then(|x| x.checked_add(1)) else {
                    break;
                };
                let (g, lv) = pack_stats(n, k);
                let env = listing_env(&base_params, listing.mode, 1, n, g, Some(lv));
                if pred(&env) {
                    return Some(env);
                }
            }
            for &v in extra_vals {
                let (g, lv) = pack_stats(v, k);
                for (p, n, u, l) in [(1, v, g, lv), (v.max(1), v, 0, 0), (v, 0, 0, 0)] {
                    let env = listing_env(&base_params, listing.mode, p, n, u, Some(l));
                    if pred(&env) {
                        return Some(env);
                    }
                }
            }
        }
    }

    for ps in param_samples.iter().skip(1) {
        let env = listing_env(ps, listing.mode, 0, 0, 0, Some(0));
        if pred(&env) {
            return Some(env);
        }
        let unit = u64::from(!matches!(listing.mode, Mode::Packed(_)));
        let lv = matches!(listing.mode, Mode::Packed(_)).then_some(0);
        let env = listing_env(ps, listing.mode, 1, 1, unit, lv);
        if pred(&env) {
            return Some(env);
        }
    }
    None
}

fn static_depths(
    plan: &Plan,
    counts: &[u64],
    resource: Option<&str>,
) -> u64 {
    let mut index_by_name = BTreeMap::new();
    let mut depths = Vec::with_capacity(plan.effects.len());
    let mut best = 0u64;
    for (k, f) in plan.effects.iter().enumerate() {
        index_by_name.insert(f.name.as_str(), k);
        let d = if counts[k] == 0 {
            0
        } else {
            let has_chain = f.after.iter().any(|(_, sel)| matches!(sel, Selection::Prev));
            let prev: u64 = f
                .after
                .iter()
                .filter(|(_, sel)| !matches!(sel, Selection::Prev))
                .map(|(parent, _)| depths[index_by_name[parent.as_str()]])
                .max()
                .unwrap_or(0);
            let step = match resource {
                None => {
                    if has_chain {
                        counts[k]
                    } else {
                        1
                    }
                }
                Some(r) => {
                    if f.resource == r {
                        if has_chain {
                            counts[k]
                        } else {
                            1
                        }
                    } else {
                        0
                    }
                }
            };
            prev.saturating_add(step)
        };
        depths.push(d);
        best = best.max(d);
    }
    best
}

fn check_static_work(plan: &Plan, claim: &Claim, resource: &str, env: &BTreeMap<String, u64>) -> bool {
    let mut actual = 0u128;
    for f in &plan.effects {
        if f.resource == resource {
            let Ok(c) = f.count.eval(env) else {
                return false; // the plan refuses the binding; not a counterexample
            };
            actual += u128::from(c);
        }
    }
    let Ok(expected) = claim.work[resource].eval(env) else {
        return false;
    };
    actual != u128::from(expected)
}

fn check_static_depth(
    plan: &Plan,
    expr: &Expr,
    resource: Option<&str>,
    env: &BTreeMap<String, u64>,
) -> bool {
    let mut counts = Vec::with_capacity(plan.effects.len());
    for f in &plan.effects {
        let Ok(c) = f.count.eval(env) else {
            return false; // the plan refuses the binding; not a counterexample
        };
        counts.push(c);
    }
    let Ok(bound) = expr.eval(env) else {
        return false;
    };
    static_depths(plan, &counts, resource) > bound
}

fn stage_unit(mode: Mode, i: usize) -> &'static str {
    match mode {
        Mode::Fold => "p",
        Mode::Items => "n",
        Mode::ItemPages(_, split) if i < split => "n",
        Mode::Pages(_) | Mode::ItemPages(_, _) => "pages",
        Mode::ItemSegments(split) if i < split => "n",
        Mode::Segments | Mode::ItemSegments(_) => "segments",
        Mode::Packed(_) => "groups",
    }
}

fn listing_depth(listing: &Listing, env: &BTreeMap<String, u64>, resource: Option<&str>) -> u64 {
    let p = env.get("p").copied().unwrap_or(0);
    // A fold exists even for an empty partition. Item and page stages are
    // nonempty together; a path crosses only one item chain before its join.
    let unit = env.get(stage_unit(listing.mode, 0)).copied().unwrap_or(0);
    let levels = env.get("levels").copied().unwrap_or(0);
    match resource {
        None => {
            if p == 0 {
                1
            } else if matches!(listing.mode, Mode::Packed(_)) {
                2 + (listing.stages.len() as u64) * levels
            } else if unit == 0 {
                2
            } else {
                2 + listing.stages.len() as u64
            }
        }
        Some(r) => {
            let root_step = u64::from(listing.root == r);
            if p == 0 {
                return root_step;
            }
            let part_step = u64::from(listing.partition == r);
            let stage_count = listing.stages.iter().filter(|s| s.as_str() == r).count() as u64;
            if matches!(listing.mode, Mode::Packed(_)) {
                root_step + part_step + stage_count * levels
            } else if unit == 0 {
                root_step + part_step
            } else {
                root_step + part_step + stage_count
            }
        }
    }
}

fn check_listing_work(
    listing: &Listing,
    claim: &Claim,
    resource: &str,
    env: &BTreeMap<String, u64>,
) -> bool {
    let p = env.get("p").copied().unwrap_or(0);
    let mut actual = 0u128;
    if listing.root == resource {
        actual += 1;
    }
    if listing.partition == resource {
        actual += u128::from(p);
    }
    for (i, s) in listing.stages.iter().enumerate() {
        if s == resource {
            actual += u128::from(env[stage_unit(listing.mode, i)]);
        }
    }
    let Ok(expected) = claim.work[resource].eval(env) else {
        return false;
    };
    actual != u128::from(expected)
}

fn check_widths(
    plan: &Plan,
    claim: &Claim,
    param_vars: &BTreeMap<String, i128>,
    extra_vals: &BTreeSet<u64>,
    listing: Option<&Listing>,
) -> Result<()> {
    let search_ce = |pred: &dyn Fn(&BTreeMap<String, u64>) -> bool| match listing {
        Some(l) => search_smallest_listing(&plan.params, l, extra_vals, pred),
        None => search_smallest_static(&plan.params, extra_vals, pred),
    };
    let plan_w = match Affine::from_expr(&plan.width, param_vars) {
        Ok(a) => a,
        Err(err) => {
            let ce = search_ce(&|env| plan.width.eval(env).is_err() || plan.width.eval(env) == Ok(0));
            return Err(with_ce(err, ce));
        }
    };
    if !plan_w.is_strictly_positive(param_vars) {
        let ce = search_ce(&|env| plan.width.eval(env).is_ok_and(|w| w == 0));
        return Err(with_ce("policy width must be positive".into(), ce));
    }
    let claim_w = match Affine::from_expr(&claim.width, param_vars) {
        Ok(a) => a,
        Err(err) => {
            let ce = search_ce(&|env| claim.width.eval(env).is_err() || claim.width.eval(env) == Ok(0));
            return Err(with_ce(err, ce));
        }
    };
    if !claim_w.is_strictly_positive(param_vars) {
        let ce = search_ce(&|env| claim.width.eval(env).is_ok_and(|w| w == 0));
        return Err(with_ce("claim width must be positive".into(), ce));
    }
    if plan_w != claim_w {
        let ce = search_ce(&|env| match (plan.width.eval(env), claim.width.eval(env)) {
            (Ok(pw), Ok(cw)) => pw != cw,
            _ => true,
        });
        return Err(with_ce(
            format!(
                "policy width `{}` differs from claim width `{}`",
                plan_w.fmt_human(),
                claim_w.fmt_human()
            ),
            ce,
        ));
    }
    Ok(())
}

fn check_static_zero_subsets(
    plan: &Plan,
    count_affines: &[Affine],
    param_vars: &BTreeMap<String, i128>,
    bound: &DepthBound,
    resource: Option<&str>,
) -> Result<bool> {
    let zeroable_vars: Vec<&str> = param_vars
        .iter()
        .filter(|(_, &min_v)| min_v == 0)
        .map(|(name, _)| name.as_str())
        .collect();
    if zeroable_vars.len() > MAX_ZEROABLE_PARAMS {
        return Err(format!(
            "too many zeroable parameters ({}) for all-n depth induction; try --prove",
            zeroable_vars.len()
        ));
    }
    let total_subsets = 1usize << zeroable_vars.len();
    let mut index_by_name = BTreeMap::new();
    for (k, f) in plan.effects.iter().enumerate() {
        index_by_name.insert(f.name.as_str(), k);
    }
    let mut order: Vec<usize> = (0..total_subsets).collect();
    order.sort_by_key(|mask| mask.count_ones());
    for mask in order {
        let mut zeros = BTreeSet::new();
        let mut vars_z = param_vars.clone();
        for (bit, &name) in zeroable_vars.iter().enumerate() {
            if (mask & (1usize << bit)) != 0 {
                zeros.insert(name);
                vars_z.insert(name.to_owned(), 0);
            } else {
                vars_z.insert(name.to_owned(), 1);
            }
        }
        let mut depths: Vec<Vec<Affine>> = Vec::with_capacity(plan.effects.len());
        let label = match resource {
            Some(r) => format!("depth[{r}]"),
            None => "depth".into(),
        };
        let bound_z = bound.resolve(&zeros, &vars_z).map_err(|e| format!("{label}: {e}"))?;
        for (k, f) in plan.effects.iter().enumerate() {
            let count_z = count_affines[k].restrict_zero(&zeros);
            let is_zero = count_z.is_zero();
            let paths = if is_zero {
                vec![Affine::zero()]
            } else {
                let has_chain = f.after.iter().any(|(_, sel)| matches!(sel, Selection::Prev));
                let mut prev_paths: Vec<Affine> = Vec::new();
                for (parent, sel) in &f.after {
                    if matches!(sel, Selection::Prev) {
                        continue;
                    }
                    for p in &depths[index_by_name[parent.as_str()]] {
                        if !prev_paths.contains(p) {
                            prev_paths.push(p.clone());
                        }
                    }
                }
                if prev_paths.is_empty() {
                    prev_paths.push(Affine::zero());
                }
                let counts_for_resource = resource.is_none_or(|r| f.resource == r);
                let step = if !counts_for_resource {
                    Affine::zero()
                } else if has_chain {
                    count_z
                } else {
                    Affine::constant(1)
                };
                let mut next_paths = Vec::with_capacity(prev_paths.len());
                for mut p in prev_paths {
                    p.add_assign(&step, 1)?;
                    if !next_paths.contains(&p) {
                        next_paths.push(p);
                    }
                }
                next_paths
            };
            for path in &paths {
                let mut diff = bound_z.clone();
                diff.add_assign(path, -1)?;
                if !diff.is_non_negative(&vars_z) {
                    return Ok(false);
                }
            }
            depths.push(paths);
        }
    }
    Ok(true)
}

// Width positivity is proved by check_widths. After the root, each held
// partition has an active listing, an enabled install, or a finite local DAG.
// A minimal unfinished node is active or ready: segment joins only depend
// on earlier stages in this partition, never on another lane.
fn prove_hold(l: &Listing, h: super::runtime::Hold) -> Result<()> {
    if !l.mode.supports_hold() || l.stages.is_empty() {
        return Err("hold requires item or segment chains".into());
    }
    if h.limit == 0 || h.limit > h.capacity {
        return Err("hold requires 0 < lane limit <= capacity".into());
    }
    // Only admission increments held. The maximum product of two u64s
    // fits exactly, even when the proposed bound is invalid.
    let demand = u128::from(h.limit) * u128::from(h.blocked);
    if demand > u128::from(h.pool) {
        return Err(format!("hold: lane limit * blocked = {demand} exceeds pool {}", h.pool));
    }
    // Exhaust the selector's quotient, not a bounded listing: it observes
    // only saturation and queue nonemptiness. With no active request or
    // enabled install, unfinished work implies a child or an unheld queue
    // with zero lanes occupied. Each event spends one of finitely many
    // starts, completions or releases, so completion fairness suffices.
    for held in [0, h.limit] {
        for waiting in [None, Some(1)] {
            if h.choose(held, Some(2), waiting) != Some(2) {
                return Err("held item can be blocked or bypassed".into());
            }
            let admission = if held == 0 { waiting } else { None };
            if h.choose(held, None, waiting) != admission {
                return Err("unsafe or stalled partition admission".into());
            }
        }
    }
    Ok(())
}

fn prove_listing(plan: &Plan, claim: &Claim, l: &Listing, param_vars: &BTreeMap<String, i128>, extra_vals: &BTreeSet<u64>) -> Result<()> {
    if plan.params.iter().any(|(_, w)| !*w) {
        return Err("listing cardinalities must come from replies".into());
    }
    if let Some(h) = l.hold {
        prove_hold(l, h)?;
    }
    let mut resources: BTreeSet<&str> = BTreeSet::new();
    let mut expected_work: BTreeMap<&str, Affine> = BTreeMap::new();
    for (r, term) in [
        (l.root.as_str(), Affine::constant(1)),
        (l.partition.as_str(), Affine::var("p")),
    ]
    .into_iter()
    .chain(l.stages.iter().enumerate().map(|(i, s)| {
        (s.as_str(), Affine::var(stage_unit(l.mode, i)))
    }))
    {
        resources.insert(r);
        let entry = expected_work.entry(r).or_insert_with(Affine::zero);
        entry.add_assign(&term, 1)?;
    }
    if !resources
        .iter()
        .copied()
        .eq(claim.work.keys().map(String::as_str))
    {
        return Err(format!("exact work required for precisely {resources:?}"));
    }
    for r in claim.resource_depth.keys() {
        if !resources.contains(r.as_str()) {
            return Err(format!("unknown depth resource `{r}`"));
        }
    }

    let mut work_vars = param_vars.clone();
    work_vars.insert("p".into(), 0);
    work_vars.insert("n".into(), 0);
    for i in 0..l.stages.len() {
        work_vars.insert(stage_unit(l.mode, i).into(), 0);
    }
    if matches!(l.mode, Mode::Packed(_)) {
        work_vars.insert("levels".into(), 0);
    }
    for (&r, expected) in &expected_work {
        let actual_expr = &claim.work[r];
        let ce = || search_smallest_listing(&plan.params, l, extra_vals, &|env| check_listing_work(l, claim, r, env));
        match Affine::from_expr(actual_expr, &work_vars) {
            Ok(actual) if actual == *expected => {}
            Ok(_) => {
                return Err(with_ce(
                    format!("expected work[{r}] == {}", expected.fmt_human()),
                    ce(),
                ));
            }
            Err(err) => return Err(with_ce(err, ce())),
        }
    }

    let mut depth_vars = param_vars.clone();
    depth_vars.insert("levels".into(), 0);
    let check_bound = |e: &Expr, base: u64, slope: u64, resource: Option<&str>| -> Result<()> {
        let ce = || {
            search_smallest_listing(&plan.params, l, extra_vals, &|env| {
                let Ok(bound) = e.eval(env) else {
                    return false;
                };
                listing_depth(l, env, resource) > bound
            })
        };
        let bound = match Affine::from_expr(e, &depth_vars) {
            Ok(a) => a,
            Err(err) => return Err(with_ce(err, ce())),
        };
        let mut required = Affine::constant(i128::from(base));
        if slope > 0 {
            required.add_assign(&Affine::var("levels").scale(i128::from(slope))?, 1)?;
        }
        let mut diff = bound.clone();
        diff.add_assign(&required, -1)?;
        let levels_coeff = bound.coeffs.get("levels").copied().unwrap_or(0);
        let mut base_min = bound.constant;
        let mut overflow = false;
        for (name, &coeff) in &bound.coeffs {
            if name == "levels" {
                continue;
            }
            let min_v = param_vars.get(name).copied().unwrap_or(0);
            match coeff.checked_mul(min_v).and_then(|x| base_min.checked_add(x)) {
                Some(sum) => base_min = sum,
                None => overflow = true,
            }
        }
        let fits_u64 = !overflow
            && u64::try_from(base_min).ok().zip(u64::try_from(levels_coeff).ok()).is_some_and(
                |(b, s)| s.checked_mul(64).and_then(|x| b.checked_add(x)).is_some(),
            );
        let label = match resource {
            Some(r) => format!("depth[{r}]"),
            None => "depth".into(),
        };
        if !diff.is_non_negative(&depth_vars) || !fits_u64 {
            return Err(with_ce(
                format!("{label}: need depth bound {base} + {slope} * levels without overflow"),
                ce(),
            ));
        }
        Ok(())
    };

    let packed = matches!(l.mode, Mode::Packed(_));
    let (total_base, total_slope) = if packed {
        (2, l.stages.len() as u64)
    } else {
        (2 + l.stages.len() as u64, 0)
    };
    check_bound(&claim.depth, total_base, total_slope, None)?;
    for (r, e) in &claim.resource_depth {
        let base = u64::from(l.root == *r) + u64::from(l.partition == *r);
        let stage_count = l.stages.iter().filter(|s| s.as_str() == r).count() as u64;
        let (r_base, r_slope) = if packed {
            (base, stage_count)
        } else {
            (base + stage_count, 0)
        };
        check_bound(e, r_base, r_slope, Some(r.as_str()))?;
    }
    Ok(())
}

fn prove_static(plan: &Plan, claim: &Claim, param_vars: &BTreeMap<String, i128>, extra_vals: &BTreeSet<u64>) -> Result<()> {
    let resources: BTreeSet<&str> = plan.effects.iter().map(|f| f.resource.as_str()).collect();
    if !resources
        .iter()
        .copied()
        .eq(claim.work.keys().map(String::as_str))
    {
        return Err(format!("exact work required for precisely {resources:?}"));
    }
    for r in claim.resource_depth.keys() {
        if !resources.contains(r.as_str()) {
            return Err(format!("unknown depth resource `{r}`"));
        }
    }

    let mut index_by_name = BTreeMap::new();
    let mut count_affines = Vec::with_capacity(plan.effects.len());
    for (k, f) in plan.effects.iter().enumerate() {
        index_by_name.insert(f.name.as_str(), k);
        let affine = Affine::from_expr(&f.count, param_vars).map_err(|err| {
            let ce = search_smallest_static(&plan.params, extra_vals, &|env| {
                f.count.eval(env).is_err()
            });
            with_ce(err, ce)
        })?;
        count_affines.push(affine);
    }

    for (child, parent) in &claim.paired {
        let Some(&child_idx) = index_by_name.get(child.as_str()) else {
            return Err(format!("unknown family `{child}`"));
        };
        if child == parent || !index_by_name.contains_key(parent.as_str()) {
            return Err(format!("invalid parent `{parent}` for `{child}`"));
        }
        let family = &plan.effects[child_idx];
        if !matches!(&family.after[..], [(name, Selection::Same)] if name == parent) {
            let ce = search_smallest_static(&plan.params, extra_vals, &|env| {
                family.count.eval(env).is_ok_and(|c| c >= 2)
            })
            .or_else(|| {
                search_smallest_static(&plan.params, extra_vals, &|env| {
                    family.count.eval(env).is_ok()
                })
            });
            return Err(with_ce(
                format!("paired: expected {child} after {parent}[i]"),
                ce,
            ));
        }
    }

    for (k, f) in plan.effects.iter().enumerate() {
        for (parent, sel) in &f.after {
            let j = index_by_name[parent.as_str()];
            match sel {
                Selection::Same => {
                    if count_affines[k] != count_affines[j] {
                        let ce = search_smallest_static(&plan.params, extra_vals, &|env| {
                            match (f.count.eval(env), plan.effects[j].count.eval(env)) {
                                (Ok(ck), Ok(cj)) => ck != cj,
                                _ => true,
                            }
                        });
                        return Err(with_ce(
                            format!("edge[{} after {parent}[i]]: cardinality mismatch", f.name),
                            ce,
                        ));
                    }
                }
                Selection::One(idx) => {
                    let min_j = count_affines[j].min_value(param_vars);
                    if min_j.is_none_or(|m| m <= i128::from(*idx)) {
                        let ce = search_smallest_static(&plan.params, extra_vals, &|env| {
                            match plan.effects[j].count.eval(env) {
                                Ok(cj) => *idx >= cj,
                                Err(_) => true,
                            }
                        });
                        return Err(with_ce(
                            format!("edge[{} after {parent}[{idx}]]: index out of range", f.name),
                            ce,
                        ));
                    }
                }
                Selection::All | Selection::Prev => {}
            }
        }
        for a in 0..f.after.len() {
            for b in a + 1..f.after.len() {
                let (pa, sa) = &f.after[a];
                let (pb, sb) = &f.after[b];
                if pa != pb {
                    continue;
                }
                let j = index_by_name[pa.as_str()];
                let (violates, pred_kind) = match (sa, sb) {
                    (Selection::Same, Selection::Same) => (!count_affines[k].is_zero(), 0),
                    (Selection::One(x), Selection::One(y)) if x == y => {
                        (!count_affines[k].is_zero(), 0)
                    }
                    (Selection::All, _) | (_, Selection::All) => (
                        !count_affines[k].is_zero() && !count_affines[j].is_zero(),
                        1,
                    ),
                    (Selection::Same, Selection::One(idx))
                    | (Selection::One(idx), Selection::Same) => (
                        !count_affines[k].coeffs.is_empty()
                            || count_affines[k].constant > i128::from(*idx),
                        2 + *idx,
                    ),
                    (Selection::Prev, Selection::Prev) => (
                        !count_affines[k].coeffs.is_empty() || count_affines[k].constant > 1,
                        3,
                    ),
                    (Selection::One(_), Selection::One(_))
                    | (Selection::Prev, _)
                    | (_, Selection::Prev) => continue,
                };
                if violates {
                    let ce = search_smallest_static(&plan.params, extra_vals, &|env| {
                        let Ok(ck) = f.count.eval(env) else {
                            return false;
                        };
                        let Ok(cj) = plan.effects[j].count.eval(env) else {
                            return false;
                        };
                        match pred_kind {
                            0 => ck > 0,
                            1 => ck > 0 && cj > 0,
                            threshold => ck > 0 && ck > threshold - 2,
                        }
                    });
                    return Err(with_ce(
                        format!("edge[{} after {pa}]: duplicate dependency", f.name),
                        ce,
                    ));
                }
            }
        }
    }

    let mut expected_work: BTreeMap<&str, Affine> = BTreeMap::new();
    for (k, f) in plan.effects.iter().enumerate() {
        let entry = expected_work
            .entry(f.resource.as_str())
            .or_insert_with(Affine::zero);
        entry.add_assign(&count_affines[k], 1)?;
    }
    for &r in &resources {
        let expected = &expected_work[r];
        let ce = || search_smallest_static(&plan.params, extra_vals, &|env| check_static_work(plan, claim, r, env));
        match Affine::from_expr(&claim.work[r], param_vars) {
            Ok(actual) if actual == *expected => {}
            Ok(_) => {
                return Err(with_ce(
                    format!("expected work[{r}] == {}", expected.fmt_human()),
                    ce(),
                ));
            }
            Err(err) => return Err(with_ce(err, ce())),
        }
    }

    let depth_ce = || search_smallest_static(&plan.params, extra_vals, &|env| check_static_depth(plan, &claim.depth, None, env));
    let depth_bound = DepthBound::build(&claim.depth, param_vars).map_err(|err| with_ce(format!("depth: {err}"), depth_ce()))?;
    if !check_static_zero_subsets(plan, &count_affines, param_vars, &depth_bound, None)? {
        let ce = depth_ce();
        if ce.is_none() {
            return Err("depth: the `ceil_div` bound's floor form does not decide it and no sampled binding exceeds it; try `--prove`".into());
        }
        return Err(with_ce("depth bound exceeded".into(), ce));
    }

    for (r, expr) in &claim.resource_depth {
        let r_ce = || {
            search_smallest_static(&plan.params, extra_vals, &|env| {
                check_static_depth(plan, expr, Some(r.as_str()), env)
            })
        };
        let r_bound = DepthBound::build(expr, param_vars).map_err(|err| with_ce(format!("depth[{r}]: {err}"), r_ce()))?;
        if !check_static_zero_subsets(plan, &count_affines, param_vars, &r_bound, Some(r.as_str()))? {
            let ce = r_ce();
            if ce.is_none() {
                return Err(format!("depth[{r}]: the `ceil_div` bound's floor form does not decide it and no sampled binding exceeds it; try `--prove`"));
            }
            return Err(with_ce(format!("depth[{r}] bound exceeded"), ce));
        }
    }
    Ok(())
}

/// A plan or claim that subtracts from a parameter refuses the bindings that would
/// underflow the checked u64s (`tail[n - 1]` refuses `n = 0`), so the induction's
/// domain lifts to exactly the representable cardinalities: `name - constant` in any
/// evaluated form raises that parameter's minimum.
fn min_shifts(e: &Expr, mins: &mut BTreeMap<String, i128>) {
    let Expr::Binary(op, a, b) = e else { return };
    match op.as_str() {
        "-" => {
            if let (Expr::Name(name), Expr::Num(c)) = (a.as_ref(), b.as_ref()) {
                let entry = mins.entry(name.clone()).or_insert(0);
                *entry = (*entry).max(i128::from(*c));
            }
            min_shifts(a, mins);
            min_shifts(b, mins);
        }
        _ => {
            min_shifts(a, mins);
            min_shifts(b, mins);
        }
    }
}

pub(super) fn prove(plan: &Plan, claim: &Claim) -> Result<()> {
    let mut param_vars: BTreeMap<String, i128> = plan
        .params
        .iter()
        .map(|(k, positive)| (k.clone(), i128::from(*positive)))
        .collect();
    for f in &plan.effects {
        min_shifts(&f.count, &mut param_vars);
    }
    min_shifts(&plan.width, &mut param_vars);
    min_shifts(&claim.depth, &mut param_vars);
    min_shifts(&claim.width, &mut param_vars);
    for e in claim.work.values() {
        min_shifts(e, &mut param_vars);
    }
    for e in claim.resource_depth.values() {
        min_shifts(e, &mut param_vars);
    }
    let extra_vals = collect_constants(plan, claim);
    check_widths(plan, claim, &param_vars, &extra_vals, plan.listing.as_ref())?;
    match &plan.listing {
        Some(l) => prove_listing(plan, claim, l, &param_vars, &extra_vals),
        None => prove_static(plan, claim, &param_vars, &extra_vals),
    }
}
