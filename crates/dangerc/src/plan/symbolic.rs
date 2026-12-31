//! Structural induction on family order. Restrict arithmetic to total forms:
//! one cardinality per resource; constant depths or prefix + levels.
use super::arithmetic::Expr;
use super::parse::{Claim, Plan, Selection};
use super::runtime::{Mode, Result};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn prove(plan: &Plan, claim: &Claim) -> Result<()> {
    let widths: Vec<_> = plan
        .params
        .iter()
        .filter(|(_, w)| *w)
        .map(|(k, _)| k.as_str())
        .collect();
    let counts: Vec<_> = plan
        .params
        .iter()
        .filter(|(_, w)| !*w)
        .map(|(k, _)| k.as_str())
        .collect();
    if widths != ["w"]
        || !matches!(&plan.width,Expr::Name(s) if s=="w")
        || !matches!(&claim.width,Expr::Name(s) if s=="w")
    {
        return Err("expected Width w as both widths".into());
    }
    let mut resources = BTreeSet::new();
    let mut work = |r: &str, unit: &str| -> Result<()> {
        if !resources.insert(r.to_owned()) {
            return Err("all-n needs distinct resources".into());
        }
        match claim.work.get(r) {
            Some(Expr::Name(s)) if s == unit => Ok(()),
            Some(Expr::Num(1)) if unit == "1" => Ok(()),
            _ => Err(format!("expected work[{r}] == {unit}")),
        }
    };
    let mut paths = BTreeMap::new();
    let mut depth = 0;
    let mut repeated = BTreeSet::new();
    if let Some(l) = &plan.listing {
        if !counts.is_empty() {
            return Err("listing cardinalities must come from replies".into());
        }
        work(&l.root, "1")?;
        work(&l.partition, "p")?;
        depth = 2;
        for r in &l.stages {
            let unit = match l.mode {
                Mode::Items => "n",
                Mode::Pages(_) => "pages",
                Mode::Packed(_) => "groups",
            };
            work(r, unit)?;
            if matches!(l.mode, Mode::Packed(_)) {
                repeated.insert(r);
            } else {
                depth += 1;
            }
        }
    } else {
        if counts != ["n"] {
            return Err("expected u64 n".into());
        }
        for f in &plan.effects {
            if !matches!(&f.count,Expr::Name(s) if s=="n") {
                return Err("only [n] supported".into());
            }
            work(&f.resource, "n")?;
            let mut parents = BTreeSet::new();
            let mut d = 1;
            for (parent, sel) in &f.after {
                if !parents.insert(parent) || !matches!(sel, Selection::Same | Selection::All) {
                    return Err("unsupported selector or repeated parent".into());
                }
                d = d.max(paths[parent] + 1);
            }
            paths.insert(&f.name, d);
            depth = depth.max(d);
        }
    }
    // A packed path traverses at most one group per level; level count
    // decreases by ceil(k/fan_in) until k=1 (at most 64 for u64 k).
    let bound = |e: &Expr, base: u64, k: u64| -> Result<()> {
        let (constant, slope) = match e {
            Expr::Num(x) => (*x, 0),
            Expr::Name(s) if s == "levels" => (0, 1),
            Expr::Binary(op, a, b) if op == "+" => {
                let Expr::Num(c) = **a else {
                    return Err("expected constant prefix".into());
                };
                match &**b {
                    Expr::Name(s) if s == "levels" => (c, 1),
                    Expr::Binary(m, x, y)
                        if m == "*" && matches!(&**y,Expr::Name(s) if s=="levels") =>
                    {
                        let Expr::Num(n) = **x else {
                            return Err("expected constant coefficient".into());
                        };
                        (c, n)
                    }
                    _ => return Err("unsupported depth".into()),
                }
            }
            _ => return Err("unsupported depth".into()),
        };
        if constant < base
            || slope < k
            || slope
                .checked_mul(64)
                .and_then(|x| constant.checked_add(x))
                .is_none()
        {
            return Err(format!(
                "need depth bound {base} + {k} * levels without overflow"
            ));
        }
        Ok(())
    };
    bound(&claim.depth, depth, repeated.len() as u64)?;
    for (r, e) in &claim.resource_depth {
        let packed = repeated.contains(r);
        bound(e, u64::from(!packed), u64::from(packed))?;
    }
    Ok(())
}
