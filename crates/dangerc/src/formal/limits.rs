use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::cargo::json::Json;
use crate::cli::quoted;
use crate::formal::control::saved::Book;
use crate::formal::{Arithmetic, Certificate, ParamScope};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofLimit {
    pub claim: String,
    pub fixed: BTreeMap<String, String>,
    pub arithmetic: String,
    pub outlives_panics: bool,
    pub given: Vec<String>,
    pub assumptions: Vec<String>,
    pub bounds: Vec<String>,
}

impl ProofLimit {
    pub fn from_certificate(c: &Certificate) -> Self {
        let fixed = c
            .params
            .iter()
            .filter_map(|(name, scope)| match scope {
                ParamScope::Only(value) => Some((name.clone(), value.clone())),
                ParamScope::Every => None,
            })
            .collect();
        let arithmetic = match c.arithmetic {
            Arithmetic::Wraps => "wrapping",
            Arithmetic::UntilOverflow => "until_overflow",
            Arithmetic::Unbounded => "unbounded",
        }
        .to_owned();
        Self {
            claim: c.invariant.clone(),
            fixed,
            arithmetic,
            outlives_panics: c.outlives_panics,
            given: c.given.clone(),
            assumptions: c.assumptions.clone(),
            bounds: c.bounds.clone(),
        }
    }

    pub fn to_json(&self) -> String {
        let list = |items: &[String]| {
            format!("[{}]", items.iter().map(|s| quoted(s)).collect::<Vec<_>>().join(","))
        };
        let fixed = self
            .fixed
            .iter()
            .map(|(k, v)| format!("{}:{}", quoted(k), quoted(v)))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "{{\"claim\":{},\"fixed\":{{{fixed}}},\"arithmetic\":{},\"outlives_panics\":{},\"given\":{},\"assumptions\":{},\"bounds\":{}}}",
            quoted(&self.claim),
            quoted(&self.arithmetic),
            self.outlives_panics,
            list(&self.given),
            list(&self.assumptions),
            list(&self.bounds),
        )
    }

    pub fn from_json(v: &Json) -> Result<Self, String> {
        let claim = v
            .get("claim")
            .str()
            .ok_or_else(|| "proof limit field `claim` must be a string".to_owned())?
            .to_owned();
        let mut fixed = BTreeMap::new();
        match v.get("fixed") {
            Json::Object(members) => {
                for (k, val) in members {
                    let s = val
                        .str()
                        .ok_or_else(|| format!("proof limit `fixed.{k}` must be a string"))?;
                    fixed.insert(k.clone(), s.to_owned());
                }
            }
            Json::Null => {}
            _ => return Err("proof limit field `fixed` must be an object".to_owned()),
        }
        let arithmetic = v
            .get("arithmetic")
            .str()
            .ok_or_else(|| "proof limit field `arithmetic` must be a string".to_owned())?
            .to_owned();
        let outlives_panics = match v.get("outlives_panics") {
            Json::Bool(b) => *b,
            _ => return Err("proof limit field `outlives_panics` must be a boolean".to_owned()),
        };
        Ok(Self {
            claim,
            fixed,
            arithmetic,
            outlives_panics,
            given: v.get("given").strings(),
            assumptions: v.get("assumptions").strings(),
            bounds: v.get("bounds").strings(),
        })
    }
}

#[derive(Debug, Clone)]
pub struct ProofProfile {
    pub source: String,
    pub limits: Vec<ProofLimit>,
}

impl ProofProfile {
    pub fn load(path: &Path) -> Result<Self, String> {
        let text = std::fs::read_to_string(path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let source = path.display().to_string();
        if text.trim_start().starts_with('{') {
            let root = Json::parse(&text)
                .map_err(|e| format!("invalid JSON in {}: {e}", path.display()))?;
            let is_prove = root.get("command").str() == Some("prove");
            let is_receipt = root.get("schema").str() == Some(crate::cli::receipt::SCHEMA);
            let has_limits = !root.get("limits").is_null();
            if !is_prove && !is_receipt && !has_limits {
                return Err(format!(
                    "{} is not a `danger prove` JSON report or proof receipt",
                    path.display()
                ));
            }
            let limits = root
                .get("limits")
                .array()
                .iter()
                .map(ProofLimit::from_json)
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(Self { source, limits });
        }
        let book = Book::parse(&text);
        if !book.problems.is_empty() {
            let (line, why) = &book.problems[0];
            return Err(format!("{}:{line}: {why}", path.display()));
        }
        if book.blocks.is_empty() {
            return Err(format!(
                "{} holds no proof blocks, JSON report, or receipt",
                path.display()
            ));
        }
        let limits = book
            .blocks
            .into_iter()
            .map(|b| {
                let fixed = b.held.into_iter().map(|p| (p, "held".to_owned())).collect();
                let arithmetic = if b.given.iter().any(|g| g == "overflow") {
                    "until_overflow"
                } else {
                    "wrapping"
                }
                .to_owned();
                let outlives_panics = !b.given.iter().any(|g| g == "panic");
                let bounds = if b.bounded {
                    vec!["model parameter constraints".to_owned()]
                } else {
                    Vec::new()
                };
                ProofLimit {
                    claim: b.claim,
                    fixed,
                    arithmetic,
                    outlives_panics,
                    given: b.given,
                    assumptions: Vec::new(),
                    bounds,
                }
            })
            .collect();
        Ok(Self { source, limits })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mismatch {
    pub kind: &'static str,
    pub item: String,
    pub left: String,
    pub right: String,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompareReport {
    pub left: String,
    pub right: String,
    pub compatible: bool,
    pub mismatches: Vec<Mismatch>,
}

fn fmt_set(values: &BTreeSet<String>) -> String {
    values.iter().cloned().collect::<Vec<_>>().join(", ")
}

fn param_scopes(limits: &[ProofLimit]) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for limit in limits {
        for (name, value) in &limit.fixed {
            out.entry(name.clone()).or_default().insert(value.clone());
        }
    }
    out
}

fn arithmetic_modes(limits: &[ProofLimit]) -> BTreeSet<String> {
    if limits.is_empty() {
        return BTreeSet::from(["wrapping".to_owned()]);
    }
    limits.iter().map(|l| l.arithmetic.clone()).collect()
}

fn compare_sets(
    mismatches: &mut Vec<Mismatch>,
    kind: &'static str,
    left: &BTreeSet<String>,
    right: &BTreeSet<String>,
) {
    for item in left.union(right) {
        let in_l = left.contains(item);
        let in_r = right.contains(item);
        if in_l != in_r {
            let (l_txt, r_txt) = if in_l { ("present", "absent") } else { ("absent", "present") };
            mismatches.push(Mismatch {
                kind,
                item: item.clone(),
                left: l_txt.to_owned(),
                right: r_txt.to_owned(),
                detail: format!("{kind} `{item}` is {l_txt} on left and {r_txt} on right"),
            });
        }
    }
}

pub fn compare(left: &ProofProfile, right: &ProofProfile) -> CompareReport {
    let mut mismatches = Vec::new();

    let l_params = param_scopes(&left.limits);
    let r_params = param_scopes(&right.limits);
    let all_params: BTreeSet<String> = l_params.keys().chain(r_params.keys()).cloned().collect();
    for name in all_params {
        let l_val = l_params.get(&name).map_or_else(|| "every".to_owned(), fmt_set);
        let r_val = r_params.get(&name).map_or_else(|| "every".to_owned(), fmt_set);
        if l_val != r_val {
            mismatches.push(Mismatch {
                kind: "size",
                item: name.clone(),
                detail: format!("parameter `{name}` covers `{l_val}` on left vs `{r_val}` on right"),
                left: l_val,
                right: r_val,
            });
        }
    }

    let l_arith = arithmetic_modes(&left.limits);
    let r_arith = arithmetic_modes(&right.limits);
    if l_arith != r_arith {
        let l_txt = fmt_set(&l_arith);
        let r_txt = fmt_set(&r_arith);
        mismatches.push(Mismatch {
            kind: "arithmetic",
            item: "mode".to_owned(),
            detail: format!("arithmetic covers `{l_txt}` on left vs `{r_txt}` on right"),
            left: l_txt,
            right: r_txt,
        });
    }

    let l_panic = left.limits.iter().all(|l| l.outlives_panics);
    let r_panic = right.limits.iter().all(|l| l.outlives_panics);
    if l_panic != r_panic {
        let label = |ok: bool| if ok { "outlives panics" } else { "until panic" };
        let (l_txt, r_txt) = (label(l_panic), label(r_panic));
        mismatches.push(Mismatch {
            kind: "panic",
            item: "outlives_panics".to_owned(),
            left: l_txt.to_owned(),
            right: r_txt.to_owned(),
            detail: format!("panic coverage is `{l_txt}` on left vs `{r_txt}` on right"),
        });
    }

    let collect = |limits: &[ProofLimit], f: fn(&ProofLimit) -> &[String]| -> BTreeSet<String> {
        limits.iter().flat_map(|l| f(l).iter().cloned()).collect()
    };
    compare_sets(&mut mismatches, "given", &collect(&left.limits, |l| &l.given), &collect(&right.limits, |l| &l.given));
    compare_sets(
        &mut mismatches,
        "assumption",
        &collect(&left.limits, |l| &l.assumptions),
        &collect(&right.limits, |l| &l.assumptions),
    );
    compare_sets(&mut mismatches, "bound", &collect(&left.limits, |l| &l.bounds), &collect(&right.limits, |l| &l.bounds));

    CompareReport {
        left: left.source.clone(),
        right: right.source.clone(),
        compatible: mismatches.is_empty(),
        mismatches,
    }
}

pub fn render_text(report: &CompareReport) -> String {
    if report.compatible {
        return format!("COMPATIBLE: {} and {} cover the same sizes, arithmetic, and assumptions\n", report.left, report.right);
    }
    let mut out = format!("MISMATCH: {} and {} differ in {} proof limit(s)\n", report.left, report.right, report.mismatches.len());
    for m in &report.mismatches {
        out.push_str(&format!("  [{}] {}\n", m.kind, m.detail));
    }
    out
}

pub fn render_json(report: &CompareReport) -> String {
    let outcome = if report.compatible { "compatible" } else { "mismatch" };
    let exit_code = if report.compatible { 0 } else { 1 };
    let items: Vec<String> = report
        .mismatches
        .iter()
        .map(|m| {
            format!(
                "{{\"kind\":{},\"item\":{},\"left\":{},\"right\":{},\"detail\":{}}}",
                quoted(m.kind),
                quoted(&m.item),
                quoted(&m.left),
                quoted(&m.right),
                quoted(&m.detail),
            )
        })
        .collect();
    format!(
        "{{\"version\":1,\"command\":\"prove\",\"mode\":\"compare\",\"outcome\":{},\"exit_code\":{exit_code},\"left\":{},\"right\":{},\"compatible\":{},\"mismatches\":[{}]}}",
        quoted(outcome),
        quoted(&report.left),
        quoted(&report.right),
        report.compatible,
        items.join(","),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_file(tag: &str, name: &str, body: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("danger-limits-{tag}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(name);
        std::fs::write(&path, body).unwrap();
        path
    }

    #[test]
    fn compares_matching_and_all_six_mismatch_kinds() {
        let base = ProofProfile {
            source: "a.json".into(),
            limits: vec![ProofLimit {
                claim: "safe".into(),
                fixed: BTreeMap::from([("N".into(), "4".into())]),
                arithmetic: "wrapping".into(),
                outlives_panics: true,
                given: vec!["l1".into()],
                assumptions: vec!["a1".into()],
                bounds: vec!["N <= 8".into()],
            }],
        };
        assert!(compare(&base, &base).compatible);

        let other = ProofProfile {
            source: "b.json".into(),
            limits: vec![ProofLimit {
                claim: "safe".into(),
                fixed: BTreeMap::from([("N".into(), "8".into())]),
                arithmetic: "until_overflow".into(),
                outlives_panics: false,
                given: vec!["l2".into()],
                assumptions: vec![],
                bounds: vec![],
            }],
        };
        let rep = compare(&base, &other);
        assert!(!rep.compatible);
        let kinds: BTreeSet<&str> = rep.mismatches.iter().map(|m| m.kind).collect();
        for expected in ["size", "arithmetic", "panic", "given", "assumption", "bound"] {
            assert!(kinds.contains(expected), "missing {expected} in {kinds:?}");
        }
        let text = render_text(&rep);
        assert!(text.starts_with("MISMATCH:"), "{text}");
        let json = render_json(&rep);
        assert!(json.contains("\"compatible\":false") && json.contains("\"exit_code\":1"), "{json}");
    }

    #[test]
    fn loads_prove_json_receipt_json_and_proof_files() {
        let prove_json = temp_file(
            "load",
            "prove.json",
            r#"{"version":1,"command":"prove","outcome":"settled","limits":[{"claim":"ok","fixed":{"N":"3"},"arithmetic":"until_overflow","outlives_panics":false,"given":["overflow"],"assumptions":[],"bounds":[]}]}"#,
        );
        let receipt_json = temp_file(
            "load",
            "receipt.json",
            &format!(
                r#"{{"schema":"{}","command":"prove","limits":[{{"claim":"ok","fixed":{{"N":"3"}},"arithmetic":"until_overflow","outlives_panics":false,"given":["overflow"],"assumptions":[],"bounds":[]}}]}}"#,
                crate::cli::receipt::SCHEMA
            ),
        );
        let proof_file = temp_file(
            "load",
            "model.proof",
            "proof ok {\n    hold N;\n    given overflow;\n    given panic;\n}\n",
        );
        let p_prove = ProofProfile::load(&prove_json).unwrap();
        let p_receipt = ProofProfile::load(&receipt_json).unwrap();
        let p_proof = ProofProfile::load(&proof_file).unwrap();
        assert!(compare(&p_prove, &p_receipt).compatible);
        let rep = compare(&p_prove, &p_proof);
        assert!(!rep.compatible);
        assert!(rep.mismatches.iter().any(|m| m.kind == "size" && m.item == "N"), "{rep:?}");
        assert!(rep.mismatches.iter().any(|m| m.kind == "given" && m.item == "panic"), "{rep:?}");
        let _ = std::fs::remove_dir_all(prove_json.parent().unwrap());
    }
}
