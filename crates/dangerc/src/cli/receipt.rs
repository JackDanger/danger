//! Tamper-evident verification proof receipts (`--receipt <file.json>`).
//!
//! Emits a self-digested JSON receipt (`schema: "danger-proof-receipt/v1"`) binding
//! the input file's raw and semantic SHA-256 digests, the Danger version and binary
//! SHA-256, solver versions, static AnTT audit counts, claim summaries + scope, and
//! exit code.
//!
//! Inspired by `Krshs90/rattle-guard` (MIT) and `apenugon/maraca` (Apache-2.0).

use std::path::{Path, PathBuf};

use crate::cargo::json::Json;
use crate::cli::quoted;
use crate::cli::toolchain::{sha256_bytes, sha256_file};

pub const SCHEMA: &str = "danger-proof-receipt/v1";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClaimSummary {
    pub id: String,
    pub kind: String,
    pub status: String,
    pub scope: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AnttAudit {
    pub axioms: usize,
    pub proof_holes: usize,
    pub unproved: usize,
}

impl AnttAudit {
    pub fn clean(&self) -> bool {
        self.axioms == 0 && self.proof_holes == 0 && self.unproved == 0
    }
}

#[derive(Debug, Clone)]
pub struct ReceiptInput {
    pub command: String,
    pub input_path: PathBuf,
    pub second_solver: Option<String>,
    pub antt_audit: AnttAudit,
    pub claims: Vec<ClaimSummary>,
    pub settled: usize,
    pub open: usize,
    pub broken: usize,
    pub scope: String,
    pub exit_code: u8,
    pub arm64_validate_digest: Option<String>,
    pub relink_deterministic: Option<bool>,
    pub limits: Vec<crate::formal::limits::ProofLimit>,
}

#[derive(Debug, Clone)]
struct CanonicalReceipt {
    alethe: Option<String>,
    schema: String,
    command: String,
    input_path: String,
    input_sha256: String,
    semantic_sha256: Option<String>,
    danger_version: String,
    danger_binary_sha256: Option<String>,
    solver_primary: String,
    solver_secondary: Option<String>,
    antt_audit: AnttAudit,
    settled: usize,
    open: usize,
    broken: usize,
    scope: String,
    claims: Vec<ClaimSummary>,
    exit_code: u8,
    arm64_validate_digest: Option<String>,
    relink_deterministic: Option<bool>,
    limits: Vec<crate::formal::limits::ProofLimit>,
}

impl CanonicalReceipt {
    /// Deterministic JSON field sequence (without outer braces or `receipt_sha256`)
    /// hashed to produce `receipt_sha256`.
    fn payload_fields(&self) -> String {
        let opt = |v: &Option<String>| v.as_deref().map_or_else(|| "null".to_owned(), quoted);
        let items: Vec<String> = self
            .claims
            .iter()
            .map(|c| {
                format!(
                    "{{\"id\":{},\"kind\":{},\"status\":{},\"scope\":{}}}",
                    quoted(&c.id),
                    quoted(&c.kind),
                    quoted(&c.status),
                    quoted(&c.scope),
                )
            })
            .collect();
        let mut fields = format!(
            "\"schema\":{},\"command\":{},\"input_path\":{},\"input_sha256\":{},\"semantic_sha256\":{},\"danger_version\":{},\"danger_binary_sha256\":{},\"solvers\":{{\"primary\":{},\"secondary\":{}}},\"antt_audit\":{{\"axioms\":{},\"proof_holes\":{},\"unproved\":{},\"clean\":{}}},\"claims\":{{\"settled\":{},\"open\":{},\"broken\":{},\"scope\":{},\"items\":[{}]}},\"exit_code\":{}",
            quoted(&self.schema),
            quoted(&self.command),
            quoted(&self.input_path),
            quoted(&self.input_sha256),
            opt(&self.semantic_sha256),
            quoted(&self.danger_version),
            opt(&self.danger_binary_sha256),
            quoted(&self.solver_primary),
            opt(&self.solver_secondary),
            self.antt_audit.axioms,
            self.antt_audit.proof_holes,
            self.antt_audit.unproved,
            self.antt_audit.clean(),
            self.settled,
            self.open,
            self.broken,
            quoted(&self.scope),
            items.join(","),
            self.exit_code,
        );
        if let Some(proof) = &self.alethe {
            fields.push_str(",\"alethe\":");
            fields.push_str(&quoted(proof));
        }
        if let Some(digest) = &self.arm64_validate_digest {
            fields.push_str(",\"arm64_validate_digest\":");
            fields.push_str(&quoted(digest));
        }
        if let Some(relink) = self.relink_deterministic {
            fields.push_str(",\"relink_deterministic\":");
            fields.push_str(if relink { "true" } else { "false" });
        }
        if !self.limits.is_empty() {
            let lims: Vec<String> = self.limits.iter().map(crate::formal::limits::ProofLimit::to_json).collect();
            fields.push_str(",\"limits\":[");
            fields.push_str(&lims.join(","));
            fields.push(']');
        }
        fields
    }

    fn digest(&self) -> String {
        sha256_bytes(self.payload_fields().as_bytes())
    }

    fn render(&self) -> String {
        let fields = self.payload_fields();
        let digest = self.digest();
        format!("{{{fields},\"receipt_sha256\":{}}}\n", quoted(&digest))
    }
}

fn hash_input_path(path: &Path) -> Result<String, String> {
    if path.is_file() {
        sha256_file(path)
    } else if path.join("Cargo.toml").is_file() {
        sha256_file(&path.join("Cargo.toml"))
    } else {
        Err(format!("cannot hash input `{}`: file not found", path.display()))
    }
}

fn semantic_hash_if_dg(path: &Path) -> Option<String> {
    if path.extension().and_then(|e| e.to_str()) != Some("dg") || !path.is_file() {
        return None;
    }
    let text = std::fs::read_to_string(path).ok()?;
    crate::digest::semantic(&text, path).ok()
}

/// Builds the tamper-evident JSON receipt string for `input`.
pub fn build(input: &ReceiptInput) -> Result<String, String> {
    render(input, None)
}

pub(super) fn write_certificate(path: &Path, input: &ReceiptInput, proof: &str) -> Result<(), String> {
    let json = render(input, Some(proof.to_owned()))?;
    std::fs::write(path, json).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

fn render(input: &ReceiptInput, alethe: Option<String>) -> Result<String, String> {
    let input_sha256 = hash_input_path(&input.input_path)?;
    let semantic_sha256 = semantic_hash_if_dg(&input.input_path);
    let danger_binary_sha256 = std::env::current_exe().ok().and_then(|p| sha256_file(&p).ok());
    let canonical = CanonicalReceipt {
        schema: SCHEMA.to_owned(),
        command: input.command.clone(),
        input_path: input.input_path.to_string_lossy().into_owned(),
        input_sha256,
        semantic_sha256,
        danger_version: crate::version(),
        danger_binary_sha256,
        solver_primary: if alethe.is_some() {
            "danger Boolean Alethe checker".into()
        } else {
            format!("z3 {}", crate::formal::z3::Z3_REQUIRED_VERSION)
        },
        alethe,
        solver_secondary: input.second_solver.clone(),
        antt_audit: input.antt_audit.clone(),
        settled: input.settled,
        open: input.open,
        broken: input.broken,
        scope: input.scope.clone(),
        claims: input.claims.clone(),
        exit_code: input.exit_code,
        arm64_validate_digest: input.arm64_validate_digest.clone(),
        relink_deterministic: input.relink_deterministic,
        limits: input.limits.clone(),
    };
    Ok(canonical.render())
}

/// Writes the tamper-evident JSON receipt to `receipt_path`.
pub fn write(receipt_path: &Path, input: &ReceiptInput) -> Result<(), String> {
    let json = build(input)?;
    if let Some(parent) = receipt_path.parent().filter(|p| !p.as_os_str().is_empty()) {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("--receipt: cannot create {}: {e}", parent.display()))?;
    }
    std::fs::write(receipt_path, json)
        .map_err(|e| format!("--receipt: cannot write {}: {e}", receipt_path.display()))
}

fn json_usize(v: &Json, field: &str) -> Result<usize, String> {
    match v {
        Json::Number(n) if n.is_finite() && *n >= 0.0 && n.fract() == 0.0 => Ok(*n as usize),
        _ => Err(format!("receipt field `{field}` must be a non-negative integer")),
    }
}

fn json_u8(v: &Json, field: &str) -> Result<u8, String> {
    let n = json_usize(v, field)?;
    u8::try_from(n).map_err(|_| format!("receipt field `{field}` out of u8 range"))
}

fn json_str(v: &Json, field: &str) -> Result<String, String> {
    v.str()
        .map(str::to_owned)
        .ok_or_else(|| format!("receipt field `{field}` must be a string"))
}

fn json_opt_str(v: &Json, field: &str) -> Result<Option<String>, String> {
    if v.is_null() {
        Ok(None)
    } else {
        v.str()
            .map(|s| Some(s.to_owned()))
            .ok_or_else(|| format!("receipt field `{field}` must be a string or null"))
    }
}

fn json_opt_bool(v: &Json, field: &str) -> Result<Option<bool>, String> {
    match v {
        Json::Null => Ok(None),
        Json::Bool(b) => Ok(Some(*b)),
        _ => Err(format!("receipt field `{field}` must be a boolean or null")),
    }
}

/// Verifies a proof receipt's schema, self-digest (`receipt_sha256`), and input file digest(s).
/// Returns `Ok(())` if the receipt is intact and matches the input file on disk; returns `Err`
/// if the receipt was tampered with or the input file was modified.
pub fn verify_receipt(receipt_path: &Path, input_override: Option<&Path>) -> Result<(), String> {
    let text = std::fs::read_to_string(receipt_path)
        .map_err(|e| format!("cannot read receipt {}: {e}", receipt_path.display()))?;
    let root = Json::parse(&text)
        .map_err(|e| format!("invalid receipt JSON in {}: {e}", receipt_path.display()))?;

    let schema = json_str(root.get("schema"), "schema")?;
    if schema != SCHEMA {
        return Err(format!("unsupported receipt schema `{schema}` (expected `{SCHEMA}`)"));
    }

    let recorded_digest = json_str(root.get("receipt_sha256"), "receipt_sha256")?;
    let solvers = root.get("solvers");
    let antt = root.get("antt_audit");
    let claims_obj = root.get("claims");

    let mut claims = Vec::new();
    for item in claims_obj.get("items").array() {
        claims.push(ClaimSummary {
            id: json_str(item.get("id"), "claims.items[].id")?,
            kind: json_str(item.get("kind"), "claims.items[].kind")?,
            status: json_str(item.get("status"), "claims.items[].status")?,
            scope: json_str(item.get("scope"), "claims.items[].scope")?,
        });
    }

    let canonical = CanonicalReceipt {
        schema,
        alethe: json_opt_str(root.get("alethe"), "alethe")?,
        command: json_str(root.get("command"), "command")?,
        input_path: json_str(root.get("input_path"), "input_path")?,
        input_sha256: json_str(root.get("input_sha256"), "input_sha256")?,
        semantic_sha256: json_opt_str(root.get("semantic_sha256"), "semantic_sha256")?,
        danger_version: json_str(root.get("danger_version"), "danger_version")?,
        danger_binary_sha256: json_opt_str(root.get("danger_binary_sha256"), "danger_binary_sha256")?,
        solver_primary: json_str(solvers.get("primary"), "solvers.primary")?,
        solver_secondary: json_opt_str(solvers.get("secondary"), "solvers.secondary")?,
        antt_audit: AnttAudit {
            axioms: json_usize(antt.get("axioms"), "antt_audit.axioms")?,
            proof_holes: json_usize(antt.get("proof_holes"), "antt_audit.proof_holes")?,
            unproved: json_usize(antt.get("unproved"), "antt_audit.unproved")?,
        },
        settled: json_usize(claims_obj.get("settled"), "claims.settled")?,
        open: json_usize(claims_obj.get("open"), "claims.open")?,
        broken: json_usize(claims_obj.get("broken"), "claims.broken")?,
        scope: json_str(claims_obj.get("scope"), "claims.scope")?,
        claims,
        exit_code: json_u8(root.get("exit_code"), "exit_code")?,
        arm64_validate_digest: json_opt_str(
            root.get("arm64_validate_digest"),
            "arm64_validate_digest",
        )?,
        relink_deterministic: json_opt_bool(
            root.get("relink_deterministic"),
            "relink_deterministic",
        )?,
        limits: if root.get("limits").is_null() {
            Vec::new()
        } else {
            root.get("limits")
                .array()
                .iter()
                .map(crate::formal::limits::ProofLimit::from_json)
                .collect::<Result<Vec<_>, _>>()?
        },
    };

    if antt.get("clean") != &Json::Bool(canonical.antt_audit.clean()) {
        return Err("receipt `antt_audit.clean` does not match counts".into());
    }

    let expected_digest = canonical.digest();
    if recorded_digest != expected_digest {
        return Err(format!(
            "receipt self-digest mismatch (tampered receipt): recorded `{recorded_digest}`, computed `{expected_digest}`"
        ));
    }

    let target = input_override.unwrap_or_else(|| Path::new(&canonical.input_path));
    let actual_input_sha = hash_input_path(target)?;
    if actual_input_sha != canonical.input_sha256 {
        return Err(format!(
            "input SHA-256 mismatch for {}: receipt recorded `{}`, disk has `{actual_input_sha}`",
            target.display(),
            canonical.input_sha256
        ));
    }

    match (&canonical.alethe, canonical.command.as_str()) {
        (Some(proof), "certificate") => {
            let query = std::fs::read_to_string(target).map_err(|e| e.to_string())?;
            let obligations = super::alethe::obligations(target, &query)?;
            super::alethe::replay(&obligations, proof)?;
            let scope = if target.extension().is_some_and(|e| e == "rs") {
                "Boolean Rust postcondition"
            } else {
                "Boolean QF_UF"
            };
            if canonical.scope != scope || canonical.settled != obligations.len()
                || canonical.open != 0 || canonical.broken != 0 || canonical.exit_code != 0
                || canonical.claims != super::alethe::claims(&obligations, scope)
            {
                return Err("receipt claims disagree with the replayed obligations".into());
            }
        }
        (Some(_), _) | (None, "certificate") => return Err("receipt command and certificate disagree".into()),
        _ => {}
    }
    if let Some(expected_sem) = &canonical.semantic_sha256 {
        let actual_sem = semantic_hash_if_dg(target)
            .ok_or_else(|| format!("cannot compute semantic digest for {}", target.display()))?;
        if &actual_sem != expected_sem {
            return Err(format!(
                "semantic SHA-256 mismatch for {}: receipt recorded `{expected_sem}`, disk has `{actual_sem}`",
                target.display()
            ));
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_dir(tag: &str) -> PathBuf {
        static SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("danger-receipt-{tag}-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn valid_receipt_verifies_and_detects_input_or_receipt_tampering() {
        let dir = temp_dir("verify");
        let model = dir.join("model.dg");
        let receipt_path = dir.join("model.receipt.json");
        std::fs::write(
            &model,
            "shared x: u8 = 0;\ninvariant ok: x <= 1;\nproc p { store x = 1; }\nexpect [] => pass;\n",
        )
        .unwrap();

        let input = ReceiptInput {
            command: "prove".into(),
            input_path: model.clone(),
            second_solver: Some("cvc5 1.5.0".into()),
            antt_audit: AnttAudit { axioms: 0, proof_holes: 0, unproved: 0 },
            claims: vec![ClaimSummary {
                id: "ok".into(),
                kind: "invariant".into(),
                status: "proved".into(),
                scope: "all values".into(),
            }],
            settled: 1,
            open: 0,
            broken: 0,
            scope: "all values".into(),
            exit_code: 0,
            arm64_validate_digest: None,
            relink_deterministic: None,
            limits: Vec::new(),
        };

        write(&receipt_path, &input).unwrap();

        // 1. Untampered receipt + untouched model verifies cleanly.
        verify_receipt(&receipt_path, None).expect("valid receipt must verify");

        // Check expected schema and fields are present.
        let raw = std::fs::read_to_string(&receipt_path).unwrap();
        let parsed = Json::parse(&raw).unwrap();
        assert_eq!(parsed.get("schema").text(), SCHEMA);
        assert_eq!(parsed.get("solvers").get("primary").text(), format!("z3 {}", crate::formal::z3::Z3_REQUIRED_VERSION));
        assert_eq!(parsed.get("solvers").get("secondary").text(), "cvc5 1.5.0");
        assert_eq!(parsed.get("antt_audit").get("clean"), &Json::Bool(true));
        assert_eq!(parsed.get("receipt_sha256").text().len(), 64);

        // 2. Tampering with the receipt payload fails verification.
        let tampered_path = dir.join("tampered.receipt.json");
        let tampered = raw.replace("\"exit_code\":0", "\"exit_code\":1");
        assert_ne!(tampered, raw);
        std::fs::write(&tampered_path, tampered).unwrap();
        let err = verify_receipt(&tampered_path, None).unwrap_err();
        assert!(err.contains("self-digest mismatch"), "unexpected error: {err}");

        // 3. Modifying the input file after receipt generation fails verification.
        std::fs::write(
            &model,
            "shared x: u8 = 0;\ninvariant ok: x <= 99;\nproc p { store x = 1; }\nexpect [] => pass;\n",
        )
        .unwrap();
        let err = verify_receipt(&receipt_path, None).unwrap_err();
        assert!(err.contains("input SHA-256 mismatch"), "unexpected error: {err}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn receipt_embeds_arm64_validate_digest_and_relink_deterministic_and_detects_tampering() {
        let dir = temp_dir("arm64-verdict");
        let bin = dir.join("verdict.bin");
        let receipt_path = dir.join("verdict.receipt.json");
        std::fs::write(&bin, b"synthetic-aarch64-verdict-artifact").unwrap();

        let digest = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef".to_string();
        let input = ReceiptInput {
            command: "validate-arm64".into(),
            input_path: bin.clone(),
            second_solver: None,
            antt_audit: AnttAudit::default(),
            claims: vec![ClaimSummary {
                id: "worker_entry".into(),
                kind: "arm64-symbol".into(),
                status: "proved".into(),
                scope: crate::arm64_validate::VALIDATION_SCHEMA.into(),
            }],
            settled: 1,
            open: 0,
            broken: 0,
            scope: crate::arm64_validate::VALIDATION_SCHEMA.into(),
            exit_code: 0,
            arm64_validate_digest: Some(digest.clone()),
            relink_deterministic: Some(true),
            limits: Vec::new(),
        };

        write(&receipt_path, &input).unwrap();
        verify_receipt(&receipt_path, None).expect("arm64 receipt must verify");

        let raw = std::fs::read_to_string(&receipt_path).unwrap();
        let parsed = Json::parse(&raw).unwrap();
        assert_eq!(parsed.get("arm64_validate_digest").text(), digest);
        assert_eq!(parsed.get("relink_deterministic"), &Json::Bool(true));

        // Tampering with arm64_validate_digest must fail self-digest check.
        let tampered_digest_path = dir.join("tampered-digest.receipt.json");
        let tampered_digest = raw.replace(&digest, &"f".repeat(64));
        std::fs::write(&tampered_digest_path, tampered_digest).unwrap();
        let err = verify_receipt(&tampered_digest_path, None).unwrap_err();
        assert!(err.contains("self-digest mismatch"), "unexpected error: {err}");

        // Tampering with relink_deterministic must fail self-digest check.
        let tampered_relink_path = dir.join("tampered-relink.receipt.json");
        let tampered_relink = raw.replace("\"relink_deterministic\":true", "\"relink_deterministic\":false");
        std::fs::write(&tampered_relink_path, tampered_relink).unwrap();
        let err = verify_receipt(&tampered_relink_path, None).unwrap_err();
        assert!(err.contains("self-digest mismatch"), "unexpected error: {err}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn receipt_with_limits_verifies_and_detects_tampering() {
        let dir = temp_dir("limits");
        let model = dir.join("model.dg");
        let receipt_path = dir.join("model.receipt.json");
        std::fs::write(&model, "shared x: u8 = 0;\ninvariant ok: x <= 1;\nproc p { store x = 1; }\n").unwrap();
        let input = ReceiptInput {
            command: "prove".into(),
            input_path: model,
            second_solver: None,
            antt_audit: AnttAudit::default(),
            claims: Vec::new(),
            settled: 1,
            open: 0,
            broken: 0,
            scope: "limited proof".into(),
            exit_code: 0,
            arm64_validate_digest: None,
            relink_deterministic: None,
            limits: vec![crate::formal::limits::ProofLimit {
                claim: "ok".into(),
                fixed: std::collections::BTreeMap::from([("N".into(), "4".into())]),
                arithmetic: "until_overflow".into(),
                outlives_panics: false,
                given: vec!["overflow".into()],
                assumptions: Vec::new(),
                bounds: Vec::new(),
            }],
        };
        write(&receipt_path, &input).unwrap();
        verify_receipt(&receipt_path, None).expect("receipt with limits must verify");
        let raw = std::fs::read_to_string(&receipt_path).unwrap();
        assert!(raw.contains("\"limits\":["), "{raw}");
        let tampered = raw.replace("\"until_overflow\"", "\"wrapping\"");
        let tampered_path = dir.join("tampered.json");
        std::fs::write(&tampered_path, tampered).unwrap();
        let err = verify_receipt(&tampered_path, None).unwrap_err();
        assert!(err.contains("self-digest mismatch"), "{err}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
