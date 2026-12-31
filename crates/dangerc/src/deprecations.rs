use std::sync::{Mutex, OnceLock};

use crate::ast::Deprecation;
use crate::cli::quoted;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Recorded {
    file: String,
    line: u32,
    old: String,
    replacement: String,
    message: String,
}

fn store() -> &'static Mutex<Vec<Recorded>> {
    static STORE: OnceLock<Mutex<Vec<Recorded>>> = OnceLock::new();
    STORE.get_or_init(|| Mutex::new(Vec::new()))
}

pub(crate) fn record(file: &str, items: &[Deprecation]) {
    if items.is_empty() {
        return;
    }
    let mut list = store().lock().unwrap_or_else(|e| e.into_inner());
    for item in items {
        let already = list.iter().any(|r| {
            r.file == file && r.line == item.line && r.old == item.old && r.replacement == item.replacement
        });
        if !already {
            list.push(Recorded {
                file: file.to_owned(),
                line: item.line,
                old: item.old.clone(),
                replacement: item.replacement.clone(),
                message: item.message.clone(),
            });
            eprintln!("warning: {file}:{}: deprecated syntax: {}", item.line, item.message);
        }
    }
}

pub(crate) fn record_cli(old: &str, replacement: &str, message: &str) {
    let mut list = store().lock().unwrap_or_else(|e| e.into_inner());
    let already = list.iter().any(|r| {
        r.file.is_empty() && r.line == 0 && r.old == old && r.replacement == replacement
    });
    if !already {
        list.push(Recorded {
            file: String::new(),
            line: 0,
            old: old.to_owned(),
            replacement: replacement.to_owned(),
            message: message.to_owned(),
        });
        eprintln!("warning: deprecated flag: {message}");
    }
}

pub(crate) fn inject_json(report: &str) -> String {
    let items = store().lock().unwrap_or_else(|e| e.into_inner()).clone();
    inject_into(report, &items)
}

fn inject_into(report: &str, items: &[Recorded]) -> String {
    if items.is_empty() {
        return report.to_owned();
    }
    let trimmed = report.trim();
    if !trimmed.starts_with('{') || !trimmed.ends_with('}') || trimmed.contains("\"deprecations\":") {
        return report.to_owned();
    }
    let entries: Vec<String> = items
        .iter()
        .map(|r| {
            format!(
                "{{\"file\":{},\"line\":{},\"old\":{},\"replacement\":{},\"message\":{}}}",
                quoted(&r.file),
                r.line,
                quoted(&r.old),
                quoted(&r.replacement),
                quoted(&r.message)
            )
        })
        .collect();
    let sep = if trimmed == "{}" { "" } else { "," };
    let head = &trimmed[..trimmed.len() - 1];
    format!("{head}{sep}\"deprecations\":[{}]}}", entries.join(","))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inject_json_handles_empty_escaping_and_idempotency() {
        let base = r#"{"version":1,"outcome":"pass"}"#;
        assert_eq!(inject_into(base, &[]), base);

        let items = vec![Recorded {
            file: "a\"b.dg".into(),
            line: 12,
            old: "normal".into(),
            replacement: "canonicalize".into(),
            message: "use `canonicalize FN;`".into(),
        }];
        let once = inject_into(base, &items);
        let parsed = crate::cargo::json::Json::parse(&once).expect("valid json");
        let deps = parsed.get("deprecations").array();
        assert_eq!(deps.len(), 1);
        assert_eq!(deps[0].get("file").str(), Some("a\"b.dg"));
        assert_eq!(deps[0].get("old").str(), Some("normal"));
        assert_eq!(deps[0].get("replacement").str(), Some("canonicalize"));
        assert_eq!(deps[0].get("line"), &crate::cargo::json::Json::Number(12.0));
        assert_eq!(inject_into(&once, &items), once);
        assert_eq!(inject_into("{}", &items), once.replace("\"version\":1,\"outcome\":\"pass\",", ""));
    }
}
