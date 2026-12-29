//! One host connection per model, with independent compiler processes.
//! The host writes a byte count for each output stream. Program text can
//! contain anything, including newlines, NULs and the marker itself.
use super::{shell_quote, validate_feature_name, BuildHost, Capture, ExploreOutput};
use crate::cli::report::Case;
use crate::Verdict;
use std::fmt::Write;
use std::time::Duration;

pub(crate) type Results = Vec<(ExploreOutput, Duration)>;

const DRIVER: &str = r#"
danger_clock() {
  if [[ -n ${EPOCHREALTIME:-} ]]; then
    tick=${EPOCHREALTIME//[.,]/}
  else
    tick=$((SECONDS*1000000))
  fi
}
danger_case() {
  local index=$1 status start tick elapsed
  shift
  if [[ -d "$dir/out" ]]; then find "$dir/out" -depth -delete; fi
  danger_clock
  start=$tick
  # An expected counterexample exits 1. Capture that status without
  # disabling errexit inside the compiler invocation.
  set +e
  (set -e; danger_check "$@") </dev/null >"$dir/stdout" 2>"$dir/stderr"
  status=$?
  set -e
  danger_clock
  elapsed=$((tick > start ? tick-start : 0))
  printf 'danger-mir-v1 %d %d %d %s %s\n' "$index" "$status" "$elapsed" \
    "$(wc -c <"$dir/stdout")" "$(wc -c <"$dir/stderr")"
  cat "$dir/stdout" "$dir/stderr"
}
"#;

pub(super) fn features(
    program: &str,
    variants: &[String],
    model: Option<&str>,
    spec: Option<&str>,
) -> Result<Vec<String>, String> {
    let mut flags = Vec::new();
    let mut add = |kind, name: &str, prefix| {
        validate_feature_name(kind, name)?;
        flags.push("--feature".to_string());
        flags.push(format!("{program}/{prefix}{name}"));
        Ok::<_, String>(())
    };
    for variant in variants {
        add("variant", variant, "")?;
    }
    if let Some(name) = model {
        add("model", name, "")?;
    }
    if let Some(name) = spec {
        add("spec", name, "danger_spec_")?;
    }
    Ok(flags)
}

impl BuildHost {
    pub(crate) fn check_cases(
        &self,
        mut setup: String,
        run: &str,
        program: &str,
        cases: &[Case],
    ) -> Result<Results, String> {
        setup.push_str(DRIVER);
        writeln!(setup, "danger_check() {{\n{run}\n}}").unwrap();
        for (index, case) in cases.iter().enumerate() {
            let until = match &case.expected {
                Verdict::Pass | Verdict::Proved { .. } | Verdict::Unproved(_) => String::new(),
                Verdict::Violates(names) => names.join(","),
                other => other.to_string(),
            };
            write!(setup, "danger_until={}\ndanger_case {index}", shell_quote(&until)).unwrap();
            for word in features(
                program,
                &case.variants,
                case.model.as_deref(),
                case.spec.as_deref(),
            )? {
                write!(setup, " {}", shell_quote(&word)).unwrap();
            }
            setup.push('\n');
        }
        let output = self.run(setup, Capture::Both)?;
        if !output.status.success() {
            let hint = String::from_utf8_lossy(&output.stderr);
            return Err(format!(
                "MIR test session failed {} ({}). No complete result.\n{}",
                self.place,
                output.status,
                hint.trim()
            ));
        }
        // Wait until after decoding the byte-counted frames to rewrite locations.
        let mut results = decode(&output.stdout, cases.len()).ok_or(
            "incomplete or invalid MIR test results. Keep build host banners on stderr and check `danger doctor --probe`."
        )?;
        for (case, _) in &mut results {
            self.translate_case(&mut case.stderr);
        }
        Ok(results)
    }
}

fn take_text(bytes: &mut &[u8], size: usize) -> Option<String> {
    let (data, rest) = bytes.split_at_checked(size)?;
    *bytes = rest;
    Some(String::from_utf8_lossy(data).into_owned())
}

fn decode(mut bytes: &[u8], count: usize) -> Option<Results> {
    let mut results = Vec::new();
    for index in 0..count {
        let newline = bytes.iter().take(128).position(|b| *b == b'\n')?;
        let header = std::str::from_utf8(&bytes[..newline]).ok()?;
        bytes = &bytes[newline + 1..];
        let mut fields = header.split_ascii_whitespace();
        if fields.next()? != "danger-mir-v1" || fields.next()?.parse::<usize>().ok()? != index {
            return None;
        }
        let exit_code = i32::from(fields.next()?.parse::<u8>().ok()?);
        let elapsed = Duration::from_micros(fields.next()?.parse().ok()?);
        let stdout = take_text(&mut bytes, fields.next()?.parse().ok()?)?;
        let stderr = take_text(&mut bytes, fields.next()?.parse().ok()?)?;
        if fields.next().is_some() {
            return None;
        }
        results.push((
            ExploreOutput {
                exit_code,
                stdout,
                stderr,
                report: None,
            },
            elapsed,
        ));
    }
    bytes.is_empty().then_some(results)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frames_are_binary_safe_and_must_all_arrive_in_order() {
        let a = "danger-mir-v1 0 1 1234 5 3\nÄ\n\0xerr";
        let b = "danger-mir-v1 1 0 245 13 0\ndanger-mir-v1";
        let text = format!("{a}{b}");
        let results = decode(text.as_bytes(), 2).unwrap();
        assert_eq!(results[0].0.exit_code, 1);
        assert_eq!(results[0].0.stdout, "Ä\n\0x");
        assert_eq!(results[0].0.stderr, "err");
        assert_eq!(results[0].1.as_micros(), 1234);
        assert_eq!(results[1].0.stdout, "danger-mir-v1");
        for bad in [
            format!("{b}{a}"),
            format!("{a}{a}"),
            format!("{text}extra"),
            format!("banner\n{text}"),
            text[..text.len() - 1].into(),
        ] {
            assert!(decode(bad.as_bytes(), 2).is_none());
        }
        assert!(decode(b"danger-mir-v1 0 256 0 0 0\n", 1).is_none());
        assert!(decode(b"danger-mir-v1 0 0 0 999999999999999 0\n", 1).is_none());
    }
}
