use std::collections::BTreeSet;

use crate::cargo::json::Json;

/// The `.dg` line of a place in generated Rust: the last marker before it on its line, or else the
/// first one after it.
fn origin(generated: &str, line: usize, column: usize) -> Option<u32> {
    let text = generated.lines().nth(line.checked_sub(1)?)?;
    let marks: Vec<(usize, u32)> = text
        .match_indices("/*dg:")
        .filter_map(|(at, mark)| {
            let digits: String = text[at + mark.len()..]
                .chars()
                .take_while(char::is_ascii_digit)
                .collect();
            Some((text[..at].chars().count() + 1, digits.parse().ok()?))
        })
        .collect();
    marks
        .iter()
        .rev()
        .find(|(at, _)| *at <= column)
        .or(marks.first())
        .map(|(_, line)| *line)
}

/// What to write instead of `p.x`, where a claim reads a local of a process: a name stands for all
/// the processes of its set.
fn of_a_set(text: &str) -> Option<String> {
    let (field, on) = text
        .strip_prefix("no field `")?
        .split_once("` on type `&Vec<")?;
    let set = on.strip_suffix("Locals>`")?;
    Some(format!(
        ". `{set}` names a set of processes, even if it has one: write `{set}[0].{field}`"
    ))
}

/// What rustc says of generated Rust, told as errors in the `.dg` file: `rendered` is rustc's own
/// account of the same program without markers, and `json` its account of the marked one. `None`
/// when some error has no line in the file.
pub fn explain(
    display: &str,
    source: &str,
    generated: &str,
    json: &str,
    rendered: &str,
) -> Option<String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for line in json.lines() {
        let Ok(value) = Json::parse(line) else {
            continue;
        };
        let message = if value.get("message").str().is_some() {
            &value
        } else {
            value.get("message")
        };
        let text = message.get("message").text();
        let spans = message.get("spans").array();
        if message.get("level").text() != "error"
            || spans.is_empty()
            || !rendered.contains(text.lines().next()?)
        {
            continue;
        }
        let primary = spans
            .iter()
            .find(|s| *s.get("is_primary") == Json::Bool(true))?;
        let place = |key: &str| match primary.get(key) {
            Json::Number(n) => Some(*n as usize),
            _ => None,
        };
        let at = origin(generated, place("line_start")?, place("column_start")?)?;
        let label = primary.get("label").text();
        let label = if label.is_empty() || text.contains(label) {
            String::new()
        } else {
            format!(" ({label})")
        };
        let hint = of_a_set(text).unwrap_or_default();
        if seen.insert((at, text.to_string())) {
            out.push(crate::located(
                display,
                source,
                crate::diag::Error::at(at, format!("{text}{label}{hint}")),
            ));
        }
    }
    (!out.is_empty()).then(|| out.join("\nerror: "))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_local_of_a_set_is_read_from_one_process() {
        let hint = of_a_set("no field `seen` on type `&Vec<serverLocals>`").unwrap();
        assert!(hint.ends_with("write `server[0].seen`"), "{hint}");
        assert_eq!(of_a_set("no field `x` on type `u64`"), None);
    }

    #[test]
    fn a_place_belongs_to_the_marker_before_it() {
        let generated = "a\nlet x = /*dg:4*/ y + /*dg:5*/ z;\n";
        assert_eq!(origin(generated, 2, 19), Some(4));
        assert_eq!(origin(generated, 2, 32), Some(5));
        assert_eq!(origin(generated, 2, 1), Some(4));
        assert_eq!(origin(generated, 1, 1), None);
    }
}
