//! Schedule expressions are pure: in particular, reading count and width twice
//! cannot run user code twice. Lower before spec exploration, proof and replay.
use super::{matching_close, split_top, toks, Error, Result, Token, Tokens};

#[derive(Clone, Copy)]
enum Measure {
    Depth,
    Work,
}

pub(crate) fn lower(code: Tokens) -> Result<Tokens> {
    let mut start = 0;
    let mut out = Vec::new();
    for (i, t) in code.iter().enumerate() {
        if i < start || (i > 0 && matches!(code[i - 1].text.as_str(), "::" | ".")) {
            continue;
        }
        let measure = match t.text.as_str() {
            "depth" => Measure::Depth,
            "work" => Measure::Work,
            _ => continue,
        };
        if !code.get(i + 1).is_some_and(|u| u.is("!")) || !code.get(i + 2).is_some_and(|u| u.is("(")) {
            continue;
        }
        let end = matching_close(&code, i + 2).ok_or_else(|| Error::at(t.line, "expected `)` after schedule"))?;
        let cost = measure.cost(&code[i + 3..end], t.line, 0)?;
        out.extend_from_slice(&code[start..i]);
        out.extend(toks(&cost, t.line));
        start = end + 1;
    }
    if start == 0 {
        return Ok(code);
    }
    out.extend_from_slice(&code[start..]);
    Ok(out)
}

fn scalar(code: &[Token], line: u32, width: bool) -> Result<String> {
    if let [t] = code {
        if t.is_ident() && !matches!(t.text.as_str(), "true" | "false") {
            return Ok(format!("(0u64 + {})", t.text));
        }
        let digits = t.text.trim_end_matches("u64").replace('_', "");
        if let Ok(n) = digits.parse::<u64>() {
            if width && n == 0 {
                return Err(Error::at(line, "fanout width must be positive"));
            }
            return Ok(format!("{n}u64"));
        }
    }
    Err(Error::at(line, "expected a u64 name or decimal literal in schedule"))
}

impl Measure {
    fn cost(self, code: &[Token], line: u32, level: usize) -> Result<String> {
        if level > 64 {
            return Err(Error::at(line, "schedule nesting exceeds 64"));
        }
        if code.len() <= 1 {
            return scalar(code, line, false);
        }
        if !code[1].is("(") || matching_close(code, 1) != Some(code.len() - 1) {
            return Err(Error::at(line, "expected a schedule: series, parallel, fanout or a u64 cost"));
        }
        let args = split_top(&code[2..code.len() - 1], ",");
        let child = |a: &Tokens| self.cost(a, line, level + 1);
        match (code[0].text.as_str(), args.as_slice()) {
            ("series" | "parallel", [left, right]) => {
                let (a, b) = (child(left)?, child(right)?);
                if code[0].is("parallel") && matches!(self, Self::Depth) {
                    Ok(format!("({a}.max({b}))"))
                } else {
                    Ok(format!("({a} + {b})"))
                }
            }
            ("fanout", [count, width, body]) => {
                let input = |tokens: &[Token], width| {
                    if tokens.len() <= 1 {
                        scalar(tokens, line, width)
                    } else {
                        crate::plan::arithmetic::lower(tokens)
                    }
                };
                let n = input(count, false)?;
                let w = input(width, true)?;
                // Avoid n + w - 1, even at u64::MAX. Work also requires a
                // nonzero width: keep the ordinary division safety obligation.
                let copies = match self {
                    Self::Depth => format!("({n} / {w} + (({n} % {w} != 0) as u64))"),
                    Self::Work => format!("({n} * ({w} / {w}))"),
                };
                Ok(format!("({copies} * {})", child(body)?))
            }
            _ => Err(Error::at(line, "expected series(a, b), parallel(a, b) or fanout(count, width, child)")),
        }
    }
}
