//! Facts that differ in one condition, written as one.
//!
//! The engine finds `!p.at(x) || c` and `!p.at(y) || c` apart. A reader wants
//! `!(p.at(x) || p.at(y)) || c`, and after an edit each part should still stand on its own.

#[derive(Clone, Debug, PartialEq, Eq)]
struct Clause {
    /// Each quantified name with its domain.
    forall: Vec<(String, String)>,
    /// Equalities between those names, under which the fact says nothing.
    apart: Vec<String>,
    /// Conditions that must all hold for `body` to apply. Any member of a condition meets it.
    when: Vec<Vec<String>>,
    body: Option<String>,
}

/// `text` cut at each `by` that no bracket or quote encloses.
fn cut<'t>(text: &'t str, by: &str) -> Vec<&'t str> {
    let (mut depth, mut quoted, mut escaped, mut from) = (0usize, false, false, 0);
    let mut out = Vec::new();
    for (at, c) in text.char_indices() {
        if quoted {
            (quoted, escaped) = (escaped || c != '"', !escaped && c == '\\');
            continue;
        }
        if depth == 0 && at >= from && text[at..].starts_with(by) {
            out.push(&text[from..at]);
            from = at + by.len();
        }
        match c {
            '"' => quoted = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    out.push(&text[from..]);
    out
}

/// What the one pair of parentheses around `text` encloses.
fn inside(text: &str) -> Option<&str> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    (cut(&format!("{text} "), " ").len() == 2).then_some(inner)
}

impl Clause {
    /// Reads what [`Clause::text`] writes, and nothing else.
    fn read(text: &str) -> Option<Clause> {
        let mut rest = text;
        let mut forall: Vec<(String, String)> = Vec::new();
        while let Some(after) = rest.strip_prefix("forall ") {
            let (name, after) = after.split_once(" in ")?;
            let (domain, body) = after.split_once(" { ")?;
            forall.push((name.to_owned(), domain.to_owned()));
            rest = body.strip_suffix(" }")?;
        }
        let mut parts = cut(rest, " || ");
        let role = |name: &str| forall.iter().any(|(n, _)| n == name);
        let equal = |part: &&str| {
            part.split_once(" == ")
                .is_some_and(|(a, b)| role(a) && role(b))
        };
        let apart: Vec<String> = parts
            .iter()
            .take_while(|p| equal(p))
            .map(|p| (*p).to_owned())
            .collect();
        parts.drain(..apart.len());
        let mut when = Vec::new();
        if let Some(negated) = parts.first().and_then(|p| p.strip_prefix('!')) {
            let any = |text: &str| {
                cut(text, " || ")
                    .into_iter()
                    .map(str::to_owned)
                    .collect::<Vec<_>>()
            };
            when = match inside(negated) {
                None => vec![vec![negated.to_owned()]],
                Some(all) => match cut(all, " && ").as_slice() {
                    [one] => vec![any(one)],
                    all => all
                        .iter()
                        .map(|one| any(inside(one).unwrap_or(one)))
                        .collect(),
                },
            };
            parts.remove(0);
        }
        let body = (!parts.is_empty()).then(|| parts.join(" || "));
        let clause = Clause {
            forall,
            apart,
            when,
            body,
        };
        (clause.text() == text).then_some(clause)
    }

    fn text(&self) -> String {
        let not = match self.when.as_slice() {
            [] => None,
            [one] => match one.as_slice() {
                [only] if !only.contains(" < ") => Some(format!("!{only}")),
                any => Some(format!("!({})", any.join(" || "))),
            },
            all => {
                let all: Vec<String> = all
                    .iter()
                    .map(|any| {
                        if let [one] = any.as_slice() {
                            one.clone()
                        } else {
                            format!("({})", any.join(" || "))
                        }
                    })
                    .collect();
                Some(format!("!({})", all.join(" && ")))
            }
        };
        let parts: Vec<String> = self
            .apart
            .iter()
            .cloned()
            .chain(not)
            .chain(self.body.clone())
            .collect();
        self.forall
            .iter()
            .rev()
            .fold(parts.join(" || "), |body, (name, domain)| {
                format!("forall {name} in {domain} {{ {body} }}")
            })
    }

    /// Takes in `other` if the two differ in one condition only.
    fn join(&mut self, other: &Clause) -> bool {
        if self.forall != other.forall
            || self.apart != other.apart
            || self.body != other.body
            || self.when.len() != other.when.len()
        {
            return false;
        }
        let differ: Vec<usize> = (0..self.when.len())
            .filter(|k| self.when[*k] != other.when[*k])
            .collect();
        let [k] = differ[..] else {
            return differ.is_empty();
        };
        for one in &other.when[k] {
            if !self.when[k].contains(one) {
                self.when[k].push(one.clone());
            }
        }
        true
    }
}

/// The same facts in fewer lines.
pub fn merged(facts: Vec<String>) -> Vec<String> {
    let mut all: Vec<Result<Clause, String>> = facts
        .into_iter()
        .map(|f| Clause::read(&f).ok_or(f))
        .collect();
    loop {
        let before = all.len();
        let mut at = 0;
        while at < all.len() {
            let mut next = at + 1;
            while next < all.len() {
                let (head, tail) = all.split_at_mut(next);
                let joined = if let (Ok(a), Ok(b)) = (&mut head[at], &tail[0]) {
                    a.join(b)
                } else {
                    false
                };
                if joined {
                    drop(all.remove(next));
                } else {
                    next += 1;
                }
            }
            at += 1;
        }
        if all.len() == before {
            return all
                .into_iter()
                .map(|c| c.map_or_else(|f| f, |c| c.text()))
                .collect();
        }
    }
}

/// The parts of a merged fact, or nothing if it is a single one.
pub fn parts(fact: &str) -> Vec<String> {
    let Some(clause) = Clause::read(fact).filter(|c| c.when.iter().any(|any| any.len() > 1)) else {
        return Vec::new();
    };
    let mut all = vec![Vec::new()];
    for any in &clause.when {
        all = all
            .iter()
            .flat_map(|done: &Vec<Vec<String>>| {
                any.iter()
                    .map(|one| [done.as_slice(), &[vec![one.clone()]]].concat())
            })
            .collect();
    }
    all.into_iter()
        .map(|when| {
            Clause {
                when,
                ..clause.clone()
            }
            .text()
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn facts_that_differ_in_one_condition_are_written_as_one_and_split_again() {
        let fact = |a: &str, b: &str| {
            format!("forall a in 0..N {{ forall b in 0..N {{ a == b || !(p[a].at({a}) && p[b].at({b})) || p[a].x < p[b].x }} }}")
        };
        let four: Vec<String> = [("x", "\"f(1) || g = \\\"&& \"")]
            .iter()
            .flat_map(|(x, q)| [fact(x, x), fact(x, q), fact(q, x), fact(q, q)])
            .collect();
        let one = merged(four.clone());
        assert_eq!(one.len(), 1, "{one:?}");
        let mut back = parts(&one[0]);
        back.sort();
        let mut four = four;
        four.sort();
        assert_eq!(back, four);
        assert_eq!(merged(one.clone()), one);
    }

    #[test]
    fn other_facts_keep_their_text() {
        let apart = [
            "x < y",
            "!p.at(a) || x == 1",
            "!p.at(a) || x == 2",
            "!(i < w.len()) || w[i]",
            "!p.done()",
            "{ odd } || !x",
            "(a) || (b)",
        ];
        let apart: Vec<String> = apart.iter().map(|f| (*f).to_owned()).collect();
        assert_eq!(merged(apart.clone()), apart);
        assert!(apart.iter().all(|f| parts(f).is_empty()));
        assert_eq!(
            merged(vec!["!p.at(a)".into(), "!p.at(b)".into()]),
            ["!(p.at(a) || p.at(b))"]
        );
        assert_eq!(
            parts("!((p.at(a) || p.at(b)) && q.done()) || x"),
            ["!(p.at(a) && q.done()) || x", "!(p.at(b) && q.done()) || x"]
        );
    }
}
