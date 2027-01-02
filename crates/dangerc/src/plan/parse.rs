use super::arithmetic::{Env, Expr};
use crate::diag::{Error, Result};
use crate::lexer::Token;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Plan {
    pub params: Vec<(String, bool)>,
    pub effects: Vec<Effect>,
    pub listing: Option<super::runtime::Listing>,
    pub width: Expr,
}

pub(super) struct Effect {
    pub name: String,
    pub count: Expr,
    pub resource: String,
    pub after: Vec<(String, Selection)>,
}

pub(super) enum Selection {
    Same,
    All,
    One(u64),
    /// Same-family serial predecessor (`family[i - 1]` for `i > 0`).
    Prev,
}

pub(super) struct Claim {
    pub plan: String,
    pub paired: BTreeMap<String, String>,
    pub work: BTreeMap<String, Expr>,
    pub depth: Expr,
    pub resource_depth: BTreeMap<String, Expr>,
    pub width: Expr,
    /// `accept uniform: "REASON";`: the utilization clause pins the constant width 1,
    /// whose schedule the serial dispatch is itself, so no serial run can violate it
    /// and the claim lives with the missing plant, for a reason.
    pub accept: Option<String>,
}

pub(super) enum Policy {
    // Argument names in order, and a disjunction of conjunctions of (argument index, negated).
    Flags(Vec<String>, Vec<Vec<(usize, bool)>>),
    Tags(BTreeSet<String>),
}

#[derive(Default)]
pub(super) struct Module {
    pub files: BTreeSet<String>,
    pub plans: BTreeMap<String, Plan>,
    pub claims: BTreeMap<String, Claim>,
    pub executor: String,
    pub policies: BTreeMap<String, Policy>,
    pub values: BTreeMap<String, (String, Vec<u64>)>,
    pub gates: BTreeMap<String, String>,
    pub serial: BTreeMap<String, String>,
    /// `share lane capacity(C) pool(P);`: one set of lanes for every held value and user.
    pub share: Option<Share>,
    /// `share lane .. semaphore(NAME);`: the model's `Semaphore` that these lanes are, so that
    /// `danger locks MODEL.dg --plan EXECUTOR.dg` counts the plan among its users.
    pub semaphore: Option<String>,
    /// `user NAME lane(K) blocked(B);`: code outside a plan that holds up to K shared lanes.
    pub users: BTreeMap<String, User>,
    /// `ensures NAME on return of VALUE { runs OTHER };`: each statement of VALUE owes a statement of
    /// OTHER that begins and ends inside it, which `--shared` judges.
    pub ensures: BTreeMap<String, Ensures>,
}

#[derive(Clone)]
pub(super) struct Ensures {
    pub value: String,
    pub runs: String,
    /// `unless { A OP B }`: when the statement returns owing nothing, over its plan's parameters.
    pub unless: Vec<super::arithmetic::Cond>,
}

#[derive(Clone, Copy)]
pub(super) struct Share {
    pub capacity: u64,
    pub pool: u64,
}

#[derive(Clone, Copy)]
pub(super) struct User {
    pub lanes: u64,
    pub blocked: u64,
}

pub(super) struct Parser<'a> {
    rest: &'a [Token],
    line: u32,
}

impl<'a> Parser<'a> {
    pub(super) fn new(rest: &'a [Token]) -> Self {
        Self { rest, line: 1 }
    }
    pub(super) fn fail<T>(&self, msg: &str) -> Result<T> {
        Err(Error::at(
            self.rest.first().map_or(self.line, |t| t.line),
            msg,
        ))
    }
    pub(super) fn next(&mut self) -> Result<&'a Token> {
        let Some((t, rest)) = self.rest.split_first() else {
            return self.fail("unexpected end of file");
        };
        self.line = t.line;
        self.rest = rest;
        Ok(t)
    }
    pub(super) fn peek(&self) -> &str {
        self.rest.first().map_or("", |t| &t.text)
    }
    pub(super) fn take(&mut self, s: &str) -> bool {
        if self.peek() != s {
            return false;
        }
        self.line = self.rest[0].line;
        self.rest = &self.rest[1..];
        true
    }
    pub(super) fn need(&mut self, s: &str) -> Result<()> {
        if !self.take(s) {
            return self.fail(&format!("expected `{s}`, found `{}`", self.peek()));
        }
        Ok(())
    }
    fn name(&mut self) -> Result<String> {
        if !self.rest.first().is_some_and(Token::is_ident) {
            return self.fail("expected a name");
        }
        Ok(self.next()?.text.clone())
    }
    fn insert<T>(&self, map: &mut BTreeMap<String, T>, key: String, value: T) -> Result<()> {
        if map.contains_key(&key) {
            return Err(Error::at(self.line, format!("duplicate `{key}`")));
        }
        map.insert(key, value);
        Ok(())
    }
    fn resource(&mut self) -> Result<String> {
        let mut r = self.name()?;
        while self.take(".") {
            r.push('.');
            r.push_str(&self.name()?);
        }
        Ok(r)
    }
    fn field(&mut self, key: &str) -> Result<u64> {
        self.need(key)?;
        self.need("(")?;
        let value = self.constant()?;
        self.need(")")?;
        Ok(value)
    }
    fn constant(&mut self) -> Result<u64> {
        self.expr()?
            .eval(&Env::new())
            .map_err(|e| Error::at(self.line, e))
    }
    fn plan(&mut self) -> Result<Plan> {
        self.need("(")?;
        let mut params = Vec::new();
        if !self.take(")") {
            loop {
                let name = self.name()?;
                if params.iter().any(|(n, _)| n == &name) {
                    return self.fail("duplicate parameter");
                }
                self.need(":")?;
                let positive = self.take("Width");
                if !positive {
                    self.need("u64")?;
                }
                params.push((name, positive));
                if self.take(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        self.need("{")?;
        let mut effects = Vec::new();
        let mut names = BTreeSet::new();
        while self.take("let") {
            let name = self.name()?;
            self.need("[")?;
            let count = self.expr()?;
            self.need("]")?;
            self.need("=")?;
            self.need("effect")?;
            let resource = self.resource()?;
            let mut after = Vec::new();
            if self.take("after") {
                loop {
                    let parent = self.name()?;
                    let is_self = parent == name;
                    if !is_self && !names.contains(&parent) {
                        return self.fail(&format!("expected earlier effect, found `{parent}`"));
                    }
                    self.need("[")?;
                    let selection = if self.take("i") {
                        if self.take("-") {
                            let step = self.constant()?;
                            if step != 1 {
                                return self.fail("expected `i - 1`");
                            }
                            Selection::Prev
                        } else {
                            Selection::Same
                        }
                    } else if self.take("*") {
                        Selection::All
                    } else {
                        Selection::One(self.constant()?)
                    };
                    self.need("]")?;
                    if is_self && !matches!(selection, Selection::Prev) {
                        return self.fail(&format!(
                            "expected earlier effect (or same-family `[i - 1]`), found `{parent}`"
                        ));
                    }
                    if !is_self && matches!(selection, Selection::Prev) {
                        return self.fail(&format!(
                            "`[i - 1]` may only name the same effect `{name}`"
                        ));
                    }
                    after.push((parent, selection));
                    if !self.take(",") {
                        break;
                    }
                }
            }
            self.need(";")?;
            if !names.insert(name.clone()) {
                return self.fail("duplicate effect family");
            }
            effects.push(Effect {
                name,
                count,
                resource,
                after,
            });
        }
        let listing = if effects.is_empty() {
            use super::runtime::{Listing, Mode};
            self.need("listing")?;
            let root = self.resource()?;
            self.need(",")?;
            let partition = self.resource()?;
            self.need(";")?;
            let mut mode = if self.take("items") {
                Mode::Items
            } else if self.take("fold") {
                Mode::Fold
            } else if self.take("segments") {
                Mode::Segments
            } else {
                let packed = self.take("packed");
                if !packed {
                    self.need("pages")?;
                }
                self.need("(")?;
                let size = self.constant()?;
                self.need(")")?;
                if size <= u64::from(packed) || size > u32::MAX as u64 {
                    return self.fail("invalid page size or fan-in");
                }
                if packed {
                    Mode::Packed(size as usize)
                } else {
                    Mode::Pages(size as usize)
                }
            };
            let mut stages = vec![self.resource()?];
            while self.take(",") {
                stages.push(self.resource()?);
            }
            self.need(";")?;
            if matches!(mode, Mode::Items) {
                if self.take("pages") {
                    self.need("(")?;
                    let size = self.constant()?;
                    self.need(")")?;
                    if size == 0 || size > u32::MAX as u64 {
                        return self.fail("invalid page size");
                    }
                    mode = Mode::ItemPages(size as usize, stages.len());
                    stages.push(self.resource()?);
                    while self.take(",") {
                        stages.push(self.resource()?);
                    }
                    self.need(";")?;
                } else if self.take("segments") {
                    mode = Mode::ItemSegments(stages.len());
                    stages.push(self.resource()?);
                    while self.take(",") {
                        stages.push(self.resource()?);
                    }
                    self.need(";")?;
                }
            }
            let hold = if self.take("hold") {
                if !mode.supports_hold() {
                    return self.fail("hold requires a plain items listing or a segmented listing");
                }
                let field = |p: &mut Self, key: &str| -> Result<u64> {
                    p.need(key)?;
                    p.need("(")?;
                    let value = p.constant()?;
                    p.need(")")?;
                    Ok(value)
                };
                let limit = field(self, "lane")?;
                self.need("until")?;
                self.need("install")?;
                let hold = super::runtime::Hold {
                    limit,
                    capacity: field(self, "capacity")?,
                    blocked: field(self, "blocked")?,
                    pool: field(self, "pool")?,
                };
                self.need(";")?;
                Some(hold)
            } else {
                None
            };
            Some(Listing {
                root,
                partition,
                mode,
                stages,
                hold,
            })
        } else {
            None
        };
        self.need("schedule")?;
        self.need("work_conserving")?;
        self.need("(")?;
        let width = self.expr()?;
        self.need(")")?;
        self.need(";")?;
        self.need("}")?;
        Ok(Plan {
            params,
            effects,
            listing,
            width,
        })
    }
    /// The quoted reason of `accept uniform: "REASON";` — the same discipline as the
    /// model language's `accept CLAIM: "REASON";`, in quotes and without escapes.
    fn reason(&mut self) -> Result<String> {
        let token = &self.next()?.text;
        let Some(reason) = token.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
            return self.fail(
                "say why the gap is acceptable, in quotes and without escapes: `accept uniform: \"REASON\";`",
            );
        };
        if reason.is_empty() || reason.contains('\\') {
            return self.fail("say why the gap is acceptable, in quotes and without escapes: `accept uniform: \"REASON\";`");
        }
        Ok(reason.to_owned())
    }
    fn claim(&mut self) -> Result<Claim> {
        self.need("over")?;
        let plan = self.name()?;
        self.need("{")?;
        let mut paired = BTreeMap::new();
        while self.take("paired") {
            let child = self.name()?;
            self.need("after")?;
            let parent = self.name()?;
            self.insert(&mut paired, child, parent)?;
            self.need(";")?;
        }
        let mut work = BTreeMap::new();
        let mut resource_depth = BTreeMap::new();
        let mut depth = None;
        let mut accept = None;
        while matches!(self.peek(), "work" | "depth" | "accept") {
            if self.take("accept") {
                if accept.is_some() {
                    return self.fail("duplicate accept");
                }
                self.need("uniform")?;
                self.need(":")?;
                accept = Some(self.reason()?);
                self.need(";")?;
                continue;
            }
            let exact = self.next()?.is("work");
            if !exact && self.take("<=") {
                if depth.is_some() {
                    return self.fail("duplicate depth bound");
                }
                depth = Some(self.expr()?);
            } else {
                self.need("[")?;
                let key = self.resource()?;
                self.need("]")?;
                self.need(if exact { "==" } else { "<=" })?;
                let value = self.expr()?;
                self.insert(
                    if exact {
                        &mut work
                    } else {
                        &mut resource_depth
                    },
                    key,
                    value,
                )?;
            }
            self.need(";")?;
        }
        let Some(depth) = depth else {
            return self.fail("missing depth <= bound");
        };
        for t in ["whenever", "ready", ">", "0", "{", "active", "=="] {
            self.need(t)?;
        }
        let width = if self.take("min") {
            self.need("(")?;
            let width = self.expr()?;
            for t in [",", "ready", ")"] {
                self.need(t)?;
            }
            width
        } else {
            self.expr()?
        };
        self.take(";");
        self.need("}")?;
        self.need("}")?;
        Ok(Claim { plan, paired, work, depth, resource_depth, width, accept })
    }
    fn policy(&mut self) -> Result<Policy> {
        if self.take("=") {
            let mut tags = BTreeSet::new();
            loop {
                let token = &self.next()?.text;
                let Some(tag) = token.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
                    return self.fail("expected quoted policy tag");
                };
                if tag.contains('\\') || !tags.insert(tag.to_owned()) {
                    return self.fail("expected distinct unescaped policy tags");
                }
                if !self.take("or") {
                    return Ok(Policy::Tags(tags));
                }
            }
        }
        self.need("(")?;
        let mut args = BTreeMap::new();
        loop {
            let index = args.len();
            let arg = self.name()?;
            self.insert(&mut args, arg, index)?;
            if !self.take(",") {
                break;
            }
        }
        self.need(")")?;
        self.need("=")?;
        let mut clauses = Vec::new();
        loop {
            let mut terms = Vec::new();
            loop {
                let negated = self.take("!");
                let Some(&index) = args.get(&self.name()?) else {
                    return self.fail("unknown policy argument");
                };
                terms.push((index, negated));
                if !self.take("and") {
                    break;
                }
            }
            clauses.push(terms);
            if !self.take("or") {
                let mut names: Vec<(usize, String)> = args.into_iter().map(|(name, index)| (index, name)).collect();
                names.sort();
                return Ok(Policy::Flags(names.into_iter().map(|(_, name)| name).collect(), clauses));
            }
        }
    }
    fn executor(&mut self, m: &mut Module) -> Result<()> {
        m.executor = self.name()?;
        self.need("{")?;
        while !self.take("}") {
            if self.take("policy") {
                let name = self.name()?;
                if !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                    return self.fail("expected ASCII policy name");
                }
                let policy = self.policy()?;
                self.insert(&mut m.policies, name, policy)?;
            } else if self.take("include") {
                let path = self.next()?.text.trim_matches('"');
                if !path.ends_with(".dg") || !m.files.insert(path.to_string()) {
                    return self.fail("expected a unique .dg path");
                }
            } else if self.take("let") {
                let key = self.name()?;
                self.need("=")?;
                let plan = self.name()?;
                self.need("(")?;
                let mut args = Vec::new();
                if !self.take(")") {
                    loop {
                        args.push(self.constant()?);
                        if self.take(")") {
                            break;
                        }
                        self.need(",")?;
                    }
                }
                self.insert(&mut m.values, key, (plan, args))?;
            } else if self.take("share") {
                if m.share.is_some() {
                    return self.fail("one `share lane` in an executor");
                }
                self.need("lane")?;
                let capacity = self.field("capacity")?;
                let pool = self.field("pool")?;
                if self.take("semaphore") {
                    self.need("(")?;
                    m.semaphore = Some(self.name()?);
                    self.need(")")?;
                }
                m.share = Some(Share { capacity, pool });
            } else if self.take("user") {
                let name = self.name()?;
                let lanes = self.field("lane")?;
                let blocked = self.field("blocked")?;
                self.insert(&mut m.users, name, User { lanes, blocked })?;
            } else if self.take("ensures") {
                let name = self.name()?;
                for t in ["on", "return", "of"] {
                    self.need(t)?;
                }
                let value = self.name()?;
                self.need("{")?;
                self.need("runs")?;
                let runs = self.name()?;
                self.need("}")?;
                if runs == value {
                    return self.fail("a statement cannot run itself inside itself: name another value or user");
                }
                let mut unless = Vec::new();
                while self.take("unless") {
                    self.need("{")?;
                    unless.push(self.cond()?);
                    self.need("}")?;
                }
                self.insert(&mut m.ensures, name, Ensures { value, runs, unless })?;
            } else if self.take("gate") {
                let value = self.name()?;
                self.need("checks")?;
                let claim = self.name()?;
                self.insert(&mut m.gates, value, claim)?;
            } else {
                for t in ["expect", "[", "serial", "]"] {
                    self.need(t)?;
                }
                let value = self.name()?;
                self.need("=>")?;
                self.need("violates")?;
                let claim = self.name()?;
                self.need(".")?;
                self.need("active")?;
                self.insert(&mut m.serial, value, claim)?;
            }
            self.need(";")?;
        }
        Ok(())
    }
    pub(super) fn module(&mut self, m: &mut Module, root: bool) -> Result<()> {
        if self.rest.is_empty() {
            return self.fail("empty plan file");
        }
        while !self.rest.is_empty() {
            if self.take("plan") {
                let key = self.name()?;
                let plan = self.plan()?;
                self.insert(&mut m.plans, key, plan)?;
            } else if self.take("claim") {
                let key = self.name()?;
                let claim = self.claim()?;
                self.insert(&mut m.claims, key, claim)?;
            } else if root && m.executor.is_empty() && self.take("executor") {
                self.executor(m)?;
            } else {
                return self.fail("expected plan, claim or a single root executor");
            }
        }
        Ok(())
    }
}
