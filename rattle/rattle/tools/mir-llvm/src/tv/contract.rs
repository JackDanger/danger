//! Identify concrete MIR items before enabling any proof-derived optimization.
//! Only explicit parameter contracts constrain the domain. Format 2 carries
//! mandatory MIR digests. Format 1 supplies claims to validate against this
//! MIR. Neither format is trusted to imply the correctness of a lowering.
use super::sym::{Bv, Param, Sig};
use crate::mir::{self, Entry, Function, IntTy, ItemId, Ty};
use crate::program::{Program, item_id};
use crate::proofs::{FnProofFacts, IntRange, ParamFact, ProofFacts, ProvedAtomicOrder};
use std::collections::{BTreeMap, BTreeSet};

// Each record is one disjunction. Records are conjoined. They affect
// validation only and can never introduce assumptions into the emitter.
type Clause = Vec<[String; 3]>;

#[derive(Debug)]
pub(super) struct Spec {
    pub id: ItemId,
    pub sig: Sig,
    pub path: String,
    pub facts: FnProofFacts,
    pub comparisons: Vec<Clause>,
}

pub(super) struct Contracts {
    pub specs: BTreeMap<ItemId, Spec>,
    pub lowering: ProofFacts,
}

fn integer(ty: Ty) -> Result<(u32, bool), String> {
    match ty {
        Ty::Int(i) if i.bits() <= 64 => Ok((i.bits(), i.signed())),
        Ty::Bool => Ok((1, false)),
        Ty::Usize => Ok((64, false)),
        Ty::Isize => Ok((64, true)),
        _ => Err(format!("unsupported native scalar {ty:?}")),
    }
}

fn signature(program: &Program, name: &str, f: &Function) -> Result<Sig, String> {
    if !matches!(f.entry, Entry::Start) || f.generics.parameter_count != 0 {
        return Err(format!("TV requires a concrete function: {name}"));
    }
    let (ret, signed) = if f.result == Ty::Unit {
        (0, false)
    } else {
        integer(f.result)?
    };
    let mut params = Vec::new();
    let get = |i: u32| f.generics.terms.get(i as usize);
    for &ty in &f.parameters {
        if let Ty::Term(t) = ty {
            let Some(mir::Term::Named(id, elem)) = get(t) else {
                return Err("unknown parameter term".into());
            };
            let (path, def) = program.types.get(id).ok_or("missing slice layout")?;
            let writable = match path.as_str() {
                "core::slice::RefSlice" => false,
                "core::slice::MutSlice" => true,
                _ => return Err(format!("unsupported parameter {path}")),
            };
            if elem.len() != 1
                || get(elem[0]) != Some(&mir::Term::Type(Ty::Int(IntTy::U8)))
                || def.variants != [vec![Ty::NonNull, Ty::Usize]]
            {
                return Err("expected a byte slice".into());
            }
            params.push(Param::Ptr {
                len: params.len() + 1,
                writable,
            });
            params.push(Param::Int {
                bits: 64,
                signed: false,
            });
        } else {
            let (bits, signed) = integer(ty)?;
            params.push(Param::Int { bits, signed });
        }
    }
    Ok(Sig {
        name: name.into(),
        params,
        ret,
        signed,
    })
}

fn endpoints(w: u32, signed: bool) -> (i128, i128) {
    let min = if signed { -(1i128 << (w - 1)) } else { 0 };
    let max = if signed {
        (1i128 << (w - 1)) - 1
    } else {
        (1i128 << w) - 1
    };
    (min, max)
}

fn range(x: &Bv, r: IntRange, signed: bool) -> Result<Bv, String> {
    let w = x.bits();
    let (min, max) = endpoints(w, signed);
    if signed != r.signed || r.lo < min || r.hi_incl > max || r.lo > r.hi_incl {
        return Err(format!("ill-typed i{w} proof range {r:?}"));
    }
    let lo = Bv::lit(w, r.lo as u128);
    let hi = Bv::lit(w, r.hi_incl as u128);
    Ok(if signed {
        x.sge(&lo).and(&x.sle(&hi))
    } else {
        x.uge(&lo).and(&x.ule(&hi))
    })
}

impl Spec {
    // Indices in proof facts name MIR arguments, before a slice expands
    // into two ABI words. The length is accessible only via an explicit
    // projection. A pointer can never be treated as an integer premise.
    fn slot(&self, index: usize) -> Result<usize, String> {
        let mut slot = 0;
        for _ in 0..index {
            slot += match self.sig.params.get(slot).ok_or("invalid proof argument")? {
                Param::Int { .. } => 1,
                Param::Ptr { .. } => 2,
            };
        }
        Ok(slot)
    }

    fn projection(&self, operand: &str) -> Result<(usize, bool), String> {
        let slot = self.slot(parameter_slot(
            operand
                .strip_prefix("arg")
                .or_else(|| operand.strip_prefix("len"))
                .ok_or("invalid TV projection")?,
        )?)?;
        match (operand.starts_with("len"), self.sig.params.get(slot)) {
            (true, Some(Param::Ptr { len, .. })) => Ok((*len, false)),
            (false, Some(Param::Int { bits, signed })) if *bits > 1 => Ok((slot, *signed)),
            _ => Err(format!("invalid projection {operand} on {}", self.path)),
        }
    }

    fn comparison(&self, args: &[Bv], [left, op, right]: &[String; 3]) -> Result<Bv, String> {
        let (slot, signed) = self.projection(left)?;
        let x = &args[slot];
        let y = if let Some(k) = right.strip_prefix("const") {
            // Check the mathematical value before conversion. Truncating
            // an out-of-range premise would silently narrow the domain.
            let n = k.parse::<i128>().map_err(|_| "invalid TV constant")?;
            let (min, max) = endpoints(x.bits(), signed);
            if !(min..=max).contains(&n) || n.to_string() != k {
                return Err(format!("invalid TV constant {k} for {left}"));
            }
            Bv::lit(x.bits(), n as u128)
        } else {
            let (slot, other_signed) = self.projection(right)?;
            if args[slot].bits() != x.bits() || signed != other_signed {
                return Err("incompatible types in TV comparison".into());
            }
            args[slot].clone()
        };
        Ok(match (op.as_str(), signed) {
            ("==", _) => x.eqv(&y),
            ("!=", _) => x.ne(&y),
            ("<", false) => x.ult(&y),
            ("<", true) => x.slt(&y),
            ("<=", false) => x.ule(&y),
            ("<=", true) => x.sle(&y),
            (">", false) => x.ugt(&y),
            (">", true) => x.sgt(&y),
            (">=", false) => x.uge(&y),
            (">=", true) => x.sge(&y),
            _ => return Err(format!("invalid TV comparison {op}")),
        })
    }

    pub fn domain(&self, args: &[Bv]) -> Result<Bv, String> {
        if args.len() != self.sig.params.len()
            || args
                .iter()
                .zip(&self.sig.params)
                .any(|(a, p)| a.bits() != p.bits())
        {
            return Err(format!("argument mismatch calling {}", self.path));
        }
        let mut valid = self.sig.valid(args);
        for &(index, fact) in &self.facts.param_facts {
            let slot = self.slot(index)?;
            let Some(Param::Int { bits, signed }) = self.sig.params.get(slot) else {
                return Err(format!(
                    "expected scalar parameter {index} of {}",
                    self.path
                ));
            };
            let x = &args[slot];
            let zero = Bv::lit(*bits, 0);
            let condition = match fact {
                ParamFact::Range(r) => range(x, r, *signed)?,
                ParamFact::NonZero => x.ne(&zero),
                ParamFact::Pow2 => x
                    .ne(&zero)
                    .and(&x.and(&x.sub(&Bv::lit(*bits, 1))).eqv(&zero)),
            };
            valid = valid.and(&condition);
        }
        for clause in &self.comparisons {
            let (first, rest) = clause.split_first().ok_or("empty TV clause")?;
            let mut alternatives = self.comparison(args, first)?;
            for comparison in rest {
                alternatives = alternatives.or(&self.comparison(args, comparison)?);
            }
            valid = valid.and(&alternatives);
        }
        Ok(valid)
    }

    /// A proposed witness to the precondition, checked by reduction in
    /// AnTT. The actual SMT query must independently be satisfiable. Slices
    /// use non-null aligned addresses and length zero, even if exclusive.
    pub fn sample(&self) -> Vec<u128> {
        let mut sample = vec![0; self.sig.params.len()];
        let mut slot = 0;
        let mut param = 0;
        while let Some(ty) = self.sig.params.get(slot) {
            match ty {
                Param::Ptr { .. } => {
                    sample[slot] = 1;
                    slot += 2;
                }
                Param::Int { bits, signed } => {
                    let facts: Vec<_> = self
                        .facts
                        .param_facts
                        .iter()
                        .filter_map(|&(i, f)| (i == param).then_some(f))
                        .collect();
                    let mask = (1u128 << bits) - 1;
                    // A nonempty scalar domain either includes zero, a
                    // signed power of two as a bit pattern, or a range end.
                    let endpoints = facts.iter().flat_map(|f| match f {
                        ParamFact::Range(r) => [r.lo as u128 & mask, r.hi_incl as u128 & mask],
                        _ => [0, 1],
                    });
                    let candidates = std::iter::once(0)
                        .chain((0..*bits).map(|i| 1u128 << i))
                        .chain(endpoints);
                    sample[slot] = candidates
                        .into_iter()
                        .find(|&v| {
                            let value = if *signed && v > (mask >> 1) {
                                v as i128 - (1i128 << bits)
                            } else {
                                v as i128
                            };
                            facts.iter().all(|f| match f {
                                ParamFact::NonZero => v != 0,
                                ParamFact::Pow2 => v.is_power_of_two(),
                                ParamFact::Range(r) => (r.lo..=r.hi_incl).contains(&value),
                            })
                        })
                        .unwrap_or(0);
                    slot += 1;
                }
            }
            param += 1;
        }
        sample
    }

    pub fn post(&self, value: &Bv) -> Result<Bv, String> {
        if value.bits() != self.sig.observation_bits() {
            return Err(format!("return width of {}", self.path));
        }
        if self.sig.ret == 0 {
            if self.facts.ret_range.is_some() {
                return Err("return range on a unit function".into());
            }
            return Ok(value.not());
        }
        self.facts
            .ret_range
            .map_or(Ok(Bv::bool(true)), |r| range(value, r, self.sig.signed))
    }
}

pub(super) fn identifier(s: &str) -> bool {
    s.as_bytes()
        .first()
        .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

// A bare order claim cannot justify inter-thread synchronization. Admit
// only a leaf whose sole memory input is one exclusively borrowed slice.
// Its body cannot communicate, acquire another reference or let a pointer
// escape. The MIR and IR interpreters still prove each access against
// that same allocation, including the loaded value and final memory.
pub(super) fn private_atomics(
    sig: &Sig,
    body: &[mir::Statement],
    order: ProvedAtomicOrder,
) -> Result<(), String> {
    use mir::{Intrinsic, Ordering, Rvalue, Statement as S};
    fn visit(body: &[S], seen: &mut bool) -> Result<(), String> {
        for s in body {
            match s {
                S::Assign(
                    _,
                    Rvalue::Intrinsic(
                        Intrinsic::AtomicLoad(Ordering::AcquireRelease, Ty::Int(IntTy::U8))
                        | Intrinsic::AtomicStore(Ordering::AcquireRelease, Ty::Int(IntTy::U8)),
                        _,
                    ),
                ) => *seen = true,
                S::Assign(_, Rvalue::Intrinsic(Intrinsic::Wide(..), _)) => (),
                S::Assign(
                    _,
                    Rvalue::Intrinsic(..) | Rvalue::StaticPointer(..) | Rvalue::FunctionPointer(..),
                ) => {
                    return Err(
                        "unsupported intrinsic or global in exclusive atomic function".into(),
                    );
                }
                S::Assign(..)
                | S::Store(..)
                | S::Return(..)
                | S::Exit(..)
                | S::Unreachable
                | S::Abort(..) => (),
                S::Block(inner) | S::Loop(inner) => visit(inner, seen)?,
                S::Cond(_, yes, no) => {
                    visit(yes, seen)?;
                    visit(no, seen)?;
                }
                S::Switch(_, arms, other) => {
                    for a in arms {
                        visit(&a.body, seen)?;
                    }
                    visit(other, seen)?;
                }
                _ => return Err("exclusive atomic function must be a closed leaf".into()),
            }
        }
        Ok(())
    }
    if order != ProvedAtomicOrder::Monotonic
        || sig
            .params
            .iter()
            .filter_map(|p| match p {
                Param::Ptr { writable, .. } => Some(*writable),
                _ => None,
            })
            .ne([true])
    {
        return Err(
            "atomic weakening requires a separate concurrency proof outside one exclusive slice"
                .into(),
        );
    }
    let mut seen = false;
    visit(body, &mut seen)?;
    if !seen {
        return Err("atomic order claim without a supported atomic access".into());
    }
    Ok(())
}

fn parameter_slot(text: &str) -> Result<usize, String> {
    let slot = text
        .parse::<usize>()
        .map_err(|_| format!("invalid TV parameter index: {text}"))?;
    if slot.to_string() != text {
        return Err(format!("noncanonical TV parameter index: {text}"));
    }
    Ok(slot)
}

#[derive(Default)]
struct Claims {
    requires_binding: Option<bool>,
    digest: Option<String>,
    records: String,
    comparisons: BTreeSet<Clause>,
    fields: BTreeSet<(String, Option<usize>)>,
}

impl Claims {
    // A fresh TV run can start from format 1 summaries. Pin the speculative
    // lowering to the unique decoded function before it enters the emitter.
    // This is not a proof of the summaries. The original, unmodified file
    // remains in the receipt and validation must still prove every link.
    fn bound(&self, path: &str, f: &Function) -> String {
        let digest = self
            .digest
            .clone()
            .unwrap_or_else(|| ProofFacts::function_mir_sha256(f));
        format!(
            "format 2\nbind {path} mir_sha256 {digest}\n{}",
            self.records
        )
    }
}

fn read_claims(
    file: &str,
    text: &str,
    krate: &str,
    groups: &mut BTreeMap<String, Claims>,
) -> Result<(), String> {
    let mut records = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'));
    let Some(header @ ("format 1" | "format 2")) = records.next() else {
        return Err(format!("{file}: expected format 1 or format 2 header"));
    };
    let bound = header == "format 2";
    let mut ordinary = format!("{header}\n");
    let mut bindings = BTreeSet::new();
    let mut comparisons = BTreeSet::new();
    let mut entries = Vec::new();
    for line in records {
        let fields = line.split_whitespace().collect::<Vec<_>>();
        let [kind, target, ..] = fields.as_slice() else {
            return Err(format!("{file}: malformed proof fact {line}"));
        };
        match *kind {
            "tv_compare" => {
                // The ordinary parser does not know about TV-only premises.
                // Explicitly require their exact spelling to be bound in
                // the same document, even if no ordinary fact names them.
                comparisons.insert(*target);
            }
            _ => {
                if *kind == "bind" && !bindings.insert(*target) {
                    return Err(format!("{file}: repeated mir_sha256 bind for {target}"));
                }
                ordinary.push_str(line);
                ordinary.push('\n');
            }
        }
        entries.push((line, fields));
    }
    // Validate ordinary arity, ranges and all format 2 bindings *before*
    // regrouping. A second file must not complete an unbound document.
    ProofFacts::default().add(file, &ordinary)?;
    if bound && let Some(missing) = comparisons.difference(&bindings).next() {
        return Err(format!(
            "{file}: TV comparison for {missing} is not bound to a mir_sha256 digest"
        ));
    }
    for (line, fields) in entries {
        let kind = fields[0];
        let name = fields[1]
            .strip_prefix(&format!("{krate}::"))
            .unwrap_or(fields[1]);
        if !identifier(name) {
            return Err(format!("unbound TV fact: {line}"));
        }
        let group = groups.entry(name.to_owned()).or_default();
        if *group.requires_binding.get_or_insert(bound) != bound {
            return Err(format!("{file}: mixed proof fact formats for {name}"));
        }
        if kind == "bind" {
            let digest = fields[3].to_ascii_lowercase();
            if group.digest.as_ref().is_some_and(|d| *d != digest) {
                return Err(format!("{file}: conflicting mir_sha256 bind for {name}"));
            }
            group.digest = Some(digest);
        } else if kind == "tv_compare" {
            let terms = &fields[2..];
            if terms.len() % 4 != 3 || terms.len() >= 4 * 64 {
                return Err(format!("{file}: malformed or oversized TV clause"));
            }
            let mut clause = Clause::new();
            for term in terms.chunks(4) {
                if let [left, op, right] | [left, op, right, "||"] = term {
                    clause.push([(*left).into(), (*op).into(), (*right).into()]);
                } else {
                    return Err(format!("{file}: expected || between TV alternatives"));
                }
            }
            if !group.comparisons.insert(clause) {
                return Err(format!("invalid or repeated TV comparison: {line}"));
            }
        } else {
            let slot = if kind.starts_with("param_") {
                Some(parameter_slot(fields[2])?)
            } else {
                None
            };
            if !group.fields.insert((kind.to_owned(), slot)) {
                return Err(format!("repeated TV fact: {line}"));
            }
            group.records.push_str(&format!(
                "{kind} {krate}::{name} {}\n",
                fields[2..].join(" ")
            ));
        }
    }
    Ok(())
}

impl Contracts {
    pub fn load(
        program: &Program,
        krate: &str,
        files: &[String],
        selected: &[String],
    ) -> Result<Self, String> {
        if !identifier(krate) {
            return Err("invalid TV crate name".into());
        }
        let mut lowering = ProofFacts::default();
        let mut groups = BTreeMap::new();
        for file in files {
            let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
            read_claims(file, &text, krate, &mut groups)?;
        }
        if !selected.is_empty() {
            let mut chosen = BTreeMap::new();
            for name in selected {
                let plain = name.strip_prefix(&format!("{krate}::")).unwrap_or(name);
                if !identifier(plain)
                    || chosen
                        .insert(plain.to_owned(), groups.remove(plain).unwrap_or_default())
                        .is_some()
                {
                    return Err(format!("invalid or duplicate TV export {name}"));
                }
            }
            groups = chosen;
        } else if files.is_empty() {
            for (path, _) in program.functions.values() {
                if let Some(name) = path.strip_prefix(&format!("{krate}::")) {
                    if !identifier(name) {
                        return Err(format!("unhandled TV function {path}"));
                    }
                    groups.entry(name.into()).or_default();
                }
            }
        }
        if groups.is_empty() {
            return Err("no functions selected for translation validation".into());
        }
        let mut specs = BTreeMap::new();
        for (name, group) in groups {
            let id = item_id(&[krate, &name]);
            let path = format!("{krate}::{name}");
            let Some((actual, f)) = program.functions.get(&id) else {
                return Err(format!("missing MIR for {path}"));
            };
            if actual != &path
                || program
                    .functions
                    .values()
                    .filter(|(n, _)| n == &path)
                    .count()
                    != 1
            {
                return Err(format!("ambiguous MIR function {path}"));
            }
            let sig = signature(program, &name, f)?;
            let mut parsed = ProofFacts::default();
            let text = group.bound(&path, f);
            parsed.add(&path, &text)?;
            // Check even domain-only and bind-only selections. The emitter
            // never receives those groups, so verify_program cannot see them.
            let facts = parsed
                .lookup_for_function(id, &path, f)?
                .ok_or_else(|| format!("missing TV binding for {path}"))?
                .clone();
            // A public function may have a precondition but unverified
            // callers. Parameter-only groups specify the domain of this
            // validation. Preserve the ordinary emission path in that case.
            if let Some(order) = facts.atomic_order {
                private_atomics(&sig, &f.body, order)?;
            }
            if facts.no_overflow
                || facts.unreachable_trap
                || facts.ret_range.is_some()
                || facts.atomic_order.is_some()
            {
                lowering.add(&path, &text)?;
            }
            let spec = Spec {
                id,
                sig,
                path,
                facts,
                comparisons: group.comparisons.into_iter().collect(),
            };
            spec.domain(&spec.sig.args())?;
            spec.post(&Bv::lit(spec.sig.observation_bits(), 0))?;
            specs.insert(id, spec);
        }
        Ok(Self { specs, lowering })
    }

    /// The ordinary emitter discovers no-argument library roots through a
    /// HashMap. A second, user-defined root can change function order and
    /// therefore the object and its receipts between identical executions.
    /// Give the emitter a namespace containing one uncalled root. Its list
    /// of references visits *all* selected functions in stable ItemId order.
    pub fn root(&self, program: &mut Program, krate: &str) -> Result<String, String> {
        use mir::{FunctionRef, Operand, Rvalue, Statement};
        let namespace = format!("{krate}::__danger_tv_roots");
        let prefix = format!("{namespace}::");
        let id = item_id(&[krate, "__danger_tv_roots", "list"]);
        if program.functions.contains_key(&id)
            || program
                .functions
                .values()
                .any(|(path, _)| path == &namespace || path.starts_with(&prefix))
        {
            return Err("reserved TV root name".into());
        }
        let mut body: Vec<_> = self
            .specs
            .keys()
            .map(|&id| {
                Statement::Assign(
                    0,
                    Rvalue::FunctionPointer(FunctionRef::Function(id, Vec::new())),
                )
            })
            .collect();
        body.push(Statement::Return(Operand::Constant(Ty::Unit, 0)));
        program.functions.insert(
            id,
            (
                format!("{namespace}::list"),
                Function {
                    generics: Default::default(),
                    parameters: Vec::new(),
                    result: Ty::Unit,
                    variables: vec![Ty::NonNull],
                    entry: Entry::Start,
                    body,
                },
            ),
        );
        Ok(namespace)
    }
}

#[cfg(test)]
mod tests {
    use super::parameter_slot;

    #[test]
    fn document_local_bindings_cover_tv_only_premises() {
        let digest = "a".repeat(64);
        let mut groups = std::collections::BTreeMap::new();
        let mut add = |doc: &str| super::read_claims("test", doc, "app", &mut groups);
        add(&format!(
            "format 2\nbind f mir_sha256 {digest}\ntv_compare f arg0 < arg1\n"
        ))
        .unwrap();
        for invalid in [
            "format 2\ntv_compare f arg1 > arg0".to_owned(),
            "format 2\nno_overflow f".to_owned(),
            "format 1\nparam_nonzero f 0".to_owned(),
            format!("format 2\nbind app::f mir_sha256 {digest}\ntv_compare f arg1 > arg0"),
            format!("format 2\nbind f mir_sha256 {digest}\nbind f mir_sha256 {digest}"),
            format!("format 2\nbind app::f mir_sha256 {}", "b".repeat(64)),
        ] {
            assert!(add(&invalid).is_err(), "{invalid}");
        }
        add(&format!(
            "format 2\nbind app::f mir_sha256 {digest}\nno_overflow app::f"
        ))
        .unwrap();
        assert_eq!(groups.len(), 1);
        assert_eq!(groups["f"].records, "no_overflow app::f \n");
    }

    #[test]
    fn constants_must_fit_the_compared_abi_word_before_conversion() {
        use super::*;
        let spec = Spec {
            id: 1,
            path: "m::f".into(),
            sig: Sig {
                name: "f".into(),
                params: vec![
                    Param::Int {
                        bits: 8,
                        signed: true,
                    },
                    Param::Int {
                        bits: 8,
                        signed: false,
                    },
                    Param::Ptr {
                        len: 3,
                        writable: false,
                    },
                    Param::Int {
                        bits: 64,
                        signed: false,
                    },
                ],
                ret: 8,
                signed: false,
            },
            facts: FnProofFacts::default(),
            comparisons: vec![],
        };
        let args = spec.sig.args();
        let compare = |left: &str, k: &str| {
            spec.comparison(&args, &[left.to_owned(), "!=".into(), format!("const{k}")])
        };
        assert_eq!(compare("arg0", "-1").unwrap(), args[0].ne(&Bv::lit(8, 255)));
        assert_eq!(
            compare("arg1", "255").unwrap(),
            args[1].ne(&Bv::lit(8, 255))
        );
        assert_eq!(compare("len2", "0").unwrap(), args[3].ne(&Bv::lit(64, 0)));
        for (operand, value) in [
            ("arg0", "-129"),
            ("arg0", "128"),
            ("arg0", "-0"),
            ("arg0", "+1"),
            ("arg1", "-1"),
            ("arg1", "256"),
            ("arg1", "01"),
            ("arg2", "0"),
            ("len2", "-1"),
            ("len2", "18446744073709551616"),
        ] {
            assert!(compare(operand, value).is_err(), "{operand} {value}");
        }
    }

    #[test]
    fn alternatives_must_be_well_formed_bound_and_nonempty() {
        let digest = "b".repeat(64);
        let pair = "arg0 != const-2147483648 || arg1 != const-1";
        let read = |header: &str, terms: &str| {
            let mut groups = std::collections::BTreeMap::new();
            super::read_claims(
                "test",
                &format!("{header}\ntv_compare f {terms}\n"),
                "app",
                &mut groups,
            )?;
            Ok::<_, String>(groups)
        };
        let bound = format!("format 2\nbind f mir_sha256 {digest}");
        let doc = read(&bound, pair).unwrap();
        assert!(doc["f"].records.is_empty());
        assert_eq!(doc["f"].comparisons.first().unwrap().len(), 2);
        assert!(read("format 2", pair).is_err());
        let limit = vec!["arg0 != const0"; 64].join(" || ");
        read("format 1", &limit).unwrap();
        for invalid in [
            "",
            "arg0",
            "arg0 != const0 ||",
            "|| arg1 < const3",
            "arg0 != const0 && arg1 != const1",
            "arg0 != const0 || arg1 !=",
            &format!("{limit} || arg1 != const1"),
        ] {
            assert!(read(&bound, invalid).is_err(), "{invalid}");
        }
    }

    #[test]
    fn rejects_alternate_spellings_of_the_same_parameter() {
        assert_eq!(parameter_slot("0"), Ok(0));
        assert_eq!(parameter_slot("17"), Ok(17));
        for alias in ["00", "017", "+0", "+17"] {
            assert!(parameter_slot(alias).is_err(), "{alias}");
        }
    }
}
