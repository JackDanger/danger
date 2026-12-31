use crate::fx::FxHashMap;
use crate::mir::*;
use crate::program::Program;
use std::sync::Arc;

const DESCRIPTION_LIMIT: usize = 160;

pub type Concrete = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Scalar(Ty),
    Array(Concrete, u64),
    Simd(Concrete, u64),
    MaybeUninit(Concrete),
    Const(u64),
    Named(ItemId, Vec<Concrete>),
    Witness(ItemId, Vec<Concrete>),
}

pub type Environment = Arc<Vec<Option<Concrete>>>;

/// The impl that answers for each witness, and what its parameters stand for.
type ImplEnvironments = FxHashMap<Concrete, (ItemId, Environment)>;
/// What the parameters of an item stand for with each list of arguments.
type TypeEnvironments = FxHashMap<(ItemId, Vec<Concrete>), Environment>;

pub struct Terms<'b, 'p> {
    pub program: &'p Program,
    base: Option<&'b Terms<'b, 'p>>,
    base_len: usize,
    nodes: Vec<Node>,
    hashes: Vec<u64>,
    handles: FxHashMap<Node, Concrete>,
    impl_environments: Vec<Option<(ItemId, Environment)>>,
    local_impl_environments: FxHashMap<Concrete, (ItemId, Environment)>,
    type_environments: FxHashMap<(ItemId, Vec<Concrete>), Environment>,
}

fn fnv_mix(mut h: u64, v: u64) -> u64 {
    h ^= v;
    h.wrapping_mul(0x100000001b3)
}

impl<'b, 'p> Terms<'b, 'p> {
    pub fn new(program: &'p Program) -> Self {
        Terms {
            program,
            base: None,
            base_len: 0,
            nodes: Vec::new(),
            hashes: Vec::new(),
            handles: FxHashMap::default(),
            impl_environments: Vec::new(),
            local_impl_environments: FxHashMap::default(),
            type_environments: FxHashMap::default(),
        }
    }

    pub fn fork(&'b self) -> Terms<'b, 'p> {
        Terms {
            program: self.program,
            base: Some(self),
            base_len: self.nodes.len(),
            nodes: Vec::new(),
            hashes: Vec::new(),
            handles: FxHashMap::default(),
            impl_environments: Vec::new(),
            local_impl_environments: FxHashMap::default(),
            type_environments: FxHashMap::default(),
        }
    }

    pub fn base_len(&self) -> usize {
        self.base_len
    }

    pub fn into_local_parts(self) -> (usize, Vec<Node>, ImplEnvironments, TypeEnvironments) {
        (self.base_len, self.nodes, self.local_impl_environments, self.type_environments)
    }

    pub fn merge_cached_envs(
        &mut self,
        base_len: usize,
        impl_envs: ImplEnvironments,
        type_envs: TypeEnvironments,
    ) {
        for (witness, (id, env)) in impl_envs {
            let idx = witness as usize;
            if idx < base_len
                && self.impl_environments.get(idx).is_none_or(Option::is_none)
                && env.iter().all(|slot| slot.is_none_or(|c| (c as usize) < base_len))
            {
                if idx >= self.impl_environments.len() {
                    self.impl_environments.resize(idx + 1, None);
                }
                self.impl_environments[idx] = Some((id, env));
            }
        }
        for (key, env) in type_envs {
            if key.1.iter().all(|&c| (c as usize) < base_len)
                && !self.type_environments.contains_key(&key)
                && env.iter().all(|slot| slot.is_none_or(|c| (c as usize) < base_len))
            {
                self.type_environments.insert(key, env);
            }
        }
    }

    pub fn import_concrete(
        &mut self,
        base_len: usize,
        nodes: &[Node],
        handle: Concrete,
        remap: &mut FxHashMap<Concrete, Concrete>,
    ) -> Concrete {
        if (handle as usize) < base_len {
            return handle;
        }
        if let Some(&mapped) = remap.get(&handle) {
            return mapped;
        }
        let remapped = match &nodes[handle as usize - base_len] {
            Node::Scalar(ty) => Node::Scalar(*ty),
            Node::Array(elem, len) => Node::Array(self.import_concrete(base_len, nodes, *elem, remap), *len),
            Node::Simd(elem, len) => Node::Simd(self.import_concrete(base_len, nodes, *elem, remap), *len),
            Node::MaybeUninit(inner) => Node::MaybeUninit(self.import_concrete(base_len, nodes, *inner, remap)),
            Node::Const(v) => Node::Const(*v),
            Node::Named(id, args) => {
                let mut out = Vec::with_capacity(args.len());
                for &a in args {
                    out.push(self.import_concrete(base_len, nodes, a, remap));
                }
                Node::Named(*id, out)
            }
            Node::Witness(id, args) => {
                let mut out = Vec::with_capacity(args.len());
                for &a in args {
                    out.push(self.import_concrete(base_len, nodes, a, remap));
                }
                Node::Witness(*id, out)
            }
        };
        let mapped = self.intern(remapped);
        remap.insert(handle, mapped);
        mapped
    }

    pub fn intern(&mut self, node: Node) -> Concrete {
        if let Some(base) = self.base
            && let Some(&handle) = base.handles.get(&node)
        {
            return handle;
        }
        if let Some(&handle) = self.handles.get(&node) {
            return handle;
        }
        let h = self.compute_hash(&node);
        let handle = (self.base_len + self.nodes.len()) as Concrete;
        self.nodes.push(node.clone());
        self.hashes.push(h);
        self.handles.insert(node, handle);
        handle
    }

    fn compute_hash(&self, node: &Node) -> u64 {
        let mut h = 0xcbf29ce484222325u64;
        match node {
            Node::Scalar(ty) => {
                h = fnv_mix(h, 1);
                let tag: u64 = match ty {
                    Ty::Unit => 1,
                    Ty::Bool => 2,
                    Ty::Usize => 3,
                    Ty::Isize => 4,
                    Ty::RawPointer => 5,
                    Ty::NonNull => 6,
                    Ty::Int(i) => 10 + (*i as u64),
                    Ty::Float(f) => 40 + (*f as u64),
                    Ty::MaybeNan(f) => 60 + (*f as u64),
                    Ty::Term(t) => 100 + (*t as u64),
                };
                fnv_mix(h, tag)
            }
            Node::Array(elem, len) => fnv_mix(fnv_mix(fnv_mix(h, 2), self.stable_hash(*elem)), *len),
            Node::Simd(elem, len) => fnv_mix(fnv_mix(fnv_mix(h, 3), self.stable_hash(*elem)), *len),
            Node::MaybeUninit(inner) => fnv_mix(fnv_mix(h, 4), self.stable_hash(*inner)),
            Node::Const(v) => fnv_mix(fnv_mix(h, 5), *v),
            Node::Named(id, args) => {
                h = fnv_mix(fnv_mix(h, 6), *id);
                h = fnv_mix(h, args.len() as u64);
                for &a in args {
                    h = fnv_mix(h, self.stable_hash(a));
                }
                h
            }
            Node::Witness(id, args) => {
                h = fnv_mix(fnv_mix(h, 7), *id);
                h = fnv_mix(h, args.len() as u64);
                for &a in args {
                    h = fnv_mix(h, self.stable_hash(a));
                }
                h
            }
        }
    }

    pub fn stable_hash(&self, handle: Concrete) -> u64 {
        let idx = handle as usize;
        if let Some(base) = self.base
            && idx < self.base_len
        {
            return base.hashes[idx];
        }
        self.hashes[idx - self.base_len]
    }

    pub fn node(&self, handle: Concrete) -> &Node {
        let idx = handle as usize;
        if let Some(base) = self.base
            && idx < self.base_len
        {
            return &base.nodes[idx];
        }
        &self.nodes[idx - self.base_len]
    }

    pub fn scalar(&mut self, ty: Ty) -> Concrete {
        assert!(!matches!(ty, Ty::Term(_)));
        self.intern(Node::Scalar(ty))
    }

    pub fn as_const(&self, handle: Concrete) -> Result<u64, String> {
        match self.node(handle) {
            Node::Const(value) => Ok(*value),
            other => Err(format!("{other:?} is not a constant")),
        }
    }

    pub fn as_witness(&self, handle: Concrete) -> Result<(ItemId, Vec<Concrete>), String> {
        match self.node(handle) {
            Node::Witness(id, arguments) => Ok((*id, arguments.clone())),
            other => Err(format!("{other:?} is not a witness")),
        }
    }

    pub fn lookup(&self, environment: &[Option<Concrete>], index: TermIndex) -> Result<Concrete, String> {
        match environment.get(index as usize) {
            Some(Some(value)) => Ok(*value),
            Some(None) => Err(format!("term {index} has no value here")),
            None => Err(format!("term {index} is past the {} terms here", environment.len())),
        }
    }

    pub fn resolve(&mut self, environment: &[Option<Concrete>], ty: Ty) -> Result<Concrete, String> {
        match ty {
            Ty::Term(index) => self.lookup(environment, index),
            scalar => Ok(self.scalar(scalar)),
        }
    }

    pub fn instantiate(&mut self, generics: &Generics, arguments: &[Concrete]) -> Environment {
        let mut values: Vec<Option<Concrete>> = arguments.iter().map(|&a| Some(a)).collect();
        while values.len() < generics.parameter_count as usize {
            values.push(None);
        }
        for term in &generics.terms {
            let value = self.evaluate(&values, term).ok();
            values.push(value);
        }
        Arc::new(values)
    }

    pub fn opened(&mut self, environment: &[Option<Concrete>], witness: Concrete, terms: &[Term]) -> Environment {
        let mut values = environment.to_vec();
        values.push(Some(witness));
        for term in terms {
            let value = self.evaluate(&values, term).ok();
            values.push(value);
        }
        Arc::new(values)
    }

    pub fn impl_of(&self, witness: Concrete) -> Option<(ItemId, usize)> {
        match self.node(witness) {
            Node::Witness(id, arguments) => Some((*id, arguments.len())),
            _ => None,
        }
    }

    pub fn evaluate(&mut self, earlier: &[Option<Concrete>], term: &Term) -> Result<Concrete, String> {
        let node = match term {
            Term::Type(ty) => return self.resolve(earlier, *ty),
            Term::FixedArray(element, length) => Node::Array(self.resolve(earlier, *element)?, *length),
            Term::FixedSimd(lane, count) => Node::Simd(self.resolve(earlier, *lane)?, *count as u64),
            Term::MaybeUninit(inner) => Node::MaybeUninit(self.resolve(earlier, *inner)?),
            Term::Const(number) => Node::Const(*number),
            Term::Array(element, length) => {
                let length = self.lookup(earlier, *length)?;
                Node::Array(self.lookup(earlier, *element)?, self.as_const(length)?)
            }
            Term::Simd(lane, count) => {
                let count = self.lookup(earlier, *count)?;
                Node::Simd(self.lookup(earlier, *lane)?, self.as_const(count)?)
            }
            Term::Named(id, indices) => Node::Named(*id, self.lookup_all(earlier, indices)?),
            Term::Impl(id, indices) => Node::Witness(*id, self.lookup_all(earlier, indices)?),
            Term::Apply(witness, indices) => {
                let (id, mut arguments) = self.as_witness(self.lookup(earlier, *witness)?)?;
                arguments.extend(self.lookup_all(earlier, indices)?);
                Node::Witness(id, arguments)
            }
            Term::Part(witness, index) => {
                let witness = self.lookup(earlier, *witness)?;
                return self.part(witness, *index);
            }
        };
        Ok(self.intern(node))
    }

    fn lookup_all(&self, environment: &[Option<Concrete>], indices: &[TermIndex]) -> Result<Vec<Concrete>, String> {
        indices.iter().map(|&i| self.lookup(environment, i)).collect()
    }

    pub fn impl_environment(&mut self, witness: Concrete) -> Result<(ItemId, Environment), String> {
        let idx = witness as usize;
        if let Some(base) = self.base {
            if let Some(Some((id, environment))) = base.impl_environments.get(idx) {
                return Ok((*id, environment.clone()));
            }
            if let Some((id, environment)) = self.local_impl_environments.get(&witness) {
                return Ok((*id, environment.clone()));
            }
            let (id, arguments) = self.as_witness(witness)?;
            let program = self.program;
            let implementation = program.impls.get(&id).ok_or_else(|| format!("no impl {id:#x}"))?;
            let environment = self.instantiate(&implementation.generics, &arguments);
            self.local_impl_environments.insert(witness, (id, environment.clone()));
            return Ok((id, environment));
        }
        if let Some(Some((id, environment))) = self.impl_environments.get(idx) {
            return Ok((*id, environment.clone()));
        }
        let (id, arguments) = self.as_witness(witness)?;
        let program = self.program;
        let implementation = program.impls.get(&id).ok_or_else(|| format!("no impl {id:#x}"))?;
        let environment = self.instantiate(&implementation.generics, &arguments);
        if idx >= self.impl_environments.len() {
            self.impl_environments.resize(idx + 1, None);
        }
        self.impl_environments[idx] = Some((id, environment.clone()));
        Ok((id, environment))
    }

    pub fn part(&mut self, witness: Concrete, index: u32) -> Result<Concrete, String> {
        let (id, environment) = self.impl_environment(witness)?;
        let program = self.program;
        let parts = &program.impls[&id].parts;
        let term = *parts.get(index as usize).ok_or_else(|| format!("impl {id:#x} has no part {index}"))?;
        self.lookup(&environment, term)
    }

    fn find_impl_for_trait(&mut self, witness: Concrete, trait_id: ItemId, depth: usize) -> Option<(ItemId, Environment)> {
        let (id, environment) = self.impl_environment(witness).ok()?;
        let program = self.program;
        let implementation = program.impls.get(&id)?;
        if implementation.trait_id == trait_id {
            return Some((id, environment));
        }
        if depth == 0 {
            return None;
        }
        for &term in &implementation.parts {
            if let Ok(part_witness) = self.lookup(&environment, term)
                && let Some(found) = self.find_impl_for_trait(part_witness, trait_id, depth - 1)
            {
                return Some(found);
            }
        }
        None
    }

    pub fn reachable_traits(&mut self, witness: Concrete) -> Vec<ItemId> {
        let mut out = Vec::new();
        self.collect_reachable_traits(witness, 8, &mut out);
        out
    }

    fn collect_reachable_traits(&mut self, witness: Concrete, depth: usize, out: &mut Vec<ItemId>) {
        let Ok((id, environment)) = self.impl_environment(witness) else { return };
        let program = self.program;
        let Some(implementation) = program.impls.get(&id) else { return };
        if !out.contains(&implementation.trait_id) {
            out.push(implementation.trait_id);
        }
        if depth == 0 {
            return;
        }
        for &term in &implementation.parts {
            if let Ok(part_witness) = self.lookup(&environment, term) {
                self.collect_reachable_traits(part_witness, depth - 1, out);
            }
        }
    }

    pub fn check_trait(&mut self, witness: Concrete, trait_id: ItemId) -> Result<(), String> {
        if self.find_impl_for_trait(witness, trait_id, 8).is_some() {
            return Ok(());
        }
        let (id, _) = self.impl_environment(witness)?;
        let desc = self.describe(witness);
        Err(format!("impl {id:#x} ({desc}) is not of trait {trait_id:#x}"))
    }

    pub fn method_opt(&mut self, witness: Concrete, trait_id: ItemId, index: u32) -> Option<(ItemId, Vec<Concrete>)> {
        let (id, environment) = self.find_impl_for_trait(witness, trait_id, 8)?;
        let program = self.program;
        let implementation = &program.impls[&id];
        let method = implementation.methods.get(index as usize)?;
        let args = self.lookup_all(&environment, &method.arguments).ok()?;
        Some((method.function, args))
    }

    pub fn method(&mut self, witness: Concrete, trait_id: ItemId, index: u32) -> Result<(ItemId, Vec<Concrete>), String> {
        let (id, environment) = match self.find_impl_for_trait(witness, trait_id, 8) {
            Some(found) => found,
            None => {
                let (id, _) = self.impl_environment(witness)?;
                let desc = self.describe(witness);
                return Err(format!("impl {id:#x} ({desc}) is not of trait {trait_id:#x}"));
            }
        };
        let program = self.program;
        let implementation = &program.impls[&id];
        let method = implementation
            .methods
            .get(index as usize)
            .ok_or_else(|| format!("impl {id:#x} has no method {index}"))?;
        Ok((method.function, self.lookup_all(&environment, &method.arguments)?))
    }

    pub fn type_environment(&mut self, id: ItemId, arguments: &[Concrete]) -> Result<Environment, String> {
        let key = (id, arguments.to_vec());
        if let Some(base) = self.base
            && let Some(environment) = base.type_environments.get(&key)
        {
            return Ok(environment.clone());
        }
        if let Some(environment) = self.type_environments.get(&key) {
            return Ok(environment.clone());
        }
        let program = self.program;
        let (_, definition) = program.types.get(&id).ok_or_else(|| format!("no type {id:#x}"))?;
        let environment = self.instantiate(&definition.generics, arguments);
        self.type_environments.insert(key, environment.clone());
        Ok(environment)
    }

    pub fn describe(&self, handle: Concrete) -> String {
        let mut text = String::new();
        self.describe_into(handle, &mut text);
        text
    }

    fn describe_into(&self, handle: Concrete, text: &mut String) {
        if text.len() >= DESCRIPTION_LIMIT {
            if !text.ends_with('…') {
                text.push('…');
            }
            return;
        }
        match self.node(handle) {
            Node::Scalar(ty) => text.push_str(&format!("{ty:?}")),
            Node::Array(element, length) => {
                text.push('[');
                self.describe_into(*element, text);
                text.push_str(&format!("; {length}]"));
            }
            Node::Simd(lane, count) => {
                text.push_str("simd<");
                self.describe_into(*lane, text);
                text.push_str(&format!(", {count}>"));
            }
            Node::MaybeUninit(inner) => {
                text.push_str("MaybeUninit<");
                self.describe_into(*inner, text);
                text.push('>');
            }
            Node::Const(value) => text.push_str(&value.to_string()),
            Node::Named(id, arguments) | Node::Witness(id, arguments) => {
                let name = self
                    .program
                    .types
                    .get(id)
                    .map(|(name, _)| name.as_str())
                    .or_else(|| self.program.impl_names.get(id).map(String::as_str));
                match name {
                    Some(name) => text.push_str(name),
                    None => text.push_str(&format!("{id:#x}")),
                }
                if !arguments.is_empty() {
                    text.push('<');
                    for (index, &argument) in arguments.iter().enumerate() {
                        if index > 0 {
                            text.push_str(", ");
                        }
                        self.describe_into(argument, text);
                    }
                    text.push('>');
                }
            }
        }
    }
}
