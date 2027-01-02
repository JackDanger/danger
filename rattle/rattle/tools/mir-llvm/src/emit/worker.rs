use super::*;
use std::collections::HashSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

pub(super) enum OrderedEvent {
    Instance(ItemId, Vec<Concrete>, u32, String),
    Table(Concrete),
    Static(ItemId),
    Dispatcher(DispatchKey, String),
    ThreadLocal(usize, ItemId),
    LoopMeta(usize, u32),
    Failure(String),
    Fallback(IntrinsicFallback),
}

struct WorkerOutput {
    base_terms_len: usize,
    local_nodes: Vec<Node>,
    impl_envs: FxHashMap<Concrete, (ItemId, Environment)>,
    type_envs: FxHashMap<(ItemId, Vec<Concrete>), Environment>,
    emitted: Vec<(usize, String)>,
    events: Vec<(usize, u32, OrderedEvent)>,
    openers_seen: Vec<(usize, usize)>,
    declarations: FxHashSet<String>,
    declared_aborts: FxHashSet<String>,
    part_queries: FxHashSet<(u32, bool)>,
    part_tables: FxHashSet<u32>,
    opened_traits: FxHashSet<ItemId>,
    extern_symbols: FxHashSet<String>,
    extern_globals: FxHashSet<String>,
    wants: FxHashMap<ItemId, bool>,
    witness_requirements: FxHashMap<ItemId, Vec<WitnessRequirement>>,
    linear_has_drop: FxHashMap<ItemId, bool>,
    local_layouts: FxHashMap<Concrete, Arc<Layout>>,
    frozen: FxHashMap<Concrete, u8>,
    linear_of_type: FxHashMap<Concrete, bool>,
    base_sigs: Vec<(usize, Arc<Signature>)>,
}

pub(super) struct Worker<'b, 'p> {
    pub(super) base: &'b Module<'p>,
    pub(super) program: &'p Program,
    pub(super) target: Target,
    pub(super) machine: Machine,
    pub(super) alias_attributes: bool,
    pub(super) features: &'b Features,
    pub(super) hints: &'b Hints,
    pub(super) sections: &'b Sections,
    pub(super) proof_facts: &'b ProofFacts,
    pub(super) foreign: &'b Option<Foreign>,
    pub(super) unwind: &'b Option<Facts>,
    pub(super) terms: Terms<'b, 'p>,
    pub(super) layouts: Layouts<'b>,
    base_terms_len: usize,
    base_instance_len: usize,
    frozen: FxHashMap<Concrete, u8>,
    linear_of_type: FxHashMap<Concrete, bool>,
    linear_has_drop: FxHashMap<ItemId, bool>,
    wants: FxHashMap<ItemId, bool>,
    witness_requirements: FxHashMap<ItemId, Vec<WitnessRequirement>>,
    local_instances: FxHashMap<(ItemId, Vec<Concrete>, u32), InstanceId>,
    local_instance_list: Vec<(ItemId, Vec<Concrete>, u32)>,
    local_instance_names: Vec<String>,
    local_instance_signatures: FxHashMap<usize, Arc<Signature>>,
    local_tables: FxHashMap<Concrete, String>,
    local_identity_tables: FxHashMap<Concrete, String>,
    local_statics: FxHashSet<ItemId>,
    local_dispatchers: FxHashMap<DispatchKey, String>,
    emitted: Vec<(usize, String)>,
    events: Vec<(usize, u32, OrderedEvent)>,
    openers_seen: Vec<(usize, usize)>,
    declarations: FxHashSet<String>,
    declared_aborts: FxHashSet<String>,
    part_queries: FxHashSet<(u32, bool)>,
    part_tables: FxHashSet<u32>,
    opened_traits: FxHashSet<ItemId>,
    extern_symbols: FxHashSet<String>,
    extern_globals: FxHashSet<String>,
    wave_pos: usize,
    seq: u32,
    local_loop_meta: u32,
}

impl<'b, 'p> Worker<'b, 'p> {
    pub(super) fn new(base: &'b Module<'p>) -> Self {
        let terms = base.terms.fork();
        let base_terms_len = terms.base_len();
        Worker {
            base,
            program: base.program,
            target: base.target,
            machine: base.machine,
            alias_attributes: base.alias_attributes,
            features: &base.features,
            hints: &base.hints,
            sections: &base.sections,
            proof_facts: &base.proof_facts,
            foreign: &base.foreign,
            unwind: &base.unwind,
            terms,
            layouts: base.layouts.fork(),
            base_terms_len,
            base_instance_len: base.instance_list.len(),
            frozen: FxHashMap::default(),
            linear_of_type: FxHashMap::default(),
            linear_has_drop: FxHashMap::default(),
            wants: FxHashMap::default(),
            witness_requirements: FxHashMap::default(),
            local_instances: FxHashMap::default(),
            local_instance_list: Vec::new(),
            local_instance_names: Vec::new(),
            local_instance_signatures: FxHashMap::default(),
            local_tables: FxHashMap::default(),
            local_identity_tables: FxHashMap::default(),
            local_statics: FxHashSet::default(),
            local_dispatchers: FxHashMap::default(),
            emitted: Vec::new(),
            events: Vec::new(),
            openers_seen: Vec::new(),
            declarations: FxHashSet::default(),
            declared_aborts: FxHashSet::default(),
            part_queries: FxHashSet::default(),
            part_tables: FxHashSet::default(),
            opened_traits: FxHashSet::default(),
            extern_symbols: FxHashSet::default(),
            extern_globals: FxHashSet::default(),
            wave_pos: 0,
            seq: 0,
            local_loop_meta: 0,
        }
    }

    fn push_event(&mut self, event: OrderedEvent) {
        let seq = self.seq;
        self.seq = self.seq.wrapping_add(1);
        self.events.push((self.wave_pos, seq, event));
    }

    pub(super) fn emit_instance(&mut self, wave_pos: usize, instance: InstanceId, feature_set: u32) {
        self.wave_pos = wave_pos;
        self.seq = 0;
        let (id, arguments) = self.base.instance_list[instance.0].clone();
        let name = self.base.instance_names[instance.0].clone();
        let result = self.instance_text(instance, id, &arguments, &name, feature_set);
        let text = match result {
            Ok(text) => text,
            Err(error) => {
                let label = self.program.functions.get(&id).map(|(n, _)| n.clone()).unwrap_or(format!("{id:#x}"));
                self.push_event(OrderedEvent::Failure(format!("{label}: {error}")));
                self.stub_text(id, &arguments, &name).unwrap_or_default()
            }
        };
        self.emitted.push((wave_pos, text));
    }

    pub(super) fn layout(&mut self, ty: Concrete) -> Result<Arc<Layout>> {
        self.layouts.of(&mut self.terms, ty)
    }

    pub(super) fn declare(&mut self, line: &str) {
        if !self.base.declarations.contains(line) && !self.declarations.contains(line) {
            self.declarations.insert(line.to_string());
        }
    }

    pub(super) fn declare_abort(&mut self, routine: &str) {
        if !self.base.declared_aborts.contains(routine) && !self.declared_aborts.contains(routine) {
            self.declared_aborts.insert(routine.to_string());
            self.declare(&format!("declare void {routine}() cold noreturn nounwind"));
        }
    }

    pub(super) fn definition_suffix(&mut self, attributes: &str) -> String {
        if self.unwind.is_some() {
            self.declare("declare i32 @rattle_personality(...)");
            format!("{attributes}#{FUNCTION_ATTRIBUTES} personality ptr @rattle_personality")
        } else {
            format!("{attributes}#{FUNCTION_ATTRIBUTES}")
        }
    }

    pub(super) fn definition_suffix_with_section(&mut self, id: ItemId, attributes: &str) -> String {
        let section = self
            .sections
            .section(id)
            .map(|s| format!(" section \"{}\"", crate::sections::llvm_escape(s)))
            .unwrap_or_default();
        if self.unwind.is_some() {
            self.declare("declare i32 @rattle_personality(...)");
            format!("{attributes}#{FUNCTION_ATTRIBUTES}{section} personality ptr @rattle_personality")
        } else {
            format!("{attributes}#{FUNCTION_ATTRIBUTES}{section}")
        }
    }

    pub(super) fn function_attributes(&self, feature_set: u32, id: ItemId) -> String {
        let mut attributes = self.hints.attributes(id);
        if self.features.own(id).is_some() {
            attributes = attributes.replace("alwaysinline ", "inlinehint ");
        }
        if let Some((name, _)) = self.program.functions.get(&id)
            && super::is_known_cold_path(name)
        {
            if !attributes.contains("cold ") {
                attributes.push_str("cold ");
            }
            if name == "alloc::vec::buffer::resize_or_abort"
                && !attributes.contains("noinline ")
                && !attributes.contains("alwaysinline ")
            {
                attributes.push_str("noinline ");
            }
        }
        if let Some(features) = self.features.attribute(feature_set) {
            attributes.push_str(&features);
            attributes.push(' ');
        }
        attributes
    }

    pub(super) fn wants_features(&mut self, id: ItemId) -> bool {
        if let Some(&known) = self.base.placement.wants.get(&id) {
            return known;
        }
        if let Some(&known) = self.wants.get(&id) {
            return known;
        }
        self.wants.insert(id, false);
        let program = self.program;
        let Some((_, function)) = program.functions.get(&id) else { return false };
        let mut callees = Vec::new();
        let direct = placement::body_wants(&function.body, &mut callees);
        let wants = direct
            || callees
                .into_iter()
                .any(|callee| arch::needs_of(callee).is_some_and(|needs| !needs.is_empty()) || self.wants_features(callee));
        self.wants.insert(id, wants);
        wants
    }

    fn into_output(mut self) -> WorkerOutput {
        let base_instance_len = self.base_instance_len;
        let base_sigs: Vec<(usize, Arc<Signature>)> = self
            .local_instance_signatures
            .drain()
            .filter(|(idx, _)| *idx < base_instance_len)
            .collect();
        let local_layouts = self.layouts.take_local();
        let (base_terms_len, local_nodes, impl_envs, type_envs) = self.terms.into_local_parts();
        WorkerOutput {
            base_terms_len,
            local_nodes,
            impl_envs,
            type_envs,
            emitted: self.emitted,
            events: self.events,
            openers_seen: self.openers_seen,
            declarations: self.declarations,
            declared_aborts: self.declared_aborts,
            part_queries: self.part_queries,
            part_tables: self.part_tables,
            opened_traits: self.opened_traits,
            extern_symbols: self.extern_symbols,
            extern_globals: self.extern_globals,
            wants: self.wants,
            witness_requirements: self.witness_requirements,
            linear_has_drop: self.linear_has_drop,
            local_layouts,
            frozen: self.frozen,
            linear_of_type: self.linear_of_type,
            base_sigs,
        }
    }

    pub(super) fn instance(&mut self, id: ItemId, arguments: Vec<Concrete>) -> InstanceId {
        self.featured_instance(id, arguments, 0)
    }

    pub(super) fn featured_instance(&mut self, id: ItemId, arguments: Vec<Concrete>, set: u32) -> InstanceId {
        let in_base = arguments.iter().all(|&a| (a as usize) < self.base_terms_len);
        let key = if in_base && set == 0 {
            let base_key = (id, arguments);
            if let Some(&found) = self.base.instances.get(&base_key) {
                return found;
            }
            (base_key.0, base_key.1, 0)
        } else {
            let key = (id, arguments, set);
            if in_base
                && let Some(&found) = self.base.placement.featured.get(&key)
            {
                return found;
            }
            key
        };
        if let Some(&found) = self.local_instances.get(&key) {
            return found;
        }
        let inst = InstanceId(self.base_instance_len + self.local_instance_list.len());
        let name = compute_instance_name_parts(self.program, &self.terms, self.features, key.0, &key.1, key.2);
        self.local_instance_list.push(key.clone());
        self.local_instance_names.push(name.clone());
        self.local_instances.insert(key.clone(), inst);
        self.push_event(OrderedEvent::Instance(key.0, key.1, key.2, name));
        inst
    }

    pub(super) fn instance_name(&self, instance: InstanceId) -> String {
        if instance.0 < self.base_instance_len {
            self.base.instance_names[instance.0].clone()
        } else {
            self.local_instance_names[instance.0 - self.base_instance_len].clone()
        }
    }

    pub(super) fn instance_key(&self, instance: usize) -> (ItemId, &[Concrete]) {
        if instance < self.base_instance_len {
            let (id, args) = &self.base.instance_list[instance];
            (*id, args.as_slice())
        } else {
            let (id, args, _) = &self.local_instance_list[instance - self.base_instance_len];
            (*id, args.as_slice())
        }
    }

    pub(super) fn instance_signature(&mut self, instance: InstanceId) -> Result<Arc<Signature>> {
        if instance.0 < self.base_instance_len
            && let Some(sig) = &self.base.instance_signatures[instance.0]
        {
            return Ok(sig.clone());
        }
        if let Some(sig) = self.local_instance_signatures.get(&instance.0) {
            return Ok(sig.clone());
        }
        let (id, arguments) = if instance.0 < self.base_instance_len {
            self.base.instance_list[instance.0].clone()
        } else {
            let (id, args, _) = &self.local_instance_list[instance.0 - self.base_instance_len];
            (*id, args.clone())
        };
        let program = self.program;
        let (_, function) = program.functions.get(&id).ok_or_else(|| format!("no MIR for {id:#x}"))?;
        let environment = self.terms.instantiate(&function.generics, &arguments);
        let sig = Arc::new(self.signature(&environment, function)?);
        self.local_instance_signatures.insert(instance.0, sig.clone());
        Ok(sig)
    }

    pub(super) fn signature(&mut self, environment: &Environment, function: &Function) -> Result<Signature> {
        let mut parameters = Vec::new();
        for &ty in &function.parameters {
            let concrete = self.terms.resolve(environment, ty)?;
            parameters.push(self.parameter_pass(concrete)?);
        }
        let result = self.terms.resolve(environment, function.result)?;
        Ok(Signature { parameters, result: self.pass_of(result)? })
    }

    pub(super) fn reference_attributes(&mut self, id: ItemId, arguments: &[Concrete], function: &Function, environment: &Environment) -> Vec<String> {
        if !self.alias_attributes {
            return Vec::new();
        }
        let program = self.program;
        let Some((kinds, header)) = program.references.get(&id) else { return Vec::new() };
        let count = function.parameters.len();
        if header.generics.parameter_count != function.generics.parameter_count
            || header.parameters.len() != count
            || header.variables.len() != count
            || kinds.len() != count
        {
            return Vec::new();
        }
        let header_environment = self.terms.instantiate(&header.generics, arguments);
        let mut attributes = Vec::new();
        for (index, kind) in kinds.bytes().enumerate() {
            let real = self.terms.resolve(environment, function.parameters[index]);
            let claimed = self.terms.resolve(&header_environment, header.parameters[index]);
            if real.is_err() || real != claimed {
                return Vec::new();
            }
            let is_reference = matches!(kind, b's' | b'u') && function.parameters[index] == Ty::NonNull;
            if !is_reference {
                attributes.push(String::new());
                continue;
            }
            let Ok(pointee) = self.terms.resolve(&header_environment, header.variables[index]) else { return Vec::new() };
            let (Ok(layout), Ok(frozen)) = (self.layout(pointee), self.is_frozen(pointee)) else { return Vec::new() };
            let aliasing = match (kind, frozen) {
                (b'u', _) => " noalias",
                (_, true) => " noalias readonly",
                _ => "",
            };
            let dereferenceable = if layout.size > 0 { format!(" dereferenceable({})", layout.size) } else { String::new() };
            attributes.push(format!("{aliasing} nonnull noundef align {}{dereferenceable}", layout.align));
        }
        attributes
    }

    pub(super) fn runtime_system_call(&self, name: &str) -> Option<String> {
        if self.foreign.is_some() && name == "exit_group" {
            Some(String::from("rattle_hosted_exit_group"))
        } else {
            self.target.runtime_system_call(name)
        }
    }

    pub(super) fn is_pair_method(&self, id: ItemId, args: &[Concrete], path: &str) -> bool {
        matches!(args, [_, n] if matches!(self.terms.node(*n), Node::Const(2)))
            && self.hints.prefers_inline(id)
            && self.program.functions.get(&id).is_some_and(|(name, _)| name == path)
    }

    pub(super) fn slice_words(&mut self, ty: Concrete) -> Result<Option<(u64, u64)>> {
        if let Some(slice) = self.slice_pass(ty)? {
            return Ok(Some((slice.start_offset, slice.length_offset)));
        }
        let layout = self.layout(ty)?;
        let Shape::Composite { variants, .. } = &layout.shape else { return Ok(None) };
        let [only] = variants.as_slice() else { return Ok(None) };
        let mut sized = Vec::new();
        for (index, &field) in only.fields.iter().enumerate() {
            if self.layout(field)?.size > 0 {
                sized.push((field, only.offsets[index]));
            }
        }
        let [(field, offset)] = sized[..] else { return Ok(None) };
        Ok(self.slice_words(field)?.map(|(start, length)| (offset + start, offset + length)))
    }

    pub(super) fn parameter_pass(&mut self, ty: Concrete) -> Result<Pass> {
        match self.slice_pass(ty)? {
            Some(slice) => Ok(Pass::Slice(slice)),
            None => self.pass_of(ty),
        }
    }

    pub(super) fn slice_pass(&mut self, ty: Concrete) -> Result<Option<SlicePass>> {
        let Node::Named(id, arguments) = self.terms.node(ty).clone() else { return Ok(None) };
        let unique = match self.program.types.get(&id).map(|(name, _)| name.as_str()) {
            Some(MUT_SLICE) => true,
            Some(REF_SLICE) => false,
            _ => return Ok(None),
        };
        let Some(&element) = arguments.last() else { return Ok(None) };
        let layout = self.layout(ty)?;
        let Shape::Composite { variants, .. } = &layout.shape else { return Ok(None) };
        let [only] = variants.as_slice() else { return Ok(None) };
        let [start_offset, length_offset] = only.offsets[..] else { return Ok(None) };
        let element_layout = self.layout(element)?;
        let element_size = element_layout.size;
        let element_align = element_layout.align;
        let frozen = self.is_frozen(element)?;
        Ok(Some(SlicePass {
            start_offset,
            length_offset,
            element_size,
            element_align,
            unique: unique && self.alias_attributes,
            frozen: frozen && self.alias_attributes,
        }))
    }

    fn is_frozen(&mut self, ty: Concrete) -> Result<bool> {
        let idx = ty as usize;
        if let Some(&state) = self.base.frozen.get(idx)
            && state != 0
        {
            return Ok(state == 2);
        }
        if let Some(&state) = self.frozen.get(&ty) {
            return Ok(state == 2);
        }
        self.frozen.insert(ty, 2);
        let frozen = match self.terms.node(ty).clone() {
            Node::Named(id, _) if self.program.types.get(&id).is_some_and(|(name, _)| name == UNSAFE_CELL) => false,
            Node::Array(element, _) | Node::Simd(element, _) | Node::MaybeUninit(element) => self.is_frozen(element)?,
            Node::Named(..) => {
                let layout = self.layout(ty)?;
                let mut all = true;
                if let Shape::Composite { variants, .. } = &layout.shape {
                    for variant in variants {
                        for &field in &variant.fields {
                            all &= self.is_frozen(field)?;
                        }
                    }
                }
                all
            }
            _ => true,
        };
        self.frozen.insert(ty, if frozen { 2 } else { 1 });
        Ok(frozen)
    }

    pub(super) fn pass_of(&mut self, ty: Concrete) -> Result<Pass> {
        if let Node::Scalar(scalar) = self.terms.node(ty) {
            return Ok(if *scalar == Ty::Unit { Pass::Skip } else { Pass::Scalar(*scalar) });
        }
        let layout = self.layout(ty)?;
        Ok(if layout.size == 0 { Pass::Skip } else { Pass::Pointer })
    }

    pub(super) fn identity_type(&self, witness: Concrete) -> Option<Concrete> {
        match self.terms.node(witness) {
            Node::Witness(id, args)
                if !args.is_empty()
                    && self.program.impl_names.get(id).is_some_and(|n| n == IDENTITY_IMPL) =>
            {
                Some(args[0])
            }
            _ => None,
        }
    }

    pub(super) fn table_for(&mut self, witness: Concrete) -> String {
        if let Some(ty) = self.identity_type(witness) {
            if (ty as usize) < self.base_terms_len
                && let Some(&canonical) = self.base.identity_tables.get(&ty)
            {
                return self.base.tables[&canonical].clone();
            }
            if let Some(name) = self.local_identity_tables.get(&ty) {
                return name.clone();
            }
            let h = self.terms.stable_hash(ty);
            let shown: String = self.terms.describe(ty).replace('"', "'").chars().take(100).collect();
            let name = format!("@\"table.identity.{h:016x}:{shown}\"");
            self.local_identity_tables.insert(ty, name.clone());
            self.push_event(OrderedEvent::Table(witness));
            return name;
        }
        if (witness as usize) < self.base_terms_len
            && let Some(name) = self.base.tables.get(&witness)
        {
            return name.clone();
        }
        if let Some(name) = self.local_tables.get(&witness) {
            return name.clone();
        }
        let h = self.terms.stable_hash(witness);
        let shown: String = self.terms.describe(witness).replace('"', "'").chars().take(100).collect();
        let name = format!("@\"table.{h:016x}:{shown}\"");
        self.local_tables.insert(witness, name.clone());
        self.push_event(OrderedEvent::Table(witness));
        name
    }

    pub(super) fn tables_len(&self) -> usize {
        self.base.tables.len()
    }

    pub(super) fn tables_of_trait(&self, trait_id: ItemId) -> Vec<(Concrete, String)> {
        let program = self.program;
        self.base
            .tables
            .iter()
            .filter(|&(&witness, _)| {
                self.base.terms.impl_of(witness).is_some_and(|(impl_id, count)| {
                    program.impls.get(&impl_id).is_some_and(|found| {
                        found.trait_id == trait_id && found.generics.parameter_count as usize == count
                    })
                })
            })
            .map(|(&witness, name)| (witness, name.clone()))
            .collect()
    }

    pub(super) fn record_opener(&mut self, instance: usize, seen: usize) {
        self.openers_seen.push((instance, seen));
    }

    pub(super) fn record_opened_trait(&mut self, trait_id: ItemId) {
        if !self.base.opened_traits.contains(&trait_id) {
            self.opened_traits.insert(trait_id);
        }
    }

    pub(super) fn part_query(&mut self, part: u32, is_size: bool) -> String {
        if !self.base.part_queries.contains(&(part, is_size)) {
            self.part_queries.insert((part, is_size));
        }
        format!("@table.part.{part}.{}", if is_size { "size" } else { "align" })
    }

    pub(super) fn table_query(&mut self, part: u32) -> String {
        if !self.base.part_tables.contains(&part) {
            self.part_tables.insert(part);
        }
        format!("@table.part.{part}.table")
    }

    pub(super) fn static_for(&mut self, id: ItemId) -> String {
        if !self.sections.is_used(id)
            && self.sections.section(id).is_none()
            && let Some(target) = self.foreign.as_ref().and_then(|f| f.extern_static(id)).cloned()
        {
            return match target {
                crate::foreign::ExternTarget::Entry(func_id) => {
                    let inst = self.instance(func_id, Vec::new());
                    self.instance_name(inst)
                }
                crate::foreign::ExternTarget::Import(symbol) => {
                    if !self.base.extern_symbols.contains(&symbol) {
                        self.extern_symbols.insert(symbol.clone());
                    }
                    format!("@\"{symbol}\"")
                }
            };
        }
        let input = match id {
            INPUT_BYTES => Some(("@rattle_input_bytes", 1)),
            INPUT_BOUNDS => Some(("@rattle_input_bounds", 6)),
            INPUT_POINTERS => Some(("@rattle_input_pointers", 1)),
            _ => None,
        };
        if let Some((name, words)) = input {
            self.declare(&format!("{name} = external global [{words} x i64]"));
            return name.into();
        }
        let name = format!("@static.{id:x}");
        if !self.base.statics.contains_key(&id) && self.local_statics.insert(id) {
            self.push_event(OrderedEvent::Static(id));
        }
        name
    }

    pub(super) fn record_extern_global(&mut self, symbol: String) {
        if !self.base.extern_globals.contains(&symbol) {
            self.extern_globals.insert(symbol);
        }
    }

    pub(super) fn record_intrinsic_fallback(&mut self, fb: IntrinsicFallback) {
        self.push_event(OrderedEvent::Fallback(fb));
    }

    pub(super) fn alloc_loop_metadata(&mut self, instance: usize) -> String {
        let local_id = self.local_loop_meta;
        self.local_loop_meta += 1;
        self.push_event(OrderedEvent::LoopMeta(instance, local_id));
        format!(", !llvm.loop !__LM_{local_id}__")
    }

    pub(super) fn known_thread_local_offset(&self, id: ItemId) -> Option<u64> {
        self.base.thread_locals.get(&id).copied()
    }

    pub(super) fn request_thread_local(&mut self, instance: usize, id: ItemId) -> Result<()> {
        let program = self.program;
        let (_, local) = program.thread_locals.get(&id).ok_or_else(|| format!("no thread local {id:#x}"))?;
        let environment = self.terms.instantiate(&Generics { parameter_count: 0, terms: local.terms.clone() }, &[]);
        let ty = self.terms.resolve(&environment, local.ty)?;
        let _ = self.layout(ty)?;
        self.push_event(OrderedEvent::ThreadLocal(instance, id));
        Ok(())
    }

    pub(super) fn register_dispatcher(&mut self, key: DispatchKey, name: String) -> String {
        let key_in_base = key.extra.iter().all(|a| match a {
            DynArg::Known(c) => (*c as usize) < self.base_terms_len,
            DynArg::Table | DynArg::TablePart(_) => true,
        });
        if key_in_base
            && let Some((existing, _)) = self.base.dispatchers.get(&key)
        {
            return existing.clone();
        }
        if let Some(existing) = self.local_dispatchers.get(&key) {
            return existing.clone();
        }
        self.local_dispatchers.insert(key.clone(), name.clone());
        self.push_event(OrderedEvent::Dispatcher(key, name.clone()));
        name
    }

    pub(super) fn check_witness_bounds(&mut self, id: ItemId, arguments: &[Concrete]) -> Result<()> {
        let mut visited = FxHashSet::default();
        self.check_witness_bounds_inner(id, arguments, 8, &mut visited)
    }

    fn check_witness_bounds_inner(
        &mut self,
        id: ItemId,
        arguments: &[Concrete],
        depth: usize,
        visited: &mut FxHashSet<(ItemId, Vec<Concrete>)>,
    ) -> Result<()> {
        if depth == 0 || !visited.insert((id, arguments.to_vec())) {
            return Ok(());
        }
        let Some((_, function)) = self.program.functions.get(&id) else {
            return Ok(());
        };
        let requirements = if let Some(cached) = self.base.witness_requirements.get(&id) {
            cached.clone()
        } else if let Some(cached) = self.witness_requirements.get(&id) {
            cached.clone()
        } else {
            let base_len = function.generics.parameter_count + function.generics.terms.len() as u32;
            let mut reqs = Vec::new();
            collect_witness_requirements(&function.body, base_len, &mut reqs);
            self.witness_requirements.insert(id, reqs.clone());
            reqs
        };
        if requirements.is_empty() {
            return Ok(());
        }
        let param_count = function.generics.parameter_count;
        let mut env: Option<Environment> = None;
        let mut resolve_term = |terms: &mut Terms<'b, 'p>, index: TermIndex| -> Option<Concrete> {
            if index < param_count {
                return arguments.get(index as usize).copied();
            }
            let environment = env.get_or_insert_with(|| terms.instantiate(&function.generics, arguments));
            terms.lookup(environment, index).ok()
        };
        for req in requirements {
            match req {
                WitnessRequirement::Trait(term, trait_id) => {
                    let Some(witness) = resolve_term(&mut self.terms, term) else { continue };
                    if let Err(err) = self.terms.check_trait(witness, trait_id)
                        && err.contains("is not of trait")
                    {
                        return Err(err);
                    }
                }
                WitnessRequirement::Method(term, trait_id, index, extra) => {
                    let Some(witness) = resolve_term(&mut self.terms, term) else { continue };
                    let (sub_id, mut sub_args) = match self.terms.method(witness, trait_id, index) {
                        Ok(found) => found,
                        Err(err) if err.contains("is not of trait") => return Err(err),
                        Err(_) => continue,
                    };
                    let mut ok = true;
                    for t in extra {
                        if let Some(c) = resolve_term(&mut self.terms, t) {
                            sub_args.push(c);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok && !sub_args.is_empty() {
                        self.check_witness_bounds_inner(sub_id, &sub_args, depth - 1, visited)?;
                    }
                }
                WitnessRequirement::Call(sub_id, arg_terms) => {
                    let mut sub_args = Vec::with_capacity(arg_terms.len());
                    let mut ok = true;
                    for t in arg_terms {
                        if let Some(c) = resolve_term(&mut self.terms, t) {
                            sub_args.push(c);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok && !sub_args.is_empty() {
                        self.check_witness_bounds_inner(sub_id, &sub_args, depth - 1, visited)?;
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn stub_text(&mut self, id: ItemId, arguments: &[Concrete], name: &str) -> Result<String> {
        let program = self.program;
        let (_, function) = program.functions.get(&id).ok_or("no function")?;
        let environment = self.terms.instantiate(&function.generics, arguments);
        let signature = self.signature(&environment, function)?;
        let (ret, args) = split_signature(&signature.type_string());
        let parameters: Vec<String> =
            args.split(", ").filter(|a| !a.is_empty()).enumerate().map(|(i, a)| format!("{a} %p{i}")).collect();
        self.declare_abort("@rattle_unsupported");
        let suffix = self.definition_suffix("cold ");
        Ok(format!(
            "define internal {ret} {name}({}) {suffix} {{\n  call void @rattle_unsupported()\n  unreachable\n}}\n",
            parameters.join(", ")
        ))
    }

    pub(super) fn instance_text(
        &mut self,
        instance: InstanceId,
        id: ItemId,
        arguments: &[Concrete],
        name: &str,
        feature_set: u32,
    ) -> Result<String> {
        let program = self.program;
        let (fn_path, function) = program.functions.get(&id).ok_or_else(|| format!("no MIR for {id:#x}"))?;
        let environment = self.terms.instantiate(&function.generics, arguments);
        let signature = if instance.0 < self.base_instance_len
            && let Some(sig) = &self.base.instance_signatures[instance.0]
        {
            sig.clone()
        } else if let Some(sig) = self.local_instance_signatures.get(&instance.0) {
            sig.clone()
        } else {
            let sig = Arc::new(self.signature(&environment, function)?);
            self.local_instance_signatures.insert(instance.0, sig.clone());
            sig
        };
        if self.machine == Machine::AcquireRelease && id == crate::program::item_id(&FENCE) {
            return self.fence_text(name, id, &environment, function, &signature);
        }
        if id == crate::program::item_id(&FENCE_BY_SWAP) {
            return self.fence_by_swap_text(name, id, &signature);
        }
        if !arguments.is_empty()
            && program.functions.get(&id).is_some_and(|(n, _)| n == SPELLED_FINGERPRINT)
        {
            let h = self.terms.stable_hash(arguments[0]);
            let suffix = self.definition_suffix(" ");
            return Ok(format!(
                "define internal i64 {name}(){suffix} {{\nentry:\n  ret i64 {}\n}}\n",
                h as i64
            ));
        }
        if let Some(text) = self.in_tail_text(id, arguments, name, &signature)? {
            return Ok(text);
        }
        let known = self.unwind.as_ref().and_then(|_| Known::of(id));
        match known {
            Some(Known::Raise) => return self.raise_text(name, &signature),
            Some(Known::Caught) => return self.caught_text(name, &environment, function, &signature),
            Some(Known::Tell) => {
                if let Some(text) = self.tell_text(name, &signature)? {
                    return Ok(text);
                }
            }
            _ => {}
        }
        let landings = self.landings(id, known, &environment, function, arguments)?;
        let reference_attributes = self.reference_attributes(id, arguments, function, &environment);
        let relaxing = if matches!(self.machine, Machine::Weak | Machine::C11) {
            weak::relaxing(id)
        } else {
            None
        };
        let relaxed = relaxing == Some(Relaxing::Access) && is_relaxed_atomic(function);
        let proof_facts = self.proof_facts.lookup_for_function(id, fn_path, function)?.cloned();
        if matches!(function.entry, Entry::Start)
            && let Some(idiom_code) = idioms::try_emit_proved_idiom(
                self,
                function,
                &signature,
                proof_facts.as_ref(),
                feature_set,
            )
        {
            let mut emitter = FunctionEmitter::new(self, environment.clone(), &signature);
            emitter.reference_attributes = reference_attributes;
            emitter.feature_set = feature_set;
            emitter.proof_facts = proof_facts.clone();
            let params = emitter.parameters_signature();
            let return_type = signature.defined_return_type();
            let ret_range_attr = proof_facts
                .as_ref()
                .and_then(|f| f.ret_range)
                .and_then(|r| match signature.result {
                    Pass::Scalar(ty) => format_llvm_range_attr(ty, r),
                    _ => None,
                })
                .unwrap_or_default();
            let attributes = self.function_attributes(feature_set, id);
            let suffix = self.definition_suffix_with_section(id, &attributes);
            return Ok(format!(
                "define internal {ret_range_attr}{return_type} {name}({params}) {suffix} {{\n{idiom_code}}}\n"
            ));
        }
        let mut emitter = FunctionEmitter::new(self, environment.clone(), &signature);
        emitter.reference_attributes = reference_attributes;
        emitter.feature_set = feature_set;
        emitter.function_id = Some(id);
        emitter.instance = instance.0;
        emitter.steps_in_bounds = program.steps.contains(&id) && is_bare_step(function);
        emitter.relaxed = relaxed;
        emitter.proof_facts = proof_facts.clone();
        emitter.set_landings(landings);
        emitter.prologue(function)?;
        emitter.emit_param_assumes();
        if let Some(Relaxing::Fence(order)) = relaxing {
            emitter.line(&format!("fence {order}"));
        }
        if let Entry::Resume(tag, tag_local, label_count) = &function.entry {
            emitter.resume_at_label(tag, *tag_local, *label_count)?;
        }
        emitter.body(&function.body)?;
        if !emitter.terminated {
            emitter.line("call void @llvm.trap()");
            emitter.line("unreachable");
        }
        emitter.abort_at_missing_labels();
        emitter.write_pad()?;
        emitter.write_unwind_pads()?;
        let FunctionEmitter { allocas, code, parameters, .. } = emitter;
        let return_type = signature.defined_return_type();
        let ret_range_attr = proof_facts
            .as_ref()
            .and_then(|f| f.ret_range)
            .and_then(|r| match signature.result {
                Pass::Scalar(ty) => format_llvm_range_attr(ty, r),
                _ => None,
            })
            .unwrap_or_default();
        let attributes = self.function_attributes(feature_set, id);
        let suffix = self.definition_suffix_with_section(id, &attributes);
        Ok(format!(
            "define internal {ret_range_attr}{return_type} {name}({}) {suffix} {{\nstart:\n{allocas}  br label %body\nbody:\n{code}}}\n",
            parameters.join(", ")
        ))
    }

    fn fence_by_swap_text(&mut self, name: &str, id: ItemId, signature: &Signature) -> Result<String> {
        if signature.type_string() != "void ()" {
            return Err(format!("fence_by_swap has the signature {}", signature.type_string()));
        }
        let suffix = self.definition_suffix(&self.hints.attributes(id));
        Ok(format!("define internal void {name}() {suffix} {{\nstart:\n  fence seq_cst\n  ret void\n}}\n"))
    }

    fn fence_text(&mut self, name: &str, id: ItemId, environment: &Environment, function: &Function, signature: &Signature) -> Result<String> {
        if signature.type_string() != "void (ptr)" {
            return Err(format!("fence has the signature {}", signature.type_string()));
        }
        let ordering = self.terms.resolve(environment, function.parameters[0])?;
        let layout = self.layout(ordering)?;
        let Shape::Composite { variants, tagging: Tagging::InFront { size } } = &layout.shape else {
            return Err("fence's Ordering has no tag in front".into());
        };
        let [_relaxed, _release, _acquire, _acquire_release, seq_cst] = variants.as_slice() else {
            return Err(format!("fence's Ordering has {} variants, not 5", variants.len()));
        };
        let tag = seq_cst.tag.ok_or("fence's SeqCst has no tag")?;
        let bits = size * 8;
        let suffix = self.definition_suffix(&self.hints.attributes(id));
        Ok(format!(
            "define internal void {name}(ptr %order) {suffix} {{\nstart:\n  %tag = load i{bits}, ptr %order, align 1\n  %is_seq_cst = icmp eq i{bits} %tag, {tag}\n  br i1 %is_seq_cst, label %fence, label %done\nfence:\n  fence seq_cst\n  br label %done\ndone:\n  ret void\n}}\n"
        ))
    }

    fn raise_text(&mut self, name: &str, signature: &Signature) -> Result<String> {
        if signature.type_string() != "void (ptr, ptr)" {
            return Err(format!("raise has the signature {}", signature.type_string()));
        }
        self.declare("declare void @rattle_pend(ptr, ptr, ptr, i64) nounwind");
        self.declare("declare void @rattle_raise() noreturn");
        let suffix = self.definition_suffix("");
        Ok(format!(
            "define internal void {name}(ptr %data, ptr %table) {suffix} {{\n  call void @rattle_pend(ptr %data, ptr %table, ptr null, i64 0)\n  call void @rattle_raise()\n  unreachable\n}}\n"
        ))
    }

    fn caught_text(&mut self, name: &str, environment: &Environment, function: &Function, signature: &Signature) -> Result<String> {
        let result = self.terms.resolve(environment, function.result)?;
        let layout = self.layout(result)?;
        let Shape::Composite { variants, .. } = &layout.shape else {
            return Err("caught gives no pair".into());
        };
        let [only] = variants.as_slice() else { return Err("caught gives no pair".into()) };
        let [data_offset, table_offset] = only.offsets[..] else { return Err("caught gives no pair".into()) };
        if signature.type_string() != "void (ptr)" {
            return Err(format!("caught has the signature {}", signature.type_string()));
        }
        self.declare("declare void @rattle_take_caught(ptr) nounwind");
        let suffix = self.definition_suffix("");
        Ok(format!(
            "define internal void {name}(ptr %out) {suffix} {{\n  %payload = alloca [256 x i8], align 8\n  call void @rattle_take_caught(ptr %payload)\n  %data = load ptr, ptr %payload\n  %table.at = getelementptr i8, ptr %payload, i64 8\n  %table = load ptr, ptr %table.at\n  %data.to = getelementptr i8, ptr %out, i64 {data_offset}\n  store ptr %data, ptr %data.to\n  %table.to = getelementptr i8, ptr %out, i64 {table_offset}\n  store ptr %table, ptr %table.to\n  ret void\n}}\n"
        ))
    }

    pub(super) fn linear_of_type_cached(&self, ty: Concrete) -> Option<bool> {
        if let Some(&known) = self.base.linear.of_type.get(&ty) {
            return Some(known);
        }
        self.linear_of_type.get(&ty).copied()
    }

    pub(super) fn set_linear_of_type(&mut self, ty: Concrete, val: bool) {
        self.linear_of_type.insert(ty, val);
    }

    pub(super) fn has_drop_impl_cached(&self, id: ItemId) -> Option<bool> {
        if let Some(&known) = self.base.linear.has_drop_impl.get(&id) {
            return Some(known);
        }
        self.linear_has_drop.get(&id).copied()
    }

    pub(super) fn set_has_drop_impl(&mut self, id: ItemId, val: bool) {
        self.linear_has_drop.insert(id, val);
    }
}

pub(super) fn compute_instance_name_parts(
    program: &Program,
    terms: &Terms<'_, '_>,
    features: &Features,
    id: ItemId,
    arguments: &[Concrete],
    inherited_set: u32,
) -> String {
    let name = program.functions.get(&id).map(|(n, _)| n.as_str()).unwrap_or("?");
    let mut h = 0xcbf29ce484222325u64 ^ id;
    h = h.wrapping_mul(0x100000001b3);
    for &a in arguments {
        h ^= terms.stable_hash(a);
        h = h.wrapping_mul(0x100000001b3);
    }
    let inherited = if inherited_set == 0 {
        String::new()
    } else {
        features.attribute(inherited_set).unwrap_or_default()
    };
    for byte in inherited.bytes() {
        h ^= byte as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    if arguments.is_empty() {
        format!("@\"{name}#{h:016x}\"")
    } else {
        let shown: Vec<String> = arguments.iter().take(4).map(|&a| terms.describe(a)).collect();
        let shown = shown.join(",").replace('"', "'");
        let shown: String = shown.chars().take(80).collect();
        format!("@\"{name}<{shown}>#{h:016x}\"")
    }
}

fn worker_count() -> usize {
    if let Ok(val) = std::env::var("MIR_LLVM_JOBS")
        && let Ok(n) = val.parse::<usize>()
        && n > 0
    {
        return n;
    }
    std::thread::available_parallelism().map_or(1, |n| n.get()).min(16)
}

impl<'p> Module<'p> {
    #[cfg(test)]
    pub(super) fn instance_text(&mut self, instance: InstanceId, id: ItemId, arguments: &[Concrete], name: &str) -> Result<String> {
        let feature_set = self.feature_set_of(instance, id);
        let mut w = Worker::new(self);
        let res = w.instance_text(instance, id, arguments, name, feature_set);
        let mut fallbacks = Vec::new();
        for (_, _, ev) in w.events {
            if let OrderedEvent::Fallback(fb) = ev {
                fallbacks.push(fb);
            }
        }
        drop(w.terms);
        self.intrinsic_fallbacks.extend(fallbacks);
        res
    }

    pub(super) fn emit_wave(&mut self, wave: Vec<InstanceId>) {
        if wave.is_empty() {
            return;
        }
        let mut wave_feature_sets = Vec::with_capacity(wave.len());
        for &inst in &wave {
            self.tables_seen_by_openers.remove(&inst.0);
            let id = self.instance_list[inst.0].0;
            wave_feature_sets.push(self.feature_set_of(inst, id));
        }
        let base_instance_len = self.instance_list.len();
        if self.function_texts.len() < base_instance_len {
            self.function_texts.resize_with(base_instance_len, String::new);
        }
        let jobs = worker_count();
        let outputs: Vec<WorkerOutput> = if jobs <= 1 || wave.len() < 16 {
            let mut w = Worker::new(self);
            for (pos, &inst) in wave.iter().enumerate() {
                w.emit_instance(pos, inst, wave_feature_sets[pos]);
            }
            vec![w.into_output()]
        } else {
            let num_workers = jobs.min(wave.len().div_ceil(8));
            let chunk = (wave.len() / (num_workers * 4)).clamp(2, 128);
            let next_idx = AtomicUsize::new(0);
            let wave_ref = &wave;
            let fsets_ref = &wave_feature_sets;
            let module_ref: &Module<'p> = self;
            std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(num_workers);
                for _ in 0..num_workers {
                    handles.push(scope.spawn(|| {
                        let mut w = Worker::new(module_ref);
                        loop {
                            let start = next_idx.fetch_add(chunk, Ordering::Relaxed);
                            if start >= wave_ref.len() {
                                break;
                            }
                            let end = (start + chunk).min(wave_ref.len());
                            for pos in start..end {
                                w.emit_instance(pos, wave_ref[pos], fsets_ref[pos]);
                            }
                        }
                        w.into_output()
                    }));
                }
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            })
        };

        let mut all_events: Vec<(usize, u32, usize, OrderedEvent)> = Vec::new();
        let mut worker_nodes: Vec<(usize, Vec<Node>)> = Vec::with_capacity(outputs.len());
        let mut all_layouts: Vec<(usize, FxHashMap<Concrete, Arc<Layout>>)> = Vec::with_capacity(outputs.len());
        let mut all_frozen: Vec<(usize, FxHashMap<Concrete, u8>)> = Vec::with_capacity(outputs.len());
        let mut all_linear_of_type: Vec<(usize, FxHashMap<Concrete, bool>)> = Vec::with_capacity(outputs.len());

        for (wi, out) in outputs.into_iter().enumerate() {
            for (pos, text) in out.emitted {
                self.function_texts[wave[pos].0] = text;
            }
            for (pos, seq, ev) in out.events {
                all_events.push((pos, seq, wi, ev));
            }
            for (inst_idx, seen) in out.openers_seen {
                let entry = self.tables_seen_by_openers.entry(inst_idx).or_insert(seen);
                *entry = (*entry).min(seen);
            }
            for line in out.declarations {
                self.declarations.insert(line);
            }
            for routine in out.declared_aborts {
                self.declared_aborts.insert(routine);
            }
            self.part_queries.extend(out.part_queries);
            self.part_tables.extend(out.part_tables);
            self.opened_traits.extend(out.opened_traits);
            self.extern_symbols.extend(out.extern_symbols);
            self.extern_globals.extend(out.extern_globals);
            for (id, v) in out.wants {
                self.placement.wants.entry(id).or_insert(v);
            }
            for (id, reqs) in out.witness_requirements {
                self.witness_requirements.entry(id).or_insert(reqs);
            }
            for (id, v) in out.linear_has_drop {
                self.linear.has_drop_impl.entry(id).or_insert(v);
            }
            for (idx, sig) in out.base_sigs {
                if self.instance_signatures[idx].is_none() {
                    self.instance_signatures[idx] = Some(sig);
                }
            }
            self.terms.merge_cached_envs(out.base_terms_len, out.impl_envs, out.type_envs);
            worker_nodes.push((out.base_terms_len, out.local_nodes));
            all_layouts.push((out.base_terms_len, out.local_layouts));
            all_frozen.push((out.base_terms_len, out.frozen));
            all_linear_of_type.push((out.base_terms_len, out.linear_of_type));
        }

        all_events.sort_unstable_by_key(|(pos, seq, _, _)| (*pos, *seq));
        let mut remaps: Vec<FxHashMap<Concrete, Concrete>> = (0..worker_nodes.len()).map(|_| FxHashMap::default()).collect();
        let mut loop_meta_replacements: FxHashMap<usize, Vec<(u32, usize)>> = FxHashMap::default();
        let mut tls_replacements: FxHashMap<usize, Vec<(ItemId, u64)>> = FxHashMap::default();

        for (_, _, wi, event) in all_events {
            let (base_len, ref nodes) = worker_nodes[wi];
            let remap = &mut remaps[wi];
            match event {
                OrderedEvent::Instance(id, args, set, name) => {
                    let mapped_args: Vec<Concrete> = args
                        .into_iter()
                        .map(|a| self.terms.import_concrete(base_len, nodes, a, remap))
                        .collect();
                    if set == 0 {
                        self.instance_with_name(id, mapped_args, name);
                    } else {
                        self.featured_instance_with_name(id, mapped_args, set, name);
                    }
                }
                OrderedEvent::Table(witness) => {
                    let mapped = self.terms.import_concrete(base_len, nodes, witness, remap);
                    self.table_for(mapped);
                }
                OrderedEvent::Static(id) => {
                    self.static_for(id);
                }
                OrderedEvent::Dispatcher(mut key, name) => {
                    for arg in &mut key.extra {
                        if let DynArg::Known(c) = arg {
                            *c = self.terms.import_concrete(base_len, nodes, *c, remap);
                        }
                    }
                    self.dispatchers.entry(key).or_insert_with(|| (name, BTreeSet::new()));
                }
                OrderedEvent::ThreadLocal(inst_idx, id) => {
                    if let Ok(offset) = self.thread_local_offset(id) {
                        tls_replacements.entry(inst_idx).or_default().push((id, offset));
                    }
                }
                OrderedEvent::LoopMeta(inst_idx, local_id) => {
                    let id = self.loop_metadata;
                    self.loop_metadata += 1;
                    writeln!(self.globals, "!{id} = distinct !{{!{id}, !{{!\"llvm.loop.unroll.full\"}}}}").unwrap();
                    loop_meta_replacements.entry(inst_idx).or_default().push((local_id, id));
                }
                OrderedEvent::Failure(msg) => {
                    self.failures.push(msg);
                }
                OrderedEvent::Fallback(fb) => {
                    self.intrinsic_fallbacks.push(fb);
                }
            }
        }

        for (inst_idx, pairs) in loop_meta_replacements {
            let text = &mut self.function_texts[inst_idx];
            for (local_id, id) in pairs {
                let placeholder = format!("!__LM_{local_id}__");
                let replacement = format!("!{id}");
                *text = text.replace(&placeholder, &replacement);
            }
        }
        for (inst_idx, pairs) in tls_replacements {
            let text = &mut self.function_texts[inst_idx];
            let mut seen = HashSet::new();
            for (tls_id, offset) in pairs {
                if seen.insert(tls_id) {
                    let placeholder = format!("__TLS_OFFSET_{tls_id:x}__");
                    let replacement = offset.to_string();
                    *text = text.replace(&placeholder, &replacement);
                }
            }
        }

        for (wi, (base_len, local_layouts)) in all_layouts.into_iter().enumerate() {
            self.layouts.merge_local(local_layouts, base_len, &remaps[wi]);
        }
        for (wi, (base_len, local_frozen)) in all_frozen.into_iter().enumerate() {
            for (ty, state) in local_frozen {
                let mapped = if (ty as usize) < base_len {
                    Some(ty)
                } else {
                    remaps[wi].get(&ty).copied()
                };
                if let Some(m) = mapped {
                    let idx = m as usize;
                    if idx >= self.frozen.len() {
                        self.frozen.resize(idx + 1, 0);
                    }
                    if self.frozen[idx] == 0 {
                        self.frozen[idx] = state;
                    }
                }
            }
        }
        for (wi, (base_len, local_lin)) in all_linear_of_type.into_iter().enumerate() {
            for (ty, val) in local_lin {
                let mapped = if (ty as usize) < base_len {
                    Some(ty)
                } else {
                    remaps[wi].get(&ty).copied()
                };
                if let Some(m) = mapped {
                    self.linear.of_type.entry(m).or_insert(val);
                }
            }
        }
    }
}
