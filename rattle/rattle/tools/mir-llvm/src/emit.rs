// Modified by Jack Danger for Danger, 2026.
mod arch;
mod asm;
mod carryless;
mod idioms;
mod lanes;
mod placement;
mod tables;

use crate::features::Features;
use crate::foreign::{Foreign, ForeignCall, Role};
use crate::fx::{FxHashMap, FxHashSet};
use crate::hints::Hints;
use crate::proofs::{FnProofFacts, IntRange, ParamFact, ProofFacts, ProvedAtomicOrder};
use crate::layout::{Layout, Layouts, Shape, Tagging};
use crate::mir::*;
use crate::program::{INPUT_BOUNDS, INPUT_BYTES, INPUT_POINTERS, Program};
use crate::sections::Sections;
use crate::system_calls::SYSTEM_CALLS;
use crate::target::Target;
use crate::terms::{Concrete, Environment, Node, Terms};
use crate::unwind::{Facts, Known, UNWIND_THREAD_LOCAL_BYTES};
use crate::weak::{self, Relaxing};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;
use std::rc::Rc;

mod unwinding;

pub type Result<T> = std::result::Result<T, String>;

const RUNTIME_THREAD_LOCAL_BYTES: u64 = 40;
pub(crate) const FUNCTION_ATTRIBUTES: u32 = 0;

const FENCE: [&str; 4] = ["core", "sync", "atomic", "fence"];
const FENCE_BY_SWAP: [&str; 4] = ["core", "sync", "atomic", "fence_by_swap"];
const SPELLED_FINGERPRINT: &str = "core::any::spelling::impl-Spelled-for-T::spelled_fingerprint";
const IDENTITY_IMPL: &str = "core::any::spelling::impl-Identity-for-T";
const REF_SLICE: &str = "core::slice::RefSlice";
const MUT_SLICE: &str = "core::slice::MutSlice";
const UNSAFE_CELL: &str = "core::cell::UnsafeCell";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pass {
    Skip,
    Scalar(Ty),
    Pointer,
    Slice(SlicePass),
}

/// A `&[T]` or `&mut [T]` parameter, passed as its start and its length, as rustc passes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SlicePass {
    start_offset: u64,
    length_offset: u64,
    element_align: u64,
    unique: bool,
    frozen: bool,
}

impl SlicePass {
    /// Rust's rules: a `&mut [T]` aliases nothing during the call, and neither does a `&[T]` whose
    /// elements have no `UnsafeCell`, which the call only reads.
    fn attributes(&self) -> String {
        let aliasing = match (self.unique, self.frozen) {
            (true, _) => "noalias ",
            (false, true) => "noalias readonly ",
            (false, false) => "",
        };
        format!("{aliasing}nonnull noundef align {}", self.element_align)
    }
}

struct Signature {
    parameters: Vec<Pass>,
    result: Pass,
}

impl Signature {
    fn return_type(&self) -> String {
        match self.result {
            Pass::Scalar(ty) => value_type(ty).to_string(),
            _ => "void".to_string(),
        }
    }

    /// A returned reference is `nonnull noundef`: the semantics check a return value against its
    /// type (`Denotation.antt`), and a `non_null` below 1 does not decode (`Layout/Scalars.antt`).
    fn defined_return_type(&self) -> String {
        match self.result {
            Pass::Scalar(Ty::NonNull) => format!("nonnull noundef {}", self.return_type()),
            _ => self.return_type(),
        }
    }

    fn type_string(&self) -> String {
        let mut parts = Vec::new();
        if self.result == Pass::Pointer {
            parts.push("ptr".to_string());
        }
        for parameter in &self.parameters {
            match parameter {
                Pass::Skip => {}
                Pass::Scalar(ty) => parts.push(value_type(*ty).to_string()),
                Pass::Pointer => parts.push("ptr".to_string()),
                Pass::Slice(_) => parts.push("ptr, i64".to_string()),
            }
        }
        format!("{} ({})", self.return_type(), parts.join(", "))
    }
}

#[derive(Clone, Debug)]
enum Value {
    Empty,
    Scalar(Ty, String),
    Memory(Concrete, String),
}

pub fn value_type(ty: Ty) -> &'static str {
    match ty {
        Ty::Unit => "{}",
        Ty::Bool => "i1",
        Ty::Usize | Ty::Isize => "i64",
        Ty::RawPointer | Ty::NonNull => "ptr",
        Ty::Int(int) => match int.bits() {
            8 => "i8",
            16 => "i16",
            32 => "i32",
            64 => "i64",
            _ => "i128",
        },
        Ty::Float(Format::Binary32) | Ty::MaybeNan(Format::Binary32) => "float",
        Ty::Float(Format::Binary64) | Ty::MaybeNan(Format::Binary64) => "double",
        Ty::Term(_) => unreachable!(),
    }
}

fn c_parameter_type(ty: Ty) -> String {
    match ty {
        Ty::Bool => String::from("i1 zeroext"),
        Ty::Int(int) if int.bits() < 32 && is_signed(ty) => format!("{} signext", value_type(ty)),
        Ty::Int(int) if int.bits() < 32 => format!("{} zeroext", value_type(ty)),
        _ => value_type(ty).to_string(),
    }
}

fn memory_type(ty: Ty) -> &'static str {
    if ty == Ty::Bool { "i8" } else { value_type(ty) }
}

fn bits_of(ty: Ty) -> u32 {
    match ty {
        Ty::Bool => 1,
        Ty::Usize | Ty::Isize | Ty::RawPointer | Ty::NonNull => 64,
        Ty::Int(int) => int.bits(),
        Ty::Float(Format::Binary32) | Ty::MaybeNan(Format::Binary32) => 32,
        Ty::Float(Format::Binary64) | Ty::MaybeNan(Format::Binary64) => 64,
        _ => 0,
    }
}

fn is_signed(ty: Ty) -> bool {
    match ty {
        Ty::Int(int) => int.signed(),
        Ty::Isize => true,
        _ => false,
    }
}

fn is_float(ty: Ty) -> bool {
    matches!(ty, Ty::Float(_) | Ty::MaybeNan(_))
}

/// The alignment of the byte at an offset from an address with an alignment.
fn align_at(align: u64, offset: u64) -> u64 {
    if offset == 0 { align } else { align.min(1 << offset.trailing_zeros()) }
}

fn is_pointer(ty: Ty) -> bool {
    matches!(ty, Ty::RawPointer | Ty::NonNull)
}

fn is_integer(ty: Ty) -> bool {
    matches!(ty, Ty::Int(_) | Ty::Usize | Ty::Isize)
}

fn constant_text(ty: Ty, bits: u128) -> String {
    match ty {
        Ty::Bool => if bits & 1 == 1 { "true" } else { "false" }.to_string(),
        Ty::RawPointer | Ty::NonNull => {
            if bits == 0 {
                "null".to_string()
            } else {
                format!("inttoptr (i64 {} to ptr)", bits as u64 as i64)
            }
        }
        Ty::Float(Format::Binary32) | Ty::MaybeNan(Format::Binary32) => {
            format!("0x{:016X}", (f32::from_bits(bits as u32) as f64).to_bits())
        }
        Ty::Float(Format::Binary64) | Ty::MaybeNan(Format::Binary64) => format!("0x{:016X}", bits as u64),
        _ => {
            let width = bits_of(ty);
            let masked = if width >= 128 { bits } else { bits & ((1u128 << width) - 1) };
            if width < 128 && masked >> (width - 1) & 1 == 1 {
                format!("-{}", (1u128 << width) - masked)
            } else if width == 128 && masked >> 127 == 1 {
                format!("-{}", masked.wrapping_neg())
            } else {
                format!("{masked}")
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]

pub struct InstanceId(usize);

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct DispatchKey {
    trait_id: ItemId,
    method: u32,
    part: Option<u32>,
    extra: Vec<DynArg>,
    signature: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum DynArg {
    Known(Concrete),
    Table,
    TablePart(u32),
}

enum ModuleChunk<'a> {
    Text(&'a str),
    Defined(String),
}

#[derive(Clone)]
enum WitnessRequirement {
    Trait(TermIndex, ItemId),
    Method(TermIndex, ItemId, u32, Vec<TermIndex>),
    Call(ItemId, Vec<TermIndex>),
}

fn collect_witness_requirements(body: &[Statement], base_len: u32, out: &mut Vec<WitnessRequirement>) {
    for statement in body {
        match statement {
            Statement::Call(_, callee, _) | Statement::Assign(_, Rvalue::FunctionPointer(callee)) => match callee {
                FunctionRef::Method(GenericArg::Known(witness), trait_id, index, extra) if *witness < base_len => {
                    let extra_terms: Option<Vec<TermIndex>> = extra
                        .iter()
                        .map(|arg| match arg {
                            GenericArg::Known(t) if *t < base_len => Some(*t),
                            _ => None,
                        })
                        .collect();
                    match extra_terms {
                        Some(terms) => out.push(WitnessRequirement::Method(*witness, *trait_id, *index, terms)),
                        None => out.push(WitnessRequirement::Trait(*witness, *trait_id)),
                    }
                }
                FunctionRef::Function(id, args) if !args.is_empty() => {
                    let arg_terms: Option<Vec<TermIndex>> = args
                        .iter()
                        .map(|arg| match arg {
                            GenericArg::Known(t) if *t < base_len => Some(*t),
                            _ => None,
                        })
                        .collect();
                    if let Some(terms) = arg_terms {
                        out.push(WitnessRequirement::Call(*id, terms));
                    }
                }
                _ => {}
            },
            Statement::ReadConstant(_, GenericArg::Known(witness), trait_id, _) if *witness < base_len => {
                out.push(WitnessRequirement::Trait(*witness, *trait_id));
            }
            Statement::WithStorage(_, _, inner) | Statement::Block(inner) | Statement::Loop(inner) => {
                collect_witness_requirements(inner, base_len, out);
            }
            Statement::Cond(_, then_body, else_body) => {
                collect_witness_requirements(then_body, base_len, out);
                collect_witness_requirements(else_body, base_len, out);
            }
            Statement::Switch(_, arms, default) => {
                for arm in arms {
                    collect_witness_requirements(&arm.body, base_len, out);
                }
                collect_witness_requirements(default, base_len, out);
            }
            _ => {}
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct IntrinsicFallback {
    pub caller_path: String,
    pub intrinsic_path: String,
    pub missing_features: Vec<&'static str>,
}

pub struct Module<'p> {
    pub terms: Terms<'p>,
    pub alias_attributes: bool,
    /// In an unwind program, the facts that say where the barriers are.
    linear: unwinding::Linear,
    pub unwind: Option<Facts>,
    /// The inline and cold attributes of the functions that MIR defines.
    pub hints: Hints,
    /// Proof-derived optimization facts from Danger's SMT/AnTT/concurrency provers.
    pub proof_facts: ProofFacts,
    pub machine: Machine,
    pub features: Features,
    pub target_triple: Option<String>,
    pub target_datalayout: Option<String>,
    pub sections: Sections,
    placement: placement::Placement,
    pub foreign: Option<Foreign>,
    extern_symbols: BTreeSet<String>,
    extern_globals: BTreeSet<String>,
    frozen: Vec<u8>,
    pub layouts: Layouts,
    program: &'p Program,
    target: Target,
    instances: FxHashMap<(ItemId, Vec<Concrete>), InstanceId>,
    instance_list: Vec<(ItemId, Vec<Concrete>)>,
    instance_names: Vec<String>,
    instance_signatures: Vec<Option<Rc<Signature>>>,
    queue: VecDeque<InstanceId>,
    function_texts: Vec<String>,
    tables_seen_by_openers: BTreeMap<usize, usize>,
    statics: BTreeMap<ItemId, String>,
    static_queue: VecDeque<ItemId>,
    globals: String,
    loop_metadata: usize,
    tables: BTreeMap<Concrete, String>,
    table_list: Vec<Concrete>,
    tables_by_trait: FxHashMap<ItemId, Vec<Concrete>>,
    identity_tables: FxHashMap<Concrete, Concrete>,
    dispatchers: BTreeMap<DispatchKey, (String, BTreeSet<Concrete>)>,
    dispatcher_tested: FxHashMap<DispatchKey, usize>,
    part_queries: BTreeSet<(u32, bool)>,
    part_tables: BTreeSet<u32>,
    part_tables_tested: FxHashMap<u32, usize>,
    opened_traits: BTreeSet<ItemId>,
    columns: tables::Columns,
    witness_requirements: FxHashMap<ItemId, Vec<WitnessRequirement>>,
    thread_locals: BTreeMap<ItemId, u64>,
    thread_local_size: u64,
    declarations: BTreeSet<String>,
    declared_aborts: FxHashSet<String>,
    pub failures: Vec<String>,
    /// A library's C entries: each symbol with the instance it names.
    exports: Vec<(String, InstanceId)>,
    pub intrinsic_fallbacks: Vec<IntrinsicFallback>,
}

impl<'p> Module<'p> {
    pub fn new(program: &'p Program, target: Target) -> Self {
        Module {
            terms: Terms::new(program),
            alias_attributes: true,
            unwind: None,
            linear: unwinding::Linear::default(),
            hints: Hints::default(),
            proof_facts: ProofFacts::default(),
            machine: Machine::AcquireRelease,
            features: Features::plain(target),
            sections: Sections::default(),
            placement: placement::Placement::default(),
            foreign: None,
            extern_symbols: BTreeSet::new(),
            extern_globals: BTreeSet::new(),
            frozen: Vec::new(),
            layouts: Layouts::new(),
            program,
            target,
            target_triple: None,
            target_datalayout: None,
            instances: FxHashMap::default(),
            instance_list: Vec::new(),
            instance_names: Vec::new(),
            instance_signatures: Vec::new(),
            queue: VecDeque::new(),
            function_texts: Vec::new(),
            tables_seen_by_openers: BTreeMap::new(),
            statics: BTreeMap::new(),
            static_queue: VecDeque::new(),
            globals: "!0 = !{!\"branch_weights\", i32 1, i32 2000}\n!1 = !{!\"branch_weights\", i32 2000, i32 1}\n!2 = !{}\n".to_string(),
            loop_metadata: 3,
            tables: BTreeMap::new(),
            table_list: Vec::new(),
            tables_by_trait: FxHashMap::default(),
            identity_tables: FxHashMap::default(),
            dispatchers: BTreeMap::new(),
            dispatcher_tested: FxHashMap::default(),
            part_queries: BTreeSet::new(),
            part_tables: BTreeSet::new(),
            part_tables_tested: FxHashMap::default(),
            opened_traits: BTreeSet::new(),
            columns: tables::Columns::default(),
            witness_requirements: FxHashMap::default(),
            thread_locals: BTreeMap::new(),
            thread_local_size: 0,
            declarations: BTreeSet::new(),
            declared_aborts: FxHashSet::default(),
            failures: Vec::new(),
            exports: Vec::new(),
            intrinsic_fallbacks: Vec::new(),
        }
    }

    fn layout(&mut self, ty: Concrete) -> Result<Rc<Layout>> {
        self.layouts.of(&mut self.terms, ty)
    }

    fn declare(&mut self, line: &str) {
        if !self.declarations.contains(line) {
            self.declarations.insert(line.to_string());
        }
    }

    fn runtime_thread_local_bytes(&self) -> u64 {
        if self.unwind.is_some() { UNWIND_THREAD_LOCAL_BYTES } else { RUNTIME_THREAD_LOCAL_BYTES }
    }

    /// What follows a definition's parameters, after its own `attributes`.
    fn definition_suffix(&mut self, attributes: &str) -> String {
        if self.unwind.is_some() {
            self.declare("declare i32 @rattle_personality(...)");
            format!("{attributes}#{FUNCTION_ATTRIBUTES} personality ptr @rattle_personality")
        } else {
            format!("{attributes}#{FUNCTION_ATTRIBUTES}")
        }
    }

    fn definition_suffix_with_section(&mut self, id: ItemId, attributes: &str) -> String {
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

    /// An abort routine is `cold noreturn nounwind` in both abort and unwind modes: it never
    /// returns or unwinds, and marking it `cold` tells LLVM's branch-probability, block-placement,
    /// and inliner passes to keep panic/abort paths out of hot loops.
    fn declare_abort(&mut self, routine: &str) {
        if !self.declared_aborts.contains(routine) {
            self.declared_aborts.insert(routine.to_string());
            self.declare(&format!("declare void {routine}() cold noreturn nounwind"));
        }
    }

    fn instance(&mut self, id: ItemId, arguments: Vec<Concrete>) -> InstanceId {
        let key = (id, arguments);
        if let Some(&found) = self.instances.get(&key) {
            return found;
        }
        let instance = InstanceId(self.instance_list.len());
        self.instance_list.push(key.clone());
        let name = self.compute_instance_name(instance);
        self.instance_names.push(name);
        self.instance_signatures.push(None);
        self.instances.insert(key, instance);
        self.queue.push_back(instance);
        instance
    }

    fn is_pair_method(&self, id: ItemId, args: &[Concrete], path: &str) -> bool {
        matches!(args, [_, n] if matches!(self.terms.node(*n), Node::Const(2)))
            && self.hints.prefers_inline(id)
            && self.program.functions.get(&id).is_some_and(|(name, _)| name == path)
    }

    pub(super) fn compute_instance_name(&self, instance: InstanceId) -> String {
        let (id, arguments) = &self.instance_list[instance.0];
        let name = self.program.functions.get(id).map(|(n, _)| n.as_str()).unwrap_or("?");
        let mut h = 0xcbf29ce484222325u64 ^ *id;
        h = h.wrapping_mul(0x100000001b3);
        for &a in arguments {
            h ^= self.terms.stable_hash(a);
            h = h.wrapping_mul(0x100000001b3);
        }
        for byte in self.inherited_features(instance).bytes() {
            h ^= byte as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        if arguments.is_empty() {
            format!("@\"{name}#{h:016x}\"")
        } else {
            let shown: Vec<String> = arguments.iter().take(4).map(|&a| self.terms.describe(a)).collect();
            let shown = shown.join(",").replace('"', "'");
            let shown: String = shown.chars().take(80).collect();
            format!("@\"{name}<{shown}>#{h:016x}\"")
        }
    }

    fn instance_name(&self, instance: InstanceId) -> String {
        self.instance_names[instance.0].clone()
    }

    fn instance_signature(&mut self, instance: InstanceId) -> Result<Rc<Signature>> {
        if let Some(sig) = &self.instance_signatures[instance.0] {
            return Ok(sig.clone());
        }
        let (id, arguments) = self.instance_list[instance.0].clone();
        let program = self.program;
        let (_, function) = program.functions.get(&id).ok_or_else(|| format!("no MIR for {id:#x}"))?;
        let environment = self.terms.instantiate(&function.generics, &arguments);
        let sig = Rc::new(self.signature(&environment, function)?);
        self.instance_signatures[instance.0] = Some(sig.clone());
        Ok(sig)
    }

    fn signature(&mut self, environment: &Environment, function: &Function) -> Result<Signature> {
        let mut parameters = Vec::new();
        for &ty in &function.parameters {
            let concrete = self.terms.resolve(environment, ty)?;
            parameters.push(self.parameter_pass(concrete)?);
        }
        let result = self.terms.resolve(environment, function.result)?;
        Ok(Signature { parameters, result: self.pass_of(result)? })
    }

    /// Rust's attributes for each `&T` and `&mut T` parameter, each with a leading space, or none
    /// at all unless the `.references` header agrees with this instance's MIR on every parameter.
    fn reference_attributes(&mut self, id: ItemId, arguments: &[Concrete], function: &Function, environment: &Environment) -> Vec<String> {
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

    fn runtime_system_call(&self, name: &str) -> Option<String> {
        if self.foreign.is_some() && name == "exit_group" {
            Some(String::from("rattle_hosted_exit_group"))
        } else {
            self.target.runtime_system_call(name)
        }
    }

    fn slice_words(&mut self, ty: Concrete) -> Result<Option<(u64, u64)>> {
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

    fn parameter_pass(&mut self, ty: Concrete) -> Result<Pass> {
        match self.slice_pass(ty)? {
            Some(slice) => Ok(Pass::Slice(slice)),
            None => self.pass_of(ty),
        }
    }

    fn slice_pass(&mut self, ty: Concrete) -> Result<Option<SlicePass>> {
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
        let element_align = self.layout(element)?.align;
        let frozen = self.is_frozen(element)?;
        Ok(Some(SlicePass { start_offset, length_offset, element_align, unique: unique && self.alias_attributes, frozen: frozen && self.alias_attributes }))
    }

    /// Whether a value of this type holds no `UnsafeCell` outside its pointers, as Rust's `Freeze`.
    fn is_frozen(&mut self, ty: Concrete) -> Result<bool> {
        let idx = ty as usize;
        if let Some(&state) = self.frozen.get(idx)
            && state != 0
        {
            return Ok(state == 2);
        }
        if idx >= self.frozen.len() {
            self.frozen.resize(idx + 1, 0);
        }
        self.frozen[idx] = 2;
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
        self.frozen[idx] = if frozen { 2 } else { 1 };
        Ok(frozen)
    }

    fn pass_of(&mut self, ty: Concrete) -> Result<Pass> {
        if let Node::Scalar(scalar) = self.terms.node(ty) {
            return Ok(if *scalar == Ty::Unit { Pass::Skip } else { Pass::Scalar(*scalar) });
        }
        let layout = self.layout(ty)?;
        Ok(if layout.size == 0 { Pass::Skip } else { Pass::Pointer })
    }

    fn prepare_program(&mut self, main: ItemId) -> (String, Vec<String>) {
        let main_instance = self.instance(main, Vec::new());
        let main_name = self.instance_name(main_instance);
        let init_array_statics: Vec<&Static> = self
            .sections
            .used_ids()
            .filter(|&id| {
                self.sections
                    .section(id)
                    .is_some_and(|s| s == ".init_array" || s.starts_with(".init_array."))
            })
            .filter_map(|id| self.program.statics.get(&id).map(|(_, item)| item))
            .collect();
        let inventory_prefixes: BTreeSet<String> = self
            .program
            .statics
            .values()
            .filter_map(|(name, _)| name.strip_suffix("::__INVENTORY").map(str::to_string))
            .collect();
        let mut ctor_ids: Vec<(String, ItemId)> = self
            .program
            .functions
            .iter()
            .filter(|(id, (name, function))| {
                function.parameters.is_empty()
                    && function.generics.parameter_count == 0
                    && name
                        .strip_suffix("::__ctor")
                        .is_some_and(|prefix| inventory_prefixes.contains(prefix))
                    && !init_array_statics
                        .iter()
                        .any(|s| constant_mentions_function(self.program, &s.initial, **id))
            })
            .map(|(&id, (name, _))| (name.clone(), id))
            .collect();
        ctor_ids.sort();
        let ctors: Vec<String> = ctor_ids
            .into_iter()
            .map(|(_, id)| {
                let inst = self.instance(id, Vec::new());
                self.instance_name(inst)
            })
            .collect();
        (main_name, ctors)
    }

    pub fn emit_program(&mut self, main: ItemId) -> Result<String> {
        let (main_name, ctors) = self.prepare_program(main);
        self.emit_module(Some(&main_name), &ctors)
    }

    pub fn emit_program_sharder(&mut self, main: ItemId) -> Result<crate::shard::Sharder> {
        let (main_name, ctors) = self.prepare_program(main);
        self.emit_module_sharder(Some(&main_name), &ctors)
    }

    fn prepare_library(&mut self, crate_name: &str) {
        let prefix = format!("{crate_name}::");
        let own = |function: &crate::mir::Function, name: &str| name.starts_with(&prefix) && function.generics.parameter_count == 0;
        let roots: Vec<ItemId> = self
            .program
            .functions
            .iter()
            .filter(|(_, (name, function))| own(function, name) && function.parameters.is_empty())
            .map(|(&id, _)| id)
            .collect();
        for id in roots {
            self.instance(id, Vec::new());
        }
        // `#[unsafe(no_mangle)] extern "C" fn`: the library defines the symbol, for the code that links it.
        for crossing in crate::foreign::crossings(self.program) {
            let Some(symbol) = crossing.symbol.clone().filter(|_| crossing.role == crate::foreign::Role::Entry) else { continue };
            if self.program.functions.get(&crossing.function).is_some_and(|(name, function)| own(function, name)) {
                let instance = self.instance(crossing.function, Vec::new());
                self.exports.push((symbol, instance));
            }
        }
    }

    pub fn emit_library(&mut self, crate_name: &str) -> Result<String> {
        self.prepare_library(crate_name);
        self.emit_module(None, &[])
    }

    pub fn emit_library_sharder(&mut self, crate_name: &str) -> Result<crate::shard::Sharder> {
        self.prepare_library(crate_name);
        self.emit_module_sharder(None, &[])
    }

    fn emit_module(&mut self, main_name: Option<&str>, ctors: &[String]) -> Result<String> {
        let mut out = String::new();
        self.emit_module_chunks_into(main_name, ctors, |chunk| match chunk {
            ModuleChunk::Text(s) => out.push_str(s),
            ModuleChunk::Defined(s) => out.push_str(&s),
        })?;
        Ok(out)
    }

    fn emit_module_sharder(&mut self, main_name: Option<&str>, ctors: &[String]) -> Result<crate::shard::Sharder> {
        let t0 = std::time::Instant::now();
        let mut sharder = crate::shard::Sharder::new();
        self.emit_module_chunks_into(main_name, ctors, |chunk| match chunk {
            ModuleChunk::Text(s) => sharder.push_chunk(s),
            ModuleChunk::Defined(s) => sharder.push_defined_function(s),
        })?;
        eprintln!("mir-llvm: emit+classify {:.1}s", t0.elapsed().as_secs_f64());
        Ok(sharder)
    }

    fn emit_module_chunks_into(
        &mut self,
        main_name: Option<&str>,
        ctors: &[String],
        mut sink: impl FnMut(ModuleChunk<'_>),
    ) -> Result<()> {
        let mut used_globals = Vec::new();
        let used_static_ids: Vec<ItemId> = self
            .sections
            .used_ids()
            .filter(|id| self.program.statics.contains_key(id))
            .collect();
        for id in used_static_ids {
            if let std::collections::btree_map::Entry::Vacant(slot) = self.statics.entry(id) {
                slot.insert(String::new());
                self.static_queue.push_back(id);
            }
            used_globals.push(format!("@static.{id:x}"));
        }
        loop {
            while let Some(instance) = self.queue.pop_front() {
                self.emit_instance(instance);
            }
            while let Some(id) = self.static_queue.pop_front() {
                if let Err(error) = self.emit_static(id) {
                    self.failures.push(format!("static {id:#x}: {error}"));
                }
            }
            self.close_part_tables();
            let table_count = self.tables.len();
            let stale: Vec<usize> = self
                .tables_seen_by_openers
                .iter()
                .filter(|&(_, &seen)| seen < table_count)
                .map(|(&instance, _)| instance)
                .collect();
            for instance in &stale {
                self.queue.push_back(InstanceId(*instance));
            }
            if !self.refresh_dispatchers()? && stale.is_empty() && self.queue.is_empty() && self.static_queue.is_empty() {
                break;
            }
        }
        let mut head = String::new();
        let datalayout = self.target_datalayout.as_deref().unwrap_or_else(|| self.target.datalayout());
        let triple = self.target_triple.as_deref().unwrap_or_else(|| self.target.triple());
        writeln!(head, "target datalayout = \"{datalayout}\"").unwrap();
        writeln!(head, "target triple = \"{triple}\"").unwrap();
        head.push_str(&self.module_assembly()?);
        sink(ModuleChunk::Text(&head));
        sink(ModuleChunk::Text(&self.globals));
        for text in self.statics.values() {
            sink(ModuleChunk::Text(text));
        }
        if !used_globals.is_empty() {
            let mut used_out = String::new();
            let elems: Vec<String> = used_globals.iter().map(|g| format!("ptr {g}")).collect();
            writeln!(
                used_out,
                "@llvm.used = appending global [{} x ptr] [{}], section \"llvm.metadata\"",
                elems.len(),
                elems.join(", ")
            )
            .unwrap();
            sink(ModuleChunk::Text(&used_out));
        }
        self.arrange_columns()?;
        let mut tables_out = String::new();
        for (witness, name) in &self.tables.clone() {
            let (size, align) = match self.layout(*witness) {
                Ok(layout) => (layout.size, layout.align),
                Err(_) => (0, 1),
            };
            writeln!(tables_out, "{name} = internal constant {}, align 8", self.columns.table_constant(*witness, size, align)).unwrap();
        }
        sink(ModuleChunk::Text(&tables_out));
        let stack_check = if self.target_triple.as_deref().is_some_and(|t| t.contains("apple-")) {
            "\"frame-pointer\"=\"non-leaf\" \"probe-stack\"=\"__chkstk_darwin\"".to_string()
        } else {
            self.target.stack_check()
        };
        let base_attrs = format!("{stack_check}{}", self.features.base_attributes());
        let reserved = self.runtime_thread_local_bytes();
        let mut entry_out = String::new();
        if let Some(main_name) = main_name {
            let entry_name = if ctors.is_empty() {
                main_name
            } else {
                writeln!(entry_out, "define internal void @rattle.init_and_main() #{FUNCTION_ATTRIBUTES} {{").unwrap();
                writeln!(entry_out, "entry:").unwrap();
                for ctor in ctors {
                    writeln!(entry_out, "  call void {ctor}()").unwrap();
                }
                writeln!(entry_out, "  call void {main_name}()").unwrap();
                writeln!(entry_out, "  ret void").unwrap();
                writeln!(entry_out, "}}").unwrap();
                "@rattle.init_and_main"
            };
            if self.unwind.is_some() {
                writeln!(
                    entry_out,
                    "@rattle_unwind_area_bytes = constant i64 {reserved}\n@rattle_thread_local_size = constant i64 {}\n@rattle_main_function = constant ptr @rattle.root\nattributes #{FUNCTION_ATTRIBUTES} = {{ uwtable {base_attrs} }}",
                    self.thread_local_size.max(reserved),
                )
                .unwrap();
                self.declare("declare i32 @rattle_personality(...)");
                self.declare("declare void @rattle_caught(ptr) nounwind");
                entry_out.push_str(&crate::unwind::root_text(entry_name));
            } else {
                writeln!(
                    entry_out,
                    "@rattle_thread_local_size = constant i64 {}\n@rattle_main_function = constant ptr {entry_name}\nattributes #{FUNCTION_ATTRIBUTES} = {{ nounwind {base_attrs} }}",
                    self.thread_local_size.max(reserved),
                )
                .unwrap();
            }
        } else if self.unwind.is_some() {
            // A library that unwinds: the runtime's raise reads the area size, and its functions have tables.
            writeln!(
                entry_out,
                "@rattle_unwind_area_bytes = constant i64 {reserved}\n@rattle_thread_local_size = constant i64 {}\nattributes #{FUNCTION_ATTRIBUTES} = {{ uwtable {base_attrs} }}",
                self.thread_local_size.max(reserved),
            )
            .unwrap();
            self.declare("declare i32 @rattle_personality(...)");
            self.declare("declare void @rattle_caught(ptr) nounwind");
        } else {
            writeln!(
                entry_out,
                "@rattle_thread_local_size = constant i64 {}\nattributes #{FUNCTION_ATTRIBUTES} = {{ nounwind {base_attrs} }}",
                self.thread_local_size.max(reserved),
            )
            .unwrap();
        }
        sink(ModuleChunk::Text(&entry_out));
        let mut exported = String::new();
        for (symbol, instance) in &self.exports {
            writeln!(exported, "@\"{symbol}\" = alias i8, ptr {}", self.instance_name(*instance)).unwrap();
        }
        sink(ModuleChunk::Text(&exported));
        for (part, is_size) in self.part_queries.clone() {
            let text = self.part_query_text(part, is_size);
            sink(ModuleChunk::Defined(text));
        }
        for part in self.part_tables.clone() {
            let text = self.part_table_text(part);
            sink(ModuleChunk::Defined(text));
        }
        for trait_id in self.opened_traits.clone() {
            let text = self.opened_index_text(trait_id)?;
            sink(ModuleChunk::Defined(text));
        }
        for (key, (name, candidates)) in self.dispatchers.clone() {
            for text in self.dispatcher_texts(&key, &name, &candidates)? {
                sink(ModuleChunk::Defined(text));
            }
        }
        for text in std::mem::take(&mut self.function_texts) {
            if !text.is_empty() {
                sink(ModuleChunk::Defined(text));
            }
        }
        for line in &self.declarations {
            sink(ModuleChunk::Text(line));
            sink(ModuleChunk::Text("\n"));
        }
        for symbol in &self.extern_globals {
            let quoted = format!("@\"{symbol}\"");
            if !self.declarations.iter().any(|d| d.contains(&quoted)) {
                let line = format!("{quoted} = external global i8\n");
                sink(ModuleChunk::Text(&line));
            }
        }
        for symbol in &self.extern_symbols {
            let quoted = format!("@\"{symbol}\"");
            if !self.declarations.iter().any(|d| d.contains(&quoted))
                && !self.extern_globals.contains(symbol)
            {
                let line = format!("declare void {quoted}(...)\n");
                sink(ModuleChunk::Text(&line));
            }
        }
        Ok(())
    }

    fn emit_instance(&mut self, instance: InstanceId) {
        let (id, arguments) = self.instance_list[instance.0].clone();
        let name = self.instance_name(instance);
        self.tables_seen_by_openers.remove(&instance.0);
        let result = self.instance_text(instance, id, &arguments, &name);
        let text = match result {
            Ok(text) => text,
            Err(error) => {
                let label = self.program.functions.get(&id).map(|(n, _)| n.clone()).unwrap_or(format!("{id:#x}"));
                self.failures.push(format!("{label}: {error}"));
                self.stub_text(id, &arguments, &name).unwrap_or_default()
            }
        };
        if instance.0 >= self.function_texts.len() {
            self.function_texts.resize_with(instance.0 + 1, String::new);
        }
        self.function_texts[instance.0] = text;
    }

    fn stub_text(&mut self, id: ItemId, arguments: &[Concrete], name: &str) -> Result<String> {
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

    fn instance_text(&mut self, instance: InstanceId, id: ItemId, arguments: &[Concrete], name: &str) -> Result<String> {
        let program = self.program;
        let (fn_path, function) = program.functions.get(&id).ok_or_else(|| format!("no MIR for {id:#x}"))?;
        let environment = self.terms.instantiate(&function.generics, arguments);
        let signature = if let Some(sig) = &self.instance_signatures[instance.0] {
            sig.clone()
        } else {
            let sig = Rc::new(self.signature(&environment, function)?);
            self.instance_signatures[instance.0] = Some(sig.clone());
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
        let relaxing = if self.machine == Machine::Weak { weak::relaxing(id) } else { None };
        let relaxed = relaxing == Some(Relaxing::Access) && is_relaxed_atomic(function);
        let proof_facts = self.proof_facts.lookup_for_function(id, fn_path, function)?.cloned();
        let feature_set = self.feature_set_of(instance, id);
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

    /// Core's `fence` on the acquire/release machine is rustc's for `SeqCst`: LLVM's `fence
    /// seq_cst`, `mfence` on x86-64 and `dmb ish` on AArch64, and nothing for the rest, since every
    /// access already acquires and releases. Its body makes a `SeqCst` fence a `SeqCst` swap on a
    /// fresh local, which the machine treats as a fence (`World.antt`); both instructions are full
    /// barriers, which order every earlier access before every later one, as `Replay.antt` models a
    /// fence, and the swap they replace was an `xchg` or `swpal` on memory no thread shares.
    /// Core's `fence_by_swap`, which `seq_cst_fence` calls, is LLVM's `fence seq_cst` on either
    /// machine, for the reason `fence_text` gives: its `SeqCst` swap on a fresh local is a fence in
    /// Rattle's machine and in `Weak`, and LLVM's model would let an optimizer delete it.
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

    /// `raise` hands its payload's two words to the runtime, which starts unwinding.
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

    /// `caught` gives the two words of the payload that the last catch took.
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

    fn part_query(&mut self, part: u32, is_size: bool) -> String {
        self.part_queries.insert((part, is_size));
        format!("@table.part.{part}.{}", if is_size { "size" } else { "align" })
    }

    fn part_query_text(&mut self, part: u32, is_size: bool) -> String {
        let name = format!("@table.part.{part}.{}", if is_size { "size" } else { "align" });
        let column = if is_size { tables::Column::PartSize(part) } else { tables::Column::PartAlign(part) };
        if let Some(slot) = self.columns.slot(&column) {
            return self.slot_query_text(&name, slot, "i64");
        }
        let entries = self.part_layouts(part, is_size);
        let suffix = self.definition_suffix("inlinehint ");
        self.declare_abort("@rattle_unsupported");
        let mut text = format!("define internal i64 {name}(ptr %table) {suffix} {{\nstart:\n");
        let last = entries.len().saturating_sub(1);
        for (index, (witness, value)) in entries.iter().enumerate() {
            let table = &self.tables[witness];
            let prof = if index == last { ", !prof !1" } else { "" };
            writeln!(text, "  %is{index} = icmp eq ptr %table, {table}\n  br i1 %is{index}, label %hit{index}, label %next{index}{prof}\nhit{index}:\n  ret i64 {value}\nnext{index}:").unwrap();
        }
        text.push_str("  call void @rattle_unsupported()\n  unreachable\n}\n");
        text
    }

    fn tables_of_trait(&mut self, trait_id: ItemId) -> Vec<(Concrete, String)> {
        let program = self.program;
        self.tables
            .iter()
            .filter(|&(&witness, _)| {
                self.terms.impl_of(witness).is_some_and(|(impl_id, count)| {
                    program.impls.get(&impl_id).is_some_and(|found| {
                        found.trait_id == trait_id && found.generics.parameter_count as usize == count
                    })
                })
            })
            .map(|(&witness, name)| (witness, name.clone()))
            .collect()
    }

    fn check_witness_bounds(&mut self, id: ItemId, arguments: &[Concrete]) -> Result<()> {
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
        let requirements = if let Some(cached) = self.witness_requirements.get(&id) {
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
        let mut resolve_term = |terms: &mut Terms<'p>, index: TermIndex| -> Option<Concrete> {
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

    fn table_query(&mut self, part: u32) -> String {
        self.part_tables.insert(part);
        format!("@table.part.{part}.table")
    }

    fn close_part_tables(&mut self) {
        loop {
            let before = self.table_list.len();
            let parts: Vec<u32> = self.part_tables.iter().copied().collect();
            for part in parts {
                let start = self.part_tables_tested.get(&part).copied().unwrap_or(0);
                let end = self.table_list.len();
                for idx in start..end {
                    let witness = self.table_list[idx];
                    if let Ok(part_witness) = self.terms.part(witness, part) {
                        self.table_for(part_witness);
                    }
                }
                self.part_tables_tested.insert(part, end);
            }
            if self.table_list.len() == before {
                return;
            }
        }
    }

    fn part_table_text(&mut self, part: u32) -> String {
        let name = format!("@table.part.{part}.table");
        if let Some(slot) = self.columns.slot(&tables::Column::PartTable(part)) {
            return self.slot_query_text(&name, slot, "ptr");
        }
        let entries = self.part_table_entries(part);
        let suffix = self.definition_suffix("inlinehint ");
        let mut text = format!("define internal ptr {name}(ptr %table) {suffix} {{\nstart:\n");
        let last = entries.len().saturating_sub(1);
        for (index, (witness, part_table)) in entries.iter().enumerate() {
            let table = &self.tables[witness];
            let prof = if index == last { ", !prof !1" } else { "" };
            writeln!(text, "  %is{index} = icmp eq ptr %table, {table}\n  br i1 %is{index}, label %hit{index}, label %next{index}{prof}\nhit{index}:\n  ret ptr {part_table}\nnext{index}:").unwrap();
        }
        text.push_str("  call void @llvm.trap()\n  unreachable\n}\n");
        text
    }

    fn identity_type(&self, witness: Concrete) -> Option<Concrete> {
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

    fn register_table(&mut self, witness: Concrete) {
        self.table_list.push(witness);
        for trait_id in self.terms.reachable_traits(witness) {
            self.tables_by_trait.entry(trait_id).or_default().push(witness);
        }
    }

    fn table_for(&mut self, witness: Concrete) -> String {
        if let Some(ty) = self.identity_type(witness) {
            if let Some(&canonical) = self.identity_tables.get(&ty) {
                return self.tables[&canonical].clone();
            }
            let h = self.terms.stable_hash(ty);
            let shown: String = self.terms.describe(ty).replace('"', "'").chars().take(100).collect();
            let name = format!("@\"table.identity.{h:016x}:{shown}\"");
            self.tables.insert(witness, name.clone());
            self.identity_tables.insert(ty, witness);
            self.register_table(witness);
            return name;
        }
        if let Some(name) = self.tables.get(&witness) {
            return name.clone();
        }
        let h = self.terms.stable_hash(witness);
        let shown: String = self.terms.describe(witness).replace('"', "'").chars().take(100).collect();
        let name = format!("@\"table.{h:016x}:{shown}\"");
        self.tables.insert(witness, name.clone());
        self.register_table(witness);
        name
    }

    fn static_for(&mut self, id: ItemId) -> String {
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
                    self.extern_symbols.insert(symbol.clone());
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
        if let std::collections::btree_map::Entry::Vacant(slot) = self.statics.entry(id) {
            slot.insert(String::new());
            self.static_queue.push_back(id);
        }
        name
    }

    fn thread_local_offset(&mut self, id: ItemId) -> Result<u64> {
        if let Some(&offset) = self.thread_locals.get(&id) {
            return Ok(offset);
        }
        let program = self.program;
        let (_, local) = program.thread_locals.get(&id).ok_or_else(|| format!("no thread local {id:#x}"))?;
        let environment = self.terms.instantiate(&Generics { parameter_count: 0, terms: local.terms.clone() }, &[]);
        let ty = self.terms.resolve(&environment, local.ty)?;
        let layout = self.layout(ty)?;
        let offset = crate::layout::round_up(self.thread_local_size.max(self.runtime_thread_local_bytes()), layout.align.max(8));
        self.thread_local_size = offset + layout.size;
        self.thread_locals.insert(id, offset);
        Ok(offset)
    }

    fn emit_static(&mut self, id: ItemId) -> Result<()> {
        let program = self.program;
        let (_, item) = program.statics.get(&id).ok_or_else(|| format!("no static {id:#x}"))?;
        let environment = self.terms.instantiate(&Generics { parameter_count: 0, terms: item.terms.clone() }, &[]);
        let ty = self.terms.resolve(&environment, item.ty)?;
        let layout = self.layout(ty)?;
        let mut image = StaticImage::new(layout.size as usize);
        let unwrap_fn_ptrs = self.sections.section(id).is_some_and(is_ctor_section);
        self.fill_constant(&environment, &mut image, 0, &item.initial, unwrap_fn_ptrs)?;
        let kind = if item.writable { "global" } else { "constant" };
        let section = self
            .sections
            .section(id)
            .map(|s| format!(", section \"{}\"", crate::sections::llvm_escape(s)))
            .unwrap_or_default();
        let text = format!(
            "@static.{id:x} = internal {kind} {}{section}, align {}\n",
            image.llvm_constant(),
            layout.align.max(1)
        );
        self.statics.insert(id, text);
        Ok(())
    }

    fn unwrap_fn_pointer_static(&mut self, id: ItemId) -> Result<Option<String>> {
        let Some((_, item)) = self.program.statics.get(&id) else {
            return Ok(None);
        };
        let func = match &item.initial {
            Constant::Function(func_id, indices) => Some((*func_id, indices.clone())),
            Constant::Aggregate(_, 0, fields)
                if fields.len() == 2 && matches!(fields[0], Constant::Scalar(Ty::Unit, 0)) =>
            {
                match &fields[1] {
                    Constant::Function(func_id, indices) => Some((*func_id, indices.clone())),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some((func_id, indices)) = func else {
            return Ok(None);
        };
        let environment = self
            .terms
            .instantiate(&Generics { parameter_count: 0, terms: item.terms.clone() }, &[]);
        let arguments: Vec<Concrete> = indices
            .iter()
            .map(|&i| self.terms.lookup(&environment, i))
            .collect::<Result<_>>()?;
        let instance = self.instance(func_id, arguments);
        Ok(Some(self.instance_name(instance)))
    }

    fn fill_constant(
        &mut self,
        environment: &Environment,
        image: &mut StaticImage,
        at: usize,
        constant: &Constant,
        unwrap_fn_ptrs: bool,
    ) -> Result<()> {
        match constant {
            Constant::Scalar(ty, bits) => {
                let ty = self.terms.resolve(environment, *ty)?;
                let layout = self.layout(ty)?;
                image.write_bytes(at, *bits, layout.size as usize);
            }
            Constant::Aggregate(ty, variant, fields) => {
                let ty = self.terms.resolve(environment, *ty)?;
                let layout = self.layout(ty)?;
                match &layout.shape {
                    Shape::Array { element, .. } => {
                        let element_size = self.layout(*element)?.size as usize;
                        for (index, field) in fields.iter().enumerate() {
                            self.fill_constant(environment, image, at + index * element_size, field, unwrap_fn_ptrs)?;
                        }
                    }
                    Shape::Composite { variants, .. } => {
                        let shape = &variants[*variant as usize];
                        for (index, field) in fields.iter().enumerate() {
                            self.fill_constant(environment, image, at + shape.offsets[index] as usize, field, unwrap_fn_ptrs)?;
                        }
                        if let (Some((offset, size)), Some(tag)) = (layout.tag_location(), shape.tag) {
                            image.write_bytes(at + offset as usize, tag as u128, size as usize);
                        }
                    }
                    Shape::MaybeUninit | Shape::Scalar | Shape::Simd { .. } => {
                        let mut offset = at;
                        for field in fields {
                            self.fill_constant(environment, image, offset, field, unwrap_fn_ptrs)?;
                            offset += image.last_width;
                        }
                    }
                }
            }
            Constant::Function(id, indices) => {
                let arguments: Vec<Concrete> =
                    indices.iter().map(|&i| self.terms.lookup(environment, i)).collect::<Result<_>>()?;
                let instance = self.instance(*id, arguments);
                image.write_pointer(at, self.instance_name(instance));
            }
            Constant::Table(index) => {
                let witness = self.terms.lookup(environment, *index)?;
                let name = self.table_for(witness);
                image.write_pointer(at, name);
            }
            Constant::Static(id, offset) => {
                if unwrap_fn_ptrs
                    && *offset == 0
                    && let Some(target) = self.unwrap_fn_pointer_static(*id)?
                {
                    image.write_pointer(at, target);
                    return Ok(());
                }
                let name = self.static_for(*id);
                image.write_pointer(at, format!("getelementptr (i8, ptr {name}, i64 {offset})"));
            }
            Constant::Repeat(ty, count, inner) => {
                let ty = self.terms.resolve(environment, *ty)?;
                let element = match &self.layout(ty)?.shape {
                    Shape::Array { element, .. } => *element,
                    _ => ty,
                };
                let element_size = self.layout(element)?.size as usize;
                for index in 0..*count as usize {
                    self.fill_constant(environment, image, at + index * element_size, inner, unwrap_fn_ptrs)?;
                }
            }
        }
        Ok(())
    }

    fn refresh_dispatchers(&mut self) -> Result<bool> {
        let mut changed = false;
        let debug = std::env::var_os("MIR_LLVM_DEBUG").is_some();
        let keys: Vec<DispatchKey> = self.dispatchers.keys().cloned().collect();
        for key in keys {
            let start = self.dispatcher_tested.get(&key).copied().unwrap_or(0);
            let mut candidates: Vec<Concrete> = if key.part.is_none() && !debug {
                match self.tables_by_trait.get(&key.trait_id) {
                    Some(list) if start < list.len() => {
                        let slice = list[start..].to_vec();
                        self.dispatcher_tested.insert(key.clone(), list.len());
                        slice
                    }
                    _ => continue,
                }
            } else {
                let end = self.table_list.len();
                if start >= end {
                    continue;
                }
                let slice = self.table_list[start..end].to_vec();
                self.dispatcher_tested.insert(key.clone(), end);
                slice
            };
            candidates.sort_unstable();
            for witness in candidates {
                if self.dispatchers[&key].1.contains(&witness) {
                    continue;
                }
                if debug {
                    match self.dispatch_target(&key, witness) {
                        Ok(_) => {
                            self.dispatchers.get_mut(&key).unwrap().1.insert(witness);
                            changed = true;
                        }
                        Err(reason) => {
                            eprintln!("{} is not a candidate for {key:?}: {reason}", self.terms.describe(witness));
                        }
                    }
                } else if self.dispatch_target_opt(&key, witness).is_some() {
                    self.dispatchers.get_mut(&key).unwrap().1.insert(witness);
                    changed = true;
                }
            }
        }
        Ok(changed)
    }

    fn dispatch_target_opt(&mut self, key: &DispatchKey, table: Concrete) -> Option<InstanceId> {
        let witness = match key.part {
            None => table,
            Some(part) => self.terms.part(table, part).ok()?,
        };
        let (function, mut arguments) = self.terms.method_opt(witness, key.trait_id, key.method)?;
        for argument in &key.extra {
            arguments.push(match argument {
                DynArg::Known(c) => *c,
                DynArg::Table => table,
                DynArg::TablePart(part) => self.terms.part(table, *part).ok()?,
            });
        }
        let program = self.program;
        let (_, callee) = program.functions.get(&function)?;
        let environment = self.terms.instantiate(&callee.generics, &arguments);
        let signature = self.signature(&environment, callee).ok()?;
        if signature.type_string() != key.signature {
            return None;
        }
        Some(self.instance(function, arguments))
    }

    fn dispatch_target(&mut self, key: &DispatchKey, table: Concrete) -> Result<InstanceId> {
        let witness = match key.part {
            None => table,
            Some(part) => self.terms.part(table, part)?,
        };
        let (function, mut arguments) = self.terms.method(witness, key.trait_id, key.method)?;
        for argument in &key.extra {
            arguments.push(match argument {
                DynArg::Known(c) => *c,
                DynArg::Table => table,
                DynArg::TablePart(part) => self.terms.part(table, *part)?,
            });
        }
        let program = self.program;
        let (_, callee) = program.functions.get(&function).ok_or("no MIR for a method")?;
        let environment = self.terms.instantiate(&callee.generics, &arguments);
        let signature = self.signature(&environment, callee)?;
        if signature.type_string() != key.signature {
            return Err("another signature".into());
        }
        Ok(self.instance(function, arguments))
    }

    fn dispatcher_texts(&mut self, key: &DispatchKey, name: &str, candidates: &BTreeSet<Concrete>) -> Result<Vec<String>> {
        let (ret, args) = split_signature(&key.signature);
        let arguments: Vec<&str> = args.split(", ").filter(|a| !a.is_empty()).collect();
        let parameters: Vec<String> = arguments.iter().enumerate().map(|(i, a)| format!("{a} %a{i}")).collect();
        let forwarded = parameters.join(", ");
        let suffix = self.definition_suffix("inlinehint ");
        if let Some(slot) = self.columns.slot(&tables::Column::Method(key.clone())) {
            return Ok(self.slot_dispatcher_texts(name, slot, &ret, &forwarded, &suffix));
        }
        let call = if self.unwind.is_none() { "tail call" } else { "call" };
        self.declare_abort("@rattle_unsupported");
        let mut text = format!("define internal {ret} {name}(ptr %table{}{}) {suffix} {{\nstart:\n", if parameters.is_empty() { "" } else { ", " }, forwarded);
        let last = candidates.len().saturating_sub(1);
        for (index, &witness) in candidates.iter().enumerate() {
            let table = self.tables[&witness].clone();
            let target = self.dispatch_target(key, witness)?;
            let callee = self.instance_name(target);
            let prof = if index == last { ", !prof !1" } else { "" };
            writeln!(text, "  %is{index} = icmp eq ptr %table, {table}\n  br i1 %is{index}, label %call{index}, label %next{index}{prof}\ncall{index}:").unwrap();
            if ret == "void" {
                writeln!(text, "  {call} void {callee}({forwarded})\n  ret void").unwrap();
            } else {
                writeln!(text, "  %r{index} = {call} {ret} {callee}({forwarded})\n  ret {ret} %r{index}").unwrap();
            }
            writeln!(text, "next{index}:").unwrap();
        }
        text.push_str("  call void @rattle_unsupported()\n  unreachable\n}\n");
        Ok(vec![text])
    }
}

fn split_signature(signature: &str) -> (String, String) {
    let open = signature.find(" (").unwrap();
    (signature[..open].to_string(), signature[open + 2..signature.len() - 1].to_string())
}

struct StaticImage {
    bytes: Vec<u8>,
    pointers: BTreeMap<usize, String>,
    last_width: usize,
}

impl StaticImage {
    fn new(size: usize) -> Self {
        StaticImage { bytes: vec![0; size], pointers: BTreeMap::new(), last_width: 0 }
    }

    fn write_bytes(&mut self, at: usize, bits: u128, width: usize) {
        for index in 0..width.min(16) {
            if at + index < self.bytes.len() {
                self.bytes[at + index] = (bits >> (8 * index)) as u8;
            }
        }
        self.last_width = width;
    }

    fn write_pointer(&mut self, at: usize, target: String) {
        self.pointers.insert(at, target);
        self.last_width = 8;
    }

    fn llvm_constant(&self) -> String {
        if self.pointers.is_empty() {
            return format!("[{} x i8] {}", self.bytes.len(), bytes_constant(&self.bytes));
        }
        let mut types = Vec::new();
        let mut values = Vec::new();
        let mut at = 0;
        for (&offset, target) in &self.pointers {
            if offset > at {
                let chunk = &self.bytes[at..offset];
                types.push(format!("[{} x i8]", chunk.len()));
                values.push(format!("[{} x i8] {}", chunk.len(), bytes_constant(chunk)));
            }
            types.push("ptr".to_string());
            values.push(format!("ptr {target}"));
            at = offset + 8;
        }
        if at < self.bytes.len() {
            let chunk = &self.bytes[at..];
            types.push(format!("[{} x i8]", chunk.len()));
            values.push(format!("[{} x i8] {}", chunk.len(), bytes_constant(chunk)));
        }
        format!("<{{ {} }}> <{{ {} }}>", types.join(", "), values.join(", "))
    }
}

fn bytes_constant(bytes: &[u8]) -> String {
    if bytes.iter().all(|&b| b == 0) {
        return "zeroinitializer".to_string();
    }
    let mut text = String::from("c\"");
    for &b in bytes {
        if b.is_ascii_alphanumeric() || b == b' ' {
            text.push(b as char);
        } else {
            write!(text, "\\{b:02X}").unwrap();
        }
    }
    text.push('"');
    text
}

enum Scope {
    Block(String),
    Loop { top: String, hint: String },
}

/// Consecutive variants with consecutive tags, as almost every enum has.
struct TagRun {
    first_variant: u32,
    first_tag: u64,
    length: u64,
}

impl TagRun {
    /// `None` for one or two tags, which are as cheap to compare, or when a variant inside the run
    /// has no tag and isn't the one that every other tag stands for.
    fn of(variants: &[crate::layout::VariantLayout], fallback: u32, width: u64) -> Option<TagRun> {
        let tagged: Vec<(usize, u64)> = variants.iter().enumerate().filter_map(|(index, v)| Some((index, v.tag?))).collect();
        let (&(first, first_tag), &(last, _)) = (tagged.first()?, tagged.last()?);
        let mask = if width >= 64 { u64::MAX } else { (1 << width) - 1 };
        let in_step = |index: usize| match variants[index].tag {
            Some(tag) => tag.wrapping_sub(first_tag) & mask == (index - first) as u64,
            None => index == fallback as usize,
        };
        let is_run = tagged.len() > 2 && width <= 64 && (first..=last).all(in_step);
        is_run.then_some(TagRun { first_variant: first as u32, first_tag, length: (last - first + 1) as u64 })
    }
}

struct LocalSlot {
    ty: Concrete,
    layout: Rc<Layout>,
    slot: Option<String>,
}

pub struct FunctionEmitter<'m, 'p> {
    module: &'m mut Module<'p>,
    environment: Environment,
    locals: Vec<LocalSlot>,
    allocas: String,
    code: String,
    parameters: Vec<String>,
    scopes: Vec<Scope>,
    /// A newly constructed array iterator, until the first operation on it.
    fresh_pair: Option<Local>,
    next: u32,
    terminated: bool,
    result_pass: Pass,
    parameter_passes: Vec<Pass>,
    reference_attributes: Vec<String>,
    lane: Option<u64>,
    resume_labels: Vec<Option<String>>,
    /// How many enclosing `WithWitness` bodies are emitted once for each of several tables.
    witness_choices: u32,
    in_open_witness: u32,
    /// The local bound to the stack slot in each enclosing `WithStorage`.
    storage: Vec<Local>,
    instance: usize,
    steps_in_bounds: bool,
    relaxed: bool,
    proof_facts: Option<FnProofFacts>,
    scalar_param_args: Vec<Option<(Ty, String)>>,
    feature_set: u32,
    function_id: Option<ItemId>,
    constants: Option<FxHashMap<Local, u128>>,
    /// Where a call that unwinds lands, if anywhere.
    pad: Option<Pad>,
    pad_label: Option<String>,
    /// Whether the call being written is of a function that never unwinds.
    call_never_unwinds: bool,
    unwinding: unwinding::State,
}

/// What a call's landing pad does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pad {
    /// Abort before any cleanup runs.
    Barrier,
    /// Stop the panic, and return `true` from `attempt`.
    Catch,
}

impl<'m, 'p> FunctionEmitter<'m, 'p> {
    fn new(module: &'m mut Module<'p>, environment: Environment, signature: &Signature) -> Self {
        FunctionEmitter {
            module,
            environment,
            locals: Vec::new(),
            allocas: String::new(),
            code: String::with_capacity(512),
            parameters: Vec::new(),
            scopes: Vec::new(),
            fresh_pair: None,
            next: 0,
            terminated: false,
            result_pass: signature.result,
            parameter_passes: signature.parameters.clone(),
            reference_attributes: Vec::new(),
            lane: None,
            resume_labels: Vec::new(),
            witness_choices: 0,
            in_open_witness: 0,
            storage: Vec::new(),
            instance: 0,
            steps_in_bounds: false,
            relaxed: false,
            proof_facts: None,
            scalar_param_args: Vec::new(),
            feature_set: 0,
            function_id: None,
            constants: None,
            pad: None,
            pad_label: None,
            call_never_unwinds: false,
            unwinding: unwinding::State::default(),
        }
    }

    /// A call, or an `invoke` that lands on the function's pad. `text` follows the word.
    fn call_line(&mut self, assigned: Option<&str>, text: &str) -> Result<()> {
        let prefix = assigned.map(|value| format!("{value} = ")).unwrap_or_default();
        let Some(landing) = self.landing()? else {
            self.line(&format!("{prefix}call {text}"));
            return Ok(());
        };
        let next = self.label();
        self.terminate(&format!("{prefix}invoke {text} to label %{next} unwind label %{landing}"));
        self.start_block(&next);
        Ok(())
    }

    fn write_pad(&mut self) -> Result<()> {
        let (Some(pad), Some(label)) = (self.pad, self.pad_label.clone()) else { return Ok(()) };
        self.start_block(&label);
        match pad {
            Pad::Barrier => {
                self.module.declare_abort("@rattle_user_abort");
                self.line("%landed = landingpad { ptr, i32 } filter [0 x ptr] zeroinitializer");
                self.line("call void @rattle_user_abort()");
                self.terminate("unreachable");
            }
            Pad::Catch => {
                if self.result_pass != Pass::Scalar(Ty::Bool) {
                    return Err("attempt doesn't give a bool".into());
                }
                self.module.declare("declare void @rattle_caught(ptr) nounwind");
                self.line("%landed = landingpad { ptr, i32 } catch ptr null");
                self.line("%exception = extractvalue { ptr, i32 } %landed, 0");
                self.line("call void @rattle_caught(ptr %exception)");
                self.terminate("ret i1 1");
            }
        }
        Ok(())
    }

    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("%v{}", self.next)
    }

    fn label(&mut self) -> String {
        self.next += 1;
        format!("L{}", self.next)
    }

    fn line(&mut self, text: &str) {
        if self.terminated {
            let label = self.label();
            self.code.push_str(&format!("{label}:\n"));
            self.terminated = false;
        }
        self.code.push_str("  ");
        self.code.push_str(text);
        self.code.push('\n');
    }

    fn terminate(&mut self, text: &str) {
        self.line(text);
        self.terminated = true;
    }

    fn start_block(&mut self, label: &str) {
        if !self.terminated {
            self.code.push_str(&format!("  br label %{label}\n"));
        }
        self.code.push_str(&format!("{label}:\n"));
        self.terminated = false;
    }

    fn alloca(&mut self, size: u64, align: u64) -> String {
        self.next += 1;
        let name = format!("%s{}", self.next);
        writeln!(self.allocas, "  {name} = alloca [{} x i8], align {}", size.max(1), align.max(1)).unwrap();
        name
    }

    fn resolve(&mut self, ty: Ty) -> Result<Concrete> {
        self.module.terms.resolve(&self.environment, ty)
    }

    fn scalar_of(&mut self, ty: Ty) -> Result<Ty> {
        let concrete = self.resolve(ty)?;
        match self.module.terms.node(concrete) {
            Node::Scalar(scalar) => Ok(*scalar),
            _ => Err(format!("{} is not a scalar", self.module.terms.describe(concrete))),
        }
    }

    fn concrete_scalar(&self, ty: Concrete) -> Option<Ty> {
        match self.module.terms.node(ty) {
            Node::Scalar(scalar) => Some(*scalar),
            _ => None,
        }
    }

    fn table_of_argument(&mut self, argument: &GenericArg) -> Result<String> {
        match argument {
            GenericArg::Known(index) => {
                let witness = self.module.terms.lookup(&self.environment, *index)?;
                Ok(self.module.table_for(witness))
            }
            GenericArg::FromTable(table) => self.pointer_operand(table),
            GenericArg::TablePart(table, part) => {
                let table = self.pointer_operand(table)?;
                let query = self.module.table_query(*part);
                let found = self.fresh();
                self.line(&format!("{found} = call ptr {query}(ptr {table})"));
                Ok(found)
            }
        }
    }

    fn open_witness(&mut self, table: &Operand, trait_id: ItemId, terms: &[Term], variables: &[Ty], body: &[Statement]) -> Result<()> {
        let table = self.pointer_operand(table)?;
        let candidates = self.module.tables_of_trait(trait_id);
        let seen = self.module.tables.len();
        let recorded = self.module.tables_seen_by_openers.entry(self.instance).or_insert(seen);
        *recorded = (*recorded).min(seen);
        let join = self.label();
        let chooses = u32::from(candidates.len() > 1);
        let numbered = candidates.len() > tables::COMPARED_TABLES;
        let choose = self.label();
        let mut cases = Vec::new();
        if numbered {
            self.module.opened_traits.insert(trait_id);
            self.terminate(&format!("br label %{choose}"));
        }
        for (index, (witness, candidate)) in candidates.into_iter().enumerate() {
            let (is, open, next) = (self.fresh(), self.label(), self.label());
            let saved_code = self.code.len();
            let saved_allocas = self.allocas.len();
            let saved_terminated = self.terminated;
            let saved_scopes = self.scopes.len();
            let saved_storage = self.storage.len();
            if !numbered {
                self.line(&format!("{is} = icmp eq ptr {table}, {candidate}"));
                self.terminate(&format!("br i1 {is}, label %{open}, label %{next}"));
            }
            self.start_block(&open);
            let outer = self.environment.clone();
            let local_count = self.locals.len();
            self.environment = self.module.terms.opened(&outer, witness, terms);
            self.witness_choices += chooses;
            self.in_open_witness += 1;
            let opened = self.declare_locals(variables).and_then(|_| self.body(body));
            self.in_open_witness -= 1;
            self.witness_choices -= chooses;
            self.environment = outer;
            self.locals.truncate(local_count);
            if let Err(err) = opened {
                if err.contains("is not of trait") {
                    self.code.truncate(saved_code);
                    self.allocas.truncate(saved_allocas);
                    self.terminated = saved_terminated;
                    self.scopes.truncate(saved_scopes);
                    self.storage.truncate(saved_storage);
                    continue;
                }
                return Err(err);
            }
            if !self.terminated {
                self.terminate(&format!("br label %{join}"));
            }
            if numbered {
                cases.push(format!("i64 {index}, label %{open}"));
            } else {
                self.start_block(&next);
            }
        }
        if numbered {
            self.start_block(&choose);
            let (found, none) = (self.fresh(), self.label());
            self.line(&format!("{found} = call i64 {}(ptr {table})", tables::opened_index(trait_id)));
            self.terminate(&format!("switch i64 {found}, label %{none} [ {} ]", cases.join(" ")));
            self.start_block(&none);
        }
        self.line("call void @llvm.trap()");
        self.terminate("unreachable");
        self.start_block(&join);
        Ok(())
    }

    fn resume_at_label(&mut self, tag: &Place, tag_local: Local, label_count: u32) -> Result<()> {
        let tag_ty = self.locals[tag_local as usize].ty;
        let value = self.rvalue(&Rvalue::Load(tag.clone()), tag_ty)?;
        self.write_local(tag_local, value)?;
        let (ty, tag) = self.scalar_operand(&Operand::Copy(tag_local))?;
        let t = value_type(ty);
        self.resume_labels = (0..label_count).map(|_| Some(self.label())).collect();
        let missing = self.label();
        let cases: Vec<String> = self
            .resume_labels
            .iter()
            .enumerate()
            .map(|(index, block)| format!("{t} {index}, label %{}", block.as_ref().unwrap()))
            .collect();
        self.terminate(&format!("switch {t} {tag}, label %{missing} [ {} ]", cases.join(" ")));
        self.start_block(&missing);
        self.abort_with(AbortKind::UserAbort);
        Ok(())
    }

    fn ends_in_cold_or_trap(&self, stmts: &[Statement]) -> bool {
        match stmts.last() {
            Some(Statement::Abort(_) | Statement::Unreachable) => true,
            Some(Statement::WithStorage(_, _, inner)) => self.ends_in_cold_or_trap(inner),
            Some(Statement::Call(_, FunctionRef::Function(id, _), _)) => self.module.hints.is_cold(*id),
            _ => false,
        }
    }

    fn abort_with(&mut self, kind: AbortKind) {
        let routine = match kind {
            AbortKind::UserAbort => "@rattle_user_abort",
            _ => "@rattle_resource_abort",
        };
        self.module.declare_abort(routine);
        self.line(&format!("call void {routine}()"));
        self.terminate("unreachable");
    }

    fn abort_at_missing_labels(&mut self) {
        for block in std::mem::take(&mut self.resume_labels).into_iter().flatten() {
            self.start_block(&block);
            self.abort_with(AbortKind::UserAbort);
        }
    }

    fn declare_locals(&mut self, types: &[Ty]) -> Result<()> {
        for &ty in types {
            let concrete = self.resolve(ty)?;
            let layout = self.module.layout(concrete)?;
            let slot = if layout.size == 0 { None } else { Some(self.alloca(layout.size, layout.align)) };
            self.locals.push(LocalSlot { ty: concrete, layout, slot });
        }
        Ok(())
    }

    fn parameters_signature(&self) -> String {
        let mut out = Vec::new();
        let mut argument = 0;
        if self.result_pass == Pass::Pointer {
            out.push("ptr %result".to_string());
        }
        for (local, &pass) in self.parameter_passes.iter().enumerate() {
            match pass {
                Pass::Skip => {}
                Pass::Scalar(scalar) => {
                    let name = format!("%arg{argument}");
                    let attributes = self.reference_attributes.get(local).map_or("", String::as_str);
                    out.push(format!("{}{attributes} {name}", value_type(scalar)));
                    argument += 1;
                }
                Pass::Slice(slice) => {
                    let (start, length) = (format!("%arg{argument}"), format!("%arg{}", argument + 1));
                    out.push(format!("ptr {} {start}", slice.attributes()));
                    out.push(format!("i64 {length}"));
                    argument += 2;
                }
                Pass::Pointer => {
                    let name = format!("%arg{argument}");
                    out.push(format!("ptr nocapture readonly {name}"));
                    argument += 1;
                }
            }
        }
        out.join(", ")
    }

    fn prologue(&mut self, function: &Function) -> Result<()> {
        let mut argument = 0;
        if self.result_pass == Pass::Pointer {
            self.parameters.push("ptr %result".to_string());
        }
        let all: Vec<Ty> = function.parameters.iter().chain(function.variables.iter()).copied().collect();
        for (local, &ty) in all.iter().enumerate() {
            let concrete = self.resolve(ty)?;
            let layout = self.module.layout(concrete)?;
            let slot = if layout.size == 0 { None } else { Some(self.alloca(layout.size, layout.align)) };
            if local < function.parameters.len() {
                match self.parameter_passes[local] {
                    Pass::Skip => {
                        self.scalar_param_args.push(None);
                    }
                    Pass::Scalar(scalar) => {
                        let name = format!("%arg{argument}");
                        let attributes = self.reference_attributes.get(local).map_or("", String::as_str);
                        self.parameters.push(format!("{}{attributes} {name}", value_type(scalar)));
                        let stored = self.memory_form(scalar, &name);
                        writeln!(self.allocas, "  store {} {stored}, ptr {}", memory_type(scalar), slot.as_ref().unwrap()).unwrap();
                        self.scalar_param_args.push(Some((scalar, name)));
                        argument += 1;
                    }
                    Pass::Slice(slice) => {
                        let (start, length) = (format!("%arg{argument}"), format!("%arg{}", argument + 1));
                        self.parameters.push(format!("ptr {} {start}", slice.attributes()));
                        self.parameters.push(format!("i64 {length}"));
                        let slot = slot.as_ref().unwrap();
                        writeln!(self.allocas, "  %{}.start = getelementptr inbounds i8, ptr {slot}, i64 {}", &start[1..], slice.start_offset).unwrap();
                        writeln!(self.allocas, "  store ptr {start}, ptr %{}.start", &start[1..]).unwrap();
                        writeln!(self.allocas, "  %{}.length = getelementptr inbounds i8, ptr {slot}, i64 {}", &start[1..], slice.length_offset).unwrap();
                        writeln!(self.allocas, "  store i64 {length}, ptr %{}.length", &start[1..]).unwrap();
                        self.scalar_param_args.push(None);
                        argument += 2;
                    }
                    Pass::Pointer => {
                        let name = format!("%arg{argument}");
                        // `{name}` is only read by the prologue memcpy below and never written or captured.
                        self.parameters.push(format!("ptr nocapture readonly {name}"));
                        let slot = slot.as_ref().unwrap();
                        for (offset, size) in self.stretches(&layout) {
                            let (to, from) = if offset == 0 {
                                (slot.clone(), name.clone())
                            } else {
                                let (to, from) = (format!("{slot}.at{offset}"), format!("{name}.at{offset}"));
                                writeln!(self.allocas, "  {to} = getelementptr i8, ptr {slot}, i64 {offset}").unwrap();
                                writeln!(self.allocas, "  {from} = getelementptr i8, ptr {name}, i64 {offset}").unwrap();
                                (to, from)
                            };
                            let align = align_at(layout.align, offset);
                            writeln!(
                                self.allocas,
                                "  call void @llvm.memcpy.p0.p0.i64(ptr align {align} {to}, ptr align {align} {from}, i64 {size}, i1 false)"
                            )
                            .unwrap();
                        }
                        self.scalar_param_args.push(None);
                        argument += 1;
                    }
                }
            }
            self.locals.push(LocalSlot { ty: concrete, layout, slot });
        }
        self.module.declare("declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)");
        self.module.declare("declare void @llvm.trap()");
        self.module.declare_abort("@rattle_unsupported");
        Ok(())
    }

    fn memory_form(&mut self, ty: Ty, value: &str) -> String {
        if ty == Ty::Bool {
            if value == "true" || value == "false" {
                return if value == "true" { "1".into() } else { "0".into() };
            }
            let widened = self.fresh_alloca_free();
            writeln!(self.allocas, "  {widened} = zext i1 {value} to i8").unwrap_or(());
            widened
        } else {
            value.to_string()
        }
    }

    fn fresh_alloca_free(&mut self) -> String {
        self.fresh()
    }

    fn widen_bool(&mut self, value: &str) -> String {
        match value {
            "true" => "1".to_string(),
            "false" => "0".to_string(),
            _ => {
                let widened = self.fresh();
                self.line(&format!("{widened} = zext i1 {value} to i8"));
                widened
            }
        }
    }

    fn store_scalar(&mut self, ty: Ty, value: &str, pointer: &str, align: u64) {
        if ty == Ty::Unit {
            return;
        }
        let stored = if ty == Ty::Bool { self.widen_bool(value) } else { value.to_string() };
        self.line(&format!("store {} {stored}, ptr {pointer}, align {align}", memory_type(ty)));
    }

    fn load_scalar(&mut self, ty: Ty, pointer: &str, align: u64) -> String {
        if ty == Ty::Unit {
            return "zeroinitializer".to_string();
        }
        let loaded = self.fresh();
        self.line(&format!("{loaded} = load {}, ptr {pointer}, align {align}", memory_type(ty)));
        if ty == Ty::Bool {
            let narrowed = self.fresh();
            self.line(&format!("{narrowed} = trunc i8 {loaded} to i1"));
            return narrowed;
        }
        loaded
    }

    fn copy_bytes(&mut self, to: &str, from: &str, size: u64, align: u64) {
        if size == 0 {
            return;
        }
        self.line(&format!(
            "call void @llvm.memcpy.p0.p0.i64(ptr align {align} {to}, ptr align {align} {from}, i64 {size}, i1 false)"
        ));
    }

    /// The parts of a value that a copy of it must move.
    fn stretches(&mut self, layout: &Layout) -> Vec<(u64, u64)> {
        match self.module.unwind {
            Some(_) => layout.stretches(|field| self.module.layout(field).ok().map(|field| field.size)),
            None => vec![(0, layout.size)],
        }
    }

    /// Copies a value whose source is its own stack slot or shares no byte with the target.
    ///
    /// In a program that unwinds, a value being built stays in memory for its landing pad, and LLVM splits
    /// that memory where the copies of it end. A copy of the padding too would join the field after it to
    /// the padding, and each load of such a piece would wait for the store of the field.
    fn copy_value(&mut self, copy: &str, layout: &Layout, (to, to_align): (&str, u64), (from, from_align): (&str, u64)) {
        for (offset, size) in self.stretches(layout) {
            let (to_align, from_align) = (align_at(to_align, offset), align_at(from_align, offset));
            let (to, from) = (self.offset_pointer(to, offset), self.offset_pointer(from, offset));
            self.line(&format!(
                "call void @llvm.{copy}.p0.p0.i64(ptr align {to_align} {to}, ptr align {from_align} {from}, i64 {size}, i1 false)"
            ));
        }
    }

    /// Tells LLVM that a pointer reread as a reference is not null: the semantics decode a `non_null`
    /// below 1 as a fault (`Layout/Scalars.antt`), so a run with no fault never holds one, which is
    /// the same fact a reference parameter's `nonnull` states and, unlike that attribute, outlives inlining.
    fn assume_nonnull(&mut self, pointer: &str, reborrow: bool) {
        self.module.declare("declare void @llvm.assume(i1 noundef)");
        if reborrow {
            // LLVM 19 keeps even redundant nonnull bundles on reborrowed references
            // after inlining. They can prevent it inferring nocapture and readonly
            // for the owner. A comparison folds away when the fact is already known.
            let condition = self.fresh();
            self.line(&format!("{condition} = icmp ne ptr {pointer}, null"));
            self.line(&format!("call void @llvm.assume(i1 {condition})"));
        } else {
            self.line(&format!("call void @llvm.assume(i1 true) [ \"nonnull\"(ptr {pointer}) ]"));
        }
    }

    fn value_at(&mut self, ty: Concrete, pointer: &str, align: Option<u64>) -> Result<Value> {
        let layout = self.module.layout(ty)?;
        if layout.size == 0 {
            return Ok(Value::Empty);
        }
        if let Some(scalar) = self.concrete_scalar(ty) {
            let loaded = self.load_scalar(scalar, pointer, align.unwrap_or(layout.align));
            return Ok(Value::Scalar(scalar, loaded));
        }
        let copy = self.alloca(layout.size, layout.align);
        let align = align.unwrap_or(layout.align).min(layout.align);
        self.copy_value("memcpy", &layout, (&copy, layout.align), (pointer, align));
        Ok(Value::Memory(ty, copy))
    }

    fn put_at(&mut self, ty: Concrete, pointer: &str, value: &Value, align: Option<u64>) -> Result<()> {
        let layout = self.module.layout(ty)?;
        let align = align.unwrap_or(layout.align);
        match value {
            Value::Empty => {}
            Value::Scalar(scalar, text) => {
                let scalar = *scalar;
                let text = text.clone();
                self.store_scalar(scalar, &text, pointer, align);
            }
            Value::Memory(_, from) => {
                let from = from.clone();
                self.copy_value("memmove", &layout, (pointer, align), (&from, align));
                self.module.declare("declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)");
            }
        }
        Ok(())
    }

    fn operand(&mut self, operand: &Operand) -> Result<Value> {
        match operand {
            Operand::Copy(local) => {
                let slot = self.locals.get(*local as usize).ok_or_else(|| format!("no local {local}"))?;
                let (ty, slot, size) = (slot.ty, slot.slot.clone(), slot.layout.size);
                if size == 0 {
                    return Ok(Value::Empty);
                }
                let slot = slot.unwrap();
                if let (Some(lane), Node::Simd(lane_ty, _)) = (self.lane, self.module.terms.node(ty).clone()) {
                    let size = self.module.layout(lane_ty)?.size;
                    let at = self.offset_pointer(&slot, lane * size);
                    return self.value_at(lane_ty, &at, None);
                }
                if let Some(scalar) = self.concrete_scalar(ty) {
                    let align = self.locals[*local as usize].layout.align;
                    return Ok(Value::Scalar(scalar, self.load_scalar(scalar, &slot, align)));
                }
                Ok(Value::Memory(ty, slot))
            }
            Operand::Constant(ty, bits) => {
                let concrete = self.resolve(*ty)?;
                match self.module.terms.node(concrete).clone() {
                    Node::Scalar(Ty::Unit) => Ok(Value::Empty),
                    Node::Scalar(scalar) => Ok(Value::Scalar(scalar, constant_text(scalar, *bits))),
                    _ => {
                        let layout = self.module.layout(concrete)?;
                        if layout.size == 0 {
                            return Ok(Value::Empty);
                        }
                        let memory = self.alloca(layout.size, layout.align);
                        let width = layout.size.min(16) as u32 * 8;
                        self.line(&format!("store i{width} {}, ptr {memory}", constant_text(Ty::Int(IntTy::U128), *bits).replace("i128", "")));
                        Ok(Value::Memory(concrete, memory))
                    }
                }
            }
        }
    }

    fn operand_type(&mut self, operand: &Operand) -> Result<Concrete> {
        match operand {
            Operand::Copy(local) => Ok(self.locals.get(*local as usize).ok_or("no such local")?.ty),
            Operand::Constant(ty, _) => self.resolve(*ty),
        }
    }

    fn scalar_operand(&mut self, operand: &Operand) -> Result<(Ty, String)> {
        match self.operand(operand)? {
            Value::Scalar(ty, text) => Ok((ty, text)),
            Value::Empty => Ok((Ty::Unit, "zeroinitializer".into())),
            Value::Memory(ty, _) => Err(format!("{} used as a scalar", self.module.terms.describe(ty))),
        }
    }

    fn pointer_operand(&mut self, operand: &Operand) -> Result<String> {
        let (ty, text) = self.scalar_operand(operand)?;
        if is_pointer(ty) {
            Ok(text)
        } else if is_integer(ty) {
            let converted = self.fresh();
            self.line(&format!("{converted} = inttoptr {} {text} to ptr", value_type(ty)));
            Ok(converted)
        } else {
            Err(format!("{ty:?} used as a pointer"))
        }
    }

    fn integer_operand(&mut self, operand: &Operand, width: u32) -> Result<String> {
        let (ty, text) = self.scalar_operand(operand)?;
        Ok(self.convert_integer(ty, &text, width, false))
    }

    fn convert_integer(&mut self, ty: Ty, text: &str, width: u32, signed: bool) -> String {
        let from = bits_of(ty);
        if is_pointer(ty) {
            let converted = self.fresh();
            self.line(&format!("{converted} = ptrtoint ptr {text} to i{width}"));
            return converted;
        }
        if from == width && ty != Ty::Bool {
            return text.to_string();
        }
        let source = if ty == Ty::Bool { "i1".to_string() } else { format!("i{from}") };
        let op = if from > width {
            "trunc"
        } else if signed && ty != Ty::Bool {
            "sext"
        } else {
            "zext"
        };
        if from == width && ty == Ty::Bool {
            return text.to_string();
        }
        let converted = self.fresh();
        self.line(&format!("{converted} = {op} {source} {text} to i{width}"));
        converted
    }

    fn coerce(&mut self, value: Value, target: Concrete) -> Result<Value> {
        let Some(want) = self.concrete_scalar(target) else {
            return Ok(value);
        };
        match value {
            Value::Scalar(have, text) if have != want && value_type(have) != value_type(want) => {
                if (is_integer(want) || want == Ty::Bool) && (is_integer(have) || have == Ty::Bool) {
                    if want == Ty::Bool {
                        let converted = self.fresh();
                        self.line(&format!("{converted} = icmp ne {} {text}, 0", value_type(have)));
                        return Ok(Value::Scalar(want, converted));
                    }
                    let converted = self.convert_integer(have, &text, bits_of(want), is_signed(have));
                    return Ok(Value::Scalar(want, converted));
                }
                if is_pointer(want) && is_integer(have) {
                    let converted = self.fresh();
                    self.line(&format!("{converted} = inttoptr {} {text} to ptr", value_type(have)));
                    return Ok(Value::Scalar(want, converted));
                }
                if is_integer(want) && is_pointer(have) {
                    let converted = self.fresh();
                    self.line(&format!("{converted} = ptrtoint ptr {text} to {}", value_type(want)));
                    return Ok(Value::Scalar(want, converted));
                }
                Err(format!("a {have:?} where a {want:?} goes"))
            }
            Value::Scalar(_, text) => Ok(Value::Scalar(want, text)),
            other => Ok(other),
        }
    }

    fn write_local(&mut self, local: Local, value: Value) -> Result<()> {
        let slot = &self.locals[local as usize];
        let (ty, slot_name, align) = (slot.ty, slot.slot.clone(), slot.layout.align);
        let Some(slot_name) = slot_name else {
            return Ok(());
        };
        let value = self.coerce(value, ty)?;
        self.put_at(ty, &slot_name, &value, Some(align))
    }

    fn body(&mut self, body: &[Statement]) -> Result<()> {
        let mut index = 0;
        while index < body.len() {
            let rest = &body[index..];
            if let Some(written) = self.unwinding_statement(rest)? {
                index += written;
            } else if let Some(written) = self.narrow_offset(rest)? {
                index += written;
            } else {
                self.statement(&rest[0])?;
                index += 1;
            }
        }
        Ok(())
    }

    /// Keep a truncated offset separate from the wide add used to address
    /// an element. Otherwise LLVM can share the induction variable and
    /// repeatedly pack pointer-width lanes into short elements.
    fn narrow_offset(&mut self, rest: &[Statement]) -> Result<Option<usize>> {
        let [Statement::Assign(sum, Rvalue::Binary(BinaryOp::Add(Mode::Wrapping), wide, a, b)), tail @ ..] = rest
            else { return Ok(None) };
        let (input, constant, offset) = match (a, b) {
            (input @ Operand::Copy(_), Operand::Constant(ty, n))
            | (Operand::Constant(ty, n), input @ Operand::Copy(_)) => (input, ty, n),
            _ => return Ok(None),
        };
        // Rust lowering can introduce a temporary between the add and cast.
        let (source, tail, count) = match tail {
            [Statement::Assign(tmp, Rvalue::Operand(Operand::Copy(local))), tail @ ..] if local == sum =>
                (tmp, tail, 3),
            _ => (sum, tail, 2),
        };
        let [Statement::Assign(dst, Rvalue::TruncatingCast(from, to, Operand::Copy(value))), ..] = tail
            else { return Ok(None) };
        if source != value || wide != from || constant != wide
            || !is_integer(*wide) || !is_integer(*to) || bits_of(*wide) <= bits_of(*to)
            || self.lane.is_some()
        {
            return Ok(None);
        }
        let input_ty = self.operand_type(input)?;
        if [input_ty, self.locals[*sum as usize].ty, self.locals[*source as usize].ty]
            .iter().any(|&ty| self.concrete_scalar(ty) != Some(*wide))
        {
            return Ok(None);
        }
        // Read before a possible reassignment of the input, and preserve
        // every wide result. Only the cast changes. NarrowOffset.antt
        // proves the low bits agree even when the wider addition wraps.
        let (_, x) = self.scalar_operand(input)?;
        for statement in &rest[..count - 1] {
            self.statement(statement)?;
        }
        let low = self.convert_integer(*wide, &x, bits_of(*to), false);
        let result = self.fresh();
        self.line(&format!("{result} = add {} {low}, {}", value_type(*to), constant_text(*to, *offset)));
        self.write_local(*dst, Value::Scalar(*to, result))?;
        Ok(Some(count))
    }

    fn statement(&mut self, statement: &Statement) -> Result<()> {
        // Follow into_iter() through the storage binding in a lowered for
        // loop. Any intervening use could already have consumed an item.
        self.fresh_pair = match (self.fresh_pair, statement) {
            (pair, Statement::Block(_) | Statement::WithStorage(..) | Statement::Loop(_)) => pair,
            (Some(value), Statement::Store(Place { pointer: Operand::Copy(local), projections, .. }, Operand::Copy(from)))
                if value == *from && projections.is_empty() => Some(*local),
            _ => None,
        };
        match statement {
            Statement::Assign(target, rvalue) => {
                let target_ty = self.locals[*target as usize].ty;
                let value = self.rvalue(rvalue, target_ty)?;
                if let Value::Scalar(Ty::RawPointer, pointer) = &value
                    && self.concrete_scalar(target_ty) == Some(Ty::NonNull)
                {
                    // An enclosing stack slot already has its own allocation.
                    // Keep its bundle. Folding those comparisons too caused
                    // spills in an LLVM 19 decode loop (docs/llvm-backend.md).
                    let reborrow = matches!(rvalue,
                        Rvalue::AddressOf(Place { pointer: Operand::Copy(src), projections, .. })
                        if self.concrete_scalar(self.locals[*src as usize].ty) == Some(Ty::NonNull)
                            && !self.storage.contains(src)
                            && projections.iter().all(|p| matches!(p, Projection::Field(..))));
                    self.assume_nonnull(pointer, reborrow);
                }
                self.write_local(*target, value)
            }
            Statement::Store(place, operand) => {
                let (pointer, ty, align) = self.place(place)?;
                let value = self.operand(operand)?;
                let value = self.coerce(value, ty)?;
                self.put_at(ty, &pointer, &value, align)
            }
            Statement::Vector(target, op) => self.vector(*target, op),
            Statement::Bulk(target, op, operands) => self.bulk(*target, *op, operands),
            Statement::Call(target, callee, arguments) => self.call(*target, callee, arguments),
            Statement::ReadConstant(target, witness, trait_id, index) => {
                let target_ty = self.locals[*target as usize].ty;
                let value = self.read_constant(*witness, *trait_id, *index, target_ty)?;
                self.write_local(*target, value)
            }
            Statement::WithStorage(local, ty, body) => {
                let concrete = self.resolve(*ty)?;
                let layout = self.module.layout(concrete)?;
                let memory = self.alloca(layout.size, layout.align);
                self.write_local(*local, Value::Scalar(Ty::RawPointer, memory))?;
                self.storage.push(*local);
                let result = self.body(body);
                self.storage.pop();
                result
            }
            Statement::WithWitness(table, trait_id, terms, variables, body) => self.open_witness(table, *trait_id, terms, variables, body),
            Statement::Cond(test, on_true, on_false) => {
                let (ty, test) = self.scalar_operand(test)?;
                let test = if ty == Ty::Bool { test } else { self.convert_integer(ty, &test, 1, false) };
                let (yes, no, join) = (self.label(), self.label(), self.label());
                let prof = match (self.ends_in_cold_or_trap(on_true), self.ends_in_cold_or_trap(on_false)) {
                    (true, false) => ", !prof !0",
                    (false, true) => ", !prof !1",
                    _ => "",
                };
                self.terminate(&format!("br i1 {test}, label %{yes}, label %{no}{prof}"));
                self.start_block(&yes);
                self.body(on_true)?;
                if !self.terminated {
                    self.terminate(&format!("br label %{join}"));
                }
                self.start_block(&no);
                self.body(on_false)?;
                self.start_block(&join);
                Ok(())
            }
            Statement::Switch(test, arms, otherwise) => {
                let (ty, test) = self.scalar_operand(test)?;
                let width = bits_of(ty).max(1);
                let int_type = if ty == Ty::Bool { "i1".to_string() } else { format!("i{width}") };
                let test = if is_pointer(ty) { self.convert_integer(ty, &test, 64, false) } else { test };
                let int_type = if is_pointer(ty) { "i64".to_string() } else { int_type };
                let join = self.label();
                let default = self.label();
                let labels: Vec<String> = arms.iter().map(|_| self.label()).collect();
                let mut cases = String::new();
                let mut seen = BTreeSet::new();
                for (arm, label) in arms.iter().zip(&labels) {
                    for &key in &arm.keys {
                        let masked = if width >= 128 { key } else { key & ((1u128 << width) - 1) };
                        if seen.insert(masked) {
                            let value = if ty == Ty::Bool { (masked & 1).to_string() } else { constant_text(Ty::Int(int_of_width(width)), masked) };
                            write!(cases, " {int_type} {value}, label %{label}").unwrap();
                        }
                    }
                }
                self.terminate(&format!("switch {int_type} {test}, label %{default} [{cases} ]"));
                for (arm, label) in arms.iter().zip(&labels) {
                    self.start_block(label);
                    self.body(&arm.body)?;
                    if !self.terminated {
                        self.terminate(&format!("br label %{join}"));
                    }
                }
                self.start_block(&default);
                self.body(otherwise)?;
                self.start_block(&join);
                Ok(())
            }
            Statement::Block(body) => {
                let end = self.label();
                self.scopes.push(Scope::Block(end.clone()));
                self.body(body)?;
                self.scopes.pop();
                self.start_block(&end);
                Ok(())
            }
            Statement::Loop(body) => {
                let top = self.label();
                self.start_block(&top);
                let hint = self.loop_hint(body);
                self.scopes.push(Scope::Loop { top, hint });
                self.body(body)?;
                if !self.terminated {
                    self.branch_to_scope(self.scopes.len() - 1);
                }
                self.scopes.pop();
                Ok(())
            }
            Statement::Exit(depth) => {
                let index = self.scopes.len().checked_sub(1 + *depth as usize).ok_or("an exit past the function")?;
                self.branch_to_scope(index);
                Ok(())
            }
            Statement::Return(operand) => {
                let value = self.operand(operand)?;
                match (self.result_pass, value) {
                    (Pass::Scalar(want), value) => {
                        let wanted = self.module.terms.scalar(want);
                        let value = self.coerce(value, wanted)?;
                        let Value::Scalar(_, text) = value else {
                            return Err("a scalar function returns memory".into());
                        };
                        if let Some(range) = self.proof_facts.as_ref().and_then(|f| f.ret_range) {
                            self.emit_int_range_assume(want, &text, range);
                        }
                        self.terminate(&format!("ret {} {text}", value_type(want)));
                    }
                    (Pass::Pointer, Value::Memory(ty, from)) => {
                        let layout = self.module.layout(ty)?;
                        self.copy_value("memcpy", &layout, ("%result", layout.align), (&from, layout.align));
                        self.terminate("ret void");
                    }
                    (Pass::Pointer, Value::Scalar(..)) => return Err("returning a scalar into memory".into()),
                    _ => self.terminate("ret void"),
                }
                Ok(())
            }
            Statement::Label(label) => {
                let index = *label as usize;
                if !self.storage.is_empty() || index >= self.resume_labels.len() {
                    return Ok(());
                }
                if self.witness_choices > 0 {
                    return Err("a resume label inside a witness opened for several tables".into());
                }
                let Some(block) = self.resume_labels[index].take() else {
                    return Ok(());
                };
                if !self.terminated {
                    self.terminate(&format!("br label %{block}"));
                }
                self.start_block(&block);
                Ok(())
            }
            Statement::Abort(kind) => {
                if self.proof_facts.as_ref().is_some_and(|f| f.unreachable_trap) {
                    self.terminate("unreachable");
                } else {
                    self.abort_with(*kind);
                }
                Ok(())
            }
            Statement::Unreachable => {
                self.line("call void @llvm.trap()");
                self.terminate("unreachable");
                Ok(())
            }
        }
    }

    fn place(&mut self, place: &Place) -> Result<(String, Concrete, Option<u64>)> {
        let mut pointer = self.pointer_operand(&place.pointer)?;
        let mut ty = self.resolve(place.ty)?;
        let mut unaligned = false;
        for projection in &place.projections {
            let layout = self.module.layout(ty)?;
            match projection {
                Projection::Field(variant, field) => {
                    let shape = layout
                        .variants()
                        .get(*variant as usize)
                        .ok_or_else(|| format!("no variant {variant} of {}", self.module.terms.describe(ty)))?;
                    let offset = *shape.offsets.get(*field as usize).ok_or("no such field")?;
                    let field_ty = shape.fields[*field as usize];
                    pointer = self.offset_pointer(&pointer, offset);
                    ty = field_ty;
                }
                Projection::Element(index) => {
                    let element = match &layout.shape {
                        Shape::Array { element, .. } => *element,
                        Shape::Simd { lane, .. } => *lane,
                        _ => return Err("an element of a non-array".into()),
                    };
                    let size = self.module.layout(element)?.size;
                    let index = self.integer_operand(index, 64)?;
                    pointer = self.index_pointer(&pointer, &index, size);
                    ty = element;
                }
                Projection::Further(count) => {
                    let count = self.integer_operand(count, 64)?;
                    pointer = self.index_pointer(&pointer, &count, layout.size);
                }
                Projection::Unaligned => unaligned = true,
            }
        }
        Ok((pointer, ty, if unaligned { Some(1) } else { None }))
    }

    fn offset_pointer(&mut self, pointer: &str, offset: u64) -> String {
        if offset == 0 {
            return pointer.to_string();
        }
        let moved = self.fresh();
        // A field may be live even if the base precedes the allocation.
        // See docs/proof-track.md. A type layout alone cannot prove inbounds.
        self.line(&format!("{moved} = getelementptr i8, ptr {pointer}, i64 {offset}"));
        moved
    }

    fn index_pointer(&mut self, pointer: &str, index: &str, size: u64) -> String {
        let moved = self.fresh();
        self.line(&format!("{moved} = getelementptr [{size} x i8], ptr {pointer}, i64 {index}"));
        moved
    }

    fn tag_of(&mut self, ty: Concrete, pointer: &str) -> Result<String> {
        let layout = self.module.layout(ty)?;
        let variants = layout.variants().to_vec();
        let Some((offset, size)) = layout.tag_location() else {
            return Ok(layout.untagged().unwrap_or(0).to_string());
        };
        let at = self.offset_pointer(pointer, offset);
        let width = size * 8;
        let tag = self.fresh();
        self.line(&format!("{tag} = load i{width}, ptr {at}, align 1"));
        let fallback = layout.untagged().unwrap_or(0);
        if let Some(run) = TagRun::of(&variants, fallback, width) {
            return Ok(self.variant_in_run(&run, &tag, width, fallback));
        }
        let mut current = fallback.to_string();
        for (index, variant) in variants.iter().enumerate().rev() {
            if let Some(value) = variant.tag {
                let is = self.fresh();
                self.line(&format!("{is} = icmp eq i{width} {tag}, {}", constant_text(Ty::Int(int_of_width(width as u32)), value as u128)));
                let chosen = self.fresh();
                self.line(&format!("{chosen} = select i1 {is}, i32 {index}, i32 {current}"));
                current = chosen;
            }
        }
        Ok(current)
    }

    /// The variant whose tag this is, by its distance from the run's first tag. It gives what
    /// comparing the tag with each variant's in turn would, for every tag.
    fn variant_in_run(&mut self, run: &TagRun, tag: &str, width: u64, fallback: u32) -> String {
        let int = Ty::Int(int_of_width(width as u32));
        let mut distance = tag.to_string();
        if run.first_tag != 0 {
            distance = self.fresh();
            self.line(&format!("{distance} = sub i{width} {tag}, {}", constant_text(int, run.first_tag as u128)));
        }
        let mut variant = distance.clone();
        if width != 32 {
            variant = self.fresh();
            let resize = if width < 32 { "zext" } else { "trunc" };
            self.line(&format!("{variant} = {resize} i{width} {distance} to i32"));
        }
        if run.first_variant != 0 {
            let moved = self.fresh();
            self.line(&format!("{moved} = add i32 {variant}, {}", run.first_variant));
            variant = moved;
        }
        if width < 64 && run.length == 1 << width {
            return variant;
        }
        let (within, chosen) = (self.fresh(), self.fresh());
        self.line(&format!("{within} = icmp ult i{width} {distance}, {}", constant_text(int, run.length as u128)));
        self.line(&format!("{chosen} = select i1 {within}, i32 {variant}, i32 {fallback}"));
        chosen
    }

    fn rvalue(&mut self, rvalue: &Rvalue, target: Concrete) -> Result<Value> {
        match rvalue {
            Rvalue::Operand(operand) => self.operand(operand),
            Rvalue::Unary(op, ty, operand) => self.unary(*op, *ty, operand, target),
            Rvalue::Binary(op, ty, left, right) => self.binary(*op, *ty, left, right, target),
            Rvalue::MulAdd(_, ty, a, b, c) => {
                let ty = self.scalar_of(*ty)?;
                let (_, a) = self.scalar_operand(a)?;
                let (_, b) = self.scalar_operand(b)?;
                let (_, c) = self.scalar_operand(c)?;
                let t = value_type(ty);
                let result = self.fresh();
                if is_float(ty) {
                    self.module.declare(&format!("declare {t} @llvm.fma.{}({t}, {t}, {t})", float_suffix(ty)));
                    self.line(&format!("{result} = call {t} @llvm.fma.{}({t} {a}, {t} {b}, {t} {c})", float_suffix(ty)));
                } else {
                    let product = self.fresh();
                    self.line(&format!("{product} = mul {t} {a}, {b}"));
                    self.line(&format!("{result} = add {t} {product}, {c}"));
                }
                Ok(Value::Scalar(ty, result))
            }
            Rvalue::Cast(from, to, operand) => self.cast(*from, *to, operand, CastKind::Exact),
            Rvalue::TruncatingCast(from, to, operand) => self.cast(*from, *to, operand, CastKind::Truncating),
            Rvalue::SaturatingCast(from, to, operand) => self.cast(*from, *to, operand, CastKind::Saturating),
            Rvalue::RoundingCast(_, from, to, operand) => self.cast(*from, *to, operand, CastKind::Exact),
            Rvalue::BitCast(from, to, operand) => {
                let to = self.scalar_of(*to)?;
                let _ = self.scalar_of(*from)?;
                let (have, text) = self.scalar_operand(operand)?;
                let result = self.fresh();
                self.line(&format!("{result} = bitcast {} {text} to {}", value_type(have), value_type(to)));
                Ok(Value::Scalar(to, result))
            }
            Rvalue::ChooseBits(format, operand) => {
                let (_, text) = self.scalar_operand(operand)?;
                Ok(Value::Scalar(Ty::Float(*format), text))
            }
            Rvalue::Construct(ty, variant, operands) => {
                let concrete = self.resolve(*ty)?;
                self.construct(concrete, *variant, operands)
            }
            Rvalue::Extract(operand, variant, field) => {
                let value = self.operand(operand)?;
                let (ty, pointer) = match value {
                    Value::Memory(ty, pointer) => (ty, pointer),
                    Value::Empty => return Ok(Value::Empty),
                    other => return Err(format!("extracting field {field} of variant {variant} from {other:?}")),
                };
                let layout = self.module.layout(ty)?;
                let shape = layout.variants().get(*variant as usize).ok_or("no such variant")?.clone();
                let field_ty = shape.fields[*field as usize];
                let at = self.offset_pointer(&pointer, shape.offsets[*field as usize]);
                self.value_at(field_ty, &at, None)
            }
            Rvalue::VariantOf(operand) => match self.operand(operand)? {
                Value::Memory(ty, pointer) => Ok(Value::Scalar(Ty::Int(IntTy::U32), self.tag_of(ty, &pointer)?)),
                _ => {
                    let ty = self.operand_type(operand)?;
                    let sole = self.module.layout(ty)?.untagged().unwrap_or(0);
                    Ok(Value::Scalar(Ty::Int(IntTy::U32), sole.to_string()))
                }
            },
            Rvalue::Load(place) => {
                let (pointer, ty, align) = self.place(place)?;
                self.value_at(ty, &pointer, align)
            }
            Rvalue::AddressOf(place) => {
                let (pointer, _, _) = self.place(place)?;
                Ok(Value::Scalar(Ty::RawPointer, pointer))
            }
            Rvalue::VariantAt(place) => {
                let (pointer, ty, _) = self.place(place)?;
                Ok(Value::Scalar(Ty::Int(IntTy::U32), self.tag_of(ty, &pointer)?))
            }
            Rvalue::SizeOf(ty) => {
                let concrete = self.resolve(*ty)?;
                let size = self.module.layout(concrete)?.size;
                Ok(Value::Scalar(Ty::Usize, size.to_string()))
            }
            Rvalue::AlignOf(ty) => {
                let concrete = self.resolve(*ty)?;
                let align = self.module.layout(concrete)?.align;
                Ok(Value::Scalar(Ty::Usize, align.to_string()))
            }
            Rvalue::SizeFrom(argument) | Rvalue::AlignFrom(argument) => {
                let is_size = matches!(rvalue, Rvalue::SizeFrom(_));
                match argument {
                    GenericArg::Known(index) => {
                        let concrete = self.module.terms.lookup(&self.environment, *index)?;
                        let layout = self.module.layout(concrete)?;
                        Ok(Value::Scalar(Ty::Usize, if is_size { layout.size } else { layout.align }.to_string()))
                    }
                    GenericArg::FromTable(table) => {
                        let table = self.pointer_operand(table)?;
                        let at = self.offset_pointer(&table, if is_size { 0 } else { 8 });
                        let loaded = self.fresh();
                        self.line(&format!("{loaded} = load i64, ptr {at}, align 8"));
                        Ok(Value::Scalar(Ty::Usize, loaded))
                    }
                    GenericArg::TablePart(table, part) => {
                        let table = self.pointer_operand(table)?;
                        let query = self.module.part_query(*part, is_size);
                        let loaded = self.fresh();
                        self.line(&format!("{loaded} = call i64 {query}(ptr {table})"));
                        Ok(Value::Scalar(Ty::Usize, loaded))
                    }
                }
            }
            Rvalue::ConstValue(index) => {
                let concrete = self.module.terms.lookup(&self.environment, *index)?;
                let value = self.module.terms.as_const(concrete)?;
                Ok(Value::Scalar(Ty::Usize, value.to_string()))
            }
            Rvalue::IsSame(a, b) => match (a, b) {
                (GenericArg::Known(a), GenericArg::Known(b)) => {
                    let a = self.module.terms.lookup(&self.environment, *a)?;
                    let b = self.module.terms.lookup(&self.environment, *b)?;
                    let same = match (self.module.identity_type(a), self.module.identity_type(b)) {
                        (Some(ta), Some(tb)) => ta == tb,
                        _ => a == b,
                    };
                    Ok(Value::Scalar(Ty::Bool, same.to_string()))
                }
                _ => {
                    let a = self.table_of_argument(a)?;
                    let b = self.table_of_argument(b)?;
                    let same = self.fresh();
                    self.line(&format!("{same} = icmp eq ptr {a}, {b}"));
                    Ok(Value::Scalar(Ty::Bool, same))
                }
            },
            Rvalue::FunctionPointer(callee) => {
                let (instance, _) = self.static_callee(callee)?;
                Ok(Value::Scalar(Ty::RawPointer, self.module.instance_name(instance)))
            }
            Rvalue::CFunctionPointer(id) => {
                if !self.module.program.functions.contains_key(id)
                    && let Some(symbol) = self.module.program.foreign_symbols.get(id).cloned()
                {
                    self.module.extern_globals.insert(symbol.clone());
                    return Ok(Value::Scalar(Ty::RawPointer, format!("@\"{symbol}\"")));
                }
                let (instance, _) = self.static_callee(&FunctionRef::Function(*id, Vec::new()))?;
                Ok(Value::Scalar(Ty::RawPointer, self.module.instance_name(instance)))
            }
            Rvalue::TablePointer(index) => {
                let witness = self.module.terms.lookup(&self.environment, *index)?;
                Ok(Value::Scalar(Ty::RawPointer, self.module.table_for(witness)))
            }
            Rvalue::StaticPointer(id) => Ok(Value::Scalar(Ty::RawPointer, self.module.static_for(*id))),
            Rvalue::ThreadLocalPointer(id) => {
                let offset = self.module.thread_local_offset(*id)?;
                self.module.declare("declare ptr @rattle_thread_locals()");
                let base = self.fresh();
                self.line(&format!("{base} = call ptr @rattle_thread_locals()"));
                Ok(Value::Scalar(Ty::RawPointer, self.offset_pointer(&base, offset)))
            }
            Rvalue::Intrinsic(intrinsic, operands) => self.intrinsic(intrinsic, operands, target),
        }
    }

    fn construct(&mut self, ty: Concrete, variant: u32, operands: &[Operand]) -> Result<Value> {
        let layout = self.module.layout(ty)?;
        if layout.size == 0 {
            return Ok(Value::Empty);
        }
        let memory = self.alloca(layout.size, layout.align);
        match &layout.shape {
            Shape::Composite { variants, .. } => {
                let shape = variants.get(variant as usize).ok_or("no such variant")?.clone();
                for (index, operand) in operands.iter().enumerate() {
                    let value = self.operand(operand)?;
                    let field_ty = shape.fields[index];
                    let value = self.coerce(value, field_ty)?;
                    let at = self.offset_pointer(&memory, shape.offsets[index]);
                    self.put_at(field_ty, &at, &value, None)?;
                }
                if let (Some((offset, size)), Some(tag)) = (layout.tag_location(), shape.tag) {
                    let at = self.offset_pointer(&memory, offset);
                    self.line(&format!("store i{} {}, ptr {at}, align 1", size * 8, constant_text(Ty::Int(int_of_width(size as u32 * 8)), tag as u128)));
                }
            }
            Shape::Array { element, .. } => {
                let element = *element;
                let size = self.module.layout(element)?.size;
                for (index, operand) in operands.iter().enumerate() {
                    let value = self.operand(operand)?;
                    let value = self.coerce(value, element)?;
                    let at = self.offset_pointer(&memory, index as u64 * size);
                    self.put_at(element, &at, &value, None)?;
                }
            }
            _ => return Err(format!("constructing {}", self.module.terms.describe(ty))),
        }
        Ok(Value::Memory(ty, memory))
    }

    fn unary(&mut self, op: UnaryOp, ty: Ty, operand: &Operand, target: Concrete) -> Result<Value> {
        let ty = self.scalar_of(ty)?;
        let (_, a) = self.scalar_operand(operand)?;
        let t = value_type(ty);
        let result = self.fresh();
        match op {
            UnaryOp::Neg if is_float(ty) => self.line(&format!("{result} = fneg {t} {a}")),
            UnaryOp::Neg => self.line(&format!("{result} = sub {t} 0, {a}")),
            UnaryOp::Not if ty == Ty::Bool => self.line(&format!("{result} = xor i1 {a}, true")),
            UnaryOp::Not => self.line(&format!("{result} = xor {t} {a}, -1")),
            UnaryOp::Abs(_) if is_float(ty) => {
                self.module.declare(&format!("declare {t} @llvm.fabs.{}({t})", float_suffix(ty)));
                self.line(&format!("{result} = call {t} @llvm.fabs.{}({t} {a})", float_suffix(ty)));
            }
            UnaryOp::Abs(_) if !is_signed(ty) => return Ok(Value::Scalar(ty, a)),
            UnaryOp::Abs(Mode::Saturating) => {
                self.module.declare(&format!("declare {t} @llvm.abs.{t}({t}, i1)"));
                let (wrapped, negative) = (self.fresh(), self.fresh());
                self.line(&format!("{wrapped} = call {t} @llvm.abs.{t}({t} {a}, i1 false)"));
                self.line(&format!("{negative} = icmp slt {t} {wrapped}, 0"));
                let largest = (1u128 << (bits_of(ty) - 1)) - 1;
                self.line(&format!("{result} = select i1 {negative}, {t} {largest}, {t} {wrapped}"));
            }
            UnaryOp::Abs(_) => {
                self.module.declare(&format!("declare {t} @llvm.abs.{t}({t}, i1)"));
                self.line(&format!("{result} = call {t} @llvm.abs.{t}({t} {a}, i1 false)"));
            }
            UnaryOp::LeadingZeros | UnaryOp::TrailingZeros => {
                let name = if op == UnaryOp::LeadingZeros { "ctlz" } else { "cttz" };
                self.module.declare(&format!("declare {t} @llvm.{name}.{t}({t}, i1)"));
                self.line(&format!("{result} = call {t} @llvm.{name}.{t}({t} {a}, i1 false)"));
            }
            UnaryOp::CountOnes | UnaryOp::SwapBytes | UnaryOp::ReverseBits => {
                let name = match op {
                    UnaryOp::CountOnes => "ctpop",
                    UnaryOp::SwapBytes => "bswap",
                    _ => "bitreverse",
                };
                if name == "bswap" && t == "i8" {
                    return Ok(Value::Scalar(ty, a));
                }
                self.module.declare(&format!("declare {t} @llvm.{name}.{t}({t})"));
                self.line(&format!("{result} = call {t} @llvm.{name}.{t}({t} {a})"));
            }
            UnaryOp::IsNan => {
                self.line(&format!("{result} = fcmp uno {t} {a}, {a}"));
                return Ok(Value::Scalar(Ty::Bool, result));
            }
            UnaryOp::Canonical => return Ok(Value::Scalar(ty, a)),
            UnaryOp::Sqrt(_) => {
                self.module.declare(&format!("declare {t} @llvm.sqrt.{}({t})", float_suffix(ty)));
                self.line(&format!("{result} = call {t} @llvm.sqrt.{}({t} {a})", float_suffix(ty)));
            }
            UnaryOp::ToWhole(_, rounding) => {
                let name = match rounding {
                    Rounding::TowardZero => "trunc",
                    Rounding::TowardNegative => "floor",
                    Rounding::TowardPositive => "ceil",
                    Rounding::TiesAway => "round",
                    Rounding::TiesEven => "roundeven",
                };
                self.module.declare(&format!("declare {t} @llvm.{name}.{}({t})", float_suffix(ty)));
                self.line(&format!("{result} = call {t} @llvm.{name}.{}({t} {a})", float_suffix(ty)));
            }
        }
        self.coerce(Value::Scalar(ty, result), target)
    }

    fn binary(&mut self, op: BinaryOp, ty: Ty, left: &Operand, right: &Operand, target: Concrete) -> Result<Value> {
        let ty = self.scalar_of(ty)?;
        let (_, a) = self.scalar_operand(left)?;
        let (right_ty, b) = self.scalar_operand(right)?;
        self.binary_values(op, ty, a, right_ty, b, target)
    }

    fn binary_values(&mut self, op: BinaryOp, ty: Ty, a: String, right_ty: Ty, b: String, target: Concrete) -> Result<Value> {
        let t = value_type(ty);
        let signed = is_signed(ty);
        let result = self.fresh();
        if is_float(ty) {
            let instruction = match op {
                BinaryOp::Add(_) => Some("fadd"),
                BinaryOp::Sub(_) => Some("fsub"),
                BinaryOp::Mul(_) => Some("fmul"),
                BinaryOp::Div(_) => Some("fdiv"),
                BinaryOp::Rem(_) => Some("frem"),
                _ => None,
            };
            if let Some(instruction) = instruction {
                self.line(&format!("{result} = {instruction} {t} {a}, {b}"));
                return Ok(Value::Scalar(ty, result));
            }
            let predicate = match op {
                BinaryOp::Eq => Some("oeq"),
                BinaryOp::Ne => Some("une"),
                BinaryOp::Lt => Some("olt"),
                BinaryOp::Le => Some("ole"),
                BinaryOp::Gt => Some("ogt"),
                BinaryOp::Ge => Some("oge"),
                _ => None,
            };
            if let Some(predicate) = predicate {
                self.line(&format!("{result} = fcmp {predicate} {t} {a}, {b}"));
                return Ok(Value::Scalar(Ty::Bool, result));
            }
            match op {
                BinaryOp::Min(_) | BinaryOp::Max(_) => {
                    let (lesser, greater) = if matches!(op, BinaryOp::Min(_)) { (&b, &a) } else { (&a, &b) };
                    let (a_is_nan, b_beats_a, keep_b) = (self.fresh(), self.fresh(), self.fresh());
                    self.line(&format!("{a_is_nan} = fcmp uno {t} {a}, {a}"));
                    self.line(&format!("{b_beats_a} = fcmp olt {t} {lesser}, {greater}"));
                    self.line(&format!("{keep_b} = or i1 {a_is_nan}, {b_beats_a}"));
                    self.line(&format!("{result} = select i1 {keep_b}, {t} {b}, {t} {a}"));
                }
                BinaryOp::Minimum(_) | BinaryOp::Maximum(_) | BinaryOp::CopySign => {
                    let name = match op {
                        BinaryOp::Minimum(_) => "minimum",
                        BinaryOp::Maximum(_) => "maximum",
                        _ => "copysign",
                    };
                    self.module.declare(&format!("declare {t} @llvm.{name}.{}({t}, {t})", float_suffix(ty)));
                    self.line(&format!("{result} = call {t} @llvm.{name}.{}({t} {a}, {t} {b})", float_suffix(ty)));
                }
                _ => return Err(format!("float {op:?}")),
            }
            return Ok(Value::Scalar(ty, result));
        }
        let predicate = |signed: bool, op: BinaryOp| match op {
            BinaryOp::Eq => Some("eq"),
            BinaryOp::Ne => Some("ne"),
            BinaryOp::Lt => Some(if signed { "slt" } else { "ult" }),
            BinaryOp::Le => Some(if signed { "sle" } else { "ule" }),
            BinaryOp::Gt => Some(if signed { "sgt" } else { "ugt" }),
            BinaryOp::Ge => Some(if signed { "sge" } else { "uge" }),
            _ => None,
        };
        if let Some(predicate) = predicate(signed, op) {
            self.line(&format!("{result} = icmp {predicate} {t} {a}, {b}"));
            return Ok(Value::Scalar(Ty::Bool, result));
        }
        let b = if matches!(op, BinaryOp::Shl(_) | BinaryOp::Shr(_) | BinaryOp::RotateLeft | BinaryOp::RotateRight)
            && bits_of(right_ty) != bits_of(ty)
        {
            self.convert_integer(right_ty, &b, bits_of(ty), false)
        } else {
            b
        };
        let width = bits_of(ty);
        let overflow_name = |name: &str| format!("{}{name}", if signed { "s" } else { "u" });
        let no_overflow_fn = self.proof_facts.as_ref().is_some_and(|f| f.no_overflow);
        // Strict arithmetic alone does not witness that an operation
        // cannot overflow. LLVM poison flags need that additional fact.
        let ovf_flag = match (no_overflow_fn, signed) {
            (true, true) => " nsw",
            (true, false) => " nuw",
            (false, _) => "",
        };
        match op {
            BinaryOp::Add(Mode::Saturating) | BinaryOp::Sub(Mode::Saturating) => {
                let name = overflow_name(if matches!(op, BinaryOp::Add(_)) { "add.sat" } else { "sub.sat" });
                self.module.declare(&format!("declare {t} @llvm.{name}.{t}({t}, {t})"));
                self.line(&format!("{result} = call {t} @llvm.{name}.{t}({t} {a}, {t} {b})"));
            }
            BinaryOp::Add(_) => self.line(&format!("{result} = add{ovf_flag} {t} {a}, {b}")),
            BinaryOp::Sub(_) => self.line(&format!("{result} = sub{ovf_flag} {t} {a}, {b}")),
            BinaryOp::Mul(Mode::Saturating) => {
                let name = overflow_name("mul.with.overflow");
                self.module.declare(&format!("declare {{{t}, i1}} @llvm.{name}.{t}({t}, {t})"));
                let pair = self.fresh();
                self.line(&format!("{pair} = call {{{t}, i1}} @llvm.{name}.{t}({t} {a}, {t} {b})"));
                let (product, overflowed) = (self.fresh(), self.fresh());
                self.line(&format!("{product} = extractvalue {{{t}, i1}} {pair}, 0"));
                self.line(&format!("{overflowed} = extractvalue {{{t}, i1}} {pair}, 1"));
                let limit = if signed {
                    let (sign, negative) = (self.fresh(), self.fresh());
                    self.line(&format!("{sign} = xor {t} {a}, {b}"));
                    self.line(&format!("{negative} = icmp slt {t} {sign}, 0"));
                    let limit = self.fresh();
                    let max = (1u128 << (width - 1)) - 1;
                    self.line(&format!("{limit} = select i1 {negative}, {t} {}, {t} {max}", constant_text(Ty::Int(int_of_width(width)), 1u128 << (width - 1))));
                    limit
                } else {
                    "-1".to_string()
                };
                self.line(&format!("{result} = select i1 {overflowed}, {t} {limit}, {t} {product}"));
            }
            BinaryOp::Mul(_) => self.line(&format!("{result} = mul{ovf_flag} {t} {a}, {b}")),
            BinaryOp::Div(mode) | BinaryOp::Rem(mode) => {
                let is_div = matches!(op, BinaryOp::Div(_));
                if !signed || mode == Mode::Strict || no_overflow_fn {
                    let instruction = match (is_div, signed) {
                        (true, true) => "sdiv",
                        (true, false) => "udiv",
                        (false, true) => "srem",
                        (false, false) => "urem",
                    };
                    self.line(&format!("{result} = {instruction} {t} {a}, {b}"));
                } else {
                    let minus_one = self.fresh();
                    self.line(&format!("{minus_one} = icmp eq {t} {b}, -1"));
                    let safe = self.fresh();
                    self.line(&format!("{safe} = select i1 {minus_one}, {t} 1, {t} {b}"));
                    let plain = self.fresh();
                    self.line(&format!("{plain} = {} {t} {a}, {safe}", if is_div { "sdiv" } else { "srem" }));
                    let special = if !is_div {
                        "0".to_string()
                    } else if mode == Mode::Saturating {
                        self.module.declare(&format!("declare {t} @llvm.ssub.sat.{t}({t}, {t})"));
                        let negated = self.fresh();
                        self.line(&format!("{negated} = call {t} @llvm.ssub.sat.{t}({t} 0, {t} {a})"));
                        negated
                    } else {
                        let negated = self.fresh();
                        self.line(&format!("{negated} = sub {t} 0, {a}"));
                        negated
                    };
                    self.line(&format!("{result} = select i1 {minus_one}, {t} {special}, {t} {plain}"));
                }
            }
            BinaryOp::Min(_) | BinaryOp::Max(_) => {
                let name = match (matches!(op, BinaryOp::Min(_)), signed) {
                    (true, true) => "smin",
                    (true, false) => "umin",
                    (false, true) => "smax",
                    (false, false) => "umax",
                };
                self.module.declare(&format!("declare {t} @llvm.{name}.{t}({t}, {t})"));
                self.line(&format!("{result} = call {t} @llvm.{name}.{t}({t} {a}, {t} {b})"));
            }
            BinaryOp::BitAnd => self.line(&format!("{result} = and {t} {a}, {b}")),
            BinaryOp::BitOr => self.line(&format!("{result} = or {t} {a}, {b}")),
            BinaryOp::BitXor => self.line(&format!("{result} = xor {t} {a}, {b}")),
            BinaryOp::BitNand => {
                let both = self.fresh();
                self.line(&format!("{both} = and {t} {a}, {b}"));
                self.line(&format!("{result} = xor {t} {both}, -1"));
            }
            BinaryOp::Shl(mode) | BinaryOp::Shr(mode) => {
                let amount = if mode == Mode::Wrapping {
                    let masked = self.fresh();
                    self.line(&format!("{masked} = and {t} {b}, {}", width - 1));
                    masked
                } else {
                    b
                };
                let instruction = match (matches!(op, BinaryOp::Shl(_)), signed) {
                    (true, _) => "shl",
                    (false, true) => "ashr",
                    (false, false) => "lshr",
                };
                self.line(&format!("{result} = {instruction} {t} {a}, {amount}"));
            }
            BinaryOp::RotateLeft | BinaryOp::RotateRight => {
                let name = if op == BinaryOp::RotateLeft { "fshl" } else { "fshr" };
                self.module.declare(&format!("declare {t} @llvm.{name}.{t}({t}, {t}, {t})"));
                self.line(&format!("{result} = call {t} @llvm.{name}.{t}({t} {a}, {t} {a}, {t} {b})"));
            }
            BinaryOp::ThreeWay => {
                let (less, more) = (self.fresh(), self.fresh());
                let (lt, gt) = if signed { ("slt", "sgt") } else { ("ult", "ugt") };
                self.line(&format!("{less} = icmp {lt} {t} {a}, {b}"));
                self.line(&format!("{more} = icmp {gt} {t} {a}, {b}"));
                let (less8, more8) = (self.fresh(), self.fresh());
                self.line(&format!("{less8} = zext i1 {less} to i8"));
                self.line(&format!("{more8} = zext i1 {more} to i8"));
                self.line(&format!("{result} = sub i8 {more8}, {less8}"));
                return self.coerce(Value::Scalar(Ty::Int(IntTy::I8), result), target);
            }
            BinaryOp::CarrylessMul if self.carryless_in_hardware(width) => self.carryless_low(ty, &a, &b, &result),
            BinaryOp::BitDeposit | BinaryOp::BitExtract | BinaryOp::CarrylessMul => {
                let function = match op {
                    BinaryOp::BitDeposit => "rattle_bit_deposit",
                    BinaryOp::BitExtract => "rattle_bit_extract",
                    _ => "rattle_carryless_low",
                };
                let wide = self.runtime_bits(function, ty, &a, &b);
                self.narrow_from_i128(&wide, ty, &result);
            }
            other => return Err(format!("{other:?}")),
        }
        Ok(Value::Scalar(ty, result))
    }

    fn widen_to_i128(&mut self, ty: Ty, value: &str) -> String {
        if bits_of(ty) == 128 {
            return value.to_string();
        }
        let wide = self.fresh();
        self.line(&format!("{wide} = zext {} {value} to i128", value_type(ty)));
        wide
    }

    fn narrow_from_i128(&mut self, wide: &str, ty: Ty, result: &str) {
        if bits_of(ty) == 128 {
            self.line(&format!("{result} = or i128 {wide}, 0"));
        } else {
            self.line(&format!("{result} = trunc i128 {wide} to {}", value_type(ty)));
        }
    }

    fn runtime_bits(&mut self, function: &str, ty: Ty, a: &str, b: &str) -> String {
        let (wa, wb) = (self.widen_to_i128(ty, a), self.widen_to_i128(ty, b));
        let wide = self.fresh();
        if function.starts_with("rattle_carryless") {
            self.module.declare(&format!("declare i128 @{function}(i128, i128, i32)"));
            self.line(&format!("{wide} = call i128 @{function}(i128 {wa}, i128 {wb}, i32 {})", bits_of(ty)));
        } else {
            self.module.declare(&format!("declare i128 @{function}(i128, i128)"));
            self.line(&format!("{wide} = call i128 @{function}(i128 {wa}, i128 {wb})"));
        }
        wide
    }

    fn cast(&mut self, from: Ty, to: Ty, operand: &Operand, kind: CastKind) -> Result<Value> {
        let from = self.scalar_of(from)?;
        let to = self.scalar_of(to)?;
        let (have, text) = self.scalar_operand(operand)?;
        let from = if have == Ty::Unit { from } else { have };
        let (f, t) = (value_type(from), value_type(to));
        if f == t {
            return Ok(Value::Scalar(to, text));
        }
        let result = self.fresh();
        let integer_like = |ty: Ty| is_integer(ty) || ty == Ty::Bool;
        if integer_like(from) && integer_like(to) {
            if kind == CastKind::Saturating && bits_of(to) < bits_of(from) || kind == CastKind::Saturating && is_signed(from) != is_signed(to) {
                return self.saturate_integer(from, to, &text);
            }
            if to == Ty::Bool {
                self.line(&format!("{result} = icmp ne {f} {text}, 0"));
            } else {
                let converted = self.convert_integer(from, &text, bits_of(to), is_signed(from));
                return Ok(Value::Scalar(to, converted));
            }
        } else if integer_like(from) && is_float(to) {
            let instruction = if is_signed(from) { "sitofp" } else { "uitofp" };
            self.line(&format!("{result} = {instruction} {f} {text} to {t}"));
        } else if is_float(from) && integer_like(to) {
            if kind == CastKind::Saturating {
                let name = if is_signed(to) { "fptosi.sat" } else { "fptoui.sat" };
                self.module.declare(&format!("declare {t} @llvm.{name}.{t}.{}({f})", float_suffix(from)));
                self.line(&format!("{result} = call {t} @llvm.{name}.{t}.{}({f} {text})", float_suffix(from)));
            } else {
                let instruction = if is_signed(to) { "fptosi" } else { "fptoui" };
                self.line(&format!("{result} = {instruction} {f} {text} to {t}"));
            }
        } else if is_float(from) && is_float(to) {
            let instruction = if bits_of(from) < bits_of(to) { "fpext" } else { "fptrunc" };
            self.line(&format!("{result} = {instruction} {f} {text} to {t}"));
        } else if is_pointer(from) && integer_like(to) {
            self.line(&format!("{result} = ptrtoint ptr {text} to {t}"));
        } else if integer_like(from) && is_pointer(to) {
            self.line(&format!("{result} = inttoptr {f} {text} to ptr"));
        } else {
            return Err(format!("a cast from {from:?} to {to:?}"));
        }
        Ok(Value::Scalar(to, result))
    }

    fn saturate_integer(&mut self, from: Ty, to: Ty, text: &str) -> Result<Value> {
        let wide = bits_of(from).max(bits_of(to)) + 1;
        let wide = if wide <= 64 { 64 } else { 128 };
        let extended = self.convert_integer(from, text, wide, is_signed(from));
        let to_bits = bits_of(to);
        let (low, high): (i128, i128) = if is_signed(to) {
            (-(1i128 << (to_bits - 1)), (1i128 << (to_bits - 1)) - 1)
        } else {
            (0, if to_bits >= 128 { i128::MAX } else { (1i128 << to_bits) - 1 })
        };
        let w = format!("i{wide}");
        let (above, below, clamped_high, clamped) = (self.fresh(), self.fresh(), self.fresh(), self.fresh());
        let compare_signed = is_signed(from);
        let (gt, lt) = if compare_signed { ("sgt", "slt") } else { ("ugt", "ult") };
        self.line(&format!("{above} = icmp {gt} {w} {extended}, {high}"));
        self.line(&format!("{clamped_high} = select i1 {above}, {w} {high}, {w} {extended}"));
        self.line(&format!("{below} = icmp {lt} {w} {clamped_high}, {low}"));
        self.line(&format!("{clamped} = select i1 {below}, {w} {low}, {w} {clamped_high}"));
        let narrowed = self.convert_integer(Ty::Int(int_of_width(wide)), &clamped, to_bits, false);
        Ok(Value::Scalar(to, narrowed))
    }

    fn bulk(&mut self, target: Local, op: BulkOp, operands: &[Operand]) -> Result<()> {
        let [first, second, size] = operands else {
            return Err("a bulk operation without three operands".into());
        };
        let first = self.pointer_operand(first)?;
        let size = self.integer_operand(size, 64)?;
        match op {
            BulkOp::CopyBytes | BulkOp::CopyNonoverlapping => {
                let second = self.pointer_operand(second)?;
                let name = if op == BulkOp::CopyBytes { "memmove" } else { "memcpy" };
                self.module.declare(&format!("declare void @llvm.{name}.p0.p0.i64(ptr, ptr, i64, i1)"));
                self.line(&format!("call void @llvm.{name}.p0.p0.i64(ptr {first}, ptr {second}, i64 {size}, i1 false)"));
                Ok(())
            }
            BulkOp::FillBytes => {
                let byte = self.integer_operand(second, 8)?;
                self.module.declare("declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)");
                self.line(&format!("call void @llvm.memset.p0.i64(ptr {first}, i8 {byte}, i64 {size}, i1 false)"));
                Ok(())
            }
            BulkOp::CompareBytes => {
                let second = self.pointer_operand(second)?;
                self.module.declare("declare i32 @memcmp(ptr, ptr, i64)");
                let compared = self.fresh();
                self.line(&format!("{compared} = call i32 @memcmp(ptr {first}, ptr {second}, i64 {size})"));
                let (less, more) = (self.fresh(), self.fresh());
                self.line(&format!("{less} = icmp slt i32 {compared}, 0"));
                self.line(&format!("{more} = icmp sgt i32 {compared}, 0"));
                let (less8, more8, result) = (self.fresh(), self.fresh(), self.fresh());
                self.line(&format!("{less8} = zext i1 {less} to i8"));
                self.line(&format!("{more8} = zext i1 {more} to i8"));
                self.line(&format!("{result} = sub i8 {more8}, {less8}"));
                self.write_local(target, Value::Scalar(Ty::Int(IntTy::I8), result))
            }
        }
    }

    fn known_arguments(&mut self, arguments: &[GenericArg]) -> Result<Vec<Concrete>> {
        arguments
            .iter()
            .map(|argument| match argument {
                GenericArg::Known(index) => self.module.terms.lookup(&self.environment, *index),
                _ => Err("a generic argument from a table".into()),
            })
            .collect()
    }

    fn branch_to_scope(&mut self, index: usize) {
        let branch = match &self.scopes[index] {
            Scope::Block(end) => format!("br label %{end}"),
            Scope::Loop { top, hint } => format!("br label %{top}{hint}"),
        };
        self.terminate(&branch);
    }

    /// Ask LLVM to unroll a loop when either:
    /// 1. Danger's SMT proof established a small trip-count bound (`loop_bound <= 16`,
    ///    justified by `proofs/src/ContractElision.antt::loop_bound_unroll_sound`), or
    /// 2. It is a for-loop over a fresh pair whose trip count LLVM can establish.
    fn loop_hint(&mut self, body: &[Statement]) -> String {
        if self.proof_facts.as_ref().and_then(|f| f.loop_bound).is_some_and(|b| b > 0 && b <= 16) {
            let id = self.module.loop_metadata;
            self.module.loop_metadata += 1;
            writeln!(self.module.globals, "!{id} = distinct !{{!{id}, !{{!\"llvm.loop.unroll.full\"}}}}").unwrap();
            return format!(", !llvm.loop !{id}");
        }
        let Some(pair) = self.fresh_pair.take() else { return String::new() };
        let [
            Statement::Assign(receiver, Rvalue::AddressOf(place)),
            Statement::Call(result, callee, inputs),
            Statement::Assign(tag, Rvalue::VariantOf(Operand::Copy(from))),
            Statement::Switch(Operand::Copy(test), ..),
            ..
        ] = body else { return String::new() };
        if place.pointer == Operand::Copy(pair) && place.projections.is_empty()
            && inputs.as_slice() == [Operand::Copy(*receiver)]
            && result == from && tag == test
            && let Ok((id, args)) = self.static_arguments(callee)
            && self.module.is_pair_method(id, &args, "core::array::iter::impl-Iterator-for-IntoIter-T-N::next")
        {
            let id = self.module.loop_metadata;
            self.module.loop_metadata += 1;
            writeln!(self.module.globals, "!{id} = distinct !{{!{id}, !{{!\"llvm.loop.unroll.full\"}}}}").unwrap();
            return format!(", !llvm.loop !{id}");
        }
        String::new()
    }

    fn static_arguments(&mut self, callee: &FunctionRef) -> Result<(ItemId, Vec<Concrete>)> {
        Ok(match callee {
            FunctionRef::Function(id, arguments) => (*id, self.known_arguments(arguments)?),
            FunctionRef::Method(GenericArg::Known(witness), trait_id, index, extra) => {
                let witness = self.module.terms.lookup(&self.environment, *witness)?;
                let (id, mut arguments) = self.module.terms.method(witness, *trait_id, *index)?;
                arguments.extend(self.known_arguments(extra)?);
                (id, arguments)
            }
            _ => return Err("not a static callee".into()),
        })
    }

    fn static_callee(&mut self, callee: &FunctionRef) -> Result<(InstanceId, Rc<Signature>)> {
        let (id, arguments) = self.static_arguments(callee)?;
        if self.in_open_witness > 0 && !arguments.is_empty() {
            self.module.check_witness_bounds(id, &arguments)?;
        }
        if !self.module.program.functions.contains_key(&id) {
            let program = self.module.program;
            return Err(if let Some((name, _)) = program.statics.get(&id) {
                format!("no MIR for {id:#x} (static {name})")
            } else {
                format!("no MIR for {id:#x} (callee {callee:?})")
            });
        }
        let instance = self.callee_instance(id, arguments);
        let signature = self.module.instance_signature(instance)?;
        Ok((instance, signature))
    }

    fn argument_list(&mut self, arguments: &[Operand], passes: Option<&[Pass]>) -> Result<(Vec<String>, Vec<Pass>)> {
        let mut texts = Vec::new();
        let mut used = Vec::new();
        for (index, argument) in arguments.iter().enumerate() {
            let value = self.operand(argument)?;
            let expected = passes.and_then(|p| p.get(index).copied());
            match (value, expected) {
                (Value::Empty, _) | (_, Some(Pass::Skip)) => used.push(Pass::Skip),
                (Value::Scalar(ty, text), expected) => {
                    let (ty, text) = match expected {
                        Some(Pass::Scalar(want)) if value_type(want) != value_type(ty) => {
                            let wanted = self.module.terms.scalar(want);
                            match self.coerce(Value::Scalar(ty, text), wanted)? {
                                Value::Scalar(ty, text) => (ty, text),
                                _ => unreachable!(),
                            }
                        }
                        _ => (ty, text),
                    };
                    texts.push(format!("{} {text}", value_type(ty)));
                    used.push(Pass::Scalar(ty));
                }
                (Value::Memory(ty, pointer), _) if let Some(slice) = self.module.slice_pass(ty)? => {
                    let at = self.offset_pointer(&pointer, slice.start_offset);
                    let start = self.fresh();
                    self.line(&format!("{start} = load ptr, ptr {at}"));
                    let at = self.offset_pointer(&pointer, slice.length_offset);
                    let length = self.fresh();
                    self.line(&format!("{length} = load i64, ptr {at}"));
                    texts.push(format!("ptr {start}"));
                    texts.push(format!("i64 {length}"));
                    used.push(Pass::Slice(slice));
                }
                (Value::Memory(ty, pointer), _) => {
                    let layout = self.module.layout(ty)?;
                    let copy = self.alloca(layout.size, layout.align);
                    self.copy_value("memcpy", &layout, (&copy, layout.align), (&pointer, layout.align));
                    texts.push(format!("ptr {copy}"));
                    used.push(Pass::Pointer);
                }
            }
        }
        Ok((texts, used))
    }

    fn finish_call(&mut self, target: Local, callee: &str, result: Pass, table: Option<String>, mut arguments: Vec<String>) -> Result<()> {
        if result != Pass::Pointer
            && let Some(table) = &table
        {
            arguments.insert(0, format!("ptr {table}"));
        }
        match result {
            Pass::Pointer => {
                let slot = self.locals[target as usize].slot.clone();
                let layout = self.locals[target as usize].layout.clone();
                let destination = match slot {
                    Some(slot) => slot,
                    None => self.alloca(layout.size, layout.align),
                };
                arguments.insert(0, format!("ptr {destination}"));
                if let Some(table) = &table {
                    arguments.insert(0, format!("ptr {table}"));
                }
                self.call_line(None, &format!("void {callee}({})", arguments.join(", ")))?;
                return Ok(());
            }
            Pass::Scalar(ty) => {
                let value = self.fresh();
                self.call_line(Some(&value), &format!("{} {callee}({})", value_type(ty), arguments.join(", ")))?;
                self.write_local(target, Value::Scalar(ty, value))?;
            }
            Pass::Skip => {
                self.call_line(None, &format!("void {callee}({})", arguments.join(", ")))?;
            }
            Pass::Slice(_) => return Err("a slice passed as a result".into()),
        }
        Ok(())
    }

    fn call(&mut self, target: Local, callee: &FunctionRef, arguments: &[Operand]) -> Result<()> {
        if let Some(done) = self.inline_assembly(callee, arguments) {
            return done;
        }
        self.call_never_unwinds = matches!(callee, FunctionRef::Function(id, _) if Known::never_unwinds(*id));
        if self.known_call(target, callee)? {
            return Ok(());
        }
        if let FunctionRef::Function(id, _) = callee
            && !self.module.program.functions.contains_key(id)
            && let Some(foreign) = self.module.foreign.as_ref().and_then(|foreign| foreign.call(*id)).cloned()
        {
            self.call_never_unwinds = true;
            return self.foreign_call(target, &foreign, arguments);
        }
        match callee {
            FunctionRef::Function(..) | FunctionRef::Method(GenericArg::Known(_), ..) => {
                if self.arch_call(target, callee, arguments)? {
                    return Ok(());
                }
                let (instance, signature) = self.static_callee(callee)?;
                let (id, generics) = &self.module.instance_list[instance.0];
                if self.module.is_pair_method(*id, generics, "core::array::iter::impl-IntoIterator-for-T-N::into_iter") {
                    self.fresh_pair = Some(target);
                }
                let name = self.module.instance_name(instance);
                let (texts, _) = self.argument_list(arguments, Some(&signature.parameters))?;
                self.finish_call(target, &name, signature.result, None, texts)
            }
            FunctionRef::Method(source, trait_id, index, extra) => {
                let (table, part) = match source {
                    GenericArg::FromTable(table) => (table, None),
                    GenericArg::TablePart(table, part) => (table, Some(*part)),
                    GenericArg::Known(_) => unreachable!(),
                };
                let mut dyn_extra = Vec::new();
                for argument in extra {
                    dyn_extra.push(match argument {
                        GenericArg::Known(index) => DynArg::Known(self.module.terms.lookup(&self.environment, *index)?),
                        GenericArg::FromTable(_) => DynArg::Table,
                        GenericArg::TablePart(_, part) => DynArg::TablePart(*part),
                    });
                }
                let table = self.pointer_operand(table)?;
                let (texts, passes) = self.argument_list(arguments, None)?;
                let target_ty = self.locals[target as usize].ty;
                let result = self.module.pass_of(target_ty)?;
                let signature = Signature { parameters: passes, result };
                let key = DispatchKey {
                    trait_id: *trait_id,
                    method: *index,
                    part,
                    extra: dyn_extra,
                    signature: signature.type_string(),
                };
                let mut dh = 0xcbf29ce484222325u64 ^ key.trait_id;
                dh = dh.wrapping_mul(0x100000001b3) ^ (key.method as u64);
                dh = dh.wrapping_mul(0x100000001b3) ^ key.part.map_or(u64::MAX, |p| p as u64);
                for arg in &key.extra {
                    let v = match arg {
                        DynArg::Known(c) => self.module.terms.stable_hash(*c),
                        DynArg::Table => 0x5555555555555555,
                        DynArg::TablePart(p) => 0xaaaaaaaaaaaaaaaa ^ (*p as u64),
                    };
                    dh = (dh.wrapping_mul(0x100000001b3)) ^ v;
                }
                for &b in key.signature.as_bytes() {
                    dh = (dh.wrapping_mul(0x100000001b3)) ^ (b as u64);
                }
                let name = self
                    .module
                    .dispatchers
                    .entry(key)
                    .or_insert_with(|| (format!("@dispatch.{dh:016x}"), BTreeSet::new()))
                    .0
                    .clone();
                self.finish_call(target, &name, result, Some(table), texts)
            }
            FunctionRef::Indirect(pointer) | FunctionRef::IndirectC(pointer) => {
                let pointer = self.pointer_operand(pointer)?;
                let (texts, _) = self.argument_list(arguments, None)?;
                let target_ty = self.locals[target as usize].ty;
                let result = self.module.pass_of(target_ty)?;
                self.finish_call(target, &pointer, result, None, texts)
            }
        }
    }

    fn foreign_call(&mut self, target: Local, foreign: &ForeignCall, arguments: &[Operand]) -> Result<()> {
        let crossing = &foreign.crossing;
        let is_indirect = crossing.role == Role::CallOfPointer;
        let (callee_symbol, call_args) = if is_indirect {
            let Some((first, rest)) = arguments.split_first() else {
                return Err(format!("{}: CallOfPointer with no function pointer argument", crossing.path));
            };
            let callee_ptr = match self.operand(first)? {
                Value::Scalar(_, text) => text,
                Value::Memory(_, ptr) => {
                    let loaded = self.fresh();
                    self.line(&format!("{loaded} = load ptr, ptr {ptr}"));
                    loaded
                }
                Value::Empty => return Err(format!("{}: empty CallOfPointer callee", crossing.path)),
            };
            (callee_ptr, rest)
        } else {
            (format!("@\"{}\"", foreign.symbol), arguments)
        };
        let (mut parameters, mut texts) = (Vec::new(), Vec::new());
        let mut fixed_c_params = 0usize;
        for (index, argument) in call_args.iter().enumerate() {
            let slice_index = if is_indirect { index + 1 } else { index };
            match self.operand(argument)? {
                Value::Empty | Value::Scalar(Ty::Unit, _) => {}
                Value::Scalar(ty, text) => {
                    parameters.push(c_parameter_type(ty));
                    texts.push(format!("{} {text}", c_parameter_type(ty)));
                }
                Value::Memory(ty, pointer) if crossing.slices.get(slice_index) == Some(&true) => {
                    let (start_offset, length_offset) = self
                        .module
                        .slice_words(ty)?
                        .ok_or_else(|| format!("{}: parameter {index} is a slice whose words aren't found", crossing.path))?;
                    let at = self.offset_pointer(&pointer, start_offset);
                    let start = self.fresh();
                    self.line(&format!("{start} = load ptr, ptr {at}"));
                    let at = self.offset_pointer(&pointer, length_offset);
                    let length = self.fresh();
                    self.line(&format!("{length} = load i64, ptr {at}"));
                    parameters.extend(["ptr".to_string(), "i64".to_string()]);
                    texts.extend([format!("ptr {start}"), format!("i64 {length}")]);
                }
                Value::Memory(ty, pointer) if crossing.role == Role::ShimImport && self.module.layout(ty)?.size == 8 => {
                    let boxed = self.fresh();
                    self.line(&format!("{boxed} = load ptr, ptr {pointer}"));
                    parameters.push("ptr".to_string());
                    texts.push(format!("ptr {boxed}"));
                }
                Value::Memory(ty, pointer) => {
                    let int_ty = match self.module.layout(ty)?.size {
                        1 => Some("i8"),
                        2 => Some("i16"),
                        4 => Some("i32"),
                        8 => Some("i64"),
                        _ => None,
                    };
                    if let Some(int_ty) = int_ty {
                        let loaded = self.fresh();
                        self.line(&format!("{loaded} = load {int_ty}, ptr {pointer}"));
                        parameters.push(int_ty.to_string());
                        texts.push(format!("{int_ty} {loaded}"));
                    } else {
                        return Err(format!("{}: parameter {index}, a {}, by value to foreign code", crossing.path, self.module.terms.describe(ty)));
                    }
                }
            }
            if crossing.variadic_fixed.is_some_and(|fixed| index < fixed as usize) {
                fixed_c_params = parameters.len();
            }
        }
        let target_ty = self.locals[target as usize].ty;
        let target_layout = self.module.layout(target_ty)?;
        let symbol = callee_symbol;
        let list = texts.join(", ");
        let (declared, call_sig) = if crossing.variadic_fixed.is_some() {
            let sig = if fixed_c_params == 0 {
                "...".to_string()
            } else {
                format!("{}, ...", parameters[..fixed_c_params].join(", "))
            };
            (sig.clone(), format!(" ({sig})"))
        } else {
            (parameters.join(", "), String::new())
        };
        if target_layout.size == 0 {
            if !is_indirect {
                self.module.declare(&format!("declare void {symbol}({declared})"));
            }
            return self.call_line(None, &format!("void{call_sig} {symbol}({list})"));
        }
        if let Some(scalar) = self.concrete_scalar(target_ty).filter(|&scalar| scalar != Ty::Unit) {
            let returned = value_type(scalar);
            if !is_indirect {
                self.module.declare(&format!("declare {returned} {symbol}({declared})"));
            }
            let value = self.fresh();
            self.call_line(Some(&value), &format!("{returned}{call_sig} {symbol}({list})"))?;
            return self.write_local(target, Value::Scalar(scalar, value));
        }
        let slot = self.locals[target as usize].slot.clone().ok_or("a foreign result with no slot")?;
        if let Some((start_offset, length_offset)) = self.module.slice_words(target_ty)? {
            if !is_indirect {
                self.module.declare(&format!("declare {{ ptr, i64 }} {symbol}({declared})"));
            }
            let pair = self.fresh();
            self.call_line(Some(&pair), &format!("{{ ptr, i64 }}{call_sig} {symbol}({list})"))?;
            let (start, length) = (self.fresh(), self.fresh());
            self.line(&format!("{start} = extractvalue {{ ptr, i64 }} {pair}, 0"));
            self.line(&format!("{length} = extractvalue {{ ptr, i64 }} {pair}, 1"));
            let at = self.offset_pointer(&slot, start_offset);
            self.line(&format!("store ptr {start}, ptr {at}"));
            let at = self.offset_pointer(&slot, length_offset);
            self.line(&format!("store i64 {length}, ptr {at}"));
            return Ok(());
        }
        if crossing.role == Role::ShimImport && target_layout.size == 8 {
            if !is_indirect {
                self.module.declare(&format!("declare ptr {symbol}({declared})"));
            }
            let boxed = self.fresh();
            self.call_line(Some(&boxed), &format!("ptr{call_sig} {symbol}({list})"))?;
            self.line(&format!("store ptr {boxed}, ptr {slot}"));
            return Ok(());
        }
        if let Some(int_ty) = match target_layout.size {
            1 => Some("i8"),
            2 => Some("i16"),
            4 => Some("i32"),
            8 => Some("i64"),
            _ => None,
        } {
            if !is_indirect {
                self.module.declare(&format!("declare {int_ty} {symbol}({declared})"));
            }
            let value = self.fresh();
            self.call_line(Some(&value), &format!("{int_ty}{call_sig} {symbol}({list})"))?;
            self.line(&format!("store {int_ty} {value}, ptr {slot}"));
            return Ok(());
        }
        Err(format!("{}: a {} returned by value from foreign code", crossing.path, self.module.terms.describe(target_ty)))
    }

    fn read_constant(&mut self, witness: GenericArg, trait_id: ItemId, index: u32, target: Concrete) -> Result<Value> {
        let GenericArg::Known(witness) = witness else {
            return Err("a constant from a table".into());
        };
        let mut witness = self.module.terms.lookup(&self.environment, witness)?;
        let (mut trait_id, mut index) = (trait_id, index);
        for _ in 0..64 {
            let (id, environment) = self.module.terms.impl_environment(witness)?;
            let program = self.module.program;
            let implementation = &program.impls[&id];
            if implementation.trait_id != trait_id {
                return Err("a constant of another trait".into());
            }
            match implementation.constants.get(index as usize).ok_or("no such constant")? {
                ImplConstant::InStatic(id) => {
                    let name = self.module.static_for(*id);
                    let (_, item) = &program.statics[id];
                    let static_environment =
                        self.module.terms.instantiate(&Generics { parameter_count: 0, terms: item.terms.clone() }, &[]);
                    let ty = self.module.terms.resolve(&static_environment, item.ty)?;
                    let value = self.value_at(ty, &name, None)?;
                    return self.coerce(value, target);
                }
                ImplConstant::ConstParameter(term) => {
                    let value = self.module.terms.lookup(&environment, *term)?;
                    let value = self.module.terms.as_const(value)?;
                    return self.coerce(Value::Scalar(Ty::Usize, value.to_string()), target);
                }
                ImplConstant::Forwarded(term, next_trait, next_index) => {
                    witness = self.module.terms.lookup(&environment, *term)?;
                    trait_id = *next_trait;
                    index = *next_index;
                }
            }
        }
        Err("constants forwarded too far".into())
    }

    fn intrinsic(&mut self, intrinsic: &Intrinsic, operands: &[Operand], target: Concrete) -> Result<Value> {
        match intrinsic {
            Intrinsic::AtomicLoad(ordering, ty) => {
                let ty = self.scalar_of(*ty)?;
                let pointer = self.pointer_operand(&operands[0])?;
                let order = self.atomic_order(*ordering).load();
                let kept = kept_if_seq_cst(*ordering);
                let loaded = self.fresh();
                let size = (bits_of(ty) / 8).max(1);
                self.line(&format!("{loaded} = load atomic {kept}{}, ptr {pointer} {order}, align {size}", memory_type(ty)));
                if ty == Ty::Bool {
                    let narrowed = self.fresh();
                    self.line(&format!("{narrowed} = trunc i8 {loaded} to i1"));
                    return Ok(Value::Scalar(ty, narrowed));
                }
                Ok(Value::Scalar(ty, loaded))
            }
            Intrinsic::AtomicStore(ordering, ty) => {
                let ty = self.scalar_of(*ty)?;
                let pointer = self.pointer_operand(&operands[0])?;
                let (_, value) = self.scalar_operand(&operands[1])?;
                let value = if ty == Ty::Bool { self.widen_bool(&value) } else { value };
                let order = self.atomic_order(*ordering).store();
                let kept = kept_if_seq_cst(*ordering);
                let size = (bits_of(ty) / 8).max(1);
                self.line(&format!("store atomic {kept}{} {value}, ptr {pointer} {order}, align {size}", memory_type(ty)));
                Ok(Value::Empty)
            }
            Intrinsic::Fetch(BinaryOp::BitNand, ordering, ty) if self.scalar_of(*ty)? == Ty::Bool => {
                let pointer = self.pointer_operand(&operands[0])?;
                let (_, value) = self.scalar_operand(&operands[1])?;
                self.bool_fetch_nand(&pointer, &value, *ordering)
            }
            Intrinsic::Swap(ordering, ty) | Intrinsic::Fetch(_, ordering, ty) => {
                let ty = self.scalar_of(*ty)?;
                let pointer = self.pointer_operand(&operands[0])?;
                let (_, value) = self.scalar_operand(&operands[1])?;
                let value = if ty == Ty::Bool { self.widen_bool(&value) } else { value };
                let operation = match intrinsic {
                    Intrinsic::Swap(..) => "xchg",
                    Intrinsic::Fetch(op, ..) => match op {
                        BinaryOp::Add(_) => "add",
                        BinaryOp::Sub(_) => "sub",
                        BinaryOp::BitAnd => "and",
                        BinaryOp::BitOr => "or",
                        BinaryOp::BitXor => "xor",
                        BinaryOp::BitNand => "nand",
                        BinaryOp::Min(_) => if is_signed(ty) { "min" } else { "umin" },
                        BinaryOp::Max(_) => if is_signed(ty) { "max" } else { "umax" },
                        other => return Err(format!("an atomic {other:?}")),
                    },
                    _ => unreachable!(),
                };
                let order = self.atomic_order(*ordering).read_modify_write();
                let kept = kept_if_seq_cst(*ordering);
                let old = self.fresh();
                self.line(&format!("{old} = atomicrmw {kept}{operation} ptr {pointer}, {} {value} {order}", memory_type(ty)));
                if ty == Ty::Bool {
                    let narrowed = self.fresh();
                    self.line(&format!("{narrowed} = trunc i8 {old} to i1"));
                    return Ok(Value::Scalar(ty, narrowed));
                }
                Ok(Value::Scalar(ty, old))
            }
            Intrinsic::CompareExchange(ordering, ty) => {
                let ty = self.scalar_of(*ty)?;
                let pointer = self.pointer_operand(&operands[0])?;
                let (_, expected) = self.scalar_operand(&operands[1])?;
                let (_, new) = self.scalar_operand(&operands[2])?;
                let (expected, new) = if ty == Ty::Bool {
                    (self.widen_bool(&expected), self.widen_bool(&new))
                } else {
                    (expected, new)
                };
                let (success, failure) = self.atomic_order(*ordering).compare_exchange();
                let m = memory_type(ty);
                let kept = kept_if_seq_cst(*ordering);
                let pair = self.fresh();
                self.line(&format!("{pair} = cmpxchg {kept}ptr {pointer}, {m} {expected}, {m} {new} {success} {failure}"));
                let old = self.fresh();
                self.line(&format!("{old} = extractvalue {{ {m}, i1 }} {pair}, 0"));
                if ty == Ty::Bool {
                    let narrowed = self.fresh();
                    self.line(&format!("{narrowed} = trunc i8 {old} to i1"));
                    return Ok(Value::Scalar(ty, narrowed));
                }
                Ok(Value::Scalar(ty, old))
            }
            Intrinsic::Fence => {
                self.line("fence seq_cst");
                Ok(Value::Empty)
            }
            Intrinsic::Spawn => {
                let entry = self.pointer_operand(&operands[0])?;
                let argument = self.pointer_operand(&operands[1])?;
                let size = self.integer_operand(&operands[2], 64)?;
                self.module.declare("declare i1 @rattle_spawn(ptr, ptr, i64)");
                let started = self.fresh();
                self.line(&format!("{started} = call i1 @rattle_spawn(ptr {entry}, ptr {argument}, i64 {size})"));
                Ok(Value::Scalar(Ty::Bool, started))
            }
            Intrinsic::Wait => {
                let pointer = self.pointer_operand(&operands[0])?;
                let expected = self.integer_operand(&operands[1], 32)?;
                let timeout = match operands.get(2) {
                    Some(timeout) => self.integer_operand(timeout, 64)?,
                    None => "-1".to_string(),
                };
                self.module.declare("declare void @rattle_wait(ptr, i32, i64)");
                self.line(&format!("call void @rattle_wait(ptr {pointer}, i32 {expected}, i64 {timeout})"));
                Ok(Value::Empty)
            }
            Intrinsic::Wake => {
                let pointer = self.pointer_operand(&operands[0])?;
                let count = match operands.get(1) {
                    Some(count) => self.integer_operand(count, 32)?,
                    None => "-1".to_string(),
                };
                self.module.declare("declare void @rattle_wake(ptr, i32)");
                self.line(&format!("call void @rattle_wake(ptr {pointer}, i32 {count})"));
                Ok(Value::Empty)
            }
            Intrinsic::MapPages => {
                let size = self.integer_operand(&operands[0], 64)?;
                self.module.declare("declare ptr @rattle_map_pages(i64)");
                let mapped = self.fresh();
                self.line(&format!("{mapped} = call ptr @rattle_map_pages(i64 {size})"));
                Ok(Value::Scalar(Ty::RawPointer, mapped))
            }
            Intrinsic::UnmapPages => {
                let pointer = self.pointer_operand(&operands[0])?;
                let size = self.integer_operand(&operands[1], 64)?;
                self.module.declare("declare void @rattle_unmap_pages(ptr, i64)");
                self.line(&format!("call void @rattle_unmap_pages(ptr {pointer}, i64 {size})"));
                Ok(Value::Empty)
            }
            Intrinsic::RemapPages => {
                let pointer = self.pointer_operand(&operands[0])?;
                let old = self.integer_operand(&operands[1], 64)?;
                let new = self.integer_operand(&operands[2], 64)?;
                self.module.declare("declare ptr @rattle_remap_pages(ptr, i64, i64)");
                let moved = self.fresh();
                self.line(&format!("{moved} = call ptr @rattle_remap_pages(ptr {pointer}, i64 {old}, i64 {new})"));
                Ok(Value::Scalar(Ty::RawPointer, moved))
            }
            Intrinsic::MapFile => {
                let descriptor = self.integer_operand(&operands[0], 64)?;
                let offset = self.integer_operand(&operands[1], 64)?;
                let size = self.integer_operand(&operands[2], 64)?;
                self.module.declare("declare ptr @rattle_map_file(i64, i64, i64)");
                let mapped = self.fresh();
                self.line(&format!("{mapped} = call ptr @rattle_map_file(i64 {descriptor}, i64 {offset}, i64 {size})"));
                Ok(Value::Scalar(Ty::RawPointer, mapped))
            }
            Intrinsic::AdviseFile => {
                let pointer = self.pointer_operand(&operands[0])?;
                let size = self.integer_operand(&operands[1], 64)?;
                let advice = self.integer_operand(&operands[2], 64)?;
                self.module.declare("declare void @rattle_advise_file(ptr, i64, i64)");
                self.line(&format!("call void @rattle_advise_file(ptr {pointer}, i64 {size}, i64 {advice})"));
                Ok(Value::Empty)
            }
            Intrinsic::SystemCall(name) if name == "end_by_signal" => {
                let signal = self.integer_operand(&operands[0], 64)?;
                self.module.declare("declare i64 @rattle_end_by_signal(i64)");
                let result = self.fresh();
                self.line(&format!("{result} = call i64 @rattle_end_by_signal(i64 {signal})"));
                Ok(Value::Scalar(Ty::Int(IntTy::I64), result))
            }
            Intrinsic::SystemCall(name) if name == "last_os_error" => {
                self.module.declare("declare i64 @rattle_last_os_error()");
                let result = self.fresh();
                self.line(&format!("{result} = call i64 @rattle_last_os_error()"));
                Ok(Value::Scalar(Ty::Int(IntTy::I64), result))
            }
            Intrinsic::SystemCall(name) => self.system_call(name, operands),
            Intrinsic::Offset => {
                let pointer = self.pointer_operand(&operands[0])?;
                let offset = self.integer_operand(&operands[1], 64)?;
                let moved = self.fresh();
                self.line(&format!("{moved} = getelementptr i8, ptr {pointer}, i64 {offset}"));
                Ok(Value::Scalar(Ty::RawPointer, moved))
            }
            Intrinsic::Distance => {
                let to = self.integer_operand(&operands[0], 64)?;
                let from = self.integer_operand(&operands[1], 64)?;
                let distance = self.fresh();
                self.line(&format!("{distance} = sub i64 {to}, {from}"));
                Ok(Value::Scalar(Ty::Isize, distance))
            }
            Intrinsic::Addr | Intrinsic::ExposeProvenance => {
                let address = self.integer_operand(&operands[0], 64)?;
                Ok(Value::Scalar(Ty::Usize, address))
            }
            Intrinsic::WithAddr => {
                let pointer = self.pointer_operand(&operands[0])?;
                let address = self.integer_operand(&operands[1], 64)?;
                let current = self.fresh();
                self.line(&format!("{current} = ptrtoint ptr {pointer} to i64"));
                let difference = self.fresh();
                self.line(&format!("{difference} = sub i64 {address}, {current}"));
                let moved = self.fresh();
                let flag = if self.steps_in_bounds { "inbounds " } else { "" };
                self.line(&format!("{moved} = getelementptr {flag}i8, ptr {pointer}, i64 {difference}"));
                Ok(Value::Scalar(Ty::RawPointer, moved))
            }
            Intrinsic::WithExposedProvenance => {
                let address = self.integer_operand(&operands[0], 64)?;
                let pointer = self.fresh();
                self.line(&format!("{pointer} = inttoptr i64 {address} to ptr"));
                Ok(Value::Scalar(Ty::RawPointer, pointer))
            }
            Intrinsic::BlackBox(_) => {
                let value = self.operand(&operands[0])?;
                if let Value::Scalar(ty, text) = &value
                    && bits_of(*ty) > 64
                {
                    let t = value_type(*ty);
                    let slot = self.alloca(16, 16);
                    self.line(&format!("store {t} {text}, ptr {slot}, align 16"));
                    self.line(&format!("call void asm sideeffect \"\", \"r,~{{memory}}\"(ptr {slot})"));
                    let hidden = self.fresh();
                    self.line(&format!("{hidden} = load {t}, ptr {slot}, align 16"));
                    return Ok(Value::Scalar(*ty, hidden));
                }
                if let Value::Scalar(ty, text) = &value
                    && (is_integer(*ty) || is_pointer(*ty))
                {
                    let t = value_type(*ty);
                    let hidden = self.fresh();
                    self.line(&format!("{hidden} = call {t} asm sideeffect \"\", \"=r,0,~{{memory}}\"({t} {text})"));
                    return Ok(Value::Scalar(*ty, hidden));
                }
                if let Value::Memory(_, pointer) = &value {
                    self.line(&format!("call void asm sideeffect \"\", \"r,~{{memory}}\"(ptr {pointer})"));
                }
                Ok(value)
            }
            Intrinsic::Select(_) => {
                let (_, test) = self.scalar_operand(&operands[0])?;
                let a = self.operand(&operands[1])?;
                let b = self.operand(&operands[2])?;
                match (a, b) {
                    (Value::Scalar(ty, a), Value::Scalar(_, b)) => {
                        let chosen = self.fresh();
                        self.line(&format!("{chosen} = select i1 {test}, {t} {a}, {t} {b}", t = value_type(ty)));
                        Ok(Value::Scalar(ty, chosen))
                    }
                    (Value::Memory(ty, a), Value::Memory(_, b)) => {
                        let chosen = self.fresh();
                        self.line(&format!("{chosen} = select i1 {test}, ptr {a}, ptr {b}"));
                        Ok(Value::Memory(ty, chosen))
                    }
                    (Value::Empty, _) => Ok(Value::Empty),
                    _ => Err("a select of mixed values".into()),
                }
            }
            Intrinsic::Transmute(_, to) => {
                let to = self.resolve(*to)?;
                let value = self.operand(&operands[0])?;
                let layout = self.module.layout(to)?;
                if layout.size == 0 {
                    return Ok(Value::Empty);
                }
                let memory = self.alloca(layout.size, layout.align.max(16));
                match &value {
                    Value::Scalar(ty, text) => {
                        let (ty, text) = (*ty, text.clone());
                        self.store_scalar(ty, &text, &memory, 1);
                    }
                    Value::Memory(_, from) => {
                        let from = from.clone();
                        self.copy_bytes(&memory, &from, layout.size, 1);
                    }
                    Value::Empty => {}
                }
                let result = self.value_at(to, &memory, Some(1))?;
                if let Value::Scalar(Ty::NonNull, pointer) = &result {
                    self.assume_nonnull(pointer, false);
                }
                Ok(result)
            }
            Intrinsic::Repeat(ty) => {
                let array = self.resolve(*ty)?;
                let layout = self.module.layout(array)?;
                let Shape::Array { element, count } = layout.shape.clone() else {
                    return Err("a repeat that is not an array".into());
                };
                let value = self.operand(&operands[0])?;
                let memory = self.alloca(layout.size, layout.align);
                let element_size = self.module.layout(element)?.size;
                if count > 0 && element_size > 0 {
                    let (top, done) = (self.label(), self.label());
                    let counter = self.alloca(8, 8);
                    self.line(&format!("store i64 0, ptr {counter}"));
                    self.start_block(&top);
                    let index = self.fresh();
                    self.line(&format!("{index} = load i64, ptr {counter}"));
                    let at = self.index_pointer(&memory, &index, element_size);
                    self.put_at(element, &at, &value, None)?;
                    let next = self.fresh();
                    self.line(&format!("{next} = add i64 {index}, 1"));
                    self.line(&format!("store i64 {next}, ptr {counter}"));
                    let again = self.fresh();
                    self.line(&format!("{again} = icmp ult i64 {next}, {count}"));
                    self.terminate(&format!("br i1 {again}, label %{top}, label %{done}"));
                    self.start_block(&done);
                }
                Ok(Value::Memory(array, memory))
            }
            Intrinsic::Wide(op, pair) => self.wide(*op, *pair, operands),
            Intrinsic::FunnelShl | Intrinsic::FunnelShr => {
                let (ty, high) = self.scalar_operand(&operands[0])?;
                let (_, low) = self.scalar_operand(&operands[1])?;
                let amount = self.integer_operand(&operands[2], bits_of(ty))?;
                let t = value_type(ty);
                let name = if matches!(intrinsic, Intrinsic::FunnelShl) { "fshl" } else { "fshr" };
                self.module.declare(&format!("declare {t} @llvm.{name}.{t}({t}, {t}, {t})"));
                let result = self.fresh();
                self.line(&format!("{result} = call {t} @llvm.{name}.{t}({t} {high}, {t} {low}, {t} {amount})"));
                Ok(Value::Scalar(ty, result))
            }
            Intrinsic::Prefetch => Ok(Value::Empty),
            Intrinsic::SpinLoop => {
                let instruction = self.module.target.spin_hint();
                self.line(&format!("call void asm sideeffect \"{instruction}\", \"\"()"));
                Ok(Value::Empty)
            }
        }
        .and_then(|value| self.coerce(value, target))
    }

    fn wide(&mut self, op: WideOp, pair: Ty, operands: &[Operand]) -> Result<Value> {
        let pair = self.resolve(pair)?;
        let layout = self.module.layout(pair)?;
        let shape = layout.variants().first().ok_or("a wide result with no fields")?.clone();
        let (ty, a) = self.scalar_operand(&operands[0])?;
        let (_, b) = self.scalar_operand(&operands[1])?;
        let t = value_type(ty);
        let width = bits_of(ty);
        let signed = is_signed(ty);
        let (first, second): (String, String) = match op {
            WideOp::OverflowingAdd | WideOp::OverflowingSub | WideOp::OverflowingMul => {
                let base = match op {
                    WideOp::OverflowingAdd => "add",
                    WideOp::OverflowingSub => "sub",
                    _ => "mul",
                };
                let name = format!("{}{base}.with.overflow", if signed { "s" } else { "u" });
                self.module.declare(&format!("declare {{{t}, i1}} @llvm.{name}.{t}({t}, {t})"));
                let pair_value = self.fresh();
                self.line(&format!("{pair_value} = call {{{t}, i1}} @llvm.{name}.{t}({t} {a}, {t} {b})"));
                let (mut value, mut flag) = (self.fresh(), self.fresh());
                self.line(&format!("{value} = extractvalue {{{t}, i1}} {pair_value}, 0"));
                self.line(&format!("{flag} = extractvalue {{{t}, i1}} {pair_value}, 1"));
                if let Some(carry) = operands.get(2) {
                    let carry = self.integer_operand(carry, width)?;
                    let again = self.fresh();
                    self.line(&format!("{again} = call {{{t}, i1}} @llvm.{name}.{t}({t} {value}, {t} {carry})"));
                    let (value2, flag2, either) = (self.fresh(), self.fresh(), self.fresh());
                    self.line(&format!("{value2} = extractvalue {{{t}, i1}} {again}, 0"));
                    self.line(&format!("{flag2} = extractvalue {{{t}, i1}} {again}, 1"));
                    self.line(&format!("{either} = {} i1 {flag}, {flag2}", if signed { "xor" } else { "or" }));
                    value = value2;
                    flag = either;
                }
                (value, flag)
            }
            WideOp::WideningMul => {
                let wide = format!("i{}", width * 2);
                let extend = if signed { "sext" } else { "zext" };
                let (wa, wb, product) = (self.fresh(), self.fresh(), self.fresh());
                self.line(&format!("{wa} = {extend} {t} {a} to {wide}"));
                self.line(&format!("{wb} = {extend} {t} {b} to {wide}"));
                self.line(&format!("{product} = mul {wide} {wa}, {wb}"));
                let mut total = product;
                for addend in operands.iter().skip(2) {
                    let (_, addend) = self.scalar_operand(addend)?;
                    let (widened, sum) = (self.fresh(), self.fresh());
                    self.line(&format!("{widened} = {extend} {t} {addend} to {wide}"));
                    self.line(&format!("{sum} = add {wide} {total}, {widened}"));
                    total = sum;
                }
                let (low, shifted, high) = (self.fresh(), self.fresh(), self.fresh());
                self.line(&format!("{low} = trunc {wide} {total} to {t}"));
                self.line(&format!("{shifted} = lshr {wide} {total}, {width}"));
                self.line(&format!("{high} = trunc {wide} {shifted} to {t}"));
                (low, high)
            }
            WideOp::WideningCarrylessMul if width <= 64 && self.carryless_in_hardware(width) => self.carryless_halves(width, &a, &b),
            WideOp::WideningCarrylessMul => {
                let ty = Ty::Int(int_of_width(width));
                let low_wide = self.runtime_bits("rattle_carryless_low", ty, &a, &b);
                let high_wide = self.runtime_bits("rattle_carryless_high", ty, &a, &b);
                let (low, high) = (self.fresh(), self.fresh());
                self.narrow_from_i128(&low_wide, ty, &low);
                self.narrow_from_i128(&high_wide, ty, &high);
                (low, high)
            }
        };
        let memory = self.alloca(layout.size, layout.align);
        let first_ty = shape.fields[0];
        let second_ty = shape.fields[1];
        let first_scalar = self.concrete_scalar(first_ty).ok_or("a wide field that is not a scalar")?;
        let second_scalar = self.concrete_scalar(second_ty).ok_or("a wide field that is not a scalar")?;
        let at = self.offset_pointer(&memory, shape.offsets[0]);
        self.store_scalar(first_scalar, &first, &at, 1);
        let at = self.offset_pointer(&memory, shape.offsets[1]);
        self.store_scalar(second_scalar, &second, &at, 1);
        Ok(Value::Memory(pair, memory))
    }

    fn simd_shape(&mut self, ty: Concrete) -> Result<(Concrete, u64, u64)> {
        match self.module.terms.node(ty).clone() {
            Node::Simd(lane, count) => {
                let size = self.module.layout(lane)?.size;
                Ok((lane, count, size))
            }
            _ => Err(format!("{} is not a vector", self.module.terms.describe(ty))),
        }
    }

    fn lane_value(&mut self, operand: &Operand, lane: u64) -> Result<Value> {
        let saved = self.lane;
        self.lane = Some(lane);
        let value = self.operand(operand);
        self.lane = saved;
        value
    }

    fn lane_is_active(&mut self, mask: &Mask, lane: u64) -> Result<String> {
        match mask {
            Mask::TrueLanes(source) => match self.lane_value(source, lane)? {
                Value::Scalar(_, text) => Ok(text),
                _ => Err("a mask lane that is not a scalar".into()),
            },
            Mask::TopBits(source) => match self.lane_value(source, lane)? {
                Value::Scalar(ty, text) => {
                    let negative = self.fresh();
                    self.line(&format!("{negative} = icmp slt {} {text}, 0", value_type(ty)));
                    Ok(negative)
                }
                _ => Err("a mask lane that is not a scalar".into()),
            },
            Mask::SetBits(source) => {
                let (ty, bits) = self.scalar_operand(source)?;
                let t = value_type(ty);
                let (shifted, bit) = (self.fresh(), self.fresh());
                self.line(&format!("{shifted} = lshr {t} {bits}, {lane}"));
                self.line(&format!("{bit} = trunc {t} {shifted} to i1"));
                Ok(bit)
            }
            Mask::FirstLanes(source) => {
                let count = self.integer_operand(source, 64)?;
                let active = self.fresh();
                self.line(&format!("{active} = icmp ult i64 {lane}, {count}"));
                Ok(active)
            }
        }
    }

    fn lane_address(&mut self, base: Option<&str>, pointers: &Operand, lane: u64, size: u64) -> Result<String> {
        match base {
            Some(base) => Ok(self.offset_pointer(base, lane * size)),
            None => match self.lane_value(pointers, lane)? {
                Value::Scalar(_, pointer) => Ok(pointer),
                _ => Err("a scattered address that is not a pointer".into()),
            },
        }
    }

    fn lane_index(&mut self, indices: &Operand, lane: u64) -> Result<String> {
        match self.lane_value(indices, lane)? {
            Value::Scalar(ty, index) => Ok(self.convert_integer(ty, &index, 64, false)),
            _ => Err("a lane index that is not a scalar".into()),
        }
    }

    fn vector(&mut self, target: Local, op: &VectorOp) -> Result<()> {
        if self.vector_in_registers(target, op)? {
            return Ok(());
        }
        let target_ty = self.locals[target as usize].ty;
        match op {
            VectorOp::ToBitmask(source) => {
                let source_ty = self.operand_type(source)?;
                let (_, count, _) = self.simd_shape(source_ty)?;
                let mut bits = "0".to_string();
                for lane in 0..count {
                    let active = match self.lane_value(source, lane)? {
                        Value::Scalar(Ty::Bool, text) => text,
                        Value::Scalar(ty, text) => {
                            let negative = self.fresh();
                            self.line(&format!("{negative} = icmp slt {} {text}, 0", value_type(ty)));
                            negative
                        }
                        _ => return Err("a bitmask of a lane that is not a scalar".into()),
                    };
                    let (wide, shifted, merged) = (self.fresh(), self.fresh(), self.fresh());
                    self.line(&format!("{wide} = zext i1 {active} to i64"));
                    self.line(&format!("{shifted} = shl i64 {wide}, {lane}"));
                    self.line(&format!("{merged} = or i64 {bits}, {shifted}"));
                    bits = merged;
                }
                return self.write_local(target, Value::Scalar(Ty::Int(IntTy::U64), bits));
            }
            VectorOp::FromArray(source) | VectorOp::ToArray(source) | VectorOp::Reinterpret(source) => {
                let value = self.operand(source)?;
                let Value::Memory(_, pointer) = value else {
                    return Err("a vector conversion of a scalar".into());
                };
                let converted = self.value_at(target_ty, &pointer, Some(1))?;
                return self.write_local(target, converted);
            }
            VectorOp::Fold(op, start, source) => {
                let source_ty = self.operand_type(source)?;
                let (_, count, _) = self.simd_shape(source_ty)?;
                let (start_ty, mut total) = self.scalar_operand(start)?;
                for lane in 0..count {
                    let Value::Scalar(lane_ty, value) = self.lane_value(source, lane)? else {
                        return Err("a fold over lanes that are not scalars".into());
                    };
                    let accumulator = self.module.terms.scalar(start_ty);
                    let Value::Scalar(_, next) = self.binary_values(*op, start_ty, total, lane_ty, value, accumulator)? else {
                        return Err("a fold step that is not a scalar".into());
                    };
                    total = next;
                }
                return self.write_local(target, Value::Scalar(start_ty, total));
            }
            VectorOp::MaskedStore(mask, pointer, source) | VectorOp::Scatter(mask, pointer, source) => {
                let scattered = matches!(op, VectorOp::Scatter(..));
                let source_ty = self.operand_type(source)?;
                let (lane_ty, count, size) = self.simd_shape(source_ty)?;
                let base = if scattered { None } else { Some(self.pointer_operand(pointer)?) };
                for lane in 0..count {
                    let active = self.lane_is_active(mask, lane)?;
                    let address = self.lane_address(base.as_deref(), pointer, lane, size)?;
                    let value = self.lane_value(source, lane)?;
                    let (store, join) = (self.label(), self.label());
                    self.terminate(&format!("br i1 {active}, label %{store}, label %{join}"));
                    self.start_block(&store);
                    self.put_at(lane_ty, &address, &value, None)?;
                    self.terminate(&format!("br label %{join}"));
                    self.start_block(&join);
                }
                return Ok(());
            }
            VectorOp::Sha256Rounds(..) | VectorOp::Sha256Schedule(..) => {
                let layout = self.module.layout(target_ty)?;
                let memory = self.alloca(layout.size, layout.align);
                let (function, sources) = match op {
                    VectorOp::Sha256Rounds(state, words) => ("rattle_sha256_rounds", vec![state, words]),
                    VectorOp::Sha256Schedule(words) => ("rattle_sha256_schedule", vec![words]),
                    _ => unreachable!(),
                };
                let mut arguments = vec![format!("ptr {memory}")];
                for source in sources {
                    let source_ty = self.operand_type(source)?;
                    let (lane_ty, _, _) = self.simd_shape(source_ty)?;
                    if self.concrete_scalar(lane_ty) != Some(Ty::Int(IntTy::U32)) {
                        return Err("SHA-256 lanes that are not u32".into());
                    }
                    let Value::Memory(_, pointer) = self.operand(source)? else {
                        return Err("SHA-256 words that are not in memory".into());
                    };
                    arguments.push(format!("ptr {pointer}"));
                }
                let parameters = vec!["ptr"; arguments.len()].join(", ");
                self.module.declare(&format!("declare void @{function}({parameters})"));
                self.line(&format!("call void @{function}({})", arguments.join(", ")));
                return self.write_local(target, Value::Memory(target_ty, memory));
            }
            VectorOp::GetLane(source, index) => {
                let source_ty = self.operand_type(source)?;
                let (lane_ty, _, size) = self.simd_shape(source_ty)?;
                let Value::Memory(_, pointer) = self.operand(source)? else {
                    return Err("a lane of a scalar".into());
                };
                let index = self.integer_operand(index, 64)?;
                let at = self.index_pointer(&pointer, &index, size);
                let value = self.value_at(lane_ty, &at, None)?;
                return self.write_local(target, value);
            }
            _ => {}
        }
        let (lane_ty, count, size) = self.simd_shape(target_ty)?;
        let layout = self.module.layout(target_ty)?;
        let memory = self.alloca(layout.size, layout.align);
        for lane in 0..count {
            let value = match op {
                VectorOp::EachLane(rvalue) => {
                    let saved = self.lane;
                    self.lane = Some(lane);
                    let value = self.rvalue(rvalue, lane_ty);
                    self.lane = saved;
                    value?
                }
                VectorOp::AllOnesIf(test) => {
                    let saved = self.lane;
                    self.lane = Some(lane);
                    let boolean = self.module.terms.scalar(Ty::Bool);
                    let holds = self.rvalue(test, boolean);
                    self.lane = saved;
                    let Value::Scalar(_, holds) = holds? else {
                        return Err("a lane test that is not a scalar".into());
                    };
                    let scalar = self.concrete_scalar(lane_ty).ok_or("a mask of non-scalar lanes")?;
                    let t = value_type(scalar);
                    let ones = self.fresh();
                    self.line(&format!("{ones} = select i1 {holds}, {t} -1, {t} 0"));
                    Value::Scalar(scalar, ones)
                }
                VectorOp::LaneIndices => {
                    let scalar = self.concrete_scalar(lane_ty).ok_or("indices of non-scalar lanes")?;
                    Value::Scalar(scalar, lane.to_string())
                }
                VectorOp::Select(mask, on_true, on_false) => {
                    let active = self.lane_is_active(mask, lane)?;
                    let yes = self.lane_value(on_true, lane)?;
                    let no = self.lane_value(on_false, lane)?;
                    match (yes, no) {
                        (Value::Scalar(ty, yes), Value::Scalar(_, no)) => {
                            let chosen = self.fresh();
                            self.line(&format!("{chosen} = select i1 {active}, {t} {yes}, {t} {no}", t = value_type(ty)));
                            Value::Scalar(ty, chosen)
                        }
                        _ => return Err("a select of non-scalar lanes".into()),
                    }
                }
                VectorOp::SetLane(source, position, new) => {
                    let old = self.lane_value(source, lane)?;
                    let new = self.operand(new)?;
                    let position = self.integer_operand(position, 64)?;
                    match (old, new) {
                        (Value::Scalar(ty, old), Value::Scalar(_, new)) => {
                            let (here, chosen) = (self.fresh(), self.fresh());
                            self.line(&format!("{here} = icmp eq i64 {position}, {lane}"));
                            self.line(&format!("{chosen} = select i1 {here}, {t} {new}, {t} {old}", t = value_type(ty)));
                            Value::Scalar(ty, chosen)
                        }
                        _ => return Err("setting a non-scalar lane".into()),
                    }
                }
                VectorOp::ToBools(mask) => Value::Scalar(Ty::Bool, self.lane_is_active(mask, lane)?),
                VectorOp::MaskedLoad(mask, pointer, fallback) | VectorOp::Gather(mask, pointer, fallback) => {
                    let base = if matches!(op, VectorOp::Gather(..)) { None } else { Some(self.pointer_operand(pointer)?) };
                    let address = self.lane_address(base.as_deref(), pointer, lane, size)?;
                    let active = self.lane_is_active(mask, lane)?;
                    let fallback = self.lane_value(fallback, lane)?;
                    let fallback = self.coerce(fallback, lane_ty)?;
                    let at = self.offset_pointer(&memory, lane * size);
                    self.put_at(lane_ty, &at, &fallback, None)?;
                    let (load, join) = (self.label(), self.label());
                    self.terminate(&format!("br i1 {active}, label %{load}, label %{join}"));
                    self.start_block(&load);
                    let loaded = self.value_at(lane_ty, &address, None)?;
                    self.put_at(lane_ty, &at, &loaded, None)?;
                    self.terminate(&format!("br label %{join}"));
                    self.start_block(&join);
                    continue;
                }
                VectorOp::Swizzle(block, table, indices) => {
                    let table_ty = self.operand_type(table)?;
                    let (_, table_count, _) = self.simd_shape(table_ty)?;
                    let (start, extent) = match block {
                        Some(block) if *block > 0 => (lane - lane % *block as u64, *block as u64),
                        Some(_) => return Err("a swizzle with empty blocks".into()),
                        None => (0, table_count),
                    };
                    let index = self.lane_index(indices, lane)?;
                    let Value::Memory(_, table_memory) = self.operand(table)? else {
                        return Err("a swizzle table that is not in memory".into());
                    };
                    let scalar = self.concrete_scalar(lane_ty).ok_or("a swizzle of non-scalar lanes")?;
                    let (inside, safe, position) = (self.fresh(), self.fresh(), self.fresh());
                    self.line(&format!("{inside} = icmp ult i64 {index}, {extent}"));
                    self.line(&format!("{safe} = select i1 {inside}, i64 {index}, i64 0"));
                    self.line(&format!("{position} = add i64 {safe}, {start}"));
                    let at = self.index_pointer(&table_memory, &position, size);
                    let Value::Scalar(_, picked) = self.value_at(lane_ty, &at, None)? else {
                        return Err("a swizzle lane that is not a scalar".into());
                    };
                    let chosen = self.fresh();
                    let t = value_type(scalar);
                    self.line(&format!("{chosen} = select i1 {inside}, {t} {picked}, {t} {}", zero_of(scalar)));
                    Value::Scalar(scalar, chosen)
                }
                VectorOp::ShuffleBy(first, second, indices) => {
                    let first_ty = self.operand_type(first)?;
                    let (_, first_count, _) = self.simd_shape(first_ty)?;
                    let second_ty = self.operand_type(second)?;
                    let (_, second_count, _) = self.simd_shape(second_ty)?;
                    let lane_align = self.module.layout(lane_ty)?.align;
                    let joined = self.alloca((first_count + second_count) * size, lane_align);
                    for (offset, source, count) in [(0, first, first_count), (first_count, second, second_count)] {
                        let Value::Memory(_, from) = self.operand(source)? else {
                            return Err("a shuffle source that is not in memory".into());
                        };
                        let to = self.offset_pointer(&joined, offset * size);
                        self.line(&format!("call void @llvm.memcpy.p0.p0.i64(ptr {to}, ptr {from}, i64 {}, i1 false)", count * size));
                    }
                    self.module.declare("declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)");
                    let index = self.lane_index(indices, lane)?;
                    let (inside, safe) = (self.fresh(), self.fresh());
                    self.line(&format!("{inside} = icmp ult i64 {index}, {}", first_count + second_count));
                    self.line(&format!("{safe} = select i1 {inside}, i64 {index}, i64 0"));
                    let at = self.index_pointer(&joined, &safe, size);
                    self.value_at(lane_ty, &at, None)?
                }
                VectorOp::Shuffle(first, second, indices) => {
                    let source_ty = self.operand_type(first)?;
                    let (_, source_count, _) = self.simd_shape(source_ty)?;
                    let index = *indices.get(lane as usize).ok_or("a shuffle with too few indices")? as u64;
                    if index < source_count {
                        self.lane_value(first, index)?
                    } else {
                        self.lane_value(second, index - source_count)?
                    }
                }
                other => return Err(format!("the vector operation {}", format!("{other:?}").split('(').next().unwrap_or(""))),
            };
            let value = self.coerce(value, lane_ty)?;
            let at = self.offset_pointer(&memory, lane * size);
            self.put_at(lane_ty, &at, &value, None)?;
        }
        self.write_local(target, Value::Memory(target_ty, memory))
    }

    fn system_call(&mut self, name: &str, operands: &[Operand]) -> Result<Value> {
        let mut arguments = Vec::new();
        if name == "report" {
            let pointer = self.integer_operand(&operands[0], 64)?;
            let length = self.integer_operand(&operands[1], 64)?;
            let number = self.module.target.write_number();
            arguments.extend([number.to_string(), "2".to_string(), pointer, length]);
        } else {
            let call = SYSTEM_CALLS.iter().find(|c| c.name == name).ok_or_else(|| format!("the system call {name}"))?;
            if self.module.runtime_system_call(name).is_none() {
                let number = self.module.target.system_call_number(call).ok_or_else(|| format!("{name} on this target"))?;
                arguments.push(number.to_string());
            }
            for (index, operand) in operands.iter().enumerate() {
                let narrow = call.narrow >> index & 1 == 1;
                let (ty, text) = self.scalar_operand(operand)?;
                let value = if narrow && bits_of(ty) > 32 {
                    let low = self.convert_integer(ty, &text, 32, false);
                    self.convert_integer(Ty::Int(IntTy::U32), &low, 64, false)
                } else {
                    self.convert_integer(ty, &text, 64, is_signed(ty) && !narrow)
                };
                arguments.push(value);
            }
        }
        let (callee, width) = match self.module.runtime_system_call(name) {
            Some(function) => (function, 6),
            None => (String::from("rattle_system_call"), 7),
        };
        arguments.truncate(width);
        arguments.resize(width, "0".to_string());
        let parameters = vec!["i64"; arguments.len()].join(", ");
        self.module.declare(&format!("declare i64 @{callee}({parameters})"));
        let result = self.fresh();
        let list: Vec<String> = arguments.iter().map(|a| format!("i64 {a}")).collect();
        self.line(&format!("{result} = call i64 @{callee}({})", list.join(", ")));
        Ok(Value::Scalar(Ty::Int(IntTy::I64), result))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CastKind {
    Exact,
    Truncating,
    Saturating,
}

fn float_suffix(ty: Ty) -> &'static str {
    if bits_of(ty) == 32 { "f32" } else { "f64" }
}

fn int_of_width(width: u32) -> IntTy {
    match width {
        8 => IntTy::U8,
        16 => IntTy::U16,
        32 => IntTy::U32,
        64 => IntTy::U64,
        _ => IntTy::U128,
    }
}

impl FunctionEmitter<'_, '_> {
    fn emit_param_assumes(&mut self) {
        let Some(facts) = self.proof_facts.clone() else { return };
        for (idx, fact) in facts.param_facts {
            let Some(Some((ty, ref arg))) = self.scalar_param_args.get(idx).cloned() else {
                continue;
            };
            if !is_integer(ty) {
                continue;
            }
            match fact {
                ParamFact::Range(range) => self.emit_int_range_assume(ty, arg, range),
                ParamFact::NonZero => {
                    self.module.declare("declare void @llvm.assume(i1 noundef)");
                    let cond = self.fresh();
                    let t = value_type(ty);
                    self.line(&format!("{cond} = icmp ne {t} {arg}, 0"));
                    self.line(&format!("call void @llvm.assume(i1 {cond})"));
                }
                ParamFact::Pow2 => {
                    self.module.declare("declare void @llvm.assume(i1 noundef)");
                    let t = value_type(ty);
                    let nz = self.fresh();
                    let dec = self.fresh();
                    let masked = self.fresh();
                    let is_p2 = self.fresh();
                    let both = self.fresh();
                    self.line(&format!("{nz} = icmp ne {t} {arg}, 0"));
                    self.line(&format!("{dec} = add {t} {arg}, -1"));
                    self.line(&format!("{masked} = and {t} {arg}, {dec}"));
                    self.line(&format!("{is_p2} = icmp eq {t} {masked}, 0"));
                    self.line(&format!("{both} = and i1 {nz}, {is_p2}"));
                    self.line(&format!("call void @llvm.assume(i1 {both})"));
                }
            }
        }
    }

    fn emit_int_range_assume(&mut self, ty: Ty, val: &str, range: IntRange) {
        if !is_integer(ty) {
            return;
        }
        self.module.declare("declare void @llvm.assume(i1 noundef)");
        let t = value_type(ty);
        let ge = if range.signed { "sge" } else { "uge" };
        let le = if range.signed { "sle" } else { "ule" };
        let c1 = self.fresh();
        let c2 = self.fresh();
        let both = self.fresh();
        self.line(&format!("{c1} = icmp {ge} {t} {val}, {}", range.lo));
        self.line(&format!("{c2} = icmp {le} {t} {val}, {}", range.hi_incl));
        self.line(&format!("{both} = and i1 {c1}, {c2}"));
        self.line(&format!("call void @llvm.assume(i1 {both})"));
    }

    fn atomic_order(&self, ordering: Ordering) -> AtomicOrder {
        if let Some(proved) = self.proof_facts.as_ref().and_then(|f| f.atomic_order) {
            return match proved {
                ProvedAtomicOrder::Monotonic => AtomicOrder::ProvedMonotonic,
                ProvedAtomicOrder::Acquire => AtomicOrder::Relaxed,
                ProvedAtomicOrder::Release | ProvedAtomicOrder::AcqRel => AtomicOrder::AcquireRelease,
            };
        }
        match ordering {
            Ordering::SeqCst => AtomicOrder::SeqCst,
            Ordering::AcquireRelease if self.relaxed => AtomicOrder::Relaxed,
            Ordering::AcquireRelease => AtomicOrder::AcquireRelease,
        }
    }

    /// A `bool`'s `nand` as Rust's `AtomicBool::fetch_nand` does it, since `atomicrmw nand` on its
    /// byte would store 0xFE or 0xFF: with `true` it flips the value, and with `false` it stores `true`.
    fn bool_fetch_nand(&mut self, pointer: &str, value: &str, ordering: Ordering) -> Result<Value> {
        let order = self.atomic_order(ordering).read_modify_write();
        let kept = kept_if_seq_cst(ordering);
        let (flip, store, join) = (self.label(), self.label(), self.label());
        self.terminate(&format!("br i1 {value}, label %{flip}, label %{store}"));
        self.start_block(&flip);
        let flipped = self.fresh();
        self.line(&format!("{flipped} = atomicrmw {kept}xor ptr {pointer}, i8 1 {order}"));
        self.terminate(&format!("br label %{join}"));
        self.start_block(&store);
        let stored = self.fresh();
        self.line(&format!("{stored} = atomicrmw {kept}xchg ptr {pointer}, i8 1 {order}"));
        self.terminate(&format!("br label %{join}"));
        self.start_block(&join);
        let old = self.fresh();
        self.line(&format!("{old} = phi i8 [ {flipped}, %{flip} ], [ {stored}, %{store} ]"));
        let narrowed = self.fresh();
        self.line(&format!("{narrowed} = trunc i8 {old} to i1"));
        Ok(Value::Scalar(Ty::Bool, narrowed))
    }
}

/// The second guard on a function `Weak` relaxes by id, such as `Atomic<u32>::relaxed_store`: its
/// MIR makes exactly one atomic access, acquire/release, and calls nothing, so the relaxed step
/// `Weak` takes inside its frame is that access and lowering it as relaxed changes nothing else.
fn is_relaxed_atomic(function: &Function) -> bool {
    let mut accesses = 0;
    let mut plain = true;
    count_accesses(&function.body, &mut accesses, &mut plain);
    plain && accesses == 1
}

fn count_accesses(body: &Body, accesses: &mut u32, plain: &mut bool) {
    for statement in body {
        match statement {
            Statement::Assign(_, Rvalue::Intrinsic(intrinsic, _)) => match intrinsic {
                Intrinsic::AtomicLoad(Ordering::AcquireRelease, _)
                | Intrinsic::AtomicStore(Ordering::AcquireRelease, _)
                | Intrinsic::Swap(Ordering::AcquireRelease, _)
                | Intrinsic::CompareExchange(Ordering::AcquireRelease, _)
                | Intrinsic::Fetch(_, Ordering::AcquireRelease, _) => *accesses += 1,
                Intrinsic::AtomicLoad(..)
                | Intrinsic::AtomicStore(..)
                | Intrinsic::Swap(..)
                | Intrinsic::CompareExchange(..)
                | Intrinsic::Fetch(..)
                | Intrinsic::Fence => *plain = false,
                _ => {}
            },
            Statement::Call(..) | Statement::Bulk(..) | Statement::Vector(..) => *plain = false,
            Statement::WithStorage(_, _, inner) | Statement::WithWitness(_, _, _, _, inner) | Statement::Block(inner) | Statement::Loop(inner) => {
                count_accesses(inner, accesses, plain)
            }
            Statement::Cond(_, yes, no) => {
                count_accesses(yes, accesses, plain);
                count_accesses(no, accesses, plain);
            }
            Statement::Switch(_, arms, otherwise) => {
                for arm in arms {
                    count_accesses(&arm.body, accesses, plain);
                }
                count_accesses(otherwise, accesses, plain);
            }
            _ => {}
        }
    }
}

/// The machine whose runs a build's verdict covers. `Weak` adds a relaxed mode to Rattle's
/// acquire/release machine (Danger's `docs/proof-track.md`), and only a build whose semantics have
/// it may lower core's `relaxed_store` as a plain store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Machine {
    AcquireRelease,
    Weak,
}

/// A function whose MIR is exactly `WithAddr` of its two parameters, as core's
/// `ptr::with_addr_inbounds` is. Only there, and only when the verdict's claim lists the function in
/// `steps`, is the step `inbounds`: the claim's `keeps_steps` puts the pointer and the address in one
/// live block, a stack local is its own `alloca`, and a step of zero bytes is LLVM 19's base pointer.
fn is_bare_step(function: &Function) -> bool {
    let [Statement::Assign(result, Rvalue::Intrinsic(Intrinsic::WithAddr, operands)), Statement::Return(Operand::Copy(returned))] =
        function.body.as_slice()
    else {
        return false;
    };
    function.parameters.len() == 2
        && result == returned
        && matches!(operands.as_slice(), [Operand::Copy(0), Operand::Copy(1)])
}

/// MIR's `SeqCst` write publishes the thread's view as a fence does, and its `SeqCst` read learns
/// what fences have published (`World.antt`, `before_seq_cst` and `after_seq_cst`), even on memory
/// no other thread sees. LLVM may delete or forward an atomic on such memory, so `volatile` keeps
/// each one, and the target's mapping of the operation does the fencing.
fn kept_if_seq_cst(ordering: Ordering) -> &'static str {
    match ordering {
        Ordering::SeqCst => "volatile ",
        Ordering::AcquireRelease => "",
    }
}

/// The LLVM ordering of each atomic. Rattle's acquire/release machine has no relaxed mode: every
/// read learns its message's view and every write publishes the thread's, so a store weaker than
/// `release` lets AArch64 show stale data after a flag (`proofs/src/Views.antt` in Danger), and a
/// load weaker than `acquire` allows load buffering (`proofs/src/Relaxed.antt`). Under `Weak`, the
/// one access of core's `relaxed_` functions is relaxed, lowered as Danger's `docs/proof-track.md`
/// states `relaxed_row`: a relaxed store publishes no view, so it is `monotonic`, a plain `str`,
/// and every read keeps `acquire`, so no load is buffered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AtomicOrder {
    ProvedMonotonic,
    Relaxed,
    AcquireRelease,
    SeqCst,
}

impl AtomicOrder {
    fn load(self) -> &'static str {
        match self {
            AtomicOrder::ProvedMonotonic => "monotonic",
            AtomicOrder::Relaxed | AtomicOrder::AcquireRelease => "acquire",
            AtomicOrder::SeqCst => "seq_cst",
        }
    }

    fn store(self) -> &'static str {
        match self {
            AtomicOrder::ProvedMonotonic | AtomicOrder::Relaxed => "monotonic",
            AtomicOrder::AcquireRelease => "release",
            AtomicOrder::SeqCst => "seq_cst",
        }
    }

    fn read_modify_write(self) -> &'static str {
        match self {
            AtomicOrder::ProvedMonotonic => "monotonic",
            AtomicOrder::Relaxed => "acquire",
            AtomicOrder::AcquireRelease => "acq_rel",
            AtomicOrder::SeqCst => "seq_cst",
        }
    }

    fn compare_exchange(self) -> (&'static str, &'static str) {
        match self {
            AtomicOrder::ProvedMonotonic => ("monotonic", "monotonic"),
            AtomicOrder::Relaxed => ("acquire", "acquire"),
            AtomicOrder::AcquireRelease => ("acq_rel", "acquire"),
            AtomicOrder::SeqCst => ("seq_cst", "seq_cst"),
        }
    }
}

fn format_llvm_range_attr(ty: Ty, range: IntRange) -> Option<String> {
    if !is_integer(ty) {
        return None;
    }
    let bits = bits_of(ty);
    if bits > 64 {
        return None;
    }
    let hi_excl = range.hi_incl.checked_add(1)?;
    let (min_v, max_v) = if range.signed {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0i128, (1i128 << bits) - 1)
    };
    if range.lo < min_v || range.hi_incl > max_v || hi_excl > max_v {
        return None;
    }
    if range.lo == min_v && range.hi_incl == max_v {
        return None;
    }
    Some(format!("range({} {}, {hi_excl}) ", value_type(ty), range.lo))
}

fn zero_of(ty: Ty) -> &'static str {
    if is_float(ty) {
        "0.0"
    } else if ty == Ty::RawPointer || ty == Ty::NonNull {
        "null"
    } else {
        "0"
    }
}

fn is_ctor_section(section: &str) -> bool {
    section == ".init_array"
        || section.starts_with(".init_array.")
        || section == ".fini_array"
        || section.starts_with(".fini_array.")
        || section == ".preinit_array"
        || section.starts_with(".preinit_array.")
        || section.contains("__mod_init_func")
        || section.contains("__mod_term_func")
        || section.starts_with(".CRT$XC")
}

fn constant_mentions_function(program: &Program, constant: &Constant, target: ItemId) -> bool {
    match constant {
        Constant::Function(id, _) => *id == target,
        Constant::Aggregate(_, _, fields) => {
            fields.iter().any(|field| constant_mentions_function(program, field, target))
        }
        Constant::Repeat(_, _, inner) => constant_mentions_function(program, inner, target),
        Constant::Static(id, 0) => program
            .statics
            .get(id)
            .is_some_and(|(_, item)| constant_mentions_function(program, &item.initial, target)),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn step(operands: Vec<Operand>, returned: Local) -> Function {
        Function {
            generics: Generics::default(),
            parameters: vec![Ty::RawPointer, Ty::Usize],
            result: Ty::RawPointer,
            variables: vec![Ty::RawPointer],
            entry: Entry::Start,
            body: vec![
                Statement::Assign(2, Rvalue::Intrinsic(Intrinsic::WithAddr, operands)),
                Statement::Return(Operand::Copy(returned)),
            ],
        }
    }

    #[test]
    fn only_weight_the_cold_arm_of_a_direct_trap() {
        for (a, b, expected) in [(true, false, "!prof !0"), (false, true, "!prof !1"), (true, true, ""), (false, false, "")] {
            let arm = |trap| if trap { vec![Statement::Unreachable] } else { vec![] };
            let mut f = step(vec![], 0);
            f.body = vec![
                Statement::Cond(Operand::Copy(1), arm(a), arm(b)),
                Statement::Return(Operand::Copy(0)),
            ];
            let mut program = Program::load(&[]).unwrap();
            program.functions.insert(1, ("test".into(), f));
            let mut module = Module::new(&program, Target::X86_64);
            let instance = module.instance(1, vec![]);
            let ir = module.instance_text(instance, 1, &[], "@test").unwrap();
            let branch = ir.lines().find(|line| line.contains("br i1")).unwrap();
            assert_eq!(branch.contains("!prof"), !expected.is_empty());
            assert!(branch.contains(expected));
        }
    }

    #[test]
    fn only_a_bare_step_is_in_bounds() {
        assert!(is_bare_step(&step(vec![Operand::Copy(0), Operand::Copy(1)], 2)));
        assert!(!is_bare_step(&step(vec![Operand::Copy(1), Operand::Copy(0)], 2)));
        assert!(!is_bare_step(&step(vec![Operand::Copy(0), Operand::Copy(1)], 0)));
        assert!(!is_bare_step(&step(vec![Operand::Copy(0), Operand::Constant(Ty::Usize, 8)], 2)));
    }

    #[test]
    fn proved_slice_step_emits_gep_inbounds_and_unproved_omits_it() {
        let with_addr_id = crate::program::item_id(&["core", "ptr", "with_addr_inbounds"]);
        let bare = step(vec![Operand::Copy(0), Operand::Copy(1)], 2);
        let non_bare = step(vec![Operand::Copy(0), Operand::Constant(Ty::Usize, 8)], 2);

        // Proved bare step (listed in verdict's `program.steps`, as called by `split_first_mut`)
        // emits `getelementptr inbounds i8`.
        let mut proved = Program::load(&[]).unwrap();
        proved.functions.insert(with_addr_id, ("core::ptr::with_addr_inbounds".into(), bare.clone()));
        proved.steps.insert(with_addr_id);
        let mut module = Module::new(&proved, Target::Aarch64);
        let inst = module.instance(with_addr_id, vec![]);
        let ir = module.instance_text(inst, with_addr_id, &[], "@with_addr_inbounds").unwrap();
        assert!(
            ir.contains("getelementptr inbounds i8, ptr "),
            "expected inbounds GEP for proved bare step, got:\n{ir}"
        );

        // Unproved bare step (not in `program.steps`) omits `inbounds`.
        let mut unproved = Program::load(&[]).unwrap();
        unproved.functions.insert(with_addr_id, ("core::ptr::with_addr_inbounds".into(), bare));
        let mut module = Module::new(&unproved, Target::Aarch64);
        let inst = module.instance(with_addr_id, vec![]);
        let ir = module.instance_text(inst, with_addr_id, &[], "@with_addr_inbounds").unwrap();
        assert!(
            ir.contains("getelementptr i8, ptr ") && !ir.contains("getelementptr inbounds"),
            "expected plain GEP for unproved step, got:\n{ir}"
        );

        // Even if listed in `program.steps`, a non-bare function omits `inbounds`.
        let mut bad_shape = Program::load(&[]).unwrap();
        bad_shape.functions.insert(with_addr_id, ("core::ptr::with_addr_inbounds".into(), non_bare));
        bad_shape.steps.insert(with_addr_id);
        let mut module = Module::new(&bad_shape, Target::Aarch64);
        let inst = module.instance(with_addr_id, vec![]);
        let ir = module.instance_text(inst, with_addr_id, &[], "@with_addr_inbounds").unwrap();
        assert!(
            ir.contains("getelementptr i8, ptr ") && !ir.contains("getelementptr inbounds"),
            "expected plain GEP for non-bare step, got:\n{ir}"
        );
    }

    #[test]
    fn reborrows_compare_the_projected_pointer_and_preserve_the_assumption() {
        fn ir(base: Ty, projections: Vec<Projection>) -> String {
            let pair = TypeDefinition {
                generics: Generics::default(),
                variants: vec![vec![Ty::Usize, Ty::Usize]],
                repr: Repr {
                    orders: vec![vec![0, 1]], discriminants: vec![0], tag: None,
                    align: 1, valid: None, pack: None, form: Form::Rust,
                },
                hides_niche: false,
            };
            // Reborrowing a local copy must work just like reborrowing the parameter.
            let place = Place { pointer: Operand::Copy(1), ty: Ty::Term(0), projections };
            let get = Function {
                generics: Generics { parameter_count: 0, terms: vec![Term::Named(2, vec![])] },
                parameters: vec![base],
                result: Ty::NonNull,
                variables: vec![base, Ty::NonNull],
                entry: Entry::Start,
                body: vec![
                    Statement::Assign(1, Rvalue::Operand(Operand::Copy(0))),
                    Statement::Assign(2, Rvalue::AddressOf(place)),
                    Statement::Return(Operand::Copy(2)),
                ],
            };
            let mut program = Program::load(&[]).unwrap();
            program.types.insert(2, ("Pair".into(), pair));
            program.functions.insert(1, ("get".into(), get));
            let mut module = Module::new(&program, Target::X86_64);
            let instance = module.instance(1, vec![]);
            module.instance_text(instance, 1, &[], "@get").unwrap()
        }
        let text = ir(Ty::NonNull, vec![Projection::Field(0, 1)]);
        let result_of = |op: &str| {
            text.lines().find(|line| line.contains(op)).unwrap().split_whitespace().next().unwrap()
        };
        let field = result_of("getelementptr i8");
        let test = result_of(&format!("icmp ne ptr {field}, null"));
        assert!(text.contains(&format!("call void @llvm.assume(i1 {test})")));
        assert!(ir(Ty::NonNull, vec![]).contains("icmp ne ptr"));
        let bundle = "call void @llvm.assume(i1 true) [ \"nonnull\"";
        assert!(ir(Ty::RawPointer, vec![Projection::Field(0, 1)]).contains(bundle));
        assert!(ir(Ty::NonNull, vec![Projection::Further(Operand::Constant(Ty::Usize, 1))]).contains(bundle));
    }

    #[test]
    fn keep_bundles_on_enclosing_stack_slots() {
        let borrow = |src| Statement::Assign(2, Rvalue::AddressOf(Place {
            pointer: Operand::Copy(src), ty: Ty::Usize, projections: vec![],
        }));
        let main = Function {
            generics: Generics::default(),
            parameters: vec![],
            result: Ty::Unit,
            variables: vec![Ty::NonNull; 3],
            entry: Entry::Start,
            body: vec![
                Statement::WithStorage(0, Ty::Usize, vec![
                    Statement::WithStorage(1, Ty::Usize, vec![borrow(0), borrow(1)]),
                    borrow(0),
                ]),
                Statement::Return(Operand::Constant(Ty::Unit, 0)),
            ],
        };
        let mut program = Program::load(&[]).unwrap();
        program.functions.insert(1, ("main".into(), main));
        let mut module = Module::new(&program, Target::X86_64);
        let text = module.emit_program(1).unwrap();
        assert!(module.failures.is_empty(), "{:?}", module.failures);
        assert_eq!(text.matches("call void @llvm.assume(i1 true) [ \"nonnull\"").count(), 3);
        assert!(!text.contains("icmp ne ptr"));
    }

    #[test]
    fn only_narrow_an_immediately_truncated_wrapping_offset() {
        fn ir(mode: Mode, copy: bool, overwrite: bool) -> String {
            let wide = Ty::Usize;
            let short = Ty::Int(IntTy::U16);
            let mut body = vec![
                Statement::Assign(0, Rvalue::Operand(Operand::Constant(wide, 3))),
                Statement::Assign(1, Rvalue::Binary(BinaryOp::Add(mode), wide, Operand::Copy(0), Operand::Constant(wide, 7))),
            ];
            if copy {
                body.push(Statement::Assign(2, Rvalue::Operand(Operand::Copy(1))));
            }
            let src = if copy { 2 } else { 1 };
            if overwrite {
                body.push(Statement::Assign(src, Rvalue::Operand(Operand::Constant(wide, 19))));
            }
            body.push(Statement::Assign(3, Rvalue::TruncatingCast(wide, short, Operand::Copy(src))));
            body.push(Statement::Return(Operand::Constant(Ty::Unit, 0)));
            let main = Function {
                generics: Generics::default(),
                parameters: vec![],
                result: Ty::Unit,
                variables: vec![wide, wide, wide, short],
                entry: Entry::Start,
                body,
            };
            let mut program = Program::load(&[]).unwrap();
            program.functions.insert(1, ("main".into(), main));
            let mut module = Module::new(&program, Target::X86_64);
            let text = module.emit_program(1).unwrap();
            assert!(module.failures.is_empty(), "{:?}", module.failures);
            text
        }
        for copy in [false, true] {
            let text = ir(Mode::Wrapping, copy, false);
            assert!(text.contains(" = add i16 ") && text.contains(" = add i64 "));
            assert!(!ir(Mode::Wrapping, copy, true).contains(" = add i16 "));
            assert!(!ir(Mode::Strict, copy, false).contains(" = add i16 "));
            assert!(!ir(Mode::Saturating, copy, false).contains(" = add i16 "));
        }
    }

    #[test]
    fn only_a_relaxed_store_is_weaker_than_acquire_release() {
        assert_eq!(AtomicOrder::Relaxed.load(), "acquire");
        assert_eq!(AtomicOrder::Relaxed.store(), "monotonic");
        assert_eq!(AtomicOrder::Relaxed.read_modify_write(), "acquire");
        assert_eq!(AtomicOrder::Relaxed.compare_exchange(), ("acquire", "acquire"));
        assert_eq!(AtomicOrder::AcquireRelease.load(), "acquire");
        assert_eq!(AtomicOrder::AcquireRelease.store(), "release");
        assert_eq!(AtomicOrder::AcquireRelease.read_modify_write(), "acq_rel");
        assert_eq!(AtomicOrder::AcquireRelease.compare_exchange(), ("acq_rel", "acquire"));
        assert_eq!(AtomicOrder::SeqCst.read_modify_write(), "seq_cst");
    }

    #[test]
    fn weak_machine_emits_monotonic_relaxed_store_and_acquire_load_on_aarch64() {
        let store_id = crate::program::item_id(&[
            "core", "sync", "atomic", "plain", "impl-Atomic-u64", "relaxed_store",
        ]);
        let load_id = crate::program::item_id(&[
            "core", "sync", "atomic", "plain", "impl-Atomic-u64", "relaxed_load",
        ]);
        let relaxed_store = Function {
            generics: Generics::default(),
            parameters: vec![Ty::RawPointer, Ty::Int(IntTy::U64)],
            result: Ty::Unit,
            variables: vec![Ty::Unit],
            entry: Entry::Start,
            body: vec![
                Statement::Assign(
                    2,
                    Rvalue::Intrinsic(
                        Intrinsic::AtomicStore(Ordering::AcquireRelease, Ty::Int(IntTy::U64)),
                        vec![Operand::Copy(0), Operand::Copy(1)],
                    ),
                ),
                Statement::Return(Operand::Constant(Ty::Unit, 0)),
            ],
        };
        let relaxed_load = Function {
            generics: Generics::default(),
            parameters: vec![Ty::RawPointer],
            result: Ty::Int(IntTy::U64),
            variables: vec![Ty::Int(IntTy::U64)],
            entry: Entry::Start,
            body: vec![
                Statement::Assign(
                    1,
                    Rvalue::Intrinsic(
                        Intrinsic::AtomicLoad(Ordering::AcquireRelease, Ty::Int(IntTy::U64)),
                        vec![Operand::Copy(0)],
                    ),
                ),
                Statement::Return(Operand::Copy(1)),
            ],
        };
        let mut program = Program::load(&[]).unwrap();
        program.functions.insert(
            store_id,
            ("core::sync::atomic::plain::impl-Atomic-u64::relaxed_store".into(), relaxed_store),
        );
        program.functions.insert(
            load_id,
            ("core::sync::atomic::plain::impl-Atomic-u64::relaxed_load".into(), relaxed_load),
        );

        // Under Machine::Weak on AArch64: relaxed store -> `store atomic ... monotonic` (plain `str`),
        // relaxed load -> `load atomic ... acquire` (`ldar` / `ldapr`, no load buffering).
        let mut weak_mod = Module::new(&program, Target::Aarch64);
        weak_mod.machine = Machine::Weak;
        let s_inst = weak_mod.instance(store_id, vec![]);
        let s_ir = weak_mod.instance_text(s_inst, store_id, &[], "@relaxed_store").unwrap();
        assert!(
            s_ir.contains("store atomic i64 ") && s_ir.contains(" monotonic, align 8"),
            "expected monotonic store atomic under Machine::Weak, got:\n{s_ir}"
        );
        assert!(!s_ir.contains(" release, align 8"));
        let l_inst = weak_mod.instance(load_id, vec![]);
        let l_ir = weak_mod.instance_text(l_inst, load_id, &[], "@relaxed_load").unwrap();
        assert!(
            l_ir.contains("load atomic i64, ptr ") && l_ir.contains(" acquire, align 8"),
            "expected acquire load atomic under Machine::Weak, got:\n{l_ir}"
        );

        // Under Machine::AcquireRelease on AArch64: relaxed store -> `store atomic ... release` (`stlr`).
        let mut acqrel_mod = Module::new(&program, Target::Aarch64);
        acqrel_mod.machine = Machine::AcquireRelease;
        let s_inst = acqrel_mod.instance(store_id, vec![]);
        let s_ir = acqrel_mod.instance_text(s_inst, store_id, &[], "@relaxed_store").unwrap();
        assert!(
            s_ir.contains("store atomic i64 ") && s_ir.contains(" release, align 8"),
            "expected release store atomic under Machine::AcquireRelease, got:\n{s_ir}"
        );
    }

    #[test]
    fn emits_link_section_and_llvm_used_for_init_array() {
        let mut program = Program::load(&[]).unwrap();
        let main = Function {
            generics: Generics::default(),
            parameters: vec![],
            result: Ty::Unit,
            variables: vec![],
            entry: Entry::Start,
            body: vec![Statement::Return(Operand::Constant(Ty::Unit, 0))],
        };
        let ctor = Function {
            generics: Generics::default(),
            parameters: vec![],
            result: Ty::Unit,
            variables: vec![],
            entry: Entry::Start,
            body: vec![Statement::Return(Operand::Constant(Ty::Unit, 0))],
        };
        program.functions.insert(1, ("app::main".into(), main));
        program.functions.insert(2, ("app::sub::__ctor".into(), ctor));
        program.statics.insert(
            3,
            (
                "app::sub::__INVENTORY".into(),
                Static {
                    id: 3,
                    terms: vec![],
                    ty: Ty::RawPointer,
                    initial: Constant::Function(2, vec![]),
                    writable: false,
                },
            ),
        );
        let mut module = Module::new(&program, Target::X86_64);
        module
            .sections
            .add("test.sections", "section 0x3 .init_array\nused 0x3\nsection 0x1 .text.custom\n")
            .unwrap();
        let text = module.emit_program(1).unwrap();
        assert!(module.failures.is_empty(), "{:?}", module.failures);
        assert!(text.contains("@static.3 = internal constant <{ ptr }> <{ ptr @\"app::sub::__ctor#"), "{text}");
        assert!(text.contains(", section \".init_array\", align 8"), "{text}");
        assert!(
            text.contains("@llvm.used = appending global [1 x ptr] [ptr @static.3], section \"llvm.metadata\""),
            "{text}"
        );
        assert!(text.contains("section \".text.custom\""), "{text}");
        assert!(!text.contains("@rattle.init_and_main"), "{text}");
    }

    #[test]
    fn unwraps_fn_pointer_wrapper_static_in_init_array() {
        let mut program = Program::load(&[]).unwrap();
        let main = Function {
            generics: Generics::default(),
            parameters: vec![],
            result: Ty::Unit,
            variables: vec![],
            entry: Entry::Start,
            body: vec![Statement::Return(Operand::Constant(Ty::Unit, 0))],
        };
        let ctor = Function {
            generics: Generics::default(),
            parameters: vec![],
            result: Ty::Unit,
            variables: vec![],
            entry: Entry::Start,
            body: vec![Statement::Return(Operand::Constant(Ty::Unit, 0))],
        };
        program.functions.insert(1, ("app::main".into(), main));
        program.functions.insert(2, ("app::my_ctor".into(), ctor));
        program.statics.insert(
            10,
            (
                "app::wrapper".into(),
                Static {
                    id: 10,
                    terms: vec![],
                    ty: Ty::RawPointer,
                    initial: Constant::Aggregate(
                        Ty::RawPointer,
                        0,
                        vec![Constant::Scalar(Ty::Unit, 0), Constant::Function(2, vec![])],
                    ),
                    writable: false,
                },
            ),
        );
        program.statics.insert(
            11,
            (
                "app::REGISTER".into(),
                Static {
                    id: 11,
                    terms: vec![],
                    ty: Ty::RawPointer,
                    initial: Constant::Static(10, 0),
                    writable: false,
                },
            ),
        );
        let mut module = Module::new(&program, Target::X86_64);
        module.sections.add("test.sections", "section 0xb .init_array\nused 0xb\n").unwrap();
        let text = module.emit_program(1).unwrap();
        assert!(module.failures.is_empty(), "{:?}", module.failures);
        assert!(text.contains("@static.b = internal constant <{ ptr }> <{ ptr @\"app::my_ctor#"), "{text}");
        assert!(text.contains(", section \".init_array\", align 8"), "{text}");
        assert!(!text.contains("@static.a"), "{text}");
    }

    #[test]
    fn proof_facts_emit_nsw_range_assume_and_unreachable_trap() {
        let f = Function {
            generics: Generics::default(),
            parameters: vec![Ty::Int(IntTy::I32)],
            result: Ty::Int(IntTy::I32),
            variables: vec![Ty::Int(IntTy::I32)],
            entry: Entry::Start,
            body: vec![
                Statement::Cond(
                    Operand::Constant(Ty::Bool, 0),
                    vec![Statement::Abort(AbortKind::UserAbort)],
                    vec![],
                ),
                Statement::Assign(
                    1,
                    Rvalue::Binary(
                        BinaryOp::Add(Mode::Wrapping),
                        Ty::Int(IntTy::I32),
                        Operand::Copy(0),
                        Operand::Constant(Ty::Int(IntTy::I32), 1),
                    ),
                ),
                Statement::Return(Operand::Copy(1)),
            ],
        };
        let digest = ProofFacts::function_mir_sha256(&f);
        let mut program = Program::load(&[]).unwrap();
        program.functions.insert(42, ("app::proved_inc".into(), f));
        let mut module = Module::new(&program, Target::X86_64);
        module
            .proof_facts
            .add(
                "test.pfacts",
                &format!(
                    "format 2\n\
                     bind proved_inc mir_sha256 {digest}\n\
                     no_overflow proved_inc\n\
                     unreachable_trap proved_inc\n\
                     param_range proved_inc 0 0 100 s\n\
                     ret_range proved_inc 1 101 s\n"
                ),
            )
            .unwrap();
        let instance = module.instance(42, vec![]);
        let ir = module.instance_text(instance, 42, &[], "@proved_inc").unwrap();
        assert!(ir.contains("define internal range(i32 1, 102) i32 @proved_inc"), "{ir}");
        assert!(ir.contains("add nsw i32"), "{ir}");
        assert!(ir.contains("call void @llvm.assume(i1"), "{ir}");
        assert!(!ir.contains("@rattle_user_abort"), "{ir}");
    }

    #[test]
    fn format2_proof_facts_emit_nuw_and_relaxed_atomics_and_reject_flipped_digest() {
        let unsigned_add = Function {
            generics: Generics::default(),
            parameters: vec![Ty::Int(IntTy::U32)],
            result: Ty::Int(IntTy::U32),
            variables: vec![Ty::Int(IntTy::U32)],
            entry: Entry::Start,
            body: vec![
                Statement::Assign(
                    1,
                    Rvalue::Binary(
                        BinaryOp::Add(Mode::Wrapping),
                        Ty::Int(IntTy::U32),
                        Operand::Copy(0),
                        Operand::Constant(Ty::Int(IntTy::U32), 1),
                    ),
                ),
                Statement::Return(Operand::Copy(1)),
            ],
        };
        let atomic_read = Function {
            generics: Generics::default(),
            parameters: vec![Ty::RawPointer],
            result: Ty::Int(IntTy::U32),
            variables: vec![Ty::Int(IntTy::U32)],
            entry: Entry::Start,
            body: vec![
                Statement::Assign(
                    1,
                    Rvalue::Intrinsic(
                        Intrinsic::AtomicLoad(Ordering::AcquireRelease, Ty::Int(IntTy::U32)),
                        vec![Operand::Copy(0)],
                    ),
                ),
                Statement::Return(Operand::Copy(1)),
            ],
        };
        let add_digest = ProofFacts::function_mir_sha256(&unsigned_add);
        let read_digest = ProofFacts::function_mir_sha256(&atomic_read);
        let mut program = Program::load(&[]).unwrap();
        let add_id = crate::program::item_id(&["app", "uinc"]);
        let read_id = crate::program::item_id(&["app", "aread"]);
        program.functions.insert(add_id, ("app::uinc".into(), unsigned_add));
        program.functions.insert(read_id, ("app::aread".into(), atomic_read));

        // Matching format-2 digests emit `nuw`, `range`, and `monotonic` atomic load.
        let mut module = Module::new(&program, Target::X86_64);
        module
            .proof_facts
            .add(
                "v2.pfacts",
                &format!(
                    "format 2\n\
                     bind app::uinc mir_sha256 {add_digest}\n\
                     no_overflow app::uinc\n\
                     ret_range app::uinc 1 50 u\n\
                     bind app::aread mir_sha256 {read_digest}\n\
                     atomic_order app::aread monotonic\n"
                ),
            )
            .unwrap();
        module.proof_facts.verify_program(&program).unwrap();
        let add_inst = module.instance(add_id, vec![]);
        let add_ir = module.instance_text(add_inst, add_id, &[], "@uinc").unwrap();
        assert!(add_ir.contains("add nuw i32"), "{add_ir}");
        assert!(add_ir.contains("range(i32 1, 51)"), "{add_ir}");
        let read_inst = module.instance(read_id, vec![]);
        let read_ir = module.instance_text(read_inst, read_id, &[], "@aread").unwrap();
        assert!(read_ir.contains("load atomic i32, ptr") && read_ir.contains("monotonic"), "{read_ir}");

        // 1-bit flipped digest must be rejected by both verify_program and instance_text.
        let mut flipped = add_digest.into_bytes();
        flipped[0] = if flipped[0] == b'0' { b'1' } else { b'0' };
        let flipped = String::from_utf8(flipped).unwrap();
        let mut bad_module = Module::new(&program, Target::X86_64);
        bad_module
            .proof_facts
            .add(
                "bad.pfacts",
                &format!(
                    "format 2\n\
                     bind app::uinc mir_sha256 {flipped}\n\
                     no_overflow app::uinc\n"
                ),
            )
            .unwrap();
        let err = bad_module.proof_facts.verify_program(&program).unwrap_err();
        assert!(err.contains("mir_sha256 mismatch"), "{err}");
        let bad_inst = bad_module.instance(add_id, vec![]);
        let emit_err = bad_module.instance_text(bad_inst, add_id, &[], "@uinc").unwrap_err();
        assert!(emit_err.contains("mir_sha256 mismatch"), "{emit_err}");
    }

    #[test]
    fn abort_declarations_are_cold_noreturn_nounwind() {
        let f = Function {
            generics: Generics::default(),
            parameters: vec![],
            result: Ty::Unit,
            variables: vec![],
            entry: Entry::Start,
            body: vec![Statement::Abort(AbortKind::UserAbort)],
        };
        let mut program = Program::load(&[]).unwrap();
        program.functions.insert(1, ("app::main".into(), f));
        let mut module = Module::new(&program, Target::X86_64);
        let ir = module.emit_program(1).unwrap();
        assert!(ir.contains("declare void @rattle_user_abort() cold noreturn nounwind"), "{ir}");
        assert!(ir.contains("declare void @rattle_unsupported() cold noreturn nounwind"), "{ir}");
    }

    #[test]
    fn cond_weights_cold_callee_and_with_storage_trap() {
        let panic_fn = Function {
            generics: Generics::default(),
            parameters: vec![],
            result: Ty::Unit,
            variables: vec![],
            entry: Entry::Start,
            body: vec![Statement::Abort(AbortKind::UserAbort)],
        };
        let f = Function {
            generics: Generics::default(),
            parameters: vec![Ty::Bool],
            result: Ty::Unit,
            variables: vec![Ty::Unit, Ty::RawPointer],
            entry: Entry::Start,
            body: vec![
                Statement::Cond(
                    Operand::Copy(0),
                    vec![Statement::Call(1, FunctionRef::Function(99, vec![]), vec![])],
                    vec![],
                ),
                Statement::Cond(
                    Operand::Copy(0),
                    vec![],
                    vec![Statement::WithStorage(2, Ty::Usize, vec![Statement::Unreachable])],
                ),
                Statement::Return(Operand::Constant(Ty::Unit, 0)),
            ],
        };
        let mut program = Program::load(&[]).unwrap();
        program.functions.insert(1, ("app::check".into(), f));
        program.functions.insert(99, ("core::panicking::panic".into(), panic_fn));
        let mut module = Module::new(&program, Target::X86_64);
        let hints_path = std::env::temp_dir().join(format!("mir-llvm-cold-test-{}.inline", std::process::id()));
        std::fs::write(&hints_path, "format 1\ncold 0x63\n").unwrap();
        module.hints.read_file(hints_path.to_str().unwrap()).unwrap();
        std::fs::remove_file(&hints_path).unwrap();
        let instance = module.instance(1, vec![]);
        let ir = module.instance_text(instance, 1, &[], "@check").unwrap();
        let branches: Vec<&str> = ir.lines().filter(|line| line.contains("br i1")).collect();
        assert_eq!(branches.len(), 2, "{ir}");
        assert!(branches[0].contains(", !prof !0"), "{ir}");
        assert!(branches[1].contains(", !prof !1"), "{ir}");
    }

    #[test]
    fn pointer_pass_param_is_nocapture_readonly() {
        let pair = TypeDefinition {
            generics: Generics::default(),
            variants: vec![vec![Ty::Usize, Ty::Usize]],
            repr: Repr {
                orders: vec![vec![0, 1]],
                discriminants: vec![0],
                tag: None,
                align: 1,
                valid: None,
                pack: None,
                form: Form::Rust,
            },
            hides_niche: false,
        };
        let f = Function {
            generics: Generics { parameter_count: 0, terms: vec![Term::Named(10, vec![])] },
            parameters: vec![Ty::Term(0)],
            result: Ty::Unit,
            variables: vec![],
            entry: Entry::Start,
            body: vec![Statement::Return(Operand::Constant(Ty::Unit, 0))],
        };
        let mut program = Program::load(&[]).unwrap();
        program.types.insert(10, ("app::Pair".into(), pair));
        program.functions.insert(1, ("app::take_pair".into(), f));
        let mut module = Module::new(&program, Target::X86_64);
        let instance = module.instance(1, vec![]);
        let ir = module.instance_text(instance, 1, &[], "@take_pair").unwrap();
        assert!(ir.contains("define internal void @take_pair(ptr nocapture readonly %arg0)"), "{ir}");
    }

    #[test]
    fn dispatcher_gets_target_attrs_inlinehint_tail_call_and_cold_fallback() {
        let method = Function {
            generics: Generics::default(),
            parameters: vec![Ty::RawPointer],
            result: Ty::Usize,
            variables: vec![],
            entry: Entry::Start,
            body: vec![Statement::Return(Operand::Constant(Ty::Usize, 7))],
        };
        let mut program = Program::load(&[]).unwrap();
        program.functions.insert(20, ("app::Square::area".into(), method));
        program.impls.insert(
            30,
            Impl {
                trait_id: 100,
                generics: Generics::default(),
                parts: vec![],
                methods: vec![Method { function: 20, arguments: vec![] }],
                constants: vec![],
            },
        );
        let mut module = Module::new(&program, Target::X86_64);
        let witness = module.terms.intern(Node::Witness(30, vec![]));
        module.table_for(witness);
        let mut candidates = BTreeSet::new();
        candidates.insert(witness);
        let key = DispatchKey {
            trait_id: 100,
            method: 0,
            part: None,
            extra: vec![],
            signature: "i64 (ptr)".into(),
        };
        let ir = module.dispatcher_texts(&key, "@dispatch.test", &candidates).unwrap().concat();
        assert!(ir.contains("define internal i64 @dispatch.test(ptr %table, ptr %a0) inlinehint #0 {"), "{ir}");
        assert!(ir.contains("tail call i64 @"), "{ir}");
        assert!(ir.contains(", !prof !1"), "{ir}");
    }

    #[test]
    fn a_run_of_tags_is_read_by_subtraction_and_other_tags_one_by_one() {
        let variants = |tags: &[Option<u64>]| -> Vec<crate::layout::VariantLayout> {
            tags.iter().map(|&tag| crate::layout::VariantLayout { fields: vec![], offsets: vec![], tag }).collect()
        };
        let compared = |variants: &[crate::layout::VariantLayout], fallback: u32, tag: u64| {
            variants.iter().position(|v| v.tag == Some(tag)).map_or(fallback, |index| index as u32)
        };
        let by_run = |run: &TagRun, fallback: u32, tag: u64| {
            let distance = tag.wrapping_sub(run.first_tag) & 0xff;
            if distance < run.length { distance as u32 + run.first_variant } else { fallback }
        };
        let runs: [(&[Option<u64>], u32); 5] = [
            (&[Some(0), Some(1), Some(2), Some(3)], 0),
            (&[None, Some(254), Some(255), Some(0), Some(1)], 0),
            (&[Some(7), None, Some(9), Some(10)], 1),
            (&[Some(3), Some(4), Some(5), None], 3),
            (&[None, Some(8), Some(9), Some(10)], 3),
        ];
        for (tags, fallback) in runs {
            let variants = variants(tags);
            let run = TagRun::of(&variants, fallback, 8).unwrap();
            for tag in 0..256 {
                assert_eq!(by_run(&run, fallback, tag), compared(&variants, fallback, tag), "{tags:?} {tag}");
            }
        }
        let others: [&[Option<u64>]; 4] =
            [&[Some(0), Some(1)], &[Some(0), Some(2), Some(4)], &[Some(1), None, Some(3), Some(4)], &[Some(2), Some(1), Some(0)]];
        for tags in others {
            assert!(TagRun::of(&variants(tags), 0, 8).is_none(), "{tags:?}");
        }
    }

    /// A program with `count` impls of trait 100, whose method returns the impl's number, and a
    /// main that makes a table of each.
    fn program_of_tables(count: u64) -> Program {
        let mut program = Program::load(&[]).unwrap();
        for number in 0..count {
            let method = Function {
                generics: Generics::default(),
                parameters: vec![Ty::RawPointer],
                result: Ty::Usize,
                variables: vec![],
                entry: Entry::Start,
                body: vec![Statement::Return(Operand::Constant(Ty::Usize, number as u128))],
            };
            program.functions.insert(1000 + number, (format!("app::Shape{number}::area"), method));
            let implementation = Impl {
                trait_id: 100,
                generics: Generics::default(),
                parts: vec![],
                methods: vec![Method { function: 1000 + number, arguments: vec![] }],
                constants: vec![],
            };
            program.impls.insert(2000 + number, implementation);
        }
        let locals = 1..=count as u32;
        let mut body: Vec<Statement> =
            locals.clone().map(|local| Statement::Assign(local, Rvalue::TablePointer(local - 1))).collect();
        body.push(Statement::Call(
            0,
            FunctionRef::Method(GenericArg::FromTable(Operand::Copy(1)), 100, 0, vec![]),
            vec![Operand::Copy(1)],
        ));
        body.push(Statement::Return(Operand::Constant(Ty::Unit, 0)));
        let main = Function {
            generics: Generics { parameter_count: 0, terms: (0..count).map(|n| Term::Impl(2000 + n, vec![])).collect() },
            parameters: vec![],
            result: Ty::Unit,
            variables: std::iter::once(Ty::Usize).chain(locals.map(|_| Ty::RawPointer)).collect(),
            entry: Entry::Start,
            body,
        };
        program.functions.insert(1, ("app::main".into(), main));
        program
    }

    #[test]
    fn a_dyn_call_compares_few_tables_and_loads_from_one_of_many() {
        let dispatcher = |count: u64| {
            let program = program_of_tables(count);
            let mut module = Module::new(&program, Target::X86_64);
            let ir = module.emit_program(1).unwrap();
            assert!(module.failures.is_empty(), "{:?}", module.failures);
            let start = ir.find("define internal i64 @dispatch.").unwrap();
            let body = ir[start..].split("\n}\n").next().unwrap().to_string();
            (ir, body)
        };
        let (_, few) = dispatcher(tables::COMPARED_TABLES as u64);
        assert_eq!(few.matches("icmp eq ptr %table").count(), tables::COMPARED_TABLES, "{few}");
        let (ir, many) = dispatcher(500);
        assert!(!many.contains("icmp"), "{many}");
        assert!(many.contains("load ptr, ptr %slot"), "{many}");
        assert!(many.len() < 400, "{many}");
        for number in 0..500 {
            assert!(
                ir.lines().any(|line| line.starts_with("@\"table.") && line.contains(&format!("ptr @\"app::Shape{number}::area#"))),
                "no table holds method {number}"
            );
        }
    }

    #[test]
    fn open_witness_skips_unrelated_impl_for_static_callee() {
        let wrapper_trait = 100;
        let write_trait = 200;
        let other_trait = 300;
        let write_impl = 201;
        let other_impl = 301;
        let wrapper_impl = 101;
        let write_str_fn = 202;
        let write_fmt_fn = 203;
        let opener_fn = 204;
        let main_fn = 1;

        let mut program = Program::load(&[]).unwrap();
        program.impls.insert(
            wrapper_impl,
            Impl {
                trait_id: wrapper_trait,
                generics: Generics { parameter_count: 1, terms: vec![] },
                parts: vec![0],
                constants: vec![],
                methods: vec![],
            },
        );
        program.impls.insert(
            write_impl,
            Impl {
                trait_id: write_trait,
                generics: Generics::default(),
                parts: vec![],
                constants: vec![],
                methods: vec![Method { function: write_str_fn, arguments: vec![] }],
            },
        );
        program.impls.insert(
            other_impl,
            Impl {
                trait_id: other_trait,
                generics: Generics::default(),
                parts: vec![],
                constants: vec![],
                methods: vec![],
            },
        );
        program.functions.insert(
            write_str_fn,
            (
                "app::write_str".into(),
                Function {
                    generics: Generics::default(),
                    parameters: vec![],
                    result: Ty::Unit,
                    variables: vec![],
                    entry: Entry::Start,
                    body: vec![Statement::Return(Operand::Constant(Ty::Unit, 0))],
                },
            ),
        );
        program.functions.insert(
            write_fmt_fn,
            (
                "std::fmt::Write::write_fmt".into(),
                Function {
                    generics: Generics { parameter_count: 1, terms: vec![] },
                    parameters: vec![],
                    result: Ty::Unit,
                    variables: vec![Ty::Unit],
                    entry: Entry::Start,
                    body: vec![
                        Statement::Call(
                            0,
                            FunctionRef::Method(GenericArg::Known(0), write_trait, 0, vec![]),
                            vec![],
                        ),
                        Statement::Return(Operand::Constant(Ty::Unit, 0)),
                    ],
                },
            ),
        );
        program.functions.insert(
            opener_fn,
            (
                "app::open_write".into(),
                Function {
                    generics: Generics::default(),
                    parameters: vec![Ty::RawPointer],
                    result: Ty::Unit,
                    variables: vec![],
                    entry: Entry::Start,
                    body: vec![
                        Statement::WithWitness(
                            Operand::Copy(0),
                            wrapper_trait,
                            vec![Term::Part(0, 0)],
                            vec![Ty::Unit],
                            vec![Statement::Call(
                                1,
                                FunctionRef::Function(write_fmt_fn, vec![GenericArg::Known(1)]),
                                vec![],
                            )],
                        ),
                        Statement::Return(Operand::Constant(Ty::Unit, 0)),
                    ],
                },
            ),
        );
        program.functions.insert(
            main_fn,
            (
                "app::main".into(),
                Function {
                    generics: Generics {
                        parameter_count: 0,
                        terms: vec![
                            Term::Impl(write_impl, vec![]),
                            Term::Impl(wrapper_impl, vec![0]),
                            Term::Impl(other_impl, vec![]),
                            Term::Impl(wrapper_impl, vec![2]),
                        ],
                    },
                    parameters: vec![],
                    result: Ty::Unit,
                    variables: vec![Ty::RawPointer, Ty::RawPointer, Ty::Unit],
                    entry: Entry::Start,
                    body: vec![
                        Statement::Assign(0, Rvalue::TablePointer(1)),
                        Statement::Assign(1, Rvalue::TablePointer(3)),
                        Statement::Call(2, FunctionRef::Function(opener_fn, vec![]), vec![Operand::Copy(0)]),
                        Statement::Return(Operand::Constant(Ty::Unit, 0)),
                    ],
                },
            ),
        );

        let mut module = Module::new(&program, Target::X86_64);
        let ir = module.emit_program(main_fn).unwrap();
        assert!(module.failures.is_empty(), "{:?}", module.failures);
        assert!(ir.contains("std::fmt::Write::write_fmt<0xc9>#"), "{ir}");
        assert!(!ir.contains("0x12d>#"), "{ir}");
        assert!(!ir.contains("call void @rattle_unsupported()"), "{ir}");
    }

    #[test]
    fn emits_foreign_static_for_c_function_pointer() {
        let mut program = Program::load(&[]).unwrap();
        let sym_id = crate::program::item_id(&["extern", "ring_core_0_17_14__avx2_available"]);
        program.foreign_symbols.insert(sym_id, "ring_core_0_17_14__avx2_available".into());
        let main = Function {
            generics: Generics::default(),
            parameters: vec![],
            result: Ty::RawPointer,
            variables: vec![Ty::RawPointer],
            entry: Entry::Start,
            body: vec![
                Statement::Assign(0, Rvalue::CFunctionPointer(sym_id)),
                Statement::Return(Operand::Copy(0)),
            ],
        };
        program.functions.insert(1, ("app::main".into(), main));
        let mut module = Module::new(&program, Target::X86_64);
        let text = module.emit_program(1).unwrap();
        assert!(module.failures.is_empty(), "{:?}", module.failures);
        assert!(text.contains("@\"ring_core_0_17_14__avx2_available\" = external global i8"), "{text}");
        assert!(text.contains("store ptr @\"ring_core_0_17_14__avx2_available\""), "{text}");
    }
}
