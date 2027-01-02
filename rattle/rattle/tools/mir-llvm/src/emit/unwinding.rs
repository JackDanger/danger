use super::{FunctionEmitter, Pad, Result, Signature, Value, Worker};
use std::collections::{HashMap, HashSet};
use crate::mir::{Entry, Function, FunctionRef, ItemId, Local, Operand, Place, Rvalue, Statement, Ty};
use crate::program::item_id;
use crate::terms::{Concrete, Environment, Node};
use crate::unwind::{Check, Droppable, Known, Plan, Role, Sites, check_after};

/// What a function of an unwind program knows about where its calls land.
#[derive(Default)]
pub(super) struct State {
    sites: Option<Sites>,
    site: Option<usize>,
    cleanup: Option<String>,
    tail_depth: u32,
    barrier_label: Option<String>,
    exception_slot: Option<String>,
    leaving: Leaving,
    leaving_label: Option<String>,
}

/// What a panic does on its way out of a frame, after the frame's cleanup.
#[derive(Clone, Default)]
pub(super) enum Leaving {
    #[default]
    Plainly,
    /// It marks the future as finished: `poll` holds the future's values in its own locals, and the
    /// future would still drop its copies of them.
    Poll { state: Place, finished: u32, drop: (ItemId, Vec<Concrete>) },
}

/// What is known of the types that locals of Rust crates have.
#[derive(Default)]
pub(super) struct Linear {
    pub(super) of_type: HashMap<Concrete, bool>,
    pub(super) has_drop_impl: HashMap<ItemId, bool>,
}

/// Where each call of a function lands.
#[derive(Default)]
pub(super) struct Landings {
    pub(super) pad: Option<Pad>,
    sites: Option<Sites>,
    leaving: Leaving,
}

impl Landings {
    fn all_on(pad: Pad) -> Landings {
        Landings { pad: Some(pad), ..Landings::default() }
    }
}

impl<'b, 'p> Worker<'b, 'p> {
    /// `InTail`'s `drop`, with which an unwind tail drops a bare type parameter: the instance's own
    /// `Drop` where the facts can build its witness, an abort where the type is linear, and a leak
    /// otherwise, as before such tails dropped anything.
    pub(super) fn in_tail_text(&mut self, id: ItemId, arguments: &[Concrete], name: &str, signature: &Signature) -> Result<Option<String>> {
        let Some(facts) = &self.unwind else { return Ok(None) };
        let program = self.program;
        let Some(found) = facts.in_tail().and_then(|implementation| program.impls.get(&implementation)) else {
            return Ok(None);
        };
        if found.methods.first().map(|method| method.function) != Some(id) {
            return Ok(None);
        }
        let trait_id = found.trait_id;
        let &[ty] = arguments else {
            return Err(format!("InTail's drop has {} arguments", arguments.len()));
        };
        if signature.type_string() != "void (ptr)" {
            return Err(format!("InTail's drop has the signature {}", signature.type_string()));
        }
        let witness = facts.drop_witness(&mut self.terms, ty, 0);
        let mut is_linear = !facts.droppable(&self.terms, ty, &mut HashSet::new());
        if is_linear && facts.reads_as_rust() {
            is_linear = self.is_linear(ty, true, &mut HashSet::new())?;
        }
        let body = match witness {
            Some(witness) => {
                let (callee, callee_arguments) = self.terms.method(witness, trait_id, 0)?;
                let (_, function) = program.functions.get(&callee).ok_or_else(|| format!("no MIR for {callee:#x}"))?;
                let environment = self.terms.instantiate(&function.generics, &callee_arguments);
                let callee_signature = self.signature(&environment, function)?;
                if callee_signature.type_string() != "void (ptr)" {
                    return Err(format!("a drop has the signature {}", callee_signature.type_string()));
                }
                let instance = self.instance(callee, callee_arguments);
                format!("  call void {}(ptr %value)\n  ret void\n", self.instance_name(instance))
            }
            None if is_linear => {
                self.declare_abort("@rattle_user_abort");
                "  call void @rattle_user_abort()\n  unreachable\n".to_string()
            }
            None => "  ret void\n".to_string(),
        };
        let suffix = self.definition_suffix("");
        Ok(Some(format!("define internal void {name}(ptr %value) {suffix} {{\n{body}}}\n")))
    }

    /// `tell` as a call of `std::rt::panic_from_core`, in a program that has it.
    pub(super) fn tell_text(&mut self, name: &str, signature: &Signature) -> Result<Option<String>> {
        let teller = item_id(&["std", "rt", "panic_from_core"]);
        let Some((_, function)) = self.program.functions.get(&teller) else { return Ok(None) };
        let environment = self.terms.instantiate(&function.generics, &[]);
        let (asked, told) = (signature.type_string(), self.signature(&environment, function)?.type_string());
        let Some(types) = asked.strip_prefix("void (").and_then(|rest| rest.strip_suffix(')')).filter(|_| asked == told) else {
            return Err(format!("a panic of core has the signature {asked}, and std takes {told}"));
        };
        let taken = types.split(", ").enumerate().map(|(index, ty)| format!("{ty} %a{index}")).collect::<Vec<_>>().join(", ");
        let instance = self.instance(teller, Vec::new());
        let callee = self.instance_name(instance);
        let suffix = self.definition_suffix("");
        Ok(Some(format!("define internal void {name}({taken}) {suffix} {{\n  call void {callee}({taken})\n  unreachable\n}}\n")))
    }

    pub(super) fn landings(
        &mut self,
        id: ItemId,
        known: Option<Known>,
        environment: &Environment,
        function: &Function,
        arguments: &[Concrete],
    ) -> Result<Landings> {
        let Some(facts) = &self.unwind else { return Ok(Landings::default()) };
        if known == Some(Known::Attempt) {
            return Ok(Landings::all_on(Pad::Catch));
        }
        let role = match facts.plan(&self.terms, id, function, arguments) {
            Plan::Barrier => return Ok(Landings::all_on(Pad::Barrier)),
            Plan::Sites(mut sites) => {
                // The facts are of the generic function, and this instance's types may all have a `Drop`.
                if facts.reads_as_rust() && sites.has_barriers() && !self.may_hold_linear(environment, function)? {
                    sites.clear_barriers();
                }
                return Ok(Landings { sites: Some(sites), ..Landings::default() });
            }
            Plan::AsRust(role) => role,
        };
        if self.may_hold_linear(environment, function)? {
            return Ok(Landings::all_on(Pad::Barrier));
        }
        let leaving = match (role, &function.entry) {
            (Role::Leaves, _) => Leaving::Plainly,
            (Role::LeavesPoll { drop }, Entry::Resume(state, _, labels)) => {
                Leaving::Poll { state: state.clone(), finished: *labels, drop: (drop, arguments.to_vec()) }
            }
            (Role::LeavesPoll { .. }, Entry::Start) => return Ok(Landings::all_on(Pad::Barrier)),
        };
        Ok(Landings { leaving, ..Landings::default() })
    }

    /// Whether a local can hold a value of a library type that must be used up, which unwinding would
    /// lose. A Rust crate has one only where a macro of the library's writes it, as `thread_local!` does.
    fn may_hold_linear(&mut self, environment: &Environment, function: &Function) -> Result<bool> {
        for &ty in function.parameters.iter().chain(&function.variables) {
            let ty = self.terms.resolve(environment, ty)?;
            let is_linear = match self.linear_of_type_cached(ty) {
                Some(known) => known,
                None => {
                    let found = self.is_linear(ty, true, &mut HashSet::new())?;
                    self.set_linear_of_type(ty, found);
                    found
                }
            };
            if is_linear {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The facts call a type linear whenever its `Drop` impl has a bound that isn't `Drop`, as
    /// `Vec`'s does. This looks for the impl itself. A library type without one is linear if it holds a
    /// pointer, and otherwise as good as its fields, since it may be `Copy`.
    fn is_linear(&mut self, ty: Concrete, may_point: bool, seen: &mut HashSet<Concrete>) -> Result<bool> {
        let (id, arguments) = match self.terms.node(ty) {
            Node::Scalar(ty) => return Ok(!may_point && matches!(ty, Ty::RawPointer | Ty::NonNull)),
            Node::MaybeUninit(_) | Node::Const(_) | Node::Witness(..) => return Ok(false),
            Node::Array(_, 0) => return Ok(false),
            Node::Array(element, _) | Node::Simd(element, _) => {
                let element = *element;
                return self.is_linear(element, may_point, seen);
            }
            Node::Named(id, arguments) => (*id, arguments.clone()),
        };
        if !seen.insert(ty) {
            return Ok(false);
        }
        let Some((name, definition)) = self.program.types.get(&id) else { return Ok(true) };
        let is_plain = matches!(self.unwind.as_ref().and_then(|facts| facts.drop_of(id)), Some(Droppable::Always));
        if is_plain {
            return Ok(false);
        }
        let is_library = name.split_once("::").is_some_and(|(root, _)| LIBRARY.contains(&root));
        let is_closure = name.rsplit("::").next().is_some_and(|last| last.starts_with("closure-"));
        if is_library && !is_closure && self.has_drop_impl(id, name) {
            for argument in arguments {
                if self.is_linear(argument, true, seen)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        // Whatever holds a closure or a type of the program's, the pointers in it are its own.
        let may_point = !is_library || is_closure;
        let environment = self.terms.type_environment(id, &arguments)?;
        for &field in definition.variants.iter().flatten() {
            let field = self.terms.resolve(&environment, field)?;
            if self.is_linear(field, may_point, seen)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn has_drop_impl(&mut self, id: ItemId, name: &str) -> bool {
        if let Some(known) = self.has_drop_impl_cached(id) {
            return known;
        }
        let (module, last) = name.rsplit_once("::").unwrap_or(("", name));
        let derived = format!("{name}::impl-Drop");
        let written = format!("{module}::impl-Drop-for-{last}");
        let has_one = self.program.impl_names.values().any(|found| {
            *found == derived || found.strip_prefix(&written).is_some_and(|rest| rest.is_empty() || rest.starts_with('-'))
        });
        self.set_has_drop_impl(id, has_one);
        has_one
    }
}

const LIBRARY: [&str; 7] = ["core", "os", "access", "heap", "global", "alloc", "std"];

/// The part of a future's `poll` that waits for another: the call of that one's `poll`, and what
/// follows it, `Assign(tag, VariantOf(polled)); Switch(tag, [pending, ..])`. `lower`'s `suspend` writes
/// it, and the call names a function where the other future's type is known. Gives how the pending arm
/// saves this future's values, up to its result and `Return`. Its last step stores a state that isn't
/// the `finished` one, which tells it from a source's own `match` that returns.
fn saving_after(rest: &[Statement], finished: u32) -> Option<&[Statement]> {
    let [Statement::Call(polled, _, _), Statement::Assign(tag, Rvalue::VariantOf(Operand::Copy(of))), Statement::Switch(Operand::Copy(on), arms, _), ..] =
        rest
    else {
        return None;
    };
    let [saving @ .., Statement::Assign(result, Rvalue::Construct(..)), Statement::Return(Operand::Copy(returned))] =
        arms.first()?.body.as_slice()
    else {
        return None;
    };
    let waits = matches!(saving.last(), Some(Statement::Store(_, Operand::Constant(_, state))) if *state != u128::from(finished));
    (of == polled && on == tag && returned == result && waits).then_some(saving)
}

impl<'m, 'b, 'p> FunctionEmitter<'m, 'b, 'p> {
    pub(super) fn set_landings(&mut self, landings: Landings) {
        self.pad = landings.pad;
        self.unwinding.sites = landings.sites;
        self.unwinding.leaving = landings.leaving;
    }

    /// Where the call being written lands if it unwinds: nowhere, the function's own pad, a barrier,
    /// or the cleanup of the check after it.
    pub(super) fn landing(&mut self) -> Result<Option<String>> {
        if self.call_never_unwinds {
            return Ok(None);
        }
        match self.pad {
            Some(Pad::Catch) if self.pad_label.is_some() => return Err("attempt's body has more than one call".into()),
            Some(_) => {
                let label = match &self.pad_label {
                    Some(label) => label.clone(),
                    None => {
                        let label = self.label();
                        self.pad_label = Some(label.clone());
                        label
                    }
                };
                return Ok(Some(label));
            }
            None => {}
        }
        if self.module.unwind.is_none() {
            return Ok(None);
        }
        if self.is_barrier_site() {
            return Ok(Some(self.barrier_label()));
        }
        if let Some(cleanup) = self.unwinding.cleanup.take() {
            return Ok(Some(cleanup));
        }
        if matches!(self.unwinding.leaving, Leaving::Plainly) {
            return Ok(None);
        }
        let label = match self.unwinding.leaving_label.take() {
            Some(label) => label,
            None => self.label(),
        };
        self.unwinding.leaving_label = Some(label.clone());
        Ok(Some(label))
    }

    /// Starts the block that a panic lands on, on its way through a cleanup.
    fn start_cleanup(&mut self, label: &str) -> Result<()> {
        self.start_block(label);
        let slot = self.exception_slot();
        let landed = self.fresh();
        self.line(&format!("{landed} = landingpad {{ ptr, i32 }} cleanup"));
        self.line(&format!("store {{ ptr, i32 }} {landed}, ptr {slot}"));
        Ok(())
    }

    fn mark_finished(&mut self) -> Result<()> {
        let Leaving::Poll { state, finished, .. } = self.unwinding.leaving.clone() else { return Ok(()) };
        let ty = state.ty;
        self.statement(&Statement::Store(state, Operand::Constant(ty, finished.into())))
    }

    /// Goes on unwinding out of the frame, once its cleanup has run.
    fn leave(&mut self) {
        let slot = self.exception_slot();
        let exception = self.fresh();
        self.line(&format!("{exception} = load {{ ptr, i32 }}, ptr {slot}"));
        self.terminate(&format!("resume {{ ptr, i32 }} {exception}"));
    }

    /// Writes the call by which a future polls the one it waits for. When that panics, this future
    /// saves its values as if it went on waiting, and drops itself.
    fn polling_call(&mut self, call: &Statement, saving: &[Statement]) -> Result<()> {
        let Leaving::Poll { drop: (id, arguments), .. } = self.unwinding.leaving.clone() else {
            return Err("a future's poll that no plan covers".into());
        };
        let cleanup = self.label();
        self.unwinding.cleanup = Some(cleanup.clone());
        self.statement(call)?;
        if self.unwinding.cleanup.take().is_some() {
            return Ok(());
        }
        let after = self.label();
        self.terminate(&format!("br label %{after}"));
        self.start_cleanup(&cleanup)?;
        self.unwinding.tail_depth += 1;
        self.body(saving)?;
        let instance = self.module.instance(id, arguments);
        let name = self.module.instance_name(instance);
        let frame = self.pointer_operand(&Operand::Copy(0))?;
        self.call_never_unwinds = false;
        self.call_line(None, &format!("void {name}(ptr {frame})"))?;
        self.unwinding.tail_depth -= 1;
        self.mark_finished()?;
        self.leave();
        self.start_block(&after);
        Ok(())
    }

    fn is_barrier_site(&self) -> bool {
        let state = &self.unwinding;
        state.tail_depth > 0 || state.site.is_some_and(|site| state.sites.as_ref().is_some_and(|sites| sites.is_barrier(site)))
    }

    fn barrier_label(&mut self) -> String {
        if let Some(label) = &self.unwinding.barrier_label {
            return label.clone();
        }
        let label = self.label();
        self.unwinding.barrier_label = Some(label.clone());
        label
    }

    fn exception_slot(&mut self) -> String {
        if let Some(slot) = &self.unwinding.exception_slot {
            return slot.clone();
        }
        let slot = self.alloca(16, 8);
        self.unwinding.exception_slot = Some(slot.clone());
        slot
    }

    /// In an unwind program, writes `rest`'s first statement if it is a call, with the check after
    /// it if any, and says how many statements it wrote.
    pub(super) fn unwinding_statement(&mut self, rest: &[Statement]) -> Result<Option<usize>> {
        if self.module.unwind.is_none() {
            return Ok(None);
        }
        let Some(call @ Statement::Call(..)) = rest.first() else { return Ok(None) };
        if self.unwinding.tail_depth == 0
            && let Leaving::Poll { finished, .. } = self.unwinding.leaving
            && let Some(saving) = saving_after(rest, finished)
        {
            self.polling_call(call, saving)?;
            return Ok(Some(1));
        }
        self.unwinding.site = self.unwinding.sites.as_ref().and_then(|sites| sites.index_of(call));
        let Some(check) = check_after(rest) else {
            let result = self.statement(call);
            self.unwinding.site = None;
            result?;
            return Ok(Some(1));
        };
        if self.pad.is_some() || self.is_barrier_site() {
            let result = self.statement(call);
            self.unwinding.site = None;
            result?;
            self.after_call(&check)?;
            return Ok(Some(check.len));
        }
        let cleanup = self.label();
        self.unwinding.cleanup = Some(cleanup.clone());
        let result = self.statement(call);
        self.unwinding.site = None;
        let unused = self.unwinding.cleanup.take().is_some();
        result?;
        if unused {
            self.after_call(&check)?;
            return Ok(Some(check.len));
        }
        self.after_call(&check)?;
        let after = self.label();
        if !self.terminated {
            self.terminate(&format!("br label %{after}"));
        }
        self.start_cleanup(&cleanup)?;
        self.mark_finished()?;
        self.addresses(&check)?;
        self.unwinding.tail_depth += 1;
        let result = self.body(check.tail);
        self.unwinding.tail_depth -= 1;
        result?;
        if !self.terminated {
            self.line("call void @llvm.trap()");
            self.terminate("unreachable");
        }
        self.start_block(&after);
        Ok(Some(check.len))
    }

    /// What a check has between its call and its test, once the call has returned.
    fn after_call(&mut self, check: &Check) -> Result<()> {
        if let Some(deliver) = check.deliver {
            self.statement(deliver)?;
        }
        self.addresses(check)
    }

    fn addresses(&mut self, check: &Check) -> Result<()> {
        check.addresses.iter().try_for_each(|statement| self.statement(statement))
    }

    /// The known functions whose calls `mir-llvm` writes itself in an unwind program.
    pub(super) fn known_call(&mut self, target: Local, callee: &FunctionRef) -> Result<bool> {
        if self.module.unwind.is_none() {
            return Ok(false);
        }
        let FunctionRef::Function(id, _) = callee else { return Ok(false) };
        match Known::of(*id) {
            Some(Known::Resume) => {
                if self.unwinding.tail_depth == 0 {
                    return Err("resume outside a check's tail".into());
                }
                self.leave();
                Ok(true)
            }
            Some(Known::Unwound) => Err("unwound outside a check".into()),
            Some(Known::Unwinding) => {
                self.module.declare("declare i1 @rattle_unwinding() nounwind");
                let value = self.fresh();
                self.line(&format!("{value} = call i1 @rattle_unwinding()"));
                self.write_local(target, Value::Scalar(Ty::Bool, value))?;
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// The pads that calls with no cleanup of their own share: the barrier for a site that is one or
    /// is in a tail, and the way out of a frame that a panic doesn't leave plainly.
    pub(super) fn write_unwind_pads(&mut self) -> Result<()> {
        if let Some(label) = self.unwinding.leaving_label.take() {
            self.start_cleanup(&label)?;
            self.mark_finished()?;
            self.leave();
        }
        let Some(label) = self.unwinding.barrier_label.clone() else { return Ok(()) };
        self.module.declare_abort("@rattle_user_abort");
        self.start_block(&label);
        let landed = self.fresh();
        self.line(&format!("{landed} = landingpad {{ ptr, i32 }} filter [0 x ptr] zeroinitializer"));
        self.line("call void @rattle_user_abort()");
        self.terminate("unreachable");
        Ok(())
    }
}
