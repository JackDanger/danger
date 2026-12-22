use super::{FunctionEmitter, Module, Pad, Result, Signature, Value};
use std::collections::HashSet;
use crate::mir::{Function, FunctionRef, ItemId, Local, Statement, Ty};
use crate::terms::Concrete;
use crate::unwind::{Known, Plan, Sites, check_after};

/// What a function of an unwind program knows about where its calls land.
#[derive(Default)]
pub(super) struct State {
    sites: Option<Sites>,
    site: Option<usize>,
    cleanup: Option<String>,
    tail_depth: u32,
    barrier_label: Option<String>,
    exception_slot: Option<String>,
}

impl<'p> Module<'p> {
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
        let is_linear = !facts.droppable(&self.terms, ty, &mut HashSet::new());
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

    /// The pad of a function whose every call lands on one, and the per-call barriers of the rest.
    pub(super) fn unwind_plan(&mut self, id: ItemId, known: Option<Known>, function: &Function, arguments: &[Concrete]) -> (Option<Pad>, Option<Sites>) {
        let Some(facts) = &self.unwind else { return (None, None) };
        if known == Some(Known::Attempt) {
            return (Some(Pad::Catch), None);
        }
        match facts.plan(&self.terms, id, function, arguments) {
            Plan::Barrier => (Some(Pad::Barrier), None),
            Plan::Sites(sites) => (None, Some(sites)),
        }
    }
}

impl<'m, 'p> FunctionEmitter<'m, 'p> {
    pub(super) fn set_sites(&mut self, sites: Option<Sites>) {
        self.unwinding.sites = sites;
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
        Ok(self.unwinding.cleanup.take())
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
            if let Some(deliver) = check.deliver {
                self.statement(deliver)?;
            }
            return Ok(Some(check.len));
        }
        let cleanup = self.label();
        self.unwinding.cleanup = Some(cleanup.clone());
        let result = self.statement(call);
        self.unwinding.site = None;
        let unused = self.unwinding.cleanup.take().is_some();
        result?;
        if unused {
            if let Some(deliver) = check.deliver {
                self.statement(deliver)?;
            }
            return Ok(Some(check.len));
        }
        if let Some(deliver) = check.deliver {
            self.statement(deliver)?;
        }
        let after = self.label();
        if !self.terminated {
            self.terminate(&format!("br label %{after}"));
        }
        self.start_block(&cleanup);
        let slot = self.exception_slot();
        let landed = self.fresh();
        self.line(&format!("{landed} = landingpad {{ ptr, i32 }} cleanup"));
        self.line(&format!("store {{ ptr, i32 }} {landed}, ptr {slot}"));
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
                let slot = self.exception_slot();
                let exception = self.fresh();
                self.line(&format!("{exception} = load {{ ptr, i32 }}, ptr {slot}"));
                self.terminate(&format!("resume {{ ptr, i32 }} {exception}"));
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

    /// The barrier pad that a call of a passing function lands on when its own site is a barrier or
    /// it is in a tail.
    pub(super) fn write_unwind_pads(&mut self) {
        let Some(label) = self.unwinding.barrier_label.clone() else { return };
        self.module.declare_abort("@rattle_user_abort");
        self.start_block(&label);
        let landed = self.fresh();
        self.line(&format!("{landed} = landingpad {{ ptr, i32 }} filter [0 x ptr] zeroinitializer"));
        self.line("call void @rattle_user_abort()");
        self.terminate("unreachable");
    }
}
