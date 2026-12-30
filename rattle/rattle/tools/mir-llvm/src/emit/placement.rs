use super::*;

#[derive(Default)]
pub(super) struct Placement {
    featured: FxHashMap<(ItemId, Vec<Concrete>, u32), InstanceId>,
    inherited: FxHashMap<usize, u32>,
    wants: FxHashMap<ItemId, bool>,
}

impl<'p> Module<'p> {
    fn featured_instance(&mut self, id: ItemId, arguments: Vec<Concrete>, set: u32) -> InstanceId {
        if set == 0 {
            return self.instance(id, arguments);
        }
        let key = (id, arguments, set);
        if let Some(&found) = self.placement.featured.get(&key) {
            return found;
        }
        let instance = InstanceId(self.instance_list.len());
        self.instance_list.push((id, key.1.clone()));
        self.placement.inherited.insert(instance.0, set);
        let name = self.compute_instance_name(instance);
        self.instance_names.push(name);
        self.instance_signatures.push(None);
        self.placement.featured.insert(key, instance);
        self.queue.push_back(instance);
        instance
    }

    /// What tells a copy that is compiled with its caller's features apart from the function's own, by name.
    pub(super) fn inherited_features(&self, instance: InstanceId) -> String {
        self.placement.inherited.get(&instance.0).and_then(|&set| self.features.attribute(set)).unwrap_or_default()
    }

    pub(super) fn feature_set_of(&mut self, instance: InstanceId, id: ItemId) -> u32 {
        let inherited = self.placement.inherited.get(&instance.0).copied().unwrap_or(0);
        self.features.joined(inherited, id)
    }

    pub(super) fn function_attributes(&mut self, feature_set: u32, id: ItemId) -> String {
        let mut attributes = self.hints.attributes(id);
        if self.features.own(id).is_some() {
            attributes = attributes.replace("alwaysinline ", "inlinehint ");
        }
        if let Some(features) = self.features.attribute(feature_set) {
            attributes.push_str(&features);
            attributes.push(' ');
        }
        attributes
    }

    fn wants_features(&mut self, id: ItemId) -> bool {
        if let Some(&known) = self.placement.wants.get(&id) {
            return known;
        }
        self.placement.wants.insert(id, false);
        let program = self.program;
        let Some((_, function)) = program.functions.get(&id) else { return false };
        let mut callees = Vec::new();
        let direct = body_wants(&function.body, &mut callees);
        let wants = direct
            || callees.into_iter().any(|callee| arch::needs_of(callee).is_some_and(|needs| !needs.is_empty()) || self.wants_features(callee));
        self.placement.wants.insert(id, wants);
        wants
    }
}

impl FunctionEmitter<'_, '_> {
    pub(super) fn callee_instance(&mut self, id: ItemId, arguments: Vec<Concrete>) -> InstanceId {
        if self.feature_set == 0 || self.module.features.own(id).is_some() || !self.module.wants_features(id) {
            return self.module.instance(id, arguments);
        }
        let set = self.feature_set;
        self.module.featured_instance(id, arguments, set)
    }
}

fn body_wants(body: &[Statement], callees: &mut Vec<ItemId>) -> bool {
    let mut wants = false;
    for statement in body {
        wants |= match statement {
            Statement::Assign(_, rvalue) => rvalue_wants(rvalue),
            Statement::Vector(_, VectorOp::EachLane(rvalue) | VectorOp::AllOnesIf(rvalue)) => rvalue_wants(rvalue),
            Statement::Vector(_, VectorOp::Swizzle(..)) => true,
            Statement::Call(_, FunctionRef::Function(id, _), _) => {
                callees.push(*id);
                false
            }
            Statement::WithStorage(_, _, inner) | Statement::WithWitness(_, _, _, _, inner) | Statement::Block(inner) | Statement::Loop(inner) => {
                body_wants(inner, callees)
            }
            Statement::Cond(_, yes, no) => body_wants(yes, callees) | body_wants(no, callees),
            Statement::Switch(_, arms, otherwise) => {
                let mut any = body_wants(otherwise, callees);
                for arm in arms {
                    any |= body_wants(&arm.body, callees);
                }
                any
            }
            _ => false,
        };
    }
    wants
}

fn rvalue_wants(rvalue: &Rvalue) -> bool {
    matches!(
        rvalue,
        Rvalue::Binary(BinaryOp::CarrylessMul, ..) | Rvalue::Intrinsic(Intrinsic::Wide(WideOp::WideningCarrylessMul, _), _)
    )
}
