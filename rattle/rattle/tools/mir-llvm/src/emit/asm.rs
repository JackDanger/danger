use super::{FunctionEmitter, Module, Result, Value, value_type};
use crate::mir::*;
use crate::program::item_id;
use crate::target::Target;
use crate::terms::{Concrete, Node};

const FIELD: char = '\u{1f}';
const GLOBAL_PREFIX: &str = "__rattle_global_asm_";
const LONGEST_DESCRIPTION_LEVELS: usize = 4096;

/// Whether a call of this function stands for an `asm!`, and whether that one never returns.
pub fn stand_in(id: ItemId) -> Option<bool> {
    if id == item_id(&["core", "inline_asm", "block"]) {
        Some(false)
    } else if id == item_id(&["core", "inline_asm", "diverging"]) {
        Some(true)
    } else {
        None
    }
}

struct Description {
    template: String,
    options: Vec<String>,
    operands: Vec<(String, String)>,
}

impl Description {
    fn parse(text: &str) -> Result<Description> {
        let mut fields = text.split(FIELD);
        let template = fields.next().ok_or("an empty assembly description")?.to_string();
        let options = fields
            .next()
            .unwrap_or("")
            .split(',')
            .filter(|it| !it.is_empty())
            .map(String::from)
            .collect();
        let mut operands = Vec::new();
        for field in fields {
            let (direction, register) =
                field.split_once(' ').ok_or_else(|| format!("an assembly operand `{field}`"))?;
            operands.push((direction.to_string(), register.to_string()));
        }
        Ok(Description { template, options, operands })
    }

    fn has(&self, option: &str) -> bool {
        self.options.iter().any(|it| it == option)
    }
}

fn reads(direction: &str) -> bool {
    matches!(direction, "in" | "inout" | "inlateout")
}

fn writes(direction: &str) -> bool {
    matches!(direction, "out" | "lateout" | "inout" | "inlateout")
}

/// LLVM's name for an explicit register, which a value's type then sizes, as rustc gives it.
fn register_name(written: &str) -> String {
    let name = written.trim_start_matches('{').trim_end_matches('}').to_ascii_lowercase();
    let general = [
        ("ax", ["rax", "eax", "ax", "al"]),
        ("bx", ["rbx", "ebx", "bx", "bl"]),
        ("cx", ["rcx", "ecx", "cx", "cl"]),
        ("dx", ["rdx", "edx", "dx", "dl"]),
        ("si", ["rsi", "esi", "si", "sil"]),
        ("di", ["rdi", "edi", "di", "dil"]),
        ("bp", ["rbp", "ebp", "bp", "bpl"]),
        ("sp", ["rsp", "esp", "sp", "spl"]),
    ];
    for (canonical, aliases) in general {
        if aliases.contains(&name.as_str()) {
            return canonical.to_string();
        }
    }
    if let Some(number) = name.strip_prefix('r') {
        let digits = number.trim_end_matches(['d', 'w', 'b']);
        if !digits.is_empty() && digits.chars().all(|it| it.is_ascii_digit()) {
            return format!("r{digits}");
        }
    }
    name
}

fn constraint_of(register: &str) -> Result<String> {
    Ok(match register {
        "reg" => "r".to_string(),
        "reg_abcd" => "Q".to_string(),
        "reg_byte" => "q".to_string(),
        "xmm_reg" | "ymm_reg" => "x".to_string(),
        "zmm_reg" => "v".to_string(),
        "vreg" => "w".to_string(),
        "vreg_low16" => "x".to_string(),
        "kreg" => "^Yk".to_string(),
        explicit if explicit.starts_with('{') => format!("{{{}}}", register_name(explicit)),
        other => return Err(format!("the register class `{other}`")),
    })
}

fn narrow_vector_constraint(class: &str, carried: Carried) -> String {
    let bytes = match carried {
        Carried::Scalar(_) => 8,
        Carried::Bytes(n) => n,
    };
    if let Some(inner) = class.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
        if let Some(idx) = inner.strip_prefix("zmm") {
            if idx.chars().all(|c| c.is_ascii_digit()) {
                if bytes <= 16 {
                    return format!("{{xmm{idx}}}");
                } else if bytes <= 32 {
                    return format!("{{ymm{idx}}}");
                }
            }
        } else if let Some(idx) = inner.strip_prefix("ymm")
            && idx.chars().all(|c| c.is_ascii_digit())
            && bytes <= 16
        {
            return format!("{{xmm{idx}}}");
        }
    }
    class.to_string()
}

/// LLVM's operand modifier for Rust's (x86-64 and AArch64).
fn modifier_of(register: &str, modifier: &str) -> Result<&'static str> {
    if matches!(register, "vreg" | "vreg_low16") {
        return Ok(match modifier {
            "v" => "",
            "b" => "b",
            "h" => "h",
            "s" => "s",
            "d" => "d",
            "q" => "q",
            _ => return Err(format!("the template modifier `{modifier}` on `{register}`")),
        });
    }
    let is_vector = matches!(register, "xmm_reg" | "ymm_reg" | "zmm_reg");
    Ok(match (is_vector, modifier) {
        (false, "l") => "b",
        (false, "h") => "h",
        (false, "x") => "w",
        (false, "e") => "k",
        (false, "r") => "q",
        (false, "w") => "w",
        (true, "x") => "x",
        (true, "y") => "t",
        (true, "z") => "g",
        _ => return Err(format!("the template modifier `{modifier}` on `{register}`")),
    })
}

/// What the System V ABI lets a call change on x86-64, for `clobber_abi("C")`.
const C_CLOBBERS: &[&str] = &[
    "ax", "cx", "dx", "si", "di", "r8", "r9", "r10", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4",
    "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
    "k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7", "mm0", "mm1", "mm2", "mm3", "mm4", "mm5", "mm6",
    "mm7", "st", "st(1)", "st(2)", "st(3)", "st(4)", "st(5)", "st(6)", "st(7)",
];

/// Rust's template, with its holes numbered by the description's operands, as LLVM's.
fn llvm_template(
    template: &str,
    numbers: &[Option<usize>],
    registers: &[String],
    const_values: &[Option<String>],
) -> Result<String> {
    let characters: Vec<char> = template.chars().collect();
    let (mut out, mut index) = (String::new(), 0);
    while let Some(&character) = characters.get(index) {
        index += 1;
        match character {
            '{' if characters.get(index) == Some(&'{') => {
                index += 1;
                out.push('{');
            }
            '}' if characters.get(index) == Some(&'}') => {
                index += 1;
                out.push('}');
            }
            '{' => {
                let mut hole = String::new();
                loop {
                    let next = *characters.get(index).ok_or("an unclosed hole in an assembly template")?;
                    index += 1;
                    if next == '}' {
                        break;
                    }
                    hole.push(next);
                }
                let (field, modifier) = match hole.split_once(':') {
                    Some((field, modifier)) => (field, Some(modifier)),
                    None => (hole.as_str(), None),
                };
                let field: usize = field.parse().map_err(|_| format!("the assembly hole `{{{hole}}}`"))?;
                if let Some(Some(constant)) = const_values.get(field) {
                    if modifier.is_some() {
                        return Err(format!("a modifier on const assembly hole `{{{hole}}}`"));
                    }
                    out.push_str(constant);
                    continue;
                }
                let number = numbers
                    .get(field)
                    .copied()
                    .flatten()
                    .ok_or_else(|| format!("the assembly hole `{{{hole}}}` names no operand"))?;
                match modifier {
                    Some(modifier) => {
                        let modifier = modifier_of(&registers[field], modifier)?;
                        out.push_str(&format!("${{{number}:{modifier}}}"));
                    }
                    None => out.push_str(&format!("${{{number}}}")),
                }
            }
            '$' => out.push_str("$$"),
            other => out.push(other),
        }
    }
    Ok(out)
}

/// The text of an LLVM string literal's body.
fn llvm_string(text: &str) -> String {
    let mut out = String::new();
    for byte in text.bytes() {
        if byte == b'"' || byte == b'\\' || !(0x20..0x7f).contains(&byte) {
            out.push_str(&format!("\\{byte:02X}"));
        } else {
            out.push(byte as char);
        }
    }
    out
}

/// How an operand's value is carried: as a scalar, or as so many bytes in a register.
#[derive(Clone, Copy)]
enum Carried {
    Scalar(Ty),
    #[allow(dead_code)]
    Bytes(u64),
}

impl Module<'_> {
    /// The text that a `Text` list holds.
    fn description_of(&mut self, list: Concrete) -> Result<String> {
        let (mut bytes, mut ty) = (Vec::new(), list);
        for _ in 0..LONGEST_DESCRIPTION_LEVELS {
            match self.terms.node(ty).clone() {
                Node::Named(_, arguments) if arguments.is_empty() => {
                    while bytes.last() == Some(&0) {
                        bytes.pop();
                    }
                    return String::from_utf8(bytes).map_err(|_| "an assembly description that is not UTF-8".to_string());
                }
                Node::Named(_, arguments) if arguments.len() == 9 => {
                    for &word in &arguments[1..] {
                        bytes.extend_from_slice(&self.terms.as_const(word)?.to_le_bytes());
                    }
                    ty = arguments[0];
                }
                _ => return Err(format!("{} is not an assembly description", self.terms.describe(ty))),
            }
        }
        Err("an assembly description that is too long".into())
    }

    /// A `module asm` line for each line of each `global_asm!`, in the order of their types' names.
    pub(super) fn module_assembly(&mut self) -> Result<String> {
        let program = self.program;
        let mut found: Vec<(&String, &TypeDefinition)> = program
            .types
            .values()
            .filter(|(name, _)| name.rsplit("::").next().is_some_and(|last| last.starts_with(GLOBAL_PREFIX)))
            .map(|(name, definition)| (name, definition))
            .collect();
        found.sort_by(|a, b| a.0.cmp(b.0));
        let mut out = String::new();
        for (name, definition) in found {
            let field = definition
                .variants
                .first()
                .and_then(|it| it.first())
                .ok_or_else(|| format!("{name} holds no assembly"))?;
            let environment = self.terms.instantiate(&definition.generics, &[]);
            let global = self.terms.resolve(&environment, *field)?;
            let Node::Named(_, arguments) = self.terms.node(global).clone() else {
                return Err(format!("{name} holds no assembly"));
            };
            let list = *arguments.first().ok_or_else(|| format!("{name} holds no assembly"))?;
            let description = Description::parse(&self.description_of(list)?)?;
            let template = llvm_template(&description.template, &[], &[], &[])?.replace("$$", "$");
            let mut lines: Vec<String> = Vec::new();
            if self.target == Target::X86_64 && !description.has("att_syntax") {
                lines.push(".intel_syntax".into());
            }
            lines.extend(template.lines().map(String::from));
            if self.target == Target::X86_64 && !description.has("att_syntax") {
                lines.push(".att_syntax".into());
            }
            for line in lines {
                out.push_str(&format!("module asm \"{}\"\n", llvm_string(&line)));
            }
        }
        Ok(out)
    }
}

impl FunctionEmitter<'_, '_> {
    /// For a call of `core::inline_asm::block` or `diverging`, the inline assembly that it stands for.
    pub(super) fn inline_assembly(&mut self, callee: &FunctionRef, arguments: &[Operand]) -> Option<Result<()>> {
        let FunctionRef::Function(id, generic) = callee else {
            return None;
        };
        let diverges = stand_in(*id)?;
        Some(self.emit_assembly(diverges, generic, arguments))
    }

    fn carried(&mut self, ty: Concrete) -> Result<(String, Carried)> {
        if let Some(scalar) = self.concrete_scalar(ty) {
            if matches!(scalar, Ty::Unit | Ty::Bool) {
                return Err(format!("a {scalar:?} as an assembly operand"));
            }
            return Ok((value_type(scalar).to_string(), Carried::Scalar(scalar)));
        }
        let size = self.module.layout(ty)?.size;
        let text = match size {
            1 | 2 | 4 | 8 => format!("i{}", size * 8),
            16 => "<2 x i64>".into(),
            32 => "<4 x i64>".into(),
            64 => "<8 x i64>".into(),
            _ => return Err(format!("{} as an assembly operand", self.module.terms.describe(ty))),
        };
        Ok((text, Carried::Bytes(size)))
    }

    /// What a `MaybeUninit` holds.
    fn inside_maybe_uninit(&mut self, mut ty: Concrete) -> Result<Concrete> {
        for _ in 0..8 {
            match self.module.terms.node(ty).clone() {
                Node::MaybeUninit(inner) => return Ok(inner),
                Node::Named(..) => {
                    let layout = self.module.layout(ty)?;
                    match layout.variants() {
                        [only] if only.fields.len() == 1 && only.offsets.first() == Some(&0) => ty = only.fields[0],
                        _ => return Ok(ty),
                    }
                }
                _ => return Ok(ty),
            }
        }
        Ok(ty)
    }

    fn fields_of(&mut self, ty: Concrete) -> Result<Vec<(Concrete, u64)>> {
        let layout = self.module.layout(ty)?;
        Ok(match layout.variants().first() {
            Some(variant) => variant.fields.iter().copied().zip(variant.offsets.iter().copied()).collect(),
            None => Vec::new(),
        })
    }

    fn emit_assembly(&mut self, diverges: bool, generic: &[GenericArg], arguments: &[Operand]) -> Result<()> {
        let concrete = self.known_arguments(generic)?;
        let (&[list, inputs_ty, outputs_ty, ..], [inputs, outputs]) = (concrete.as_slice(), arguments) else {
            return Err("a call of an assembly stand-in with the wrong arguments".into());
        };
        let description = Description::parse(&self.module.description_of(list)?)?;

        let input_fields = self.fields_of(inputs_ty)?;
        let input_pointer = match self.operand(inputs)? {
            Value::Empty => None,
            Value::Memory(_, pointer) => Some(pointer),
            Value::Scalar(ty, text) => {
                let layout = self.module.layout(inputs_ty)?;
                let slot = self.alloca(layout.size, layout.align);
                self.store_scalar(ty, &text, &slot, layout.align);
                Some(slot)
            }
        };
        let output_fields = self.fields_of(outputs_ty)?;
        let output_pointer = self.pointer_operand(outputs)?;

        let output_count = description.operands.iter().filter(|(direction, _)| writes(direction)).count();
        let (mut numbers, mut registers, mut const_values) = (Vec::new(), Vec::new(), Vec::new());
        let (mut output_constraints, mut output_types, mut destinations) = (Vec::new(), Vec::new(), Vec::new());
        let (mut input_constraints, mut input_arguments) = (Vec::new(), Vec::new());
        let mut clobbers = Vec::new();
        let (mut next_input, mut next_output) = (0usize, 0usize);
        let mut tied_inputs = Vec::new();

        for (direction, register) in &description.operands {
            registers.push(register.clone());
            if direction == "clobber" {
                clobbers.push(format!("~{{{}}}", register_name(register)));
                numbers.push(None);
                const_values.push(None);
                continue;
            }
            if direction == "const" {
                let &(field, _) = input_fields
                    .get(next_input)
                    .ok_or("an assembly const with no place in the inputs")?;
                let Node::Array(_, count) = self.module.terms.node(field) else {
                    return Err("an assembly const operand that is not a constant array".into());
                };
                const_values.push(Some(count.to_string()));
                numbers.push(None);
                next_input += 1;
                continue;
            }
            const_values.push(None);
            let class = constraint_of(register)?;
            let mut number = None;
            if writes(direction) {
                let &(field, offset) = output_fields
                    .get(next_output)
                    .ok_or("an assembly output with no place in the outputs")?;
                let inner = self.inside_maybe_uninit(field)?;
                let (llvm, carried) = self.carried(inner)?;
                let is_late = matches!(direction.as_str(), "lateout" | "inlateout");
                let out_class = narrow_vector_constraint(&class, carried);
                output_constraints.push(format!("{}{out_class}", if is_late { "=" } else { "=&" }));
                output_types.push(llvm);
                let at = self.offset_pointer(&output_pointer, offset);
                destinations.push((at, carried));
                number = Some(next_output);
                next_output += 1;
            }
            if reads(direction) {
                let &(field, offset) = input_fields
                    .get(next_input)
                    .ok_or("an assembly input with no place in the inputs")?;
                let pointer = input_pointer.clone().ok_or("an assembly input with no inputs")?;
                let at = self.offset_pointer(&pointer, offset);
                let (llvm, carried) = self.carried(field)?;
                let value = match carried {
                    Carried::Scalar(ty) => self.load_scalar(ty, &at, 1),
                    Carried::Bytes(_) => {
                        let loaded = self.fresh();
                        self.line(&format!("{loaded} = load {llvm}, ptr {at}, align 1"));
                        loaded
                    }
                };
                match number {
                    Some(output) => {
                        tied_inputs.push((output.to_string(), format!("{llvm} {value}")));
                    }
                    None => {
                        input_constraints.push(narrow_vector_constraint(&class, carried));
                        input_arguments.push(format!("{llvm} {value}"));
                        number = Some(output_count + input_arguments.len() - 1);
                    }
                }
                next_input += 1;
            }
            numbers.push(number);
        }

        let mut constraints = output_constraints;
        let mut call_arguments = Vec::new();
        for (constraint, argument) in input_constraints.into_iter().zip(input_arguments) {
            constraints.push(constraint);
            call_arguments.push(argument);
        }
        for (tie, argument) in tied_inputs {
            constraints.push(tie);
            call_arguments.push(argument);
        }
        if description.has("clobber_abi") {
            if self.module.target != Target::X86_64 {
                return Err("clobber_abi is only supported for x86-64 assembly".into());
            }
            let named: Vec<String> = description
                .operands
                .iter()
                .filter(|(_, register)| register.starts_with('{'))
                .map(|(_, register)| register_name(register))
                .collect();
            for register in C_CLOBBERS {
                let clobber = format!("~{{{register}}}");
                if !clobbers.contains(&clobber) && !named.iter().any(|it| it == register) {
                    clobbers.push(clobber);
                }
            }
        }
        if !description.has("preserves_flags") {
            match self.module.target {
                Target::X86_64 => clobbers.extend(["~{dirflag}".to_string(), "~{fpsr}".to_string(), "~{flags}".to_string()]),
                Target::Aarch64 => clobbers.push("~{cc}".to_string()),
                Target::Riscv64 => clobbers.extend(["~{vtype}", "~{vl}", "~{vxsat}", "~{vxrm}"].map(String::from)),
            }
        }
        if !description.has("nomem") {
            clobbers.push("~{memory}".into());
        }
        constraints.extend(clobbers);

        let template = if description.has("raw") {
            llvm_template(&description.template, &[], &[], &[])?
        } else {
            llvm_template(&description.template, &numbers, &registers, &const_values)?
        };
        let result_type = match output_types.as_slice() {
            [] => "void".to_string(),
            [only] => only.clone(),
            many => format!("{{ {} }}", many.join(", ")),
        };
        let mut flags = String::new();
        if !description.has("pure") {
            flags.push_str("sideeffect ");
        }
        if !description.has("nostack") {
            flags.push_str("alignstack ");
        }
        if self.module.target == Target::X86_64 && !description.has("att_syntax") {
            flags.push_str("inteldialect ");
        }
        let mut attributes = vec!["nounwind"];
        if description.has("nomem") {
            attributes.push("memory(none)");
        } else if description.has("readonly") {
            attributes.push("memory(read)");
        }
        if diverges {
            attributes.push("noreturn");
        }
        let call = format!(
            "call {result_type} asm {flags}\"{}\", \"{}\"({}) {}",
            llvm_string(&template),
            constraints.join(","),
            call_arguments.join(", "),
            attributes.join(" ")
        );
        if output_types.is_empty() {
            self.line(&call);
            return Ok(());
        }
        let result = self.fresh();
        self.line(&format!("{result} = {call}"));
        let count = destinations.len();
        for (index, (at, carried)) in destinations.into_iter().enumerate() {
            let value = if count == 1 {
                result.clone()
            } else {
                let part = self.fresh();
                self.line(&format!("{part} = extractvalue {result_type} {result}, {index}"));
                part
            };
            match carried {
                Carried::Scalar(ty) => self.store_scalar(ty, &value, &at, 1),
                Carried::Bytes(_) => {
                    let llvm = &output_types[index];
                    self.line(&format!("store {llvm} {value}, ptr {at}, align 1"));
                }
            }
        }
        Ok(())
    }
}
