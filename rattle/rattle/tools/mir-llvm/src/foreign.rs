use crate::mir::{Constant, ItemId, Static};
use crate::program::{Program, item_id};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Import,
    ShimImport,
    CallOfPointer,
    Entry,
    ThreadEnd,
}

#[derive(Clone, Debug)]
pub struct Crossing {
    pub function: ItemId,
    pub path: String,
    pub role: Role,
    pub symbol: Option<String>,
    pub slices: Vec<bool>,
    pub variadic_fixed: Option<u32>,
}

#[derive(Clone, Debug)]
pub struct ForeignCall {
    pub crossing: Crossing,
    pub symbol: String,
}

#[derive(Clone, Debug)]
pub enum ExternTarget {
    Entry(ItemId),
    Import(String),
}

pub struct Foreign {
    calls: HashMap<ItemId, ForeignCall>,
    extern_statics: HashMap<ItemId, ExternTarget>,
}

impl Foreign {
    pub fn new(program: &Program, shims: Option<&Shims>) -> Result<Foreign, String> {
        let mut calls = HashMap::new();
        let mut targets = HashMap::new();
        for crossing in crossings(program) {
            if crossing.role == Role::Entry {
                if program
                    .functions
                    .get(&crossing.function)
                    .is_some_and(|(_, f)| f.generics.parameter_count == 0)
                {
                    targets.insert(crossing.function, ExternTarget::Entry(crossing.function));
                }
                continue;
            }
            let symbol = match crossing.role {
                Role::ShimImport => shim_symbol(&crossing, shims)?,
                Role::Import => {
                    let sym = crossing.symbol.clone().ok_or_else(|| format!("{}: an import with no symbol", crossing.path))?;
                    targets.insert(crossing.function, ExternTarget::Import(sym.clone()));
                    sym
                }
                Role::CallOfPointer => String::new(),
                _ => continue,
            };
            calls.insert(adapter_id(&crossing.path), ForeignCall { crossing, symbol });
        }
        let mut extern_statics = HashMap::new();
        for (&static_id, (_, item)) in &program.statics {
            if let Constant::Aggregate(_, 0, fields) = &item.initial
                && fields.len() == 2
                && matches!(fields[0], Constant::Scalar(crate::mir::Ty::Unit, 0))
                && let Constant::Function(func_id, args) = &fields[1]
                && args.is_empty()
                && let Some(target) = targets.get(func_id)
            {
                extern_statics.insert(static_id, target.clone());
            }
        }
        Ok(Foreign { calls, extern_statics })
    }

    pub fn call(&self, callee: ItemId) -> Option<&ForeignCall> {
        self.calls.get(&callee)
    }

    pub fn extern_static(&self, id: ItemId) -> Option<&ExternTarget> {
        self.extern_statics.get(&id)
    }
}

fn shim_symbol(crossing: &Crossing, shims: Option<&Shims>) -> Result<String, String> {
    let Some(shims) = shims else {
        return crossing.symbol.clone().ok_or_else(|| format!("{}: no shim symbol in its crossing, and no --shims", crossing.path));
    };
    let found = shims.symbol_for(&crossing.path).ok_or_else(|| format!("{}: no shim in the --shims file", crossing.path))?;
    match &crossing.symbol {
        Some(named) if named != found => Err(format!(
            "{}: the MIR calls {named}, and the --shims file defines {found}; one of them is out of date",
            crossing.path
        )),
        _ => Ok(found.to_string()),
    }
}

pub struct Shims {
    symbols: Vec<String>,
}

impl Shims {
    pub fn read(path: &str) -> Result<Shims, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        Ok(Shims::parse(&text))
    }

    pub fn parse(text: &str) -> Shims {
        let mut symbols = Vec::new();
        for line in text.lines() {
            let Some(rest) = line.trim_start().strip_prefix("unsafe extern \"C\" fn ") else { continue };
            let name: String = rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
            if name.starts_with("rattle_shim_") {
                symbols.push(name);
            }
        }
        Shims { symbols }
    }

    pub fn symbol_for(&self, path: &str) -> Option<&str> {
        let prefix = format!("rattle_shim_{}_", escaped(path));
        self.symbols
            .iter()
            .find(|symbol| symbol.strip_prefix(&prefix).is_some_and(|hash| hash.len() == 16 && hash.bytes().all(|b| b.is_ascii_hexdigit())))
            .map(String::as_str)
    }
}

pub fn escaped(path: &str) -> String {
    let mut text = String::new();
    for &byte in path.as_bytes() {
        if byte.is_ascii_alphanumeric() {
            text.push(byte as char);
        } else {
            text.push_str(&format!("_{byte:02x}"));
        }
    }
    text
}

pub fn child_id(parent: ItemId, name: &str) -> ItemId {
    let mut hash = parent;
    for &byte in name.as_bytes().iter().chain(std::iter::once(&0xffu8)) {
        hash = (hash ^ byte as u64).wrapping_mul(0x100000001b3);
    }
    hash
}

pub fn adapter_id(path: &str) -> ItemId {
    item_id(&["extern", &format!("{path}::adapter")])
}

pub fn crossings(program: &Program) -> Vec<Crossing> {
    let mut found = Vec::new();
    for (&id, (_, item)) in &program.statics {
        let Some(bytes) = static_bytes(item) else { continue };
        if let Some(crossing) = Crossing::from_bytes(&bytes)
            && child_id(crossing.function, "extern-crossing") == id
        {
            found.push(crossing);
        }
    }
    found.sort_by(|a, b| a.path.cmp(&b.path));
    found
}

fn static_bytes(item: &Static) -> Option<Vec<u8>> {
    let Constant::Aggregate(_, 0, elements) = &item.initial else { return None };
    let mut bytes = Vec::with_capacity(elements.len());
    for element in elements {
        match element {
            Constant::Scalar(crate::mir::Ty::Int(crate::mir::IntTy::U8), value) if *value < 256 => bytes.push(*value as u8),
            _ => return None,
        }
    }
    (bytes.len() >= 8).then_some(bytes)
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn take(&mut self, count: usize) -> Option<&[u8]> {
        let end = self.at.checked_add(count)?;
        let slice = self.bytes.get(self.at..end)?;
        self.at = end;
        Some(slice)
    }

    fn byte(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }

    fn compact(&mut self) -> Option<usize> {
        let first = self.byte()?;
        Some(if first < 255 { first as usize } else { self.u32()? as usize })
    }

    fn name(&mut self) -> Option<String> {
        let length = self.compact()?;
        String::from_utf8(self.take(length)?.to_vec()).ok()
    }
}

impl Crossing {
    pub fn from_bytes(bytes: &[u8]) -> Option<Crossing> {
        let function = u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?);
        let mut reader = Reader { bytes: bytes.get(8..)?, at: 0 };
        let path = reader.name()?;
        let role = match reader.byte()? {
            0 => Role::Import,
            1 => Role::ShimImport,
            2 => Role::CallOfPointer,
            3 => Role::Entry,
            4 => Role::ThreadEnd,
            _ => return None,
        };
        let symbol = match reader.byte()? {
            0 => None,
            1 => Some(reader.name()?),
            _ => return None,
        };
        if symbol.as_ref().is_some_and(|name| name.contains('\0')) {
            return None;
        }
        let header_length = reader.u32()? as usize;
        reader.take(header_length)?;
        let mut slices = Vec::new();
        for _ in 0..reader.compact()? {
            slices.push(match reader.byte()? {
                0 => false,
                1 => true,
                _ => return None,
            });
        }
        let variadic_fixed = if reader.at < reader.bytes.len() {
            match reader.byte()? {
                0 => None,
                1 => Some(reader.u32()?),
                _ => return None,
            }
        } else {
            None
        };
        Some(Crossing { function, path, role, symbol, slices, variadic_fixed })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn name_bytes(name: &str) -> Vec<u8> {
        let mut bytes = vec![name.len() as u8];
        bytes.extend_from_slice(name.as_bytes());
        bytes
    }

    #[test]
    fn foreign_ids_follow_the_compiler() {
        assert_eq!(child_id(item_id(&["extern"]), "main"), item_id(&["extern", "main"]));
        assert_eq!(child_id(item_id(&["antt", "facade"]), "f"), item_id(&["antt", "facade", "f"]));
    }

    #[test]
    fn a_path_escapes_as_shims_rt_escapes_it() {
        assert_eq!(escaped("antt::facade::check"), "antt_3a_3afacade_3a_3acheck");
        assert_eq!(escaped("a-b"), "a_2db");
    }

    #[test]
    fn a_crossing_reads_back() {
        let function: ItemId = 0x0123_4567_89ab_cdef;
        let mut bytes = function.to_le_bytes().to_vec();
        bytes.extend(name_bytes("antt::facade::check"));
        bytes.push(1);
        bytes.push(1);
        bytes.extend(name_bytes("rattle_shim_antt_3a_3afacade_3a_3acheck_00000000000000ff"));
        bytes.extend(3u32.to_le_bytes());
        bytes.extend([7, 7, 7]);
        bytes.extend([2, 1, 0]);
        let crossing = Crossing::from_bytes(&bytes).unwrap();
        assert_eq!(crossing.function, function);
        assert_eq!(crossing.path, "antt::facade::check");
        assert_eq!(crossing.role, Role::ShimImport);
        assert_eq!(crossing.symbol.as_deref(), Some("rattle_shim_antt_3a_3afacade_3a_3acheck_00000000000000ff"));
        assert_eq!(crossing.slices, vec![true, false]);
    }

    #[test]
    fn a_shim_is_found_by_its_escaped_path() {
        let shims = Shims::parse(
            "// Generated by `rattle shims`.\n\n#[unsafe(no_mangle)]\nunsafe extern \"C\" fn rattle_shim_antt_3a_3afacade_3a_3acheck_0123456789abcdef(a0: u32) -> u32 {\n}\n#[unsafe(no_mangle)]\nunsafe extern \"C\" fn rattle_shim_antt_3a_3afacade_3a_3acheck_5fmore_00000000000000aa() {\n}\n",
        );
        assert_eq!(shims.symbol_for("antt::facade::check"), Some("rattle_shim_antt_3a_3afacade_3a_3acheck_0123456789abcdef"));
        assert_eq!(shims.symbol_for("antt::facade::check_more"), Some("rattle_shim_antt_3a_3afacade_3a_3acheck_5fmore_00000000000000aa"));
        assert_eq!(shims.symbol_for("antt::facade::other"), None);
    }
}
