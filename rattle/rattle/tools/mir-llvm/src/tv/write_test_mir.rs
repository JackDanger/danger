//! Standalone test input writer for check.py. Reuse the real Rattle
//! encoder and a current unit header, including the target version.
mod atomic_case;
#[path = "../decode.rs"]
mod decode;
#[path = "../encode.rs"]
mod encode;
#[path = "../mir.rs"]
mod mir;
#[path = "../program.rs"]
mod program;

use mir::Ordering::{AcquireRelease, SeqCst};
use program::item_id;
use std::fs;
use std::path::PathBuf;

fn main() {
    let mut args = std::env::args_os().skip(1);
    let header = fs::read(args.next().unwrap()).unwrap();
    let root = PathBuf::from(args.next().unwrap());
    whole_program_inputs(&root);
    for (name, slice, order) in [
        ("exclusive", "MutSlice", AcquireRelease),
        ("shared", "RefSlice", AcquireRelease),
        ("seqcst", "MutSlice", SeqCst),
    ] {
        let f = atomic_case::private_update(item_id(&["core", "slice", slice]), order);
        let path = "exclusive::f";
        let id = item_id(&["exclusive", "f"]);
        let unit = encode::unit_file(&header, &[(id, path.into(), f)]).unwrap();
        fs::write(root.join(format!("{name}.rtm")), unit).unwrap();
        fs::write(root.join(format!("{name}.rtm.inline")), "format 1\n").unwrap();
    }
}

// Synthetic fixtures for the wire format consumed by decode::whole_program.
// They exercise the reader and the TV pipeline, not Rattle's verdict prover.
fn whole_program_inputs(dir: &std::path::Path) {
    use mir::{Entry, Function, IntTy, Operand, Statement, Ty};
    let word = Ty::Int(IntTy::U32);
    let main = item_id(&["demo", "main"]);
    let kernel = item_id(&["demo", "identity"]);
    let entry = Function {
        generics: Default::default(),
        parameters: vec![],
        result: Ty::Unit,
        variables: vec![],
        entry: Entry::Start,
        body: vec![Statement::Return(Operand::Constant(Ty::Unit, 0))],
    };
    let identity = Function {
        generics: Default::default(),
        parameters: vec![word],
        result: word,
        variables: vec![],
        entry: Entry::Start,
        body: vec![Statement::Return(Operand::Copy(0))],
    };
    for (file, selected, first_id, duplicate) in [
        ("program.mir", main, main, false),
        ("no-entry.mir", kernel, main, false),
        ("bad-entry.mir", 3, 3, false),
        ("duplicate.mir", main, main, true),
    ] {
        // CompilationConfig.max_type_depth, main, crate count, function count.
        let mut bytes = 512u32.to_le_bytes().to_vec();
        bytes.extend(selected.to_le_bytes());
        bytes.extend([1, if duplicate { 3 } else { 2 }]);
        let mut add = |id: u64, path: &str, f: &Function| {
            let packed = encode::packed_function(f);
            bytes.extend(id.to_le_bytes());
            bytes.push(path.len().try_into().unwrap());
            bytes.extend(path.as_bytes());
            bytes.extend(u32::try_from(packed.len()).unwrap().to_le_bytes());
            bytes.extend(packed);
        };
        add(first_id, "demo::main", &entry);
        add(kernel, "demo::identity", &identity);
        if duplicate {
            add(kernel, "demo::other", &identity);
        }
        bytes.extend([0, 0, 0]); // declarations, hints, steps
        bytes.extend(encode::checksum(&bytes).to_le_bytes());
        fs::write(dir.join(file), bytes).unwrap();
    }
}
