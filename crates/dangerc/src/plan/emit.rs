use super::Module;
use std::fmt::Write;
use std::process::ExitCode;

pub(super) fn runtime(m: &Module) -> Result<ExitCode, String> {
    print!("{}", runtime_source(m)?);
    Ok(ExitCode::SUCCESS)
}

/// The Rust that `--emit-runtime` prints: the checker's machine, the plan values, and the C ABI.
pub(super) fn runtime_source(m: &Module) -> Result<String, String> {
    let mut source = include_str!("runtime.rs").to_owned();
    source.push_str("\nfn open(value:&str)->Option<Machine> { match value {\n");
    for (value, (name, args)) in &m.values {
        let l = m.plans[name]
            .listing
            .as_ref()
            .ok_or("runtime requires only listing plans")?;
        let width = m.plans[name].bind(args)?.width;
        writeln!(source,"{value:?} => Some(Machine::new(Listing {{ root:{:?}.into(), partition:{:?}.into(), mode:Mode::{:?}, hold:{:?}, stages:vec!{:?}.into_iter().map(String::from).collect() }}, {width})),",l.root,l.partition,l.mode,l.hold,l.stages).unwrap();
    }
    source.push_str("_=>None } }\n");
    source.push_str(include_str!("abi.rs.in"));
    for (name, policy) in &m.policies {
        use super::parse::Policy;
        write!(
            source,
            "\n#[no_mangle]\npub unsafe extern \"C\" fn danger_policy_{name}("
        )
        .unwrap();
        match policy {
            Policy::Flags(count, clauses) => {
                for i in 0..*count {
                    write!(source, "_a{i}:bool,").unwrap();
                }
                source.push_str(") -> bool { ");
                for (i, terms) in clauses.iter().enumerate() {
                    if i > 0 {
                        source.push_str(" || ");
                    }
                    for (j, (index, negated)) in terms.iter().enumerate() {
                        if j > 0 {
                            source.push_str(" && ");
                        }
                        if *negated {
                            source.push('!');
                        }
                        write!(source, "_a{index}").unwrap();
                    }
                }
            }
            Policy::Tags(tags) => {
                source.push_str("ptr:*const u8,len:usize) -> bool {\n");
                source.push_str("let tag = if len == 0 { &[][..] } else { unsafe { core::slice::from_raw_parts(ptr,len) } };\n");
                for (i, tag) in tags.iter().enumerate() {
                    if i > 0 {
                        source.push_str(" || ");
                    }
                    write!(source, "tag == {tag:?}.as_bytes()").unwrap();
                }
            }
        }
        source.push_str(" }\n");
    }
    Ok(source)
}
