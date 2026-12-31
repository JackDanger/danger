use super::Module;
use std::fmt::Write;
use std::process::ExitCode;

pub(super) fn runtime(m: &Module) -> Result<ExitCode, String> {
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
    print!("{source}");
    Ok(ExitCode::SUCCESS)
}
