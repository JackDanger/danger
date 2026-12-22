//! The generated model checks delivery choices against the program's own
//! receive arms and invariants. A set of in-flight messages cannot substitute
//! for its ordered queues or the multiplicity of indistinguishable messages.

use crate::ast::Program;
use crate::formal::Finding;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    program.procs.iter().filter_map(|proc| {
        let mailbox = proc.mailbox.as_ref()?;
        let order = if mailbox.unordered { "unordered" } else { "FIFO" };
        let min = usize::from(!mailbox.lossy);
        let max = if mailbox.duplicating { 2 } else { 1 };
        Some(Finding::info(
            module,
            "distributed",
            Some(proc.line),
            format!(
                "mailbox `{}` is {order}, {min}..={max} copies per send. Delivery choices are checked during model exploration.",
                proc.name
            ),
        ))
    }).collect()
}
