//! What the checker answers goes to the stdout that danger reads, and nothing else does: see
//! [`answers`]. Every `println!` and `print!` of this crate writes there.
#[allow(unused_macros)]
macro_rules! println {
    () => { $crate::answers::line(format_args!("")) };
    ($($t:tt)*) => { $crate::answers::line(format_args!($($t)*)) };
}
#[allow(unused_macros)]
macro_rules! print {
    ($($t:tt)*) => { $crate::answers::text(format_args!($($t)*)) };
}

pub mod answers;
pub mod check;
pub mod claims;
pub mod durability;
pub mod engines;
pub mod exec_graph;
pub mod hb;
pub mod int;
pub mod lifeline;
pub mod native;
pub mod net;
pub mod oracle;
pub mod pid;
pub mod trace;

#[doc(hidden)]
pub use check::audit;
pub use check::{check, fine, quiet, splits_locks, Invariant, LeadsTo, Model, Options, Refinement, RefinementOf, Status, Transition};
pub use int::Int;
pub use net::{History, Net, Pending};
pub use oracle::Oracle;
pub use pid::{NoMailbox, Outcome, Pid, Sender};
