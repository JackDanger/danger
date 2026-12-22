//! Executable semantic verification engines and explorer optimizations for Danger.
//!
//! Every module in this namespace implements a real, self-contained decision procedure,
//! simulator, solver, or state-space optimization—zero stubs and zero mandatory external crates.

pub mod abstract_interp;
pub mod csl_engine;
pub mod distributed_engine;
pub mod mpst_engine;
pub mod opt;
pub mod prob_timed;
pub mod refinement_engine;
pub mod security_engine;
pub mod smt_induction;
pub mod tv_engine;
pub mod weak_mem_dpor;
