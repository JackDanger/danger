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

use std::collections::HashSet;
use std::fmt;
use std::hash::Hash;

/// Why an explicit-state search stopped before it could certify the graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SearchError<T> {
    /// A concrete counterexample or a description of the failing step.
    Violation(T),
    /// Another distinct state was reachable. The result is inconclusive.
    StateLimit { visited: usize },
}

impl<T: fmt::Display> fmt::Display for SearchError<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Violation(why) => why.fmt(f),
            Self::StateLimit { visited } => {
                write!(
                    f,
                    "incomplete search: state limit reached after {visited} distinct states"
                )
            }
        }
    }
}

impl<T: fmt::Debug + fmt::Display> std::error::Error for SearchError<T> {}

/// The initial state and all successors use the same admission rule. The
/// parallel explorer holds the visited-set lock for this entire operation.
fn admit<S: Clone + Eq + Hash, T>(
    visited: &mut HashSet<S>,
    state: &S,
    max_states: usize,
) -> Result<bool, SearchError<T>> {
    if visited.len() >= max_states {
        if visited.contains(state) {
            return Ok(false);
        }
        return Err(SearchError::StateLimit {
            visited: visited.len(),
        });
    }
    Ok(visited.insert(state.clone()))
}
