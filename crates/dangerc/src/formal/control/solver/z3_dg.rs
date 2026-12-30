//! Pure-Danger (`.dg`) Z3 SMT solver implementation compiled directly into `dangerc` via `build.rs`.
//! 100% of the solver, theories, optimizer, and CLI REPL are written in pure Danger (`.dg`) with
//! embedded formal `spec`/`invariant`/`expect` models verified by `danger test`.

pub mod big {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/big.rs"));
}

pub mod sat {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/sat.rs"));
}

pub mod smt2 {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/smt2.rs"));
}

pub mod euf {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/euf.rs"));
}

pub mod lia {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/lia.rs"));
}

pub mod bv {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/bv.rs"));
}

pub mod fp {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/fp.rs"));
}

pub mod nia {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/nia.rs"));
}

pub mod adt_str {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/adt_str.rs"));
}

pub mod quant {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/quant.rs"));
}

pub mod tactics {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/tactics.rs"));
}

pub mod solver {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/solver.rs"));
}

pub mod cli {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/cli.rs"));
}

pub use cli::cli_main;
